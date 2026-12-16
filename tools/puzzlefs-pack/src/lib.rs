// SPDX-License-Identifier: MPL-2.0

//! Deterministic host-side builder and tamper helper for PuzzleFS images.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use fastcdc::v2020::StreamCDC;
use puzzlefs_format::{
    ChunkExtent, FormatError, InodeKind, InodeRecord, Manifest, PUZZLEFS_MAGIC, PUZZLEFS_VERSION,
    PuzzleSuperblock, SUPERBLOCK_SIZE, sha256,
};

const MIN_CHUNK_SIZE: usize = 16 * 1024;
const AVG_CHUNK_SIZE: usize = 32 * 1024;
const MAX_CHUNK_SIZE: usize = 64 * 1024;
const SECTOR_SIZE: u64 = 4096;
const MANIFEST_OFFSET: u64 = SUPERBLOCK_SIZE as u64;
// Used only to serialize a valid provisional manifest before its actual offset
// is known. The format uses fixed-width integers, so the encoded length is
// independent of these placeholder physical offsets.
const PROVISIONAL_DATA_OFFSET: u64 = 4096;

type Digest = [u8; 32];
type ChunkLocations = BTreeMap<Digest, (u64, u32)>;

struct ChunkLayout {
    locations: ChunkLocations,
    data_end: u64,
}

#[derive(Clone, Debug)]
struct InputEntry {
    relative: PathBuf,
    relative_text: String,
    kind: InputKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InputKind {
    File,
    Dir,
    SymLink,
}

#[derive(Clone, Debug)]
struct ChunkSource {
    relative_path: PathBuf,
    file_offset: u64,
    len: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PackSummary {
    pub disk_size: u64,
    pub inode_count: usize,
    pub unique_chunks: usize,
}

/// Pack a directory tree into a deterministic, sector-aligned PuzzleFS image.
pub fn pack(input_root: impl AsRef<Path>, output: impl AsRef<Path>) -> io::Result<PackSummary> {
    let input_root = input_root.as_ref();
    let root_metadata = fs::symlink_metadata(input_root)?;
    if !root_metadata.file_type().is_dir() {
        return Err(invalid(
            "input root must be a real directory, not a symlink",
        ));
    }
    let root = fs::canonicalize(input_root)?;
    let output = resolve_output_path(output.as_ref())?;
    if output.starts_with(&root) {
        return Err(invalid("output image must be outside the input tree"));
    }

    let mut entries = Vec::new();
    collect_entries(&root, &root, &mut entries)?;
    entries.sort_unstable_by(|left, right| left.relative_text.cmp(&right.relative_text));

    let (mut manifest, sources) = build_manifest(&root, &entries)?;

    // The codec is fixed width. A valid provisional layout gives the exact
    // manifest size; the final aligned layout then has the same encoded size.
    let _provisional_layout =
        assign_chunk_offsets(&mut manifest, &sources, PROVISIONAL_DATA_OFFSET)?;
    let provisional_manifest = manifest.encode().map_err(format_error)?;
    let manifest_end = MANIFEST_OFFSET
        .checked_add(provisional_manifest.len() as u64)
        .ok_or_else(|| invalid("manifest range overflows u64"))?;
    let data_start = align_up(manifest_end, SECTOR_SIZE)?;
    let layout = assign_chunk_offsets(&mut manifest, &sources, data_start)?;
    let manifest_bytes = manifest.encode().map_err(format_error)?;
    if manifest_bytes.len() != provisional_manifest.len() {
        return Err(invalid(
            "manifest size changed when assigning final offsets",
        ));
    }

    let disk_size = align_up(layout.data_end, SECTOR_SIZE)?;
    let superblock = PuzzleSuperblock {
        magic: PUZZLEFS_MAGIC,
        version: PUZZLEFS_VERSION,
        flags: 0,
        manifest_offset: MANIFEST_OFFSET,
        manifest_len: manifest_bytes.len() as u64,
        manifest_sha256: sha256(&manifest_bytes),
    };
    superblock
        .validate_manifest(&manifest, disk_size)
        .map_err(format_error)?;

    write_image(
        &root,
        &output,
        &superblock,
        &manifest_bytes,
        &sources,
        &layout.locations,
        disk_size,
    )?;

    Ok(PackSummary {
        disk_size,
        inode_count: manifest.inodes.len(),
        unique_chunks: sources.len(),
    })
}

/// Copy an image and flip one bit in the first data extent of `path`.
///
/// A leading slash is accepted and interpreted as a path relative to the
/// image root, e.g. `/bin/headscale_mini`. The manifest and superblock remain
/// byte-for-byte intact, making this suitable for exercising kernel hash
/// verification.
pub fn tamper_image(
    source: impl AsRef<Path>,
    destination: impl AsRef<Path>,
    path: &str,
) -> io::Result<u64> {
    let source = fs::canonicalize(source.as_ref())?;
    let destination = resolve_output_path(destination.as_ref())?;
    if source == destination {
        return Err(invalid("tamper destination must differ from source"));
    }

    let (_, manifest, manifest_bytes) = read_image_manifest(&source)?;
    let record = lookup_path(&manifest, path)?;
    if record.kind != InodeKind::File {
        return Err(invalid("tamper path does not name a regular file"));
    }
    let extent = record
        .extents
        .first()
        .ok_or_else(|| invalid("tamper path has no data extent"))?;
    let offset = extent.disk_offset;

    let mut source_file = File::open(&source)?;
    let expected_size = source_file.metadata()?.len();
    let mut image = create_new_output_file(&destination)?;
    let result = (|| {
        let copied = io::copy(&mut source_file, &mut image)?;
        if copied != expected_size {
            return Err(invalid("source image changed while being copied"));
        }
        let (_, _, copied_manifest) = read_image_manifest(&destination)?;
        if copied_manifest != manifest_bytes {
            return Err(invalid("source manifest changed while being copied"));
        }
        image.seek(SeekFrom::Start(offset))?;
        let mut byte = [0u8; 1];
        image.read_exact(&mut byte)?;
        byte[0] ^= 1;
        image.seek(SeekFrom::Start(offset))?;
        image.write_all(&byte)?;
        image.sync_all()
    })();
    if result.is_err() {
        drop(image);
        let _ = fs::remove_file(&destination);
    }
    result?;
    Ok(offset)
}

fn build_manifest(
    root: &Path,
    entries: &[InputEntry],
) -> io::Result<(Manifest, BTreeMap<Digest, ChunkSource>)> {
    let inode_count = entries
        .len()
        .checked_add(1)
        .ok_or_else(|| invalid("inode count overflows usize"))?;
    if inode_count > puzzlefs_format::MAX_INODES {
        return Err(invalid("input tree exceeds the PuzzleFS inode limit"));
    }

    let mut path_to_ino = BTreeMap::new();
    path_to_ino.insert(String::new(), 1u64);
    let mut next_ino = 2u64;
    for entry in entries {
        path_to_ino.insert(entry.relative_text.clone(), next_ino);
        next_ino = next_ino
            .checked_add(1)
            .ok_or_else(|| invalid("inode number overflows u64"))?;
    }

    let mut inodes = BTreeMap::new();
    inodes.insert(
        1,
        InodeRecord {
            ino: 1,
            kind: InodeKind::Dir,
            mode: 0o755,
            uid: 0,
            gid: 0,
            size: 0,
            extents: Vec::new(),
            children: Vec::new(),
            symlink_target: None,
        },
    );
    let mut sources = BTreeMap::new();

    for entry in entries {
        let ino = *path_to_ino
            .get(&entry.relative_text)
            .ok_or_else(|| invalid("missing inode assignment"))?;
        let absolute = root.join(&entry.relative);
        let metadata = fs::symlink_metadata(&absolute)?;
        let kind = input_kind(&metadata.file_type())
            .ok_or_else(|| invalid(format!("unsupported file type: {}", entry.relative_text)))?;
        if kind != entry.kind {
            return Err(invalid(format!(
                "input changed type while being packed: {}",
                entry.relative_text
            )));
        }

        let (inode_kind, mode, size, extents, symlink_target) = match kind {
            InputKind::File => {
                let executable = permissions_mode(&metadata) & 0o111 != 0;
                let (size, extents) = chunk_file(root, entry, &absolute, &mut sources)?;
                (
                    InodeKind::File,
                    if executable { 0o755 } else { 0o644 },
                    size,
                    extents,
                    None,
                )
            }
            InputKind::Dir => (InodeKind::Dir, 0o755, 0, Vec::new(), None),
            InputKind::SymLink => {
                let target = fs::read_link(&absolute)?;
                let target = target
                    .to_str()
                    .ok_or_else(|| invalid("symlink targets must be valid UTF-8"))?
                    .to_owned();
                let size = target.len() as u64;
                (InodeKind::SymLink, 0o777, size, Vec::new(), Some(target))
            }
        };

        inodes.insert(
            ino,
            InodeRecord {
                ino,
                kind: inode_kind,
                mode,
                uid: 0,
                gid: 0,
                size,
                extents,
                children: Vec::new(),
                symlink_target,
            },
        );
    }

    for entry in entries {
        let (parent_path, name) = match entry.relative_text.rsplit_once('/') {
            Some((parent, name)) => (parent, name),
            None => ("", entry.relative_text.as_str()),
        };
        let parent_ino = *path_to_ino
            .get(parent_path)
            .ok_or_else(|| invalid("input tree has a missing parent directory"))?;
        let child_ino = *path_to_ino
            .get(&entry.relative_text)
            .ok_or_else(|| invalid("missing child inode assignment"))?;
        let parent = inodes
            .get_mut(&parent_ino)
            .ok_or_else(|| invalid("parent inode was not created"))?;
        if parent.kind != InodeKind::Dir {
            return Err(invalid("input tree has a non-directory parent"));
        }
        parent.children.push((name.to_owned(), child_ino));
    }
    for inode in inodes.values_mut() {
        inode
            .children
            .sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }

    Ok((
        Manifest {
            root_ino: 1,
            inodes,
        },
        sources,
    ))
}

fn chunk_file(
    _root: &Path,
    entry: &InputEntry,
    absolute: &Path,
    sources: &mut BTreeMap<Digest, ChunkSource>,
) -> io::Result<(u64, Vec<ChunkExtent>)> {
    let file = File::open(absolute)?;
    if !file.metadata()?.is_file() {
        return Err(invalid(format!(
            "input changed while being packed: {}",
            entry.relative_text
        )));
    }
    let expected_size = file.metadata()?.len();
    let chunker = StreamCDC::new(file, MIN_CHUNK_SIZE, AVG_CHUNK_SIZE, MAX_CHUNK_SIZE);

    let mut extents = Vec::new();
    let mut logical_offset = 0u64;
    for result in chunker {
        let chunk = result.map_err(|error| {
            io::Error::other(format!(
                "FastCDC read failed for {}: {error:?}",
                entry.relative_text
            ))
        })?;
        if chunk.offset != logical_offset || chunk.data.len() != chunk.length {
            return Err(invalid(format!(
                "FastCDC returned an inconsistent chunk for {}",
                entry.relative_text
            )));
        }
        let len = u32::try_from(chunk.length)
            .map_err(|_| invalid("FastCDC chunk length does not fit u32"))?;
        if len == 0 || len as usize > MAX_CHUNK_SIZE {
            return Err(invalid(
                "FastCDC returned a chunk outside configured bounds",
            ));
        }
        let digest = sha256(&chunk.data);
        if let Some(previous) = sources.get(&digest) {
            if previous.len != len {
                return Err(invalid(
                    "SHA-256 collision between chunks of different sizes",
                ));
            }
        } else {
            sources.insert(
                digest,
                ChunkSource {
                    relative_path: entry.relative.clone(),
                    file_offset: chunk.offset,
                    len,
                },
            );
        }
        extents.push(ChunkExtent {
            logical_offset: chunk.offset,
            disk_offset: PROVISIONAL_DATA_OFFSET,
            len,
            sha256: digest,
        });
        logical_offset = logical_offset
            .checked_add(u64::from(len))
            .ok_or_else(|| invalid("logical file range overflows u64"))?;
    }
    if logical_offset != expected_size {
        return Err(invalid(format!(
            "input changed while chunking {}: expected {expected_size} bytes, read {logical_offset}",
            entry.relative_text
        )));
    }
    Ok((expected_size, extents))
}

fn assign_chunk_offsets(
    manifest: &mut Manifest,
    sources: &BTreeMap<Digest, ChunkSource>,
    data_start: u64,
) -> io::Result<ChunkLayout> {
    let mut locations = BTreeMap::new();
    let mut cursor = data_start;
    for (digest, source) in sources {
        locations.insert(*digest, (cursor, source.len));
        cursor = cursor
            .checked_add(u64::from(source.len))
            .ok_or_else(|| invalid("image data range overflows u64"))?;
    }

    for inode in manifest.inodes.values_mut() {
        for extent in &mut inode.extents {
            let (disk_offset, len) = locations
                .get(&extent.sha256)
                .copied()
                .ok_or_else(|| invalid("extent references a missing deduplicated chunk"))?;
            if len != extent.len {
                return Err(invalid("deduplicated chunk length does not match extent"));
            }
            extent.disk_offset = disk_offset;
        }
    }
    Ok(ChunkLayout {
        locations,
        data_end: cursor,
    })
}

fn write_image(
    root: &Path,
    output: &Path,
    superblock: &PuzzleSuperblock,
    manifest_bytes: &[u8],
    sources: &BTreeMap<Digest, ChunkSource>,
    locations: &BTreeMap<Digest, (u64, u32)>,
    disk_size: u64,
) -> io::Result<()> {
    let mut image = create_new_output_file(output)?;
    let result = (|| {
        image.set_len(disk_size)?;
        image.seek(SeekFrom::Start(0))?;
        image.write_all(&superblock.encode())?;
        image.seek(SeekFrom::Start(superblock.manifest_offset))?;
        image.write_all(manifest_bytes)?;

        for (digest, source) in sources {
            let (disk_offset, len) = locations
                .get(digest)
                .copied()
                .ok_or_else(|| invalid("missing physical location for chunk"))?;
            if len != source.len {
                return Err(invalid("physical chunk length changed"));
            }
            let source_path = root.join(&source.relative_path);
            let source_metadata = fs::symlink_metadata(&source_path)?;
            if !source_metadata.file_type().is_file() {
                return Err(invalid(format!(
                    "input changed before image write: {}",
                    source.relative_path.display()
                )));
            }
            let mut source_file = File::open(source_path)?;
            source_file.seek(SeekFrom::Start(source.file_offset))?;
            let mut data = vec![0u8; len as usize];
            source_file.read_exact(&mut data)?;
            if sha256(&data) != *digest {
                return Err(invalid(format!(
                    "input changed while writing chunk at {}",
                    source.relative_path.display()
                )));
            }
            image.seek(SeekFrom::Start(disk_offset))?;
            image.write_all(&data)?;
        }
        image.sync_all()
    })();
    if result.is_err() {
        drop(image);
        let _ = fs::remove_file(output);
    }
    result
}

fn create_new_output_file(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.create_new(true).read(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o644);
    }
    let file = options.open(path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o644))?;
    }
    Ok(file)
}

fn collect_entries(root: &Path, directory: &Path, entries: &mut Vec<InputEntry>) -> io::Result<()> {
    for item in fs::read_dir(directory)? {
        let item = item?;
        let path = item.path();
        let metadata = fs::symlink_metadata(&path)?;
        let kind = input_kind(&metadata.file_type()).ok_or_else(|| {
            invalid(format!(
                "unsupported file type in input tree: {}",
                path.display()
            ))
        })?;
        let relative = path
            .strip_prefix(root)
            .map_err(|_| invalid("walked path escaped input root"))?
            .to_path_buf();
        let relative_text = relative
            .to_str()
            .ok_or_else(|| invalid("file names must be valid UTF-8"))?
            .replace(std::path::MAIN_SEPARATOR, "/");
        if relative_text.is_empty() {
            return Err(invalid("input entry has an empty relative path"));
        }
        entries.push(InputEntry {
            relative,
            relative_text,
            kind,
        });
        if kind == InputKind::Dir {
            collect_entries(root, &path, entries)?;
        }
    }
    Ok(())
}

fn input_kind(file_type: &fs::FileType) -> Option<InputKind> {
    if file_type.is_file() {
        Some(InputKind::File)
    } else if file_type.is_dir() {
        Some(InputKind::Dir)
    } else if file_type.is_symlink() {
        Some(InputKind::SymLink)
    } else {
        None
    }
}

#[cfg(unix)]
fn permissions_mode(metadata: &fs::Metadata) -> u32 {
    use std::os::unix::fs::PermissionsExt;
    metadata.permissions().mode()
}

#[cfg(not(unix))]
fn permissions_mode(_metadata: &fs::Metadata) -> u32 {
    0
}

fn resolve_output_path(path: &Path) -> io::Result<PathBuf> {
    let file_name = path
        .file_name()
        .ok_or_else(|| invalid("output path must name a file"))?;
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent)?;
    let output = parent.join(file_name);
    match fs::symlink_metadata(&output) {
        Ok(metadata) => {
            if metadata.file_type().is_symlink() || !metadata.is_file() {
                return Err(invalid("output path must not be a symlink or directory"));
            }
            fs::canonicalize(output)
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(output),
        Err(error) => Err(error),
    }
}

fn align_up(value: u64, alignment: u64) -> io::Result<u64> {
    let remainder = value % alignment;
    if remainder == 0 {
        Ok(value)
    } else {
        value
            .checked_add(alignment - remainder)
            .ok_or_else(|| invalid("aligned image offset overflows u64"))
    }
}

fn read_image_manifest(path: &Path) -> io::Result<(PuzzleSuperblock, Manifest, Vec<u8>)> {
    let mut image = File::open(path)?;
    let disk_size = image.metadata()?.len();
    let mut header = [0u8; SUPERBLOCK_SIZE];
    image.read_exact(&mut header)?;
    let superblock = PuzzleSuperblock::decode(&header).map_err(format_error)?;
    superblock.validate(disk_size).map_err(format_error)?;
    let manifest_len = usize::try_from(superblock.manifest_len)
        .map_err(|_| invalid("manifest length does not fit usize"))?;
    let mut bytes = vec![0u8; manifest_len];
    image.seek(SeekFrom::Start(superblock.manifest_offset))?;
    image.read_exact(&mut bytes)?;
    if sha256(&bytes) != superblock.manifest_sha256 {
        return Err(invalid("manifest SHA-256 mismatch"));
    }
    let manifest = Manifest::decode(&bytes).map_err(format_error)?;
    superblock
        .validate_manifest(&manifest, disk_size)
        .map_err(format_error)?;
    Ok((superblock, manifest, bytes))
}

fn lookup_path<'a>(manifest: &'a Manifest, path: &str) -> io::Result<&'a InodeRecord> {
    let relative = path.strip_prefix('/').unwrap_or(path);
    if relative.is_empty() {
        return Err(invalid("tamper path must name a file"));
    }
    let mut current_ino = manifest.root_ino;
    for component in relative.split('/') {
        if component.is_empty() || component == "." || component == ".." {
            return Err(invalid("tamper path contains an invalid component"));
        }
        let directory = manifest
            .inodes
            .get(&current_ino)
            .ok_or_else(|| invalid("tamper path has a missing parent inode"))?;
        if directory.kind != InodeKind::Dir {
            return Err(invalid("tamper path traverses a non-directory inode"));
        }
        current_ino = directory
            .children
            .binary_search_by(|(name, _)| name.as_str().cmp(component))
            .ok()
            .map(|index| directory.children[index].1)
            .ok_or_else(|| invalid(format!("path not found in image: {path}")))?;
    }
    manifest
        .inodes
        .get(&current_ino)
        .ok_or_else(|| invalid("tamper path resolves to a missing inode"))
}

fn format_error(error: FormatError) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error.to_string())
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

    struct TempTree(PathBuf);

    impl TempTree {
        fn new() -> Self {
            let id = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("puzzlefs-pack-{}-{id}", std::process::id()));
            fs::create_dir(&path).expect("create test directory");
            Self(path)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempTree {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn set_mode(path: &Path, mode: u32) {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).expect("set test mode");
    }

    fn load(path: &Path) -> (PuzzleSuperblock, Manifest, Vec<u8>) {
        read_image_manifest(path).expect("read packed image")
    }

    fn inode_at<'a>(manifest: &'a Manifest, path: &str) -> &'a InodeRecord {
        lookup_path(manifest, path).expect("find test inode")
    }

    #[test]
    fn output_is_deterministic_and_normalizes_metadata() {
        let temp = TempTree::new();
        let root = temp.path().join("rootfs");
        fs::create_dir(&root).expect("create rootfs");
        set_mode(&root, 0o700);

        fs::create_dir(root.join("dir")).expect("create dir");
        set_mode(&root.join("dir"), 0o700);
        fs::write(root.join("plain"), b"plain contents").expect("write plain file");
        set_mode(&root.join("plain"), 0o640);
        fs::write(root.join("run"), b"executable contents").expect("write executable");
        set_mode(&root.join("run"), 0o711);
        fs::write(root.join("dir/inner"), b"nested").expect("write nested file");
        set_mode(&root.join("dir/inner"), 0o600);
        symlink("plain", root.join("alias")).expect("create symlink");

        let first = temp.path().join("first.pzfs");
        let second = temp.path().join("second.pzfs");
        pack(&root, &first).expect("pack first image");
        pack(&root, &second).expect("pack second image");

        let first_bytes = fs::read(&first).expect("read first image");
        let second_bytes = fs::read(&second).expect("read second image");
        assert_eq!(first_bytes, second_bytes);
        assert_eq!(first_bytes.len() as u64 % SECTOR_SIZE, 0);
        assert!(
            pack(&root, &first).is_err(),
            "existing output must not be truncated"
        );
        assert_eq!(fs::read(&first).expect("re-read first image"), first_bytes);

        let (header, manifest, manifest_bytes) = load(&first);
        assert_eq!(sha256(&manifest_bytes), header.manifest_sha256);
        header
            .validate_manifest(&manifest, first_bytes.len() as u64)
            .expect("image validates");
        assert_eq!(inode_at(&manifest, "/plain").mode, 0o644);
        assert_eq!(inode_at(&manifest, "/run").mode, 0o755);
        assert_eq!(inode_at(&manifest, "/dir").mode, 0o755);
        assert_eq!(inode_at(&manifest, "/alias").mode, 0o777);
        for inode in manifest.inodes.values() {
            assert_eq!(inode.uid, 0);
            assert_eq!(inode.gid, 0);
        }
        let alias = inode_at(&manifest, "/alias");
        assert_eq!(alias.kind, InodeKind::SymLink);
        assert_eq!(alias.size, "plain".len() as u64);
        assert_eq!(alias.symlink_target.as_deref(), Some("plain"));
        let root_inode = manifest.inodes.get(&manifest.root_ino).unwrap();
        let child_names: Vec<_> = root_inode
            .children
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(child_names, ["alias", "dir", "plain", "run"]);
    }

    #[test]
    fn identical_files_share_fastcdc_extents() {
        let temp = TempTree::new();
        let root = temp.path().join("rootfs");
        fs::create_dir(&root).expect("create rootfs");
        let mut state = 0x1234_5678u32;
        let content: Vec<u8> = (0..400_000)
            .map(|_| {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                (state >> 24) as u8
            })
            .collect();
        fs::write(root.join("a"), &content).expect("write file a");
        fs::write(root.join("b"), &content).expect("write file b");
        let image = temp.path().join("dedup.pzfs");

        let summary = pack(&root, &image).expect("pack dedup image");
        let (_, manifest, _) = load(&image);
        let a = inode_at(&manifest, "/a");
        let b = inode_at(&manifest, "/b");
        assert!(a.extents.len() > 1);
        assert_eq!(a.extents, b.extents);
        assert_eq!(summary.unique_chunks, a.extents.len());
        for extent in &a.extents {
            assert!((1..=MAX_CHUNK_SIZE as u32).contains(&extent.len));
        }
        assert_eq!(a.size, content.len() as u64);
        let unique_locations: BTreeSet<_> = manifest
            .inodes
            .values()
            .flat_map(|inode| {
                inode
                    .extents
                    .iter()
                    .map(|extent| (extent.disk_offset, extent.len))
            })
            .collect();
        assert_eq!(unique_locations.len(), summary.unique_chunks);
    }

    #[test]
    fn empty_files_and_tampering_preserve_manifest() {
        let temp = TempTree::new();
        let root = temp.path().join("rootfs");
        fs::create_dir(&root).expect("create rootfs");
        fs::write(root.join("empty"), []).expect("write empty file");
        let payload = vec![0x5a; 80_000];
        fs::write(root.join("binary"), payload).expect("write binary file");
        let source = temp.path().join("source.pzfs");
        let tampered = temp.path().join("tampered.pzfs");
        pack(&root, &source).expect("pack source image");
        set_mode(&source, 0o444);
        let (header, manifest, manifest_bytes) = load(&source);
        assert_eq!(inode_at(&manifest, "/empty").size, 0);
        assert!(inode_at(&manifest, "/empty").extents.is_empty());
        let first_extent_offset = inode_at(&manifest, "/binary").extents[0].disk_offset;

        let reported_offset = tamper_image(&source, &tampered, "/binary").expect("tamper image");
        assert_eq!(reported_offset, first_extent_offset);
        assert_ne!(
            fs::metadata(&tampered)
                .expect("stat tampered image")
                .permissions()
                .mode()
                & 0o200,
            0,
            "tampered output must be writable even when the source is read-only"
        );
        let (_, _, tampered_manifest_bytes) = load(&tampered);
        assert_eq!(manifest_bytes, tampered_manifest_bytes);
        let original = fs::read(&source).expect("read original image");
        let damaged = fs::read(&tampered).expect("read tampered image");
        assert_eq!(original.len(), damaged.len());
        assert_eq!(
            original
                .iter()
                .zip(&damaged)
                .filter(|(left, right)| left != right)
                .count(),
            1
        );
        assert_ne!(
            original[reported_offset as usize],
            damaged[reported_offset as usize]
        );
        assert_eq!(header.manifest_sha256, sha256(&manifest_bytes));
    }
}
