// SPDX-License-Identifier: MPL-2.0

//! Read-only VFS driver for the bounded PuzzleFS image format.

use core::time::Duration;

use aster_block::{BLOCK_SIZE, BlockDevice, SECTOR_SIZE};
use aster_systree::SysNode;
use device_id::DeviceId;
use io_util::batch::IoBatch;
use ostd::mm::VmIo;
use puzzlefs_format::{ChunkExtent, InodeKind, InodeRecord, Manifest, PuzzleSuperblock, sha256};

use crate::{
    fs::{
        file::{InodeMode, InodeType, StatusFlags, SyncMode},
        utils::DirentVisitor,
        vfs::{
            file_system::{FileSystem, FsEventSubscriberStats, FsFlags, SuperBlock},
            inode::{
                Extension, FallocMode, FileOps, HardLinkability, Inode, Metadata, MknodType,
                RenameMode, SymbolicLink,
            },
            path::Dentry,
            registry::{FsCache, FsCreationCtx, FsProperties, FsType},
            xattr::{XattrName, XattrSetFlags},
        },
    },
    prelude::*,
    process::{Gid, Uid},
    vm::page_cache::{ErrorRecord, LockedCachePage, PageCache, PageCacheBackend, Vmo},
};

const PUZZLEFS_MAGIC: u64 = u64::from_le_bytes(*b"PZFS_BLK");
const MAX_CACHED_CHUNKS: usize = 256;
const MAX_CACHED_BYTES: usize = 8 * 1024 * 1024;

/// VFS-visible PuzzleFS type.
pub(in crate::fs) struct PuzzleFsType {
    cache: FsCache<DeviceId>,
}

/// Filesystem type descriptor registered with the VFS.
pub(in crate::fs) static PUZZLEFS_TYPE: PuzzleFsType = PuzzleFsType {
    cache: FsCache::new(),
};

impl FsType for PuzzleFsType {
    type Key = DeviceId;

    fn name(&self) -> &'static str {
        "puzzlefs"
    }

    fn properties(&self) -> FsProperties {
        FsProperties::NEED_DISK
    }

    fn create(&self, fs_creation_ctx: &mut FsCreationCtx) -> Result<Arc<dyn FileSystem>> {
        let disk = fs_creation_ctx.resolve_block_device()?.clone();
        PuzzleFs::open(disk, fs_creation_ctx.flags()).map(|fs| fs as Arc<dyn FileSystem>)
    }

    fn obtain_key_and_cache(
        &self,
        fs_creation_ctx: &mut FsCreationCtx,
    ) -> Option<(DeviceId, &FsCache<DeviceId>)> {
        let key = fs_creation_ctx
            .resolve_block_device()
            .ok()
            .map(|disk| disk.id())?;
        Some((key, &self.cache))
    }

    fn sysnode(&self) -> Option<Arc<dyn SysNode>> {
        None
    }
}

/// Registers PuzzleFS with the VFS mount registry.
pub(super) fn init() {
    crate::fs::vfs::registry::register(&PUZZLEFS_TYPE).unwrap();
}

struct PuzzleFs {
    disk: Arc<dyn BlockDevice>,
    manifest: Manifest,
    parents: BTreeMap<u64, u64>,
    link_counts: BTreeMap<u64, usize>,
    self_ref: Weak<PuzzleFs>,
    super_block: SuperBlock,
    flags: FsFlags,
    error_record: Arc<ErrorRecord>,
    fs_event_subscriber_stats: FsEventSubscriberStats,
    verified_chunks: Mutex<VerifiedChunkCache>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ChunkKey {
    disk_offset: u64,
    len: u32,
    digest: [u8; 32],
}

#[derive(Default)]
struct VerifiedChunkCache {
    chunks: BTreeMap<ChunkKey, Arc<[u8]>>,
    fifo: VecDeque<ChunkKey>,
    bytes: usize,
}

impl PuzzleFs {
    fn open(disk: Arc<dyn BlockDevice>, requested_flags: FsFlags) -> Result<Arc<Self>> {
        let disk_bytes = disk
            .metadata()
            .nr_sectors
            .checked_mul(SECTOR_SIZE)
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| errno!(EINVAL, "puzzlefs disk size overflow"))?;

        let mut header = [0u8; puzzlefs_format::SUPERBLOCK_SIZE];
        read_device_bytes(disk.as_ref(), 0, &mut header)?;
        let sb = PuzzleSuperblock::decode(&header)
            .map_err(|_| errno!(EINVAL, "invalid puzzlefs superblock"))?;
        crate::fs::rootfs::verify_puzzle_digest(&sb.manifest_sha256)?;
        sb.validate(disk_bytes)
            .map_err(|_| errno!(EINVAL, "invalid puzzlefs superblock range"))?;

        let manifest_len = usize::try_from(sb.manifest_len)
            .map_err(|_| errno!(EINVAL, "puzzlefs manifest size overflow"))?;
        let mut encoded_manifest = Vec::new();
        encoded_manifest
            .try_reserve_exact(manifest_len)
            .map_err(|_| errno!(ENOMEM, "puzzlefs manifest allocation failed"))?;
        encoded_manifest.resize(manifest_len, 0);
        let manifest_offset = usize::try_from(sb.manifest_offset)
            .map_err(|_| errno!(EINVAL, "puzzlefs manifest offset overflow"))?;
        read_device_bytes(disk.as_ref(), manifest_offset, &mut encoded_manifest)?;

        if sha256(&encoded_manifest) != sb.manifest_sha256 {
            error!("puzzlefs manifest sha256 mismatch");
            return Err(errno!(EIO, "puzzlefs manifest sha256 mismatch"));
        }
        let manifest = Manifest::decode(&encoded_manifest)
            .map_err(|_| errno!(EINVAL, "invalid puzzlefs manifest"))?;
        sb.validate_manifest(&manifest, disk_bytes)
            .map_err(|_| errno!(EINVAL, "invalid puzzlefs manifest ranges"))?;

        let mut parents = BTreeMap::new();
        parents.insert(manifest.root_ino, manifest.root_ino);
        let mut link_counts = BTreeMap::new();
        for inode in manifest.inodes.values() {
            let link_count = match inode.kind {
                InodeKind::Dir => {
                    for (_, child_ino) in &inode.children {
                        parents.insert(*child_ino, inode.ino);
                    }
                    2 + inode
                        .children
                        .iter()
                        .filter(|(_, child_ino)| {
                            manifest
                                .inodes
                                .get(child_ino)
                                .is_some_and(|child| child.kind == InodeKind::Dir)
                        })
                        .count()
                }
                InodeKind::File | InodeKind::SymLink => 1,
            };
            link_counts.insert(inode.ino, link_count);
        }

        let flags = FsFlags::from_bits_truncate(requested_flags.bits() | FsFlags::RDONLY.bits());
        let mut super_block = SuperBlock::new(
            PUZZLEFS_MAGIC,
            BLOCK_SIZE,
            puzzlefs_format::MAX_NAME_LEN,
            disk.id(),
        );
        super_block.blocks = usize::try_from(disk_bytes / BLOCK_SIZE as u64).unwrap_or(usize::MAX);
        super_block.files = manifest.inodes.len();
        super_block.flags = u64::from(flags.bits());

        Ok(Arc::new_cyclic(|self_ref| Self {
            disk,
            manifest,
            parents,
            link_counts,
            self_ref: self_ref.clone(),
            super_block,
            flags,
            error_record: Arc::new(ErrorRecord::default()),
            fs_event_subscriber_stats: FsEventSubscriberStats::new(),
            verified_chunks: Mutex::new(VerifiedChunkCache::default()),
        }))
    }

    fn inode_record(&self, ino: u64) -> Result<&InodeRecord> {
        self.manifest
            .inodes
            .get(&ino)
            .ok_or_else(|| errno!(EIO, "puzzlefs inode is missing from manifest"))
    }

    fn make_inode(self: &Arc<Self>, ino: u64) -> Result<Arc<PuzzleInode>> {
        let record = self.inode_record(ino)?;
        let type_ = inode_type(record.kind);
        let size = match record.kind {
            InodeKind::File => usize::try_from(record.size)
                .map_err(|_| errno!(EOVERFLOW, "puzzlefs file is too large"))?,
            InodeKind::Dir => 0,
            InodeKind::SymLink => record
                .symlink_target
                .as_ref()
                .map_or(0, |target| target.len()),
        };
        let page_cache_size = if record.kind == InodeKind::File {
            Some(
                size.checked_add(PAGE_SIZE - 1)
                    .map(|rounded| rounded & !(PAGE_SIZE - 1))
                    .ok_or_else(|| errno!(EOVERFLOW, "puzzlefs page cache size overflow"))?,
            )
        } else {
            None
        };
        let mode = InodeMode::from_bits_truncate(record.mode as u16);
        let uid = Uid::new(record.uid);
        let gid = Gid::new(record.gid);
        let link_count = *self.link_counts.get(&ino).unwrap_or(&1);
        let allocated_bytes = record.extents.iter().fold(0usize, |sum, extent| {
            sum.saturating_add(extent.len as usize)
        });
        let nr_sectors_allocated = allocated_bytes.saturating_add(511) / 512;
        let symlink_target = record.symlink_target.clone();
        let mut page_cache_error = None;

        let inode = Arc::new_cyclic(|weak_self| {
            let page_cache =
                page_cache_size.and_then(|cache_size| {
                    match PageCache::new_with_backend(cache_size, weak_self.clone() as _) {
                        Ok(page_cache) => Some(page_cache),
                        Err(err) => {
                            page_cache_error = Some(err);
                            None
                        }
                    }
                });
            PuzzleInode {
                fs: self.clone(),
                ino,
                type_,
                size,
                mode,
                uid,
                gid,
                link_count,
                nr_sectors_allocated,
                symlink_target,
                page_cache,
                extension: Extension::new(),
            }
        });
        if let Some(err) = page_cache_error {
            return Err(err);
        }
        Ok(inode)
    }

    fn verified_chunk(&self, extent: &ChunkExtent) -> Result<Arc<[u8]>> {
        let key = ChunkKey {
            disk_offset: extent.disk_offset,
            len: extent.len,
            digest: extent.sha256,
        };
        if let Some(chunk) = self.verified_chunks.lock().chunks.get(&key).cloned() {
            return Ok(chunk);
        }

        let len = extent.len as usize;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(len)
            .map_err(|_| errno!(ENOMEM, "puzzlefs chunk allocation failed"))?;
        bytes.resize(len, 0);
        let offset = usize::try_from(extent.disk_offset)
            .map_err(|_| errno!(EIO, "puzzlefs chunk offset overflow"))?;
        read_device_bytes(self.disk.as_ref(), offset, &mut bytes)?;
        if sha256(&bytes) != extent.sha256 {
            error!("puzzlefs chunk sha256 mismatch");
            return Err(errno!(EIO, "puzzlefs chunk sha256 mismatch"));
        }

        let chunk: Arc<[u8]> = Arc::from(bytes);
        let mut cache = self.verified_chunks.lock();
        if let Some(existing) = cache.chunks.get(&key).cloned() {
            return Ok(existing);
        }
        cache.bytes = cache.bytes.saturating_add(chunk.len());
        cache.fifo.push_back(key);
        cache.chunks.insert(key, chunk.clone());
        while cache.chunks.len() > MAX_CACHED_CHUNKS || cache.bytes > MAX_CACHED_BYTES {
            let Some(old_key) = cache.fifo.pop_front() else {
                break;
            };
            if let Some(old_chunk) = cache.chunks.remove(&old_key) {
                cache.bytes = cache.bytes.saturating_sub(old_chunk.len());
            }
        }
        Ok(chunk)
    }
}

impl FileSystem for PuzzleFs {
    fn name(&self) -> &'static str {
        "puzzlefs"
    }

    fn sync(&self) -> Result<()> {
        Ok(())
    }

    fn error_record(&self) -> Option<&ErrorRecord> {
        Some(self.error_record.as_ref())
    }

    fn root_inode(&self) -> Arc<dyn Inode> {
        let fs = self
            .self_ref
            .upgrade()
            .expect("PuzzleFS self reference expired");
        fs.make_inode(fs.manifest.root_ino)
            .expect("validated PuzzleFS root inode could not be created")
    }

    fn sb(&self) -> SuperBlock {
        self.super_block.clone()
    }

    fn max_name_len(&self) -> usize {
        puzzlefs_format::MAX_NAME_LEN
    }

    fn flags(&self) -> FsFlags {
        self.flags
    }

    fn set_fs_flags(&self, flags: FsFlags, _data: Option<&str>, _ctx: &Context) -> Result<()> {
        if flags.contains(FsFlags::RDONLY) {
            Ok(())
        } else {
            Err(errno!(EROFS, "read-only filesystem"))
        }
    }

    fn fs_event_subscriber_stats(&self) -> &FsEventSubscriberStats {
        &self.fs_event_subscriber_stats
    }
}

struct PuzzleInode {
    fs: Arc<PuzzleFs>,
    ino: u64,
    type_: InodeType,
    size: usize,
    mode: InodeMode,
    uid: Uid,
    gid: Gid,
    link_count: usize,
    nr_sectors_allocated: usize,
    symlink_target: Option<String>,
    page_cache: Option<PageCache>,
    extension: Extension,
}

impl PuzzleInode {
    fn read_into_writer(&self, offset: usize, writer: &mut VmWriter) -> Result<usize> {
        if self.type_ == InodeType::Dir {
            return Err(errno!(EISDIR, "cannot read a puzzlefs directory"));
        }
        if self.type_ != InodeType::File {
            return Err(errno!(EINVAL, "puzzlefs inode is not a regular file"));
        }
        if offset >= self.size || writer.avail() == 0 {
            return Ok(0);
        }
        let count = writer.avail().min(self.size - offset);
        let record = self.fs.inode_record(self.ino)?;
        let start = u64::try_from(offset).map_err(|_| errno!(EOVERFLOW))?;
        let count_u64 = u64::try_from(count).map_err(|_| errno!(EOVERFLOW))?;
        let extents = record
            .extents_covering(start, count_u64)
            .map_err(|_| errno!(EIO, "invalid puzzlefs extent index"))?;
        let mut copied = 0usize;
        for extent in extents {
            let chunk = self.fs.verified_chunk(extent)?;
            // The manifest validator guarantees contiguous file extents.
            // Compute the window relative to this chunk, and never hand
            // unverified disk bytes to either a caller or a faulted page.
            let cursor = offset
                .checked_add(copied)
                .ok_or_else(|| errno!(EOVERFLOW))?;
            let source_start = usize::try_from(extent.logical_offset)
                .ok()
                .and_then(|logical| cursor.checked_sub(logical))
                .ok_or_else(|| errno!(EIO, "puzzlefs file extent gap"))?;
            let available = chunk
                .get(source_start..)
                .ok_or_else(|| errno!(EIO, "puzzlefs extent offset out of range"))?;
            let len = available.len().min(count - copied);
            let mut reader = VmReader::from(&available[..len]).to_fallible();
            match writer.write_fallible(&mut reader) {
                Ok(written) => copied += written,
                Err((err, written)) => {
                    copied += written;
                    return if copied == 0 {
                        Err(err.into())
                    } else {
                        Ok(copied)
                    };
                }
            }
            if copied == count {
                break;
            }
        }
        if copied != count {
            return Err(errno!(EIO, "puzzlefs file extent coverage mismatch"));
        }
        Ok(copied)
    }

    fn read_directory(&self, offset: usize, visitor: &mut dyn DirentVisitor) -> Result<usize> {
        if self.type_ != InodeType::Dir {
            return Err(errno!(ENOTDIR, "puzzlefs inode is not a directory"));
        }
        let record = self.fs.inode_record(self.ino)?;
        let total_entries = record.children.len().saturating_add(2);
        if offset >= total_entries {
            return Ok(0);
        }
        let parent_ino = self
            .fs
            .parents
            .get(&self.ino)
            .copied()
            .unwrap_or(self.fs.manifest.root_ino);
        let mut delivered = 0usize;
        for pos in offset..total_entries {
            let visit_result = match pos {
                0 => visitor.visit(".", self.ino, InodeType::Dir, pos + 1),
                1 => visitor.visit("..", parent_ino, InodeType::Dir, pos + 1),
                child_pos => {
                    let (name, child_ino) = &record.children[child_pos - 2];
                    let child = self.fs.inode_record(*child_ino)?;
                    visitor.visit(name, *child_ino, inode_type(child.kind), pos + 1)
                }
            };
            match visit_result {
                Ok(()) => delivered += 1,
                Err(err) if delivered == 0 => return Err(err),
                Err(_) => break,
            }
        }
        Ok(delivered)
    }
}

impl FileOps for PuzzleInode {
    fn read_at(
        &self,
        offset: usize,
        writer: &mut VmWriter,
        _status_flags: StatusFlags,
    ) -> Result<usize> {
        self.read_into_writer(offset, writer)
    }

    fn write_at(
        &self,
        _offset: usize,
        _reader: &mut VmReader,
        _status_flags: StatusFlags,
    ) -> Result<usize> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn readdir_at(&self, offset: usize, visitor: &mut dyn DirentVisitor) -> Result<usize> {
        self.read_directory(offset, visitor)
    }
}

impl Inode for PuzzleInode {
    fn size(&self) -> usize {
        self.size
    }

    fn resize(&self, _self_dentry: &Dentry, _new_size: usize) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn metadata(&self) -> Result<Metadata> {
        let now = Duration::ZERO;
        Ok(Metadata {
            ino: self.ino,
            size: self.size,
            optimal_block_size: BLOCK_SIZE,
            nr_sectors_allocated: self.nr_sectors_allocated,
            last_access_at: now,
            last_modify_at: now,
            last_meta_change_at: now,
            type_: self.type_,
            mode: self.mode,
            nr_hard_links: self.link_count,
            uid: self.uid,
            gid: self.gid,
            container_dev_id: self.fs.disk.id(),
            self_dev_id: None,
            birth_at: None,
        })
    }

    fn ino(&self) -> u64 {
        self.ino
    }

    fn type_(&self) -> InodeType {
        self.type_
    }

    fn mode(&self) -> Result<InodeMode> {
        Ok(self.mode)
    }

    fn set_mode(&self, _self_dentry: &Dentry, _mode: InodeMode) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn owner(&self) -> Result<Uid> {
        Ok(self.uid)
    }

    fn set_owner(&self, _self_dentry: &Dentry, _uid: Uid) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn group(&self) -> Result<Gid> {
        Ok(self.gid)
    }

    fn set_group(&self, _self_dentry: &Dentry, _gid: Gid) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn atime(&self) -> Duration {
        Duration::ZERO
    }

    fn set_atime(&self, _self_dentry: &Dentry, _time: Duration) {}

    fn mtime(&self) -> Duration {
        Duration::ZERO
    }

    fn set_mtime(&self, _self_dentry: &Dentry, _time: Duration) {}

    fn ctime(&self) -> Duration {
        Duration::ZERO
    }

    fn set_ctime(&self, _self_dentry: &Dentry, _time: Duration) {}

    fn page_cache(&self) -> Option<Arc<Vmo>> {
        self.page_cache.as_ref().map(|cache| cache.as_vmo().clone())
    }

    fn create(
        &self,
        _self_dentry: &Dentry,
        _name: &str,
        _type_: InodeType,
        _mode: InodeMode,
    ) -> Result<Arc<dyn Inode>> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn create_symlink(
        &self,
        _self_dentry: &Dentry,
        _name: &str,
        _target: &str,
        _mode: InodeMode,
    ) -> Result<Arc<dyn Inode>> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn create_tmpfile(
        &self,
        _self_dentry: &Dentry,
        _mode: InodeMode,
        _hard_linkability: HardLinkability,
    ) -> Result<Arc<dyn Inode>> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn mknod(
        &self,
        _self_dentry: &Dentry,
        _name: &str,
        _mode: InodeMode,
        _type_: MknodType,
    ) -> Result<Arc<dyn Inode>> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn link(&self, _self_dentry: &Dentry, _old_dentry: &Dentry, _name: &str) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn unlink(&self, _child_dentry: &Dentry) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn rmdir(&self, _child_dentry: &Dentry) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn lookup(&self, name: &str) -> Result<Arc<dyn Inode>> {
        if self.type_ != InodeType::Dir {
            return Err(errno!(ENOTDIR, "puzzlefs inode is not a directory"));
        }
        let record = self.fs.inode_record(self.ino)?;
        let child = record
            .children
            .binary_search_by(|(child_name, _)| child_name.as_str().cmp(name))
            .ok()
            .and_then(|index| record.children.get(index))
            .map(|(_, child_ino)| *child_ino)
            .ok_or_else(|| errno!(ENOENT, "puzzlefs child was not found"))?;
        Ok(self.fs.make_inode(child)?)
    }

    fn rename(
        &self,
        _old_child_dentry: &Dentry,
        _new_dir_dentry: &Dentry,
        _new_name: &str,
        _replaced_inode: Option<&Arc<dyn Inode>>,
        _mode: RenameMode,
    ) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn read_link(&self) -> Result<SymbolicLink> {
        if self.type_ != InodeType::SymLink {
            return Err(errno!(EINVAL, "puzzlefs inode is not a symbolic link"));
        }
        Ok(SymbolicLink::Plain(
            self.symlink_target
                .as_ref()
                .ok_or_else(|| errno!(EIO, "puzzlefs symlink target is missing"))?
                .clone(),
        ))
    }

    fn sync(&self, _mode: SyncMode) -> Result<()> {
        Ok(())
    }

    fn fallocate(&self, _mode: FallocMode, _offset: usize, _len: usize) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn fs(&self) -> Arc<dyn FileSystem> {
        self.fs.clone()
    }

    fn extension(&self) -> &Extension {
        &self.extension
    }

    fn set_xattr(
        &self,
        _self_dentry: &Dentry,
        _name: XattrName,
        _value_reader: &mut VmReader,
        _flags: XattrSetFlags,
    ) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }

    fn remove_xattr(&self, _self_dentry: &Dentry, _name: XattrName) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }
}

impl PageCacheBackend for PuzzleInode {
    fn fs_error_record(&self) -> &Arc<ErrorRecord> {
        &self.fs.error_record
    }

    fn read_page_async(
        &self,
        idx: usize,
        locked_page: LockedCachePage,
        _io_batch: &mut IoBatch,
    ) -> Result<()> {
        let offset = idx
            .checked_mul(PAGE_SIZE)
            .ok_or_else(|| errno!(EOVERFLOW, "puzzlefs page offset overflow"))?;
        if offset >= self.size {
            return Err(errno!(EINVAL, "puzzlefs page is beyond end of file"));
        }
        let mut page = [0u8; PAGE_SIZE];
        let count = (self.size - offset).min(PAGE_SIZE);
        // Keep the tail after EOF zeroed for executable and private mappings.
        let mut writer = VmWriter::from(&mut page[..count]).to_fallible();
        if self.read_into_writer(offset, &mut writer)? != count {
            return Err(errno!(EIO, "short puzzlefs page read"));
        }
        locked_page
            .write_bytes(0, &page)
            .map_err(|_| errno!(EIO, "puzzlefs page cache fill failed"))?;
        locked_page.set_up_to_date();
        Ok(())
    }

    fn write_page_async(
        &self,
        _idx: usize,
        _locked_page: LockedCachePage,
        _io_batch: &mut IoBatch,
    ) -> Result<()> {
        Err(errno!(EROFS, "read-only filesystem"))
    }
}

fn inode_type(kind: InodeKind) -> InodeType {
    match kind {
        InodeKind::File => InodeType::File,
        InodeKind::Dir => InodeType::Dir,
        InodeKind::SymLink => InodeType::SymLink,
    }
}

fn read_device_bytes(disk: &dyn BlockDevice, offset: usize, output: &mut [u8]) -> Result<()> {
    disk.read_bytes(offset, output)
        .map_err(|_| errno!(EIO, "puzzlefs block read failed"))
}
