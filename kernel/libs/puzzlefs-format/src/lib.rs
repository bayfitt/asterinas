// SPDX-License-Identifier: MPL-2.0

//! Shared, bounded on-disk format for PuzzleFS.
//!
//! The codec is intentionally independent of serde so the exact byte
//! representation stays stable for the kernel and host packer.
#![no_std]
#![deny(unsafe_code)]

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use sha2::{Digest, Sha256};

/// Magic bytes at the start of every PuzzleFS image.
pub const PUZZLEFS_MAGIC: [u8; 8] = *b"PZFS_BLK";
/// Current on-disk format version.
pub const PUZZLEFS_VERSION: u32 = 1;
/// Encoded superblock size.
pub const SUPERBLOCK_SIZE: usize = 64;
/// Largest manifest accepted by the decoder and encoder.
pub const MAX_MANIFEST_SIZE: usize = 16 * 1024 * 1024;
/// Largest number of inode records accepted in one manifest.
pub const MAX_INODES: usize = 65_536;
/// Largest total number of data extents accepted in one manifest.
pub const MAX_EXTENTS: usize = 262_144;
/// Largest accepted data chunk (the packer profile uses 64 KiB maximum).
pub const MAX_CHUNK_LEN: u32 = 64 * 1024;
/// Largest component name in a directory.
pub const MAX_NAME_LEN: usize = 255;
/// Largest symbolic link target.
pub const MAX_SYMLINK_LEN: usize = 4096;

/// Errors returned by PuzzleFS parsing, encoding, and validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FormatError {
    /// The byte stream ended before a complete value was available.
    UnexpectedEof,
    /// An integer or range overflowed during checked arithmetic.
    IntegerOverflow,
    /// A field or collection exceeds the format's explicit bound.
    TooLarge,
    /// The superblock magic is not recognized.
    InvalidMagic,
    /// The superblock version is unsupported.
    UnsupportedVersion,
    /// Reserved superblock flags are nonzero.
    InvalidFlags,
    /// A range lies outside the disk or overlaps reserved metadata.
    OutOfBounds,
    /// The encoded stream is not canonical or has trailing bytes.
    NonCanonical,
    /// An enum tag or optional-field tag is unknown.
    InvalidTag,
    /// A string is not valid UTF-8 or violates its field constraints.
    InvalidString,
    /// Inode fields do not match the selected inode kind.
    InvalidInode,
    /// Extents do not provide valid complete file coverage.
    InvalidExtent,
    /// The directory graph is malformed or has unreachable nodes.
    InvalidGraph,
    /// A directory's child list is not strictly sorted and unique.
    InvalidChildren,
    /// An allocation needed for a bounded encoded collection failed.
    AllocationFailed,
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PuzzleFS format error: {self:?}")
    }
}

/// The fixed 64-byte image header.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub struct PuzzleSuperblock {
    pub magic: [u8; 8],
    pub version: u32,
    pub flags: u32,
    pub manifest_offset: u64,
    pub manifest_len: u64,
    pub manifest_sha256: [u8; 32],
}

const _: () = assert!(size_of::<PuzzleSuperblock>() == SUPERBLOCK_SIZE);

impl PuzzleSuperblock {
    /// Parse exactly one 64-byte superblock and reject unsupported values.
    pub fn decode(bytes: &[u8]) -> Result<Self, FormatError> {
        if bytes.len() != SUPERBLOCK_SIZE {
            return Err(FormatError::NonCanonical);
        }
        let mut reader = Reader::new(bytes);
        let value = Self {
            magic: reader.array::<8>()?,
            version: reader.u32()?,
            flags: reader.u32()?,
            manifest_offset: reader.u64()?,
            manifest_len: reader.u64()?,
            manifest_sha256: reader.array::<32>()?,
        };
        reader.finish()?;
        value.validate(u64::MAX)?;
        Ok(value)
    }

    /// Encode the superblock in canonical little-endian form.
    pub fn encode(&self) -> [u8; SUPERBLOCK_SIZE] {
        let mut bytes = [0u8; SUPERBLOCK_SIZE];
        bytes[..8].copy_from_slice(&self.magic);
        bytes[8..12].copy_from_slice(&self.version.to_le_bytes());
        bytes[12..16].copy_from_slice(&self.flags.to_le_bytes());
        bytes[16..24].copy_from_slice(&self.manifest_offset.to_le_bytes());
        bytes[24..32].copy_from_slice(&self.manifest_len.to_le_bytes());
        bytes[32..64].copy_from_slice(&self.manifest_sha256);
        bytes
    }

    /// Validate the header and manifest byte range against a disk size.
    pub fn validate(&self, disk_size: u64) -> Result<(), FormatError> {
        if self.magic != PUZZLEFS_MAGIC {
            return Err(FormatError::InvalidMagic);
        }
        if self.version != PUZZLEFS_VERSION {
            return Err(FormatError::UnsupportedVersion);
        }
        if self.flags != 0 {
            return Err(FormatError::InvalidFlags);
        }
        if disk_size < SUPERBLOCK_SIZE as u64 || self.manifest_offset < SUPERBLOCK_SIZE as u64 {
            return Err(FormatError::OutOfBounds);
        }
        if self.manifest_len == 0 || self.manifest_len > MAX_MANIFEST_SIZE as u64 {
            return Err(FormatError::TooLarge);
        }
        let end = self
            .manifest_offset
            .checked_add(self.manifest_len)
            .ok_or(FormatError::IntegerOverflow)?;
        if end > disk_size {
            return Err(FormatError::OutOfBounds);
        }
        Ok(())
    }

    /// Validate a manifest and ensure its data never aliases either header or
    /// manifest bytes. `Manifest::validate` alone cannot know these metadata
    /// offsets, so mount and packer callers should use this method as well.
    pub fn validate_manifest(
        &self,
        manifest: &Manifest,
        disk_size: u64,
    ) -> Result<(), FormatError> {
        self.validate(disk_size)?;
        manifest.validate_inner(disk_size, Some((self.manifest_offset, self.manifest_len)))
    }
}

/// A manifest describing the root inode and all inodes in the image.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Manifest {
    pub root_ino: u64,
    pub inodes: BTreeMap<u64, InodeRecord>,
}

impl Manifest {
    /// Decode the bounded canonical little-endian manifest representation.
    pub fn decode(bytes: &[u8]) -> Result<Self, FormatError> {
        if bytes.is_empty() || bytes.len() > MAX_MANIFEST_SIZE {
            return Err(FormatError::TooLarge);
        }
        let mut reader = Reader::new(bytes);
        let root_ino = reader.u64()?;
        let inode_count = reader.u32()? as usize;
        if inode_count == 0 || inode_count > MAX_INODES {
            return Err(FormatError::TooLarge);
        }
        if inode_count > reader.remaining() / 38 {
            return Err(FormatError::UnexpectedEof);
        }
        let mut inodes = BTreeMap::new();
        let mut previous_ino = None;
        for _ in 0..inode_count {
            let inode = decode_inode(&mut reader)?;
            if previous_ino.is_some_and(|previous| inode.ino <= previous) {
                return Err(FormatError::NonCanonical);
            }
            previous_ino = Some(inode.ino);
            if inodes.insert(inode.ino, inode).is_some() {
                return Err(FormatError::NonCanonical);
            }
        }
        reader.finish()?;
        let value = Self { root_ino, inodes };
        value.validate(u64::MAX)?;
        Ok(value)
    }

    /// Encode a validated manifest using a deterministic fixed-width codec.
    pub fn encode(&self) -> Result<Vec<u8>, FormatError> {
        self.validate(u64::MAX)?;
        let encoded_len = self.encoded_len()?;
        if encoded_len == 0 || encoded_len > MAX_MANIFEST_SIZE {
            return Err(FormatError::TooLarge);
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(encoded_len)
            .map_err(|_| FormatError::AllocationFailed)?;
        put_u64(&mut bytes, self.root_ino);
        put_u32(&mut bytes, self.inodes.len() as u32);
        for inode in self.inodes.values() {
            encode_inode(&mut bytes, inode);
        }
        if bytes.len() != encoded_len {
            return Err(FormatError::NonCanonical);
        }
        Ok(bytes)
    }

    /// Validate inode structure, file coverage, disk ranges, dedup aliases,
    /// child ordering, and that every inode is reachable from the root.
    pub fn validate(&self, disk_size: u64) -> Result<(), FormatError> {
        self.validate_inner(disk_size, None)
    }

    fn validate_inner(
        &self,
        disk_size: u64,
        reserved: Option<(u64, u64)>,
    ) -> Result<(), FormatError> {
        if disk_size < SUPERBLOCK_SIZE as u64 {
            return Err(FormatError::OutOfBounds);
        }
        if self.inodes.is_empty() || self.inodes.len() > MAX_INODES || self.root_ino == 0 {
            return Err(FormatError::TooLarge);
        }
        let root = self
            .inodes
            .get(&self.root_ino)
            .ok_or(FormatError::InvalidGraph)?;
        if root.kind != InodeKind::Dir {
            return Err(FormatError::InvalidGraph);
        }

        let mut extent_count = 0usize;
        let mut child_count = 0usize;
        let mut physical = Vec::new();
        for (key, inode) in &self.inodes {
            if *key == 0 || *key != inode.ino || inode.mode & !0o7777 != 0 {
                return Err(FormatError::InvalidInode);
            }
            match inode.kind {
                InodeKind::File => {
                    if !inode.children.is_empty() || inode.symlink_target.is_some() {
                        return Err(FormatError::InvalidInode);
                    }
                    if inode.extents.len() > MAX_EXTENTS {
                        return Err(FormatError::TooLarge);
                    }
                    extent_count = extent_count
                        .checked_add(inode.extents.len())
                        .ok_or(FormatError::IntegerOverflow)?;
                    if extent_count > MAX_EXTENTS {
                        return Err(FormatError::TooLarge);
                    }
                    let mut logical_end = 0u64;
                    for extent in &inode.extents {
                        let (next_logical_end, disk_end) =
                            validate_extent(extent, logical_end, disk_size, reserved)?;
                        logical_end = next_logical_end;
                        physical.push(PhysicalExtent {
                            start: extent.disk_offset,
                            end: disk_end,
                            digest: extent.sha256,
                        });
                    }
                    if logical_end != inode.size {
                        return Err(FormatError::InvalidExtent);
                    }
                }
                InodeKind::Dir => {
                    if inode.size != 0
                        || !inode.extents.is_empty()
                        || inode.symlink_target.is_some()
                    {
                        return Err(FormatError::InvalidInode);
                    }
                    child_count = child_count
                        .checked_add(inode.children.len())
                        .ok_or(FormatError::IntegerOverflow)?;
                    if child_count >= MAX_INODES {
                        return Err(FormatError::TooLarge);
                    }
                    for (index, (name, child_ino)) in inode.children.iter().enumerate() {
                        if name.is_empty()
                            || name.len() > MAX_NAME_LEN
                            || name == "."
                            || name == ".."
                            || name.as_bytes().contains(&0)
                            || name.as_bytes().contains(&b'/')
                            || *child_ino == 0
                        {
                            return Err(FormatError::InvalidString);
                        }
                        if index > 0 && inode.children[index - 1].0 >= *name {
                            return Err(FormatError::InvalidChildren);
                        }
                    }
                }
                InodeKind::SymLink => {
                    if !inode.extents.is_empty() || !inode.children.is_empty() {
                        return Err(FormatError::InvalidInode);
                    }
                    let target = inode
                        .symlink_target
                        .as_ref()
                        .ok_or(FormatError::InvalidInode)?;
                    if target.is_empty()
                        || target.len() > MAX_SYMLINK_LEN
                        || target.as_bytes().contains(&0)
                    {
                        return Err(FormatError::InvalidString);
                    }
                    if inode.size != target.len() as u64 {
                        return Err(FormatError::InvalidInode);
                    }
                }
            }
        }

        physical.sort_unstable_by(|left, right| {
            left.start
                .cmp(&right.start)
                .then_with(|| left.end.cmp(&right.end))
        });
        for pair in physical.windows(2) {
            let previous = pair[0];
            let current = pair[1];
            if current.start < previous.end
                && !(current.start == previous.start
                    && current.end == previous.end
                    && current.digest == previous.digest)
            {
                return Err(FormatError::InvalidExtent);
            }
        }

        let mut parented = BTreeSet::new();
        for inode in self
            .inodes
            .values()
            .filter(|inode| inode.kind == InodeKind::Dir)
        {
            for (_, child_ino) in &inode.children {
                if *child_ino == self.root_ino || !self.inodes.contains_key(child_ino) {
                    return Err(FormatError::InvalidGraph);
                }
                if !parented.insert(*child_ino) {
                    return Err(FormatError::InvalidGraph);
                }
            }
        }
        if parented.len() + 1 != self.inodes.len() {
            return Err(FormatError::InvalidGraph);
        }
        let mut reached = BTreeSet::new();
        let mut pending = VecDeque::new();
        reached.insert(self.root_ino);
        pending.push_back(self.root_ino);
        while let Some(ino) = pending.pop_front() {
            let inode = self.inodes.get(&ino).ok_or(FormatError::InvalidGraph)?;
            if inode.kind == InodeKind::Dir {
                for (_, child_ino) in &inode.children {
                    if !reached.insert(*child_ino) {
                        return Err(FormatError::InvalidGraph);
                    }
                    pending.push_back(*child_ino);
                }
            }
        }
        if reached.len() != self.inodes.len() {
            return Err(FormatError::InvalidGraph);
        }
        Ok(())
    }

    fn encoded_len(&self) -> Result<usize, FormatError> {
        let mut len = 12usize;
        for inode in self.inodes.values() {
            len = len.checked_add(29).ok_or(FormatError::IntegerOverflow)?;
            let extents_len = inode
                .extents
                .len()
                .checked_mul(52)
                .ok_or(FormatError::IntegerOverflow)?;
            len = len
                .checked_add(4)
                .and_then(|current| current.checked_add(extents_len))
                .and_then(|current| current.checked_add(4))
                .ok_or(FormatError::IntegerOverflow)?;
            for (name, _) in &inode.children {
                len = len
                    .checked_add(2 + 8)
                    .and_then(|current| current.checked_add(name.len()))
                    .ok_or(FormatError::IntegerOverflow)?;
            }
            len = len.checked_add(1).ok_or(FormatError::IntegerOverflow)?;
            if let Some(target) = &inode.symlink_target {
                len = len
                    .checked_add(2)
                    .and_then(|current| current.checked_add(target.len()))
                    .ok_or(FormatError::IntegerOverflow)?;
            }
        }
        Ok(len)
    }
}

/// An inode kind encoded using a stable one-byte tag.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum InodeKind {
    File = 0,
    Dir = 1,
    SymLink = 2,
}

/// A regular file, directory, or symbolic link in a manifest.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InodeRecord {
    pub ino: u64,
    pub kind: InodeKind,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u64,
    pub extents: Vec<ChunkExtent>,
    pub children: Vec<(String, u64)>,
    pub symlink_target: Option<String>,
}

impl InodeRecord {
    /// Return extents intersecting the requested logical range.
    ///
    /// The method is safe for unvalidated records: arithmetic is checked and
    /// any computed slice uses `get`, so malformed extent offsets cannot panic.
    pub fn extents_covering(&self, offset: u64, len: u64) -> Result<&[ChunkExtent], FormatError> {
        if len == 0 {
            return self.extents.get(0..0).ok_or(FormatError::InvalidExtent);
        }
        let end = offset
            .checked_add(len)
            .ok_or(FormatError::IntegerOverflow)?;
        let first = self.extents.partition_point(|extent| {
            extent
                .logical_offset
                .checked_add(u64::from(extent.len))
                .is_some_and(|extent_end| extent_end <= offset)
        });
        let last = self
            .extents
            .partition_point(|extent| extent.logical_offset < end);
        if first >= last {
            return self.extents.get(0..0).ok_or(FormatError::InvalidExtent);
        }
        self.extents
            .get(first..last)
            .ok_or(FormatError::InvalidExtent)
    }
}

/// A contiguous logical file range stored at a physical disk range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ChunkExtent {
    pub logical_offset: u64,
    pub disk_offset: u64,
    pub len: u32,
    pub sha256: [u8; 32],
}

/// Compute the SHA-256 digest used by both the packer and the kernel.
pub fn sha256(bytes: &[u8]) -> [u8; 32] {
    let digest = Sha256::digest(bytes);
    let mut output = [0u8; 32];
    output.copy_from_slice(&digest);
    output
}

#[derive(Clone, Copy)]
struct PhysicalExtent {
    start: u64,
    end: u64,
    digest: [u8; 32],
}

fn ranges_overlap(a_start: u64, a_end: u64, b_start: u64, b_end: u64) -> bool {
    a_start < b_end && b_start < a_end
}

fn validate_extent(
    extent: &ChunkExtent,
    expected_logical_offset: u64,
    disk_size: u64,
    reserved: Option<(u64, u64)>,
) -> Result<(u64, u64), FormatError> {
    if extent.len == 0 || extent.len > MAX_CHUNK_LEN {
        return Err(FormatError::InvalidExtent);
    }
    if extent.logical_offset != expected_logical_offset {
        return Err(FormatError::InvalidExtent);
    }
    let length = u64::from(extent.len);
    let logical_end = extent
        .logical_offset
        .checked_add(length)
        .ok_or(FormatError::IntegerOverflow)?;
    let disk_end = extent
        .disk_offset
        .checked_add(length)
        .ok_or(FormatError::IntegerOverflow)?;
    if extent.disk_offset < SUPERBLOCK_SIZE as u64 || disk_end > disk_size {
        return Err(FormatError::OutOfBounds);
    }
    if let Some((reserved_start, reserved_len)) = reserved {
        let reserved_end = reserved_start
            .checked_add(reserved_len)
            .ok_or(FormatError::IntegerOverflow)?;
        if ranges_overlap(extent.disk_offset, disk_end, reserved_start, reserved_end) {
            return Err(FormatError::OutOfBounds);
        }
    }
    Ok((logical_end, disk_end))
}

fn decode_inode(reader: &mut Reader<'_>) -> Result<InodeRecord, FormatError> {
    let ino = reader.u64()?;
    let kind = match reader.u8()? {
        0 => InodeKind::File,
        1 => InodeKind::Dir,
        2 => InodeKind::SymLink,
        _ => return Err(FormatError::InvalidTag),
    };
    let mode = reader.u32()?;
    let uid = reader.u32()?;
    let gid = reader.u32()?;
    let size = reader.u64()?;
    let extent_count = reader.u32()? as usize;
    if extent_count > MAX_EXTENTS || extent_count > reader.remaining() / 52 {
        return Err(FormatError::TooLarge);
    }
    let mut extents = Vec::new();
    extents
        .try_reserve_exact(extent_count)
        .map_err(|_| FormatError::AllocationFailed)?;
    for _ in 0..extent_count {
        extents.push(ChunkExtent {
            logical_offset: reader.u64()?,
            disk_offset: reader.u64()?,
            len: reader.u32()?,
            sha256: reader.array::<32>()?,
        });
    }
    let child_count = reader.u32()? as usize;
    if child_count > MAX_INODES || child_count > reader.remaining() / 11 {
        return Err(FormatError::TooLarge);
    }
    let mut children = Vec::new();
    children
        .try_reserve_exact(child_count)
        .map_err(|_| FormatError::AllocationFailed)?;
    for _ in 0..child_count {
        let name_len = reader.u16()? as usize;
        if name_len == 0 || name_len > MAX_NAME_LEN {
            return Err(FormatError::InvalidString);
        }
        let name = reader.string(name_len)?;
        let child_ino = reader.u64()?;
        children.push((name, child_ino));
    }
    let symlink_target = match reader.u8()? {
        0 => None,
        1 => {
            let target_len = reader.u16()? as usize;
            if target_len == 0 || target_len > MAX_SYMLINK_LEN {
                return Err(FormatError::InvalidString);
            }
            Some(reader.string(target_len)?)
        }
        _ => return Err(FormatError::InvalidTag),
    };
    Ok(InodeRecord {
        ino,
        kind,
        mode,
        uid,
        gid,
        size,
        extents,
        children,
        symlink_target,
    })
}

fn encode_inode(bytes: &mut Vec<u8>, inode: &InodeRecord) {
    put_u64(bytes, inode.ino);
    bytes.push(inode.kind as u8);
    put_u32(bytes, inode.mode);
    put_u32(bytes, inode.uid);
    put_u32(bytes, inode.gid);
    put_u64(bytes, inode.size);
    put_u32(bytes, inode.extents.len() as u32);
    for extent in &inode.extents {
        put_u64(bytes, extent.logical_offset);
        put_u64(bytes, extent.disk_offset);
        put_u32(bytes, extent.len);
        bytes.extend_from_slice(&extent.sha256);
    }
    put_u32(bytes, inode.children.len() as u32);
    for (name, child_ino) in &inode.children {
        put_u16(bytes, name.len() as u16);
        bytes.extend_from_slice(name.as_bytes());
        put_u64(bytes, *child_ino);
    }
    match &inode.symlink_target {
        Some(target) => {
            bytes.push(1);
            put_u16(bytes, target.len() as u16);
            bytes.extend_from_slice(target.as_bytes());
        }
        None => bytes.push(0),
    }
}

fn put_u16(bytes: &mut Vec<u8>, value: u16) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

fn put_u32(bytes: &mut Vec<u8>, value: u32) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

fn put_u64(bytes: &mut Vec<u8>, value: u64) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

struct Reader<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], FormatError> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or(FormatError::IntegerOverflow)?;
        let value = self
            .bytes
            .get(self.offset..end)
            .ok_or(FormatError::UnexpectedEof)?;
        self.offset = end;
        Ok(value)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], FormatError> {
        let mut value = [0u8; N];
        value.copy_from_slice(self.take(N)?);
        Ok(value)
    }

    fn u8(&mut self) -> Result<u8, FormatError> {
        Ok(self.array::<1>()?[0])
    }

    fn u16(&mut self) -> Result<u16, FormatError> {
        Ok(u16::from_le_bytes(self.array::<2>()?))
    }

    fn u32(&mut self) -> Result<u32, FormatError> {
        Ok(u32::from_le_bytes(self.array::<4>()?))
    }

    fn u64(&mut self) -> Result<u64, FormatError> {
        Ok(u64::from_le_bytes(self.array::<8>()?))
    }

    fn string(&mut self, len: usize) -> Result<String, FormatError> {
        String::from_utf8(self.take(len)?.to_vec()).map_err(|_| FormatError::InvalidString)
    }

    fn finish(self) -> Result<(), FormatError> {
        if self.offset == self.bytes.len() {
            Ok(())
        } else {
            Err(FormatError::NonCanonical)
        }
    }

    fn remaining(&self) -> usize {
        self.bytes.len() - self.offset
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn file(ino: u64, size: u64, extents: Vec<ChunkExtent>) -> InodeRecord {
        InodeRecord {
            ino,
            kind: InodeKind::File,
            mode: 0o644,
            uid: 0,
            gid: 0,
            size,
            extents,
            children: Vec::new(),
            symlink_target: None,
        }
    }

    fn root(children: Vec<(String, u64)>) -> InodeRecord {
        InodeRecord {
            ino: 1,
            kind: InodeKind::Dir,
            mode: 0o755,
            uid: 0,
            gid: 0,
            size: 0,
            extents: Vec::new(),
            children,
            symlink_target: None,
        }
    }

    fn sb(offset: u64, len: u64) -> PuzzleSuperblock {
        PuzzleSuperblock {
            magic: PUZZLEFS_MAGIC,
            version: PUZZLEFS_VERSION,
            flags: 0,
            manifest_offset: offset,
            manifest_len: len,
            manifest_sha256: [0; 32],
        }
    }

    fn valid_manifest() -> Manifest {
        let mut inodes = BTreeMap::new();
        inodes.insert(1, root(vec![(String::from("data"), 2)]));
        inodes.insert(
            2,
            file(
                2,
                4,
                vec![ChunkExtent {
                    logical_offset: 0,
                    disk_offset: 4096,
                    len: 4,
                    sha256: [7; 32],
                }],
            ),
        );
        Manifest {
            root_ino: 1,
            inodes,
        }
    }

    #[test]
    fn sha256_matches_known_vector() {
        assert_eq!(
            sha256(b"abc"),
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
                0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
                0xf2, 0x00, 0x15, 0xad,
            ]
        );
    }

    #[test]
    fn superblock_is_exactly_64_bytes_and_round_trips() {
        assert_eq!(size_of::<PuzzleSuperblock>(), 64);
        let value = sb(64, 128);
        assert_eq!(PuzzleSuperblock::decode(&value.encode()), Ok(value));
        assert_eq!(value.validate(192), Ok(()));
        assert_eq!(value.validate(191), Err(FormatError::OutOfBounds));
        assert_eq!(value.validate(u64::MAX), Ok(()));
        assert_eq!(
            sb(u64::MAX, 2).validate(u64::MAX),
            Err(FormatError::IntegerOverflow)
        );
        assert_eq!(
            PuzzleSuperblock::decode(&[0; 63]),
            Err(FormatError::NonCanonical)
        );
    }

    #[test]
    fn manifest_round_trip_and_tree_validation() {
        let manifest = valid_manifest();
        let bytes = manifest.encode().unwrap();
        assert_eq!(Manifest::decode(&bytes), Ok(manifest.clone()));
        assert_eq!(manifest.validate(8192), Ok(()));
        let superblock = sb(64, bytes.len() as u64);
        assert_eq!(superblock.validate_manifest(&manifest, 8192), Ok(()));
    }

    #[test]
    fn file_extents_must_cover_size_without_gaps() {
        let mut manifest = valid_manifest();
        manifest.inodes.get_mut(&2).unwrap().size = 5;
        assert_eq!(manifest.validate(8192), Err(FormatError::InvalidExtent));
        manifest.inodes.get_mut(&2).unwrap().size = 4;
        manifest.inodes.get_mut(&2).unwrap().extents[0].logical_offset = 1;
        assert_eq!(manifest.validate(8192), Err(FormatError::InvalidExtent));
    }

    #[test]
    fn metadata_overlap_and_chunk_overlap_are_rejected() {
        let manifest = valid_manifest();
        let bytes = manifest.encode().unwrap();
        let superblock = sb(4096, bytes.len() as u64);
        assert_eq!(
            superblock.validate_manifest(&manifest, 8192),
            Err(FormatError::OutOfBounds)
        );
        let mut overlapping = manifest.clone();
        overlapping.inodes.insert(
            3,
            file(
                3,
                4,
                vec![ChunkExtent {
                    logical_offset: 0,
                    disk_offset: 4098,
                    len: 4,
                    sha256: [8; 32],
                }],
            ),
        );
        overlapping
            .inodes
            .get_mut(&1)
            .unwrap()
            .children
            .push((String::from("other"), 3));
        assert_eq!(overlapping.validate(8192), Err(FormatError::InvalidExtent));
    }

    #[test]
    fn exact_chunk_alias_is_valid_but_digest_mismatch_is_not() {
        let mut manifest = valid_manifest();
        manifest.inodes.insert(
            3,
            file(
                3,
                4,
                vec![ChunkExtent {
                    logical_offset: 0,
                    disk_offset: 4096,
                    len: 4,
                    sha256: [7; 32],
                }],
            ),
        );
        manifest
            .inodes
            .get_mut(&1)
            .unwrap()
            .children
            .push((String::from("dup"), 3));
        assert_eq!(manifest.validate(8192), Ok(()));
        manifest.inodes.get_mut(&3).unwrap().extents[0].sha256 = [9; 32];
        assert_eq!(manifest.validate(8192), Err(FormatError::InvalidExtent));
    }

    #[test]
    fn malformed_graphs_and_names_are_rejected() {
        let mut manifest = valid_manifest();
        manifest
            .inodes
            .get_mut(&1)
            .unwrap()
            .children
            .push((String::from("data"), 2));
        assert_eq!(manifest.validate(8192), Err(FormatError::InvalidChildren));
        let mut manifest = valid_manifest();
        manifest.inodes.get_mut(&1).unwrap().children[0].0 = String::from("../escape");
        assert_eq!(manifest.validate(8192), Err(FormatError::InvalidString));
        let mut manifest = valid_manifest();
        manifest.inodes.get_mut(&1).unwrap().children[0].1 = 99;
        assert_eq!(manifest.validate(8192), Err(FormatError::InvalidGraph));
    }

    #[test]
    fn symlink_size_is_target_byte_length() {
        let mut inodes = BTreeMap::new();
        inodes.insert(1, root(vec![(String::from("link"), 2)]));
        inodes.insert(
            2,
            InodeRecord {
                ino: 2,
                kind: InodeKind::SymLink,
                mode: 0o777,
                uid: 0,
                gid: 0,
                size: 6,
                extents: Vec::new(),
                children: Vec::new(),
                symlink_target: Some(String::from("target")),
            },
        );
        let manifest = Manifest {
            root_ino: 1,
            inodes,
        };
        let bytes = manifest.encode().unwrap();
        assert_eq!(Manifest::decode(&bytes), Ok(manifest.clone()));
        let mut invalid = manifest;
        invalid.inodes.get_mut(&2).unwrap().size = 0;
        assert_eq!(invalid.validate(8192), Err(FormatError::InvalidInode));
    }

    #[test]
    fn decoder_rejects_truncation_and_trailing_bytes() {
        let bytes = valid_manifest().encode().unwrap();
        assert_eq!(
            Manifest::decode(&bytes[..bytes.len() - 1]),
            Err(FormatError::UnexpectedEof)
        );
        let mut with_trailing = bytes;
        with_trailing.push(0);
        assert_eq!(
            Manifest::decode(&with_trailing),
            Err(FormatError::NonCanonical)
        );
    }

    #[test]
    fn extents_covering_is_checked_for_empty_and_overflow_ranges() {
        let record = file(
            2,
            8,
            vec![
                ChunkExtent {
                    logical_offset: 0,
                    disk_offset: 4096,
                    len: 4,
                    sha256: [1; 32],
                },
                ChunkExtent {
                    logical_offset: 4,
                    disk_offset: 4100,
                    len: 4,
                    sha256: [2; 32],
                },
            ],
        );
        assert_eq!(record.extents_covering(3, 2).unwrap().len(), 2);
        assert!(record.extents_covering(0, 0).unwrap().is_empty());
        assert_eq!(
            record.extents_covering(u64::MAX, 1),
            Err(FormatError::IntegerOverflow)
        );
    }
}

#[cfg(any(test, kani))]
#[path = "../tests/three.rs"]
mod three;

#[cfg(kani)]
mod verification {
    use super::*;

    #[kani::proof]
    fn arbitrary_superblock_fields_do_not_panic_or_wrap() {
        let superblock = PuzzleSuperblock {
            magic: kani::any(),
            version: kani::any(),
            flags: kani::any(),
            manifest_offset: kani::any(),
            manifest_len: kani::any(),
            manifest_sha256: kani::any(),
        };
        let disk_size = kani::any();
        let result = superblock.validate(disk_size);
        if result.is_ok() {
            assert!(
                superblock
                    .manifest_offset
                    .checked_add(superblock.manifest_len)
                    .is_some()
            );
            assert!(superblock.manifest_offset + superblock.manifest_len <= disk_size);
        }
    }

    #[cfg(feature = "kani-heap-manifest")]
    #[kani::proof]
    #[kani::unwind(4)]
    fn bounded_manifest_validation_does_not_panic_or_wrap() {
        let root = InodeRecord {
            ino: 1,
            kind: InodeKind::Dir,
            mode: 0o755,
            uid: 0,
            gid: 0,
            size: 0,
            extents: Vec::new(),
            children: Vec::new(),
            symlink_target: None,
        };
        let manifest = Manifest {
            root_ino: 1,
            inodes: BTreeMap::from([(1, root)]),
        };
        let disk_size = kani::any();
        let result = manifest.validate(disk_size);
        if result.is_ok() {
            assert!(disk_size >= SUPERBLOCK_SIZE as u64);
        }
    }

    #[kani::proof]
    fn arbitrary_extent_fields_do_not_panic_or_wrap() {
        let extent = ChunkExtent {
            logical_offset: kani::any(),
            disk_offset: kani::any(),
            len: kani::any(),
            sha256: [0; 32],
        };
        let expected_logical_offset = kani::any();
        let disk_size = kani::any();
        let reserved = Some((kani::any(), kani::any()));
        if let Ok((logical_end, disk_end)) =
            validate_extent(&extent, expected_logical_offset, disk_size, reserved)
        {
            assert_eq!(extent.logical_offset, expected_logical_offset);
            assert!(extent.len > 0 && extent.len <= MAX_CHUNK_LEN);
            assert_eq!(
                extent.logical_offset.checked_add(u64::from(extent.len)),
                Some(logical_end)
            );
            assert_eq!(
                extent.disk_offset.checked_add(u64::from(extent.len)),
                Some(disk_end)
            );
            assert!(extent.disk_offset >= SUPERBLOCK_SIZE as u64);
            assert!(disk_end <= disk_size);
        }
    }

    #[kani::proof]
    #[kani::unwind(4)]
    fn extents_covering_never_returns_an_invalid_slice() {
        let first_offset: u64 = kani::any();
        let first_len: u32 = kani::any();
        let second_offset: u64 = kani::any();
        let second_len: u32 = kani::any();
        let offset: u64 = kani::any();
        let len: u64 = kani::any();
        let record = InodeRecord {
            ino: 1,
            kind: InodeKind::File,
            mode: 0,
            uid: 0,
            gid: 0,
            size: 0,
            extents: alloc::vec![
                ChunkExtent {
                    logical_offset: first_offset,
                    disk_offset: 64,
                    len: first_len,
                    sha256: [0; 32]
                },
                ChunkExtent {
                    logical_offset: second_offset,
                    disk_offset: 128,
                    len: second_len,
                    sha256: [0; 32]
                },
            ],
            children: Vec::new(),
            symlink_target: None,
        };
        if let Ok(selected) = record.extents_covering(offset, len) {
            assert!(selected.len() <= record.extents.len());
        }
    }
}
