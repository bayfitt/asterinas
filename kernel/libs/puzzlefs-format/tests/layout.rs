// SPDX-License-Identifier: MPL-2.0

//! Compare the complete, populated manifest validator to independent wide arithmetic.
use std::collections::BTreeMap;

use puzzlefs_format::{ChunkExtent, InodeKind, InodeRecord, Manifest};

#[test]
fn populated_manifest_boundary_matrix() {
    let root = InodeRecord {
        ino: 1,
        kind: InodeKind::Dir,
        mode: 0o755,
        uid: 0,
        gid: 0,
        size: 0,
        extents: vec![],
        children: vec![("file".into(), 2)],
        symlink_target: None,
    };
    let file = InodeRecord {
        ino: 2,
        kind: InodeKind::File,
        mode: 0o644,
        uid: 0,
        gid: 0,
        size: 0,
        extents: vec![ChunkExtent {
            logical_offset: 0,
            disk_offset: 0,
            len: 1,
            sha256: [1; 32],
        }],
        children: vec![],
        symlink_target: None,
    };
    let mut manifest = Manifest {
        root_ino: 1,
        inodes: BTreeMap::from([(1, root), (2, file)]),
    };
    let bounds = [
        0,
        1,
        63,
        64,
        65,
        512,
        4095,
        4096,
        65535,
        65536,
        65537,
        1 << 32,
        1 << 63,
        u64::MAX - 65536,
        u64::MAX - 1,
        u64::MAX,
    ];
    let mut accepted = 0;
    let mut total = 0;
    for logical in bounds {
        for physical in bounds {
            for len in [
                0,
                1,
                2,
                63,
                64,
                511,
                512,
                4096,
                65535,
                65536,
                65537,
                u32::MAX,
            ] {
                for size in [u64::from(len), u64::from(len) + 1, u64::MAX] {
                    let file = manifest.inodes.get_mut(&2).unwrap();
                    file.size = size;
                    file.extents[0] = ChunkExtent {
                        logical_offset: logical,
                        disk_offset: physical,
                        len,
                        sha256: [1; 32],
                    };
                    for disk in bounds {
                        let valid = logical == 0
                            && size == u64::from(len)
                            && (1..=65536).contains(&len)
                            && physical >= 64
                            && u128::from(physical) + u128::from(len) <= u128::from(disk);
                        assert_eq!(
                            manifest.validate(disk).is_ok(),
                            valid,
                            "logical={logical} physical={physical} len={len} size={size} disk={disk}"
                        );
                        accepted += usize::from(valid);
                        total += 1;
                    }
                }
            }
        }
    }
    assert!(accepted > 0 && accepted < total);
    assert_eq!(total, 147_456);
}
