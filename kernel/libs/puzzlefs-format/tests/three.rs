// SPDX-License-Identifier: MPL-2.0
#![deny(unsafe_code)]
//! The fixed-array model calls the production extent code. Native tests
//! compare it with Manifest::validate over every graph in the bounded domain
//! and a matrix of layout boundaries.
use super::*;

const FILE: u8 = InodeKind::File as u8;
const DIR: u8 = InodeKind::Dir as u8;
const LINK: u8 = InodeKind::SymLink as u8;

#[derive(Clone, Copy)]
struct Node {
    kind: u8,
    children: [u8; 3], // nonzero prefix: 1..3 valid IDs, 4 dangling
}

#[derive(Clone, Copy)]
struct Record {
    size: u64,
    logical: u64,
    physical: u64,
    len: u32,
    present: bool,
}

// Check incoming edges and walk from root. The production map keys are
// represented by the fixed indices 0..=2 plus one.
fn tree(nodes: &[Node; 3]) -> bool {
    if nodes[0].kind != DIR {
        return false;
    }
    // One bit per inode. Scan each edge exactly once, rejecting parents
    // of the root, duplicate parents and unknown targets before traversal.
    let mut parented = 0u8;
    let mut edges = [0u8; 3];
    for i in 0..3 {
        for id in nodes[i].children {
            let bit = match id {
                0 => break,
                2 => 0b010,
                3 => 0b100,
                _ => return false,
            };
            if nodes[i].kind != DIR || parented & bit != 0 {
                return false;
            }
            parented |= bit;
            edges[i] |= bit;
        }
    }
    // Breadth-first reachability from inode 1. With three nodes every
    // reachable node has a simple path of at most two edges. A disconnected
    // cycle cannot contribute any bits to the second frontier.
    let first = edges[0];
    let second = (if first & 0b010 != 0 { edges[1] } else { 0 })
        | (if first & 0b100 != 0 { edges[2] } else { 0 });
    (first | second) == 0b110
}

// Independent accepted shapes are the fork in both name orders and two chains.
fn expected_tree(n: &[Node; 3]) -> bool {
    let [a, b, c] = *n;
    let empty = [0, 0, 0];
    a.kind == DIR
        && (((a.children == [2, 3, 0] || a.children == [3, 2, 0])
            && b.children == empty
            && c.children == empty)
            || (a.children == [2, 0, 0]
                && b.kind == DIR
                && b.children == [3, 0, 0]
                && c.children == empty)
            || (a.children == [3, 0, 0]
                && c.kind == DIR
                && c.children == [2, 0, 0]
                && b.children == empty))
}

fn extent(r: Record, tag: u8) -> ChunkExtent {
    ChunkExtent {
        logical_offset: r.logical,
        disk_offset: r.physical,
        len: r.len,
        sha256: [tag; 32],
    }
}

// Directly invoke the unmodified production arithmetic. The alias predicate
// depends only on digest equality, represented by one symbolic bit.
fn layout(kinds: [u8; 3], sizes: [Record; 3], disk: u64, equal_digest: bool) -> bool {
    if disk < SUPERBLOCK_SIZE as u64 || kinds[0] != DIR {
        return false;
    }
    let mut previous: Option<(u64, u64)> = None;
    for i in 0..3 {
        let r = sizes[i];
        match kinds[i] {
            DIR => {
                if r.present || r.size != 0 {
                    return false;
                }
            }
            LINK => {
                if r.present || r.size != 1 {
                    return false;
                }
            } // target "s"
            FILE if !r.present => {
                if r.size != 0 {
                    return false;
                }
            }
            FILE => {
                let Ok((size, end)) = validate_extent(&extent(r, 0), 0, disk, None) else {
                    return false;
                };
                if size != r.size {
                    return false;
                }
                if let Some((lo, hi)) = previous
                    && ranges_overlap(lo, hi, r.physical, end)
                    && !(lo == r.physical && hi == end && equal_digest)
                {
                    return false;
                }
                previous = Some((r.physical, end));
            }
            _ => return false,
        }
    }
    true
}

fn expected_layout(kinds: [u8; 3], records: [Record; 3], disk: u64, same: bool) -> bool {
    if disk < 64 || kinds[0] != DIR {
        return false;
    }
    for i in 0..3 {
        let r = records[i];
        if r.present {
            if kinds[i] != FILE
                || r.logical != 0
                || r.physical < 64
                || r.len == 0
                || r.len > 65536
                || u64::from(r.len) != r.size
                || u128::from(r.physical) + u128::from(r.len) > u128::from(disk)
            {
                return false;
            }
        } else if r.size != u64::from(kinds[i] == LINK) {
            return false;
        }
    }
    let a = records[1];
    let b = records[2];
    !a.present
        || !b.present
        || (a.physical == b.physical && a.len == b.len && same)
        || (u128::from(a.physical) + u128::from(a.len) <= u128::from(b.physical))
        || (u128::from(b.physical) + u128::from(b.len) <= u128::from(a.physical))
}

#[cfg(kani)]
fn symbolic_node() -> Node {
    let kind = kani::any::<u8>();
    kani::assume(kind <= LINK);
    let children: [u8; 3] = kani::any();
    for i in 0..3 {
        kani::assume(children[i] <= 4);
        if i > 0 && children[i - 1] == 0 {
            kani::assume(children[i] == 0);
        }
    }
    Node { kind, children }
}

#[cfg(kani)]
fn symbolic_record() -> Record {
    let len = kani::any::<u32>();
    kani::assume(len <= 65537);
    Record {
        size: kani::any(),
        logical: kani::any(),
        physical: kani::any(),
        len,
        present: kani::any(),
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn three_inode_topology() {
    let nodes = [symbolic_node(), symbolic_node(), symbolic_node()];
    assert_eq!(tree(&nodes), expected_tree(&nodes));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn three_inode_layout() {
    let kinds: [u8; 3] = kani::any();
    for k in kinds {
        kani::assume(k <= LINK);
    }
    let records = [symbolic_record(), symbolic_record(), symbolic_record()];
    let disk = kani::any();
    let same = kani::any();
    assert_eq!(
        layout(kinds, records, disk, same),
        expected_layout(kinds, records, disk, same)
    );
}

#[cfg(test)]
mod compare {
    use alloc::vec;

    use super::*;
    fn options() -> Vec<Node> {
        let mut result = Vec::new();
        for k in [FILE, DIR, LINK] {
            for a in 0..=4 {
                for b in 0..=4 {
                    for c in 0..=4 {
                        if (a == 0 && b != 0) || (b == 0 && c != 0) {
                            continue;
                        }
                        result.push(Node {
                            kind: k,
                            children: [a, b, c],
                        });
                    }
                }
            }
        }
        assert_eq!(result.len(), 255);
        result
    }

    fn set(m: &mut Manifest, ino: u64, n: Node) {
        let r = m.inodes.get_mut(&ino).unwrap();
        r.kind = match n.kind {
            FILE => InodeKind::File,
            DIR => InodeKind::Dir,
            LINK => InodeKind::SymLink,
            _ => unreachable!(),
        };
        r.size = u64::from(n.kind == LINK);
        r.symlink_target = (n.kind == LINK).then(|| String::from("s"));
        r.children.clear();
        for (i, &c) in n.children.iter().enumerate() {
            if c == 0 {
                break;
            }
            r.children
                .push((String::from(["a", "b", "c"][i]), u64::from(c)));
        }
    }

    fn manifest() -> Manifest {
        Manifest {
            root_ino: 1,
            inodes: (1..=3)
                .map(|ino| {
                    (
                        ino,
                        InodeRecord {
                            ino,
                            kind: InodeKind::Dir,
                            mode: 0o755,
                            uid: 0,
                            gid: 0,
                            size: 0,
                            extents: vec![],
                            children: vec![],
                            symlink_target: None,
                        },
                    )
                })
                .collect(),
        }
    }

    #[test]
    fn three_inode_all_topologies_against_manifest() {
        let mut m = manifest();
        let opts = options();
        let mut checked = 0usize;
        let mut accepted = 0usize;
        for &a in &opts {
            set(&mut m, 1, a);
            for &b in &opts {
                set(&mut m, 2, b);
                for &c in &opts {
                    set(&mut m, 3, c);
                    let nodes = [a, b, c];
                    let answer = m.validate(64).is_ok();
                    assert_eq!(answer, tree(&nodes));
                    assert_eq!(answer, expected_tree(&nodes));
                    checked += 1;
                    accepted += usize::from(answer);
                }
            }
        }
        assert_eq!((checked, accepted), (16_581_375, 24));
        std::println!("checked {checked} graph/kind combinations, {accepted} accepted");
    }

    #[test]
    fn three_inode_disk_boundaries_against_manifest() {
        let mut m = manifest();
        set(
            &mut m,
            1,
            Node {
                kind: DIR,
                children: [2, 3, 0],
            },
        );
        for ino in 2..=3 {
            set(
                &mut m,
                ino,
                Node {
                    kind: FILE,
                    children: [0; 3],
                },
            );
        }
        let root = Record {
            size: 0,
            logical: 0,
            physical: 0,
            len: 0,
            present: false,
        };
        let mut checked = 0usize;
        for a in [63, 64, 65, 4096, 65536, u64::MAX - 65536, u64::MAX] {
            for b in [63, 64, 65, 4096, 65536, u64::MAX - 65536, u64::MAX] {
                for la in [0, 1, 2, 4096, 65536, 65537] {
                    for lb in [0, 1, 2, 4096, 65536, 65537] {
                        for same in [true, false] {
                            let file = |physical, len| Record {
                                size: u64::from(len),
                                logical: 0,
                                physical,
                                len,
                                present: true,
                            };
                            let r = [root, file(a, la), file(b, lb)];
                            for i in [1, 2] {
                                let dst = m.inodes.get_mut(&((i + 1) as u64)).unwrap();
                                dst.size = r[i].size;
                                dst.extents = vec![extent(r[i], u8::from(i == 2 && !same))];
                            }
                            for disk in [0, 63, 64, 65, 128, 4096, 65537, u64::MAX] {
                                let valid = m.validate(disk).is_ok();
                                assert_eq!(valid, layout([DIR, FILE, FILE], r, disk, same));
                                assert_eq!(
                                    valid,
                                    expected_layout([DIR, FILE, FILE], r, disk, same)
                                );
                                checked += 1;
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(checked, 28224);
        std::println!("checked {checked} two-file layouts");
    }
    extern crate std;
}

// Compose the two properties with the same symbolic kind for every node.
// Keeping the disk-size check separate from the edges mirrors validation.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn three_inode_joint() {
    let nodes = [symbolic_node(), symbolic_node(), symbolic_node()];
    let kinds = [nodes[0].kind, nodes[1].kind, nodes[2].kind];
    let records = [symbolic_record(), symbolic_record(), symbolic_record()];
    let disk = kani::any();
    let same = kani::any();
    let actual_tree = tree(&nodes);
    let actual_layout = layout(kinds, records, disk, same);
    let expected_topology = expected_tree(&nodes);
    let expected_layout = expected_layout(kinds, records, disk, same);
    assert_eq!(actual_tree, expected_topology);
    assert_eq!(actual_layout, expected_layout);
    let actual = actual_tree && actual_layout;
    let expected = expected_topology && expected_layout;
    assert_eq!(actual, expected);
    kani::cover!(
        actual
            && records[1].present
            && records[2].present
            && records[1].physical == records[2].physical,
        "valid deduplicated files"
    );
    kani::cover!(actual && nodes[1].children[0] == 3, "valid chain");
    kani::cover!(
        !actual
            && expected_topology
            && records[1].present
            && records[2].present
            && records[1].physical == records[2].physical
            && !same,
        "denied conflicting file layout"
    );
}
