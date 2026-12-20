use std::collections::BTreeMap;

use vsqlite_core::{Error, IoError, PageNo, PageSlotId, Pager, PagerError, TxMode};
use vsqlite_vfs::SimDisk;
use vsqlite_vfs::sim::SimOperation;

const PAGE_SIZE: usize = 16;
const PAGES: u32 = 20;

fn page(number: u32) -> PageNo {
    PageNo::new(number).unwrap()
}

fn disk_with_pages() -> SimDisk {
    let mut bytes = Vec::new();
    for number in 1..=PAGES {
        bytes.extend((0..PAGE_SIZE).map(|i| (number as u8).wrapping_mul(17).wrapping_add(i as u8)));
    }
    SimDisk::with_bytes(bytes)
}

fn oracle() -> BTreeMap<PageNo, Vec<u8>> {
    (1..=PAGES)
        .map(|number| {
            (
                page(number),
                (0..PAGE_SIZE)
                    .map(|i| (number as u8).wrapping_mul(17).wrapping_add(i as u8))
                    .collect(),
            )
        })
        .collect()
}

fn update(number: u32, step: u64) -> Vec<u8> {
    (0..PAGE_SIZE)
        .map(|i| (number as u8).wrapping_mul(31).wrapping_add(step as u8).wrapping_add(i as u8))
        .collect()
}

#[test]
fn eviction_and_rollback_match_btree_oracle() {
    for capacity in 2..=4 {
        for seed in [0, 1, 7, 99] {
            let disk = disk_with_pages();
            let original_disk = disk.logical_bytes().unwrap();
            let mut expected = oracle();
            let mut pager = Pager::new(disk, PAGE_SIZE, capacity).unwrap();
            let mut random: u64 = seed | 1;

            for step in 0..300u64 {
                random = random
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let number = (random as u32 % PAGES) + 1;
                match random >> 62 {
                    0 => {
                        if pager.mode() != TxMode::Write {
                            pager.begin_write().unwrap();
                        }
                        let value = update(number, step);
                        match pager.write_page(page(number), &value) {
                            Ok(id) => {
                                assert_eq!(pager.page_bytes(id).unwrap(), value);
                                expected.insert(page(number), value);
                                pager.unpin(id).unwrap();
                            }
                            Err(PagerError::CacheFull) => assert!(pager.cache().all_dirty()),
                            Err(error) => panic!("unexpected write failure: {error:?}"),
                        }
                    }
                    1 | 2 => {
                        if pager.mode() == TxMode::Idle {
                            pager.begin_read().unwrap();
                        }
                        match pager.read_page(page(number)) {
                            Ok(id) => {
                                assert_eq!(pager.page_bytes(id).unwrap(), expected[&page(number)]);
                                pager.unpin(id).unwrap();
                            }
                            Err(PagerError::CacheFull) => assert!(expected.len() >= capacity),
                            Err(error) => panic!("unexpected read failure: {error:?}"),
                        }
                    }
                    _ => {
                        if pager.mode() != TxMode::Idle {
                            pager.rollback().unwrap();
                            expected = oracle();
                        }
                    }
                }

                for number in 1..=PAGES {
                    if pager.mode() != TxMode::Idle {
                        match pager.read_page(page(number)) {
                            Ok(id) => {
                                assert_eq!(pager.page_bytes(id).unwrap(), expected[&page(number)]);
                                pager.unpin(id).unwrap();
                            }
                            Err(PagerError::CacheFull) => {}
                            Err(error) => panic!("verification read failed: {error:?}"),
                        }
                    }
                }
                assert_eq!(pager.file().logical_bytes().unwrap(), original_disk);
            }
        }
    }
}

#[test]
fn pinned_pages_block_eviction_without_changing_cache() {
    let mut pager = Pager::new(disk_with_pages(), PAGE_SIZE, 2).unwrap();
    pager.begin_read().unwrap();
    let first = pager.read_page(page(1)).unwrap();
    let second = pager.read_page(page(2)).unwrap();
    let before: Vec<_> = (0..2)
        .map(|index| pager.cache().slot(PageSlotId(index, 1)).unwrap().clone())
        .collect();
    assert_eq!(pager.read_page(page(3)), Err(PagerError::CacheFull));
    for (index, slot) in before.into_iter().enumerate() {
        assert_eq!(pager.cache().slot(PageSlotId(index, 1)), Some(&slot));
    }
    pager.unpin(first).unwrap();
    pager.unpin(second).unwrap();
    let third = pager.read_page(page(3)).unwrap();
    assert_eq!(third.0, first.0);
    assert_ne!(third, first);
    assert_eq!(pager.unpin(first), Err(PagerError::PageNotCached));
    assert_eq!(pager.page_bytes(second).unwrap(), oracle()[&page(2)]);
}

#[test]
fn rollback_restores_clean_snapshot_and_disk() {
    let mut pager = Pager::new(disk_with_pages(), PAGE_SIZE, 4).unwrap();
    let original = pager.file().logical_bytes().unwrap();
    pager.begin_read().unwrap();
    let id = pager.read_page(page(1)).unwrap();
    assert_eq!(pager.page_bytes(id).unwrap(), oracle()[&page(1)]);
    pager.unpin(id).unwrap();
    pager.begin_write().unwrap();
    for number in 2..=4 {
        let id = pager.write_page(page(number), &update(number, 12)).unwrap();
        assert!(pager.cache().slot(id).unwrap().is_dirty());
        pager.unpin(id).unwrap();
    }
    pager.rollback().unwrap();
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(pager.file().logical_bytes().unwrap(), original);
    for number in 2..=4 {
        assert_eq!(pager.page_bytes(PageSlotId(number as usize - 1, 1)), Err(PagerError::PageNotCached));
    }
    pager.begin_read().unwrap();
    for number in 1..=4 {
        let id = pager.read_page(page(number)).unwrap();
        assert_eq!(pager.page_bytes(id).unwrap(), oracle()[&page(number)]);
        pager.unpin(id).unwrap();
    }
}

#[test]
fn transaction_and_io_errors_are_explicit_and_non_destructive() {
    let mut pager = Pager::new(disk_with_pages(), PAGE_SIZE, 2).unwrap();
    let id = PageSlotId(0, 0);
    assert_eq!(pager.rollback(), Err(PagerError::NoTransaction));
    assert_eq!(pager.read_page(page(1)), Err(PagerError::NoTransaction));
    assert_eq!(pager.write_page(page(1), &[0; PAGE_SIZE]), Err(PagerError::NoTransaction));
    assert!(matches!(Pager::new(SimDisk::new(), 0, 2), Err(PagerError::InvalidPageSize)));
    assert_eq!(PageNo::new(0), Err(PagerError::InvalidPageNo));

    pager.begin_read().unwrap();
    assert_eq!(pager.write_page(page(1), &[0; PAGE_SIZE]), Err(PagerError::ReadOnlyTransaction));
    pager.begin_write().unwrap();
    assert_eq!(pager.begin_write(), Err(PagerError::TransactionActive));
    assert_eq!(pager.write_page(page(1), &[0; PAGE_SIZE - 1]), Err(PagerError::InvalidPageData));
    pager.rollback().unwrap();
    assert_eq!(pager.unpin(id), Err(PagerError::PageNotCached));
    assert_eq!(pager.page_bytes(PageSlotId(99, 0)), Err(PagerError::PageNotCached));

    pager.begin_read().unwrap();
    pager.file_mut().inject_failure(SimOperation::ReadAt);
    let before = pager.cache().clone();
    assert_eq!(pager.read_page(page(1)), Err(PagerError::Io(Error::Io(IoError::Injected))));
    assert_eq!(pager.cache(), &before);
}
