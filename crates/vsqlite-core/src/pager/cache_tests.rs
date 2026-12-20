use super::cache::{test_slot, PageCache};
use super::{PageNo, PageSlotId, PagerError};
use alloc::vec;

#[test]
fn rejects_zero_capacity_and_out_of_range_handles() {
    assert!(matches!(PageCache::new(0), Err(PagerError::ZeroCapacity)));
    let mut cache = PageCache::new(2).unwrap();
    assert_eq!(cache.capacity(), 2);
    assert_eq!(cache.bytes(PageSlotId(2, 0)), Err(PagerError::PageNotCached));
    assert_eq!(cache.unpin(PageSlotId(0, 0)), Err(PagerError::PageNotCached));
}

#[test]
fn chooses_empty_then_lru_and_refuses_pinned_or_dirty_slots() {
    let mut cache = PageCache::new(3).unwrap();
    assert_eq!(cache.victim(), Ok(PageSlotId(0, 0)));
    for (index, page) in [1, 2, 3].into_iter().enumerate() {
        let id = cache
            .load(PageSlotId(index, 0), PageNo::new(page).unwrap(), vec![0; 8])
            .unwrap();
        cache.unpin(id).unwrap();
    }
    cache.set_age_for_test(PageSlotId(0, 1), 3);
    cache.set_age_for_test(PageSlotId(1, 1), 1);
    cache.set_age_for_test(PageSlotId(2, 1), 2);
    assert_eq!(cache.victim(), Ok(PageSlotId(1, 1)));
    cache.pin(PageSlotId(1, 1)).unwrap();
    assert_eq!(cache.victim(), Ok(PageSlotId(2, 1)));
    cache.pin(PageSlotId(2, 1)).unwrap();
    assert_eq!(cache.victim(), Ok(PageSlotId(0, 1)));
    cache.pin(PageSlotId(0, 1)).unwrap();
    assert_eq!(cache.victim(), Err(PagerError::CacheFull));
}

#[test]
fn dirty_slots_are_never_victims() {
    let mut cache = PageCache::for_test(vec![
        test_slot(Some(1), 4, true, 0),
        test_slot(Some(2), 4, false, 1),
    ]);
    assert_eq!(cache.victim(), Err(PagerError::CacheFull));
    assert_eq!(cache.unpin(PageSlotId(1, 0)), Ok(()));
    assert_eq!(cache.victim(), Ok(PageSlotId(1, 0)));
    assert_eq!(cache.unpin(PageSlotId(1, 0)), Err(PagerError::NotPinned));
}
