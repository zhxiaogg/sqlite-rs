use alloc::vec::Vec;
#[cfg(test)]
use alloc::vec;

use super::{PageNo, PageSlotId, PagerError};

/// One fixed-size cache slot. Empty slots have no page number or byte buffer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PageSlot {
    pub(crate) page_no: Option<PageNo>,
    pub(crate) bytes: Vec<u8>,
    pub(crate) dirty: bool,
    pub(crate) pin_count: u32,
    pub(crate) age: u64,
    pub(crate) generation: u64,
}

impl PageSlot {
    fn empty() -> Self {
        Self {
            page_no: None,
            bytes: Vec::new(),
            dirty: false,
            pin_count: 0,
            age: 0,
            generation: 0,
        }
    }

    /// The cached page number, or `None` for an empty slot.
    pub fn page_no(&self) -> Option<PageNo> {
        self.page_no
    }

    /// The cached page bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Whether this slot contains an uncommitted write.
    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    /// Number of outstanding handles for this slot.
    pub fn pin_count(&self) -> u32 {
        self.pin_count
    }
}

/// Fixed-capacity page storage addressed by stable numeric slot indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PageCache {
    slots: Vec<PageSlot>,
    clock: u64,
}

impl PageCache {
    /// Allocates exactly `capacity` empty slots.
    pub fn new(capacity: usize) -> Result<Self, PagerError> {
        if capacity == 0 {
            return Err(PagerError::ZeroCapacity);
        }
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(capacity)
            .map_err(|_| PagerError::CacheFull)?;
        slots.resize(capacity, PageSlot::empty());
        Ok(Self { slots, clock: 0 })
    }

    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Returns whether every arena slot contains an uncommitted write.
    pub fn all_dirty(&self) -> bool {
        self.slots.iter().all(|slot| slot.page_no.is_some() && slot.dirty)
    }

    /// Resolves a generation-checked handle. A stale handle returns `None`.
    pub fn slot(&self, id: PageSlotId) -> Option<&PageSlot> {
        match self.slots.get(id.0) {
            Some(slot) if slot.generation == id.1 => Some(slot),
            _ => None,
        }
    }

    fn slot_mut(&mut self, id: PageSlotId) -> Option<&mut PageSlot> {
        match self.slots.get_mut(id.0) {
            Some(slot) if slot.generation == id.1 => Some(slot),
            _ => None,
        }
    }

    pub(crate) fn find(&self, page_no: PageNo) -> Option<PageSlotId> {
        let mut index = 0;
        while index < self.slots.len() {
            if let Some(slot) = self.slots.get(index) {
                if slot.page_no == Some(page_no) {
                    return Some(PageSlotId(index, slot.generation));
                }
            }
            index += 1;
        }
        None
    }

    pub(crate) fn bytes(&self, id: PageSlotId) -> Result<&[u8], PagerError> {
        let slot = self.slot(id).ok_or(PagerError::PageNotCached)?;
        if slot.page_no.is_some() {
            Ok(&slot.bytes)
        } else {
            Err(PagerError::PageNotCached)
        }
    }

    /// Touches LRU clock for `id` and returns a zero-copy borrowed slice to the cached page
    /// without altering `pin_count`.
    pub(crate) fn bytes_ref_lru(&mut self, id: PageSlotId) -> Result<&[u8], PagerError> {
        let clock = self.clock.wrapping_add(1);
        let slot = self.slots.get_mut(id.0).ok_or(PagerError::PageNotCached)?;
        if slot.generation != id.1 || slot.page_no.is_none() {
            return Err(PagerError::PageNotCached);
        }
        slot.age = clock;
        self.clock = clock;
        Ok(&slot.bytes)
    }

    /// Marks `id` dirty, touches LRU clock, and returns a mutable slice to the cached page
    /// for in-place mutation without altering `pin_count`.
    pub(crate) fn bytes_mut_dirty(
        &mut self,
        id: PageSlotId,
        page_no: PageNo,
    ) -> Result<&mut [u8], PagerError> {
        let clock = self.clock.wrapping_add(1);
        let slot = self.slots.get_mut(id.0).ok_or(PagerError::PageNotCached)?;
        if slot.generation != id.1 || slot.page_no != Some(page_no) {
            return Err(PagerError::PageNotCached);
        }
        slot.dirty = true;
        slot.age = clock;
        self.clock = clock;
        Ok(&mut slot.bytes)
    }

    pub(crate) fn pin(&mut self, id: PageSlotId) -> Result<(), PagerError> {
        let clock = self.clock.wrapping_add(1);
        let slot = self.slot_mut(id).ok_or(PagerError::PageNotCached)?;
        if slot.page_no.is_none() {
            return Err(PagerError::PageNotCached);
        }
        slot.pin_count = slot
            .pin_count
            .checked_add(1)
            .ok_or(PagerError::PinOverflow)?;
        slot.age = clock;
        self.clock = clock;
        Ok(())
    }

    pub(crate) fn unpin(&mut self, id: PageSlotId) -> Result<(), PagerError> {
        let slot = self.slot_mut(id).ok_or(PagerError::PageNotCached)?;
        if slot.page_no.is_none() {
            return Err(PagerError::PageNotCached);
        }
        slot.pin_count = slot
            .pin_count
            .checked_sub(1)
            .ok_or(PagerError::NotPinned)?;
        Ok(())
    }

    /// Selects an empty slot, then the least recently used clean, unpinned slot.
    pub(crate) fn victim(&self) -> Result<PageSlotId, PagerError> {
        let mut index = 0;
        let mut candidate: Option<(PageSlotId, u64)> = None;
        while index < self.slots.len() {
            if let Some(slot) = self.slots.get(index) {
                if slot.page_no.is_none() {
                    return Ok(PageSlotId(index, slot.generation));
                }
                if !slot.dirty && slot.pin_count == 0 {
                    let replace = match candidate {
                        None => true,
                        Some((_, age)) => slot.age < age,
                    };
                    if replace {
                        candidate = Some((PageSlotId(index, slot.generation), slot.age));
                    }
                }
            }
            index += 1;
        }
        match candidate {
            Some((id, _)) => Ok(id),
            None => Err(PagerError::CacheFull),
        }
    }

    /// Replaces a selected clean, unpinned victim and returns its new handle.
    pub(crate) fn load(
        &mut self,
        id: PageSlotId,
        page_no: PageNo,
        bytes: Vec<u8>,
    ) -> Result<PageSlotId, PagerError> {
        let clock = self.clock.wrapping_add(1);
        let slot = self
            .slots
            .get_mut(id.0)
            .ok_or(PagerError::PageNotCached)?;
        if slot.dirty || slot.pin_count != 0 {
            return Err(PagerError::CacheFull);
        }
        let generation = slot.generation.wrapping_add(1);
        *slot = PageSlot {
            page_no: Some(page_no),
            bytes,
            dirty: false,
            pin_count: 1,
            age: clock,
            generation,
        };
        self.clock = clock;
        Ok(PageSlotId(id.0, generation))
    }

    pub(crate) fn write(
        &mut self,
        id: PageSlotId,
        page_no: PageNo,
        bytes: Vec<u8>,
    ) -> Result<(), PagerError> {
        let clock = self.clock.wrapping_add(1);
        let slot = self.slot_mut(id).ok_or(PagerError::PageNotCached)?;
        if slot.page_no != Some(page_no) {
            return Err(PagerError::PageNotCached);
        }
        if slot.pin_count == u32::MAX {
            return Err(PagerError::PinOverflow);
        }
        slot.bytes = bytes;
        slot.dirty = true;
        slot.pin_count += 1;
        slot.age = clock;
        self.clock = clock;
        Ok(())
    }

    /// Collects all dirty resident pages sorted in ascending deterministic [`PageNo`] order.
    pub(crate) fn dirty_pages(&self) -> Vec<(PageNo, &[u8])> {
        let mut dirty: Vec<(PageNo, &[u8])> = Vec::new();
        let mut index = 0usize;
        while index < self.slots.len() {
            if let Some(slot) = self.slots.get(index) {
                if slot.dirty {
                    if let Some(page_no) = slot.page_no {
                        dirty.push((page_no, &slot.bytes));
                    }
                }
            }
            index += 1;
        }
        dirty.sort_by_key(|(page_no, _)| *page_no);
        dirty
    }

    /// Marks every cached slot clean after a durable WAL commit.
    pub(crate) fn clear_dirty(&mut self) {
        let mut index = 0usize;
        while index < self.slots.len() {
            if let Some(slot) = self.slots.get_mut(index) {
                slot.dirty = false;
            }
            index += 1;
        }
    }

    #[cfg(test)]
    #[allow(dead_code)]
    fn touch(&mut self, id: PageSlotId) {
        self.clock = self.clock.wrapping_add(1);
        if let Some(slot) = self.slots.get_mut(id.0) {
            slot.age = self.clock;
        }
    }

    #[cfg(test)]
    pub(crate) fn for_test(slots: Vec<PageSlot>) -> Self {
        Self { slots, clock: 0 }
    }

    #[cfg(test)]
    pub(crate) fn set_age_for_test(&mut self, id: PageSlotId, age: u64) {
        if let Some(slot) = self.slots.get_mut(id.0) {
            slot.age = age;
        }
    }
}

#[cfg(test)]
pub(crate) fn test_slot(
    page_no: Option<u32>,
    page_size: usize,
    dirty: bool,
    pin_count: u32,
) -> PageSlot {
    PageSlot {
        page_no: page_no.and_then(|n| PageNo::new(n).ok()),
        bytes: if page_no.is_some() {
            vec![0; page_size]
        } else {
            Vec::new()
        },
        dirty,
        pin_count,
        age: 0,
        generation: 0,
    }
}
