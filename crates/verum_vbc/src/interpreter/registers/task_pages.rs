use super::MAX_SIZE;
use std::ops::Range;
use verum_common::List;

// Register references encode a physical slot in 24 bits. Keep those slots
// stable when another task grows its logical call stack or reuses a page.
const PAGE_SIZE: usize = 64;

#[derive(Debug, Default)]
pub(in crate::interpreter) struct TaskRegisters {
    pub(super) pages: List<u32>,
    pub(super) top: usize,
}

#[derive(Debug)]
pub(super) struct RegisterPages {
    pub(super) active: List<u32>,
    live_slots: List<u8>,
    free: List<u32>,
}

impl RegisterPages {
    pub(super) fn from_root(top: usize) -> Self {
        let count = top.div_ceil(PAGE_SIZE);
        Self {
            active: (0..count as u32).collect(),
            live_slots: (0..count)
                .map(|p| (top - p * PAGE_SIZE).min(PAGE_SIZE) as u8)
                .collect(),
            free: List::new(),
        }
    }

    // Active and free pages can serve this stack. Other tasks retain
    // whole physical pages even when their final page is partially used.
    #[inline]
    pub(super) fn active_limit(&self) -> usize {
        let suspended = self.live_slots.len() - self.free.len() - self.active.len();
        MAX_SIZE - suspended * PAGE_SIZE
    }

    pub(super) fn reserve(&mut self, top: usize) -> Result<usize, usize> {
        let count = top.div_ceil(PAGE_SIZE);
        let added = count - self.active.len();
        let allocated = self.live_slots.len() + added.saturating_sub(self.free.len());
        if allocated > MAX_SIZE / PAGE_SIZE {
            return Err(allocated * PAGE_SIZE);
        }
        if added > 0
            && let Some(&last) = self.active.last()
        {
            self.live_slots[last as usize] = PAGE_SIZE as u8;
        }
        for _ in 0..added {
            let page = self.free.pop().unwrap_or_else(|| {
                let page = self.live_slots.len() as u32;
                self.live_slots.push(0);
                page
            });
            self.active.push(page);
            self.live_slots[page as usize] = PAGE_SIZE as u8;
        }
        self.set_last_length(top);
        Ok(allocated * PAGE_SIZE)
    }

    pub(super) fn truncate(&mut self, top: usize) {
        let remaining = top.div_ceil(PAGE_SIZE);
        for page in self.active.drain(remaining..) {
            self.live_slots[page as usize] = 0;
            self.free.push(page);
        }
        self.set_last_length(top);
    }

    fn set_last_length(&mut self, top: usize) {
        if let Some(&page) = self.active.last() {
            self.live_slots[page as usize] = ((top - 1) % PAGE_SIZE + 1) as u8;
        }
    }

    #[inline]
    pub(super) fn slot(&self, logical: usize) -> usize {
        self.active[logical / PAGE_SIZE] as usize * PAGE_SIZE + logical % PAGE_SIZE
    }

    pub(super) fn is_live(&self, physical: usize) -> bool {
        self.live_slots
            .get(physical / PAGE_SIZE)
            .is_some_and(|&len| physical % PAGE_SIZE < usize::from(len))
    }

    pub(super) fn ranges(
        &self,
        mut start: usize,
        end: usize,
    ) -> impl Iterator<Item = Range<usize>> + '_ {
        std::iter::from_fn(move || {
            if start >= end {
                return None;
            }
            let len = (end - start).min(PAGE_SIZE - start % PAGE_SIZE);
            let physical = self.slot(start);
            start += len;
            Some(physical..physical + len)
        })
    }

    /// Visit every live physical register range across the active task and
    /// all suspended task continuations without touching free pages or dead
    /// slots past each page's active watermark.
    pub(super) fn visit_all_live_ranges(&self, mut f: impl FnMut(Range<usize>)) {
        for (page_idx, &live) in self.live_slots.iter().enumerate() {
            let count = usize::from(live);
            if count > 0 {
                let base = page_idx * PAGE_SIZE;
                f(base..base + count);
            }
        }
    }
}
