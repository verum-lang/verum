//! Small, fixed-stride allocations. The address index selects a page;
//! its occupancy bitmap alone grants access to an individual slot. All
//! pointers come from the owning allocation, never from an integer key.
#[cfg(feature = "heap_census")]
use super::census::{Issue, MAX_LIVE};
use super::{MIN_ALIGNMENT, OBJECT_HEADER_SIZE, Object, ObjectFlags, ObjectHeader};
use crate::types::TypeId;
use std::alloc::{Layout, alloc, dealloc};
use std::ptr::NonNull;
use verum_common::{List, Map, OrderedMap};

const PAGE_BYTES: usize = 16 * 1024;
const HINTS: usize = 32;
const _: () = assert!(HINTS.is_power_of_two());
const CLASSES: usize = 9; // Exact payloads 0, 8, ..., 64.
const WORDS: usize = (PAGE_BYTES / (OBJECT_HEADER_SIZE + MIN_ALIGNMENT)).div_ceil(64);
const _: () = assert!(MIN_ALIGNMENT == 8 && OBJECT_HEADER_SIZE == 24);

struct Storage {
    base: NonNull<u8>,
    layout: Layout,
}

impl Storage {
    fn new(layout: Layout) -> Option<Self> {
        // SAFETY: every allocation includes at least one complete header.
        let base = NonNull::new(unsafe { alloc(layout) })?;
        Some(Self { base, layout })
    }
}

impl Drop for Storage {
    fn drop(&mut self) {
        // SAFETY: Storage owns this unique allocation and its original layout.
        unsafe { dealloc(self.base.as_ptr(), self.layout) }
    }
}

struct Page {
    storage: Storage,
    class: usize,
    count: usize,
    live: [u64; WORDS],
    first_free_word: usize,
    // Index in the class's non-full list. Ignored for full pages.
    position: usize,
    // Moves together with storage on swap_remove. Indexed by the same slot
    // as the occupancy bitmap; no second table of guest addresses.
    #[cfg(feature = "heap_census")]
    issues: List<Option<Issue>>,
}

impl Page {
    fn stride(&self) -> usize {
        // A zero-length payload must not alias the following header.
        OBJECT_HEADER_SIZE + self.class.max(1) * MIN_ALIGNMENT
    }

    fn capacity(&self) -> usize {
        PAGE_BYTES / self.stride()
    }

    // A non-full page always has a free bit below its capacity, even if
    // the final bitmap word also contains padding.
    #[inline]
    fn first_vacancy(&self) -> usize {
        let mut word = self.first_free_word;
        while self.live[word] == u64::MAX {
            word += 1;
        }
        word * 64 + self.live[word].trailing_ones() as usize
    }

    fn pointer(&self, slot: usize) -> NonNull<ObjectHeader> {
        debug_assert!(slot < self.capacity());
        // SAFETY: the complete aligned slot lies in the original page.
        unsafe { self.storage.base.add(slot * self.stride()).cast() }
    }

    fn locate(&self, address: usize) -> Option<usize> {
        let offset = address % PAGE_BYTES;
        let stride = self.stride();
        let slot = offset / stride;
        (offset.is_multiple_of(stride)
            && slot < self.capacity()
            && self.live[slot / 64] & (1 << (slot % 64)) != 0)
            .then_some(slot)
    }

    fn iter(&self) -> impl Iterator<Item = NonNull<ObjectHeader>> + '_ {
        self.live.iter().enumerate().flat_map(move |(word, &mask)| {
            let mut bits = mask;
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let bit = bits.trailing_zeros();
                bits &= bits - 1;
                Some(self.pointer(word * 64 + bit as usize))
            })
        })
    }
}

/// Publish a slot only after its initializer returns. An unwinding initializer
/// leaves the bit vacant or releases a standalone allocation via Storage.
pub(super) struct Vacancy {
    pub(super) ptr: NonNull<ObjectHeader>,
    location: Location,
}

enum Location {
    Paged { index: usize, slot: usize },
    Standalone(Storage),
}

#[derive(Default)]
pub(super) struct Objects {
    pages: List<Page>,
    index: Map<usize, usize>,
    // One-based dense indices only. Zero is a cold line. A hint never
    // records an object, occupancy bit, pointer or permission.
    hints: [u32; HINTS],
    available: [List<usize>; CLASSES],
    standalone: Map<usize, Storage>,
    #[cfg(feature = "heap_census")]
    standalone_issues: indexmap::IndexMap<usize, Option<Issue>>,
    #[cfg(feature = "heap_census")]
    issue_slots: usize,
    // Index only independently allocated byte payloads. The key is their
    // last address. Queries still verify the owner and the logical extent.
    byte_ends: OrderedMap<usize, usize>,
    count: usize,
}

fn byte_offset(ty: TypeId) -> Option<usize> {
    match ty {
        TypeId::U8 => Some(0),
        TypeId::TEXT => Some(super::TEXT_RECORD_SIZE),
        TypeId::BYTE_SLICE => Some(16),
        _ => None,
    }
}

impl Objects {
    /// Check interior bounds without turning an interior pointer into an
    /// object handle. Page lookup is constant time. The successor search
    /// for standalone objects does not visit unrelated live objects.
    pub(super) fn covers_byte_view(&self, address: usize, count: usize) -> bool {
        let (base, bytes) = if let Some(index) = self.page_index(address) {
            let page = &self.pages[index];
            let stride = page.stride();
            let start = address - address % PAGE_BYTES % stride;
            let Some(slot) = page.locate(start) else {
                return false;
            };
            (page.pointer(slot), page.class * MIN_ALIGNMENT)
        } else {
            let Some((_, owner)) = self.byte_ends.range(address..).next() else {
                return false;
            };
            let Some(storage) = self.standalone.get(owner) else {
                return false;
            };
            (
                storage.base.cast::<ObjectHeader>(),
                storage.layout.size() - OBJECT_HEADER_SIZE,
            )
        };
        let payload = base.as_ptr().addr() + OBJECT_HEADER_SIZE;
        let Some(pos) = address.checked_sub(payload) else {
            return false;
        };
        // SAFETY: exact live standalone entry or occupied page slot.
        let header = unsafe { base.as_ref() };
        let Some(start) = byte_offset(header.type_id) else {
            return false;
        };
        let size = bytes.min(header.size as usize);
        pos >= start && size.checked_sub(pos).is_some_and(|room| count <= room)
    }

    #[inline]
    fn line(number: usize) -> usize {
        (number ^ (number >> HINTS.ilog2())) & (HINTS - 1)
    }

    #[inline]
    fn remember(&mut self, number: usize, index: usize) {
        // Entries outside this compact range keep using the full directory.
        self.hints[Self::line(number)] = u32::try_from(index + 1).unwrap_or(0);
    }

    #[inline]
    fn page_index(&self, address: usize) -> Option<usize> {
        let number = address / PAGE_BYTES;
        let candidate = self.hints[Self::line(number)] as usize;
        if candidate != 0 {
            let index = candidate - 1;
            // The owning allocation supplies the full key on every hit.
            // Neither a collision nor a moved page can grant membership.
            if let Some(page) = self.pages.get(index)
                && page.storage.base.as_ptr().addr() / PAGE_BYTES == number
            {
                return Some(index);
            }
        }
        self.index.get(&number).copied()
    }

    #[cold]
    fn add_page(&mut self, class: usize) -> Option<usize> {
        let storage = Storage::new(Layout::from_size_align(PAGE_BYTES, PAGE_BYTES).ok()?)?;
        let index = self.pages.len();
        self.index
            .insert(storage.base.as_ptr().addr() / PAGE_BYTES, index);
        self.pages.push(Page {
            storage,
            class,
            count: 0,
            live: [0; WORDS],
            first_free_word: 0,
            position: self.available[class].len(),
            #[cfg(feature = "heap_census")]
            issues: List::new(),
        });
        self.available[class].push(index);
        Some(index)
    }

    pub(super) fn reserve(&mut self, layout: Layout) -> Option<Vacancy> {
        let size = layout.size() - OBJECT_HEADER_SIZE;
        let class = size / MIN_ALIGNMENT;
        if class >= CLASSES || !size.is_multiple_of(MIN_ALIGNMENT) {
            let storage = Storage::new(layout)?;
            return Some(Vacancy {
                ptr: storage.base.cast(),
                location: Location::Standalone(storage),
            });
        }
        let index = match self.available[class].last() {
            Some(&index) => index,
            None => self.add_page(class)?,
        };
        let page = &mut self.pages[index];
        let slot = page.first_vacancy();
        page.first_free_word = slot / 64;
        Some(Vacancy {
            ptr: page.pointer(slot),
            location: Location::Paged { index, slot },
        })
    }

    /// Fold a same-slot reserve, publish and immediate retirement without
    /// making the slot live. The caller must have excluded all observers.
    /// No page allocation, removal or change in the next issued slot.
    pub(super) fn transient_slot<T>(
        &mut self,
        size: usize,
        allow: impl FnOnce(usize) -> Option<T>,
    ) -> Option<(usize, T)> {
        let class = size / MIN_ALIGNMENT;
        if class >= CLASSES || !size.is_multiple_of(MIN_ALIGNMENT) {
            return None;
        }
        let available = &self.available[class];
        let &index = available.last()?;
        let page = &mut self.pages[index];
        if page.count == 0 && available.len() > 1 {
            // Ordinary retirement would remove this page and relocate another.
            return None;
        }
        let slot = page.first_vacancy();
        let address = page.pointer(slot).as_ptr().addr();
        let accepted = allow(address)?;
        // Even the last vacancy is safe: publish pops the last available
        // index and retire pushes the same index back into that position.
        // Neither operation changes the final bitmap or either count.
        page.first_free_word = slot / 64;
        let number = page.storage.base.as_ptr().addr() / PAGE_BYTES;
        self.remember(number, index);
        Some((address, accepted))
    }

    /// SAFETY: the caller has exclusively initialized the reserved header and
    /// payload, with no intervening reserve, retirement or heap replacement.
    pub(super) unsafe fn publish(&mut self, vacancy: Vacancy) {
        match vacancy.location {
            Location::Paged { index, slot } => {
                let page = &mut self.pages[index];
                page.live[slot / 64] |= 1 << (slot % 64);
                page.count += 1;
                if page.count == page.capacity() {
                    self.available[page.class].pop();
                }
                let number = page.storage.base.as_ptr().addr() / PAGE_BYTES;
                self.remember(number, index);
            }
            Location::Standalone(storage) => {
                let address = vacancy.ptr.as_ptr().addr();
                // SAFETY: publish requires a fully initialized object.
                if byte_offset(unsafe { vacancy.ptr.as_ref() }.type_id).is_some() {
                    self.byte_ends
                        .insert(address + storage.layout.size() - 1, address);
                }
                self.standalone.insert(address, storage);
            }
        }
        self.count += 1;
    }

    pub(super) fn len(&self) -> usize {
        self.count
    }

    pub(super) fn get(&self, ptr: *const ObjectHeader) -> Option<NonNull<ObjectHeader>> {
        let address = ptr.addr();
        if let Some(index) = self.page_index(address) {
            let page = &self.pages[index];
            return page.locate(address).map(|slot| page.pointer(slot));
        }
        self.standalone
            .get(&address)
            .map(|storage| storage.base.cast())
    }

    /// Return the allocation's own header and physical payload bound. A
    /// container may store either the header or its first data byte. A page
    /// owns both addresses even for its zero-size class (see Page::stride).
    /// The requested span selects lookup order only; an overstated capacity
    /// must still resolve a small managed buffer, never a raw address.
    #[inline]
    pub(super) fn backing(
        &self,
        address: usize,
        requested: usize,
    ) -> Option<(NonNull<ObjectHeader>, usize)> {
        let large = requested > (CLASSES - 1) * MIN_ALIGNMENT;
        if large && let Some(hit) = self.standalone_backing(address) {
            return Some(hit);
        }
        if let Some(index) = self.page_index(address) {
            let page = &self.pages[index];
            let slot = page.locate(address).or_else(|| {
                // locate uses a page-relative offset. Do not wrap a candidate
                // from before this page into one of its last live slots.
                let offset = (address % PAGE_BYTES).checked_sub(OBJECT_HEADER_SIZE)?;
                page.locate(offset)
            })?;
            return Some((page.pointer(slot), page.class * MIN_ALIGNMENT));
        }
        if large { None } else { self.standalone_backing(address) }
    }

    #[inline]
    fn standalone_backing(&self, address: usize) -> Option<(NonNull<ObjectHeader>, usize)> {
        let storage = self.standalone.get(&address).or_else(|| {
            self.standalone.get(&address.checked_sub(OBJECT_HEADER_SIZE)?)
        })?;
        Some((storage.base.cast(), storage.layout.size() - OBJECT_HEADER_SIZE))
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = NonNull<ObjectHeader>> + '_ {
        self.pages
            .iter()
            .flat_map(Page::iter)
            .chain(self.standalone.values().map(|storage| storage.base.cast()))
    }

    /// Look up a diagnostic slot only for an exact, occupied object address.
    /// A failed reservation loses a sample, never a guest allocation.
    #[cfg(feature = "heap_census")]
    pub(super) fn census_slot(
        &mut self,
        ptr: *const ObjectHeader,
        publish: bool,
    ) -> Option<&mut Option<Issue>> {
        let address = ptr.addr();
        if let Some(index) = self.page_index(address) {
            let page = &mut self.pages[index];
            let slot = page.locate(address)?;
            if publish && page.issues.is_empty() {
                // Sparse occupancy cannot reserve unbounded side tables.
                // Allow one partially filled page per size class.
                let capacity = page.capacity();
                let slots = self.issue_slots.checked_add(capacity)?;
                if slots > MAX_LIVE + CLASSES * WORDS * 64 {
                    return None;
                }
                page.issues.try_reserve_exact(capacity).ok()?;
                page.issues.resize(capacity, None);
                self.issue_slots = slots;
            }
            return page.issues.get_mut(slot);
        }
        self.standalone.get(&address)?;
        if publish {
            self.standalone_issues.try_reserve(1).ok()?;
            Some(self.standalone_issues.entry(address).or_default())
        } else {
            self.standalone_issues.get_mut(&address)
        }
    }

    /// Derive pointers from the live allocator, never from a diagnostic key.
    #[cfg(feature = "heap_census")]
    pub(super) fn issued(&self) -> impl Iterator<Item = (Object, &Issue)> + '_ {
        let paged = self
            .pages
            .iter()
            .filter(|page| !page.issues.is_empty())
            .flat_map(|page| {
                page.iter().filter_map(move |ptr| {
                    let slot = ptr.as_ptr().addr() % PAGE_BYTES / page.stride();
                    Some((Object { ptr }, page.issues.get(slot)?.as_ref()?))
                })
            });
        let standalone = self
            .standalone_issues
            .iter()
            .filter_map(|(address, issue)| {
                let ptr = self.standalone.get(address)?.base.cast();
                Some((Object { ptr }, issue.as_ref()?))
            });
        paged.chain(standalone)
    }

    /// SAFETY: the caller has exclusive ownership of the retiring object.
    pub(super) unsafe fn retire(&mut self, ptr: NonNull<ObjectHeader>) -> Option<usize> {
        let address = ptr.as_ptr().addr();
        if let Some(index) = self.page_index(address) {
            let page = &mut self.pages[index];
            let slot = page.locate(address)?;
            let object = Object {
                ptr: page.pointer(slot),
            };
            // SAFETY: exact occupied slot, with no other live access.
            unsafe {
                object.retire_tensor();
                (*object.as_ptr()).flags |= ObjectFlags::FREED;
            }
            let size = OBJECT_HEADER_SIZE + page.class * MIN_ALIGNMENT;
            if page.count == page.capacity() {
                page.position = self.available[page.class].len();
                self.available[page.class].push(index);
            }
            page.live[slot / 64] &= !(1 << (slot % 64));
            page.first_free_word = page.first_free_word.min(slot / 64);
            page.count -= 1;
            if page.count == 0 && self.available[page.class].len() > 1 {
                self.remove_empty(index);
            }
            self.count -= 1;
            Some(size)
        } else {
            let storage = self.standalone.remove(&address)?;
            #[cfg(feature = "heap_census")]
            self.standalone_issues.swap_remove(&address);
            self.byte_ends
                .remove(&(address + storage.layout.size() - 1));
            let object = Object {
                ptr: storage.base.cast(),
            };
            // SAFETY: exact standalone owner, still held by storage.
            unsafe {
                object.retire_tensor();
                (*object.as_ptr()).flags |= ObjectFlags::FREED;
            }
            self.count -= 1;
            Some(storage.layout.size())
        }
    }

    // Retain at most one empty page per class. Moving metadata does not move
    // the allocations. Repair the two dense indices after their swap-removes.
    fn remove_empty(&mut self, index: usize) {
        let page = &self.pages[index];
        #[cfg(feature = "heap_census")]
        {
            self.issue_slots -= page.issues.len();
        }
        let position = page.position;
        let number = page.storage.base.as_ptr().addr() / PAGE_BYTES;
        self.index.remove(&number);
        let line = Self::line(number);
        if self.hints[line] as usize == index + 1 {
            self.hints[line] = 0;
        }
        let available = &mut self.available[page.class];
        available.swap_remove(position);
        if let Some(&moved) = available.get(position) {
            self.pages[moved].position = position;
        }
        self.pages.swap_remove(index);
        if let Some(moved) = self.pages.get(index) {
            let number = moved.storage.base.as_ptr().addr() / PAGE_BYTES;
            self.index.insert(number, index);
            if moved.count < moved.capacity() {
                self.available[moved.class][moved.position] = index;
            }
            // The former last page had index pages.len() after the removal.
            // Keep an unrelated colliding hint warm.
            if self.hints[Self::line(number)] as usize == self.pages.len() + 1 {
                self.remember(number, index);
            }
        }
    }

    /// SAFETY: no heap references may survive this reset.
    pub(super) unsafe fn clear(&mut self) {
        for ptr in self.iter() {
            // SAFETY: the iterator yields exactly the initialized slots once.
            unsafe { Object { ptr }.retire_tensor() };
        }
        *self = Self::default();
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/heap_page_directory.rs"]
mod directory_tests;
