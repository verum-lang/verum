//! Small, fixed-stride allocations. The address index selects a page;
//! its occupancy bitmap alone grants access to an individual slot. All
//! pointers come from the owning allocation, never from an integer key.
use super::addr_table::AddrTable;
#[cfg(feature = "heap_census")]
use super::census::{Issue, MAX_LIVE};
use super::{MIN_ALIGNMENT, OBJECT_HEADER_SIZE, Object, ObjectFlags, ObjectHeader};
use crate::types::TypeId;
use std::alloc::{Layout, alloc, dealloc};
use std::ptr::NonNull;
use verum_common::{List, OrderedMap};

const PAGE_BYTES: usize = 16 * 1024;
const HINTS: usize = 32;
const _: () = assert!(HINTS.is_power_of_two());
// Pack aligned small objects and geometric backing stores. Only exact
// sizes qualify: a guest header cannot claim alignment padding as capacity.
// One retained empty page per added class bounds idle medium storage.
const SMALL_MAX: usize = 8 * MIN_ALIGNMENT;
const MEDIUM_CLASSES: usize = 3;
// A single live object can pin its whole page. Bound even fragmented
// medium storage to 144 KiB per heap. Further allocations use their
// exact standalone layout until a slot becomes available.
const MEDIUM_PAGE_LIMIT: u8 = 3;
const PAGED_MAX: usize = SMALL_MAX << MEDIUM_CLASSES;
const SMALL_CLASSES: usize = SMALL_MAX / MIN_ALIGNMENT + 1;
const CLASSES: usize = SMALL_CLASSES + MEDIUM_CLASSES;
// Split fields can have a different byte length at every position. Keep a
// distinct logical size per class and round only the distance to the next
// header. A lone escaped field can pin at most its own page. Bound all of
// these pages together, and release pages when their last field retires.
const FRAGMENT_MAX: usize = PAGED_MAX / 2;
const FRAGMENT_CLASSES: usize = FRAGMENT_MAX - super::TEXT_RECORD_SIZE;
const FRAGMENT_PAGE_LIMIT: usize = super::DEFAULT_HEAP_SIZE / 2 / PAGE_BYTES;
pub(super) const FRAGMENT_MIN_FIELDS: usize = PAGE_BYTES / size_of::<super::Value>();
const _: () = assert!(CLASSES + FRAGMENT_CLASSES <= u8::MAX as usize);
const _: () = assert!(PAGE_BYTES / 4 + OBJECT_HEADER_SIZE + FRAGMENT_MAX <= u16::MAX as usize);
const _: () = assert!(PAGE_BYTES / (2 * SMALL_MAX + OBJECT_HEADER_SIZE) <= u8::MAX as usize);
const _: () = assert!(PAGED_MAX <= u16::MAX as usize && CLASSES <= u8::MAX as usize);
const _: () = assert!(PAGE_BYTES / (OBJECT_HEADER_SIZE + PAGED_MAX) >= 30);
const WORDS: usize = (PAGE_BYTES / (OBJECT_HEADER_SIZE + MIN_ALIGNMENT)).div_ceil(64);
const _: () = assert!(MIN_ALIGNMENT == 8 && OBJECT_HEADER_SIZE == 24);
// Both managed entry points (header and first payload byte) share the
// header alignment. This is not true for arbitrary interior byte views.
const _: () = assert!(MIN_ALIGNMENT.is_multiple_of(ObjectHeader::ALIGN));
const _: () = assert!(PAGE_BYTES.is_multiple_of(ObjectHeader::ALIGN));
const _: () = assert!(OBJECT_HEADER_SIZE.is_multiple_of(ObjectHeader::ALIGN));

/// Keep the physical payload length with the allocation. The dense index
/// only selects an availability list and no longer measures payload words.
#[derive(Clone, Copy)]
struct SizeClass {
    bytes: u16,
    index: u8,
}

impl SizeClass {
    #[inline]
    fn exact(bytes: usize) -> Option<Self> {
        let index = if bytes <= SMALL_MAX {
            if !bytes.is_multiple_of(MIN_ALIGNMENT) {
                return None;
            }
            bytes / MIN_ALIGNMENT
        } else {
            if bytes > PAGED_MAX || !bytes.is_power_of_two() {
                return None;
            }
            SMALL_MAX / MIN_ALIGNMENT + (bytes.ilog2() - SMALL_MAX.ilog2()) as usize
        };
        Some(Self {
            bytes: bytes as u16,
            index: index as u8,
        })
    }

    fn fragment(bytes: usize) -> Option<Self> {
        let length = bytes.checked_sub(super::TEXT_RECORD_SIZE)?;
        if !(1..=FRAGMENT_CLASSES).contains(&length) || Self::exact(bytes).is_some() {
            return None;
        }
        Some(Self {
            bytes: bytes as u16,
            index: (CLASSES + length - 1) as u8,
        })
    }

    fn is_fragment(self) -> bool {
        self.index() >= CLASSES
    }

    fn medium(self) -> Option<usize> {
        self.index()
            .checked_sub(SMALL_CLASSES)
            .filter(|&i| i < MEDIUM_CLASSES)
    }

    fn bytes(self) -> usize {
        self.bytes as usize
    }

    fn index(self) -> usize {
        self.index as usize
    }
}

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
    class: SizeClass,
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
        OBJECT_HEADER_SIZE
            + self
                .class
                .bytes()
                .max(MIN_ALIGNMENT)
                .next_multiple_of(MIN_ALIGNMENT)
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

// Keep the ordinary directory inline. Create the bounded secondary
// directory only for heaps that issue noncanonical split field sizes.
#[derive(Default)]
struct Available {
    dense: [List<usize>; CLASSES],
    fragments: List<(List<usize>, u16)>,
}

impl std::ops::Index<usize> for Available {
    type Output = List<usize>;

    fn index(&self, index: usize) -> &Self::Output {
        if index < CLASSES {
            &self.dense[index]
        } else {
            &self.fragments[index - CLASSES].0
        }
    }
}

impl std::ops::IndexMut<usize> for Available {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        if index < CLASSES {
            &mut self.dense[index]
        } else {
            &mut self.fragments[index - CLASSES].0
        }
    }
}

#[derive(Default)]
pub(super) struct Objects {
    pages: List<Page>,
    #[cfg(test)]
    deny_next_page: bool,
    index: AddrTable<usize, usize>,
    // One-based dense indices only. Zero is a cold line. A hint never
    // records an object, occupancy bit, pointer or permission.
    hints: [u32; HINTS],
    available: Available,
    fragment_pages: usize,
    // Medium classes first use standalone storage until the aggregate
    // reservation volume justifies a page. Counters saturate at one page.
    warmup: [u8; MEDIUM_CLASSES],
    medium_pages: [u8; MEDIUM_CLASSES],
    standalone: AddrTable<usize, Storage>,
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
        self.byte_owner(address, count, None).is_some()
    }

    /// Return the owner from the same proof of extent used for read access.
    /// The integer address is only a lookup key, never a source of provenance.
    #[inline]
    pub(super) fn byte_owner(
        &self,
        address: usize,
        count: usize,
        trace: Option<&mut super::ByteTrace>,
    ) -> Option<NonNull<ObjectHeader>> {
        let tracing = trace.is_some();
        let (base, bytes) = if let Some(index) = self.page_index(address) {
            let page = &self.pages[index];
            let start = address - address % PAGE_BYTES % page.stride();
            (page.pointer(page.locate(start)?), page.class.bytes())
        } else {
            let owner = match self.byte_ends.range(address..).next() {
                Some((_, &start)) if start <= address => start,
                _ => self.raw_trace_base(address, trace?)?,
            };
            let storage = self.standalone.get(&owner)?;
            (
                storage.base.cast::<ObjectHeader>(),
                storage.layout.size() - OBJECT_HEADER_SIZE,
            )
        };
        let pos = address.checked_sub(base.as_ptr().addr() + OBJECT_HEADER_SIZE)?;
        // SAFETY: exact live standalone entry or occupied page slot.
        let header = unsafe { base.as_ref() };
        // A raw FatRef or Text's separate managed buffer may supply a slice
        // without a canonical byte tag. Keep its owner without granting byte
        // operations any new authority. Never include typed descriptor bytes.
        let start = byte_offset(header.type_id).or(tracing.then_some(0))?;
        let size = bytes.min(header.size as usize);
        (pos >= start && count <= size.checked_sub(pos)?).then_some(base)
    }

    // Only a mark that encountered a noncanonical, nonpaged byte source
    // needs this index. An exact data address needs just one directory probe.
    // A predecessor is only a candidate, checked against both extents above.
    #[cold]
    fn raw_trace_base(&self, address: usize, trace: &mut super::ByteTrace) -> Option<usize> {
        let last = address.checked_sub(OBJECT_HEADER_SIZE)?;
        if self.standalone.contains_key(&last) {
            return Some(last);
        }
        let starts = trace.starts.get_or_insert_with(|| {
            let mut starts: List<usize> = self.standalone.keys().copied().collect();
            starts.sort_unstable();
            starts
        });
        let i = starts.partition_point(|&base| base <= last);
        Some(starts[i.checked_sub(1)?])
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
    fn add_page(&mut self, class: SizeClass) -> Option<usize> {
        if class.is_fragment() && self.fragment_pages >= FRAGMENT_PAGE_LIMIT {
            return None;
        }
        let medium = class.medium();
        if let Some(i) = medium
            && self.medium_pages[i] >= MEDIUM_PAGE_LIMIT
        {
            return None;
        }
        #[cfg(test)]
        if std::mem::take(&mut self.deny_next_page) {
            return None;
        }
        let storage = Storage::new(Layout::from_size_align(PAGE_BYTES, PAGE_BYTES).ok()?)?;
        self.pages.try_reserve(1).ok()?;
        self.available[class.index()].try_reserve(1).ok()?;
        let index = self.pages.len();
        self.index
            .insert(storage.base.as_ptr().addr() / PAGE_BYTES, index);
        self.pages.push(Page {
            storage,
            class,
            count: 0,
            live: [0; WORDS],
            first_free_word: 0,
            position: self.available[class.index()].len(),
            #[cfg(feature = "heap_census")]
            issues: List::new(),
        });
        self.available[class.index()].push(index);
        if let Some(i) = medium {
            self.medium_pages[i] += 1;
        } else if class.is_fragment() {
            self.fragment_pages += 1;
        }
        Some(index)
    }

    fn reserve_standalone(layout: Layout) -> Option<Vacancy> {
        let storage = Storage::new(layout)?;
        Some(Vacancy {
            ptr: storage.base.cast(),
            location: Location::Standalone(storage),
        })
    }

    pub(super) fn reserve(&mut self, layout: Layout) -> Option<Vacancy> {
        // Never publish an under-aligned standalone allocation or reserve
        // a slot with alignment requirements stronger than its stride.
        if layout.align() != MIN_ALIGNMENT {
            return None;
        }
        let size = layout.size().checked_sub(OBJECT_HEADER_SIZE)?;
        let Some(class) = SizeClass::exact(size) else {
            return Self::reserve_standalone(layout);
        };
        if size > SMALL_MAX {
            let issued = &mut self.warmup[class.index() - SMALL_CLASSES];
            if (usize::from(*issued) + 1) * layout.size() <= PAGE_BYTES {
                let vacancy = Self::reserve_standalone(layout)?;
                *issued += 1;
                return Some(vacancy);
            }
        }
        self.reserve_class(layout, class)
    }

    /// Private Split fields have normal independent headers and lifetimes.
    /// Sharing a page only avoids an allocation and two directory entries
    /// per field. Never change the ordinary vacancy order used by Trim.
    pub(super) fn reserve_fragment(&mut self, layout: Layout) -> Option<Vacancy> {
        let size = layout.size().checked_sub(OBJECT_HEADER_SIZE)?;
        if layout.align() != MIN_ALIGNMENT {
            return None;
        }
        let Some(class) = SizeClass::fragment(size) else {
            return self.reserve(layout);
        };
        if self.available.fragments.is_empty() {
            let entries = &mut self.available.fragments;
            if entries.try_reserve_exact(FRAGMENT_CLASSES).is_err() {
                return Self::reserve_standalone(layout);
            }
            entries.resize_with(FRAGMENT_CLASSES, Default::default);
        }
        // A rare size should not immediately pin a whole page. As with
        // medium classes, only successful reservations warm the class.
        let issued = &mut self.available.fragments[class.index() - CLASSES].1;
        if usize::from(*issued) < PAGE_BYTES / 4 {
            let vacancy = Self::reserve_standalone(layout)?;
            *issued += layout.size() as u16;
            return Some(vacancy);
        }
        self.reserve_class(layout, class)
    }

    fn reserve_class(&mut self, layout: Layout, class: SizeClass) -> Option<Vacancy> {
        debug_assert_eq!(layout.size(), OBJECT_HEADER_SIZE + class.bytes());
        let index = match self.available[class.index()].last() {
            Some(&index) => index,
            None => {
                // Extra page classes are opportunistic. Large aligned storage
                // may be unavailable while one object still fits. Nothing
                // was issued or published if page acquisition failed.
                let Some(index) = self.add_page(class) else {
                    return if class.is_fragment() || class.bytes() > SMALL_MAX {
                        Self::reserve_standalone(layout)
                    } else {
                        None
                    };
                };
                index
            }
        };
        let page = &mut self.pages[index];
        let slot = page.first_vacancy();
        page.first_free_word = slot / 64;
        Some(Vacancy {
            ptr: page.pointer(slot),
            location: Location::Paged { index, slot },
        })
    }

    /// Inspect a small vacancy without changing the availability hints. A
    /// caller holding several reservations at once must prove their size
    /// classes are disjoint before consulting them independently.
    #[inline]
    pub(super) fn private_slot(&self, size: usize) -> Option<(usize, usize, usize)> {
        let class = SizeClass::exact(size)?;
        let available = &self.available[class.index()];
        let &index = available.last()?;
        let page = &self.pages[index];
        if page.count == 0 && available.len() > 1 {
            // Ordinary retirement would remove this page and relocate another.
            return None;
        }
        let slot = page.first_vacancy();
        let address = page.pointer(slot).as_ptr().addr();
        Some((index, slot, address))
    }

    /// Fold a same-slot reserve, publish and immediate retirement without
    /// making the slot live. The caller must have excluded all observers.
    /// No page allocation, removal or change in the next issued slot.
    pub(super) fn transient_slot<T>(
        &mut self,
        size: usize,
        allow: impl FnOnce(usize) -> Option<T>,
    ) -> Option<(usize, T)> {
        if SizeClass::exact(size).is_none() {
            // Keep the same allocation failure boundary and retired address
            // for arbitrary byte lengths. Drop the raw reservation without
            // constructing, copying or publishing a guest object.
            let layout = Layout::from_size_align(OBJECT_HEADER_SIZE.checked_add(size)?, MIN_ALIGNMENT).ok()?;
            let vacancy = Self::reserve_standalone(layout)?;
            let address = vacancy.ptr.as_ptr().addr();
            return Some((address, allow(address)?));
        }
        let (index, slot, address) = self.private_slot(size)?;
        let page = &mut self.pages[index];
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
                    self.available[page.class.index()].pop();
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

    /// Exact headers only. Byte-wise operations can query this for every
    /// byte of an unrelated buffer. Reject impossible keys before either
    /// directory lookup. An aligned candidate still needs a live owner.
    #[inline]
    pub(super) fn get(&self, ptr: *const ObjectHeader) -> Option<NonNull<ObjectHeader>> {
        self.allocation(ptr).map(|(owner, _)| owner)
    }

    /// Return both identity and physical size from one exact header probe.
    /// No payload-address fallback is valid for a managed native loan.
    #[inline]
    pub(super) fn allocation(
        &self,
        ptr: *const ObjectHeader,
    ) -> Option<(NonNull<ObjectHeader>, usize)> {
        if !ObjectHeader::ptr_is_aligned(ptr.cast()) {
            return None;
        }
        self.exact_header(ptr.addr())
    }

    // Keep the full directory probe, including hashers and register saves,
    // off the common rejection path for interior byte addresses.
    #[inline(never)]
    fn exact_header(&self, address: usize) -> Option<(NonNull<ObjectHeader>, usize)> {
        if let Some(index) = self.page_index(address) {
            let page = &self.pages[index];
            return Some((page.pointer(page.locate(address)?), page.class.bytes()));
        }
        let storage = self.standalone.get(&address)?;
        Some((
            storage.base.cast(),
            storage.layout.size() - OBJECT_HEADER_SIZE,
        ))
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
        if !address.is_multiple_of(ObjectHeader::ALIGN) {
            return None;
        }
        let large = requested > PAGED_MAX;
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
            return Some((page.pointer(slot), page.class.bytes()));
        }
        if large {
            None
        } else {
            self.standalone_backing(address)
        }
    }

    #[inline]
    fn standalone_backing(&self, address: usize) -> Option<(NonNull<ObjectHeader>, usize)> {
        if self.standalone.is_empty() {
            return None;
        }
        let storage = self.standalone.get(&address).or_else(|| {
            self.standalone
                .get(&address.checked_sub(OBJECT_HEADER_SIZE)?)
        })?;
        Some((
            storage.base.cast(),
            storage.layout.size() - OBJECT_HEADER_SIZE,
        ))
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
            let size = OBJECT_HEADER_SIZE + page.class.bytes();
            if page.count == page.capacity() {
                page.position = self.available[page.class.index()].len();
                self.available[page.class.index()].push(index);
            }
            page.live[slot / 64] &= !(1 << (slot % 64));
            page.first_free_word = page.first_free_word.min(slot / 64);
            page.count -= 1;
            if page.count == 0
                && (page.class.is_fragment() || self.available[page.class.index()].len() > 1)
            {
                self.remove_empty(index);
            }
            self.count -= 1;
            Some(size)
        } else {
            let storage = self.standalone.remove(&address)?;
            #[cfg(feature = "heap_census")]
            self.standalone_issues.swap_remove(&address);
            if !self.byte_ends.is_empty()
                // SAFETY: exact standalone owner, still held by storage.
                && byte_offset(unsafe { storage.base.cast::<ObjectHeader>().as_ref() }.type_id)
                    .is_some()
            {
                self.byte_ends
                    .remove(&(address + storage.layout.size() - 1));
            }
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

    // Retain no empty fragment pages after normal retirement, and at most one
    // empty page per dense class. Moving metadata does not move
    // the allocations. Repair the two dense indices after their swap-removes.
    fn remove_empty(&mut self, index: usize) {
        let page = &self.pages[index];
        #[cfg(feature = "heap_census")]
        {
            self.issue_slots -= page.issues.len();
        }
        if let Some(i) = page.class.medium() {
            self.medium_pages[i] -= 1;
        } else if page.class.is_fragment() {
            self.fragment_pages -= 1;
        }
        let position = page.position;
        let number = page.storage.base.as_ptr().addr() / PAGE_BYTES;
        self.index.remove(&number);
        let line = Self::line(number);
        if self.hints[line] as usize == index + 1 {
            self.hints[line] = 0;
        }
        let available = &mut self.available[page.class.index()];
        available.swap_remove(position);
        if let Some(&moved) = available.get(position) {
            self.pages[moved].position = position;
        }
        self.pages.swap_remove(index);
        if let Some(moved) = self.pages.get(index) {
            let number = moved.storage.base.as_ptr().addr() / PAGE_BYTES;
            self.index.insert(number, index);
            if moved.count < moved.capacity() {
                self.available[moved.class.index()][moved.position] = index;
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
