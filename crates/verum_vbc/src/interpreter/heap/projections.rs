//! Heap-local, revocable handles to typed elements and sequence ranges.
//! Distinct issuer tickets and allocation generations prevent address reuse
//! from reviving a borrow.
use super::addr_table::AddrTable;
use super::{Heap, OBJECT_HEADER_SIZE, ObjectHeader};
use crate::interpreter::{CbgrViolationKind, InterpreterError, InterpreterResult};
use crate::value::{Capabilities, FatRef, ThinRef, Value};
use std::ptr::NonNull;
use verum_common::Map;

#[derive(Debug, Default)]
pub(super) struct ProjectionTable {
    // Address-bearing exports cannot be revoked by invalidating projection
    // tickets. A private buffer reader must observe the same unsaturated
    // counter before and after its call, even if individual tickets expired.
    address_exports: std::sync::atomic::AtomicU64,
    // A raw field address can outlive its ticket. Even after revocation
    // only allocations newer than every projected backing can use the
    // cross-epoch Text copy proof. A high mark is conservative on rollover.
    pub(super) max_projected_generation: u32,
    owners: AddrTable<usize, OwnerProjections>,
    slots: AddrTable<u64, HeapSlotRef>,
    /// Physical addresses exported to unsafe code remain usable by the native
    /// ABI. Only the field producer can associate one with a managed place.
    exposed_fields: AddrTable<usize, Value>,
    /// Live Value-slot backing arrays exported as raw pointers (e.g. `List.as_ptr()`).
    /// Keyed by backing `ObjectHeader` owner address -> `(data_start, byte_len)`.
    /// Removed in `revoke_projections(owner)` before the backing allocation is freed.
    exposed_value_arrays: AddrTable<usize, (usize, usize)>,
}
#[derive(Debug)]
enum SlotGrantMap {
    Inline(smallvec::SmallVec<[(HeapSlotRef, smallvec::SmallVec<[(Capabilities, u64); 2]>); 4]>),
    Spilled(Map<HeapSlotRef, smallvec::SmallVec<[(Capabilities, u64); 2]>>),
}

impl Default for SlotGrantMap {
    #[inline]
    fn default() -> Self {
        Self::Inline(smallvec::SmallVec::new())
    }
}

impl SlotGrantMap {
    const SPILL_THRESHOLD: usize = 8;

    #[inline]
    fn get_mut(&mut self, key: &HeapSlotRef) -> Option<&mut smallvec::SmallVec<[(Capabilities, u64); 2]>> {
        match self {
            Self::Inline(entries) => entries.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            Self::Spilled(map) => map.get_mut(key),
        }
    }

    #[inline]
    fn entry_or_default(&mut self, key: HeapSlotRef) -> &mut smallvec::SmallVec<[(Capabilities, u64); 2]> {
        match self {
            Self::Inline(entries) => {
                if let Some(pos) = entries.iter().position(|(k, _)| *k == key) {
                    return &mut entries[pos].1;
                }
                if entries.len() < Self::SPILL_THRESHOLD {
                    entries.push((key, smallvec::SmallVec::new()));
                    let last = entries.len() - 1;
                    return &mut entries[last].1;
                }
                let drained = std::mem::take(entries);
                let mut map = Map::with_capacity(drained.len() + 1);
                for (k, v) in drained {
                    map.insert(k, v);
                }
                *self = Self::Spilled(map);
                let Self::Spilled(map) = self else { unreachable!() };
                map.entry(key).or_default()
            }
            Self::Spilled(map) => map.entry(key).or_default(),
        }
    }

    #[inline]
    fn all_entries(&self, mut f: impl FnMut(&HeapSlotRef, &smallvec::SmallVec<[(Capabilities, u64); 2]>) -> bool) -> bool {
        match self {
            Self::Inline(entries) => entries.iter().all(|(k, v)| f(k, v)),
            Self::Spilled(map) => map.iter().all(|(k, v)| f(k, v)),
        }
    }

    #[inline]
    fn for_each_owned(self, mut f: impl FnMut(HeapSlotRef, smallvec::SmallVec<[(Capabilities, u64); 2]>)) {
        match self {
            Self::Inline(entries) => {
                for (k, v) in entries {
                    f(k, v);
                }
            }
            Self::Spilled(map) => {
                for (k, v) in map {
                    f(k, v);
                }
            }
        }
    }
}

#[derive(Debug, Default)]
struct OwnerProjections {
    slots: SlotGrantMap,
    exclusive: bool,
}

/// A typed slot witness is owned by the heap, independent of the process-wide
/// tables used for direct ThinRefs. It carries no unchecked interior address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct HeapSlotRef {
    owner: usize,
    offset: usize,
    caps: Capabilities,
    storage: SlotStorage,
    shape: ProjectionShape,
    container: Option<ContainerLink>,
}

impl HeapSlotRef {
    fn place(self) -> Self { Self { caps: Capabilities(0), ..self } }

    fn raw_value(owner: usize, len: usize, offset: usize, caps: Capabilities) -> Self {
        Self {
            owner, offset, caps, storage: SlotStorage::Raw { len },
            shape: ProjectionShape::Element(ProjectionEncoding::Value), container: None,
        }
    }
}

/// Physical encoding comes from the existing runtime storage descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ProjectionEncoding {
    Value,
    Byte,
    Packed(crate::TypeId),
    Native(crate::interpreter::registers::NativeScalarLayout),
}
impl ProjectionEncoding {
    fn inline_array(owner: crate::TypeId) -> Option<Self> {
        match owner {
            crate::TypeId::ARRAY => Some(Self::Value),
            crate::TypeId::U8 => Some(Self::Byte),
            id => super::typed_array_element_spec(id).map(|_| Self::Packed(id)),
        }
    }

    pub(crate) fn packed_type(self) -> Option<crate::TypeId> {
        match self {
            Self::Value | Self::Native(_) => None,
            Self::Byte => Some(crate::TypeId::U8),
            Self::Packed(id) => Some(id),
        }
    }

    /// Read one initialized element from a range with this physical encoding.
    ///
    /// # Safety
    /// The caller must establish read access to a live, suitably aligned range
    /// of this encoding that includes the specified index.
    pub(crate) unsafe fn read(self, data: *const u8, index: usize) -> Value {
        // SAFETY: the caller checked the complete element against its storage.
        unsafe {
            match self {
                Self::Value => data.cast::<Value>().add(index).read(),
                Self::Native(layout) => layout.read(data.add(index * layout.width())),
                Self::Byte => Value::from_i64(i64::from(data.add(index).read())),
                Self::Packed(id) => super::typed_array_element(id, data, index)
                    .expect("checked packed scalar"),
            }
        }
    }

    pub(crate) fn width(self) -> usize {
        match self {
            Self::Value => std::mem::size_of::<Value>(),
            Self::Native(layout) => layout.width(),
            Self::Byte => 1,
            Self::Packed(id) => super::typed_array_element_spec(id).expect("checked packed scalar").0,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ProjectionShape {
    Element(ProjectionEncoding),
    Slice {
        len: usize,
        encoding: ProjectionEncoding,
    },
}
impl ProjectionShape {
    fn layout(self) -> (usize, ProjectionEncoding) {
        match self {
            Self::Element(encoding) => (1, encoding),
            Self::Slice { len, encoding } => (len, encoding),
        }
    }
}
/// The owned container is distinct from its replaceable allocation. Snapshot
/// both the owner incarnation and its exact backing field; a live old buffer
/// alone cannot keep a removed view valid.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ContainerLink {
    owner: usize,
    generation: u32,
    epoch: u16,
    backing_field: usize,
    backing_value: Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum SlotStorage {
    Object {
        backing: usize,
        backing_field: Option<usize>,
        generation: u32,
        epoch: u16,
    },
    Raw {
        len: usize,
    },
}

impl Heap {
    pub(in crate::interpreter) fn projection_export_stamp(&self) -> Option<u64> {
        let stamp = self.projections.address_exports.load(std::sync::atomic::Ordering::Relaxed);
        (stamp != u64::MAX).then_some(stamp)
    }

    /// Resolve a live projection ticket `Value` to the exact live `ObjectHeader`
    /// addresses (owner and/or backing storage) it references, without mutating
    /// any state or reviving expired tickets (T6606).
    pub(in crate::interpreter) fn visit_projection_ticket_owners(
        &self,
        ticket: Value,
        mut f: impl FnMut(usize),
    ) {
        let Some(id) = ticket.projection_id() else {
            return;
        };
        let Some(&target) = self.projections.slots.get(&id) else {
            return;
        };
        if self.resolve_slot(target).is_err() {
            return;
        }
        if self.contains(target.owner as *const ObjectHeader) {
            f(target.owner);
        }
        if let SlotStorage::Object { backing, .. } = target.storage
            && self.contains(backing as *const ObjectHeader)
        {
            f(backing);
        }
        if let Some(link) = target.container {
            if self.contains(link.owner as *const ObjectHeader) {
                f(link.owner);
            }
            if link.backing_value.is_regular_ptr() {
                let backing_addr = link.backing_value.as_ptr::<ObjectHeader>() as usize;
                if self.contains(backing_addr as *const ObjectHeader) {
                    f(backing_addr);
                }
            }
        }
    }

    /// Visit live heap objects retained by raw exposed field/array projections
    /// (`exposed_fields` and `exposed_value_arrays`) (T6606).
    pub(in crate::interpreter) fn visit_exposed_projection_roots(
        &self,
        mut f_obj: impl FnMut(usize),
        mut f_val: impl FnMut(Value),
    ) {
        for &ticket in self.projections.exposed_fields.values() {
            f_val(ticket);
        }
        for &owner in self.projections.exposed_value_arrays.keys() {
            if self.contains(owner as *const ObjectHeader) {
                f_obj(owner);
            }
        }
    }

    fn export_slot(&self, target: HeapSlotRef) -> InterpreterResult<ThinRef> {
        let slot = self.resolve_slot(target)?;
        if target.container.is_some() {
            let order = std::sync::atomic::Ordering::Relaxed;
            let _ = self.projections.address_exports.try_update(order, order, |n| n.checked_add(1));
        }
        Ok(slot)
    }

    // A projected element is a revocable handle, not a raw storage export.
    // Only shared Value slots and their parent view of this exact allocation
    // may remain when its owner's resize is about to revoke the handles.
    pub(in crate::interpreter) fn only_shared_sequence_views(&self, owner: usize, backing: usize) -> bool {
        !self.projections.exposed_value_arrays.contains_key(&owner)
            && self.projections.owners.get(&owner).is_none_or(|issued| {
                !issued.exclusive && issued.slots.all_entries(|place, grants| {
                    place.container.is_some_and(|c| c.owner == owner && c.backing_field == 2
                        && c.backing_value.is_regular_ptr() && c.backing_value.as_ptr::<u8>().addr() == backing)
                        && matches!(place.storage, SlotStorage::Object { backing: b, backing_field: None, .. } if b == backing)
                        && matches!(place.shape, ProjectionShape::Element(ProjectionEncoding::Value)
                            | ProjectionShape::Slice { encoding: ProjectionEncoding::Value, .. })
                        && self.resolve_slot(*place).is_ok()
                        && grants.iter().all(|(caps, _)| caps.0 & !Capabilities::READ_ONLY.0 == 0)
                })
            })
    }

    /// Project a checked Value slot. The producer has proved the allocation
    /// path and passes owner/backing bases and a byte offset, never an
    /// unchecked interior pointer in the returned handle.
    pub(crate) fn project_slot(
        &mut self,
        owner: usize,
        backing_field: usize,
        backing: usize,
        offset: usize,
        caps: Capabilities,
    ) -> InterpreterResult<Value> {
        if !self.contains(backing as *const ObjectHeader) {
            return Err(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ptr: backing,
            });
        }
        // SAFETY: membership above proves an exact live allocation base.
        let header = unsafe { &*(backing as *const ObjectHeader) };
        let target = HeapSlotRef {
            owner,
            offset,
            caps,
            shape: ProjectionShape::Element(ProjectionEncoding::Value),
            container: None,
            storage: SlotStorage::Object {
                backing_field: Some(backing_field),
                backing,
                generation: header.generation,
                epoch: header.epoch,
            },
        };
        self.issue_independent_element(target)
    }

    /// An exclusive borrow conflicts with earlier grants to the same physical
    /// cell. Separate slots retain their grants until the allocation retires.
    fn issue_independent_element(&mut self, target: HeapSlotRef) -> InterpreterResult<Value> {
        self.resolve_slot(target)?;
        if let Some(grants) = self.projections.owners.get_mut(&target.owner)
            .and_then(|owned| owned.slots.get_mut(&target.place()))
        {
            grants.retain(|(previous, id)| {
                let conflict = target.caps.has(Capabilities::WRITE) || previous.has(Capabilities::WRITE);
                if conflict { self.projections.slots.remove(id); }
                !conflict
            });
        }
        self.cache_projection(target)
    }

    /// An inline array slice issued by this heap carries the byte offset from its
    /// allocation base and that allocation's generation and epoch.
    fn array_slice_owner(
        &self,
        slice: FatRef,
    ) -> InterpreterResult<(NonNull<ObjectHeader>, ProjectionEncoding, Capabilities)> {
        let pointer = slice.ptr() as usize;
        let stale = || InterpreterError::CbgrViolation { kind: CbgrViolationKind::UseAfterFree, ptr: pointer };
        let offset = slice.offset as usize;
        if offset < OBJECT_HEADER_SIZE { return Err(invalid("array view requires its allocation owner")); }
        let owner = pointer.checked_sub(offset).ok_or_else(stale)?;
        let (owner, header) = self.checked_owner_header(owner).ok_or_else(stale)?;
        if header.generation != slice.generation() || header.epoch != slice.epoch() {
            return Err(stale());
        }
        let encoding = ProjectionEncoding::inline_array(header.type_id)
            .ok_or_else(|| invalid("slice owner has no inline array format"))?;
        let width = encoding.width();
        let format = super::typed_array_element_spec(header.type_id)
            .map_or(0, |(width, float)| crate::array_storage::PackedElement { width, float }.format());
        let bytes = usize::try_from(slice.len()).ok().and_then(|n| n.checked_mul(width)).ok_or_else(stale)?;
        let data_offset = offset - OBJECT_HEADER_SIZE;
        if slice.reserved != u32::from(format) || !(header.size as usize).is_multiple_of(width)
            || !data_offset.is_multiple_of(width)
            || data_offset.checked_add(bytes).is_none_or(|n| n > header.size as usize) {
            return Err(invalid("packed slice geometry differs from its owner"));
        }
        Ok((owner, encoding, restrict_storage_access(slice.capabilities(), header.capabilities)))
    }

    /// An interior view carries the offset established when the array was
    /// borrowed. Require the same incarnation, element format and extent as
    /// projection access. Losing read rights alone must not retire storage
    /// while a borrower can still write. Marking grants no capabilities.
    pub(in crate::interpreter) fn live_fat_ref_owner(
        &self,
        view: FatRef,
    ) -> Option<NonNull<ObjectHeader>> {
        if view.offset == 0 {
            return self.resolve_live_ref_owner(view.ptr(), view.generation(), view.epoch());
        }
        self.array_slice_owner(view).ok().map(|(ptr, _, _)| ptr)
    }

    /// Return the initialized range whose contents a fixed-array value copy may
    /// inspect. Raw ranges lack the allocation identity required by an owned copy.
    pub(crate) fn array_copy_view(
        &self, value: Value,
    ) -> InterpreterResult<Option<(*const u8, usize, ProjectionEncoding)>> {
        if let Some(id) = value.projection_id() {
            let target = self.projection_target(id)?;
            let ProjectionShape::Slice { len, encoding } = target.shape else {
                return Err(invalid("fixed array copy requires a sequence view"));
            };
            let reference = self.export_slot(target)?;
            require(reference.capabilities(), Capabilities::READ)?;
            return Ok(Some((reference.ptr, len, encoding)));
        }
        if value.is_fat_ref() {
            let view = value.try_as_fat_ref().ok_or_else(|| invalid("invalid array view"))?;
            let (_, encoding, access) = self.array_slice_owner(view)?;
            require(access, Capabilities::READ)?;
            let len = usize::try_from(view.len()).map_err(|_| invalid("array length overflow"))?;
            return Ok(Some((view.ptr(), len, encoding)));
        }
        if !value.is_regular_ptr() {
            return Err(invalid("typed copy requires a live owned object"));
        }
        let (owner, header) = self.checked_owner_header(value.as_ptr::<u8>().addr())
            .ok_or_else(|| invalid("typed copy requires a live owned object"))?;
        let Some(encoding) = ProjectionEncoding::inline_array(header.type_id) else { return Ok(None); };
        if !(header.size as usize).is_multiple_of(encoding.width()) {
            return Err(invalid("invalid inline array storage extent"));
        }
        require(Capabilities(header.capabilities), Capabilities::READ)?;
        // SAFETY: the live allocation contains this entire inline payload.
        let data = unsafe { owner.as_ptr().cast::<u8>().add(OBJECT_HEADER_SIZE) };
        Ok(Some((data, header.size as usize / encoding.width(), encoding)))
    }

    pub(crate) fn readable_slice_access(&self, slice: FatRef) -> InterpreterResult<Capabilities> {
        self.slice_access(slice, Capabilities::READ)
    }

    /// Verify write authority, live CBGR owner (when offset != 0), non-null pointer,
    /// and non-zero element count before storing through a `FatRef` (T0829).
    pub(crate) fn writable_slice_access(&self, slice: FatRef) -> InterpreterResult<Capabilities> {
        let access = self.slice_access(slice, Capabilities::WRITE)?;
        if slice.is_null() {
            return Err(InterpreterError::NullPointer);
        }
        if slice.len() == 0 {
            return Err(InterpreterError::IndexOutOfBounds {
                index: 0,
                length: 0,
            });
        }
        Ok(access)
    }

    /// Check the requested rights against the live owner of an issued array view.
    pub(crate) fn slice_access(&self, slice: FatRef, required: u16) -> InterpreterResult<Capabilities> {
        let access = if slice.offset == 0 { slice.capabilities() } else { self.array_slice_owner(slice)?.2 };
        require(access, required)?;
        Ok(access)
    }

    pub(crate) fn project_packed_slice_element(
        &mut self, slice: FatRef, index: usize, caps: Capabilities,
    ) -> InterpreterResult<Value> {
        let (owner, encoding, available) = self.array_slice_owner(slice)?;
        let owner = owner.as_ptr().addr();
        if index as u64 >= slice.len() {
            return Err(InterpreterError::IndexOutOfBounds { index: index as i64, length: slice.len() as usize });
        }
        // array_slice_owner checked the complete range against the allocation.
        let offset = slice.offset as usize - OBJECT_HEADER_SIZE + index * encoding.width();
        let target = HeapSlotRef { owner, offset, caps: caps.intersect(&available),
            shape: ProjectionShape::Element(encoding), container: None, storage: SlotStorage::Object {
                backing: owner, backing_field: None, generation: slice.generation(), epoch: slice.epoch(),
            },
        };
        self.issue_independent_element(target)
    }

    /// Borrow a Value field of the exact managed object. Unlike a collection
    /// element, the storage has no replaceable backing allocation. Sibling
    /// field references coexist and retire together with their owner.
    pub(crate) fn project_object_field(
        &mut self,
        owner: usize,
        offset: usize,
        caps: Capabilities,
    ) -> InterpreterResult<Value> {
        if !self.contains(owner as *const ObjectHeader) {
            return Err(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ptr: owner,
            });
        }
        // SAFETY: exact membership proves a live ObjectHeader.
        let header = unsafe { &*(owner as *const ObjectHeader) };
        let target = HeapSlotRef {
            owner,
            offset,
            caps,
            shape: ProjectionShape::Element(ProjectionEncoding::Value),
            container: None,
            storage: SlotStorage::Object {
                backing: owner,
                backing_field: None,
                generation: header.generation,
                epoch: header.epoch,
            },
        };
        self.resolve_slot(target)?;
        self.cache_projection(target)
    }

    /// Only the allocation, never the requested address width, establishes
    /// the physical encoding. Resolve the complete lane before exposing it.
    pub(crate) fn expose_packed_element(
        &mut self, array: Value, index: i64, width: usize,
    ) -> InterpreterResult<Value> {
        if array.is_nil() {
            return Err(InterpreterError::NullPointer);
        }
        if !array.is_regular_ptr() || !self.contains(array.as_ptr()) {
            return Err(invalid("expected a live packed array"));
        }
        let owner = array.as_ptr::<ObjectHeader>();
        // SAFETY: exact membership establishes the allocation header.
        let header = unsafe { &*owner };
        let encoding = ProjectionEncoding::inline_array(header.type_id)
            .filter(|e| e.packed_type().is_some() && e.width() == width)
            .ok_or_else(|| invalid("packed element address differs from array layout"))?;
        let length = header.size as usize / encoding.width();
        if index < 0 || index as u64 >= length as u64 {
            return Err(InterpreterError::IndexOutOfBounds { index, length });
        }
        let target = HeapSlotRef {
            owner: owner as usize,
            offset: index as usize * encoding.width(),
            caps: Capabilities::new(Capabilities::READ | Capabilities::WRITE),
            shape: ProjectionShape::Element(encoding),
            container: None,
            storage: SlotStorage::Object {
                backing: owner as usize, backing_field: None,
                generation: header.generation, epoch: header.epoch,
            },
        };
        let address = self.resolve_slot(target)?.ptr;
        Ok(Value::from_ptr(address))
    }

    pub(crate) fn is_packed_element(&self, reference: Value) -> InterpreterResult<bool> {
        let Some(id) = reference.projection_id() else { return Ok(false) };
        Ok(matches!(self.projection_target(id)?.shape,
            ProjectionShape::Element(layout) if layout.packed_type().is_some()))
    }

    /// Packed integer arrays share physical storage across signedness.
    /// A selected parameter can refine the scalar codec, never its extent.
    pub(crate) fn typed_array_referent(
        &mut self, reference: Value, declared: crate::TypeId, writable: bool,
    ) -> InterpreterResult<Value> {
        let Some(id) = reference.projection_id() else { return Ok(reference) };
        let mut target = self.projection_target(id)?;
        let ProjectionShape::Element(encoding) = target.shape else { return Ok(reference) };
        let Some(storage) = encoding.packed_type() else { return Ok(reference) };
        let layout = crate::interpreter::registers::NativeScalarLayout::declared(declared)
            .filter(|layout| super::typed_array_element_spec(storage) == Some((layout.width(), declared.is_float())))
            .ok_or_else(|| invalid("declared scalar differs from packed element storage"))?;
        target.shape = ProjectionShape::Element(ProjectionEncoding::Native(layout));
        if !writable {
            target.caps = target.caps.attenuate(Capabilities::WRITE);
        }
        self.resolve_slot(target)?;
        self.cache_projection(target)
    }

    /// Keep the exact owner incarnation alongside a declared record field's
    /// physical address. Repeated exports of the same field reuse its ticket.
    pub(crate) fn expose_object_field(
        &mut self,
        owner: usize,
        offset: usize,
    ) -> InterpreterResult<()> {
        // A physical field address supplies ordinary storage access. It does
        // not convey ownership, delegation, exclusivity or destruction rights.
        let access = Capabilities::new(Capabilities::READ | Capabilities::WRITE);
        let reference = self.project_object_field(owner, offset, access)?;
        let address = owner + OBJECT_HEADER_SIZE + offset;
        self.projections.exposed_fields.insert(address, reference);
        Ok(())
    }

    /// Inline Verum records in a live raw allocation use the same Value
    /// slots as a heap record, without a header. Keep the allocation base
    /// (not an interior record address) as the revocation owner.
    pub(crate) fn expose_raw_field(
        &mut self,
        owner: usize,
        len: usize,
        offset: usize,
    ) -> InterpreterResult<()> {
        let access = Capabilities::new(Capabilities::READ | Capabilities::WRITE);
        let reference = self.project_raw_slot(owner, len, offset, access)?;
        self.projections.exposed_fields.insert(owner + offset, reference);
        Ok(())
    }

    pub(crate) fn borrow_exposed_field(
        &mut self,
        address: usize,
        allowed: u16,
    ) -> InterpreterResult<Option<Value>> {
        let Some(reference) = self.projections.exposed_fields.get(&address).copied() else {
            return Ok(None);
        };
        self.attenuate_reference(reference, allowed).map(Some)
    }

    /// A Value-slot container backing exported as a raw address (e.g. `List.as_ptr()`)
    /// still holds VM `Value` slots until that backing allocation is retired.
    pub(crate) fn export_value_array(&mut self, owner: usize, data: usize, len: usize) {
        if len >= std::mem::size_of::<Value>() {
            self.projections
                .exposed_value_arrays
                .insert(owner, (data, len));
        }
    }

    /// A physical address exported from a live record or Value-slot container
    /// backing still holds a VM Value. Revoking the owner's projections removes
    /// the address before reuse.
    pub(crate) fn is_exposed_value_field(&self, address: usize) -> bool {
        if self.projections.exposed_fields.contains_key(&address) {
            return true;
        }
        let width = std::mem::size_of::<Value>();
        self.projections.exposed_value_arrays.values().any(|&(data, len)| {
            address >= data
                && address - data <= len - width
                && (address - data).is_multiple_of(width)
        })
    }

    /// The caller proves the live raw allocation's base and extent. Its
    /// deallocator revokes the owner's tickets before releasing that storage.
    pub(crate) fn project_raw_slot(
        &mut self,
        owner: usize,
        len: usize,
        offset: usize,
        caps: Capabilities,
    ) -> InterpreterResult<Value> {
        let target = HeapSlotRef::raw_value(owner, len, offset, caps);
        self.resolve_slot(target)?;
        // A field projection keeps the allocation's storage fixed. Other
        // fields and shared views retain their tickets until owner retirement.
        self.cache_projection(target)
    }

    /// A declaration owns this word until the interpreter releases its state.
    /// A new exclusive borrow invalidates prior grants to the same word.
    pub(crate) fn borrow_static_value(&mut self, word: &std::cell::Cell<Value>, caps: Capabilities) -> InterpreterResult<Value> {
        let target = HeapSlotRef::raw_value(word.as_ptr() as usize, std::mem::size_of::<Value>(), 0, caps);
        self.issue_independent_element(target)
    }

    pub(crate) fn borrow_static_scalar(
        &mut self, cell: &crate::interpreter::registers::NativeScalarCell, caps: Capabilities,
    ) -> InterpreterResult<Value> {
        let layout = cell.native_layout();
        let mut target = HeapSlotRef::raw_value(cell.address() as usize, layout.width(), 0, caps);
        target.shape = ProjectionShape::Element(ProjectionEncoding::Native(layout));
        self.issue_independent_element(target)
    }

    fn issue_projection(&mut self, target: HeapSlotRef) -> InterpreterResult<Value> {
        self.resolve_slot(target)?;
        let owner = target.owner;
        let exclusive = target.caps.has(Capabilities::WRITE);
        if exclusive
            || self
                .projections
                .owners
                .get(&owner)
                .is_some_and(|previous| previous.exclusive)
        {
            self.revoke_projections(owner);
        }
        self.cache_projection(target)
    }

    fn cache_projection(&mut self, target: HeapSlotRef) -> InterpreterResult<Value> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT_TICKET: AtomicU64 = AtomicU64::new(1);
        if let SlotStorage::Object { generation, .. } = target.storage {
            let high = &mut self.projections.max_projected_generation;
            *high = (*high).max(generation);
        }
        let owner_slots = self
            .projections
            .owners
            .get_or_insert_default(target.owner);
        owner_slots.exclusive |= target.caps.has(Capabilities::WRITE);
        let grants = owner_slots.slots.entry_or_default(target.place());
        let id = if let Some((_, id)) = grants.iter().find(|(caps, _)| *caps == target.caps) {
            *id
        } else {
            let id = NEXT_TICKET
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
                    id.checked_add(1).filter(|next| Value::projected_slot(*next).is_some())
                })
                .map_err(|_| InterpreterError::InvalidOperand {
                    message: "managed projection tickets exhausted".into(),
                })?;
            self.projections.slots.insert(id, target);
            grants.push((target.caps, id));
            id
        };
        Ok(Value::projected_slot(id).expect("ticket bounded by the handle format"))
    }

    /// Derive a restricted view while retaining the same revocable owner.
    pub(crate) fn attenuate_reference(
        &mut self,
        value: Value,
        allowed: u16,
    ) -> InterpreterResult<Value> {
        if let Some(id) = value.projection_id() {
            let mut target = self.projection_target(id)?;
            self.resolve_slot(target)?;
            target.caps = target.caps.attenuate(!allowed);
            self.cache_projection(target)
        } else {
            Ok(Value::from_thin_ref(
                self.thin_ref(value)?.attenuate(!allowed),
            ))
        }
    }

    /// Promote a live interior-mutability reference (e.g. `MutexGuard.data_mut`)
    /// to an exclusive mutable reference (`READ | WRITE | EXCLUSIVE`) while
    /// preserving owner liveness, generation/epoch checks, and backing storage
    /// restrictions enforced by `resolve_slot`.
    pub(crate) fn promote_exclusive_reference(
        &mut self,
        value: Value,
    ) -> InterpreterResult<Value> {
        if let Some(id) = value.projection_id() {
            let mut target = self.projection_target(id)?;
            self.resolve_slot(target)?;
            target.caps = Capabilities::MUT_EXCLUSIVE;
            self.cache_projection(target)
        } else {
            let tr = self.thin_ref(value)?;
            Ok(Value::from_thin_ref(ThinRef::new(
                tr.ptr,
                tr.generation,
                tr.epoch(),
                Capabilities::MUT_EXCLUSIVE,
            )))
        }
    }

    /// Includes managed slots, raw field grants and exported Value arrays.
    /// The key is the owning allocation, independent of the element offset.
    #[inline]
    pub(crate) fn has_projections(&self, owner: usize) -> bool {
        (!self.projections.owners.is_empty() && self.projections.owners.contains_key(&owner))
            || (!self.projections.exposed_value_arrays.is_empty()
                && self.projections.exposed_value_arrays.contains_key(&owner))
    }

    #[inline]
    pub(crate) fn revoke_projections(&mut self, owner: usize) {
        if self.projections.owners.is_empty() && self.projections.exposed_value_arrays.is_empty() {
            return;
        }
        self.revoke_projections_slow(owner);
    }

    #[cold]
    #[inline(never)]
    fn revoke_projections_slow(&mut self, owner: usize) {
        if !self.projections.exposed_value_arrays.is_empty() {
            self.projections.exposed_value_arrays.remove(&owner);
        }
        if !self.projections.owners.is_empty()
            && let Some(slots) = self.projections.owners.remove(&owner)
        {
            slots.slots.for_each_owned(|target, grants| {
                for (_, id) in grants {
                    self.projections.slots.remove(&id);
                }
                if self.projections.exposed_fields.is_empty() { return; }
                let base = match target.storage {
                    SlotStorage::Object { backing_field: None, backing, .. } if backing == owner => {
                        owner + OBJECT_HEADER_SIZE
                    }
                    SlotStorage::Raw { .. } => owner,
                    _ => return,
                };
                self.projections.exposed_fields.remove(&(base + target.offset));
            });
        }
    }

    /// Read a preserved reference snapshot without accessing its pointee.
    /// Register references, raw addresses and raw projection tickets do not
    /// carry an epoch snapshot; current heap state cannot reconstruct it.
    pub(crate) fn reference_epoch_caps(&self, value: Value) -> InterpreterResult<u32> {
        if let Some(id) = value.projection_id() {
            let slot = self
                .projections
                .slots
                .get(&id)
                .ok_or(InterpreterError::CbgrViolation {
                    kind: CbgrViolationKind::UseAfterFree,
                    ptr: 0,
                })?;
            if let SlotStorage::Object { epoch, .. } = slot.storage {
                return Ok((u32::from(epoch) << verum_common::layout::CAPS_BITS)
                    | u32::from(slot.caps.0));
            }
        } else if let Some(reference) = value.try_as_thin_ref() {
            return Ok(reference.epoch_caps);
        } else if let Some(reference) = value.try_as_fat_ref() {
            return Ok(reference.thin.epoch_caps);
        }
        Err(InterpreterError::InvalidOperand {
            message: "GetEpochCaps requires a preserved reference epoch/capability snapshot".into(),
        })
    }

    /// Resolve direct and managed thin references at the memory boundary.
    pub(crate) fn thin_ref(&self, value: Value) -> InterpreterResult<ThinRef> {
        if let Some(id) = value.projection_id() {
            let slot = self
                .projections
                .slots
                .get(&id)
                .ok_or(InterpreterError::CbgrViolation {
                    kind: CbgrViolationKind::UseAfterFree,
                    ptr: 0,
                })?;
            if slot.shape != ProjectionShape::Element(ProjectionEncoding::Value) {
                return Err(invalid("typed sequence projection is not a Value slot"));
            }
            return self.export_slot(*slot);
        }
        value.raw_thin_ref()
    }

    fn projection_target(&self, id: u64) -> InterpreterResult<HeapSlotRef> {
        self.projections
            .slots
            .get(&id)
            .copied()
            .ok_or(InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ptr: 0,
            })
    }

    /// The caller supplies a checked storage view from the existing container
    /// resolver. Raw storage is registered under its allocator base so the
    /// existing deallocation path revokes every derived ticket before release.
    pub(crate) fn project_sequence(
        &mut self,
        owner: usize,
        backing_field: usize,
        backing_value: Value,
        data: *mut u8,
        raw_extent: Option<(usize, usize)>,
        len: usize,
        encoding: ProjectionEncoding,
        caps: Capabilities,
    ) -> InterpreterResult<Value> {
        if !self.contains(owner as *const ObjectHeader) {
            return Err(invalid("sequence owner is not a live managed object"));
        }
        // SAFETY: the existing storage resolver and membership prove the owner.
        let header = unsafe { &*(owner as *const ObjectHeader) };
        let link = ContainerLink {
            owner,
            generation: header.generation,
            epoch: header.epoch,
            backing_field,
            backing_value,
        };
        let backing = self.backing_view(data);
        let (root, offset, storage) = if let Some(base) = backing.owner {
            // SAFETY: backing_view established exact managed membership.
            let header = unsafe { &*base.cast::<ObjectHeader>() };
            (
                owner,
                0,
                SlotStorage::Object {
                    backing: base as usize,
                    backing_field: None,
                    generation: header.generation,
                    epoch: header.epoch,
                },
            )
        } else if let Some((base, extent)) = raw_extent {
            let offset = (data as usize)
                .checked_sub(base)
                .ok_or_else(|| invalid("sequence starts before its allocation"))?;
            (base, offset, SlotStorage::Raw { len: extent })
        } else if len == 0 && data.is_null() {
            // Empty containers have no backing. A zero-length span still has
            // its actual owner incarnation and cannot authorize an element.
            (
                owner,
                0,
                SlotStorage::Object {
                    backing: owner,
                    backing_field: None,
                    generation: header.generation,
                    epoch: header.epoch,
                },
            )
        } else {
            return Err(invalid("sequence backing has no live allocation authority"));
        };
        let target = HeapSlotRef {
            owner: root,
            offset,
            caps,
            storage,
            shape: ProjectionShape::Slice { len, encoding },
            container: Some(link),
        };
        self.issue_projection(target)
    }

    pub(crate) fn projection_capabilities(
        &self,
        value: Value,
    ) -> InterpreterResult<Option<Capabilities>> {
        value
            .projection_id()
            .map(|id| {
                self.resolve_slot(self.projection_target(id)?)
                    .map(|r| r.capabilities())
            })
            .transpose()
    }

    /// Validate the issuing owner and observe the address without reading the pointee.
    pub(crate) fn projection_address(&self, value: Value) -> InterpreterResult<Option<usize>> {
        value.projection_id().map(|id| {
            self.export_slot(self.projection_target(id)?).map(|reference| reference.ptr as usize)
        }).transpose()
    }

    pub(crate) fn projection_len(&self, value: Value) -> InterpreterResult<Option<usize>> {
        let Some(id) = value.projection_id() else {
            return Ok(None);
        };
        let target = self.projection_target(id)?;
        require(
            self.resolve_slot(target)?.capabilities(),
            Capabilities::READ,
        )?;
        Ok(match target.shape {
            ProjectionShape::Slice { len, .. } => Some(len),
            _ => None,
        })
    }

    /// Derived projections share their parent's revocation domain. Creating a
    /// subview must not issue a new exclusive owner borrow and retire its parent.
    pub(crate) fn project_subsequence(
        &mut self,
        source: Value,
        start: usize,
        len: usize,
        allowed: Capabilities,
    ) -> InterpreterResult<Value> {
        let mut target = self.projection_target(
            source
                .projection_id()
                .ok_or_else(|| invalid("expected a sequence projection"))?,
        )?;
        let ProjectionShape::Slice {
            len: available,
            encoding,
        } = target.shape
        else {
            return Err(invalid("expected a sequence projection"));
        };
        let rights = self
            .resolve_slot(target)?
            .capabilities()
            .intersect(&allowed);
        require(rights, Capabilities::READ)?;
        if start > available || len > available - start {
            return Err(invalid("slice range exceeds its owner-backed view"));
        }
        target.offset = start
            .checked_mul(encoding.width())
            .and_then(|bytes| target.offset.checked_add(bytes))
            .ok_or_else(|| invalid("slice range byte offset overflow"))?;
        target.shape = ProjectionShape::Slice { len, encoding };
        target.caps = rights;
        self.resolve_slot(target)?;
        self.cache_projection(target)
    }

    pub(crate) fn project_sequence_element(
        &mut self,
        source: Value,
        index: usize,
        allowed: Capabilities,
    ) -> InterpreterResult<Value> {
        let mut target = self.sequence_element(source, index, allowed)?;
        let (_, encoding) = target.shape.layout();
        target.shape = ProjectionShape::Element(encoding);
        self.cache_projection(target)
    }

    fn sequence_element(
        &self,
        source: Value,
        index: usize,
        allowed: Capabilities,
    ) -> InterpreterResult<HeapSlotRef> {
        let mut target = self.projection_target(
            source
                .projection_id()
                .ok_or_else(|| invalid("expected a sequence projection"))?,
        )?;
        let ProjectionShape::Slice { len, encoding } = target.shape else {
            return Err(invalid("expected a sequence projection"));
        };
        let rights = self
            .resolve_slot(target)?
            .capabilities()
            .intersect(&allowed);
        require(rights, Capabilities::READ)?;
        if index >= len {
            return Err(InterpreterError::IndexOutOfBounds {
                index: index as i64,
                length: len,
            });
        }
        target.offset = index
            .checked_mul(encoding.width())
            .and_then(|n| target.offset.checked_add(n))
            .ok_or_else(|| invalid("sequence element offset overflow"))?;
        target.shape = ProjectionShape::Element(encoding);
        target.caps = rights;
        Ok(target)
    }

    /// Sized raw operations may access a managed element only in its complete
    /// physical encoding. A ticket never authorizes a partial Value or an
    /// unchecked address, even when its source reference uses the unsafe tier.
    fn scalar_projection(
        &self,
        value: Value,
        width: u8,
    ) -> InterpreterResult<Option<HeapSlotRef>> {
        let Some(id) = value.projection_id() else {
            return Ok(None);
        };
        let target = self.projection_target(id)?;
        let ProjectionShape::Element(encoding) = target.shape else {
            return Err(invalid("a sequence view is not a scalar element"));
        };
        if usize::from(width) != encoding.width() {
            return Err(invalid("scalar width does not match managed element encoding"));
        }
        Ok(Some(target))
    }

    pub(crate) fn read_projected_scalar(
        &self,
        value: Value,
        width: u8,
    ) -> InterpreterResult<Option<Value>> {
        let Some(target) = self.scalar_projection(value, width)? else { return Ok(None) };
        if matches!(target.shape, ProjectionShape::Element(ProjectionEncoding::Packed(_))) {
            let slot = self.resolve_slot(target)?;
            require(slot.capabilities(), Capabilities::READ)?;
            // SAFETY: scalar_projection matched the complete inline element width.
            let bytes = unsafe { std::slice::from_raw_parts(slot.ptr, width as usize) };
            let kind = match width {
                2 => crate::module::CType::U16,
                4 => crate::module::CType::U32,
                8 => crate::module::CType::U64,
                _ => return Err(invalid("invalid packed scalar width")),
            };
            return crate::ffi::read_native_scalar(kind, bytes).map(Some)
                .ok_or_else(|| invalid("invalid packed scalar width"));
        }
        self.read_projection(target).map(Some)
    }

    /// A typed dereference reads the whole VM value from a slot, or decodes
    /// the declared scalar from a packed element of the same physical width.
    pub(crate) fn read_projected_scalar_reference(
        &self,
        reference: Value,
        kind: crate::module::CType,
        width: u8,
    ) -> InterpreterResult<Option<Value>> {
        let Some(id) = reference.projection_id() else {
            return Ok(None);
        };
        let target = self.projection_target(id)?;
        if let ProjectionShape::Element(encoding) = target.shape && encoding != ProjectionEncoding::Value {
            if usize::from(width) != encoding.width() { return Err(invalid("scalar width differs from its packed element")); }
            let slot = self.resolve_slot(target)?;
            require(slot.capabilities(), Capabilities::READ)?;
            // SAFETY: resolve_slot verified the complete scalar extent and lifetime.
            let bytes = unsafe { std::slice::from_raw_parts(slot.ptr, encoding.width()) };
            return crate::ffi::read_native_scalar(kind, bytes).map(Some)
                .ok_or_else(|| invalid("invalid packed scalar type"));
        }
        self.read_projection(target).map(Some)
    }

    pub(crate) fn write_projected_scalar(
        &self,
        target: Value,
        value: Value,
        width: u8,
    ) -> InterpreterResult<bool> {
        let Some(target) = self.scalar_projection(target, width)? else {
            return Ok(false);
        };
        self.write_projection(target, value)?;
        Ok(true)
    }

    /// Resolve the storage and capabilities of a live element for one operation.
    pub(crate) fn projection_storage(
        &self,
        reference: Value,
        mut required: u16,
    ) -> InterpreterResult<Option<(*mut u8, ProjectionEncoding)>> {
        let Some(id) = reference.projection_id() else {
            return Ok(None);
        };
        let target = self.projection_target(id)?;
        let ProjectionShape::Element(encoding) = target.shape else {
            return Err(invalid("a sequence view is not an element slot"));
        };
        let slot = self.export_slot(target)?;
        if required & Capabilities::WRITE != 0 && target.container.is_some() {
            required |= Capabilities::EXCLUSIVE;
        }
        require(slot.capabilities(), required)?;
        Ok(Some((slot.ptr, encoding)))
    }

    pub(crate) fn read_projected_element(&self, value: Value) -> InterpreterResult<Value> {
        let target = self.projection_target(
            value
                .projection_id()
                .ok_or_else(|| invalid("expected an element projection"))?,
        )?;
        self.read_projection(target)
    }
    pub(crate) fn read_projected_index(
        &self,
        value: Value,
        index: usize,
    ) -> InterpreterResult<Value> {
        self.read_projection(self.sequence_element(value, index, Capabilities::FULL)?)
    }
    fn read_projection(&self, target: HeapSlotRef) -> InterpreterResult<Value> {
        let ProjectionShape::Element(encoding) = target.shape else {
            return Err(invalid("a sequence view is not an element slot"));
        };
        let reference = self.resolve_slot(target)?;
        require(reference.capabilities(), Capabilities::READ)?;
        // SAFETY: lifetime and the encoding-specific complete extent were checked.
        Ok(unsafe { encoding.read(reference.ptr, 0) })
    }
    pub(crate) fn write_projected_element(
        &self,
        target: Value,
        value: Value,
    ) -> InterpreterResult<()> {
        self.write_projection(
            self.projection_target(
                target
                    .projection_id()
                    .ok_or_else(|| invalid("expected an element projection"))?,
            )?,
            value,
        )
    }
    pub(crate) fn write_projected_index(
        &self,
        target: Value,
        index: usize,
        value: Value,
        allowed: Capabilities,
    ) -> InterpreterResult<()> {
        self.write_projection(self.sequence_element(target, index, allowed)?, value)
    }
    fn write_projection(&self, target: HeapSlotRef, value: Value) -> InterpreterResult<()> {
        let ProjectionShape::Element(encoding) = target.shape else {
            return Err(invalid("a sequence view is not an element slot"));
        };
        let reference = self.resolve_slot(target)?;
        require(
            reference.capabilities(),
            if target.container.is_some() {
                Capabilities::WRITE | Capabilities::EXCLUSIVE
            } else {
                Capabilities::WRITE
            },
        )?;
        match encoding {
            ProjectionEncoding::Value => {
                // SAFETY: the checked, writable extent is one complete Value slot.
                unsafe { reference.ptr.cast::<Value>().write(value) };
            }
            ProjectionEncoding::Byte => {
                let byte = value
                    .try_as_i64()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(|| invalid("packed Byte projection requires a value in 0..=255"))?;
                // SAFETY: the checked, writable extent is exactly one byte.
                unsafe { reference.ptr.write(byte) };
            }
            ProjectionEncoding::Native(layout) => {
                // SAFETY: resolve_slot and require checked the complete scalar and write authority.
                if !unsafe { layout.write(reference.ptr, value) } {
                    return Err(invalid("value differs from the declared scalar storage"));
                }
            }
            ProjectionEncoding::Packed(id) => {
                validate_packed_write(id, value)?;
                // SAFETY: the checked writable extent contains one element of this format.
                unsafe { super::typed_array_store_element(id, reference.ptr, 0, value) }.expect("checked packed scalar");
            }
        }
        Ok(())
    }

    /// Require the exact live header and the allocator's own payload
    /// bound before exposing an array prefix, even through a cached view.
    fn checked_owner_header(&self, address: usize) -> Option<(NonNull<ObjectHeader>, &ObjectHeader)> {
        let (ptr, physical) = self.objects.allocation(address as *const ObjectHeader)?;
        // SAFETY: the directory supplied the live, aligned header. Its
        // lifetime is bounded by the shared borrow of this heap.
        let header = unsafe { ptr.as_ref() };
        (header.is_valid() && header.size as usize <= physical).then_some((ptr, header))
    }

    fn projection_header(&self, address: usize) -> Option<&ObjectHeader> {
        self.checked_owner_header(address).map(|(_, header)| header)
    }

    fn resolve_slot(&self, slot: HeapSlotRef) -> InterpreterResult<ThinRef> {
        let stale = || InterpreterError::CbgrViolation {
            kind: CbgrViolationKind::UseAfterFree,
            ptr: slot.owner,
        };
        let (count, encoding) = slot.shape.layout();
        let bytes = count.checked_mul(encoding.width()).ok_or_else(stale)?;
        let alignment = encoding.width();
        let mut capabilities = slot.caps;
        if let Some(link) = slot.container {
            let owner = self.projection_header(link.owner).ok_or_else(stale)?;
            let field_offset = link
                .backing_field
                .checked_mul(std::mem::size_of::<Value>())
                .ok_or_else(stale)?;
            if owner.generation != link.generation
                || owner.epoch != link.epoch
                || field_offset
                    .checked_add(std::mem::size_of::<Value>())
                    .is_none_or(|end| end > owner.size as usize)
            {
                return Err(stale());
            }
            // SAFETY: the checked live owner extent contains this backing field.
            let current = unsafe {
                *((link.owner as *const u8)
                    .add(OBJECT_HEADER_SIZE + field_offset)
                    .cast::<Value>())
            };
            if current != link.backing_value {
                return Err(stale());
            }
            capabilities = restrict_storage_access(capabilities, owner.capabilities);
        }
        let (backing, backing_field, generation, epoch) = match slot.storage {
            SlotStorage::Raw { len } => {
                let address = slot.owner.checked_add(slot.offset).ok_or_else(stale)?;
                if !address.is_multiple_of(alignment)
                    || slot.offset.checked_add(bytes).is_none_or(|end| end > len)
                {
                    return Err(stale());
                }
                // Raw allocations use revocable tickets as their lifetime
                // authority. A freed allocation cannot reissue an old ticket.
                return Ok(ThinRef::new(address as *mut u8, 0, 0, capabilities));
            }
            SlotStorage::Object {
                backing,
                backing_field,
                generation,
                epoch,
            } => (backing, backing_field, generation, epoch),
        };
        let owner = self.projection_header(slot.owner).ok_or_else(stale)?;
        let header = if backing == slot.owner {
            owner
        } else {
            self.projection_header(backing).ok_or_else(stale)?
        };
        if let Some(backing_field) = backing_field {
            let field_offset = backing_field
                .checked_mul(std::mem::size_of::<Value>())
                .ok_or_else(stale)?;
            if field_offset
                .checked_add(std::mem::size_of::<Value>())
                .is_none_or(|end| end > owner.size as usize)
            {
                return Err(stale());
            }
            // SAFETY: the live owner and checked field extent contain a Value.
            let current_backing = unsafe {
                *((slot.owner as *const u8)
                    .add(OBJECT_HEADER_SIZE + field_offset)
                    .cast::<Value>())
            };
            if !current_backing.is_regular_ptr()
                || current_backing.as_ptr::<u8>() as usize != backing
            {
                return Err(stale());
            }
        }
        if header.generation != generation
            || header.epoch != epoch
            || slot.offset % alignment != 0
            || slot
                .offset
                .checked_add(bytes)
                .is_none_or(|end| end > header.size as usize)
        {
            return Err(stale());
        }
        // SAFETY: the exact live backing covers the complete checked lane.
        let ptr = unsafe { (backing as *mut u8).add(OBJECT_HEADER_SIZE + slot.offset) };
        Ok(ThinRef::new(
            ptr,
            header.generation,
            header.epoch,
            restrict_storage_access(capabilities, header.capabilities),
        ))
    }
}

pub(crate) fn validate_packed_write(id: crate::TypeId, value: Value) -> InterpreterResult<()> {
    let valid = match super::typed_array_element_spec(id) {
        Some((_, true)) => value.try_as_f64().is_some(),
        Some((8, false)) => value.try_as_i64().is_some(),
        Some((width, false)) => value.try_as_i64().is_some_and(|n| {
            let bits = width * 8;
            (-(1_i64 << (bits - 1))..=(1_i64 << bits) - 1).contains(&n)
        }),
        None => false,
    };
    valid.then_some(()).ok_or_else(|| invalid("value differs from the packed scalar format"))
}

fn invalid(message: &str) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into(),
    }
}
fn require(actual: Capabilities, required: u16) -> InterpreterResult<()> {
    if actual.0 & required == required {
        Ok(())
    } else {
        Err(InterpreterError::CapabilityDenied {
            required: u64::from(required),
            actual: u64::from(actual.0),
        })
    }
}

/// Allocation headers restrict memory access. Exclusivity and delegation belong
/// to the incoming reference; a READ|WRITE allocation neither grants nor erases
/// that borrow authority.
fn restrict_storage_access(reference: Capabilities, allocation: u16) -> Capabilities {
    reference.attenuate((Capabilities::READ | Capabilities::WRITE) & !allocation)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::TypeId;

    #[test]
    fn exposed_record_field_views_restrict_rights_and_expire_with_the_owner() {
        let mut heap = Heap::new();
        let stride = std::mem::size_of::<Value>();
        let object = heap.alloc(TypeId(50_001), 2 * stride).unwrap();
        let first = object.data_ptr() as usize;
        let second = first + stride;
        let owner = object.as_ptr() as usize;
        heap.expose_object_field(owner, stride).unwrap();

        let read = heap.borrow_exposed_field(second, Capabilities::READ_ONLY.0).unwrap().unwrap();
        let write = heap.borrow_exposed_field(second, u16::MAX).unwrap().unwrap();
        let rights = |heap: &Heap, view| heap.projection_capabilities(view).unwrap().unwrap().0;
        assert_eq!(rights(&heap, read), Capabilities::READ);
        assert_eq!(rights(&heap, write), Capabilities::READ | Capabilities::WRITE);
        assert!(heap.borrow_exposed_field(first, u16::MAX).unwrap().is_none());
        heap.expose_object_field(owner, stride).unwrap();
        assert_eq!(heap.borrow_exposed_field(second, u16::MAX).unwrap().unwrap().bits(), write.bits());

        // SAFETY: the heap owns this live object. Only tickets are examined after free.
        unsafe { heap.free(object) };
        assert!(heap.borrow_exposed_field(second, u16::MAX).unwrap().is_none());
        for view in [read, write] {
            assert!(matches!(heap.projection_capabilities(view),
                Err(InterpreterError::CbgrViolation { kind: CbgrViolationKind::UseAfterFree, .. })));
        }
    }
}
