//! Unsafe storage operations retain their container's encoding and extent.
use super::super::super::{
    error::{InterpreterError, InterpreterResult},
    heap,
    state::InterpreterState,
};
use super::super::DispatchResult;
use super::{arith_helpers::exact_int, bytecode_io::read_reg, cbgr_helpers::resolve_receiver};
use crate::value::{Capabilities, Value};
use super::cbgr_helpers::ReceiverPlace;

#[cfg(test)]
#[path = "../../../../tests/interpreter/gete_extent.rs"]
mod gete_extent;

fn invalid(message: impl Into<verum_common::Text>) -> InterpreterError {
    InterpreterError::Panic {
        message: message.into().into_string(),
    }
}

/// The same array type can be backed by a repeated literal (List) or
/// direct inline slots (ARRAY). A List declaration accepts only the former.
#[derive(Clone, Copy)]
pub(crate) enum ViewStorage {
    List,
    Array { length: Option<u64> },
    ArrayField { length: u64 },
}

pub(crate) fn resolve_live_list_view(
    state: &InterpreterState,
    receiver: Value,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    resolve_live_indexed_view::<false>(state, receiver, ViewStorage::List, writable)
}

#[inline]
fn exposed(state: &InterpreterState, address: usize) -> bool {
    state.heap.has_projections(address) || state.source_heap_slots.contains_key(&address)
}

/// Select the storage layout from one live owner lookup. In particular a
/// direct array does not pass through a failing List descriptor decode.
/// The loan and both physical allocations are checked anew on every entry.
/// A group keeps the same field through several calls. Select the stricter
/// loan rule at compile time without changing the storage representation.
pub(crate) fn resolve_live_indexed_view<const GROUP: bool>(
    state: &InterpreterState,
    receiver: Value,
    shape: ViewStorage,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    if state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
    {
        return None;
    }
    if GROUP && !receiver.is_regular_ptr() {
        return None;
    }
    let place = super::cbgr_helpers::resolve_receiver_place(state, receiver).ok()?;
    if GROUP
        && (place.reference.bits() != receiver.bits() || place.value.bits() != receiver.bits())
    {
        return None;
    }
    if !place.capabilities.has(Capabilities::READ) || !place.value.is_regular_ptr() {
        return None;
    }
    if writable {
        place.require_write().ok()?;
    }
    let length = match shape {
        ViewStorage::List => None,
        ViewStorage::Array { length } => length,
        ViewStorage::ArrayField { length } => Some(length),
    };
    let hint = match length {
        Some(n) => usize::try_from(n).ok()?.checked_mul(size_of::<Value>())?,
        None => 0,
    };
    let allocation = state.heap.exact_backing(place.value.as_ptr())?;
    let owner = allocation.owner?;
    // SAFETY: exact_backing proved exact membership and returned the
    // allocator's live pointer. No guest code executes during validation.
    let header = unsafe { &*owner.cast::<heap::ObjectHeader>() };
    let bytes = allocation.payload_size?;
    // A sequence projection is indexed by the container, even when its
    // payload is a separate allocation. Check the backing independently
    // below, since it may also be the root of its own projection.
    if bytes != header.size as usize || (writable && exposed(state, owner.addr())) {
        return None;
    }
    let extent = if writable {
        Extent::ManagedWrite
    } else {
        Extent::ManagedRead
    };
    if header.type_id == crate::TypeId::ARRAY {
        // A fixed array embedded in a record must be the field's own
        // direct object. Only an individual call can follow an indirect List.
        if matches!(shape, ViewStorage::List)
            || (matches!(shape, ViewStorage::ArrayField { .. })
                && receiver.bits() != place.value.bits())
            || !header.is_valid()
            || header.flags.contains(heap::ObjectFlags::VARIANT)
            || !bytes.is_multiple_of(size_of::<Value>())
            || length.is_some_and(|_| bytes != hint)
            || !header.has_capability(extent.required())
        {
            return None;
        }
        return Some((allocation.data.cast(), (bytes / size_of::<Value>()) as u64));
    }
    if header.type_id != crate::TypeId::LIST {
        return None;
    }
    // SAFETY: the exact allocation, live header and physical extent were
    // verified above. Decode the descriptor before releasing the heap loan.
    let (storage, exact_backing) =
        unsafe { Storage::from_descriptor::<true>(state, owner.cast(), extent) }.ok()?;
    if length.is_some_and(|n| n != storage.len as u64) {
        return None;
    }
    if storage.capacity == 0 && storage.data.is_null() {
        return Some((std::ptr::null_mut(), 0));
    }
    // JIT borrows only a complete managed backing, never a payload alias.
    let backing = exact_backing?;
    if writable && exposed(state, backing) {
        return None;
    }
    Some((storage.data.cast(), storage.len as u64))
}

#[derive(Clone, Copy)]
enum Extent {
    Physical,
    LiveRead,
    Copy,
    LiveWrite,
    ManagedRead,
    ManagedWrite,
}

impl Extent {
    fn managed(self) -> bool {
        matches!(self, Self::ManagedRead | Self::ManagedWrite)
    }

    /// Reference authority is checked by the caller. Both allocations can
    /// further restrict access. Never treat READ alone as READ plus WRITE.
    #[inline]
    fn required(self) -> u16 {
        match self {
            Self::Physical => 0,
            Self::LiveRead | Self::ManagedRead | Self::Copy => Capabilities::READ,
            Self::LiveWrite | Self::ManagedWrite => Capabilities::READ | Capabilities::WRITE,
        }
    }

    #[inline]
    fn check_access(self, actual: u16) -> InterpreterResult<()> {
        super::byte_span::require(actual, self.required() & !actual)
    }
}

/// The register loan and the live owner independently constrain indexed
/// access. Keep direct GetE/SetE and native array admission on the same
/// permission mask as managed List descriptors and their backings.
#[inline]
pub(super) fn check_index_access(actual: u16, writable: bool) -> InterpreterResult<()> {
    let extent = if writable {
        Extent::LiveWrite
    } else {
        Extent::LiveRead
    };
    extent.check_access(actual)
}

/// Exact membership for one indexed operation. Only a mutable VM borrow
/// can attach the original receiver place and make a store available.
pub(super) struct IndexOwner<'vm, Loan = ()> {
    state: &'vm InterpreterState,
    owner: *mut heap::ObjectHeader,
    loan: Loan,
}

impl<'vm> IndexOwner<'vm> {
    #[inline]
    pub(super) fn lookup(state: &'vm InterpreterState, value: Value) -> Option<Self> {
        if !value.is_regular_ptr() {
            return None;
        }
        let owner = value.as_ptr::<heap::ObjectHeader>();
        (!owner.is_null() && state.heap.contains(owner)).then_some(Self { state, owner, loan: () })
    }

    #[inline]
    pub(super) fn for_store(
        state: &'vm mut InterpreterState,
        place: &'vm ReceiverPlace,
    ) -> Option<IndexOwner<'vm, &'vm ReceiverPlace>> {
        let Self { state, owner, .. } = Self::lookup(state, place.value)?;
        Some(IndexOwner { state, owner, loan: place })
    }

    /// GetE reads the initialized prefix. Return the address as a Hessian
    /// identity only, before the destination register can replace the owner.
    #[inline]
    pub(super) fn read_list(self, index: Value) -> InterpreterResult<(Value, *mut u8)> {
        let storage = self.storage(Extent::LiveRead)?;
        storage.read_at(storage.live_index(index)?)
    }
}

impl<Loan> IndexOwner<'_, Loan> {
    #[inline]
    pub(super) fn header(&self) -> &heap::ObjectHeader {
        // SAFETY: lookup checked the exact header in the still-borrowed heap.
        unsafe { &*self.owner }
    }

    #[inline]
    fn storage(self, extent: Extent) -> InterpreterResult<Storage> {
        // SAFETY: the live pointer and its state come from the same lookup.
        // The descriptor and its separate backing still require validation.
        unsafe { Storage::from_descriptor::<false>(self.state, self.owner, extent) }
            .map(|(storage, _)| storage)
    }
}

impl IndexOwner<'_, &ReceiverPlace> {
    #[inline]
    pub(super) fn write_list(self, idx: crate::instruction::Reg, value: Value) -> InterpreterResult<()> {
        let index = self.state.get_reg(idx);
        self.write_value(index, value)
    }

    #[inline]
    fn write_value(self, index: Value, value: Value) -> InterpreterResult<()> {
        self.loan.require_write()?;
        let storage = self.storage(Extent::LiveWrite)?;
        storage.write(storage.live_index(index)?, value)
    }
}

struct Storage {
    data: *mut u8,
    encoding: crate::TypeId,
    width: usize,
    capacity: usize,
    owner: usize,
    backing: Value,
    len: usize,
}
impl Storage {
    fn resolve(state: &InterpreterState, value: Value) -> InterpreterResult<Self> {
        Self::from_owner(state, resolve_receiver(state, value)?, Extent::Physical)
    }

    fn from_owner(state: &InterpreterState, value: Value, extent: Extent) -> InterpreterResult<Self> {
        IndexOwner::lookup(state, value)
            .ok_or_else(|| invalid("List storage requires a live List object"))?
            .storage(extent)
    }

    /// The second result identifies an exact backing header for this lookup
    /// only. A managed payload address can support scalar reads without
    /// establishing that identity. Never retain it for a later invocation.
    ///
    /// # Safety
    /// `owner` must be the start of a live allocation in `state.heap`.
    /// No mutator may run between that lookup and descriptor validation.
    // The two callers consume different parts of the result. Specialize the
    // native caller to managed storage and keep a single layout decoder.
    #[inline(always)]
    unsafe fn from_descriptor<const EXACT_HEADER: bool>(
        state: &InterpreterState,
        owner: *mut heap::ObjectHeader,
        extent: Extent,
    ) -> InterpreterResult<(Self, Option<usize>)> {
        // SAFETY: exact membership is required by the caller.
        let header = unsafe { &*owner };
        if extent.managed() && header.type_id != crate::TypeId::LIST {
            return Err(invalid("expected a live direct List"));
        }
        if !matches!(extent, Extent::Physical)
            && (!header.is_valid() || header.flags.contains(heap::ObjectFlags::VARIANT))
        {
            return Err(invalid("expected a live List descriptor"));
        }
        extent.check_access(header.capabilities)?;
        let packed_copy = matches!(extent, Extent::Copy) && header.type_id == crate::TypeId::BYTE_LIST;
        if packed_copy
            && (!header.flags.contains(heap::ObjectFlags::HAS_REFS)
                || header.size as usize != 3 * std::mem::size_of::<Value>())
        {
            return Err(invalid("expected a packed byte List descriptor"));
        }
        let width =
            header.type_id.list_storage_stride().ok_or_else(|| {
                invalid(format!("unknown List storage type: {:?}", header.type_id))
            })? as usize;
        if header.size < 3 * std::mem::size_of::<Value>() as u32 {
            return Err(invalid("List storage object has a truncated header"));
        }
        // SAFETY: the declared List header contains these three Value fields.
        let fields = unsafe { (owner as *const u8).add(heap::OBJECT_HEADER_SIZE) as *const Value };
        let capacity = exact_int(unsafe { fields.add(1).read_unaligned() })
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| invalid("List storage capacity is not a nonnegative Int"))?;
        let len = exact_int(unsafe { fields.read_unaligned() })
            .and_then(|n| usize::try_from(n).ok())
            .filter(|&n| n <= capacity)
            .ok_or_else(|| invalid("List storage length exceeds capacity"))?;
        let backing_value = unsafe { fields.add(2).read_unaligned() };
        let data = if backing_value.is_regular_ptr() {
            backing_value.as_ptr::<u8>()
        } else if capacity == 0 && backing_value.is_nil() {
            std::ptr::null_mut()
        } else if extent.managed() {
            return Err(invalid("expected a managed List backing"));
        } else if backing_value.is_int() {
            backing_value.try_as_u128_bits()
                .and_then(|bits| usize::try_from(bits).ok())
                .ok_or_else(|| invalid("List storage backing address exceeds pointer width"))? as *mut u8
        } else if packed_copy {
            return Err(invalid("invalid packed byte List backing address"));
        } else {
            std::ptr::null_mut()
        };
        let storage = |data| Self {
            data,
            encoding: header.type_id,
            width,
            capacity,
            owner: owner as usize,
            backing: backing_value,
            len,
        };
        if capacity == 0 && data.is_null() {
            return Ok((storage(data), None));
        }
        let required = capacity.checked_mul(width)
            .ok_or_else(|| invalid("List storage capacity byte extent overflow"))?;
        // Direct interpreter reads also use ManagedRead and may legitimately
        // name the first payload byte. Only the JIT mandates a header.
        let backing = if EXACT_HEADER {
            state.heap.exact_backing(data)
                .ok_or_else(|| invalid("expected an exact managed List backing"))?
        } else {
            state.heap.backing_view_for(data, required)
        };
        let extent = match (backing.owner, backing.payload_size) {
            (Some(base), Some(bytes)) => {
                if !matches!(extent, Extent::Physical) {
                    // SAFETY: both lookups supply the exact base of a live
                    // managed object. No mutation or reentry since that lookup.
                    let buffer = unsafe { &*base.cast::<heap::ObjectHeader>() };
                    if base == owner.cast() || !buffer.is_valid() {
                        return Err(invalid("expected a live separate List backing"));
                    }
                    extent.check_access(buffer.capabilities)?;
                    if packed_copy
                        && (!matches!(buffer.type_id,
                            crate::TypeId::BYTE_LIST | crate::TypeId::U8 | crate::TypeId::UNIT)
                            || buffer.flags.intersects(
                                heap::ObjectFlags::HAS_REFS | heap::ObjectFlags::VARIANT
                                | heap::ObjectFlags::HASH_BUCKETS | heap::ObjectFlags::NATIVE_ITERATOR
                                | heap::ObjectFlags::TENSOR_PAYLOAD,
                            ))
                    {
                        return Err(invalid("expected raw packed byte List storage"));
                    }
                }
                Some(bytes)
            }
            _ if extent.managed() => None,
            _ if matches!(extent, Extent::Physical) => {
                super::cbgr::bridge_extent_room(state, data.addr())
            }
            _ => {
                let (base, bytes) = super::cbgr::bridge_projection_extent(state, data.addr())?
                    .ok_or_else(|| invalid("List storage backing has no live allocation extent"))?;
                super::byte_span::check_bridge_access(state, base, extent.required())?;
                bytes.checked_sub(data.addr() - base)
            }
        }.ok_or_else(|| invalid("List storage backing has no live allocation extent"))?;
        if required > extent {
            return Err(invalid(
                "List storage capacity exceeds its allocation extent",
            ));
        }
        // Compare the decoded address while the allocator's live base is in
        // hand. The data pointer always comes from the allocator.
        let exact_backing = backing.owner.filter(|&base| base == data).map(|base| base.addr());
        Ok((storage(backing.data), exact_backing))
    }

    fn live_index(&self, index: Value) -> InterpreterResult<i64> {
        let index = exact_int(index).ok_or_else(|| invalid("List index is not a representable Int"))?;
        if !usize::try_from(index).is_ok_and(|n| n < self.len) {
            return Err(InterpreterError::IndexOutOfBounds { index, length: self.len });
        }
        Ok(index)
    }

    fn write(&self, index: i64, value: Value) -> InterpreterResult<()> {
        let (address, _) = self.range(index, 1)?;
        if self.width == 1 {
            let byte = value.try_as_i64()
                .ok_or_else(|| invalid("packed List storage requires a byte value"))?;
            // SAFETY: range proved one byte in the selected backing.
            unsafe { address.write(byte as u8) };
        } else {
            // SAFETY: range proved one full Value in the selected backing.
            unsafe { address.cast::<Value>().write_unaligned(value) };
        }
        Ok(())
    }

    fn range(&self, index: i64, count: i64) -> InterpreterResult<(*mut u8, usize)> {
        let index =
            usize::try_from(index).map_err(|_| invalid("List storage range has negative index"))?;
        let count = usize::try_from(count)
            .map_err(|_| invalid("List storage range has negative length"))?;
        if index > self.capacity || count > self.capacity - index {
            return Err(invalid("List storage range exceeds capacity"));
        }
        if count == 0 {
            return Ok((self.data, 0));
        }
        // SAFETY: resolve proved capacity*width lies in one live allocation;
        // the subtraction-based range check avoids wrapping index+count.
        Ok((
            unsafe { self.data.add(index * self.width) },
            count * self.width,
        ))
    }
    /// The caller supplies an initialized index. The physical range and stride
    /// are checked against the same allocation for raw and managed backing.
    fn read(&self, index: i64) -> InterpreterResult<Value> {
        self.read_at(index).map(|(value, _)| value)
    }

    fn read_at(&self, index: i64) -> InterpreterResult<(Value, *mut u8)> {
        let (address, _) = self.range(index, 1)?;
        // SAFETY: range checked the allocation extent for one storage element.
        let value = unsafe {
            if self.width == 1 {
                Value::from_i64(i64::from(address.read()))
            } else {
                address.cast::<Value>().read_unaligned()
            }
        };
        Ok((value, address))
    }

    fn project(&self, state: &mut InterpreterState, capabilities: Capabilities) -> InterpreterResult<Value> {
        let encoding = if self.width == 1 {
            heap::ProjectionEncoding::Byte
        } else {
            heap::ProjectionEncoding::Value
        };
        let raw_extent = super::cbgr::bridge_projection_extent(state, self.data as usize)
            .map_err(|_| invalid("List storage backing has no live allocation extent"))?;
        state.heap.project_sequence(
            self.owner, 2, self.backing, self.data, raw_extent, self.len, encoding, capabilities,
        )
    }
}

/// Borrow the initialized storage through its existing physical-layout authority.
/// A derived view retains the incoming rights; no packed pointer is upgraded to
/// a mutable reference and no new raw-layout convention is introduced.
pub(super) fn project_view(
    state: &mut InterpreterState,
    place: &ReceiverPlace,
    start: usize,
    count: Option<usize>,
) -> InterpreterResult<Option<Value>> {
    if let Some(available) = state.heap.projection_len(place.value)? {
        let count = count.unwrap_or(available.saturating_sub(start));
        return state
            .heap
            .project_subsequence(place.value, start, count, place.capabilities)
            .map(Some);
    }
    let value = place.value;
    if !value.is_regular_ptr() || !state.heap.contains(value.as_ptr()) {
        return Ok(None);
    }
    // SAFETY: exact managed membership precedes the physical type query.
    if !unsafe { &*value.as_ptr::<heap::ObjectHeader>() }
        .type_id
        .is_list_like()
    {
        return Ok(None);
    }
    let storage = Storage::resolve(state, value)?;
    let count = count.unwrap_or(storage.len.saturating_sub(start));
    if start > storage.len || count > storage.len - start {
        return Err(invalid("slice range exceeds List length"));
    }
    let view = storage.project(state, place.capabilities)?;
    if start == 0 && count == storage.len {
        Ok(Some(view))
    } else {
        state
            .heap
            .project_subsequence(view, start, count, Capabilities::FULL)
            .map(Some)
    }
}

pub(super) fn project_element(
    state: &mut InterpreterState,
    place: &ReceiverPlace,
    index: i64,
) -> InterpreterResult<Option<Value>> {
    if let Some(len) = state.heap.projection_len(place.value)? {
        if index < 0 || index as u64 >= len as u64 {
            return Err(InterpreterError::IndexOutOfBounds { index, length: len });
        }
        return state
            .heap
            .project_sequence_element(place.value, index as usize, place.capabilities)
            .map(Some);
    }
    if !place.value.is_regular_ptr() || !state.heap.contains(place.value.as_ptr()) {
        return Ok(None);
    }
    // SAFETY: exact managed membership precedes the physical type query.
    if !unsafe { &*place.value.as_ptr::<heap::ObjectHeader>() }
        .type_id
        .is_list_like()
    {
        return Ok(None);
    }
    let storage = Storage::resolve(state, place.value)?;
    if index < 0 || index as u64 >= storage.len as u64 {
        return Err(InterpreterError::IndexOutOfBounds {
            index,
            length: storage.len,
        });
    }
    let view = storage.project(state, place.capabilities)?;
    state
        .heap
        .project_sequence_element(view, index as usize, place.capabilities)
        .map(Some)
}

/// An initialized native List prefix with the element destructor from its source declaration.
pub(super) struct OwnedElements<'heap, 'plan> {
    _heap: std::marker::PhantomData<&'heap heap::Heap>,
    storage: Storage,
    owner: *mut Value,
    len: usize,
    pub(super) element: std::borrow::Cow<'plan, crate::drop_plan::DropPlan>,
}

impl<'heap, 'plan> OwnedElements<'heap, 'plan> {
    pub(super) fn resolve(
        state: &'heap InterpreterState,
        value: Value,
        plan: &'plan crate::drop_plan::DropPlan,
    ) -> InterpreterResult<Option<Self>> {
        use crate::{
            drop_plan,
            types::{TypeId, TypeRef},
        };
        // Reject unrelated declarations before touching the allocator.
        // Keep a malformed List witness pending until the runtime carrier
        // is known. A source-layout record must still take its own glue.
        let Some(element) = plan.list_element(&state.module).transpose() else {
            return Ok(None);
        };
        if !value.is_regular_ptr() || !state.heap.contains(value.as_ptr()) {
            return Ok(None);
        }
        // SAFETY: the receiver is a live allocation in this interpreter.
        let header = unsafe { &*value.as_ptr::<heap::ObjectHeader>() };
        if !header.type_id.is_list_like() {
            return Ok(None);
        }
        let element = element.map_err(invalid)?;
        if !header.is_valid()
            || header.flags.contains(heap::ObjectFlags::VARIANT)
            || header.size as usize != 3 * std::mem::size_of::<Value>()
        {
            return Err(invalid("List destruction requires a three-field owner"));
        }
        if header.type_id == TypeId::BYTE_LIST && *element != TypeRef::Concrete(TypeId::BYTE) {
            return Err(invalid(
                "packed List storage requires a Byte element witness",
            ));
        }
        let storage = Storage::resolve(state, value)?;
        let backing = state.heap.backing_view(storage.data);
        if !storage.data.is_null()
            && (backing.owner == Some(value.as_ptr())
                || backing.owner.is_none()
                    && !state
                        .cbgr_bridge_extents
                        .contains_key(&(storage.data as usize)))
        {
            return Err(invalid(
                "List destruction requires an owned backing allocation",
            ));
        }
        if let Some(base) = backing.owner {
            // SAFETY: backing_view supplied the exact live allocation header.
            // A matching byte extent cannot transfer ownership of hash buckets.
            let allocation = unsafe { &*base.cast::<heap::ObjectHeader>() };
            if allocation.flags.contains(heap::ObjectFlags::HASH_BUCKETS) {
                return Err(invalid("List destruction cannot own hash buckets"));
            }
        }
        // SAFETY: the owner extent was checked and storage resolution validated the backing.
        let owner = unsafe {
            value
                .as_ptr::<u8>()
                .add(heap::OBJECT_HEADER_SIZE)
                .cast::<Value>()
        };
        let len = storage.len;
        let element = match plan {
            drop_plan::DropPlan::SequenceStorage { fixed_length, element, .. } => {
                if let Some(expected) = fixed_length
                    && u64::try_from(len).ok() != Some(*expected)
                {
                    return Err(invalid(format!(
                        "fixed array extent mismatch during destruction: expected {expected} elements, found {len}"
                    )));
                }
                std::borrow::Cow::Borrowed(&**element)
            }
            drop_plan::DropPlan::Glue {
                canonical_list_cleanup: Some(drop_plan::CanonicalListCleanup::Ignore),
                ..
            } => std::borrow::Cow::Owned(drop_plan::DropPlan::Ignore),
            drop_plan::DropPlan::Glue {
                canonical_list_cleanup: Some(drop_plan::CanonicalListCleanup::Text),
                ..
            } => std::borrow::Cow::Owned(drop_plan::DropPlan::Text),
            _ => std::borrow::Cow::Owned(drop_plan::build(&state.module, element).map_err(invalid)?),
        };
        if !matches!(&*element, drop_plan::DropPlan::Ignore) && storage.encoding != TypeId::LIST {
            return Err(invalid("owned sequence elements require managed value slots"));
        }
        Ok(Some(Self {
            _heap: std::marker::PhantomData,
            storage,
            owner,
            len,
            element,
        }))
    }

    // The checked allocation is owned by the borrowed heap, not this
    // descriptor. The iterator keeps the heap loan even if the caller moves
    // the element plan out of the descriptor before walking the prefix.
    pub(super) fn values(&self)
        -> impl DoubleEndedIterator<Item = Value> + ExactSizeIterator + 'heap + use<'heap>
    {
        // A packed Byte or a trivial element has no component destructor.
        let count = if matches!(&*self.element, crate::drop_plan::DropPlan::Ignore) {
            0
        } else {
            self.len
        };
        let data = self.storage.data;
        (0..count).map(move |i| {
            // SAFETY: a nontrivial element requires a Value slot; the entire prefix was checked.
            unsafe { data.cast::<Value>().add(i).read_unaligned() }
        })
    }
}

/// Return only a producer-issued, unexported, complete Value buffer.
/// Structural destruction owns the initialized prefix. That alone does
/// not establish ownership of the allocation containing it.
fn private_list_buffer(state: &InterpreterState, storage: &Storage) -> Option<heap::Object> {
    use crate::types::TypeId;
    if storage.encoding != TypeId::LIST || !storage.backing.is_regular_ptr() {
        return None;
    }
    let buffer = state.heap.get_object(storage.data)?;
    let address = buffer.as_ptr().addr();
    let ptr = state.heap.get_live_header(storage.owner)?;
    // SAFETY: exact live membership under the same immutable heap borrow.
    let owner = unsafe { ptr.as_ref() };
    if address != storage.backing.as_ptr::<u8>().addr()
        || !buffer.issued_to_list(owner, &state.heap)
        || buffer.type_id() != TypeId::UNIT
        || !buffer.header().has_unit_slots()
        || !buffer.header().is_plain_storage()
        || buffer.size() as usize != storage.capacity.checked_mul(size_of::<Value>())?
        || buffer.refcount() != 1
        || owner.refcount != 1
        || !owner.is_plain_storage()
        || owner.capabilities & Capabilities::WRITE == 0
        || buffer.capabilities() & Capabilities::WRITE == 0
        || state.heap.has_projections(address)
        || state.source_heap_slots.contains_key(&address)
        || state.cbgr_bridge_extents.contains_key(&storage.data.addr())
    {
        return None;
    }
    let range = address..=storage.data.addr().checked_add(buffer.size() as usize)?;
    if state.cbgr_mutable_ptrs.iter().any(|p| range.contains(p))
        || state.cbgr_ref_creation_epoch.keys().any(|p| range.contains(p))
    {
        return None;
    }
    Some(buffer)
}

/// The List destructor may reenter the VM. Carry only identity and shape
/// across the call, then re-resolve both allocations before retirement.
pub(super) struct PendingBuffer {
    storage: Storage,
    generation: u32,
}

impl PendingBuffer {
    pub(super) fn capture(
        state: &mut InterpreterState,
        value: Value,
        function: crate::module::FunctionId,
    ) -> Option<Self> {
        let ptr = state.heap.get_live_header(value.as_ptr::<u8>().addr())?;
        // SAFETY: exact live membership under the heap borrow.
        if unsafe { ptr.as_ref() }.type_id != crate::TypeId::LIST {
            return None;
        }
        let storage = Storage::from_owner(state, value, Extent::ManagedWrite).ok()?;
        let generation = private_list_buffer(state, &storage)?.generation();
        super::memory_collections::Locals::checked_list_cleanup(state, function)?;
        Some(Self { storage, generation })
    }

    pub(super) fn finish(self, state: &mut InterpreterState) {
        let Some(buffer) = private_list_buffer(state, &self.storage) else { return };
        if buffer.generation() != self.generation {
            return;
        }
        let Some(owner) = state.heap.get_live_header(self.storage.owner) else { return };
        // SAFETY: the caller revalidated the owner's generation. The
        // exact descriptor extent is checked before the three reads.
        let header = unsafe { owner.as_ref() };
        if header.type_id != crate::TypeId::LIST || header.size as usize != 3 * size_of::<Value>() {
            return;
        }
        let fields = owner.as_ptr().wrapping_add(1).cast::<Value>();
        // SAFETY: the allocation contains the three aligned fields above.
        let [len, cap, data] = unsafe { fields.cast::<[Value; 3]>().read() };
        if len.try_as_i64() != Some(0) || cap.try_as_i64() != Some(0)
            || data.to_bits() != Value::from_ptr(std::ptr::null_mut::<()>()).to_bits()
        {
            return;
        }
        // SAFETY: a verified cleanup returned normally with storage
        // detached. Both identities and the export stamp still match.
        unsafe { state.heap.free(buffer) };
    }
}

/// Returns `Some(private_buffer)` when a `DropPlan::Glue` targeting the
/// verified pure canonical `core.collections.list.List.drop` can safely retire
/// its leaf elements (`Ignore` or `Text`) and exclusive backing directly
/// without running Tier-0 bytecode.
///
/// Always returns `None` when execution is metered, traced, cancellable,
/// deadline-bounded, autodiff-recording, exceeds `budget`, carries a
/// detach/reader loan, or lacks an exclusively releasable backing.
fn canonical_list_fast_drop_private_buffer(
    state: &InterpreterState,
    src: Option<crate::instruction::Reg>,
    plan: &crate::drop_plan::DropPlan,
    value: Value,
    list: &OwnedElements<'_, '_>,
    budget: usize,
) -> Option<Option<heap::Object>> {
    let crate::drop_plan::DropPlan::Glue {
        canonical_list_cleanup: Some(cleanup),
        ..
    } = plan
    else {
        return None;
    };
    if state.config.count_instructions
        || state.config.trace_enabled
        || state.config.cancel_flag.is_some()
        || state
            .dispatch_deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
        || state.cbgr_diagnostics.is_some()
        || state.method_profile.is_some()
        || state.grad_recording
        || state.scalar_recording.is_some()
        || state.hessian_input.is_some()
    {
        return None;
    }
    let is_scalar = matches!(cleanup, crate::drop_plan::CanonicalListCleanup::Ignore);
    let element_matches = if is_scalar {
        matches!(&*list.element, crate::drop_plan::DropPlan::Ignore)
    } else {
        matches!(&*list.element, crate::drop_plan::DropPlan::Text)
    };
    if !element_matches {
        return None;
    }
    if super::memory_collections::Locals::detach_requires_glue(state, value, is_scalar) {
        return None;
    }
    let count = if is_scalar { 0 } else { list.len };
    if state.config.max_instructions != 0 {
        let conservative_steps = (count as u64).saturating_mul(24).saturating_add(32);
        if !state
            .global_instruction_count
            .checked_add(conservative_steps)
            .is_some_and(|end| end <= state.config.max_instructions)
        {
            return None;
        }
    }
    if !count.checked_add(1).is_some_and(|need| need <= budget) {
        return None;
    }
    if list.storage.data.is_null() {
        return Some(None);
    }
    if let Some(buf) = private_list_buffer(state, &list.storage) {
        return Some(Some(buf));
    }
    if let Some(src_reg) = src
        && let Some(buf) = super::memory_collections::Locals::peek_fast_drop_detach_buffer(
            state,
            src_reg,
            value,
            list.storage.data,
            list.storage.capacity,
            list.len,
        )
    {
        return Some(Some(buf));
    }
    if state
        .cbgr_bridge_extents
        .contains_key(&(list.storage.data as usize))
    {
        return Some(None);
    }
    None
}

/// True when a `DropPlan::Glue` targeting the verified pure canonical
/// `core.collections.list.List.drop` can safely retire its leaf elements
/// (`Ignore` or `Text`) and exclusive backing directly without running
/// Tier-0 bytecode.
pub(super) fn canonical_list_fast_drop_eligible(
    state: &InterpreterState,
    plan: &crate::drop_plan::DropPlan,
    value: Value,
    list: &OwnedElements<'_, '_>,
    budget: usize,
) -> bool {
    canonical_list_fast_drop_private_buffer(state, None, plan, value, list, budget).is_some()
}

/// Single-pass failure-atomic root destruction for a verified pure canonical
/// `List<Scalar>` or `List<Text>` (`DropPlan::Glue` with
/// `canonical_list_cleanup`).
///
/// Resolves `OwnedElements` and `private_list_buffer` once, validates every
/// element in exact reverse order (returning `Err` before any mutation on
/// corruption, or `Ok(None)` to fall back to the general engine when
/// ineligible, tight on budget, or containing aliased non-literal `Text`
/// pointers), then atomically detaches the descriptor, retires `src`, frees
/// the backing buffer, destroys staged `TextStorage` handles without a second
/// `TextStorage::checked` pass, frees the `List` header, preserves any pending
/// exception, and runs `Locals::after_cleanup`.
pub(super) fn try_fast_drop_canonical_list_root(
    state: &mut InterpreterState,
    src: crate::instruction::Reg,
    value: Value,
    plan: &crate::drop_plan::DropPlan,
) -> InterpreterResult<Option<DispatchResult>> {
    let crate::drop_plan::DropPlan::Glue {
        canonical_list_cleanup: Some(cleanup),
        ..
    } = plan
    else {
        return Ok(None);
    };
    let Some(budget_after_root) = state.config.typed_copy_limits.max_work.checked_sub(1) else {
        return Ok(None);
    };
    let (owner_fields, backing_addr, backing_is_null, private_buf, staged) = {
        let Ok(Some(list)) = OwnedElements::resolve(state, value, plan) else {
            return Ok(None);
        };
        let Some(private_buf) = canonical_list_fast_drop_private_buffer(
            state,
            Some(src),
            plan,
            value,
            &list,
            budget_after_root,
        ) else {
            return Ok(None);
        };
        let mut staged = smallvec::SmallVec::<[super::text_storage::TextStorage; 16]>::new();
        if matches!(cleanup, crate::drop_plan::CanonicalListCleanup::Text) {
            if list.len > 16 {
                let _ = staged.try_reserve(list.len.min(1024));
            }
            let mut seen_large: Option<heap::AddrSet> = None;
            for word in list.values().rev() {
                if word.is_unit() || word.is_small_string() {
                    continue;
                }
                let ts = super::text_storage::TextStorage::checked(state, word)?;
                ts.validate_release(state)?;
                // Module literals are immutable and never freed on drop;
                // validating them suffices and repeated literal entries are valid.
                if ts
                    .object
                    .header()
                    .flags
                    .contains(heap::ObjectFlags::MODULE_LITERAL)
                {
                    continue;
                }
                let ptr_addr = ts.object.as_ptr().addr();
                let duplicate = if let Some(seen) = seen_large.as_mut() {
                    !seen.insert(ptr_addr)
                } else if staged.len() < 16 {
                    staged.iter().any(|prev| prev.object.as_ptr().addr() == ptr_addr)
                } else {
                    let mut set = heap::AddrSet::with_capacity(list.len.min(65536));
                    for prev in &staged {
                        set.insert(prev.object.as_ptr().addr());
                    }
                    let dup = !set.insert(ptr_addr);
                    seen_large = Some(set);
                    dup
                };
                if duplicate {
                    // Aliased non-literal heap Text pointers inside one list
                    // fall back to the general engine so exact error reporting
                    // runs with zero mutations committed here.
                    return Ok(None);
                }
                if staged.len() == staged.capacity() {
                    staged.try_reserve(1).map_err(|_| InterpreterError::InvalidOperand {
                        message: "cannot allocate typed destruction workspace".into(),
                    })?;
                }
                staged.push(ts);
            }
        }
        (
            list.owner,
            list.storage.data as usize,
            list.storage.data.is_null(),
            private_buf,
            staged,
        )
    };

    let owner_ptr = value.as_ptr::<heap::ObjectHeader>();
    let owner_addr = owner_ptr.addr();
    // SAFETY: `OwnedElements::resolve` verified live membership of `owner_ptr`.
    let owner_obj = unsafe { heap::Object::from_raw(owner_ptr) }
        .expect("checked live list owner");
    // SAFETY: all fallible validation and staging succeeded above; no guest
    // code runs between detachment, slot retirement, and deallocation.
    unsafe {
        owner_fields.write_unaligned(Value::from_i64(0));
        owner_fields.add(1).write_unaligned(Value::from_i64(0));
        owner_fields
            .add(2)
            .write_unaligned(Value::from_ptr(std::ptr::null_mut::<()>()));
    }
    state.heap.revoke_projections(owner_addr);
    super::cbgr::retire_typed_slot(state, src);
    if let Some(buffer) = private_buf {
        // SAFETY: exclusive producer-bound buffer detached from its sole descriptor.
        unsafe { state.heap.free(buffer) };
    } else if !backing_is_null && state.cbgr_bridge_extents.contains_key(&backing_addr) {
        super::ffi_extended::cbgr_user_deallocate(state, backing_addr as i64);
    }
    for ts in staged {
        ts.destroy_validated(state);
    }
    // SAFETY: all elements and backing have been detached and released.
    unsafe { state.heap.free(owner_obj) };
    super::memory_collections::Locals::retire_fast_dropped_list(state, owner_addr);
    if state.current_exception.is_some() {
        let original = state.current_exception.take();
        super::exceptions::discard_unread_panic(state)?;
        state.current_exception = original;
    }
    super::memory_collections::Locals::after_cleanup(state);
    Ok(Some(DispatchResult::Continue))
}

/// Read-only pre-check used by `apply_typed_drop` to decide whether a root
/// `DropPlan::Glue` will execute via the canonical callback-free fast path
/// rather than invoking Glue (`before_glue` / `arm_detach`).
pub(super) fn will_fast_drop_canonical_list(
    state: &InterpreterState,
    value: Value,
    plan: &crate::drop_plan::DropPlan,
) -> bool {
    if !matches!(
        plan,
        crate::drop_plan::DropPlan::Glue {
            canonical_list_cleanup: Some(_),
            ..
        }
    ) {
        return false;
    }
    let Some(budget) = state.config.typed_copy_limits.max_work.checked_sub(1) else {
        return false;
    };
    let Ok(Some(list)) = OwnedElements::resolve(state, value, plan) else {
        return false;
    };
    canonical_list_fast_drop_eligible(state, plan, value, &list, budget)
}

/// Queue the checked prefix directly while borrowing the heap. No guest
/// code can run here. A refusal leaves the descriptor, its projections and
/// its backing unchanged. The caller must discard its private queue then.
pub(super) fn take_owned_elements(
    state: &mut InterpreterState,
    value: Value,
    plan: &crate::drop_plan::DropPlan,
    budget: usize,
    queue: impl FnOnce(u32, OwnedElements<'_, '_>) -> InterpreterResult<()>,
) -> InterpreterResult<bool> {
    let is_glue = matches!(plan, crate::drop_plan::DropPlan::Glue { .. });
    if is_glue
        && !matches!(
            plan,
            crate::drop_plan::DropPlan::Glue {
                canonical_list_cleanup: Some(_),
                ..
            }
        )
    {
        return Ok(false);
    }
    let Some(list) = OwnedElements::resolve(state, value, plan)? else {
        return Ok(false);
    };
    if is_glue && !canonical_list_fast_drop_eligible(state, plan, value, &list, budget) {
        return Ok(false);
    }
    let owner = list.owner;
    let owner_addr = value.as_ptr::<u8>().addr();
    let backing = list.storage.data as usize;
    let private = private_list_buffer(state, &list.storage);
    // SAFETY: resolve checked the exact live List header and its extent.
    let generation = unsafe { (*value.as_ptr::<heap::ObjectHeader>()).generation };
    queue(generation, list)?;
    // SAFETY: the private queue holds only values and declarations. No
    // borrow into this prefix survives, and no callback has run.
    unsafe {
        owner.write_unaligned(Value::from_i64(0));
        owner.add(1).write_unaligned(Value::from_i64(0));
        owner.add(2).write_unaligned(Value::from_ptr(std::ptr::null_mut::<()>()));
    }
    state.heap.revoke_projections(owner_addr);
    if let Some(buffer) = private {
        // SAFETY: the exact producer-bound allocation has no exported
        // address. All elements have been staged and its sole descriptor
        // has just been detached. No guest code ran during that transfer.
        unsafe { state.heap.free(buffer) };
    } else if state.cbgr_bridge_extents.contains_key(&backing) {
        super::ffi_extended::cbgr_user_deallocate(state, backing as i64);
    }
    if is_glue {
        super::memory_collections::Locals::retire_fast_dropped_list(state, owner_addr);
    }
    Ok(true)
}

/// Only the closed RepeatedUpdate region retains this descriptor. No
/// reference to the elements or their values is stored between reads.
pub(super) struct ListReceipt {
    owner: Value,
    data: std::ptr::NonNull<Value>,
    len: usize,
}

/// Only a managed, direct List can be borrowed over several scalar reads.
pub(super) struct DirectList<'a> {
    data: std::ptr::NonNull<Value>,
    len: usize,
    _state: std::marker::PhantomData<&'a InterpreterState>,
}

impl<'a> DirectList<'a> {
    /// Check the output owner and buffer together before borrowing a whole
    /// frame. The returned loan is read-only. Its lifetime ends before the
    /// ordinary checked SetE can publish a store.
    #[cfg(feature = "portable_loops")]
    pub(super) fn borrow_frame_output(
        state: &'a InterpreterState,
        owner: Value,
    ) -> Option<(Self, usize)> {
        let storage = Storage::writable(state, owner)?;
        let backing = storage.backing.as_ptr::<u8>().addr();
        let loan = Self {
            data: std::ptr::NonNull::new(storage.data.cast())?,
            len: storage.len,
            _state: std::marker::PhantomData,
        };
        Some((loan, backing))
    }

    #[inline]
    pub(super) fn borrow_for_read(
        state: &'a InterpreterState,
        owner: Value,
        slot: usize,
        reads: Option<&mut super::memory_collections::RepeatedReads>,
    ) -> Option<Self> {
        let Some((write, entry)) = reads.and_then(|r| r.entry(state, slot)) else {
            return Self::borrow(state, owner);
        };
        // Re-read the root on every turn. A register can be overwritten
        // without changing its generation. No live object can be released,
        // reallocated, projected or resized inside this exclusive region.
        if let Some(saved) = entry.as_ref()
            && saved.owner.bits() == owner.bits()
        {
            return Some(Self {
                data: saved.data,
                len: saved.len,
                _state: std::marker::PhantomData,
            });
        }
        let list = Self::borrow(state, owner)?;
        // The only inter-turn store is an aligned Value. Both the managed
        // descriptor and its initialized prefix are Value-aligned too. An
        // alias remains legal, but must repeat the ordinary checks.
        let hits = |base: usize, slots: usize| {
            write.wrapping_sub(base) / size_of::<Value>() < slots
        };
        if !hits(owner.as_ptr::<u8>().addr(), (heap::OBJECT_HEADER_SIZE / size_of::<Value>()) + 3)
            && !hits(list.data.as_ptr().addr(), list.len)
        {
            *entry = Some(ListReceipt {
                owner,
                data: list.data,
                len: list.len,
            });
        }
        Some(list)
    }

    #[inline]
    pub(super) fn borrow(state: &'a InterpreterState, owner: Value) -> Option<Self> {
        // Same direct case as resolve_receiver_place. Any other representation
        // must use GetE, including Shared, projections and mutable interiors.
        if !owner.is_regular_ptr()
            || state.cbgr_mutable_ptrs.contains(&(owner.as_ptr::<u8>() as usize))
        {
            return None;
        }
        let storage = Storage::from_owner(state, owner, Extent::ManagedRead).ok()?;
        // The only admitted encoding is LIST. Bind its physical stride once
        // and keep just the initialized prefix for this immutable visit.
        if storage.width != std::mem::size_of::<Value>() {
            return None;
        }
        Some(Self {
            data: std::ptr::NonNull::new(storage.data.cast())?,
            len: storage.len,
            _state: std::marker::PhantomData,
        })
    }

    /// Borrow only for this preview. A register loan carries no write access.
    /// The caller must protect both the descriptor and the backing allocation,
    /// even if a second descriptor names the payload instead of the header.
    /// Only an elided producer may omit its cursor.
    pub(super) fn borrow_frame_input(
        state: &'a InterpreterState,
        owner: Value,
        cursor: verum_common::Maybe<Value>,
    ) -> Option<(Self, usize)> {
        let list = Self::borrow(state, owner)?;
        let fields = owner.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE);
        let descriptor = state.heap.get_object(fields)?;
        let buffer = state.heap.get_object(list.data.as_ptr().cast())?;
        if cursor.is_some_and(|value| !value.is_regular_ptr())
            || descriptor.as_ptr() == buffer.as_ptr()
            || descriptor.size() as usize != 3 * size_of::<Value>()
            || !matches!(buffer.type_id(), crate::TypeId::LIST | crate::TypeId::UNIT)
        {
            return None;
        }
        let cursor = cursor.map(|value| value.as_ptr::<u8>().addr());
        for object in [&descriptor, &buffer] {
            let addr = object.as_ptr().addr();
            let data = object.data_ptr().addr();
            if !object.header().is_plain_storage()
                || !object.has_capability(Capabilities::READ)
                || state.heap.has_projections(addr)
                || state.cbgr_mutable_ptrs.contains(&addr)
                || state.cbgr_mutable_ptrs.contains(&data)
                || cursor == Some(addr) || cursor == Some(data)
            {
                return None;
            }
        }
        Some((list, buffer.as_ptr().addr()))
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(super) fn get(&self, index: i64) -> Option<Value> {
        let index = usize::try_from(index).ok()?;
        if index >= self.len {
            return None;
        }
        // SAFETY: from_owner checked len <= capacity and the full checked
        // capacity * stride against this live allocation. The state borrow
        // excludes changes to the owner or backing up to this read.
        Some(unsafe { self.data.as_ptr().add(index).read_unaligned() })
    }
}

impl Storage {
    /// Grouped stores must yield to instruction-level tracing.
    fn writable(state: &InterpreterState, owner: Value) -> Option<Self> {
        use crate::interpreter::env_flags;
        if state.config.trace_enabled || env_flags::is_set(env_flags::Flag::TraceListrepr) {
            return None;
        }
        Self::exclusive_storage(state, owner)
    }

    /// Check both physical allocations. The caller must keep exclusive
    /// access until the write completes, without reentering the VM.
    fn exclusive_storage(state: &InterpreterState, owner: Value) -> Option<Self> {
        use crate::TypeId;
        if !owner.is_regular_ptr() {
            return None;
        }
        let storage = Storage::from_owner(state, owner, Extent::ManagedWrite).ok()?;
        if storage.width != size_of::<Value>() {
            return None;
        }
        let fields = owner.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE);
        let list = state.heap.get_object(fields)?;
        let buffer = state.heap.get_object(storage.data)?;
        // Only the two direct encodings issued by NewList and ListPush.
        // Do not write through a projection, shared header or bridge.
        if list.as_ptr() == buffer.as_ptr()
            || list.size() as usize != 3 * size_of::<Value>()
            || !matches!(buffer.type_id(), TypeId::LIST | TypeId::UNIT)
            || buffer.size() as usize != storage.capacity.checked_mul(storage.width)?
            || storage.backing.as_ptr::<u8>() != buffer.as_ptr().cast::<u8>()
        {
            return None;
        }
        for object in [&list, &buffer] {
            let addr = object.as_ptr().addr();
            if !object.header().is_plain_storage()
                || object.refcount() != 1
                || !object.has_capability(Capabilities::READ | Capabilities::WRITE)
                || state.heap.has_projections(addr)
                || state.cbgr_mutable_ptrs.contains(&addr)
                || state.cbgr_mutable_ptrs.contains(&object.data_ptr().addr())
            {
                return None;
            }
        }
        Some(storage)
    }
}

/// The root audit reads the initialized capacity of a Value array. Clear
/// a removed reference only when we can write the backing exclusively.
/// Projected and shared storage keep the ordinary logical pop behavior.
pub(super) fn take_private_last(state: &mut InterpreterState, owner: Value) -> Option<Value> {
    let storage = Storage::exclusive_storage(state, owner)?;
    let last = storage.len.checked_sub(1)?;
    let length = owner
        .as_ptr::<u8>()
        .wrapping_add(heap::OBJECT_HEADER_SIZE)
        .cast::<Value>();
    // SAFETY: writable checked distinct, unprojected allocations, rights,
    // strides and extents. No reentry between the reads and writes.
    unsafe {
        let slot = storage.data.cast::<Value>().add(last);
        let value = slot.read_unaligned();
        slot.write_unaligned(Value::unit());
        length.write_unaligned(Value::from_i64(last as i64));
        Some(value)
    }
}

/// Write one already evaluated element and then publish its new length.
/// Selection, allocation and transfer accounting stay with the caller.
///
/// # Safety
/// The live descriptor and backing must be writable through publication.
/// `data` has a free slot at `len`, with byte stride for a packed List and
/// Value stride otherwise. The logical length must fit a Verum Int.
#[inline]
pub(super) unsafe fn publish_append(
    length: *mut Value,
    data: *mut u8,
    len: usize,
    element: Value,
    packed: bool,
) -> usize {
    let next = len + 1;
    // SAFETY: the caller established both extents and the element encoding.
    unsafe {
        if packed {
            data.add(len).write(element.as_i64() as u8);
        } else {
            data.cast::<Value>().add(len).write_unaligned(element);
        }
        length.write_unaligned(Value::from_i64(next as i64));
    }
    next
}

/// An exclusive, non-growing ListPush window. Reacquire after every return
/// to dispatch, especially after a push that may replace the backing.
pub(super) struct DirectAppend<'a> {
    storage: Storage,
    length: *mut Value,
    _state: std::marker::PhantomData<&'a mut InterpreterState>,
}

impl<'a> DirectAppend<'a> {
    pub(super) fn borrow(
        state: &'a mut InterpreterState,
        owner: Value,
    ) -> verum_common::Maybe<Self> {
        let storage = Storage::writable(state, owner)?;
        if storage.len == storage.capacity {
            return None;
        }
        Some(Self {
            storage,
            length: owner.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE).cast(),
            _state: std::marker::PhantomData,
        })
    }

    #[inline]
    pub(super) fn push(&mut self, value: Value) -> bool {
        let s = &mut self.storage;
        if s.len == s.capacity || !(value.is_inline_int() || value.is_float() || value.is_bool()) {
            return false;
        }
        // SAFETY: the exclusive state borrow preserves both allocations,
        // their Value stride and the checked spare capacity.
        s.len = unsafe { publish_append(self.length, s.data, s.len, value, false) };
        true
    }
}

/// A small ordered write set for one scalar block. Only this module can
/// publish it. A cached plan never contains addresses or access rights.
pub(super) const STORE_LIMIT: usize = 4;

mod owner;

pub(super) struct DirectStores<'a> {
    state: &'a InterpreterState,
    // None only when the producer has no physical cursor.
    cursor: Option<Value>,
    cursor_field: Option<usize>,
    pending: &'a mut [(*mut Value, Value)],
    count: usize,
}

impl DirectStores<'_> {
    pub(super) fn run(
        state: &mut InterpreterState,
        cursor: Value,
        reads: Option<&super::memory_collections::RepeatedReads>,
        prepare: impl FnOnce(&InterpreterState, &mut DirectStores<'_>) -> Option<()>,
    ) -> Option<()> {
        // A physical return or an epoch boundary has no cross-turn receipt.
        // Protect the direct receiver even on these edges.
        if !cursor.is_regular_ptr() {
            return None;
        }
        let cursor_field = match reads {
            Some(receipt) => Some(receipt.store_guard(state)?),
            None => None,
        };
        let mut pending = [(std::ptr::null_mut(), Value::unit()); STORE_LIMIT];
        let mut batch = DirectStores {
            state,
            cursor: Some(cursor),
            cursor_field,
            pending: &mut pending,
            count: 0,
        };
        prepare(state, &mut batch)?;
        Self::publish(&batch.pending[..batch.count]);
        Some(())
    }

    fn publish(pending: &[(*mut Value, Value)]) {
        // No calls, reads, polls or fallible work after the first store.
        for &(slot, value) in pending {
            // SAFETY: stage checked each live initialized Value inside this
            // exclusive VM loan. No storage or descriptor can change during
            // preflight. Overlapping stores are replayed in wire order.
            unsafe { slot.write_unaligned(value) };
        }
    }

    pub(super) fn stage(
        &mut self,
        owner: Value,
        index: i64,
        value: Value,
        owners: &[Value],
        protected: &[usize],
    ) -> Option<()> {
        if !(value.is_inline_int() || value.is_float() || value.is_bool()) {
            return None;
        }
        let storage = Storage::writable(self.state, owner)?;
        let index = usize::try_from(index).ok()?;
        // A managed read can alias a write through another List descriptor.
        // Protect every descriptor, projecting record, immutable loan's
        // backing and producer cursor. Each backing is a complete allocation.
        if index >= storage.len
            || self.cursor.is_some_and(|cursor| {
                cursor.bits() == storage.backing.bits() || cursor.bits() == owner.bits()
            })
            || owners.iter().any(|v| v.bits() == storage.backing.bits())
            || protected.contains(&storage.backing.as_ptr::<u8>().addr())
            || self.cursor_field.is_some_and(|field| {
                field.wrapping_sub(storage.data.addr()) / size_of::<Value>() < storage.capacity
            })
        {
            return None;
        }
        let slot = storage.data.cast::<Value>().wrapping_add(index);
        if self.state.cbgr_mutable_ptrs.contains(&slot.addr()) {
            return None;
        }
        *self.pending.get_mut(self.count)? = (slot, value);
        self.count += 1;
        Some(())
    }

    #[inline]
    pub(super) fn read(&self, list: &DirectList<'_>, index: i64) -> Option<Value> {
        let index = usize::try_from(index).ok()?;
        if index >= list.len {
            return None;
        }
        let slot = list.data.as_ptr().wrapping_add(index);
        for &(written, value) in self.pending[..self.count].iter().rev() {
            if written == slot {
                return Some(value);
            }
        }
        list.get(index as i64)
    }
}

/// Visit initialized elements with the same backing and live-length
/// validation as indexing. The visitor cannot mutate interpreter storage.
pub(super) fn visit_live_elements(
    state: &InterpreterState,
    owner: Value,
    mut visit: impl FnMut(Value) -> InterpreterResult<()>,
) -> InterpreterResult<()> {
    let storage = Storage::from_owner(state, owner, Extent::LiveRead)?;
    for i in 0..storage.len {
        visit(storage.read(i as i64)?)?;
    }
    Ok(())
}

/// Direct SetE inside an exclusive frame visit. Admission via
/// DirectList::borrow_frame_output established disjoint, unprojected
/// allocations. The caller checks the pinned owner and interior loans.
/// No guest call, growth, projection or capability change may intervene.
/// Reacquire both allocations with write access before checking the old
/// slot. The saved address is solely an identity, never a pointer source.
#[cfg(feature = "portable_loops")]
#[inline]
pub(super) fn store_frame_word(
    state: &mut InterpreterState,
    owner: Value,
    backing: usize,
    len: usize,
    index: i64,
    value: Value,
) -> bool {
    let Ok(storage) = Storage::from_owner(state, owner, Extent::ManagedWrite) else {
        return false;
    };
    if storage.len != len
        || !usize::try_from(index).is_ok_and(|i| i < len)
        || storage.width != size_of::<Value>()
        || storage.backing.as_ptr::<u8>().addr() != backing
        || backing.checked_add(heap::OBJECT_HEADER_SIZE) != Some(storage.data.addr())
    {
        return false;
    }
    let Ok(old) = storage.read(index) else {
        return false;
    };
    // The incoming word has the plan's element kind. Never overwrite
    // a non-scalar or a different kind, even on a write-only path.
    ((value.is_inline_int() && old.is_inline_int()) || (value.is_float() && old.is_float()))
        && storage.write(index, value).is_ok()
}

#[cfg(test)]
pub(super) fn set_index(
    state: &mut InterpreterState,
    place: &ReceiverPlace,
    index: Value,
    value: Value,
) -> InterpreterResult<()> {
    let Some(owner) = IndexOwner::for_store(state, place) else {
        place.require_write()?;
        return Err(invalid("List storage requires a live List object"));
    };
    owner.write_value(index, value)
}

/// Re-resolve the live List each step so growth can replace its backing.
pub(super) fn iteration_element(
    state: &InterpreterState, owner: Value, index: usize,
) -> InterpreterResult<Option<Value>> {
    let storage = Storage::resolve(state, owner)?;
    if index >= storage.len { return Ok(None); }
    storage.read(index as i64).map(Some)
}

/// Swap initialized elements without changing the owner's length, capacity or
/// backing. Both ranges are checked before either write, for either encoding.
pub(super) fn swap(
    state: &InterpreterState,
    owner: Value,
    first: usize,
    second: usize,
) -> InterpreterResult<()> {
    let storage = Storage::resolve(state, owner)?;
    storage.swap(first, second)
}

/// Reverse an initialized prefix using the same owner/extent authority as the
/// source storage intrinsics. Empty owners may legitimately have no backing.
pub(super) fn reverse(state: &InterpreterState, owner: Value, len: usize) -> InterpreterResult<()> {
    let storage = Storage::resolve(state, owner)?;
    let len_i64 = i64::try_from(len).map_err(|_| invalid("List length exceeds Int"))?;
    storage.range(0, len_i64)?;
    for first in 0..len / 2 {
        storage.swap(first, len - first - 1)?;
    }
    Ok(())
}

impl Storage {
    fn swap(&self, first: usize, second: usize) -> InterpreterResult<()> {
        let first = i64::try_from(first).map_err(|_| invalid("List index exceeds Int"))?;
        let second = i64::try_from(second).map_err(|_| invalid("List index exceeds Int"))?;
        let (a, width) = self.range(first, 1)?;
        let (b, _) = self.range(second, 1)?;
        if first != second {
            // SAFETY: distinct element indices name disjoint, fully checked
            // storage-width ranges. Byte-wise exchange preserves Value bits
            // for slot lists and touches exactly one byte for packed lists.
            unsafe { std::ptr::swap_nonoverlapping(a, b, width) };
        }
        Ok(())
    }
}

pub(super) fn begin_hessian(state: &mut InterpreterState, point: Value) -> InterpreterResult<u32> {
    use super::super::super::autodiff_record::{self, HessianInput};
    let storage = Storage::resolve(state, point)?;
    if storage.encoding != crate::TypeId::LIST {
        return Err(invalid("Hessian input requires Float slots"));
    }
    if storage.len > super::super::super::autodiff::MAX_TRACKED_TENSORS {
        return Err(invalid("too many Hessian coordinates"));
    }
    let coordinates = read_coordinates(&storage)?;
    // SAFETY: Storage::resolve verified this exact owner is a live List in the local heap.
    let header = unsafe { &*(storage.owner as *const heap::ObjectHeader) };
    let input = HessianInput {
        owner: storage.owner,
        generation: header.generation,
        epoch: header.epoch,
        data: storage.data as usize,
        len: storage.len,
    };
    autodiff_record::begin_hessian(state, input, &coordinates)
}

pub(super) fn bind_hessian_address(
    state: &mut InterpreterState,
    dst: crate::instruction::Reg,
    address: *mut u8,
    value: Value,
) -> InterpreterResult<()> {
    let Some(input) = state.hessian_input else {
        return Ok(());
    };
    super::super::super::autodiff_record::clear_register(state, dst);
    let Some(offset) = (address as usize).checked_sub(input.data) else {
        return Ok(());
    };
    let stride = size_of::<Value>();
    if offset % stride != 0 || offset / stride >= input.len {
        return Ok(());
    }
    let owner = input.owner as *mut heap::ObjectHeader;
    if !state.heap.contains(owner) {
        return Err(invalid("Hessian input owner was released"));
    }
    // SAFETY: exact membership in the local heap precedes header access.
    let header = unsafe { &*owner };
    if (header.generation, header.epoch) != (input.generation, input.epoch) {
        return Err(invalid("Hessian input generation changed"));
    }
    let storage = Storage::resolve(state, Value::from_ptr(owner.cast::<u8>()))?;
    if storage.data as usize != input.data || storage.len != input.len {
        return Err(invalid("Hessian input storage changed"));
    }
    let value = value
        .try_as_f64()
        .ok_or_else(|| invalid("Hessian coordinate no longer contains a Float"))?;
    super::super::super::autodiff_record::bind_hessian_coordinate(
        state,
        dst,
        offset / stride,
        value,
    )
}

fn read_coordinates(storage: &Storage) -> InterpreterResult<verum_common::List<f64>> {
    if storage.encoding != crate::TypeId::LIST {
        return Err(invalid("Hessian recording requires Float slots"));
    }
    let mut coordinates = verum_common::List::with_capacity(storage.len);
    for index in 0..storage.len {
        let value = storage
            .read(index as i64)?
            .try_as_f64()
            .ok_or_else(|| invalid("Hessian input requires initialized Float coordinates"))?;
        if !value.is_finite() {
            return Err(invalid(
                "Hessian coordinates and directions must be finite Floats",
            ));
        }
        coordinates.push(value);
    }
    Ok(coordinates)
}

pub(super) fn hessian_direction(
    state: &InterpreterState,
    value: Value,
) -> InterpreterResult<verum_common::List<f64>> {
    let storage = Storage::resolve(state, value)?;
    if state
        .hessian_input
        .is_none_or(|point| point.len != storage.len)
    {
        return Err(invalid(
            "expected one Hessian direction per input coordinate",
        ));
    }
    read_coordinates(&storage)
}

pub(super) fn access(
    state: &mut InterpreterState,
    opcode: u8,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let owner = read_reg(state)?;
    let first = read_reg(state)?;
    let owner = state.get_reg(owner);
    let storage = if opcode == 0x08 {
        let place = super::cbgr_helpers::resolve_receiver_place(state, owner)?;
        Storage::from_owner(state, place.value, Extent::LiveRead)?
    } else {
        Storage::resolve(state, owner)?
    };
    let index = exact_int(state.get_reg(first))
        .ok_or_else(|| invalid("List storage range index is not Int"))?;
    match opcode {
        0x08 => {
            let (value, address) = storage.read_at(index)?;
            state.set_reg(dst, value);
            if state.hessian_input.is_some() {
                bind_hessian_address(state, dst, address, value)?;
            }
        }
        0x09 => {
            let value = read_reg(state)?;
            super::super::super::autodiff_record::reject_hessian_store(state,value);
            let value = state.get_reg(value);
            storage.write(index, value)?;
            state.set_reg(dst, Value::unit());
        }
        0x0A => {
            let target = read_reg(state)?;
            let count = read_reg(state)?;
            let target = state
                .get_reg(target)
                .try_as_i64()
                .ok_or_else(|| invalid("List storage range target is not Int"))?;
            let count = state
                .get_reg(count)
                .try_as_i64()
                .ok_or_else(|| invalid("List storage range length is not Int"))?;
            let (source, bytes) = storage.range(index, count)?;
            let (target, _) = storage.range(target, count)?;
            if bytes != 0 {
                // SAFETY: both complete ranges are inside the same allocation.
                // copy deliberately supports overlapping source/destination.
                unsafe { std::ptr::copy(source, target, bytes) };
            }
            state.set_reg(dst, Value::unit());
        }
        _ => return Err(invalid("unsupported List storage operation")),
    }
    Ok(DispatchResult::Continue)
}

/// Checked contiguous transfer between two Lists with matching physical
/// element encoding (`MemSubOpcode::ListStorageTransfer`, 0x3A, VBC 2.161).
///
/// Both destination and source owners, CBGR capabilities, encodings, and
/// complete `[offset .. offset + count]` capacity ranges are validated before
/// any byte is written. Overlapping ranges (including `dst == src`) are
/// handled safely via `std::ptr::copy`.
pub(super) fn transfer(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::LIST_STORAGE_TRANSFER_VERSION {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "ListStorageTransfer requires VBC 2.{}",
                crate::format::LIST_STORAGE_TRANSFER_VERSION
            ),
        });
    }
    let dst_unit = read_reg(state)?;
    let dst_reg = read_reg(state)?;
    let dst_off_reg = read_reg(state)?;
    let src_reg = read_reg(state)?;
    let src_off_reg = read_reg(state)?;
    let count_reg = read_reg(state)?;

    let dst_storage = Storage::resolve(state, state.get_reg(dst_reg))?;
    let src_place = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(src_reg))?;
    let src_storage = Storage::from_owner(state, src_place.value, Extent::LiveRead)?;

    if dst_storage.width != src_storage.width {
        return Err(invalid(
            "List storage transfer requires matching physical element width",
        ));
    }
    let dst_off = exact_int(state.get_reg(dst_off_reg))
        .ok_or_else(|| invalid("List storage transfer destination offset is not Int"))?;
    let src_off = exact_int(state.get_reg(src_off_reg))
        .ok_or_else(|| invalid("List storage transfer source offset is not Int"))?;
    let count = exact_int(state.get_reg(count_reg))
        .ok_or_else(|| invalid("List storage transfer count is not Int"))?;

    let (dst_ptr, bytes) = dst_storage.range(dst_off, count)?;
    let (src_ptr, _) = src_storage.range(src_off, count)?;
    if bytes != 0 {
        // SAFETY: both destination and source ranges were proven to lie within
        // live, capacity-checked allocations of identical element width.
        // `std::ptr::copy` safely supports overlapping allocations (`dst == src`).
        unsafe { std::ptr::copy(src_ptr, dst_ptr, bytes) };
    }
    state.set_reg(dst_unit, Value::unit());
    Ok(DispatchResult::Continue)
}

/// Allocate the clone destination after checking the complete source owner.
pub(super) fn empty_like(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let storage = Storage::resolve(state, state.get_reg(src))?;
    let capacity = storage.len;
    let owner = state.heap.alloc_array(storage.encoding, 3)?;
    state.record_allocation();
    let backing = if capacity == 0 {
        Value::from_ptr(std::ptr::null_mut::<()>())
    } else {
        let allocation = if storage.width == 1 {
            state.heap.alloc(storage.encoding, capacity)
        } else {
            state.heap.alloc_array(crate::TypeId::UNIT, capacity)
        };
        match allocation {
            Ok(backing) => {
                state.record_allocation();
                Value::from_ptr(backing.as_ptr().cast::<u8>())
            }
            Err(error) => {
                // SAFETY: the unexposed wrapper is this instruction's only allocation.
                unsafe { state.heap.free(owner) };
                return Err(error);
            }
        }
    };
    // SAFETY: this fresh wrapper contains exactly the three declared List fields.
    unsafe {
        let fields = owner.as_ptr().cast::<u8>().add(heap::OBJECT_HEADER_SIZE).cast::<Value>();
        fields.write(Value::from_i64(0));
        fields.add(1).write(Value::from_i64(capacity as i64));
        fields.add(2).write(backing);
    }
    state.set_reg(dst, Value::from_ptr(owner.as_ptr().cast::<u8>()));
    Ok(DispatchResult::Continue)
}

/// Resize only the initialized prefix of a canonical owner. All fallible
/// work precedes publication; allocation failure preserves the old fields.
pub(super) fn resize(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let list = read_reg(state)?;
    let requested = read_reg(state)?;
    let value = resolve_receiver(state, state.get_reg(list))?;
    let storage = Storage::resolve(state, value)?;
    let owner = value.as_ptr::<heap::ObjectHeader>();
    // SAFETY: Storage::resolve proved the exact live owner and field extent.
    let fields = unsafe { (owner as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let len = unsafe { fields.read_unaligned() }
        .try_as_i64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|&n| n <= storage.capacity)
        .ok_or_else(|| invalid("List storage length exceeds capacity"))?;
    let requested = state
        .get_reg(requested)
        .try_as_i64()
        .ok_or_else(|| invalid("List storage capacity is not Int"))?;
    let limit = (u32::MAX as usize - 3 * verum_common::layout::ALLOCATION_HEADER_SIZE as usize)
        / storage.width;
    let Some(capacity) = usize::try_from(requested)
        .ok()
        .filter(|&n| n >= len && n <= limit)
    else {
        state.set_reg(dst, Value::from_bool(false));
        return Ok(DispatchResult::Continue);
    };
    if capacity == storage.capacity {
        state.set_reg(dst, Value::from_bool(true));
        return Ok(DispatchResult::Continue);
    }
    // A bridge interior address is readable, but does not own the enclosing
    // allocation. Resizing requires the exact tracked allocation base.
    let managed = state.heap.backing_view(storage.data).owner.is_some();
    let bridge = state
        .cbgr_bridge_extents
        .contains_key(&(storage.data as usize));
    if !storage.data.is_null() && !managed && !bridge {
        return Err(invalid("List resize requires an owned allocation base"));
    }
    let pointer = if capacity == 0 {
        Value::from_ptr(std::ptr::null_mut::<()>())
    } else {
        let allocation = if storage.width == 1 {
            state.heap.alloc(crate::types::TypeId::BYTE_LIST, capacity)
        } else {
            state.heap.alloc_array(crate::types::TypeId::UNIT, capacity)
        };
        let allocation = match allocation {
            Ok(allocation) => allocation,
            Err(InterpreterError::OutOfMemory { .. }) => {
                state.set_reg(dst, Value::from_bool(false));
                return Ok(DispatchResult::Continue);
            }
            Err(error) => return Err(error),
        };
        state.record_allocation();
        if len != 0 {
            // SAFETY: both complete initialized prefixes were proven; the
            // fresh allocation cannot overlap a live source allocation.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    storage.data,
                    (allocation.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE),
                    len * storage.width,
                );
            }
        }
        Value::from_ptr(allocation.as_ptr() as *mut ())
    };
    if bridge && !managed {
        super::ffi_extended::cbgr_user_deallocate(state, storage.data as i64);
    }
    super::memory_collections::Locals::detaching(
        state, value, storage.data, storage.capacity,
        managed && !bridge && capacity == 0 && storage.width == size_of::<Value>(),
    );
    state.heap.revoke_projections(owner as usize);
    // The owner is now committed to the new storage. The outstanding
    // grant can only retire its old allocation after successful Glue.
    // No field changed before
    // the allocation and initialized-prefix copy succeeded.
    unsafe {
        fields.add(2).write_unaligned(pointer);
        fields
            .add(1)
            .write_unaligned(Value::from_i64(capacity as i64));
    }
    state.set_reg(dst, Value::from_bool(true));
    Ok(DispatchResult::Continue)
}

/// Outcome summary returned by [`fill_scalar_values`] so both Tier-0 dispatch
/// and the T6963 native JIT runtime bridge share one canonical implementation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ListFillOutcome {
    pub relocated: bool,
    pub allocated_bytes: u64,
}

/// Checked bulk fill of an empty Value-slot `List` with `count` copies of a
/// trivial scalar (`MemSubOpcode::ListFill`, 0x3C, VBC 2.166) (T6610/T6963).
///
/// Validates VBC version, list ownership, CBGR write permissions, `len == 0`,
/// Value-slot width, trivial scalar element, and non-negative bounded count
/// before writing any memory.
pub(crate) fn fill_scalar_values(
    state: &mut InterpreterState,
    list_val: Value,
    elem_val: Value,
    count: verum_common::Maybe<i64>,
) -> InterpreterResult<ListFillOutcome> {
    if state.module.header.version_minor < crate::format::LIST_FILL_VERSION {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "ListFill requires VBC 2.{}",
                crate::format::LIST_FILL_VERSION
            ),
        });
    }
    let count_i64 = count.ok_or_else(|| invalid("ListFill count is not Int"))?;

    if !(elem_val.is_int()
        || elem_val.is_float()
        || elem_val.is_bool()
        || elem_val.is_unit())
    {
        return Err(invalid("ListFill requires a trivial scalar element"));
    }

    let width = std::mem::size_of::<Value>();
    let limit =
        (u32::MAX as usize - 3 * verum_common::layout::ALLOCATION_HEADER_SIZE as usize) / width;
    let count = usize::try_from(count_i64)
        .ok()
        .filter(|&n| n <= limit)
        .ok_or_else(|| invalid("ListFill count is negative or exceeds allocation limit"))?;

    let place = super::cbgr_helpers::resolve_receiver_place(state, list_val)?;
    place.require_write()?;
    let storage = Storage::from_owner(state, place.value, Extent::LiveWrite)?;
    if storage.width != width {
        return Err(invalid("ListFill requires a Value-slot List"));
    }
    if storage.len != 0 {
        return Err(invalid("ListFill requires an empty List"));
    }
    if count == 0 {
        return Ok(ListFillOutcome {
            relocated: false,
            allocated_bytes: 0,
        });
    }

    let owner = place.value.as_ptr::<heap::ObjectHeader>();
    // SAFETY: Storage::from_owner proved the exact live owner and 3-Value field extent.
    let fields = unsafe { (owner as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let (data_ptr, relocated, allocated_bytes) = if count <= storage.capacity && !storage.data.is_null() {
        (storage.data.cast::<Value>(), false, 0u64)
    } else {
        let managed_owner = state.heap.backing_view(storage.data).owner;
        let managed = managed_owner.is_some();
        let bridge = state
            .cbgr_bridge_extents
            .contains_key(&(storage.data as usize));
        if !storage.data.is_null() && !managed && !bridge {
            return Err(invalid("ListFill resize requires an owned allocation base"));
        }
        let allocation = state
            .heap
            .alloc_array(crate::types::TypeId::UNIT, count)?;
        state.record_allocation();
        let alloc_bytes = (count as u64).saturating_mul(width as u64);
        if !storage.data.is_null() {
            if bridge && !managed {
                super::ffi_extended::cbgr_user_deallocate(state, storage.data as i64);
            } else {
                super::memory_collections::Locals::detaching(
                    state,
                    place.value,
                    storage.data,
                    storage.capacity,
                    false,
                );
                if let Some(old_obj) = state.heap.get_object(storage.data) {
                    let old_addr = old_obj.as_ptr().addr();
                    let old_data_addr = old_obj.data_ptr().addr();
                    let is_exclusive = managed_owner == Some(old_obj.as_ptr().cast())
                        && storage.backing.is_regular_ptr()
                        && storage.backing.as_ptr::<u8>() == old_obj.as_ptr().cast::<u8>()
                        && old_obj.header().is_plain_storage()
                        && old_obj.refcount() == 1
                        && !state.heap.has_projections(old_addr)
                        && !state.cbgr_mutable_ptrs.contains(&old_addr)
                        && !state.cbgr_mutable_ptrs.contains(&old_data_addr)
                        && !state.source_heap_slots.contains_key(&old_addr);
                    if is_exclusive {
                        // SAFETY: exclusive live managed backing detached from this empty list.
                        unsafe { state.heap.free(old_obj) };
                    }
                }
            }
        }
        state.heap.revoke_projections(owner as usize);
        let new_ptr = Value::from_ptr(allocation.as_ptr() as *mut ());
        // SAFETY: exact 3-Value list header fields owned exclusively.
        unsafe {
            fields.add(2).write_unaligned(new_ptr);
            fields.add(1).write_unaligned(Value::from_i64(count as i64));
        }
        // SAFETY: allocation holds `count` Value slots immediately after ObjectHeader.
        (
            unsafe { (allocation.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE).cast::<Value>() },
            true,
            alloc_bytes,
        )
    };

    if data_ptr.is_aligned() {
        // SAFETY: `data_ptr` is aligned and owns at least `count` Value slots.
        unsafe { std::slice::from_raw_parts_mut(data_ptr, count).fill(elem_val) };
    } else {
        // SAFETY: `data_ptr` owns at least `count` Value slots; write_unaligned handles unaligned storage.
        for i in 0..count {
            unsafe { data_ptr.add(i).write_unaligned(elem_val) };
        }
    }
    // SAFETY: exact 3-Value list header fields owned exclusively.
    unsafe { fields.write_unaligned(Value::from_i64(count as i64)) };
    Ok(ListFillOutcome {
        relocated,
        allocated_bytes,
    })
}

/// Checked bulk fill of an empty Value-slot `List` with `count` copies of a
/// trivial scalar (`MemSubOpcode::ListFill`, 0x3C, VBC 2.166) (T6610).
///
/// Validates list ownership, CBGR write permissions, `len == 0`, Value-slot
/// width, trivial scalar element, and non-negative bounded count before
/// writing any memory.
pub(super) fn fill_scalar(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::LIST_FILL_VERSION {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "ListFill requires VBC 2.{}",
                crate::format::LIST_FILL_VERSION
            ),
        });
    }
    let list_reg = read_reg(state)?;
    let val_reg = read_reg(state)?;
    let count_reg = read_reg(state)?;
    super::super::super::autodiff_record::reject_hessian_store(state, val_reg);

    let list_val = state.get_reg(list_reg);
    let elem_val = state.get_reg(val_reg);
    let count_val = state.get_reg(count_reg);
    let _ = fill_scalar_values(state, list_val, elem_val, count_val.try_as_i64())?;
    Ok(DispatchResult::Continue)
}

/// A checked initialized prefix used by declaration-owned copying. Unlike
/// OwnedElements this view does not retire any part of the source allocation.
#[derive(Clone, Copy)]
pub(super) struct CopyElements {
    pub(super) data: *const u8,
    pub(super) len: usize,
    pub(super) width: usize,
    pub(super) capacity: usize,
    pub(super) encoding: crate::types::TypeId,
}
impl CopyElements {
    /// An owner-checked array range has no spare capacity to duplicate. Its
    /// initialized Value slots use the ordinary array construction and drop ABI.
    pub(super) fn slots(data: *const u8, len: usize) -> Self {
        Self { data, len, width: std::mem::size_of::<Value>(), capacity: len, encoding: crate::TypeId::LIST }
    }

    pub(super) fn resolve(state: &InterpreterState, value: Value) -> InterpreterResult<Self> {
        Self::from_owner(state, resolve_receiver(state, value)?)
    }

    pub(super) fn from_owner(state: &InterpreterState, value: Value) -> InterpreterResult<Self> {
        Storage::from_owner(state, value, Extent::Copy).map(Self::from_storage)
    }

    // Storage has already checked the length and capacity of the resolved
    // owner. Do not re-read those fields through the original receiver.
    fn from_storage(storage: Storage) -> Self {
        Self {
            data: storage.data,
            len: storage.len,
            width: storage.width,
            capacity: storage.capacity,
            encoding: storage.encoding,
        }
    }

    pub(super) fn allocation_bytes(&self) -> Option<usize> {
        self.capacity.checked_mul(self.width)?.checked_add(3 * 8)
    }
    pub(super) fn allocation_count(&self) -> usize {
        1 + usize::from(self.capacity != 0)
    }
}
