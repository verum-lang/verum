//! Declaration-owned copying is prepared privately, then committed atomically.
//! No user callback runs between source inspection and publication.
use super::super::super::{
    error::{InterpreterError, InterpreterResult},
    heap,
    state::InterpreterState,
};
use super::super::DispatchResult;
use super::{
    bytecode_io::{read_reg, read_type_ref},
    cbgr_helpers, list_storage,
    retain_copy::{PreparedRetain, RetainedCopy},
};
use crate::{
    array_storage::PackedElement,
    copy_plan::{self, CopyFailure, CopyLimits, CopyNode, CopyPlan, NodeId},
    instruction::Reg,
    types::{CbgrTier, TypeId, TypeRef},
    value::Value,
};
use verum_common::{List, Set, Text};

fn invalid(message: impl Into<Text>) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: format!(
            "{}: {}",
            CopyFailure::InvalidStorage.message(),
            message.into()
        ),
    }
}
fn failed(reason: CopyFailure) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: reason.message().into(),
    }
}
fn allocation_error(error: InterpreterError) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: format!("{}: {error}", CopyFailure::AllocationFailure.message()),
    }
}
fn preparation_error(error: InterpreterError) -> InterpreterError {
    match error {
        error @ (InterpreterError::OutOfMemory { .. }
        | InterpreterError::AllocationTooLarge { .. }) => allocation_error(error),
        error => invalid(error.to_string()),
    }
}
fn push<T>(items: &mut List<T>, item: T) -> InterpreterResult<()> {
    items
        .try_reserve(1)
        .map_err(|_| failed(CopyFailure::AllocationFailure))?;
    items.push(item);
    Ok(())
}

struct Budget {
    work: usize,
    bytes: usize,
}
impl Budget {
    fn new(limits: CopyLimits) -> Self {
        Self {
            work: limits.max_work,
            bytes: limits.max_allocation_bytes,
        }
    }

    fn allocation(&mut self, bytes: usize) -> InterpreterResult<()> {
        self.bytes = self
            .bytes
            .checked_sub(bytes)
            .ok_or_else(|| failed(CopyFailure::AllocationLimit))?;
        Ok(())
    }
    fn step(&mut self) -> InterpreterResult<()> {
        self.work = self
            .work
            .checked_sub(1)
            .ok_or_else(|| failed(CopyFailure::WorkLimit))?;
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Destination {
    Root,
    Field { parent: usize, index: usize },
    Element { parent: usize, index: usize },
    // Once this step has installed its value, its children only need the
    // two destination bases. The transaction still owns every allocation.
    Prepared { fields: *mut Value, elements: *mut Value },
}
const _: () = assert!(size_of::<Destination>() <= 3 * size_of::<usize>());
struct Slot {
    source: *const Value,
    index: usize,
    node: NodeId,
    element: bool,
}
enum Children<'a> {
    None,
    Fields {
        source: *const Value,
        fields: &'a [NodeId],
    },
    Elements {
        source: *const Value,
        length: usize,
        node: NodeId,
    },
    Map {
        source: *const Value,
        capacity: usize,
        stride: usize,
        key: NodeId,
        value: NodeId,
    },
    Ring {
        source: *const Value,
        capacity: usize,
        length: usize,
        head: usize,
        node: NodeId,
    },
}
impl Children<'_> {
    fn vacant(&self, index: usize) -> bool {
        let Self::Map {
            source,
            capacity,
            stride,
            ..
        } = self
        else {
            return false;
        };
        if index >= capacity * 2 {
            return false;
        }
        // SAFETY: inspection proved the complete bucket extent and typed hashes.
        unsafe {
            let entry = source.add(index / 2 * stride);
            if *stride == 2 {
                entry.read_unaligned().is_vacant_hash_key()
            } else {
                entry.add(2).read_unaligned().as_i64() <= 0
            }
        }
    }
    fn at(&self, index: usize) -> Option<Slot> {
        let (source, index, node, element) = match self {
            Self::None => return None,
            Self::Fields { source, fields } => (*source, index, *fields.get(index)?, false),
            Self::Elements {
                source,
                length,
                node,
            } => {
                if index >= *length {
                    return None;
                }
                (*source, index, *node, true)
            }
            Self::Map {
                source,
                capacity,
                stride,
                key,
                value,
            } => {
                if index >= capacity * 2 {
                    return None;
                }
                (
                    *source,
                    index / 2 * stride + index % 2,
                    if index % 2 == 0 { *key } else { *value },
                    true,
                )
            }
            Self::Ring {
                source,
                capacity,
                length,
                head,
                node,
            } => {
                if index >= *length {
                    return None;
                }
                (*source, (head + index) % capacity, *node, true)
            }
        };
        // SAFETY: inspection proved each initialized field/backing extent.
        Some(Slot {
            source: unsafe { source.add(index) },
            index,
            node,
            element,
        })
    }
}
struct Frame<'a> {
    owner: Option<Value>,
    operation: usize,
    next: usize,
    children: Children<'a>,
}
#[derive(Clone, Copy)]
struct ObjectCopy {
    source: *const u8,
    owner: TypeId,
    bytes: usize,
    flags: heap::ObjectFlags,
    field_offset: usize,
}
#[derive(Clone, Copy)]
enum Backing {
    Raw,
    HashBuckets { capacity: usize },
}
enum Operation {
    Identity(Value),
    TensorStorage(Value),
    Callable { value: Value, owner: heap::CallableOwner },
    Text {
        source: *const u8,
        len: usize,
        capacity: usize,
        extent: usize,
        inline: bool,
    },
    Object(ObjectCopy),
    PackedArray { data: *const u8, bytes: usize, owner: TypeId },
    List(list_storage::CopyElements),
    Backed {
        object: ObjectCopy,
        source: *const u8,
        extent: usize,
        field: usize,
        backing: Backing,
    },
    Retained {
        source: Value,
        counter: Value,
        layout: crate::retain_copy::RetainLayout,
    },
}
struct Step {
    operation: Operation,
    destination: Destination,
}
struct Schedule {
    steps: List<Step>,
    roots: usize,
    allocations: usize,
}
#[derive(Clone, Copy)]
struct Output {
    value: Value,
    fields: *mut Value,
    elements: *mut Value,
}
impl Output {
    fn scalar(value: Value) -> Self {
        Self {
            value,
            fields: std::ptr::null_mut(),
            elements: std::ptr::null_mut(),
        }
    }
}

fn object(state: &InterpreterState, value: Value, owner: TypeId) -> InterpreterResult<ObjectCopy> {
    let source = live_object(state, value)?;
    if source.owner != owner {
        return Err(invalid("typed copy nominal owner differs from its declaration"));
    }
    Ok(source)
}

fn live_object(state: &InterpreterState, value: Value) -> InterpreterResult<ObjectCopy> {
    if !value.is_regular_ptr() || value.is_nil() {
        return Err(invalid("typed copy requires a live owned object"));
    }
    // One directory lookup supplies both the live header and the payload
    // bound. A declared extent cannot borrow space from the next page slot.
    let Some(heap::BackingView { owner: Some(source), payload_size: Some(bytes), .. }) =
        state.heap.exact_backing(value.as_ptr())
    else {
        return Err(invalid("typed copy requires a live owned object"));
    };
    // SAFETY: exact_backing returned the allocator's original live header.
    let header = unsafe { &*source.cast::<heap::ObjectHeader>() };
    if !header.is_valid() || bytes != header.size as usize {
        return Err(invalid("typed copy requires a live owned object"));
    }
    Ok(ObjectCopy {
        source,
        owner: header.type_id,
        bytes,
        flags: header.flags,
        field_offset: 0,
    })
}

fn text(
    state: &InterpreterState,
    source: Value,
    budget: &mut Budget,
) -> InterpreterResult<(Operation, usize)> {
    if source.is_small_string() {
        return Ok((Operation::Identity(source), 0));
    }
    let storage = super::text_storage::TextStorage::checked(state, source)
        .map_err(preparation_error)?;
    text_storage_operation(state, storage, budget)
}

fn text_storage_operation(
    state: &InterpreterState,
    storage: super::text_storage::TextStorage,
    budget: &mut Budget,
) -> InterpreterResult<(Operation, usize)> {
    let len = storage.readable_prefix(state).map_err(preparation_error)?;
    let data = storage.data;
    // Capacity is a reservation, not Text's value. Like its declared Clone,
    // copy only the initialized bytes, without duplicating unused reservation.
    let capacity = len;
    let extent = if capacity == 0 { 0 } else {
        capacity.checked_add(1).ok_or_else(|| invalid("Text extent overflow"))?
    };
    budget.allocation(heap::TEXT_RECORD_SIZE)?;
    budget.allocation(extent)?;
    let inline = heap::TEXT_RECORD_SIZE
        .checked_add(extent)
        .is_some_and(|total| total <= heap::MAX_ALLOCATION_SIZE);
    let allocations = if inline {
        1
    } else {
        1 + usize::from(extent != 0)
    };
    Ok((
        Operation::Text {
            source: data,
            len,
            capacity,
            extent,
            inline,
        },
        allocations,
    ))
}
fn fields<'a>(
    mut copy: ObjectCopy,
    fields: &'a [NodeId],
    offset: usize,
    budget: &mut Budget,
) -> InterpreterResult<(Operation, Children<'a>, usize)> {
    let slots = if offset == 0 {
        fields.len().max(1)
    } else {
        fields.len()
    };
    if slots.checked_mul(8).and_then(|n| n.checked_add(offset)) != Some(copy.bytes) {
        return Err(invalid(
            "typed copy object extent differs from its declaration",
        ));
    }
    // Empty records carry a VM padding slot, which is not logical payload.
    budget.allocation(offset + fields.len() * 8)?;
    copy.field_offset = offset;
    // SAFETY: the exact extent includes every declared field and the sum tag.
    let source = unsafe { copy.source.add(heap::OBJECT_HEADER_SIZE + offset).cast() };
    Ok((
        Operation::Object(copy),
        Children::Fields { source, fields },
        1,
    ))
}

/// Execute only the checked field path, using the existing reference/extent
/// authorities. The path cannot run arbitrary Clone code or change its source.
fn counter(
    state: &mut InterpreterState,
    source: Value,
    contract: &crate::retain_forward::RetainForward,
    budget: &mut Budget,
) -> InterpreterResult<Value> {
    let mut current = source;
    let mut raw_allowed = false;
    for (index, field) in contract.counter_path().iter().enumerate() {
        budget.step()?;
        let place = cbgr_helpers::resolve_receiver_place(state, current)
            .map_err(preparation_error)?
            .into_record(state)
            .map_err(preparation_error)?;
        let last = index + 1 == contract.counter_path().len();
        if last {
            place.require_write().map_err(preparation_error)?;
        }
        let offset = usize::from(field.index) * std::mem::size_of::<Value>();
        if let Some(slot) = cbgr_helpers::raw_record_field_slot(state, place.value, offset)
            .map_err(preparation_error)?
        {
            if !raw_allowed {
                return Err(invalid(
                    "retained counter raw projection lacks its unsafe declaration",
                ));
            }
            if last {
                let (owner, len) = super::cbgr::bridge_projection_extent(state, slot as usize)
                    .map_err(preparation_error)?
                    .ok_or_else(|| invalid("retained counter allocation disappeared"))?;
                return state
                    .heap
                    .project_raw_slot(owner, len, slot as usize - owner, place.capabilities)
                    .map_err(preparation_error);
            }
            // SAFETY: raw_record_field_slot proved this live Value-sized slot;
            // the verified path carries an explicit unsafe source declaration.
            current = unsafe { slot.read_unaligned() };
        } else {
            let owner = match field.record {
                TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => id,
                _ => return Err(invalid("retained counter lost its record declaration")),
            };
            let copy = object(state, place.value, owner)?;
            let count = state
                .module
                .get_type(owner)
                .ok_or_else(|| invalid("retained counter owner is absent"))?
                .fields
                .len();
            if copy.bytes != count.max(1) * 8 || offset + 8 > copy.bytes {
                return Err(invalid(
                    "retained counter owner has a different field extent",
                ));
            }
            if last {
                return state
                    .heap
                    .project_object_field(copy.source as usize, offset, place.capabilities)
                    .map_err(preparation_error);
            }
            // SAFETY: exact live owner and field extent were checked above.
            current = unsafe {
                copy.source
                    .add(heap::OBJECT_HEADER_SIZE + offset)
                    .cast::<Value>()
                    .read_unaligned()
            };
        }
        raw_allowed = matches!(
            field.field,
            TypeRef::Reference {
                tier: CbgrTier::Tier2,
                ..
            }
        );
    }
    Err(invalid("retained counter path is empty"))
}

fn inspect<'a>(
    state: &mut InterpreterState,
    source: Value,
    plan: &'a CopyPlan,
    mut node: NodeId,
    budget: &mut Budget,
) -> InterpreterResult<(Operation, Children<'a>, usize, bool)> {
    for _ in 0..plan.nodes.len() {
        match plan
            .nodes
            .get(node.0)
            .ok_or_else(|| invalid("typed copy plan edge is absent"))?
        {
            CopyNode::Alias(next) => {
                budget.step()?;
                node = *next;
            }
            CopyNode::Identity => {
                return Ok((Operation::Identity(source), Children::None, 0, false));
            }
            CopyNode::TensorStorage => {
                state.heap.tensor_owner(source)?;
                budget.allocation(std::mem::size_of::<crate::interpreter::tensor::TensorHandle>())?;
                return Ok((Operation::TensorStorage(source), Children::None, 1, false));
            }
            CopyNode::Text => {
                let (operation, allocations) = text(state, source, budget)?;
                return Ok((operation, Children::None, allocations, false));
            }
            CopyNode::Callable(signature) => {
                return Ok(match state.heap.validate_callable(&state.module, source, signature)? {
                    Some(owner) => (Operation::Callable { value: source, owner }, Children::None, 1, false),
                    None => (Operation::Identity(source), Children::None, 0, false),
                });
            }
            CopyNode::Record {
                owner,
                fields: declared,
            } => {
                let (operation, children, allocations) =
                    fields(object(state, source, *owner)?, declared, 0, budget)?;
                return Ok((operation, children, allocations, true));
            }
            CopyNode::Sum { owner, variants } => {
                let copy = object(state, source, *owner)?;
                if copy.bytes < 8 || !copy.flags.contains(heap::ObjectFlags::VARIANT) {
                    return Err(invalid("typed copy requires a declared sum representation"));
                }
                // SAFETY: the exact live owner includes its complete sum tag.
                let tag = unsafe { heap::variant_tag(copy.source.cast()) };
                let declared = variants
                    .iter()
                    .find(|(selected, _)| *selected == tag)
                    .map(|(_, fields)| fields.as_slice())
                    .ok_or_else(|| invalid("typed copy sum tag is not declared"))?;
                let (operation, children, allocations) = fields(copy, declared, 8, budget)?;
                return Ok((operation, children, allocations, true));
            }
            CopyNode::List { element, .. } | CopyNode::Array { element, .. } => {
                let shape = if let CopyNode::Array { fixed_length, packed, .. } = &plan.nodes[node.0]
                    && let Some((data, len, encoding)) = state.heap.array_copy_view(source)?
                {
                    if let Some(owner) = encoding.packed_type() {
                        let (width, float) = heap::typed_array_element_spec(owner)
                            .ok_or_else(|| invalid("unknown packed array encoding"))?;
                        if *packed != Some(PackedElement { width, float })
                            || fixed_length.is_some_and(|count| u64::try_from(len).ok() != Some(count))
                        {
                            return Err(invalid("packed array encoding or extent differs from its declaration"));
                        }
                        let bytes = len.checked_mul(width).ok_or_else(|| invalid("array extent overflow"))?;
                        budget.allocation(bytes)?;
                        let op = Operation::PackedArray { data, bytes, owner };
                        return Ok((op, Children::None, 1, false));
                    }
                    list_storage::CopyElements::slots(data, len)
                } else {
                    list_storage::CopyElements::resolve(state, source).map_err(preparation_error)?
                };
                if let CopyNode::Array { fixed_length, packed, .. } = &plan.nodes[node.0] {
                    if fixed_length.is_some_and(|count| u64::try_from(shape.len).ok() != Some(count)) {
                        return Err(invalid(
                            "typed copy array length differs from its declaration",
                        ));
                    }
                    if shape.encoding == TypeId::BYTE_LIST
                        && *packed != Some(PackedElement { width: 1, float: false })
                    {
                        return Err(invalid("packed byte storage differs from the declared array element"));
                    }
                }
                let scalar = matches!(plan.nodes.get(element.0), Some(CopyNode::Identity));
                if shape.width != std::mem::size_of::<Value>() && !scalar {
                    return Err(invalid("packed storage cannot carry owned compound values"));
                }
                budget.allocation(
                    shape
                        .allocation_bytes()
                        .ok_or_else(|| invalid("typed copy allocation extent overflow"))?,
                )?;
                let children = if scalar {
                    Children::None
                } else {
                    Children::Elements {
                        source: shape.data.cast(),
                        length: shape.len,
                        node: *element,
                    }
                };
                let allocations = shape.allocation_count();
                return Ok((Operation::List(shape), children, allocations, true));
            }
            CopyNode::Shared {
                owner, contract, ..
            } => {
                let copy = object(state, source, *owner)?;
                let counter = counter(state, source, contract, budget)?;
                let layout =
                    crate::retain_copy::layout(&state.module, contract.owner()).map_err(invalid)?;
                if copy.bytes != layout.fields.max(1) * 8 {
                    return Err(invalid(
                        "retained copy handle extent differs from its declaration",
                    ));
                }
                budget.allocation(copy.bytes)?;
                return Ok((
                    Operation::Retained {
                        source,
                        counter,
                        layout,
                    },
                    Children::None,
                    1,
                    false,
                ));
            }
            CopyNode::Map { owner, key, value } => {
                // CopyNode::Map comes only from the declared standard Map.
                // The VM literal has a distinct physical identity. Validate
                // its flat header and backing before reusing the copy plan.
                let copy = if super::flat_map::FlatMap::is_carrier(state, source) {
                    super::flat_map::FlatMap::checked(state, source).map_err(preparation_error)?;
                    object(state, source, TypeId::MAP)?
                } else {
                    object(state, source, *owner)?
                };
                if copy.bytes != 3 * 8 && copy.bytes != 4 * 8 {
                    return Err(invalid("typed Map copy has an invalid owner extent"));
                }
                // SAFETY: the live owner's complete three/four fields were checked.
                let fields = unsafe { copy.source.add(heap::OBJECT_HEADER_SIZE).cast::<Value>() };
                let (len, cap, backing) = unsafe {
                    (
                        nonnegative(fields.read_unaligned())?,
                        nonnegative(fields.add(1).read_unaligned())?,
                        fields.add(2).read_unaligned(),
                    )
                };
                if len > cap {
                    return Err(invalid("typed Map copy length exceeds capacity"));
                }
                let address = super::ffi_extended::value_as_addr(backing) as *mut u8;
                let managed = state.heap.backing_view(address);
                // SAFETY: backing_view only yields an owner from live heap membership.
                let flat = managed.owner.is_some_and(|owner| unsafe {
                    (*owner.cast::<heap::ObjectHeader>())
                        .flags
                        .contains(heap::ObjectFlags::HASH_BUCKETS)
                });
                let stride = if flat { 2 } else { 4 };
                let extent = cap
                    .checked_mul(stride * 8)
                    .ok_or_else(|| invalid("typed Map copy extent overflow"))?;
                let data = if cap == 0 {
                    if !address.is_null() {
                        return Err(invalid("empty Map has unexpected backing"));
                    }
                    std::ptr::null_mut()
                } else if flat {
                    if managed.payload_size != Some(extent) {
                        return Err(invalid("typed Map bucket extent differs from capacity"));
                    }
                    managed.data
                } else {
                    if state.cbgr_bridge_extents.get(&(address as usize)) != Some(&extent) {
                        return Err(invalid("typed Map copy requires its owned Slot allocation"));
                    }
                    address
                };
                budget.allocation(
                    copy.bytes
                        .checked_add(extent)
                        .ok_or_else(|| invalid("typed copy allocation extent overflow"))?,
                )?;
                let mut occupied = 0;
                for bucket in 0..cap {
                    budget.step()?;
                    // SAFETY: every complete bucket lies within the validated extent.
                    let entry = unsafe { data.cast::<Value>().add(bucket * stride) };
                    let used = if flat {
                        !unsafe { entry.read_unaligned() }.is_vacant_hash_key()
                    } else {
                        let hash = unsafe { entry.add(2).read_unaligned() }
                            .try_as_i64()
                            .ok_or_else(|| invalid("typed Map Slot hash lacks its Int carrier"))?;
                        if hash < -1 {
                            return Err(invalid("typed Map Slot hash is invalid"));
                        }
                        hash > 0
                    };
                    occupied += usize::from(used);
                }
                if occupied != len {
                    return Err(invalid("typed Map initialized count differs from length"));
                }
                let operation = Operation::Backed {
                    object: copy,
                    source: data,
                    extent,
                    field: 2,
                    backing: if flat {
                        Backing::HashBuckets { capacity: cap }
                    } else {
                        Backing::Raw
                    },
                };
                return Ok((
                    operation,
                    Children::Map {
                        source: data.cast(),
                        capacity: cap,
                        stride,
                        key: *key,
                        value: *value,
                    },
                    1 + usize::from(extent != 0),
                    true,
                ));
            }
            CopyNode::Deque { owner, element } => {
                let copy = object(state, source, *owner)?;
                if copy.bytes != 4 * 8 {
                    return Err(invalid("typed Deque copy has an invalid owner extent"));
                }
                // SAFETY: the exact owner includes the four declared ring fields.
                let fields = unsafe { copy.source.add(heap::OBJECT_HEADER_SIZE).cast::<Value>() };
                let (backing, head, len, cap) = unsafe {
                    (
                        fields.read_unaligned(),
                        nonnegative(fields.add(1).read_unaligned())?,
                        nonnegative(fields.add(2).read_unaligned())?,
                        nonnegative(fields.add(3).read_unaligned())?,
                    )
                };
                if len > cap || (cap == 0 && head != 0) || (cap != 0 && head >= cap) {
                    return Err(invalid("typed Deque ring bounds are invalid"));
                }
                let address = super::ffi_extended::value_as_addr(backing) as *mut u8;
                let extent = cap
                    .checked_mul(8)
                    .ok_or_else(|| invalid("typed Deque extent overflow"))?;
                let view = state.heap.backing_view(address);
                let data = if cap == 0 {
                    if !address.is_null() {
                        return Err(invalid("empty Deque has backing"));
                    }
                    std::ptr::null_mut()
                } else if view.owner.is_some() {
                    if view.payload_size != Some(extent) {
                        return Err(invalid("Deque backing extent differs from capacity"));
                    }
                    view.data
                } else {
                    if state.cbgr_bridge_extents.get(&(address as usize)) != Some(&extent) {
                        return Err(invalid("Deque copy requires its owned ring allocation"));
                    }
                    address
                };
                budget.allocation(
                    copy.bytes
                        .checked_add(extent)
                        .ok_or_else(|| invalid("typed copy allocation extent overflow"))?,
                )?;
                return Ok((
                    Operation::Backed {
                        object: copy,
                        source: data,
                        extent,
                        field: 0,
                        backing: Backing::Raw,
                    },
                    Children::Ring {
                        source: data.cast(),
                        capacity: cap,
                        length: len,
                        head,
                        node: *element,
                    },
                    1 + usize::from(extent != 0),
                    true,
                ));
            }
        }
    }
    Err(invalid("typed copy alias graph is cyclic"))
}
fn nonnegative(value: Value) -> InterpreterResult<usize> {
    value
        .try_as_i64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| invalid("typed copy storage index is not a nonnegative Int"))
}

/// Preflight retains a linear operation schedule, not copied storage. A common
/// subgraph may appear repeatedly; only an active owning ancestor is a cycle.
fn preflight(
    state: &mut InterpreterState,
    source: Value,
    plan: &CopyPlan,
    limits: CopyLimits,
) -> InterpreterResult<Schedule> {
    preflight_sources(state, [(source, NodeId(0))], plan, limits)
}

fn preflight_sources(
    state: &mut InterpreterState,
    sources: impl IntoIterator<Item = (Value, NodeId)>,
    plan: &CopyPlan,
    limits: CopyLimits,
) -> InterpreterResult<Schedule> {
    for node in &plan.nodes {
        if let CopyNode::Shared { contract, .. } = node {
            contract.validate(&state.module).map_err(invalid)?;
        }
    }
    let mut budget = Budget::new(limits);
    let mut stack: List<Frame<'_>> = List::new();
    let mut active = Set::new();
    let mut schedule = Schedule {
        steps: List::new(),
        roots: 0,
        allocations: 0,
    };
    let mut sources = sources.into_iter();
    let mut next = sources.next().map(|(value, node)| (value, node, Destination::Root));
    loop {
        if let Some((source, node, destination)) = next.take() {
            budget.step()?;
            let (operation, children, allocations, owning) =
                inspect(state, source, plan, node, &mut budget)?;
            // Object, List and Backed initialize every live child slot from
            // its source bytes. Keep root results, but skip a redundant child
            // write after inspection has validated and charged the operation.
            if matches!(destination, Destination::Root) {
                schedule.roots += 1;
            } else if matches!(operation, Operation::Identity(_)) {
                debug_assert!(!owning && allocations == 0 && matches!(children, Children::None));
                continue;
            }
            let owner = owning.then_some(source);
            if let Some(owner) = owner {
                active
                    .try_reserve(1)
                    .map_err(|_| failed(CopyFailure::AllocationFailure))?;
                if !active.insert(owner) {
                    return Err(failed(CopyFailure::OwnedCycle));
                }
            }
            let operation_index = schedule.steps.len();
            push(
                &mut schedule.steps,
                Step {
                    operation,
                    destination,
                },
            )?;
            schedule.allocations = schedule
                .allocations
                .checked_add(allocations)
                .ok_or_else(|| invalid("typed copy allocation count overflow"))?;
            push(
                &mut stack,
                Frame {
                    owner,
                    operation: operation_index,
                    next: 0,
                    children,
                },
            )?;
        }
        let Some(frame) = stack.last_mut() else {
            if let Some((source, node)) = sources.next() {
                next = Some((source, node, Destination::Root));
                continue;
            }
            break;
        };
        while frame.children.vacant(frame.next) {
            budget.step()?;
            frame.next += 1;
        }
        if let Some(slot) = frame.children.at(frame.next) {
            frame.next += 1;
            let destination = if slot.element {
                Destination::Element {
                    parent: frame.operation,
                    index: slot.index,
                }
            } else {
                Destination::Field {
                    parent: frame.operation,
                    index: slot.index,
                }
            };
            // SAFETY: inspection established the initialized source slot.
            next = Some((
                unsafe { slot.source.read_unaligned() },
                slot.node,
                destination,
            ));
        } else {
            let owner = frame.owner;
            stack.pop();
            if let Some(owner) = owner {
                active.remove(&owner);
            }
        }
    }
    Ok(schedule)
}

/// The ledger never grows after preparation begins. Cleanup frees only newly
/// allocated storage and atomically subtracts exactly its own successful retains.
enum Entry {
    Managed(heap::Object),
    Raw(i64),
    Prepared(PreparedRetain),
    Retained(RetainedCopy),
    CallablePrepared(heap::CallableOwner),
    CallableRetained(heap::CallableOwner),
    Vacant,
}
struct Transaction {
    // A Text or a flat container needs a descriptor and at most one backing.
    // Keep both receipts inline. Larger plans still reserve before any write.
    entries: smallvec::SmallVec<[Entry; 2]>,
    limit: usize,
    // Entries before this index only need processing on abort. The preflight
    // limit is a sentinel even if preparation uses fewer receipts.
    first_retain: usize,
}
impl Transaction {
    fn new(limit: usize) -> InterpreterResult<Self> {
        let mut entries = smallvec::SmallVec::new();
        entries
            .try_reserve_exact(limit)
            .map_err(|_| failed(CopyFailure::AllocationFailure))?;
        Ok(Self { entries, limit, first_retain: limit })
    }
    #[inline]
    fn record(&mut self, entry: Entry) {
        if matches!(&entry, Entry::Prepared(_) | Entry::CallablePrepared(_)) {
            self.first_retain = self.first_retain.min(self.entries.len());
        }
        self.entries.push(entry);
    }
    fn room(&self) -> InterpreterResult<()> {
        // Only preflight grants room, even when inline storage has spare slots.
        if self.entries.len() < self.limit {
            Ok(())
        } else {
            Err(invalid(
                "typed copy preparation exceeded its reserved journal",
            ))
        }
    }
    fn managed(
        &mut self,
        state: &mut InterpreterState,
        owner: TypeId,
        bytes: usize,
    ) -> InterpreterResult<Output> {
        self.managed_with(state, |heap| heap.alloc(owner, bytes))
    }
    fn managed_with(
        &mut self,
        state: &mut InterpreterState,
        allocate: impl FnOnce(&mut heap::Heap) -> InterpreterResult<heap::Object>,
    ) -> InterpreterResult<Output> {
        self.room()?;
        let object = allocate(&mut state.heap).map_err(allocation_error)?;
        state.record_allocation();
        let output = Output {
            value: Value::from_ptr(object.as_ptr().cast::<u8>()),
            fields: object.data_ptr().cast(),
            elements: std::ptr::null_mut(),
        };
        self.record(Entry::Managed(object));
        Ok(output)
    }
    fn object(
        &mut self,
        state: &mut InterpreterState,
        copy: ObjectCopy,
    ) -> InterpreterResult<Output> {
        // SAFETY: preflight established the exact initialized payload. Live
        // sources do not move or retire while the transaction allocates.
        let bytes = unsafe {
            std::slice::from_raw_parts(copy.source.add(heap::OBJECT_HEADER_SIZE), copy.bytes)
        };
        // Initialize once, including tag and identity slots. Later child
        // steps overwrite only the slots requiring a distinct owner.
        let mut output = self.managed_with(state, |heap| {
            heap.alloc_sequence(copy.owner, copy.bytes, heap::SequenceInit::Prefix(bytes))
        })?;
        // SAFETY: only the journal owns this fresh object. The field offset
        // lies within its payload, or at the end for an empty variant.
        unsafe {
            let layout = if copy.owner == TypeId::BYTE_LIST {
                heap::ObjectFlags::VARIANT | heap::ObjectFlags::HAS_REFS
            } else {
                heap::ObjectFlags::VARIANT
            };
            (*output.value.as_ptr::<heap::ObjectHeader>()).flags |= copy.flags & layout;
            output.fields = output.fields.cast::<u8>().add(copy.field_offset).cast();
        }
        Ok(output)
    }
    fn raw(
        &mut self,
        state: &mut InterpreterState,
        bytes: usize,
    ) -> InterpreterResult<(Value, *mut u8)> {
        self.room()?;
        let bytes = i64::try_from(bytes)
            .map_err(|_| invalid("typed copy backing extent exceeds allocator range"))?;
        let address = super::ffi_extended::cbgr_user_allocate(state, bytes, 8);
        if address == 0 {
            return Err(failed(CopyFailure::AllocationFailure));
        }
        self.record(Entry::Raw(address));
        Ok((Value::from_i64(address), address as *mut u8))
    }
    fn prepare(
        &mut self,
        state: &mut InterpreterState,
        operation: &Operation,
    ) -> InterpreterResult<Output> {
        match operation {
            Operation::Identity(value) => Ok(Output::scalar(*value)),
            Operation::TensorStorage(source) => {
                self.room()?;
                let owner = state.heap.tensor_owner(*source)?;
                // SAFETY: the live owner carries one initialized TensorHandle. Its clone retains
                // the allocation. Each result gets a separate header and can be retired independently.
                let tensor = unsafe { &*owner.data_ptr().cast::<crate::interpreter::tensor::TensorHandle>() };
                let retained = tensor.try_retain().ok_or_else(|| failed(CopyFailure::RetainRefused))?;
                let object = state.heap.alloc_tensor(retained)?;
                state.record_allocation();
                let output = Output::scalar(Value::from_ptr(object.as_ptr().cast::<u8>()));
                self.record(Entry::Managed(object));
                Ok(output)
            }
            Operation::Callable { value, owner } => {
                self.room()?;
                self.record(Entry::CallablePrepared(*owner));
                Ok(Output::scalar(*value))
            }
            Operation::Text {
                source,
                len,
                capacity,
                extent,
                inline,
            } => {
                if *inline {
                    let bytes = if *len == 0 {
                        &[][..]
                    } else {
                        // SAFETY: preflight proved the live initialized source prefix
                        // of `*len` bytes, and no callback can retire it before copy.
                        unsafe { std::slice::from_raw_parts(*source, *len) }
                    };
                    return self.managed_with(state, |heap| heap.alloc_text_copy(bytes));
                }
                let output = self.managed(state, TypeId::TEXT, heap::TEXT_RECORD_SIZE)?;
                let pointer = if *extent == 0 {
                    Value::nil()
                } else {
                    let (value, target) = self.raw(state, *extent)?;
                    // SAFETY: preflight proved the initialized source prefix;
                    // the journal owns capacity+1 bytes and len <= capacity.
                    unsafe {
                        if *len != 0 {
                            std::ptr::copy_nonoverlapping(*source, target, *len);
                        }
                        target.add(*len).write(0);
                    }
                    value
                };
                // SAFETY: the unpublished wrapper has exactly three fields.
                unsafe {
                    output.fields.write(pointer);
                    output.fields.add(1).write(Value::from_i64(*len as i64));
                    output.fields.add(2).write(Value::from_i64(*capacity as i64));
                    (*output.value.as_ptr::<heap::ObjectHeader>()).flags
                        .insert(heap::ObjectFlags::TEXT_OWNED_BUFFER);
                }
                Ok(output)
            }
            Operation::Object(copy) => self.object(state, *copy),
            Operation::PackedArray { data, bytes, owner } => {
                let prefix = if *bytes == 0 {
                    &[][..]
                } else {
                    // SAFETY: preflight proved this exact initialized view.
                    // No callback or retirement can intervene during preparation.
                    unsafe { std::slice::from_raw_parts(*data, *bytes) }
                };
                self.managed_with(state, |heap| {
                    heap.alloc_sequence(*owner, *bytes, heap::SequenceInit::Prefix(prefix))
                })
            }
            Operation::Retained {
                source,
                counter,
                layout,
            } => {
                self.room()?;
                let prepared = PreparedRetain::prepare(state, *source, *counter, *layout)
                    .map_err(preparation_error)?;
                let output = Output::scalar(prepared.prepared_value());
                self.record(Entry::Prepared(prepared));
                Ok(output)
            }
            Operation::List(shape) => {
                // Wrapper and backing can have the same tag and size.
                // Only the three-slot wrapper has a reference to trace.
                let mut output = self.managed_with(state, |heap| heap.alloc_array(shape.encoding, 3))?;
                let backing = if shape.capacity == 0 {
                    Value::from_i64(0)
                } else {
                    let prefix = if shape.len == 0 {
                        &[][..]
                    } else {
                        // SAFETY: preflight checked the live extent and stride.
                        // Shared views may overlap. Only their initialized
                        // prefix is borrowed, until this allocation returns.
                        unsafe { std::slice::from_raw_parts(shape.data, shape.len * shape.width) }
                    };
                    let buffer = self.managed_with(state, |heap| {
                        heap.alloc_sequence(
                            shape.encoding,
                            shape.capacity * shape.width,
                            heap::SequenceInit::Prefix(prefix),
                        )
                    })?;
                    output.elements = buffer.fields;
                    buffer.value
                };
                // SAFETY: the journal owns the complete three-field wrapper.
                unsafe {
                    output.fields.write(Value::from_i64(shape.len as i64));
                    output
                        .fields
                        .add(1)
                        .write(Value::from_i64(shape.capacity as i64));
                    output.fields.add(2).write(backing);
                }
                Ok(output)
            }
            Operation::Backed {
                object,
                source,
                extent,
                field,
                backing,
            } => {
                let mut output = self.object(state, *object)?;
                if *extent != 0 {
                    let (value, target) = match backing {
                        Backing::Raw => {
                            let pair = self.raw(state, *extent)?;
                            // SAFETY: the complete raw backing was checked. Only
                            // occupied slots are interpreted as typed values.
                            unsafe { std::ptr::copy_nonoverlapping(*source, pair.1, *extent) };
                            pair
                        }
                        Backing::HashBuckets { capacity } => {
                            // SAFETY: inspection proved the exact initialized
                            // HASH_BUCKETS payload and count. The owner stays
                            // live and unchanged until preparation completes.
                            let entries = unsafe {
                                std::slice::from_raw_parts(source.cast::<[Value; 2]>(), *capacity)
                            };
                            let table = self.managed_with(state, |heap| {
                                heap.alloc_bucket_table(heap::BucketInit::Copy(entries))
                            })?;
                            (table.value, table.fields.cast())
                        }
                    };
                    // SAFETY: the checked header is private to this transaction.
                    unsafe { output.fields.add(*field).write(value) };
                    output.elements = target.cast();
                }
                Ok(output)
            }
        }
    }
    fn commit(&mut self, state: &mut InterpreterState) -> InterpreterResult<()> {
        for index in self.first_retain..self.entries.len() {
            if matches!(&self.entries[index], Entry::Managed(_) | Entry::Raw(_)) {
                continue;
            }
            let entry = std::mem::replace(&mut self.entries[index], Entry::Vacant);
            self.entries[index] = match entry {
                Entry::CallablePrepared(owner) => {
                    if let Err(error) = state.heap.retain_callable(owner) {
                        self.entries[index] = Entry::CallablePrepared(owner);
                        return Err(error);
                    }
                    Entry::CallableRetained(owner)
                }
                Entry::Prepared(prepared) => match prepared.retain(state) {
                    Ok(retained) => Entry::Retained(retained),
                    Err((prepared, _error)) => {
                        self.entries[index] = Entry::Prepared(prepared);
                        return Err(failed(CopyFailure::RetainRefused));
                    }
                },
                other => other,
            };
        }
        Ok(())
    }
    fn abort(mut self, state: &mut InterpreterState) -> InterpreterResult<()> {
        let mut failure = None;
        while let Some(entry) = self.entries.pop() {
            match entry {
                // SAFETY: every receipt is a distinct unpublished allocation;
                // no user Drop or traversal of aliased fields is performed.
                Entry::Managed(object) => unsafe {
                    state.heap.free(object);
                },
                Entry::Raw(address) => super::ffi_extended::cbgr_user_deallocate(state, address),
                Entry::Prepared(prepared) => prepared.abort(state),
                Entry::Retained(retained) => {
                    if retained.abort(state).is_err() && failure.is_none() {
                        failure = Some(failed(CopyFailure::RollbackFailure));
                    }
                }
                Entry::CallableRetained(owner) => {
                    if state.heap.undo_callable_retain(owner).is_err() && failure.is_none() {
                        failure = Some(failed(CopyFailure::RollbackFailure));
                    }
                }
                Entry::CallablePrepared(_) => (),
                Entry::Vacant => (),
            }
        }
        failure.map_or(Ok(()), Err)
    }
    fn publish(mut self) {
        while self.entries.len() > self.first_retain {
            if let Some(Entry::Retained(retained)) = self.entries.pop() {
                retained.publish();
            }
        }
    }
}

fn execute(
    state: &mut InterpreterState,
    source: Value,
    plan: &CopyPlan,
    limits: CopyLimits,
) -> InterpreterResult<Value> {
    if let [CopyNode::Text] = plan.nodes.as_slice() {
        return copy_text(state, source, limits);
    }
    let schedule = preflight(state, source, plan, limits)?;
    execute_schedule(state, schedule).map(|values| values[0])
}

// A packed byte List has no owned child values. Reuse the checked List
// operation, including journal rollback if the second allocation fails.
pub(super) fn copy_byte_list(state: &mut InterpreterState, source: Value) -> InterpreterResult<Value> {
    let mut budget = Budget::new(state.config.typed_copy_limits);
    budget.step()?;
    let shape = list_storage::CopyElements::from_owner(state, source).map_err(preparation_error)?;
    budget.allocation(
        shape.allocation_bytes().ok_or_else(|| invalid("packed List allocation extent overflow"))?,
    )?;
    transact(state, shape.allocation_count(), |transaction, state| {
        transaction.prepare(state, &Operation::List(shape)).map(|output| output.value)
    })
}

// A single Text root has no edges, retains or owner-cycle check. Keep the
// same budget, storage validation and allocation journal as a nested Text
// without constructing the traversal stack, schedule or output vectors.
fn copy_text(state: &mut InterpreterState, source: Value, limits: CopyLimits)
    -> InterpreterResult<Value>
{
    copy_text_root(state, limits, |state, budget| text(state, source, budget))
        .map(|(value, _, _)| value)
}

// Both entrants charge exactly one root and use the same allocation journal.
// Report the declared payload charge, including a separate buffer if present.
#[inline]
fn copy_text_root(
    state: &mut InterpreterState,
    limits: CopyLimits,
    prepare: impl FnOnce(&InterpreterState, &mut Budget) -> InterpreterResult<(Operation, usize)>,
) -> InterpreterResult<(Value, u64, Option<(*const u8, usize)>)> {
    let mut budget = Budget::new(limits);
    budget.step()?;
    let (operation, allocations) = prepare(state, &mut budget)?;
    if let Operation::Identity(value) = operation {
        return Ok((value, 0, None));
    }
    let bytes = (limits.max_allocation_bytes - budget.bytes) as u64;
    // A single-allocation inline Text copy cannot partially allocate or fail
    // during retain/commit, so it needs no multi-entry rollback journal.
    if let Operation::Text {
        source,
        len,
        inline: true,
        ..
    } = operation
    {
        let slice = if len == 0 {
            &[][..]
        } else {
            // SAFETY: `prepare` proved the live initialized source prefix of
            // `len` bytes, and no callback can retire it before copy.
            unsafe { std::slice::from_raw_parts(source, len) }
        };
        let object = state.heap.alloc_text_copy(slice).map_err(allocation_error)?;
        state.record_allocation();
        // SAFETY: `alloc_text_copy` places `len` copied bytes immediately at
        // `data_ptr() + TEXT_RECORD_SIZE` inside the fresh `TEXT_INLINE` object.
        let inline_slice = if len == 0 {
            (std::ptr::null(), 0)
        } else {
            (
                unsafe { object.data_ptr().add(heap::TEXT_RECORD_SIZE) as *const u8 },
                len,
            )
        };
        return Ok((
            Value::from_ptr(object.as_ptr().cast::<u8>()),
            bytes,
            Some(inline_slice),
        ));
    }
    transact(state, allocations, |transaction, state| {
        transaction
            .prepare(state, &operation)
            .map(|output| (output.value, bytes, None))
    })
}

/// Only a verified concrete Text clone may use this entry. A refused carrier
/// leaves PC and storage untouched. Once admitted, typed failures are final.
/// The native caller publishes the sole output and must not retry this PC.
pub(crate) fn try_runtime_clone_text(
    state: &mut InterpreterState,
    source: Value,
    pc: u32,
) -> Option<InterpreterResult<(Value, u64, Option<(*const u8, usize)>)>> {
    if state.grad_recording || state.cbgr_diagnostics.is_some() {
        return None;
    }
    if source.is_small_string() {
        let limits = state.config.typed_copy_limits;
        state.call_stack.set_pc(pc);
        if limits.max_work == 0 {
            return Some(Err(failed(CopyFailure::WorkLimit)));
        }
        return Some(Ok((source, 0, None)));
    }
    if state.heap.epoch() > u64::from(u16::MAX) {
        return None;
    }
    let storage = super::text_storage::TextStorage::checked(state, source).ok()?;
    if !storage.clone_source(state) {
        return None;
    }
    let limits = state.config.typed_copy_limits;
    state.call_stack.set_pc(pc);
    // Direct inline-copy fast-path preserving exact `Budget` work/byte limits.
    if storage.is_inline() && limits.max_work > 0 {
        let len = match storage.readable_prefix(state) {
            Ok(len) => len,
            Err(err) => return Some(Err(preparation_error(err))),
        };
        let extent = if len == 0 {
            0
        } else {
            match len.checked_add(1) {
                Some(n) => n,
                None => return Some(Err(invalid("Text extent overflow"))),
            }
        };
        if let Some(total) = heap::TEXT_RECORD_SIZE.checked_add(extent)
            && total <= heap::MAX_ALLOCATION_SIZE
            && total <= limits.max_allocation_bytes
        {
            let slice = if len == 0 {
                &[][..]
            } else {
                // SAFETY: `storage.is_inline()` and `readable_prefix` proved
                // `storage.data[..len]` is live, readable, and unmutated.
                unsafe { std::slice::from_raw_parts(storage.data, len) }
            };
            let object = match state.heap.alloc_text_copy(slice) {
                Ok(obj) => obj,
                Err(err) => return Some(Err(allocation_error(err))),
            };
            state.record_allocation();
            let inline_slice = if len == 0 {
                (std::ptr::null(), 0)
            } else {
                (
                    // SAFETY: `alloc_text_copy` places `len` bytes at `data_ptr() + TEXT_RECORD_SIZE`.
                    unsafe { object.data_ptr().add(heap::TEXT_RECORD_SIZE) as *const u8 },
                    len,
                )
            };
            return Some(Ok((
                Value::from_ptr(object.as_ptr().cast::<u8>()),
                total as u64,
                Some(inline_slice),
            )));
        }
    }
    Some(copy_text_root(state, limits, |state, budget| {
        text_storage_operation(state, storage, budget)
    }))
}

fn execute_schedule(state: &mut InterpreterState, mut schedule: Schedule) -> InterpreterResult<List<Value>> {
    let mut roots = List::new();
    roots.try_reserve_exact(schedule.roots)
        .map_err(|_| failed(CopyFailure::AllocationFailure))?;
    transact(state, schedule.allocations, |transaction, state| {
        for i in 0..schedule.steps.len() {
            let (prepared, next) = schedule.steps.split_at_mut(i);
            let step = &mut next[0];
            let output = transaction.prepare(state, &step.operation)?;
            // Preflight emits parents before children. Reuse the consumed
            // destination in place, even when a later sibling still needs it.
            let old = std::mem::replace(&mut step.destination, Destination::Prepared {
                fields: output.fields,
                elements: output.elements,
            });
            let (parent, index, element) = match old {
                Destination::Root => {
                    roots.push(output.value);
                    continue;
                }
                Destination::Field { parent, index } => (parent, index, false),
                Destination::Element { parent, index } => (parent, index, true),
                Destination::Prepared { .. } => return Err(invalid("typed copy repeated a step")),
            };
            let Some(Destination::Prepared { fields, elements }) =
                prepared.get(parent).map(|step| step.destination)
            else {
                return Err(invalid("typed copy parent is not prepared"));
            };
            let pointer = if element { elements } else { fields };
            if pointer.is_null() {
                return Err(invalid("typed copy parent has no destination storage"));
            }
            // SAFETY: preflight checked this index against the matching
            // parent extent. Both allocations are still unpublished.
            unsafe { pointer.add(index).write_unaligned(output.value) };
        }
        Ok(roots)
    })
}

fn transact<T>(
    state: &mut InterpreterState,
    allocations: usize,
    prepare: impl FnOnce(&mut Transaction, &mut InterpreterState) -> InterpreterResult<T>,
) -> InterpreterResult<T> {
    let mut transaction = Transaction::new(allocations)?;
    let prepared = prepare(&mut transaction, state).and_then(|value| {
        transaction.commit(state)?;
        Ok(value)
    });
    match prepared {
        Ok(value) => {
            transaction.publish();
            Ok(value)
        }
        Err(error) => {
            transaction.abort(state)?;
            Err(error)
        }
    }
}

/// Formation copies the declared capture telescope in one transaction and with
/// one work/allocation budget. No partial environment is published on failure.
pub(super) fn copy_captures(
    state: &mut InterpreterState, values: &[Value], types: &[TypeRef],
) -> InterpreterResult<List<Value>> {
    if values.len() != types.len() {
        return Err(invalid("capture values and declarations have different arity"));
    }
    let plan = copy_plan::build(&state.module, &TypeRef::Tuple(types.to_vec())).map_err(invalid)?;
    let Some(CopyNode::Record { fields, .. }) = plan.nodes.first() else {
        return Err(invalid("capture telescope lacks its structural field plan"));
    };
    let sources = values.iter().copied().zip(fields.iter().copied());
    let schedule = preflight_sources(state, sources, &plan, state.config.typed_copy_limits)?;
    execute_schedule(state, schedule)
}

pub(in super::super) fn handle(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    use super::typed_sites::{Action, Site};
    let site = Site::current(state);
    if let Some((next, src, action)) = site.and_then(|s| s.lookup(state)) {
        match action {
            Action::CopyText { dst } => {
                state.set_pc(next);
                let source = state.get_reg(src);
                let limits = state.config.typed_copy_limits;
                let result = if source.is_small_string() && limits.max_work != 0 {
                    source
                } else {
                    copy_text(state, source, limits)?
                };
                publish_copy(state, dst, src, result);
                return Ok(DispatchResult::Continue);
            }
            Action::Copy { dst, plan } => {
                state.set_pc(next);
                let source = state.get_reg(src);
                let limits = state.config.typed_copy_limits;
                let result = execute(state, source, &plan, limits)?;
                publish_copy(state, dst, src, result);
                return Ok(DispatchResult::Continue);
            }
            Action::GenericCopy { dst, template } => {
                state.set_pc(next);
                return handle_generic_copy(state, dst, src, &template);
            }
            _ => {}
        }
    }
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let declared = read_type_ref(state)?;
    let closed = super::flat_drop::simple(&declared);
    if !closed {
        if let Some(site) = site
            && super::flat_drop::simple_generic_template(&declared)
        {
            let shared = verum_common::Shared::new(declared);
            site.link(
                state,
                src,
                Action::GenericCopy {
                    dst,
                    template: shared.clone(),
                },
            );
            return handle_generic_copy(state, dst, src, &shared);
        }
        return handle_generic_copy(state, dst, src, &declared);
    }
    let declared = state.resolve_generic_witness(&declared)?;
    let source = state.get_reg(src);
    let result = copy_declared_at(state, source, &declared, site.map(|s| (s, dst, src)))?;
    publish_copy(state, dst, src, result);
    Ok(DispatchResult::Continue)
}

/// Zero-allocation fast path for generic `CloneTyped` sites whose parameter
/// resolves to a concrete primitive/identity or `Text` type in the current
/// frame, falling back cleanly to `resolve_generic_witness` otherwise.
fn handle_generic_copy(
    state: &mut InterpreterState,
    dst: Reg,
    src: Reg,
    template: &TypeRef,
) -> InterpreterResult<DispatchResult> {
    if let TypeRef::Generic(param_id) = template
        && let Some(args) = state.call_stack.current_generic_witnesses()
        && args.len() as u64 <= u64::from(u16::MAX) + 1
        && let Some(function) = state
            .call_stack
            .current()
            .and_then(|frame| state.get_function(frame.function))
    {
        let resolved = if args.len() > function.type_params.len() {
            args.get(usize::from(param_id.0))
        } else {
            function
                .type_params
                .iter()
                .zip(args)
                .rev()
                .find_map(|(p, arg)| (p.id == *param_id).then_some(arg))
        };
        if let Some(TypeRef::Concrete(cid)) = resolved {
            let concrete = TypeRef::Concrete(*cid);
            let source = state.get_reg(src);
            let limits = state.config.typed_copy_limits;
            match copy_plan::direct_node(&concrete) {
                Some(CopyNode::Identity) => {
                    Budget::new(limits).step()?;
                    publish_copy(state, dst, src, source);
                    return Ok(DispatchResult::Continue);
                }
                Some(CopyNode::Text) => {
                    let result = if source.is_small_string() {
                        Budget::new(limits).step()?;
                        source
                    } else {
                        copy_text(state, source, limits)?
                    };
                    publish_copy(state, dst, src, result);
                    return Ok(DispatchResult::Continue);
                }
                _ => {}
            }
        }
    }
    let declared = state.resolve_generic_witness(template)?;
    let source = state.get_reg(src);
    let result = copy_declared_at(state, source, &declared, None)?;
    publish_copy(state, dst, src, result);
    Ok(DispatchResult::Continue)
}

#[inline(always)]
pub(super) fn publish_copy(state: &mut InterpreterState, dst: Reg, src: Reg, result: Value) {
    state.set_reg(dst, result);
    super::super::super::autodiff_record::propagate_typed_copy(state, src, dst);
}

/// A concrete leaf needs no witness substitution. Only commit the write if
/// the ordinary copy policy proves identity for this particular source.
#[inline]
pub(super) fn try_copy_leaf(
    state: &mut InterpreterState,
    dst: Reg,
    src: Reg,
    id: TypeId,
) -> bool {
    let source = state.get_reg(src);
    if !direct_identity(&TypeRef::Concrete(id), source)
        || state.config.typed_copy_limits.max_work == 0
    {
        return false;
    }
    publish_copy(state, dst, src, source);
    true
}

/// A direct identity has no children, retained owners or mutable storage.
/// Inspect the carrier only when the declaration already selected Text.
#[inline]
fn direct_identity(declared: &TypeRef, source: Value) -> bool {
    match copy_plan::direct_node(declared) {
        Some(CopyNode::Identity) => true,
        Some(CopyNode::Text) => source.is_small_string(),
        _ => false,
    }
}

pub(super) fn copy_declared(state: &mut InterpreterState, source: Value, declared: &TypeRef)
    -> InterpreterResult<Value> {
    copy_declared_at(state, source, declared, None)
}

fn copy_declared_at(
    state: &mut InterpreterState,
    source: Value,
    declared: &TypeRef,
    site: Option<(super::typed_sites::Site, Reg, Reg)>,
) -> InterpreterResult<Value> {
    let limits = state.config.typed_copy_limits;
    if matches!(copy_plan::direct_node(declared), Some(CopyNode::Text)) {
        if let Some((site, dst, src)) = site {
            site.link(state, src, super::typed_sites::Action::CopyText { dst });
        }
        if source.is_small_string() {
            Budget::new(limits).step()?;
            return Ok(source);
        }
        return copy_text(state, source, limits);
    }
    if direct_identity(declared, source) {
        // Charge the root exactly as preflight_sources does, without allocating
        // a one-node plan, traversal stack, schedule and output buffers.
        Budget::new(limits).step()?;
        return Ok(source);
    }
    let plan = copy_plan::build(&state.module, declared).map_err(invalid)?;
    if let Some((site, dst, src)) = site && super::typed_sites::compact(&plan) {
        if let [CopyNode::Text] = plan.nodes.as_slice() {
            site.link(state, src, super::typed_sites::Action::CopyText { dst });
            return copy_text(state, source, limits);
        }
        let plan = verum_common::Shared::new(plan);
        site.link(state, src, super::typed_sites::Action::Copy { dst, plan: plan.clone() });
        return execute(state, source, &plan, limits);
    }
    execute(state, source, &plan, limits)
}

#[cfg(all(test, feature = "codegen"))]
#[path = "../../../../tests/unit/typed_copy_transactions.rs"]
mod tests;
