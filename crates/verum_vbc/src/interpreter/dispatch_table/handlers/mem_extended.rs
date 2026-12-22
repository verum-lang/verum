//! `Opcode::MemExtended` (0xBF) — the heap/pointer family's honest
//! home.  The allocator verbs (0x00-0x06) moved here from
//! `log_extended.rs` (the file the family was misfiled in — its name
//! lied about the content, T0852); the pointer/raw/array/static-mut
//! bands migrated from `ffi_extended.rs`'s SystemSubOpcode pocket.
//! Sub-op bytes per `MemSubOpcode` (`instruction.rs`).

use super::super::DispatchResult;
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::bytecode_io::*;
use super::envelope::dispatch_enveloped;
use super::super::super::heap;
use super::ffi_extended::{MAX_FFI_ALLOCATION_SIZE, value_as_addr};
use crate::encoding::{PackedArrayLayout, PackedArrayOperands};
use crate::instruction::Opcode;
use crate::types::TypeId;
use crate::value::Value;

/// Native scalar and pointer storage uses its machine representation; a value
/// with no separate native representation carries its complete boxed word.
fn raw_store_word(value: Value) -> i64 {
    if value.is_float() {
        value.as_f64().to_bits() as i64
    } else if value.is_regular_ptr() {
        value.as_ptr::<u8>() as i64
    } else if value.is_bool() {
        i64::from(value.as_bool())
    } else if value.is_int() {
        value.as_i64()
    } else {
        value.to_bits() as i64
    }
}

/// A source scalar always owns native bytes. A raw pointer cast may change
/// the reading of those bytes without changing the declaration's storage.
fn write_source_static(
    cell: &crate::interpreter::registers::NativeScalarCell,
    width: u8,
    value: Value,
) -> InterpreterResult<()> {
    let layout = cell.native_layout();
    if usize::from(width) == layout.width() && cell.write(value) {
        return Ok(());
    }
    let address = cell.address();
    let bits = raw_store_word(value);
    // SAFETY: the live cell owns an aligned eight-byte allocation. Raw
    // aliases write only the requested machine width within that allocation.
    unsafe {
        match width {
            1 => address.write(bits as u8),
            2 => address.cast::<u16>().write_unaligned(bits as u16),
            4 => address.cast::<u32>().write_unaligned(bits as u32),
            8 => address.cast::<u64>().write_unaligned(bits as u64),
            _ => return Err(InterpreterError::InvalidOperand {
                message: format!("invalid raw scalar store width: {width}"),
            }),
        }
    }
    Ok(())
}

/// An encoded register reference is never a native address, including when
/// an older archive used a sized raw load for a managed reference.
fn scalar_register_slot(state: &InterpreterState, value: Value) -> InterpreterResult<Option<Value>> {
    Ok(super::cbgr_helpers::live_register_slot(state, value)?
        .map(|index| state.registers.get_absolute(index)))
}

fn raw_managed_scalar(
    state: &InterpreterState,
    value: Value,
    width: u8,
    signed: bool,
) -> InterpreterResult<Option<Value>> {
    use crate::module::CType;
    let slot = if let Some(slot) = state.heap.read_projected_scalar(value, width)? {
        // The complete managed Value already has its scalar encoding. In
        // particular, Float bits and signed Int tags are not native integers.
        if usize::from(width) == std::mem::size_of::<Value>() {
            return Ok(Some(slot));
        }
        slot
    } else if let Some(slot) = scalar_register_slot(state, value)? {
        slot
    } else {
        super::cbgr_helpers::require_reference_capability(
            state, value, crate::value::Capabilities::READ,
        )?;
        return Ok(None);
    };
    let storage = match (width, signed) {
        (1, false) => CType::U8, (1, true) => CType::I8,
        (2, false) => CType::U16, (2, true) => CType::I16,
        (4, false) => CType::U32, (4, true) => CType::I32,
        (8, false) => return Ok(Some(slot)),
        (8, true) => CType::I64,
        _ => return Err(InterpreterError::InvalidOperand { message: "invalid raw scalar width".into() }),
    };
    Ok(crate::ffi::read_native_scalar(storage, &slot.bits().to_ne_bytes()[..usize::from(width)]))
}

/// Both sized stores can name a VM place. Resolve that place before the
/// native pointer path so neither a register handle nor a projection ticket
/// can be mistaken for the address of its payload.
fn store_managed_scalar(
    state: &mut InterpreterState,
    reference: Value,
    source: crate::instruction::Reg,
    width: u8,
) -> InterpreterResult<bool> {
    let value = state.get_reg(source);
    if state.heap.write_projected_scalar(reference, value, width)? {
        return Ok(true);
    }
    if reference.is_cbgr_regref() {
        if usize::from(width) != std::mem::size_of::<Value>() {
            return Err(InterpreterError::InvalidOperand {
                message: "scalar width does not match managed register storage".into(),
            });
        }
        let origin = crate::interpreter::autodiff_record::register_origin(state, source);
        super::cbgr::store_referent(state, reference, value, origin)?;
        return Ok(true);
    }
    super::cbgr_helpers::require_reference_write(state, reference)?;
    Ok(false)
}

/// MemExtended (0xBF) - Memory allocation operations.
///
/// Sub-opcodes:
/// - 0x00: Alloc - allocate heap memory
/// - 0x01: AllocZeroed - allocate zeroed heap memory
/// - 0x02: Dealloc - deallocate heap memory
/// - 0x03: Realloc - reallocate heap memory
/// - 0x04: Swap - swap two values in place
/// - 0x05: Replace - replace value and return old
/// - 0x06: NewByteList - allocate a `List<Byte>` with packed-byte
///   backing (1 byte/element, vs 8 for canonical `NewList`).
///   Closes red-team §4 runtime memory amplification: 10K connections
///   × 16-KiB read buffer drops from 1.28 GiB to 160 MiB.
///   Format: `[dst:reg, cap:reg]`.
pub(in super::super) fn handle_mem_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    dispatch_enveloped(state, mem_extended_body)
}

/// `MemExtended` sub-op arms. Invoked through
/// [`dispatch_enveloped`](super::envelope::dispatch_enveloped), which owns the
/// sub-op byte, the operand-length envelope and the pc reposition.
///
/// This family is the canonical instance of the defect the envelope exists to
/// kill, and the reason the authority is unconditional. Each arm reads the
/// register count of the **registry's** declared param shape (`AllocZeroed`
/// reads dst + size + align = 3), but a Verum-source forward declaration used
/// to bind a SUBSET of those params — `core/intrinsics/runtime/os.vr`'s
/// `__alloc_zeroed_raw(size: Int)` was annotated `@intrinsic("alloc_zeroed")`
/// with one argument while the registry declares two. Codegen then emits FEWER
/// operand bytes than the arm reads, the arm's `read_reg` overshoots into the
/// next instruction's opcode byte, and the pc stays misaligned for the rest of
/// the function: `GenerationalArena.new(N)` surfaced this as a "Null pointer
/// dereference" at a downstream `SetF` whose object register had become
/// garbage. That whole drift class is now pinned shut by
/// `declared_arities_match_the_registry` in
/// `tests/intrinsic_key_resolution_gate.rs` (CI-gated), and the `.vr`
/// declarations carry `align` for real — but the envelope stays
/// unconditional, because the gate guards the stdlib's declarations, not
/// every bytecode producer that will ever exist.
///
/// Arms may therefore read any number of bytes, in any order, and may `return`
/// early — the envelope re-establishes the instruction boundary afterwards, so
/// codegen drift can no longer leak past it.
/// The one layout rule for the whole `MemExtended` raw-memory family:
/// `size` is clamped to 1 (so `alloc(0)` returns a real, freeable
/// pointer) and `align` is used AS SENT. Alloc, dealloc and both
/// realloc legs must agree on this bit for bit — `dealloc`/`realloc`
/// with any layout other than the one the block was allocated with is
/// UB — so the rule lives once, here, instead of once per arm.
///
/// A zero or non-power-of-two `align` is refused loudly. The previous
/// shape — three arms hardcoding 8 while reading (and discarding) the
/// align register, one arm silently mapping 0 to 8 — was the
/// consumer-side twin of the producer-side arity drift documented on
/// [`mem_extended_body`]: a default that masks a caller that never set
/// the value. Every `.vr` caller now passes a real alignment, and the
/// arity gate pins that; a 0 arriving here again means a bytecode
/// producer defect, and the panic must name it, not paper over it.
fn raw_mem_layout(size: usize, align: usize, what: &str) -> InterpreterResult<std::alloc::Layout> {
    std::alloc::Layout::from_size_align(size.max(1), align).map_err(|_| InterpreterError::Panic {
        message: format!(
            "invalid {what} layout: size={size}, align={align} \
             (align must be a nonzero power of two — a 0 means the \
             bytecode producer never sent the align operand)"
        ),
    })
}

#[inline]
fn read_packed_array(
    state: &mut InterpreterState,
    layout: PackedArrayLayout,
) -> InterpreterResult<PackedArrayOperands> {
    read_operand(state, |bytes, cursor| layout.decode(bytes, cursor))
}

fn write_owned_record(state: &mut InterpreterState, unaligned: bool) -> InterpreterResult<DispatchResult> {
    if unaligned && state.module.header.version_minor < crate::format::UNALIGNED_RECORD_VERSION {
        return Err(InterpreterError::InvalidOperand {
            message: "unaligned record write requires VBC minor 142 or newer".into(),
        });
    }
    use super::super::super::heap::{Object, ObjectHeader, OBJECT_HEADER_SIZE};
    let address_reg = read_reg(state)?;
    let owner_reg = read_reg(state)?;
    let declared = read_type_ref(state)?;
    let invalid = |message: &str| InterpreterError::InvalidOperand { message: message.into() };
    let declaration = declared.base_type_id().and_then(|id| state.module.get_type(id))
        .filter(|decl| decl.kind == crate::types::TypeKind::Record && decl.fields.len() >= 2)
        .ok_or_else(|| invalid("ptr_write requires a declared multi-field record"))?;
    let size = declaration.fields.len().checked_mul(size_of::<Value>())
        .ok_or_else(|| invalid("ptr_write record extent overflow"))?;
    let value = state.get_reg(owner_reg);
    if !value.is_regular_ptr() || value.is_nil() || !state.heap.contains(value.as_ptr()) {
        return Err(invalid("ptr_write requires a live record owner"));
    }
    // SAFETY: membership in this heap establishes the complete source header.
    let object = unsafe { Object::from_raw(value.as_ptr::<ObjectHeader>()) }
        .ok_or_else(|| invalid("ptr_write requires a live record owner"))?;
    if !object.header().is_valid() || object.header().type_id != declaration.id
        || object.header().size as usize != size {
        return Err(invalid("ptr_write source differs from its declared record extent"));
    }
    let address = state.get_reg(address_reg);
    super::cbgr_helpers::require_reference_write(state, address)?;
    if address.is_projected_slot() || super::cbgr_helpers::is_cbgr_ref(&address) {
        return Err(invalid("ptr_write destination is a single Value slot"));
    }
    let destination = if address.is_thin_ref() {
        state.heap.thin_ref(address)?.ptr
    } else if address.is_fat_ref() {
        address.as_fat_ref().ptr()
    } else if address.is_regular_ptr() {
        address.as_ptr::<u8>()
    } else if let Some(raw) = address.try_as_i64() {
        raw as *mut u8
    } else {
        return Err(invalid("ptr_write requires a raw destination"));
    };
    if destination.is_null() { return Err(InterpreterError::NullPointer); }
    if !unaligned && !destination.cast::<Value>().is_aligned() {
        return Err(invalid("ptr_write destination is not aligned for record slots"));
    }
    if super::cbgr::bridge_extent_room(state, destination as usize).is_some_and(|room| room < size) {
        return Err(invalid("ptr_write destination is shorter than the record"));
    }
    let end = (destination as usize).checked_add(size)
        .ok_or_else(|| invalid("ptr_write destination extent overflow"))?;
    let source = object.as_ptr() as usize;
    if (destination as usize) < source + OBJECT_HEADER_SIZE + size && end > source {
        return Err(invalid("ptr_write destination overlaps the transferred object"));
    }
    let backing = state.heap.backing_view(destination);
    if backing.owner.is_some() && (destination != backing.data || backing.payload_size.is_none_or(|room| room < size)) {
        return Err(invalid("ptr_write destination does not cover the record in object storage"));
    }
    // SAFETY: both extents are disjoint. An untracked raw destination is the
    // caller's unsafe pointer contract. The record now lives in the destination,
    // so only its previous allocation is released, without running Drop glue.
    unsafe {
        std::ptr::copy_nonoverlapping(object.data_ptr(), destination, size);
        state.heap.free(object);
    }
    state.set_reg(owner_reg, Value::unit());
    state.heap.advance_epoch();
    Ok(DispatchResult::Continue)
}

/// A shared scalar cast retains the register handle carrying its permissions.
/// Resolve its exposed native cell for this instruction only. Neither the
/// register handle nor the VM's tagged Value storage is a volatile address.
fn volatile_scalar_address(
    state: &mut InterpreterState,
    reference: Value,
    width: u8,
    required: u16,
) -> InterpreterResult<*mut u8> {
    use super::cbgr_helpers::{live_register_slot, require_reference_capability};

    let invalid = |message: &str| InterpreterError::InvalidOperand { message: message.into() };
    let index = live_register_slot(state, reference)?;
    require_reference_capability(state, reference, required)?;
    let pointer = if let Some(index) = index {
        let (address, _, bytes) = state.registers.exposed_scalar(index)
            .ok_or_else(|| invalid("volatile access requires exposed scalar storage"))?;
        if width > bytes {
            return Err(invalid("volatile access exceeds the exposed scalar"));
        }
        address
    } else if reference.is_fat_ref() {
        reference.as_fat_ref().ptr()
    } else if reference.is_thin_ref() {
        reference.raw_thin_ref()?.ptr
    } else {
        value_as_addr(reference) as *mut u8
    };
    if pointer.is_null() {
        return Err(InterpreterError::NullPointer);
    }
    if !matches!(width, 1 | 2 | 4 | 8) || !(pointer as usize).is_multiple_of(usize::from(width)) {
        return Err(invalid("invalid volatile scalar width or alignment"));
    }
    Ok(pointer)
}

/// Validate both spans before the first observable access. Managed references
/// and boxed owner slots cannot substitute for raw scalar storage.
fn volatile_block(state: &mut InterpreterState, copy: bool) -> InterpreterResult<DispatchResult> {
    let invalid = |message: &str| InterpreterError::InvalidOperand { message: message.into() };
    if state.module.header.version_minor < crate::format::VOLATILE_BLOCK_VERSION {
        return Err(invalid("volatile block transfer requires VBC minor 143 or newer"));
    }
    let block = read_packed_array(state, PackedArrayLayout::Access)?;
    let [first, second, count] = block.regs.map(|r| state.get_reg(r));
    let count = count.try_as_i64().and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| invalid("invalid volatile block element count"))?;
    if count == 0 { return Ok(DispatchResult::Continue); }
    let width = usize::from(block.format);
    let bytes = count.checked_mul(width).filter(|n| *n <= isize::MAX as usize)
        .ok_or_else(|| invalid("volatile block size overflow"))?;
    let range = |value: Value| -> InterpreterResult<*mut u8> {
        if value.is_cbgr_ref() || super::cbgr_helpers::is_cbgr_ref(&value) {
            return Err(invalid("volatile block requires raw scalar storage"));
        }
        let start = value_as_addr(value);
        if start == 0 { return Err(InterpreterError::NullPointer); }
        if start % width != 0 { return Err(invalid("misaligned volatile block")); }
        start.checked_add(bytes).ok_or_else(|| invalid("volatile block address overflow"))?;
        let pointer = start as *mut u8;
        let backing = state.heap.backing_view(pointer);
        let bridge_room = super::cbgr::bridge_extent_room(state, start).or_else(|| {
            // The one-past address cannot begin a nonempty transfer.
            let (&base, &len) = state.cbgr_bridge_extents.range(..=start).next_back()?;
            (start - base == len).then_some(0)
        });
        if bridge_room.is_some_and(|room| room < bytes)
            || state.static_scalars.at_address(pointer).is_some_and(|cell| cell.native_layout().width() < bytes)
            || (backing.owner.is_some() && (pointer != backing.data
                || backing.payload_size.is_none_or(|room| room < bytes)))
        {
            return Err(invalid("volatile block exceeds live storage"));
        }
        Ok(pointer)
    };
    let destination = range(if copy { second } else { first })?;
    let source = if copy { Some(range(first)?) } else { None };
    let bits = if copy { 0 } else {
        second.try_as_i64().ok_or_else(|| invalid("volatile fill requires scalar bits"))?
    };
    let reverse = source.is_some_and(|src| src < destination
        && (destination as usize) - (src as usize) < bytes);
    macro_rules! transfer {
        ($word:ty) => {{
            for step in 0..count {
                let index = if reverse { count - 1 - step } else { step };
                // SAFETY: the checks establish aligned, nonwrapping ranges of
                // count words within known extents. External raw storage and
                // initialized source bytes are the unsafe caller's contract.
                unsafe {
                    let word = match source {
                        Some(src) => src.cast::<$word>().wrapping_add(index).read_volatile(),
                        None => bits as $word,
                    };
                    destination.cast::<$word>().wrapping_add(index).write_volatile(word);
                }
            }
        }};
    }
    match width {
        1 => transfer!(u8),
        2 => transfer!(u16),
        4 => transfer!(u32),
        8 => transfer!(u64),
        _ => return Err(invalid("invalid volatile block width")),
    }
    Ok(DispatchResult::Continue)
}

/// The allocation base owns the witness. A Shared payload is two slots past
/// that base, so neither an interior pointer nor a Heap operation can claim it.
fn source_owner_slot(
    state: &mut InterpreterState,
    sub_op: u8,
) -> InterpreterResult<DispatchResult> {
    use crate::instruction::MemSubOpcode as Op;
    use crate::interpreter::state::SourceHeapSlot;
    use crate::types::TypeRef;
    use crate::value::Capabilities;

    let invalid = |message: &str| InterpreterError::InvalidOperand {
        message: message.into(),
    };
    let op = Op::from_byte(sub_op).ok_or_else(|| invalid("unknown owning slot operation"))?;
    let shared = matches!(
        op,
        Op::SharedSlotInit | Op::SharedSlotTake | Op::SharedSlotDrop
    );
    if shared && state.module.header.version_minor < crate::format::SHARED_SLOT_VERSION {
        return Err(invalid("Shared slot operations require VBC 2.145"));
    }
    let owner = if shared { "Shared" } else { "Heap" };
    let dst = read_reg(state)?;
    let address_reg = read_reg(state)?;
    let pointer = state.get_reg(address_reg);
    let address = if pointer.is_regular_ptr() {
        pointer.as_ptr::<Value>() as usize
    } else if let Some(raw) = pointer.try_as_i64().and_then(|n| usize::try_from(n).ok()) {
        raw
    } else {
        return Err(invalid(&format!(
            "{owner} slot requires an allocation address"
        )));
    };
    let base = address as *mut Value;
    let offset = if shared {
        crate::shared_payload::VALUE_SLOT
    } else {
        0
    };
    let required = (offset + 1) * size_of::<Value>();
    let Some(&length) = state.cbgr_bridge_extents.get(&address).filter(|&&length| {
        address != 0
            && base.is_aligned()
            && length >= required
            && address.checked_add(length).is_some()
    }) else {
        return Err(invalid(&format!(
            "{owner} slot requires its complete live allocation"
        )));
    };
    if !matches!(op, Op::HeapSlotDrop | Op::SharedSlotDrop)
        && super::ffi_extended::cbgr_user_header_generation(state, address as i64)
            .is_some_and(|(generation, _)| generation == 0)
    {
        return Err(invalid(&format!(
            "{owner} slot requires an active allocation"
        )));
    }
    let source = if matches!(op, Op::HeapSlotInit | Op::SharedSlotInit) {
        Some(read_reg(state)?)
    } else {
        None
    };
    let element = read_type_ref(state)?;
    let element = state.resolve_generic_witness(&element)?;
    if element.is_generic() {
        return Err(invalid(&format!(
            "{owner} slot requires its allocating type argument"
        )));
    }
    let recorded = match (shared, state.source_heap_slots.get(&address)) {
        (false, Some(SourceHeapSlot::Heap(payload)))
        | (true, Some(SourceHeapSlot::Shared(payload))) => Some(payload),
        (_, None) => None,
        _ => {
            return Err(invalid(
                "Heap and Shared slots cannot exchange allocation identities",
            ));
        }
    };
    let entry = |payload| {
        if shared {
            SourceHeapSlot::Shared(payload)
        } else {
            SourceHeapSlot::Heap(payload)
        }
    };
    // SAFETY: exact base membership and length cover all slots through the payload.
    let slot = unsafe { base.add(offset) };
    let result = if let Some(source) = source {
        if matches!(element, TypeRef::Dynamic(_)) {
            return Err(invalid(&format!(
                "{owner} initialization requires its concrete allocating type"
            )));
        }
        if recorded.is_some_and(Option::is_some) {
            return Err(invalid(&format!(
                "{owner} slot already contains an initialized value"
            )));
        }
        if shared && recorded.is_some() {
            // Weak handles can keep a vacated allocation alive. Only allocation
            // retirement can make its address eligible for a fresh strong group.
            return Err(invalid(
                "a transferred Shared slot cannot be initialized again",
            ));
        }
        let value = state.get_reg(source);
        // SAFETY: the vacant allocation contains the complete aligned payload
        // and, for Shared, both preceding VM Value slots for UInt32 counts.
        unsafe {
            if shared {
                base.write(Value::from_i64(1));
                base.add(1).write(Value::from_i64(1));
            }
            slot.write(value);
        }
        state
            .source_heap_slots
            .insert(address, entry(Some(element)));
        Value::unit()
    } else {
        let allocated = match recorded {
            Some(Some(issued))
                if state
                    .module
                    .heap_element_matches(issued, &element)
                    .map_err(|error| invalid(&error.to_string()))? =>
            {
                issued
            }
            Some(Some(_)) => {
                return Err(invalid(&format!(
                    "{owner} payload type differs from the allocating constructor"
                )));
            }
            Some(None) => {
                return Err(invalid(&format!(
                    "{owner} slot has already transferred its value"
                )));
            }
            None if shared => {
                return Err(invalid(
                    "Shared slot requires an initialized allocating type",
                ));
            }
            None if op == Op::HeapSlotTryReleaseCallable => {
                return Err(invalid(
                    "conditional release requires an initialized Heap callback slot",
                ));
            }
            None if matches!(element, TypeRef::Dynamic(_)) => {
                return Err(invalid(
                    "Heap erasure requires an initialized allocating type",
                ));
            }
            // Concrete Heap projections can also address raw executor storage.
            None => &element,
        };
        match op {
            Op::HeapSlotTryReleaseCallable => {
                if !matches!(&element, TypeRef::Function { is_async: false, contexts, .. } if contexts.is_empty())
                {
                    return Err(invalid(
                        "conditional Heap callable release requires a synchronous function",
                    ));
                }
                // SAFETY: the aligned live slot and its allocating declaration were checked above.
                let callable = unsafe { slot.read() };
                state
                    .heap
                    .validate_callable_call(&state.module, callable, &element)?;
                let (_, captures) = super::super::synchronous_callable(state, callable)?;
                if captures == 0 {
                    let plan = crate::drop_plan::DropPlan::Callable { signature: element };
                    super::cbgr::validate_typed_drop(state, callable, &plan)?;
                    // SAFETY: this operation exclusively owns the initialized slot.
                    unsafe { slot.write(Value::nil()) };
                    state.source_heap_slots.insert(address, entry(None));
                    state.set_reg(dst, Value::from_bool(true));
                    return super::cbgr::execute_typed_drop_dispatch(state, callable, &plan);
                }
                Value::from_bool(false)
            }
            Op::HeapSlotDrop | Op::SharedSlotDrop => {
                let plan = crate::drop_plan::build(&state.module, allocated)
                    .map_err(|reason| invalid(&reason))?;
                // SAFETY: the live aligned slot and its allocating declaration were checked above.
                let payload = unsafe { slot.read() };
                super::cbgr::validate_typed_drop(state, payload, &plan)?;
                state.source_heap_slots.insert(address, entry(None));
                // SAFETY: publish vacancy before user Drop can re-enter this allocation.
                unsafe { slot.write(Value::nil()) };
                state.set_reg(dst, Value::unit());
                return super::cbgr::execute_typed_drop_dispatch(state, payload, &plan);
            }
            Op::HeapSlotTake | Op::SharedSlotTake => {
                state.source_heap_slots.insert(address, entry(None));
                // SAFETY: the owner transfers its initialized Value from this checked slot.
                unsafe { slot.replace(Value::nil()) }
            }
            Op::HeapSlotBorrow | Op::HeapSlotBorrowMut => {
                super::wrapper_runtime::borrow_live_heap_slot(
                    state,
                    address,
                    length,
                    Capabilities::FULL,
                    op == Op::HeapSlotBorrowMut,
                )?
            }
            _ => return Err(invalid("invalid owning slot operation")),
        }
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

/// A first-class intrinsic and a MemExtended instruction obey the same
/// width, capability, managed-slot encoding and unaligned access rules.
pub(super) fn raw_word_access(
    state: &mut InterpreterState,
    sub_op: u8,
    reference: Value,
    operand: Option<Value>,
) -> InterpreterResult<Value> {
    use super::system::{IntegerWordStorage, integer_cell};
    use crate::value::Capabilities;

    // Each pair encodes a load followed by its store. Width determines
    // the native extent and the logical conversion of a managed Int.
    let width = match sub_op {
        0x20 | 0x21 => 1,
        0x22 | 0x23 => 4,
        0x24 | 0x25 => 8,
        _ => return Err(InterpreterError::InvalidOperand {
            message: "invalid fixed-width integer operation".into(),
        }),
    };
    if sub_op & 1 == 0 {
        let (address, storage) = integer_cell(state, reference, width, Capabilities::READ)?;
        // SAFETY: integer_cell validated the managed place and read
        // grant. Native callers supply the requested readable bytes.
        let value = unsafe {
            match (storage, width) {
                (IntegerWordStorage::MachineWord, 1) => i64::from((address as *const u8).read()),
                (IntegerWordStorage::MachineWord, 4) => i64::from((address as *const i32).read_unaligned()),
                _ => {
                    let value = storage.decode((address as *const u64).read_unaligned())?;
                    match width {
                        1 => i64::from(value as u8),
                        4 => i64::from(value as i32),
                        _ => value,
                    }
                }
            }
        };
        Ok(Value::from_i64(value))
    } else {
        let operand = operand.ok_or_else(|| InterpreterError::InvalidOperand {
            message: "missing fixed-width store operand".into(),
        })?;
        let integer = operand.try_as_i64().ok_or(InterpreterError::TypeMismatch {
            expected: "integer", got: "non-integer value", operation: "integer word store",
        })?;
        let (address, storage) = integer_cell(state, reference, width, Capabilities::WRITE)?;
        // SAFETY: native stores touch exactly the requested bytes.
        // An authorized VM slot owns its whole tagged Value even when
        // the integer payload is narrowed to a byte or signed i32.
        unsafe {
            match (storage, width) {
                (IntegerWordStorage::MachineWord, 1) => (address as *mut u8).write(integer as u8),
                (IntegerWordStorage::MachineWord, 4) => (address as *mut i32).write_unaligned(integer as i32),
                _ => {
                    let bits = match width {
                        1 => Value::from_i64(i64::from(integer as u8)).bits(),
                        4 => Value::from_i64(i64::from(integer as i32)).bits(),
                        _ => storage.encode_operand(operand, integer),
                    };
                    (address as *mut u64).write_unaligned(bits);
                }
            }
        }
        Ok(Value::from_i64(0))
    }
}

fn mem_extended_body(
    state: &mut InterpreterState,
    sub_op: u8,
) -> InterpreterResult<DispatchResult> {
    match sub_op {
        0x2B => write_owned_record(state, false),
        0x2E => write_owned_record(state, true),
        0x08..=0x0A => super::list_storage::access(state, sub_op),
        0x0C..=0x0F | 0x50..=0x51 => super::deque_storage::access(state, sub_op),
        0x0B => super::list_storage::resize(state),
        0x52 => super::list_storage::empty_like(state),
        0x53 => super::deque_storage::resize(state),
        0x55 | 0x56 => volatile_block(state, sub_op == crate::instruction::MemSubOpcode::VolatileCopy.to_byte()),
        0x54 => {
            if state.module.header.version_minor < crate::format::X25519_SCALAR_MULT_VERSION {
                return Err(InterpreterError::InvalidOperand { message: "X25519 requires VBC 2.100".into() });
            }
            let (dst, words) = read_operand(state, crate::encoding::decode_x25519_operands)?;
            let octets = |input: &[crate::instruction::Reg]| -> InterpreterResult<[u8; 32]> {
                let mut out = [0; 32];
                for (bytes, word) in out.chunks_exact_mut(4).zip(input) {
                    let value = state.get_reg(*word).try_as_i64().ok_or(InterpreterError::TypeMismatch {
                        expected: "UInt32 word", got: "non-integer", operation: "X25519ScalarMult",
                    })? as u32;
                    bytes.copy_from_slice(&value.to_le_bytes());
                }
                Ok(out)
            };
            let (scalar, point) = words.split_at(8);
            let scalar = octets(scalar)?;
            let point = curve25519_dalek::montgomery::MontgomeryPoint(octets(point)?);
            let result = super::heap_helpers::alloc_byte_array(state, &point.mul_clamped(scalar).to_bytes())?;
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }
        0x28 => super::cbgr::handle_deref(state),
        0x26 | 0x27 | 0x29 | 0x2A | 0x2C | 0x2D | 0x57..=0x59 => {
            source_owner_slot(state, sub_op)
        }
        // Alloc: [dst, size, align]
        0x00 => {
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;

            let size = state.get_reg(size_reg).as_i64() as usize;
            let align = state.get_reg(align_reg).as_i64() as usize;

            let layout = raw_mem_layout(size, align, "allocation")?;
            let ptr = unsafe { std::alloc::alloc(layout) };
            if ptr.is_null() {
                return Err(InterpreterError::Panic {
                    message: "allocation failed".into(),
                });
            }

            state.set_reg(dst, Value::from_ptr(ptr as *mut ()));
            Ok(DispatchResult::Continue)
        }

        // AllocZeroed: [dst, size, align]
        0x01 => {
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;

            let size = state.get_reg(size_reg).as_i64() as usize;
            let align = state.get_reg(align_reg).as_i64() as usize;

            let layout = raw_mem_layout(size, align, "allocation")?;
            let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
            if ptr.is_null() {
                return Err(InterpreterError::Panic {
                    message: "allocation failed".into(),
                });
            }

            state.set_reg(dst, Value::from_ptr(ptr as *mut ()));
            Ok(DispatchResult::Continue)
        }

        // Dealloc: [ptr, size, align]
        //
        // No `size > 0` skip: the alloc arms clamp size to 1, so a
        // block allocated as `alloc(0)` occupies real memory under
        // layout (1, align) and MUST be freed under that same layout.
        // The old guard leaked exactly those blocks.
        0x02 => {
            let ptr_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;

            let ptr = value_as_addr(state.get_reg(ptr_reg)) as *mut u8;
            let size = state.get_reg(size_reg).as_i64() as usize;
            let align = state.get_reg(align_reg).as_i64() as usize;

            // LIST-DEALLOC-CANONICAL-1, the twin of the realloc guard
            // below: `free_buffer`'s `dealloc(self.ptr …)` reaches a
            // CANONICAL collection backing — a heap object the GC owns,
            // whose address the system allocator never returned. Freeing
            // it here is heap corruption (SIGABRT, measured on
            // `xs.resize(5, 0)`). Leave it to the GC, exactly as the
            // realloc arm leaves the OLD backing.
            if state.heap.backing_view(ptr).owner.is_some() {
                return Ok(DispatchResult::Continue);
            }

            if !ptr.is_null() {
                let layout = raw_mem_layout(size, align, "deallocation")?;
                unsafe { std::alloc::dealloc(ptr, layout) };
            }

            Ok(DispatchResult::Continue)
        }

        // Realloc: [dst, ptr, old_size, new_size, align]
        0x03 => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let old_size_reg = read_reg(state)?;
            let new_size_reg = read_reg(state)?;
            let align_reg = read_reg(state)?;

            let ptr = value_as_addr(state.get_reg(ptr_reg)) as *mut u8;
            let old_size = state.get_reg(old_size_reg).as_i64() as usize;
            let new_size = state.get_reg(new_size_reg).as_i64() as usize;
            let align = state.get_reg(align_reg).as_i64() as usize;

            // LIST-REALLOC-CANONICAL-1: when `ptr` is an interpreter-heap
            // object, the .vr `resize_buffer`'s realloc reached a CANONICAL
            // collection backing (a NewList/ListPush array with an
            // ObjectHeader + Value/byte slots), NOT a std::alloc buffer.
            // `List.new`/`with_capacity`/`push`/`get` are intercepted onto
            // `state.heap`, but `reserve`/`resize` run the .vr body which
            // funnels through this realloc. Using std::alloc here freed the
            // heap-object pointer via `std::alloc::dealloc` (an address the
            // system allocator never returned -> heap corruption -> SIGABRT at
            // drop) and copied from the header offset (data loss). Grow via
            // `state.heap` exactly like `handle_list_push`: allocate a new
            // backing, copy the data region at +OBJECT_HEADER_SIZE, and leave
            // the old backing for the GC (never std::alloc::dealloc it).
            // The caller may spell the backing either way — `self.ptr` is
            // the DATA address since T1492, and an intercept-built list
            // still carries the base — so resolve through the one
            // authority rather than testing a single spelling.
            let backing = state.heap.backing_view(ptr);
            if let Some(ptr) = backing.owner {
                let is_byte = {
                    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                    header.type_id == TypeId::BYTE_LIST
                };
                let elem_size = if is_byte {
                    1usize
                } else {
                    std::mem::size_of::<Value>()
                };
                let new_cap_slots = new_size.div_ceil(elem_size);
                let new_backing = if is_byte {
                    state.heap.alloc(TypeId::BYTE_LIST, new_cap_slots)?
                } else {
                    state.heap.alloc_array(TypeId::UNIT, new_cap_slots)?
                };
                state.record_allocation();
                let new_ptr = new_backing.as_ptr() as *mut u8;
                let copy_bytes = backing.copy_len(old_size, new_size);
                if copy_bytes > 0 {
                    let old_data = backing.data;
                    let new_data = unsafe { new_ptr.add(heap::OBJECT_HEADER_SIZE) };
                    unsafe {
                        std::ptr::copy_nonoverlapping(old_data, new_data, copy_bytes);
                    }
                }
                state.set_reg(dst, Value::from_ptr(new_ptr as *mut ()));
                // T0429 — this early return is safe BY CONSTRUCTION, and the
                // reason is structural, not local: the pc reposition lives in
                // `dispatch_enveloped`, our CALLER, so returning from this
                // function cannot bypass it. When the correction still lived at
                // the tail of this handler, this exact `return` skipped it and
                // re-opened the desync the handler was written to close. Any
                // future fast path may return freely for the same reason —
                // just never reintroduce a pc fixup here.
                return Ok(DispatchResult::Continue);
            }

            let new_layout = raw_mem_layout(new_size, align, "reallocation")?;
            let new_ptr = unsafe { std::alloc::alloc(new_layout) };
            if new_ptr.is_null() {
                return Err(InterpreterError::Panic {
                    message: "reallocation failed".into(),
                });
            }

            // Copy old data to new allocation (up to the smaller of old/new size)
            if !ptr.is_null() && old_size > 0 {
                let copy_size = old_size.min(new_size);
                unsafe { std::ptr::copy_nonoverlapping(ptr, new_ptr, copy_size) };
                // Zero the extra bytes if growing
                if new_size > old_size {
                    unsafe {
                        std::ptr::write_bytes(new_ptr.add(old_size), 0, new_size - old_size);
                    }
                }
                // Free old allocation — same rule as the alloc arms,
                // or the layouts disagree and the free is UB.
                let old_layout = raw_mem_layout(old_size, align, "reallocation")?;
                unsafe { std::alloc::dealloc(ptr, old_layout) };
            }

            state.set_reg(dst, Value::from_ptr(new_ptr as *mut ()));
            Ok(DispatchResult::Continue)
        }

        // Storage queries use the actual object carrier. A caller's generic
        // parameter can remain erased without inventing a type layout.
        0x07 => {
            let dst = read_reg(state)?;
            let list_reg = read_reg(state)?;
            let value = super::cbgr_helpers::resolve_receiver(state, state.get_reg(list_reg))?;
            if !value.is_regular_ptr() {
                return Err(InterpreterError::Panic {
                    message: "list_storage_stride requires a live List object".into(),
                });
            }
            let ptr = value.as_ptr::<heap::ObjectHeader>();
            if !state.heap.contains(ptr) {
                return Err(InterpreterError::Panic {
                    message: "list_storage_stride requires a live List object".into(),
                });
            }
            // SAFETY: exact membership in this interpreter's live heap was checked.
            let id = unsafe { (*ptr).type_id };
            let width = id.list_storage_stride().ok_or_else(|| InterpreterError::Panic {
                message: format!("unknown List storage type: {id:?}"),
            })?;
            state.set_reg(dst, Value::from_i64(width as i64));
            Ok(DispatchResult::Continue)
        }

        // Swap the two places named by &mut T, including mixed representations.
        0x04 => {
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            super::cbgr_helpers::swap_referents(state, state.get_reg(a_reg), state.get_reg(b_reg))?;
            Ok(DispatchResult::Continue)
        }

        // Replace exchanges a typed value at the same place used by *place.
        // Capture both inputs before writing dst, since registers may alias.
        0x05 => {
            let dst = read_reg(state)?;
            let dest_reg = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let place = state.get_reg(dest_reg);
            let value = state.get_reg(src_reg);
            let origin = crate::interpreter::autodiff_record::register_origin(state, src_reg);
            if place.is_nil() {
                return Err(InterpreterError::Panic {
                    message: "replace: null destination pointer".into(),
                });
            }
            super::cbgr::load_referent_into(state, dst, place, false)?;
            super::cbgr::store_referent(state, place, value, origin)
        }

        // NewByteList: [dst, cap] — allocate `List<Byte>` with packed
        // 1-byte-per-element backing (TypeId::BYTE_LIST).  Mirrors
        // `handle_new_list`'s 3-Value-header layout but tags both the
        // list and its backing with `BYTE_LIST` and sizes the backing
        // as `cap` raw bytes rather than `cap * sizeof(Value)`.
        // Closes red-team §4 runtime memory half.
        0x06 => {
            use crate::interpreter::heap::OBJECT_HEADER_SIZE;
            use crate::types::TypeId;

            let dst = read_reg(state)?;
            let cap_reg = read_reg(state)?;

            let cap_raw = state.get_reg(cap_reg).as_i64();
            let cap: usize = if cap_raw < 16 { 16 } else { cap_raw as usize };

            let backing = state.heap.alloc(TypeId::BYTE_LIST, cap)?;
            state.record_allocation();
            // Backing data is `cap` raw bytes — no per-element
            // initialisation needed (heap.alloc returns zeroed memory
            // for managed allocations; len = 0 means no slot is read).

            let list = state
                .heap
                .alloc(TypeId::BYTE_LIST, 3 * std::mem::size_of::<Value>())?;
            state.record_allocation();
            let data_ptr = unsafe {
                (list.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value
            };
            unsafe {
                *data_ptr = Value::from_i64(0);
                *data_ptr.add(1) = Value::from_i64(cap as i64);
                *data_ptr.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8);
            }
            state.set_reg(dst, Value::from_ptr(list.as_ptr() as *mut u8));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // T0852 Mem wave: pointer/deref leaves (0x10-0x1B), raw
        // fixed-width load/store (0x20-0x25), byte/typed arrays
        // (0x30-0x37), static-mut cells (0x40-0x41) — migrated here
        // from ffi_extended.rs (SystemSubOpcode squatters).  Byte
        // values per MemSubOpcode.
        // ================================================================
        0x10 => {
            // Read value through raw pointer
            // Format: dst:reg, ptr:reg, size:u8
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let size = read_u8(state)?;

            // Accept both Pointer-tagged and Int-tagged values as raw addresses
            let val = state.get_reg(ptr_reg);
            if let Some(value) = raw_managed_scalar(state, val, size, false)? {
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }
            // #54 IS-REGULAR-PTR sweep: a FatRef/ThinRef VALUE is a
            // MARKER — `as_ptr()` on it hands back the marker payload
            // (unmapped). Deref-raw on a reference deref's its REAL
            // address (`fr.ptr()` / `tr.ptr`), exactly the raw-pointer
            // semantics the opcode contract promises.
            let ptr: *mut u8 = if val.is_fat_ref() {
                val.as_fat_ref().ptr()
            } else if val.is_thin_ref() {
                val.raw_thin_ref()?.ptr
            } else if val.is_regular_ptr() {
                val.as_ptr()
            } else if val.is_int() {
                // A raw address fabricated as an Int and cast — the
                // documented minority case.
                val.as_i64() as *mut u8
            } else {
                // Anything else has no pointer reading. `as_i64()` on a
                // Bool or a variant decodes the NaN box's payload bits as
                // an address: `debug_assert!(self.is_int())` in a debug
                // build, a wild pointer in release. Null is the honest
                // answer, and every caller here already rejects null on
                // the next line.
                //
                // The correct shape was already in the tree —
                // `handlers/cbgr.rs:1718` guards with `is_int()` and
                // falls to `null_mut()`. Paired implementations are an
                // oracle: when one copy of a pattern is right, the
                // question is why the others differ.
                std::ptr::null_mut()
            };
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            // SAFETY: `ptr` was null-checked above. The caller of the
            // `DerefRaw` opcode is responsible for supplying a pointer that is
            // valid for reads of `size` bytes — this mirrors Rust's raw-pointer
            // semantics and matches the AOT lowering. `read_unaligned` handles
            // arbitrary alignment.
            //

            // Extension policy (root fix for Issue #2 — continuation from
            // `handle_get_index`): `DerefRaw` is emitted by typed-array
            // reads and by any intrinsic that lowers to a raw memory read.
            // Widths 1/2/4 are *zero-extended* into the i64 NaN-box slot so
            // that a `[UInt32; N]` (or `[UInt8; N]` / `[UInt16; N]`) element
            // whose high bit is set is preserved as an unsigned value.
            // Sign-extension via `as i32 as i64` corrupted the upper 32 bits
            // of every u32 with bit 31 set and was the root cause of the
            // CRC32 divergence against zlib. Callers that actually need
            // signed semantics for a raw read can truncate (`as i32` etc.)
            // at the use site — zero-extension is the invariant-preserving
            // default for unsigned raw I/O, which is the vastly common case.
            //
            // Width 8 is NOT the same question as widths 1/2/4, and
            // treating it as one was A177/T1479. Verum stores every
            // struct field as an 8-byte `Value` slot whatever the
            // field's declared type (`compute_field_offset`), so
            // `&self.value as *const Int` addresses the low byte of a
            // NaN box. The sub-word reads land on the box's PAYLOAD
            // bytes, which is why `AtomicU8`/`U16`/`U32` read a field
            // correctly; an 8-byte read takes the payload AND the tag
            // header, and handing those bits to `from_i64` answered
            // `0x7FF9…002A` = 9221401712017801258 where the field held
            // 42 — silently, since a large number looks like an answer.
            //
            // The WRITE side already decided this: `0x11` at width 8
            // stores `val_value.bits()` — the full box — "so … writes
            // survive round-trip through the raw-pointer storage". A
            // round trip needs both halves, and only the write had one.
            //
            // So at width 8 the eight bytes are read as bits and asked
            // whether they ARE a `Value`: `is_tagged()` is true exactly
            // for the canonical quiet-NaN window `0x7FF8…`–`0x7FFF…`
            // that every boxed Int, Bool, pointer and small string
            // occupies, and false for a genuine C `int64_t`, which
            // keeps the historical `from_i64` reading. A C value inside
            // that window would be misread, but the window is the top
            // 0.024 % of the positive range — and a `double` read
            // through this opcode was already nonsense at width 8, so
            // nothing that worked before stops working.
            //
            // Widths 1/2/4 are untouched: their whole purpose is to
            // reach past the tag to the payload bytes.
            if size == 8 {
                // SAFETY: same contract as the sized reads below —
                // `ptr` is non-null and the caller guarantees eight
                // readable bytes. `read_unaligned` handles alignment.
                let raw = unsafe { std::ptr::read_unaligned(ptr as *const u64) };
                if state.static_scalars.at_address(ptr).is_some() {
                    state.set_reg(dst, Value::from_i64(raw as i64));
                    return Ok(DispatchResult::Continue);
                }
                let boxed = Value::from_bits(raw);
                let out = if boxed.is_tagged() {
                    boxed
                } else {
                    Value::from_i64(raw as i64)
                };
                state.set_reg(dst, out);
                return Ok(DispatchResult::Continue);
            }
            let value = unsafe {
                match size {
                    1 => *ptr as i64,                                        // u8 → i64 (zero-extend)
                    2 => std::ptr::read_unaligned(ptr as *const u16) as i64, // u16 → i64
                    4 => std::ptr::read_unaligned(ptr as *const u32) as i64, // u32 → i64
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid deref size: {}", size),
                        });
                    }
                }
            };
            state.set_reg(dst, Value::from_i64(value));
            Ok(DispatchResult::Continue)
        }

        0x11 => {
            // Write value through raw pointer
            // Format: ptr:reg, value:reg, size:u8
            let ptr_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let size = read_u8(state)?;

            // ONE raw-address decode ladder — the same forms DerefRaw and
            // the volatile twins accept (fat/thin/regular-ptr AND the
            // int-tagged address a ptr_offset chain produces). The former
            // int-reject was asymmetric theater: the read side and both
            // volatile ops already accepted ints, raw writes are gated by
            // `unsafe` at the language level, and the reject broke every
            // ptr_write through pointer arithmetic (T0108).
            let val = state.get_reg(ptr_reg);
            if store_managed_scalar(state, val, value_reg, size)? {
                return Ok(DispatchResult::Continue);
            }
            let val_value = state.get_reg(value_reg);
            let ptr: *mut u8 = if val.is_fat_ref() {
                val.as_fat_ref().ptr()
            } else if val.is_thin_ref() {
                val.raw_thin_ref()?.ptr
            } else if val.is_regular_ptr() {
                val.as_ptr()
            } else if val.is_int() {
                // A raw address fabricated as an Int and cast — the
                // documented minority case.
                val.as_i64() as *mut u8
            } else {
                // Anything else has no pointer reading. `as_i64()` on a
                // Bool or a variant decodes the NaN box's payload bits as
                // an address: `debug_assert!(self.is_int())` in a debug
                // build, a wild pointer in release. Null is the honest
                // answer, and every caller here already rejects null on
                // the next line.
                //
                // The correct shape was already in the tree —
                // `handlers/cbgr.rs:1718` guards with `is_int()` and
                // falls to `null_mut()`. Paired implementations are an
                // oracle: when one copy of a pattern is right, the
                // question is why the others differ.
                std::ptr::null_mut()
            };
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            // Extract the raw bits of the Value to write — for sub-word
            // sizes we want the inline-int payload (low bits), but for
            // an 8-byte write we want the FULL 64-bit Value bit-pattern
            // including any NaN-box tag header so that Pointer-tagged
            // values (e.g. heap-allocated Variant Some(v) writes via
            // `*ptr = Some(value)` in user code) round-trip correctly.
            //

            // The previous impl always called `.as_i64()`, which debug-
            // asserts the value is Int-tagged and therefore panicked
            // with "Expected int, got Some(0)" for any pointer-tagged
            // write — discovered while validating task #40.
            // SAFETY: `ptr` was null-checked above AND rejected if it was not a
            // pointer-tagged Value (guards against arbitrary integer-to-pointer
            // writes). The caller is responsible for ensuring the target is
            // writable for `size` bytes per the FFI contract. `write_unaligned`
            // handles arbitrary alignment.
            if let Some(cell) = state.static_scalars.at_address(ptr) {
                write_source_static(cell, size, val_value)?;
                return Ok(DispatchResult::Continue);
            }
            unsafe {
                match size {
                    1 | 2 | 4 => {
                        // Sub-word writes use the inline-int payload.
                        // For sub-word atomic stores on Verum struct
                        // fields the payload's low bytes ARE the user-
                        // visible value; this matches handle_atomic_store.
                        let value = if val_value.is_int() {
                            val_value.as_i64()
                        } else {
                            // Pointer-tagged Value at sub-word size is
                            // an unusual case (typically the user is
                            // writing a NaN-boxed pointer to a non-aligned
                            // slot) — fall back to the raw bits.
                            val_value.bits() as i64
                        };
                        match size {
                            1 => *ptr = value as u8,
                            2 => std::ptr::write_unaligned(ptr as *mut i16, value as i16),
                            4 => std::ptr::write_unaligned(ptr as *mut i32, value as i32),
                            _ => unreachable!(),
                        }
                    }
                    8 => {
                        // Write the FULL 8-byte Value bit-pattern so
                        // Pointer-tagged writes (heap variant Some(v),
                        // boxed integers, ThinRef indices, etc.) survive
                        // round-trip through the raw-pointer storage.
                        std::ptr::write_unaligned(ptr as *mut u64, val_value.bits());
                    }
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid deref size: {}", size),
                        });
                    }
                }
            }
            Ok(DispatchResult::Continue)
        }

        0x12 => {
            // Read pointer through raw pointer (for pointer-to-pointer)
            // Format: dst:reg, ptr:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;

            let slot = state.get_reg(ptr_reg);
            // A Tier 2 place can still be a live register or projection.
            // Keep its permissions and read the entire managed Value.
            let width = std::mem::size_of::<Value>() as u8;
            if let Some(value) = raw_managed_scalar(state, slot, width, false)? {
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }
            // PtrAddT/PtrSubT carry exposed addresses as integers. Use
            // the same two raw carriers as scalar loads, never tag bits.
            let ptr_val = if slot.is_int() {
                Value::from_exposed_address(slot.as_i128_raw())
                    .ok_or_else(|| InterpreterError::InvalidOperand {
                        message: "DerefRawPtr slot address exceeds the VM pointer representation".into(),
                    })?
            } else {
                slot
            };
            if ptr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !ptr_val.is_regular_ptr() {
                return Err(InterpreterError::TypeMismatch {
                    expected: "raw pointer",
                    got: "non-pointer",
                    operation: "DerefRawPtr",
                });
            }
            let ptr = ptr_val.as_ptr::<*mut u8>();
            if !ptr.is_aligned() {
                return Err(InterpreterError::InvalidOperand {
                    message: "DerefRawPtr requires an aligned pointer slot".into(),
                });
            }
            let size = std::mem::size_of::<*mut u8>();
            if super::cbgr::bridge_extent_room(state, ptr as usize).is_some_and(|room| room < size) {
                return Err(InterpreterError::InvalidOperand {
                    message: "DerefRawPtr exceeds its backing storage".into(),
                });
            }
            // SAFETY: the caller supplies one live pointer slot under
            // the raw read contract. Null and alignment were checked above.
            let value_ptr = unsafe { ptr.read() };
            let value = Value::from_exposed_address(value_ptr as u128)
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "DerefRawPtr address exceeds the VM pointer representation".into(),
                })?;
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }

        0x13 => {
            // Pointer arithmetic: add offset
            // Format: dst:reg, ptr:reg, offset:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let offset_reg = read_reg(state)?;

            let addr = value_as_addr(state.get_reg(ptr_reg));
            let offset = state.get_reg(offset_reg).as_i64();

            // Element-scaled: ptr_offset/ptr_add index by ELEMENT, not byte.
            // Every List/slice backing slot is an 8-byte NaN-boxed Value, so
            // scale the element count to a byte offset (matches the AOT i64 GEP
            // and the registry contract "ptr + count * 8"). A raw byte add here
            // under-advanced by 8x — ptr_offset(p, 1) read mid-slot garbage.
            let byte_offset = offset.checked_mul(8).ok_or(InterpreterError::IntegerOverflow {
                operation: "PtrAdd",
            })?;

            // SECURITY: `ptr.add(offset)` uses wrapping arithmetic on the raw
            // address, which can wrap around the address space when `offset`
            // is attacker-controlled, producing an arbitrary pointer. Use
            // checked arithmetic on the address bits and fail on overflow.
            let new_addr = if byte_offset >= 0 {
                addr.checked_add(byte_offset as usize)
            } else {
                // negative; subtract its absolute value from addr
                let abs = (byte_offset as i128).unsigned_abs() as usize;
                addr.checked_sub(abs)
            };
            let new_addr = new_addr.ok_or(InterpreterError::IntegerOverflow {
                operation: "PtrAdd",
            })?;
            // Int-tagged address — same rationale as the as_ptr intercept:
            // a pointer-tagged interior address becomes a droppable-looking
            // heap object and DropRef chases element bytes as a header.
            state.set_reg(dst, Value::from_i64(new_addr as i64));
            Ok(DispatchResult::Continue)
        }

        0x14 => {
            // Pointer arithmetic: subtract offset
            // Format: dst:reg, ptr:reg, offset:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let offset_reg = read_reg(state)?;

            let addr = value_as_addr(state.get_reg(ptr_reg));
            let offset = state.get_reg(offset_reg).as_i64();

            // Element-scaled (see PtrAdd): scale the element count to a byte
            // offset over 8-byte NaN-boxed slots.
            let byte_offset = offset.checked_mul(8).ok_or(InterpreterError::IntegerOverflow {
                operation: "PtrSub",
            })?;

            // SECURITY: raw pointer `.sub`/`.add` wrap around the address
            // space with an attacker-controlled offset. Perform checked
            // arithmetic on the integer address and fail on overflow.
            let new_addr = if byte_offset >= 0 {
                addr.checked_sub(byte_offset as usize)
            } else {
                let abs = (byte_offset as i128).unsigned_abs() as usize;
                addr.checked_add(abs)
            };
            let new_addr = new_addr.ok_or(InterpreterError::IntegerOverflow {
                operation: "PtrSub",
            })?;
            // Int-tagged address — same rationale as the as_ptr intercept:
            // a pointer-tagged interior address becomes a droppable-looking
            // heap object and DropRef chases element bytes as a header.
            state.set_reg(dst, Value::from_i64(new_addr as i64));
            Ok(DispatchResult::Continue)
        }

        0x15 => {
            // Pointer difference: compute distance in bytes
            // Format: dst:reg, ptr1:reg, ptr2:reg
            let dst = read_reg(state)?;
            let ptr1_reg = read_reg(state)?;
            let ptr2_reg = read_reg(state)?;

            let ptr1 = value_as_addr(state.get_reg(ptr1_reg));
            let ptr2 = value_as_addr(state.get_reg(ptr2_reg));

            let diff = (ptr1 as isize) - (ptr2 as isize);
            state.set_reg(dst, Value::from_i64(diff as i64));
            Ok(DispatchResult::Continue)
        }

        0x16 => {
            // Check if pointer is null
            // Format: dst:reg, ptr:reg
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;

            let pointer = state.get_reg(ptr_reg);
            let is_null = if pointer.is_nil() {
                true
            } else if pointer.is_int() {
                pointer.as_i128_raw() == 0
            } else if pointer.is_regular_ptr()
                || super::cbgr_helpers::live_register_slot(state, pointer)?.is_some()
            {
                // A live borrow names a slot, independent of its contents.
                false
            } else if let Some(address) = state.heap.projection_address(pointer)? {
                address == 0
            } else if pointer.is_thin_ref() {
                state.heap.thin_ref(pointer)?.ptr.is_null()
            } else if pointer.is_fat_ref() {
                pointer.as_fat_ref().ptr().is_null()
            } else {
                return Err(InterpreterError::TypeMismatch {
                    expected: "raw pointer",
                    got: "non-pointer",
                    operation: "PtrIsNull",
                });
            };
            state.set_reg(dst, Value::from_bool(is_null));
            Ok(DispatchResult::Continue)
        }

        0x17 => {
            // Sign-extending sibling of `DerefRaw`. Format and layout
            // identical (`dst:reg, ptr:reg, size:u8`) — only the
            // extension policy differs: we read `size` bytes through
            // the pointer and **sign-extend** the result to i64.
            //

            // This is the load-bearing read for typed signed C
            // primitives at FFI boundaries — `int8_t` / `int16_t` /
            // `int32_t` slots whose high bit can flip the sign of the
            // i64 representation. errno is the canonical user (a
            // positive errno fits either policy, but the engine should
            // not depend on errno staying non-negative — kernel APIs
            // that return signed i32 results in pointer-deref form
            // need this sign-fidelity).
            //

            // See `DerefRaw`'s comment block above for the historical
            // CRC32 zero-extension rationale that motivated keeping the
            // two opcodes separate.
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let size = read_u8(state)?;

            let val = state.get_reg(ptr_reg);
            if let Some(value) = raw_managed_scalar(state, val, size, true)? {
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }
            // #54 IS-REGULAR-PTR sweep: a FatRef/ThinRef VALUE is a
            // MARKER — `as_ptr()` on it hands back the marker payload
            // (unmapped). Deref-raw on a reference deref's its REAL
            // address (`fr.ptr()` / `tr.ptr`), exactly the raw-pointer
            // semantics the opcode contract promises.
            let ptr: *mut u8 = if val.is_fat_ref() {
                val.as_fat_ref().ptr()
            } else if val.is_thin_ref() {
                val.raw_thin_ref()?.ptr
            } else if val.is_regular_ptr() {
                val.as_ptr()
            } else if val.is_int() {
                // A raw address fabricated as an Int and cast — the
                // documented minority case.
                val.as_i64() as *mut u8
            } else {
                // Anything else has no pointer reading. `as_i64()` on a
                // Bool or a variant decodes the NaN box's payload bits as
                // an address: `debug_assert!(self.is_int())` in a debug
                // build, a wild pointer in release. Null is the honest
                // answer, and every caller here already rejects null on
                // the next line.
                //
                // The correct shape was already in the tree —
                // `handlers/cbgr.rs:1718` guards with `is_int()` and
                // falls to `null_mut()`. Paired implementations are an
                // oracle: when one copy of a pattern is right, the
                // question is why the others differ.
                std::ptr::null_mut()
            };
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            // SAFETY: `ptr` was null-checked above. The caller is
            // responsible for the pointer being valid for reads of
            // `size` bytes per the FFI contract. `read_unaligned`
            // handles arbitrary alignment.
            let value = unsafe {
                match size {
                    1 => *(ptr as *const i8) as i64, // i8 → i64 (sign-extend)
                    2 => std::ptr::read_unaligned(ptr as *const i16) as i64, // i16 → i64 (sign-extend)
                    4 => std::ptr::read_unaligned(ptr as *const i32) as i64, // i32 → i64 (sign-extend)
                    8 => std::ptr::read_unaligned(ptr as *const i64), // 8 bytes fill the slot
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid signed deref size: {}", size),
                        });
                    }
                }
            };
            state.set_reg(dst, Value::from_i64(value));
            Ok(DispatchResult::Continue)
        }

        0x18 => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let size = read_u8(state)?;
            let val = state.get_reg(ptr_reg);
            let ptr = volatile_scalar_address(state, val, size, crate::value::Capabilities::READ)?;
            // SAFETY: the cell is live, aligned and authorized for this access.
            // External callers supply native storage valid for the requested reads.
            let value = unsafe {
                match size {
                    1 => std::ptr::read_volatile(ptr) as i64,
                    2 => std::ptr::read_volatile(ptr as *const u16) as i64,
                    4 => std::ptr::read_volatile(ptr as *const u32) as i64,
                    8 => std::ptr::read_volatile(ptr as *const i64),
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid volatile read size: {}", size),
                        });
                    }
                }
            };
            state.set_reg(dst, Value::from_i64(value));
            Ok(DispatchResult::Continue)
        }

        0x19 => {
            let ptr_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let size = read_u8(state)?;
            let val = state.get_reg(ptr_reg);
            let ptr = volatile_scalar_address(state, val, size, crate::value::Capabilities::WRITE)?;
            let v = raw_store_word(state.get_reg(value_reg));
            // SAFETY: null-checked; caller supplies a pointer valid for
            // `size`-byte writes (raw-pointer contract, mirrors DerefMutRaw).
            unsafe {
                match size {
                    1 => std::ptr::write_volatile(ptr, v as u8),
                    2 => std::ptr::write_volatile(ptr as *mut u16, v as u16),
                    4 => std::ptr::write_volatile(ptr as *mut u32, v as u32),
                    8 => std::ptr::write_volatile(ptr as *mut i64, v),
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid volatile write size: {}", size),
                        });
                    }
                }
            }
            Ok(DispatchResult::Continue)
        }

        0x1A => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let size = read_u8(state)?;
            // **FLAT-RECORD-RW-1 (T1160)** — a width other than 1/2/4/8
            // is a MULTI-FIELD RECORD read, and the emission that
            // produced it (`try_compile_flat_record_rw`) appended the
            // type id so the payload can be rebuilt into an object.
            // Reading the extra operand is gated on the width, so every
            // existing 8-byte instruction — including all baked stdlib
            // bytecode — decodes exactly as before.
            let record_type_id: Option<crate::types::TypeId> =
                if matches!(size, 1 | 2 | 4 | 8) {
                    None
                } else {
                    Some(crate::types::TypeId(read_u32(state)?))
                };
            let val = state.get_reg(ptr_reg);
            if let Some(value) = raw_managed_scalar(state, val, size, false)? {
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }
            let ptr: *mut u8 = if val.is_fat_ref() {
                val.as_fat_ref().ptr()
            } else if val.is_thin_ref() {
                val.raw_thin_ref()?.ptr
            } else if val.is_regular_ptr() {
                val.as_ptr()
            } else if val.is_int() {
                // A raw address fabricated as an Int and cast — the
                // documented minority case.
                val.as_i64() as *mut u8
            } else {
                // Anything else has no pointer reading. `as_i64()` on a
                // Bool or a variant decodes the NaN box's payload bits as
                // an address: `debug_assert!(self.is_int())` in a debug
                // build, a wild pointer in release. Null is the honest
                // answer, and every caller here already rejects null on
                // the next line.
                //
                // The correct shape was already in the tree —
                // `handlers/cbgr.rs:1718` guards with `is_int()` and
                // falls to `null_mut()`. Paired implementations are an
                // oracle: when one copy of a pattern is right, the
                // question is why the others differ.
                std::ptr::null_mut()
            };
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }
            // SAFETY: the cell is live, aligned and authorized for this access.
            // External callers supply native storage valid for the requested reads.
            // A record read rebuilds the object from the flat payload the
            // store side laid down — the twin the tree was missing
            // (T1160). Bounded by the extent's room, exactly like
            // `bridge_flat_store`.
            if let Some(tid) = record_type_id {
                let room = super::cbgr::bridge_extent_room(state, ptr as usize)
                    .unwrap_or(size as usize);
                let v = super::cbgr::bridge_flat_load(
                    state,
                    ptr as *const u8,
                    room,
                    size as usize,
                    tid,
                    "ptr_read",
                )?;
                state.set_reg(dst, v);
                return Ok(DispatchResult::Continue);
            }
            // EIGHT BYTES ARE ASKED WHETHER THEY ARE A `Value` (T1474).
            //
            // `ptr_read(&p.a)` on `type Pair is { a: Int, b: Int }`
            // answered 9221401712017801257, which is 0x7ff9000000000029 —
            // the NaN box around 41, handed back as an integer. The slot a
            // field pointer names holds a boxed `Value`; an FFI cell holds
            // a machine integer; and the eight bytes alone cannot say which
            // without being asked.
            //
            // THE RULE IS NOT NEW AND THE DISCRIMINATOR IS NOT INVENTED
            // HERE: the sibling read at sub-op 0x10 in this same file
            // already does exactly this, and its comment states why —
            // `is_tagged()` is true precisely for the canonical quiet-NaN
            // window 0x7FF8…–0x7FFF… that every boxed Int, Bool, pointer
            // and small string occupies, and false for a genuine C
            // `int64_t`, which keeps the historical `from_i64` reading.
            // This handler was the copy that had never been told, which is
            // the failure mode the note beside it names outright: paired
            // implementations are an oracle, so when one copy of a pattern
            // is right, the question is why the others differ.
            //
            // Widths 1/2/4 are untouched: their whole purpose is to reach
            // past the tag to the payload bytes.
            if size == 8 {
                // SAFETY: null-checked above; the caller guarantees eight
                // readable bytes. `read_unaligned` handles alignment.
                let raw = unsafe { std::ptr::read_unaligned(ptr as *const u64) };
                if state.static_scalars.at_address(ptr).is_some() {
                    state.set_reg(dst, Value::from_i64(raw as i64));
                    return Ok(DispatchResult::Continue);
                }
                let boxed = Value::from_bits(raw);
                let out = if boxed.is_tagged() {
                    boxed
                } else {
                    Value::from_i64(raw as i64)
                };
                state.set_reg(dst, out);
                return Ok(DispatchResult::Continue);
            }
            let value = unsafe {
                match size {
                    1 => *ptr as i64,
                    2 => std::ptr::read_unaligned(ptr as *const u16) as i64,
                    4 => std::ptr::read_unaligned(ptr as *const u32) as i64,
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid ptr_read size: {}", size),
                        });
                    }
                }
            };
            state.set_reg(dst, Value::from_i64(value));
            Ok(DispatchResult::Continue)
        }
        0x1B => {
            let ptr_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let size = read_u8(state)?;
            // Symmetric with 0x1A (T1160): a non-1/2/4/8 width means the
            // emission appended a type id. The write side does not need
            // it — `bridge_flat_store` takes the shape from the VALUE's
            // own header — but the operand must be CONSUMED or every
            // instruction after this one decodes at the wrong offset.
            if !matches!(size, 1 | 2 | 4 | 8) {
                let _record_type_id = read_u32(state)?;
            }
            let val = state.get_reg(ptr_reg);
            if store_managed_scalar(state, val, value_reg, size)? {
                return Ok(DispatchResult::Continue);
            }
            let ptr: *mut u8 = if val.is_fat_ref() {
                val.as_fat_ref().ptr()
            } else if val.is_thin_ref() {
                val.raw_thin_ref()?.ptr
            } else if val.is_regular_ptr() {
                val.as_ptr()
            } else if val.is_int() {
                // A raw address fabricated as an Int and cast — the
                // documented minority case.
                val.as_i64() as *mut u8
            } else {
                // Anything else has no pointer reading. `as_i64()` on a
                // Bool or a variant decodes the NaN box's payload bits as
                // an address: `debug_assert!(self.is_int())` in a debug
                // build, a wild pointer in release. Null is the honest
                // answer, and every caller here already rejects null on
                // the next line.
                //
                // The correct shape was already in the tree —
                // `handlers/cbgr.rs:1718` guards with `is_int()` and
                // falls to `null_mut()`. Paired implementations are an
                // oracle: when one copy of a pattern is right, the
                // question is why the others differ.
                std::ptr::null_mut()
            };
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }
            let v = state.get_reg(value_reg);
            if let Some(cell) = state.static_scalars.at_address(ptr) {
                if state.call_stack.current().is_some_and(|frame|
                    state.static_scalars.is_legacy_mirror(frame.function, state.pc())) {
                    return Ok(DispatchResult::Continue);
                }
                write_source_static(cell, size, v)?;
                return Ok(DispatchResult::Continue);
            }
            // **T0705 — a RECORD into a BRIDGE block goes in FLAT.**
            // The machine form of a heap value is its POINTER, and
            // storing that is right for a cell that holds a reference.
            // A bridge allocation is not such a cell: `cbgr_alloc(T.size)`
            // + `ptr_write(p, record)` asks for the record's BYTES, and
            // that is what `memcpy` / `load_byte` / AOT code and the
            // read side (`(*p).field` -> StructFieldAddr) all expect.
            // Storing the pointer left the block holding one word that
            // the flat read walks straight past — `Shared.new` builds
            // exactly this way, which is why every baked `Shared` read
            // garbage.
            //
            // Gate: the destination must lie in a live bridge extent
            // (provenance, not the tag) AND the block must have room for
            // the WHOLE value — a block sized for a reference keeps the
            // pointer write.
            if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TracePtrwrite) {
                let room = super::cbgr::bridge_extent_room(state, ptr as usize);
                let hsize = if v.is_regular_ptr() && !v.is_nil() {
                    unsafe {
                        super::super::super::heap::ObjectHeader::try_from_ptr(v.as_ptr::<u8>())
                    }
                    .map(|h| h.size)
                } else {
                    None
                };
                eprintln!(
                    "[ptrwrite] raw={:#x} raw_tag={:?} dst={:p} size_op={} val_tag={:?} regular_ptr={} room={:?} \
                     hdr_size={:?}",
                    val.to_bits(),
                    val.tag(),
                    ptr,
                    size,
                    v.tag(),
                    v.is_regular_ptr(),
                    room,
                    hsize
                );
            }
            if v.is_regular_ptr()
                && !v.is_nil()
                && let Some(room) = super::cbgr::bridge_extent_room(state, ptr as usize)
                && let Some(header) =
                    (unsafe { super::super::super::heap::ObjectHeader::try_from_ptr(v.as_ptr::<u8>()) })
                && room >= header.size as usize
            {
                return super::cbgr::bridge_flat_store(state, ptr, room, v, "ptr_write");
            }
            // A SLOT THAT HOLDS A BOX TAKES A BOX BACK (T1474).
            //
            // The read side one arm up now answers a boxed `Value` when the
            // eight bytes are tagged. A write that laid down the machine
            // payload into that same slot would break the round trip the
            // other way: `ptr_write(&mut p.a, 7)` stored a bare 7 where a
            // boxed Int was owed, and the next ordinary read of `p.a`
            // rendered those bits as a denormal float.
            //
            // The target decides, not the value: read what the slot holds
            // now and match it. A record field or List element holds a box
            // and gets `bits()`; an FFI cell (`*mut Int`, a bridge
            // allocation, a `static mut`) holds a machine integer, is not
            // tagged, and keeps the payload form below unchanged — which is
            // what every existing caller of this opcode depends on.
            if size == 8 {
                // SAFETY: null-checked above; eight readable bytes by the
                // same contract the write below relies on.
                let existing = Value::from_bits(unsafe {
                    std::ptr::read_unaligned(ptr as *const u64)
                });
                if existing.is_tagged() {
                    // SAFETY: as above, and the slot is writable — this is
                    // the store the machine-payload path would have made.
                    unsafe { std::ptr::write_unaligned(ptr as *mut u64, v.bits()) };
                    return Ok(DispatchResult::Continue);
                }
            }
            let payload = raw_store_word(v);
            // SAFETY: null-checked; caller supplies a pointer valid for
            // `size`-byte writes (raw-pointer contract).
                        if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceStaticmut) {
                eprintln!("[staticmut-trace] 0x6C write ptr={:p} payload={} size={}", ptr, payload, size);
            }
unsafe {
                match size {
                    1 => *ptr = payload as u8,
                    2 => std::ptr::write_unaligned(ptr as *mut u16, payload as u16),
                    4 => std::ptr::write_unaligned(ptr as *mut u32, payload as u32),
                    8 => std::ptr::write_unaligned(ptr as *mut i64, payload),
                    _ => {
                        return Err(InterpreterError::InvalidOperand {
                            message: format!("invalid ptr_write size: {}", size),
                        });
                    }
                }
            }
            Ok(DispatchResult::Continue)
        }

        0x1C | 0x1D => {
            // PtrAddT / PtrSubT — width-aware pointer arithmetic
            // (T0108 byte-stride law): `ptr ± count × width`.
            // Format: dst, ptr, count, width:imm-u8.
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let count_reg = read_reg(state)?;
            let width = read_u8(state)? as i64;
            let ptr = state.get_reg(ptr_reg).as_integer_compatible();
            let count = state.get_reg(count_reg).as_integer_compatible();
            let delta = count.wrapping_mul(width);
            let out = if sub_op == 0x1C {
                ptr.wrapping_add(delta)
            } else {
                ptr.wrapping_sub(delta)
            };
            state.set_reg(dst, Value::from_i64(out));
            Ok(DispatchResult::Continue)
        }

        0x1F => {
            use crate::module::CType;
            use crate::value::Capabilities;

            let dst = read_reg(state)?;
            let src = read_reg(state)?;
            let scalar = TypeId(u32::from(read_u8(state)?));
            let (kind, width) = CType::narrow_scalar(scalar).ok_or_else(|| InterpreterError::InvalidOperand {
                message: "invalid scalar reference type".into(),
            })?;
            let reference = state.get_reg(src);
            if let Some(value) = state.heap.read_projected_scalar_reference(reference, kind, width)? {
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }
            if let Some(value) = scalar_register_slot(state, reference)? {
                state.set_reg(dst, value);
                return Ok(DispatchResult::Continue);
            }
            let (address, permissions) = if reference.is_thin_ref() {
                let thin = state.heap.thin_ref(reference)?;
                (thin.ptr, Some(thin.capabilities()))
            } else if reference.is_fat_ref() {
                let fat = reference.as_fat_ref();
                if fat.len() == 0 { return Err(InterpreterError::NullPointer); }
                (fat.ptr(), Some(fat.capabilities()))
            } else if reference.is_regular_ptr() {
                (reference.as_ptr::<u8>(), None)
            } else {
                return Err(InterpreterError::InvalidOperand { message: "expected a scalar reference".into() });
            };
            if let Some(permissions) = permissions && !permissions.has(Capabilities::READ) {
                return Err(InterpreterError::CapabilityDenied {
                    required: u64::from(Capabilities::READ), actual: u64::from(permissions.0),
                });
            }
            if address.is_null() { return Err(InterpreterError::NullPointer); }
            // Managed projected fields are complete VM values, including their tags.
            // A foreign pointer names native storage and has no register/slot identity.
            let managed_slot = (reference.is_fat_ref() && reference.as_fat_ref().len() == 1 && reference.as_fat_ref().reserved == 0)
                || (state.cbgr_mutable_ptrs.contains(&(address as usize))
                    && super::cbgr::bridge_extent_room(state, address as usize).is_none());
            let value = if managed_slot {
                // The producer validated a complete, initialized Value slot.
                unsafe { std::ptr::read_unaligned(address.cast::<Value>()) }
            } else {
                // A foreign reference's declaration guarantees exactly these bytes.
                let bytes = unsafe { std::slice::from_raw_parts(address, usize::from(width)) };
                let native = crate::ffi::read_native_scalar(kind, bytes)
                    .ok_or_else(|| InterpreterError::InvalidOperand { message: "invalid scalar reference size".into() })?;
                if scalar == TypeId::CHAR {
                    Value::from_char(char::from_u32(native.as_i64() as u32)
                        .ok_or_else(|| InterpreterError::InvalidOperand { message: "foreign Char is not a Unicode scalar".into() })?)
                } else { native }
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }

        0x1E => {
            // DerefValue — load the `Value` a raw address NAMES (T1492).
            // Format: dst:reg, addr:reg.
            //
            // The address came from a pointer the LANGUAGE handed out —
            // `list.ptr.offset(i)`, `&self.field as *const T` — so the
            // eight bytes at it are a `Value` slot, not an FFI integer.
            // `DerefRaw` at width 8 answers the other question and
            // decides by inspecting the bits (`is_tagged()`); a `Float`
            // element is a raw IEEE double with no tag and comes back
            // through it as an integer holding the double's bit
            // pattern. Here the eight bytes are taken VERBATIM.
            //
            // NO EXCEPTIONS, and the sibling authority is why. Every
            // pointer-tagged arm of `handle_deref` reads its target the
            // same way — the CBGR-allocation arm, the variant-field-
            // pointer arm, and the BRIDGE arm, whose comment states the
            // rule outright: "an address inside a live bridge block
            // names a `Value` slot, so `*p` READS it" (T0705/T0384).
            // An extent test here would have made this opcode disagree
            // with `*p` over the same address, which is the one thing a
            // second reader of the same storage must not do.
            let dst = read_reg(state)?;
            let addr_reg = read_reg(state)?;
            let addr = value_as_addr(state.get_reg(addr_reg));
            if addr == 0 {
                return Err(InterpreterError::NullPointer);
            }
            // SAFETY: the address names a live `Value` slot — a List
            // backing element, a record field, a CBGR cell — which is
            // eight readable bytes by the contract of whoever produced
            // the pointer. `read_unaligned` handles alignment.
            let raw = unsafe { std::ptr::read_unaligned(addr as *const u64) };
            state.set_reg(dst, Value::from_bits(raw));
            Ok(DispatchResult::Continue)
        }

        0x20..=0x25 => {
            let dst = read_reg(state)?;
            let address = read_reg(state)?;
            let reference = state.get_reg(address);
            let operand = if sub_op & 1 != 0 {
                let value = read_reg(state)?;
                Some(state.get_reg(value))
            } else {
                None
            };
            let result = raw_word_access(state, sub_op, reference, operand)?;
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }

        0x30 => {
            // Allocate a byte array (contiguous bytes, not Values)
            // Format: dst:reg, size:reg, init:reg
            let packed = read_packed_array(state, PackedArrayLayout::Bytes)?;
            let [dst, size_reg, init_reg] = packed.regs;

            let size = state.get_reg(size_reg).as_i64() as usize;
            let init_byte = state.get_reg(init_reg).as_i64() as u8;

            // Allocate with TypeId::U8 to mark this as a byte array
            let obj = state.heap.alloc(TypeId::U8, size)?;
            state.record_allocation();

            // Initialize all bytes
            // SAFETY: `obj.as_ptr()` was just returned from `state.heap.alloc()`,
            // which yields a non-null pointer with `OBJECT_HEADER_SIZE + size`
            // bytes of valid storage. Skipping past the header lands on the
            // first data byte of the allocation, which stays valid until the
            // object is freed.
            let data_ptr = unsafe {
                (obj.as_ptr() as *mut u8).add(super::super::super::heap::OBJECT_HEADER_SIZE)
            };
            // SAFETY: `data_ptr` points to `size` bytes of uninitialized storage
            // inside the freshly allocated object. Writing `size` bytes stays in
            // bounds and leaves every byte initialized to `init_byte`.
            unsafe {
                std::ptr::write_bytes(data_ptr, init_byte, size);
            }

            // Return header pointer so GetE/SetE work correctly with byte arrays
            state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
            Ok(DispatchResult::Continue)
        }

        0x31 => {
            // Get address of element in byte array (for &mut buf[idx] as *mut Byte)
            // Format: dst:reg, arr:reg, idx:reg
            // Returns: dst = arr_ptr + OBJECT_HEADER_SIZE + idx
            let packed = read_packed_array(state, PackedArrayLayout::Bytes)?;
            let [dst, arr_reg, idx_reg] = packed.regs;

            let arr_val = state.get_reg(arr_reg);
            if arr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                return Err(InterpreterError::TypeMismatch {
                    expected: "byte array (TypeId::U8)",
                    got: "non-pointer",
                    operation: "ByteArrayElementAddr",
                });
            }
            let arr_ptr = arr_val.as_ptr::<u8>();

            let idx = state.get_reg(idx_reg).as_i64();

            // Verify this is a byte array
            // SAFETY: `arr_ptr` was null-checked above. Every pointer tagged via
            // `Value::from_ptr` that survives the heap's lifetime starts with an
            // `ObjectHeader`, so the cast is layout-compatible. The reference is
            // short-lived and does not outlive this dispatch call.
            let header = unsafe { &*(arr_ptr as *const super::super::super::heap::ObjectHeader) };
            if header.type_id != TypeId::U8 {
                return Err(InterpreterError::TypeMismatch {
                    expected: "byte array (TypeId::U8)",
                    got: "non-byte-array",
                    operation: "ByteArrayElementAddr",
                });
            }

            // Bounds check
            let array_size = header.size as usize;
            if idx < 0 || idx as usize >= array_size {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_size,
                });
            }

            // Compute element address: arr_ptr + OBJECT_HEADER_SIZE + idx
            // SAFETY: `idx` was bounds-checked against `array_size`, so the
            // offset cannot exceed the allocation. The resulting pointer lies
            // within the live byte-array allocation.
            let elem_addr = unsafe {
                arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE + idx as usize)
            };
            state.set_reg(dst, Value::from_ptr(elem_addr));
            Ok(DispatchResult::Continue)
        }

        0x32 => {
            // Load a byte from byte array
            // Format: dst:reg, arr:reg, idx:reg
            let packed = read_packed_array(state, PackedArrayLayout::Bytes)?;
            let [dst, arr_reg, idx_reg] = packed.regs;

            let arr_val = state.get_reg(arr_reg);
            if arr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                return Err(InterpreterError::TypeMismatch {
                    expected: "byte array (TypeId::U8)",
                    got: "non-pointer",
                    operation: "ByteArrayLoad",
                });
            }
            let arr_ptr = arr_val.as_ptr::<u8>();

            let idx = state.get_reg(idx_reg).as_i64();

            // Verify this is a byte array
            // SAFETY: `arr_ptr` is non-null (checked above) and points to a live
            // heap object whose layout begins with `ObjectHeader`. The borrow
            // does not escape this handler.
            let header = unsafe { &*(arr_ptr as *const super::super::super::heap::ObjectHeader) };
            if header.type_id != TypeId::U8 {
                return Err(InterpreterError::TypeMismatch {
                    expected: "byte array (TypeId::U8)",
                    got: "non-byte-array",
                    operation: "ByteArrayLoad",
                });
            }

            // Bounds check
            let array_size = header.size as usize;
            if idx < 0 || idx as usize >= array_size {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_size,
                });
            }

            // Load byte value
            // SAFETY: `idx` was bounds-checked against `array_size`, so the
            // computed byte address lies within the live allocation. The byte
            // is always initialized (arrays are zeroed or written before load).
            let byte_val = unsafe {
                *arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE + idx as usize)
            };
            state.set_reg(dst, Value::from_i64(byte_val as i64));
            Ok(DispatchResult::Continue)
        }

        0x33 => {
            // Store a byte to byte array
            // Format: arr:reg, idx:reg, val:reg
            let packed = read_packed_array(state, PackedArrayLayout::Bytes)?;
            let [arr_reg, idx_reg, val_reg] = packed.regs;

            let arr_val = state.get_reg(arr_reg);
            if arr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                return Err(InterpreterError::TypeMismatch {
                    expected: "byte array (TypeId::U8)",
                    got: "non-pointer",
                    operation: "ByteArrayStore",
                });
            }
            let arr_ptr = arr_val.as_ptr::<u8>();

            let idx = state.get_reg(idx_reg).as_i64();
            let val = state.get_reg(val_reg).as_i64() as u8;

            // Verify this is a byte array
            // SAFETY: `arr_ptr` is non-null (checked above) and is a live heap
            // object whose layout begins with `ObjectHeader`. The reference
            // is dropped before any mutation.
            let header = unsafe { &*(arr_ptr as *const super::super::super::heap::ObjectHeader) };
            if header.type_id != TypeId::U8 {
                return Err(InterpreterError::TypeMismatch {
                    expected: "byte array (TypeId::U8)",
                    got: "non-byte-array",
                    operation: "ByteArrayStore",
                });
            }

            // Bounds check
            let array_size = header.size as usize;
            if idx < 0 || idx as usize >= array_size {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_size,
                });
            }

            // Store byte value
            // SAFETY: `idx` was bounds-checked against `array_size`, so the
            // computed address is within the live allocation. There are no
            // outstanding references to this byte (the `header` borrow above
            // is dropped by now).
            unsafe {
                *arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE + idx as usize) = val;
            }
            Ok(DispatchResult::Continue)
        }

        0x34 => {
            // Create new typed array with specified element size
            // Format: dst:reg, count:reg, elem_size:u8, init:reg
            let packed = read_packed_array(state, PackedArrayLayout::Allocation)?;
            let [dst, count_reg, init_reg] = packed.regs;
            // TYPED-ARRAY-FLOAT-1 (#28): bit 0x80 of the elem_size byte marks
            // a floating-point element array. The low 7 bits are the raw byte
            // stride (4 or 8); the flag routes the allocation to the float
            // heap TypeId (F64 / F32) so `handle_get_index` / `handle_set_index`
            // decode the raw IEEE-754 bytes through `from_f64` rather than
            // `from_i64` (which re-boxes a double's bit pattern as a bogus
            // integer — the `[Float; N]` → NaN symptom).
            let elem_size_byte = packed.format;
            let is_float = (elem_size_byte & 0x80) != 0;
            let elem_size = (elem_size_byte & 0x7f) as usize;

            let count_val = state.get_reg(count_reg).as_i64();
            if count_val < 0 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "NewTypedArray: expected non-negative count, got {}",
                        count_val
                    ),
                });
            }
            let count = count_val as usize;
            let init_value = state.get_reg(init_reg).as_i64();

            // Total size = count * elem_size (checked to prevent overflow)
            let total_size = count.checked_mul(elem_size).ok_or({
                InterpreterError::OutOfMemory {
                    requested: usize::MAX,
                    available: MAX_FFI_ALLOCATION_SIZE,
                }
            })?;
            if total_size > MAX_FFI_ALLOCATION_SIZE {
                return Err(InterpreterError::OutOfMemory {
                    requested: total_size,
                    available: MAX_FFI_ALLOCATION_SIZE,
                });
            }

            // Allocate array (using TypeId based on element size + float-ness).
            // Float arrays reuse the scalar float TypeIds (F64 == FLOAT == 3,
            // F32 == 13) exactly as integer arrays reuse the scalar int TypeIds
            // (U8/U16/U32/U64). The heap free path is a raw buffer dealloc for
            // every non-record type, so a float-typed packed array drops
            // identically to an integer one.
            let type_id = if is_float {
                match elem_size {
                    8 => TypeId::F64,
                    4 => TypeId::F32,
                    _ => TypeId::U8, // no narrower float width exists
                }
            } else {
                match elem_size {
                    1 => TypeId::U8,
                    2 => TypeId::U16,
                    4 => TypeId::U32,
                    8 => TypeId::U64,
                    _ => TypeId::U8, // Default to byte array for unknown sizes
                }
            };

            // Allocate using heap.alloc which returns an Object
            let obj = state.heap.alloc(type_id, total_size)?;
            state.record_allocation();

            // Get raw pointer for initialization
            let ptr = obj.as_ptr() as *mut u8;

            // Initialize elements
            // SAFETY: `ptr` was just returned from `state.heap.alloc(type_id,
            // total_size)` and has `OBJECT_HEADER_SIZE + total_size` bytes of
            // valid storage. `total_size = count * elem_size` and was checked
            // for overflow above. All subsequent writes iterate only `count`
            // elements of `elem_size` each, so they stay in bounds.
            unsafe {
                let data_ptr = ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE);
                match elem_size {
                    1 => {
                        for i in 0..count {
                            *data_ptr.add(i) = init_value as u8;
                        }
                    }
                    2 => {
                        let data_ptr = data_ptr as *mut u16;
                        for i in 0..count {
                            *data_ptr.add(i) = init_value as u16;
                        }
                    }
                    4 => {
                        let data_ptr = data_ptr as *mut u32;
                        for i in 0..count {
                            *data_ptr.add(i) = init_value as u32;
                        }
                    }
                    8 => {
                        let data_ptr = data_ptr as *mut u64;
                        for i in 0..count {
                            *data_ptr.add(i) = init_value as u64;
                        }
                    }
                    _ => {
                        // Byte-wise initialization for unknown sizes
                        for i in 0..total_size {
                            *data_ptr.add(i) = 0;
                        }
                    }
                }
            }

            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        0x35 => {
            // Get element address for typed array with specified element size
            // Format: dst:reg, arr:reg, idx:reg, elem_size:u8
            let packed = read_packed_array(state, PackedArrayLayout::Access)?;
            let [dst, arr_reg, idx_reg] = packed.regs;
            let elem_size = packed.format as usize;

            let arr_val = state.get_reg(arr_reg);
            if arr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                return Err(InterpreterError::TypeMismatch {
                    expected: "typed array pointer",
                    got: "non-pointer",
                    operation: "TypedArrayElementAddr",
                });
            }
            let arr_ptr = arr_val.as_ptr::<u8>();

            let idx = state.get_reg(idx_reg).as_i64();
            if idx < 0 {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: 0,
                });
            }

            // Compute element address: base + header + (idx * elem_size) with overflow checks
            let idx_usize = idx as usize;
            let offset = idx_usize.checked_mul(elem_size).ok_or({
                InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: 0,
                }
            })?;
            let total_offset = super::super::super::heap::OBJECT_HEADER_SIZE
                .checked_add(offset)
                .ok_or({
                    InterpreterError::IndexOutOfBounds {
                        index: idx,
                        length: 0,
                    }
                })?;
            // SAFETY: `total_offset` was produced by checked arithmetic, so it
            // cannot wrap. `arr_ptr` is non-null and points to a live typed
            // array. The caller (Verum emitter) is responsible for ensuring
            // `idx * elem_size` stays within the allocation — this path mirrors
            // the AOT lowering, which applies the same contract.
            let elem_addr = unsafe { arr_ptr.add(total_offset) };

            state.set_reg(dst, Value::from_ptr(elem_addr));
            Ok(DispatchResult::Continue)
        }

        0x36 => {
            // Load one element from a packed typed array, DECODING by width.
            // Format: dst:reg, arr:reg, idx:reg, elem_size:u8 (bit 0x80 = float).
            // The read twin of `TypedArrayStore` and the typed analogue of
            // `ByteArrayLoad` (elem_size == 1): integer widths zero-extend, F32
            // widens `from_bits` → f64, F64 round-trips its IEEE bits. Reuses
            // the ONE decode authority `heap::typed_array_element` so this path
            // and the `GetE` typed-array branch stay bit-identical.
            let packed = read_packed_array(state, PackedArrayLayout::Read)?;
            let [dst, arr_reg, idx_reg] = packed.regs;
            let elem_byte = packed.format;
            let elem_size = (elem_byte & 0x7F) as usize;
            let is_float = elem_byte & 0x80 != 0;

            let arr_val = state.get_reg(arr_reg);
            if arr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                return Err(InterpreterError::TypeMismatch {
                    expected: "typed array pointer",
                    got: "non-pointer",
                    operation: "TypedArrayLoad",
                });
            }
            let arr_ptr = arr_val.as_ptr::<u8>();
            let idx = state.get_reg(idx_reg).as_i64();
            if idx < 0 {
                return Err(InterpreterError::IndexOutOfBounds { index: idx, length: 0 });
            }
            // Bounds-check against `header.size` (BYTES), mirroring the store.
            let array_bytes = {
                // SAFETY: `arr_ptr` non-null (checked) and begins with an
                // `ObjectHeader`; the borrow does not escape this block.
                let header = unsafe {
                    &*(arr_ptr as *const super::super::super::heap::ObjectHeader)
                };
                header.size as usize
            };
            let elem_stride = elem_size.max(1);
            let offset = (idx as usize).checked_mul(elem_size).ok_or({
                InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_bytes / elem_stride,
                }
            })?;
            if offset.checked_add(elem_size).map_or(true, |end| end > array_bytes) {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_bytes / elem_stride,
                });
            }
            // Map (elem_size, is_float) → the packed-scalar TypeId, then decode
            // through the shared authority (keys `typed_array_element_spec`).
            let tid = match (elem_size, is_float) {
                (1, false) => TypeId::U8,
                (2, false) => TypeId::U16,
                (4, false) => TypeId::U32,
                (8, false) => TypeId::U64,
                (4, true) => TypeId::F32,
                (8, true) => TypeId::F64,
                // Widths outside {1,2,4,8}: fall back to a raw i64 read.
                _ => TypeId::U64,
            };
            // SAFETY: bounds-checked above; the data area starts at
            // `HEADER` and `typed_array_element` reads `idx*stride` within it.
            let data_ptr =
                unsafe { arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE) };
            let value = unsafe {
                super::super::super::heap::typed_array_element(tid, data_ptr, idx as usize)
            }
            .unwrap_or_else(|| Value::from_i64(0));
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }

        0x37 => {
            // Store one element into a packed typed array, UNBOXING the value.
            // Format: arr:reg, idx:reg, val:reg, elem_size:u8
            //
            // The typed-array twin of `ByteArrayStore` (elem_size == 1) and of
            // `NewTypedArray`'s raw fill: a `[Int; N]` element is a raw
            // `elem_size` integer, NOT a NaN-boxed `Value`. The prior init /
            // assignment path (`TypedArrayElementAddr` + `DerefMutRaw`) wrote
            // the FULL 64-bit `Value` bits (deliberate for `*ptr = Some(v)`
            // pointer round-trips, task #40), so the load — which reads the raw
            // `elem_size` bytes (`GetE` / `SliceGet reserved=elem_size` →
            // `from_i64`) — read back the NaN-box tag pattern as garbage
            // (`a[0]` of `[10,…]` → `0x7FF9…000A`). Storing raw makes store and
            // load coherent.
            let packed = read_packed_array(state, PackedArrayLayout::Access)?;
            let [arr_reg, idx_reg, val_reg] = packed.regs;
            let elem_size = packed.format as usize;

            let arr_val = state.get_reg(arr_reg);
            if arr_val.is_nil() {
                return Err(InterpreterError::NullPointer);
            }
            if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                return Err(InterpreterError::TypeMismatch {
                    expected: "typed array pointer",
                    got: "non-pointer",
                    operation: "TypedArrayStore",
                });
            }
            let arr_ptr = arr_val.as_ptr::<u8>();
            let idx = state.get_reg(idx_reg).as_i64();
            if idx < 0 {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: 0,
                });
            }
            // Extract the raw element payload WITHOUT assuming Int — an
            // `as_i64()` alone panics ("Expected int") on a `[Float; N]`
            // element or any pointer-tagged value, which is what crashed the
            // stdlib bake's const-eval. Int → the unboxed i64; Float → the
            // f64 bit-pattern (raw double, since non-NaN floats are stored
            // untagged); everything else → the full 64-bit bits (matches
            // DerefMutRaw's task-#40 pointer round-trip). The raw bytes are
            // truncated to `elem_size` below, coherent with the raw load.
            let val_value = state.get_reg(val_reg);
            let val: u64 = if val_value.is_int() {
                val_value.as_i64() as u64
            } else if let Some(f) = val_value.try_as_f64() {
                // A 4-byte float slot ([Float32; N]) holds the IEEE-754 SINGLE
                // bit pattern — narrow the double first (TYPED-ARRAY-FLOAT-1
                // #28). Truncating the 64-bit double pattern to 32 bits would
                // store the low half of its mantissa, not the f32 value.
                if elem_size == 4 {
                    (f as f32).to_bits() as u64
                } else {
                    f.to_bits()
                }
            } else {
                val_value.bits()
            };

            // Bounds check against `header.size` (BYTES). The borrow is scoped
            // and dropped before the write.
            let array_bytes = {
                // SAFETY: `arr_ptr` is non-null (checked) and begins with an
                // `ObjectHeader`; the borrow does not escape this block.
                let header = unsafe {
                    &*(arr_ptr as *const super::super::super::heap::ObjectHeader)
                };
                header.size as usize
            };
            let elem_stride = elem_size.max(1);
            let offset = (idx as usize).checked_mul(elem_size).ok_or({
                InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_bytes / elem_stride,
                }
            })?;
            if offset.checked_add(elem_size).map_or(true, |end| end > array_bytes) {
                return Err(InterpreterError::IndexOutOfBounds {
                    index: idx,
                    length: array_bytes / elem_stride,
                });
            }
            // SAFETY: `offset + elem_size <= array_bytes` (checked above), so
            // the write stays within the live allocation. No outstanding
            // references (the `header` borrow was dropped). `write_unaligned`
            // is unnecessary — typed-array elements are naturally aligned at
            // `HEADER + idx*elem_size` for power-of-two `elem_size`.
            unsafe {
                let data_ptr =
                    arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE + offset);
                match elem_size {
                    1 => *data_ptr = val as u8,
                    2 => *(data_ptr as *mut u16) = val as u16,
                    4 => *(data_ptr as *mut u32) = val as u32,
                    8 => *(data_ptr as *mut u64) = val,
                    _ => {
                        // Unknown width: write the low bytes little-endian.
                        let bytes = val.to_le_bytes();
                        for (i, b) in bytes.iter().enumerate().take(elem_size.min(8)) {
                            *data_ptr.add(i) = *b;
                        }
                    }
                }
            }
            Ok(DispatchResult::Continue)
        }

        0x40 => {
            let dst = read_reg(state)?;
            let slot_lo = read_u8(state)? as u16;
            let slot_hi = read_u8(state)? as u16;
            let slot = (slot_hi << 8) | slot_lo;
            // Lazy allocation — first read of any static-mut slot in
            // this interpreter allocates a zero-initialised cell.
            // Subsequent reads return the same stable address.
            let cell_addr = state.static_mut_cell_addr(slot);
            if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceStaticmut) {
                eprintln!("[staticmut-trace] 0x52 slot={} -> addr={:p}", slot, cell_addr);
            }
            state.set_reg(dst, Value::from_ptr::<u8>(cell_addr));
            Ok(DispatchResult::Continue)
        }

        0x41 => {
            // Wide twin of StaticMutAddr (T0133): [dst][slot16][size16].
            let dst = read_reg(state)?;
            let slot_lo = read_u8(state)? as u16;
            let slot_hi = read_u8(state)? as u16;
            let size_lo = read_u8(state)? as u16;
            let size_hi = read_u8(state)? as u16;
            let slot = (slot_hi << 8) | slot_lo;
            let size = (((size_hi << 8) | size_lo) as usize).max(1);
            let cell_addr = state.static_mut_cell_addr_sized(slot, size);
            state.set_reg(dst, Value::from_ptr::<u8>(cell_addr));
            Ok(DispatchResult::Continue)
        }


        _ => Err(InterpreterError::NotImplemented {
            feature: "mem_extended sub-opcode",
            opcode: Some(Opcode::MemExtended),
        }),
    }
}
