//! Memory allocation and collection instruction handlers for VBC interpreter.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::heap;
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use super::ffi_extended::value_as_addr;
use super::cbgr_helpers::{decode_cbgr_ref, is_cbgr_ref, peel_heap_cell};
use crate::instruction::Reg;
use crate::types::TypeId;
use crate::value::Value;
use verum_common::Maybe;
use verum_common::well_known_types::WellKnownType;

// ============================================================================
// Memory + Collection Operations
// ============================================================================

/// New (0x60) - Allocate object with given type
pub(in super::super) fn handle_new(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let type_id_val = read_varint(state)? as u32;
    let type_id = TypeId(type_id_val);
    let field_count = read_varint(state)? as usize;

    if type_id == TypeId::TEXT {
        return Err(InterpreterError::InvalidOperand {
            message: "Text storage must be constructed by its owning intrinsic".into(),
        });
    }

    // The owner must coexist with the payload and the empty return in
    // distinct small-slot classes. Reject other sizes before graph lookup.
    if type_id.0 >= TypeId::FIRST_USER
        && (3..=8).contains(&field_count)
        && super::scalar_leaf::execute_owner(state, dst, type_id, field_count)
    {
        return Ok(DispatchResult::Continue);
    }

    // Allocate enough space for all fields
    let size = field_count.max(1) * std::mem::size_of::<Value>();
    let obj = state.heap.alloc(type_id, size)?;
    state.record_allocation();

    state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
    if type_id.0 >= TypeId::FIRST_USER && state.transient.local_lists.has_private_arrays() {
        Locals::transfer_fields(state, dst, obj, field_count);
    }
    Ok(DispatchResult::Continue)
}

/// NewArray (0x61 in table, but actually 0x67 in instruction.rs)
/// Encoding: dst, elem, len - allocate array: dst = [elem; len]
pub(in super::super) fn handle_new_array(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let elem = read_reg(state)?;
    let len_reg = read_reg(state)?;

    let len_val = state.get_reg(len_reg).as_i64();
    if len_val < 0 {
        return Err(InterpreterError::Panic {
            message: "negative array length".into(),
        });
    }
    let length = len_val as usize;
    // Cap array length to prevent DoS via unbounded allocation.
    // 1 billion elements * 8 bytes/Value = 8GB, well within heap limits.
    const MAX_ARRAY_LENGTH: usize = 1 << 30;
    if length > MAX_ARRAY_LENGTH {
        return Err(InterpreterError::Panic {
            message: format!(
                "array length {} exceeds maximum {}",
                length, MAX_ARRAY_LENGTH
            ),
        });
    }
    let init_val = state.get_reg(elem);

    let obj = state.heap.alloc_array(TypeId::ARRAY, length)?;
    state.record_allocation();

    // Initialize all elements
    // SAFETY: `obj` was just returned from `state.heap.alloc_array()` with
    // `length` Value slots of storage. Skipping OBJECT_HEADER_SIZE lands on
    // the first Value slot of the allocation; the slice runs for `length`
    // 8-byte Value entries.
    let data_ptr = unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    for i in 0..length {
        // SAFETY: `i < length` and the allocation has `length` Value slots
        // reachable from `data_ptr`, so the write is in bounds and aligned.
        unsafe { *data_ptr.add(i) = init_val };
    }

    state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
    Ok(DispatchResult::Continue)
}

/// The `ptr` field of a `List` / packed `List<Byte>`, as COMPILED CODE
/// must see it: the address of element 0 (T1492).
///
/// `core/collections/list.vr` declares slot 2 `ptr: &unsafe T` and every
/// body it has reads it that way — `iter`'s `self.ptr.offset(self.len)`
/// end sentinel, `unique`'s `&*self.ptr.offset(i)`, `ListIter.next`'s
/// `&*self.ptr`.  The interpreter stores the backing ALLOCATION there,
/// whose first `OBJECT_HEADER_SIZE` bytes are an `ObjectHeader`, and
/// every intercept that reads the slot adds the skip back by hand
/// (`handle_get_index`, `handle_list_push`, the range-slice arms).
/// Nothing reconciled the two, so `offset(0)` addressed the header's
/// `type_id` word and `offset(3)` addressed element 0.
///
/// `Text` had the convention right all along — `heap::alloc_text` stores
/// `Value::from_ptr(bytes_dst)`, the BYTES, not the object — which is
/// the precedent this follows.
///
/// ONE DIRECTION ONLY, and deliberately.  A symmetric `SetF` inverse was
/// built and REVERTED: `resize_buffer` also hands `self.ptr` to
/// `realloc`/`dealloc` as the allocation it owns, so the same field is
/// read as an element address and as an allocation base by two callers
/// of the same body.  Subtracting the header on the way IN made
/// `realloc`'s own `LIST-REALLOC-CANONICAL-1` guard miss its object and
/// free a heap pointer through `std::alloc` — SIGABRT on `resize`,
/// `extend_from_slice` and `reserve`.  The allocator verbs learn the
/// data-pointer spelling instead (`Heap::backing_view`), which leaves exactly one rule here.
///
/// The address leaves INT-tagged, matching `PtrAdd`/`PtrSub`: a
/// pointer-tagged interior address becomes a droppable-looking heap
/// object and `DropRef` chases element bytes as a header.
///
/// A slot that does not hold a live heap object — null for a `cap == 0`
/// list, or a raw `alloc()` block a `.vr` body stored itself — is
/// returned untouched, because for such a block element 0 IS its base.
fn is_container_backing_slot(type_id: TypeId, field_idx: usize) -> bool {
    (field_idx == 2 && type_id.is_list_like()) || (field_idx == 0 && type_id == TypeId::DEQUE)
}

fn container_backing_out(
    state: &mut InterpreterState,
    type_id: TypeId,
    field_idx: usize,
    slot: Value,
) -> Value {
    if !is_container_backing_slot(type_id, field_idx) {
        return slot;
    }
    let backing = state.heap.backing_view(value_as_addr(slot) as *mut u8);
    if let Some(owner) = backing.owner {
        if matches!(type_id, TypeId::LIST | TypeId::DEQUE)
            && let Some(payload_size) = backing.payload_size
        {
            state
                .heap
                .export_value_array(owner as usize, backing.data as usize, payload_size);
        }
        Value::from_i64(backing.data as i64)
    } else {
        slot
    }
}

/// One GetF receiver proof, borrowed only until the next state mutation.
/// There is no cached address or permission to carry across instructions.
pub(in crate::interpreter) struct DirectRecord<'a> {
    header: &'a heap::ObjectHeader,
    data: *const Value,
}

impl DirectRecord<'_> {
    /// An indexed update must not write a record from which it hoisted
    /// a List descriptor. The allocation base suffices for this comparison.
    #[inline]
    pub(super) fn address(&self) -> usize {
        std::ptr::from_ref(self.header).addr()
    }

    #[inline]
    pub(in crate::interpreter) fn field(&self, index: usize) -> Maybe<Value> {
        if index >= self.header.size as usize / std::mem::size_of::<Value>()
            || is_container_backing_slot(self.header.type_id, index)
        {
            // Backing addresses may need conversion and an export receipt.
            return None;
        }
        // SAFETY: direct_record establishes a live, aligned allocation. The
        // quotient above bounds the whole initialized slot without multiplying
        // an untrusted field number. The VM is borrowed until the last read.
        Some(unsafe { self.data.add(index).read() })
    }
}

/// Speculative, read-only subset of GetF. A miss, even a rejected register
/// reference, leaves the original instruction responsible for diagnostics.
#[inline]
pub(in crate::interpreter) fn direct_record(
    state: &InterpreterState,
    receiver: Value,
) -> Maybe<DirectRecord<'_>> {
    use crate::interpreter::env_flags::{Flag, is_set};
    use heap::ObjectFlags;
    use verum_common::layout::ALLOCATION_HEADER_SIZE;

    // Like the individual flags, this union is fixed for the process.
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *TRACE.get_or_init(|| {
        is_set(Flag::TraceDeref) || is_set(Flag::TraceGetf) || is_set(Flag::TraceListrepr)
    }) {
        return None;
    }

    // Both register reference kinds grant READ. Validate the issuing frame
    // and generation before following one hop. No thin/fat, nested or
    // projected reference can pass the regular-pointer gate below.
    let value = if is_cbgr_ref(&receiver) {
        super::cbgr_helpers::read_live_reference(state, receiver).ok()?
    } else {
        receiver
    };
    let header = managed_object_header(value, state)?;
    let ptr = value.as_ptr::<u8>();
    let addr = ptr as usize;
    if state.cbgr_mutable_ptrs.contains(&addr)
        || (!state.cbgr_bridge_extents.is_empty()
            && super::cbgr::bridge_extent_room(state, addr).is_some())
        || (!state.cbgr_allocations.is_empty()
            && (state.cbgr_allocations.contains(&addr)
                || state.cbgr_allocations.contains(&addr.wrapping_sub(ALLOCATION_HEADER_SIZE as usize))))
        || header.type_id == TypeId::SHARED
        || header.flags.intersects(
            ObjectFlags::FREED | ObjectFlags::VARIANT | ObjectFlags::TENSOR_PAYLOAD
                | ObjectFlags::NATIVE_ITERATOR | ObjectFlags::HASH_BUCKETS,
        )
    {
        return None;
    }

    // SAFETY: exact heap membership proves an aligned allocation containing
    // the full header, even when the declared payload is empty.
    let data = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE).cast::<Value>() };
    Some(DirectRecord { header, data })
}

/// One uninterrupted read/compute/store. The exclusive borrow prevents
/// reentry, receiver rebinding and changes to the VM heap or generations.
/// The read proof alone never authorizes a store.
pub(super) struct RecordUpdate<'a> {
    state: &'a InterpreterState,
    receiver: Value,
    record: DirectRecord<'a>,
}

impl<'a> RecordUpdate<'a> {
    #[inline]
    pub(super) fn borrow(state: &'a mut InterpreterState, receiver: Value) -> Maybe<Self> {
        let record = direct_record(state, receiver)?;
        Some(Self { state, receiver, record })
    }

    #[inline]
    pub(super) fn field(&self, index: usize) -> Maybe<Value> {
        self.record.field(index)
    }

    /// The field may only be used while retaining the exclusive VM loan.
    #[inline]
    fn scalar_field(self, index: usize) -> Maybe<*mut Value> {
        let Self { state, receiver, record } = self;
        if state.hessian_input.is_some()
            || index >= record.header.size as usize / size_of::<Value>()
            || record.header.type_id.is_list_like()
            || matches!(record.header.type_id, TypeId::DEQUE | TypeId::ARRAY)
            || (is_cbgr_ref(&receiver)
                && (!super::cbgr_helpers::is_cbgr_ref_mutable(receiver)
                    || super::cbgr_helpers::require_reference_write(state, receiver).is_err()))
        {
            return None;
        }
        Some(record.data.cast_mut().wrapping_add(index))
    }

    /// Consume the proof at SetF. A miss leaves both the store and any
    /// diagnostic to the ordinary handler with all input slots published.
    #[inline]
    pub(super) fn try_store_scalar(self, index: usize, value: Value) -> bool {
        let Some(field) = self.scalar_field(index) else {
            return false;
        };
        if !value.is_int() {
            return false;
        }
        // SAFETY: the exclusive VM loan covers the entire operation. The
        // field is in bounds with WRITE checked on the same live receiver.
        unsafe { field.write(value) };
        true
    }
}

pub(super) use repeated_update::{RepeatedReads, RepeatedUpdate};

mod repeated_update {
    use super::super::list_storage::ListReceipt;
    use super::super::scalar_run::TurnValues;
    use super::{InterpreterState, Maybe, RecordUpdate, Value, decode_cbgr_ref, is_cbgr_ref};
    #[cfg(feature = "heap_census")]
    use crate::interpreter::heap::census::HeapOrigin;
    use crate::interpreter::{bound_cache::prefix::Plan, dispatch_table::POLL_MASK, transient};

    /// Only the private producer below can create this set. Its lifetime
    /// ends at the first exit to dispatch, even on a successful backedge.
    pub(in super::super) struct RepeatedReads {
        vm: *const InterpreterState,
        write: usize,
        lists: [Maybe<ListReceipt>; 4],
    }

    impl RepeatedReads {
        /// Writing blocks take fresh storage loans and issue no receipts.
        /// Keep the whole cursor allocation disjoint from every such write.
        pub(in super::super) fn store_guard(&self, state: &InterpreterState) -> Maybe<usize> {
            (std::ptr::eq(self.vm, state) && self.lists.iter().all(Option::is_none))
                .then_some(self.write)
        }

        pub(in super::super) fn entry(
            &mut self,
            state: &InterpreterState,
            slot: usize,
        ) -> Maybe<(usize, &mut Maybe<ListReceipt>)> {
            if !std::ptr::eq(self.vm, state) {
                return None;
            }
            Some((self.write, self.lists.get_mut(slot)?))
        }
    }

    /// A single uninterrupted producer/consumer region. Do not expose &mut state
    /// or run arbitrary continuations under this loan. Each exit, including a
    /// poll, deopt or constructor miss, relinquishes it before normal dispatch.
    pub(in super::super) struct RepeatedUpdate<'a> {
        state: &'a mut InterpreterState,
        field: *mut Value,
        owner: Value,
        slot: u32,
        version: (u32, u16),
        epoch: u16,
        reads: RepeatedReads,
        // Never attach the live register bank to the cached image.
        values: TurnValues,
        // Never cached in the module or the method plan. Dropping the loan
        // ends the authority to reuse this particular vacant address.
        returned: Maybe<(u8, transient::Committed)>,
        #[cfg(feature = "heap_census")]
        pub(in super::super) store_poll: bool,
    }

    impl<'a> RepeatedUpdate<'a> {
        #[inline]
        pub(in super::super) fn borrow(
            state: &'a mut InterpreterState,
            receiver: Value,
            reads: [u32; 2],
            write: u32,
        ) -> Maybe<(Self, [Value; 2])> {
            if !is_cbgr_ref(&receiver) {
                return None;
            }
            let (slot, _) = decode_cbgr_ref(receiver);
            let record = RecordUpdate::borrow(state, receiver)?;
            let inputs = [
                record.field(reads[0] as usize)?,
                record.field(reads[1] as usize)?,
            ];
            let field = record.scalar_field(write as usize)?;
            let owner = state.registers.get_absolute(slot);
            let version = state.registers.get_generation_epoch(slot);
            let epoch = state.heap.current_epoch();
            let values = TurnValues::at(state.reg_base(), slot);
            let reads = RepeatedReads {
                vm: std::ptr::from_ref(&*state),
                write: field.addr(),
                lists: [const { None }; 4],
            };
            Some((
                Self {
                    state,
                    field,
                    owner,
                    slot,
                    version,
                    epoch,
                    reads,
                    values,
                    returned: None,
                    #[cfg(feature = "heap_census")]
                    store_poll: false,
                },
                inputs,
            ))
        }

        #[inline]
        pub(in super::super) fn position(&self) -> (u32, u64) {
            (self.state.pc(), self.state.global_instruction_count)
        }

        #[cfg(feature = "heap_census")]
        pub(in super::super) fn carry_counts(&self) -> (u16, u32, u32) {
            self.values.carry_counts()
        }

        #[inline]
        pub(in super::super) fn store(&mut self, value: Value, due: u64) -> bool {
            // The first materialization point is SetF. Check a crossing
            // before this write, while Bind can still resume unchanged.
            // The subsequent indexed region polls for its own instructions.
            if !super::super::scalar_run::may_publish(
                self.state,
                self.state.global_instruction_count,
                due,
            ) {
                #[cfg(feature = "heap_census")]
                {
                    // A refused store ends this loan in batch::run.
                    self.store_poll = true;
                }
                return false;
            }
            // A scalar output or Mov can overwrite the root even with identical
            // slot generations. Fail before SetF and re-enter at the original Bind.
            if !value.is_inline_int() || !self.owner_is_current() {
                return false;
            }
            // SAFETY: scalar_field established WRITE on the entire managed slot.
            // This type exclusively borrows the VM, exposes neither the address
            // nor mutable state. Indexed writes in project() exclude this
            // entire allocation and cannot resize, retire or project storage.
            // The exact backing place and CBGR lifetime still match above.
            unsafe { self.field.write(value) };
            true
        }

        #[inline]
        fn owner_is_current(&self) -> bool {
            let registers = &self.state.registers;
            registers.is_live_slot(self.slot)
                && registers.get_absolute(self.slot).to_bits() == self.owner.to_bits()
                && registers.get_generation_epoch(self.slot) == self.version
                && self.state.heap.current_epoch() == self.epoch
        }

        /// Restore caller values before checking the root of the exit edge.
        /// A generation alone does not identify the contents of the slot.
        #[inline]
        pub(in super::super) fn can_exit(&mut self) -> bool {
            self.values.flush(self.state);
            self.owner_is_current()
        }

        #[inline]
        pub(in super::super) fn project(
            &mut self,
            call: &Plan,
            projection: &transient::RepeatedReturn,
            payload: Value,
            due: u64,
        ) -> Maybe<()> {
            // The *only* inter-store operations. transient_variant visits a vacant
            // slot on an existing page or fails without allocation or relocation.
            // publish_projection writes registers and optionally runs indexed
            // reads and scalar arithmetic. A writing graph excludes the cursor
            // and cached reads before replacing an initialized numeric slot.
            // No path may register, resize or free a live object.
            let state = &mut *self.state;
            #[cfg(feature = "heap_census")]
            {
                state.heap.census_origin = Some(HeapOrigin {
                    function_id: call.target,
                    pc: 0,
                    caller: state.call_stack.current().map(|p| p.function),
                    return_pc: Some(call.resume),
                });
            }
            // One full admission per uninterrupted return path. This loan
            // allows only scalar stores, projections and indexed reads.
            // Neither the plan, its call ABI, the tracing configuration
            // nor heap ownership can change. Revalidate dynamic operands,
            // polling and the allocator budget for each executed turn.
            // Never discard a completed window if the next admission fails.
            let window = if let Some((slot, window)) = &mut self.returned
                && *slot == projection.slot()
                && let Some((_, output)) = &mut window.projection
                && payload.is_inline_int()
                && state.heap.current_epoch() == self.epoch
                && (state.config.max_instructions == 0 || due <= state.config.max_instructions)
                && state.heap.repeat_private_return()
            {
                window.due = due;
                *output = payload;
                window
            } else {
                // Keep the last completed turn intact if the next one must materialize.
                self.values.flush(state);
                let fresh = projection.commit(state, payload, due, POLL_MASK)?;
                &mut self.returned.insert((projection.slot(), fresh)).1
            };
            state.set_reg(call.dst, Value::unit());
            // A folded constructor can roll the heap epoch. Finish that
            // turn using fresh checks. store() then declines the next turn.
            let reads = (state.heap.current_epoch() == self.epoch)
                .then_some((&mut self.reads, &mut self.values));
            super::super::extended::publish_projection(state, window, reads);
            Some(())
        }

        #[inline]
        pub(in super::super) fn finish(self) -> transient::Committed {
            self.values.finish(self.state);
            self.returned.expect("at least one committed projection").1
        }
    }
}

/// GetF (0x62) - Get field: dst = obj.field
pub(in super::super) fn handle_get_field(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, obj, field_idx) = read_operand_group(state, decode_get_field)?;
    get_field(state, dst, obj, field_idx)
}

pub(super) fn get_field(
    state: &mut InterpreterState,
    dst: Reg,
    obj: Reg,
    field_idx: usize,
) -> InterpreterResult<DispatchResult> {
    let receiver = state.get_reg(obj);
    if let Some(value) = direct_record(state, receiver).and_then(|record| record.field(field_idx)) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }

    // Field reads and writes use the same checked receiver path. In particular,
    // a reference stored in a heap slot retains its generation and capabilities
    // until the exact record carrier has been validated.
    let obj_val = super::cbgr_helpers::resolve_receiver_place(state, receiver)?
        .into_record(state)?.value;

    let field_offset = field_idx.checked_mul(std::mem::size_of::<Value>())
        .ok_or_else(|| InterpreterError::InvalidOperand { message: "field offset overflow".into() })?;
    if let Some(slot) = super::cbgr_helpers::raw_record_field_slot(state, obj_val, field_offset)? {
        // SAFETY: the complete aligned field lies inside a live allocation.
        let value = unsafe { slot.read() };
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }

    // TEMP ground-truth oracle (#48): VERUM_TRACE_LISTREPR=1 dumps the
    // List object's field words and peeks the buffer candidates, so the
    // element-representation question (NaN-boxed Values vs raw ints)
    // is answered by evidence, not inference.
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceListrepr) && obj_val.is_ptr() && !obj_val.is_nil() {
        let p = obj_val.as_ptr::<u8>();
        if !p.is_null() {
            let h = unsafe { heap::ObjectHeader::ref_or_stub(p) };
            if h.type_id == TypeId::LIST {
                unsafe {
                    let d = p.add(heap::OBJECT_HEADER_SIZE) as *const u64;
                    let f0 = *d;
                    let f1 = *d.add(1);
                    let f2 = *d.add(2);
                    eprintln!(
                        "[listrepr] GetF idx={} hsize={} f0={:#x} f1={:#x} f2={:#x}",
                        field_idx, h.size, f0, f1, f2
                    );
                    // Decode each field THROUGH Value semantics — the
                    // fields are NaN-boxed (evidence: 0x7ff9…=Int,
                    // 0x7ff8…=ptr), so the buffer address must come from
                    // Value::as_ptr, not from the raw bits.
                    for (label, cand) in [(0u32, f0), (1u32, f1), (2u32, f2)] {
                        let v = Value::from_bits(cand);
                        if v.is_ptr() && !v.is_nil() {
                            let b = v.as_ptr::<u64>();
                            if !b.is_null() {
                                eprintln!(
                                    "[listrepr]   f{}=ptr {:p}: buf[0]={:#x} buf[1]={:#x}",
                                    label,
                                    b,
                                    *b,
                                    *b.add(1)
                                );
                            }
                        } else if v.is_int() {
                            eprintln!("[listrepr]   f{}=int {}", label, v.as_i64());
                        }
                    }
                }
            }
        }
    }

    // Handle SmallStr values: compiled stdlib Text methods (as_bytes, etc.) access
    // self.ptr (field 0), self.len (field 1), self.cap (field 2) via GetF.
    // SmallStr is the interpreter's inline NaN-boxed string representation (up to 6 bytes).
    // We need to materialize these fields for compiled code.
    if obj_val.is_small_string() {
        let ss = obj_val.as_small_string();
        let ss_bytes = ss.as_bytes();
        let len = ss_bytes.len();
        match field_idx {
            0 => {
                // ptr: allocate the bytes on the managed heap so they are tracked and freed.
                // Previous implementation used raw std::alloc::alloc() which leaked memory
                // on every SmallStr field access since the buffer was never freed.
                if len == 0 {
                    state.set_reg(dst, Value::from_ptr(std::ptr::null_mut::<u8>()));
                } else {
                    let bytes_copy = ss_bytes.to_vec();
                    let obj = state.heap.alloc_with_init(TypeId::UNIT, len, |data| {
                        data.copy_from_slice(&bytes_copy);
                    })?;
                    // Return pointer to data area (after ObjectHeader)
                    // SAFETY: `obj` was just allocated with `len` bytes of
                    // data storage after the header. Adding
                    // OBJECT_HEADER_SIZE yields a pointer to the initialized
                    // byte buffer.
                    let data_ptr =
                        unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) };
                    state.set_reg(dst, Value::from_ptr(data_ptr));
                }
            }
            1 => {
                // len
                state.set_reg(dst, Value::from_i64(len as i64));
            }
            2 => {
                // An inline value owns no writable byte allocation. Source
                // methods use the raw capacity field to decide when to grow.
                state.set_reg(dst, Value::from_i64(0));
            }
            _ => {
                state.set_reg(dst, Value::nil());
            }
        }
        return Ok(DispatchResult::Continue);
    }

    // **Transparent-newtype fast-path** (closes the
    // `closure |f| (*f).0` class for `Foo(Int)` newtypes where
    // codegen lost the static `Foo` type from `infer_expr_type_name`).
    //
    // For transparent newtypes (e.g. `type MemoryFlags is (UInt32)`),
    // the runtime representation IS the inner value — `MemoryFlags(1)`
    // is just the `UInt32 1`.  The codegen-side `compile_tuple_index`
    // Mov fast-path elides the `.0` access when it can statically
    // resolve the receiver type to a registered newtype name.  But
    // when type inference returns None (closure parameters without
    // AST annotation are the canonical case — iterator-element types
    // don't propagate to closure params), the fast-path is skipped
    // and `GetF { field_idx: 0 }` is emitted.  Without this runtime
    // arm, `GetF` on a primitive non-pointer Value null-derefs at
    // the `is_ptr` check below.
    //
    // The semantic is "field 0 of a transparent wrapper IS the
    // wrapped value" — for any primitive Value, returning it as
    // field 0 is the structurally-correct answer.  Higher field
    // indices on primitives still null-deref (no other valid
    // interpretation).
    //
    // Architectural rule: every GetF receiver MUST either be a
    // heap pointer (regular record access path below) OR a
    // primitive Value treated as a transparent-newtype self
    // (field_idx 0 only).  This mirrors the codegen-side
    // `is_transparent_wrapper` fast-path.
    // **T0705 — an Int-tagged BRIDGE ADDRESS is a pointer, not a
    // primitive.** `cbgr_allocate` hands its user pointer back
    // Int-tagged (the T0108 arms in handlers/cbgr.rs say so in as many
    // words), so `(*p).field` on such a value arrived here with
    // `is_ptr() == false` and fell into the transparent-newtype arm
    // below, which answers "field 0 IS the value" — and returned the
    // ADDRESS as the field. That is the source of every "garbage"
    // number in this task's probes: `a_count = 45958390176` was never
    // corruption, it was `0xAB1B8C1E0` printed as an integer.
    //
    // The provenance index decides, exactly as on the write side: an
    // Int whose payload lies inside a LIVE bridge extent is that
    // block's address.
    //
    // TRACED IN BOTH POLARITIES (`VERUM_TRACE_DEREF=1`).  A rescue that
    // reports only its refusals cannot be compared against the case that
    // works, and the case that works is the whole evidence: two methods of
    // one type walk the same array with the same expression, and one of
    // them is recognised here while the other is not.
    let obj_val = if !obj_val.is_ptr() && obj_val.is_int() {
        let addr = obj_val.as_i64() as usize;
        let room = super::cbgr::bridge_extent_room(state, addr);
        if crate::interpreter::env_flags::is_set(
            crate::interpreter::env_flags::Flag::TraceDeref,
        ) {
            eprintln!(
                "[getf-int] addr=0x{:x} field={} extent_room={:?} [{}] in={}",
                addr,
                field_idx,
                room,
                super::cbgr::bridge_extent_miss(state, addr),
                state
                    .call_stack
                    .current_function_name(&state.module)
                    .unwrap_or_default(),
            );
        }
        if room.is_some() {
            Value::from_ptr(addr as *mut u8)
        } else {
            obj_val
        }
    } else {
        obj_val
    };

    // WHY THIS GetF REFUSED (`VERUM_TRACE_DEREF=1`).  `NullPointer` is
    // one name for four different situations — a non-pointer receiver, a
    // nil, a null address, and an Int-tagged bridge address the
    // provenance index did not recognise — and the error text names none
    // of them.  A whole investigation on T1196 read "null dereference" as
    // "the field held zero"; it may equally be an address that is not in
    // `cbgr_bridge_extents`, which is a different defect with a different
    // fix.  The raw word beside the reason separates them.
    let getf_trace = crate::interpreter::env_flags::is_set(
        crate::interpreter::env_flags::Flag::TraceDeref,
    );
    let getf_refused = |why: &str, v: Value| {
        if getf_trace {
            eprintln!(
                "[getf-null] {} field={} raw=0x{:016x} tag={:?} in={}",
                why,
                field_idx,
                v.bits(),
                v.tag(),
                state
                    .call_stack
                    .current_function_name(&state.module)
                    .unwrap_or_default(),
            );
        }
    };

    if !obj_val.is_ptr() {
        if field_idx == 0 {
            state.set_reg(dst, obj_val);
            return Ok(DispatchResult::Continue);
        }
        getf_refused("receiver is not a pointer", obj_val);
        return Err(InterpreterError::NullPointer);
    }
    if obj_val.is_nil() {
        getf_refused("receiver is nil", obj_val);
        return Err(InterpreterError::NullPointer);
    }

    let mut ptr = obj_val.as_ptr::<u8>();
    if ptr.is_null() {
        getf_refused("receiver is a null pointer", obj_val);
        return Err(InterpreterError::NullPointer);
    }

    // Check for CBGR AllocationHeader raw field access.
    // When a pointer points to a tracked CBGR allocation base, fields are
    // packed u32 values (AllocationHeader: generation, size, flags, reserved)
    // with no ObjectHeader prefix.
    if state.cbgr_allocations.contains(&(ptr as usize)) {
        // AllocationHeader is 32 bytes: [size:4][align:4][generation:4][epoch:2][caps:2][type_id:4][flags:4][reserved:8]
        // Validate field_byte_offset to prevent out-of-bounds read on malicious bytecode.
        const CBGR_ALLOC_HEADER_SIZE: usize = 32;
        let field_byte_offset =
            field_idx
                .checked_mul(4)
                .ok_or_else(|| InterpreterError::Panic {
                    message: "field index overflow in CBGR header access".into(),
                })?;
        if field_byte_offset + 4 > CBGR_ALLOC_HEADER_SIZE {
            return Err(InterpreterError::Panic {
                message: format!(
                    "field access out of bounds: offset {} + 4 > allocation header size {}",
                    field_byte_offset, CBGR_ALLOC_HEADER_SIZE
                ),
            });
        }
        // SAFETY: field_byte_offset is bounds-checked against CBGR_ALLOC_HEADER_SIZE above,
        // and ptr is verified to be a tracked CBGR allocation base.
        let u32_val = unsafe { *(ptr.add(field_byte_offset) as *const u32) };
        state.set_reg(dst, Value::from_i64(u32_val as i64));
        return Ok(DispatchResult::Continue);
    }

    // Auto-deref for CBGR Heap allocations (Heap.new(value)):
    // CBGR allocations are [AllocationHeader(32)][Value(8)].
    // The returned pointer is to the data area (after the 32-byte header).
    // If the stored Value is a pointer to a struct, follow it for field access.
    {
        let inner_value = peel_heap_cell(state, Value::from_ptr(ptr));
        if inner_value.is_ptr() && !inner_value.is_nil() {
            let inner_ptr = inner_value.as_ptr::<u8>();
            // `peel_heap_cell` returns its argument unchanged when `ptr` is
            // not a live cell, so an unchanged pointer means "not a cell".
            if inner_ptr != ptr {
                // The inner value is a pointer (e.g., to a struct). Follow it.
                ptr = inner_ptr;
                if ptr.is_null() {
                    return Err(InterpreterError::NullPointer);
                }
            }
        }
        // If the cell boxes a non-pointer (e.g., Int, Float), fall through to
        // read the field at offset (which handles it as a regular object).
    }

    // Auto-deref for interior references produced by `&list[i]` (RefListElement)
    // and similar `cbgr_mutable_ptrs`. These pointers address a List slot that
    // *holds* a Value — typically an object pointer for struct elements.
    // The generic Deref handler already auto-derefs these pointers for `*ref`,
    // but field access (`ref.field`) arrives here and must do the same step:
    // load the Value from the slot and, if it points to a heap object, follow
    // the pointer so the normal header + field read operates on the element.
    // Reproducer: vcs/specs/L0-critical/vbc/struct_layout/ref_to_list_element.vr
    if state.cbgr_mutable_ptrs.contains(&(ptr as usize))
        && (ptr as usize).is_multiple_of(std::mem::align_of::<Value>())
    {
        // SAFETY: `ptr` is tracked in `cbgr_mutable_ptrs`, meaning it was
        // produced by an interior-ref handler that guarantees it addresses
        // a `Value`-aligned slot (List backing store). Alignment verified.
        let inner_value = unsafe { *(ptr as *const Value) };
        if inner_value.is_ptr() && !inner_value.is_nil() {
            ptr = inner_value.as_ptr::<u8>();
            if ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }
        }
    }

    if !state.heap.contains(ptr.cast::<heap::ObjectHeader>()) {
        return Err(InterpreterError::InvalidOperand {
            message: "field receiver has no live object or raw allocation".into(),
        });
    }

    // Auto-deref for a variant wrapper carrying a record payload:
    // Heap objects are stored as variant wrappers where payload[0] is the inner value.
    // When accessing a field on a Heap<T>, we need to unwrap to get the inner T first.
    // SAFETY: Validate pointer alignment before casting to ObjectHeader (requires 4-byte alignment).
    if !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
        return Err(InterpreterError::Panic {
            message: format!(
                "misaligned pointer {:p} for ObjectHeader (requires {}-byte alignment)",
                ptr,
                std::mem::align_of::<heap::ObjectHeader>()
            ),
        });
    }
    // SAFETY: Pointer alignment was verified immediately above, and `ptr`
    // is non-null. All VBC heap objects start with an ObjectHeader, so the
    // cast is layout-compatible. The reference is short-lived.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };

    // **#338: Shared<T> auto-deref for field access**
    //
    // Shared<T> layout: [ObjectHeader][refcount: i64][value: Value].
    // Field access on a Shared<T> carrier is forwarded to the
    // inner T — same auto-deref pattern as method dispatch
    // (method_dispatch.rs:457-560).  Without this, code like
    // `outer.shared_field.inner_field` reads the REFCOUNT slot
    // (field 0 of the Shared object's data section) instead of
    // the inner T's field 0, silently corrupting the read.
    //
    // Pre-fix repro: `BufferPool { state: Shared<BufferPoolState> }`
    // → `pool.state.config.buf_size` reads the Shared refcount
    // instead of the BufferPoolState.config slot.
    // T0107: Shared<T> carrier auto-deref via the ONE shared authority
    // (identical to the write side in handle_set_field so the two can't
    // drift). `ptr` may now point at the inner value; the variant check
    // below re-reads the header from the updated ptr. Shared<Heap<T>> still
    // falls through to the existing variant unwrap.
    ptr = shared_carrier_inner(state, header, ptr)?;

    // SAFETY: aligned live object after Shared/CBGR receiver resolution.
    ptr = unsafe { super::cbgr_helpers::variant_record_inner(ptr) }?;

    // Re-read header AFTER any auto-deref above — the bounds check
    // below uses `header.size`, which must reflect the FINAL `ptr`
    // (post-Shared, post-variant unwrap).  Pre-fix the original
    // single `header` binding (read once before the variant arm)
    // could leave the bounds check operating on the OUTER header's
    // size when the variant arm advanced `ptr`.
    if !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
        return Err(InterpreterError::Panic {
            message: format!(
                "misaligned final pointer {:p} after auto-deref chain",
                ptr,
            ),
        });
    }
    // SAFETY: Final ptr alignment verified immediately above; `ptr`
    // is non-null (every auto-deref arm checks).  All VBC heap
    // objects begin with an ObjectHeader.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };

    // Read field at offset — with bounds check against object data size.
    let field_offset = field_idx
        .checked_mul(std::mem::size_of::<Value>())
        .ok_or_else(|| InterpreterError::Panic {
            message: "field offset overflow".into(),
        })?;
    // Bounds check: verify field_offset + sizeof(Value) fits within the
    // object's data area (header.size bytes). This prevents reading
    // uninitialized memory or out-of-bounds heap data.
    let field_end = field_offset
        .checked_add(std::mem::size_of::<Value>())
        .ok_or_else(|| InterpreterError::Panic {
            message: "field end offset overflow".into(),
        })?;
    if field_end > header.size as usize {
        // Diagnostic: capture backtrace + type info for OOB GetF.
        // Helps localise codegen mis-allocations where the runtime
        // receiver is smaller than the codegen-resolved field index
        // expects.
        let backtrace: Vec<String> = state
            .call_stack
            .iter_rev()
            .take(8)
            .map(|frame| {
                state
                    .module
                    .get_function(frame.function)
                    .and_then(|f| state.module.strings.get(f.name))
                    .map(|s| format!("{}@pc={}", s, frame.pc))
                    .unwrap_or_else(|| format!("?@pc={}", frame.pc))
            })
            .collect();
        let td = state.module.types.iter().find(|t| t.id == header.type_id);
        let type_name = td
            .and_then(|t| state.module.strings.get(t.name))
            .unwrap_or("?");
        // Say WHAT the object actually has. The message already carried the
        // index, the offsets and a backtrace, but a reader still had to go
        // look the type up to learn that the index is impossible — and the
        // whole point of this panic is that the index does not exist.
        let declared_fields: String = match td {
            Some(ty) if !ty.fields.is_empty() => {
                let names: Vec<&str> = ty
                    .fields
                    .iter()
                    .map(|f| state.module.strings.get(f.name).unwrap_or("?"))
                    .collect();
                format!(" — declared fields ({}): [{}]", names.len(), names.join(", "))
            }
            // A Sum type reaching a RECORD field access is not a bounds
            // problem at all — its payload lives in `variants`, so index 2
            // could never exist however large the object were. Say that,
            // because the arithmetic in the first half of this message
            // ("offset 24 exceeds size 16") invites a reader to go looking
            // for a layout bug. Measured on the live case: the T0401
            // `page_roundtrip` panic prints `kind Sum` here, which is the
            // compiler stating that a `match Maybe.Some(x)` binding was
            // never unwrapped.
            Some(ty) if matches!(ty.kind, crate::types::TypeKind::Sum) => format!(
                " — descriptor declares NO fields (kind Sum, {} variant(s)): a RECORD \
                 field access reached a SUM value, so its payload lives in a variant, \
                 not at a field index. Usual cause: a pattern binding that was never \
                 unwrapped, or a receiver that lost its type",
                ty.variants.len()
            ),
            Some(ty) => format!(" — descriptor declares NO fields (kind {:?})", ty.kind),
            // The most informative case in this match, and the one that
            // used to say the least. No descriptor for the id means the
            // object was never CONSTRUCTED — not constructed to a
            // different layout. Measured twice on one line of
            // `core/io/file.vr` (T1192): `unsafe { @zeroed() }` is not a
            // meta-function, so the buffer typed as `Unit` and the FFI
            // received a zero-byte object. Both times the arithmetic in
            // the first half of this message sent a reader after a layout
            // defect — the exact detour the comment on the Sum arm above
            // predicts, in the one arm that did not warn about it.
            //
            // The two numbers also come from DIFFERENT places: `type_id`
            // is read from the runtime object's header, while the field
            // INDEX was fixed at compile time by whichever declaration won
            // name resolution. When the object is empty the index is the
            // only one of the two that carries information — and if two
            // declarations of one name have different field orders, the
            // index says which one won.
            None => " — NO type descriptor for that id, so this object was \
                     never CONSTRUCTED rather than built to a different \
                     layout (an expression that typed as Unit, or a value \
                     of a type that did not resolve). The offsets above \
                     describe an EMPTY object: data size 0 means ABSENT, \
                     not mis-laid. The field index came from compile-time \
                     name resolution, not from this object"
                .to_string(),
        };
        return Err(InterpreterError::Panic {
            message: format!(
                "field access out of bounds: field index {} (offset {}+{} = {}) exceeds object data size {} type_id={} type='{}' backtrace=[{}]{}",
                field_idx,
                field_offset,
                std::mem::size_of::<Value>(),
                field_end,
                header.size,
                header.type_id.0,
                type_name,
                backtrace.join(" <- "),
                declared_fields
            ),
        });
    }
    // SAFETY: `field_offset` is bounds-checked against `header.size` above.
    // `ptr` is a live, aligned heap object. The data area at
    // `OBJECT_HEADER_SIZE + field_offset` contains an initialized Value.
    // T0705 — bridge blocks are HEADERLESS (see the StructFieldAddr twin
    // in ffi_extended.rs): their field slots start at the user pointer.
    // The discriminator is the live-extent index, the same fact
    // `bridge_scalar_slot` uses to decide provenance.
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceGetf) {
        eprintln!(
            "[getf] ptr={:p} idx={} off={} room={:?} hdr_size={:?}",
            ptr,
            field_idx,
            field_offset,
            super::cbgr::bridge_extent_room(state, ptr as usize),
            unsafe { heap::ObjectHeader::try_from_ptr(ptr) }.map(|h| h.size)
        );
    }
    let header_skip = if super::cbgr::bridge_extent_room(state, ptr as usize).is_some() {
        0
    } else {
        heap::OBJECT_HEADER_SIZE
    };
    let data_ptr = unsafe { ptr.add(header_skip + field_offset) as *const Value };
    let value = unsafe { *data_ptr };
    let value = container_backing_out(state, header.type_id, field_idx, value);
    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

/// SetF (0x63) - Set field: obj.field = val
/// If `ptr` points to a `Shared<T>` carrier (TypeId::SHARED), advance past the
/// refcount slot to the inner value's pointer — mirrors the GetF #338 auto-deref.
/// Returns the inner ptr, or the original ptr if not Shared. This is the ONE
/// authority for the Shared read/write auto-deref so `handle_get_field` and
/// `handle_set_field` can never drift: T0107 — SetF lacked this arm, so a
/// `&mut self` write through a Shared carrier landed in the cell (field 0
/// clobbered the refcount) instead of reaching the inner T.
///
/// SAFETY: caller must have verified `ptr` alignment for `ObjectHeader`.
fn shared_carrier_inner(
    // DIAGNOSTIC ONLY.  `state` is read exclusively to name the enclosing
    // function in the `VERUM_TRACE_DEREF` output (T1205); no arm below
    // consults it, so this parameter changes no behaviour — which the
    // unchanged 7/7 acceptance is the evidence for.
    state: &InterpreterState,
    header: &heap::ObjectHeader,
    ptr: *mut u8,
) -> InterpreterResult<*mut u8> {
    // **VERUM_TRACE_DEREF=1** — the FIELD-path twin of the trace in
    // `cbgr.rs::handle_deref`.  T0393 records that a `Shared` carrier is
    // peeled in TWO places and neither knows the other exists; the two
    // traces share one flag so a single run shows both, which is the
    // only way to see them disagree.
    let trace = crate::interpreter::env_flags::is_set(
        crate::interpreter::env_flags::Flag::TraceDeref,
    );
    // WHICH FUNCTION IS ASKING.  T1205's open question is what separates the
    // `GetF`s `Shared.new` performs on the carrier it is building from a
    // user's field read — both see a SHARED-stamped receiver, so the
    // receiver cannot answer.  verum-35's structural hypothesis is that the
    // ENCLOSING FUNCTION can: construction-time firings sit inside a method
    // of `Shared`, a user read never does.  That is measurable here and is
    // measured before anything is written, because the last four attempts on
    // this defect each reached for a mechanism first.
    let asking = if trace {
        state
            .call_stack
            .current()
            .and_then(|f| state.module.get_function(f.function))
            .and_then(|d| state.module.get_string(d.name))
            .unwrap_or("<unknown>")
            .to_string()
    } else {
        String::new()
    };
    if trace {
        // EVERY traced event checks the watchpoint, including the ones about
        // other objects — those are the only events in the interval where the
        // carrier changes, so they are the ones that can name it.
        super::cbgr::shared_watch_check(&format!("getf-peel/{}", asking));
    }
    if trace && header.type_id == TypeId::SHARED {
        // IDENTIFY THE CARRIER, not just the arm.  A run builds several
        // `Shared` objects over one extent; naming which object a peel saw
        // is what separates "this slot changed" from "this is a different
        // object", and the two need opposite fixes.
        eprintln!(
            "[getf-peel] in={} carrier {}",
            asking,
            super::cbgr::dump_object_slots_pub(ptr as *const u8),
        );
        super::cbgr::shared_watch_arm(ptr as *const u8);
    }
    if header.type_id != TypeId::SHARED {
        if trace {
            eprintln!(
                "[getf-peel] in={} declined: type_id={:?} is not SHARED",
                asking, header.type_id,
            );
        }
        return Ok(ptr);
    }
    // SAFETY: SHARED type-id established above; layout per the helper.
    let inner_value = unsafe { shared_cell_inner_value(ptr) };
    if inner_value.is_ptr() && !inner_value.is_nil() {
        let inner = inner_value.as_ptr::<u8>();
        if inner.is_null() {
            return Err(InterpreterError::NullPointer);
        }
        if !(inner as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
            return Err(InterpreterError::Panic {
                message: format!(
                    "misaligned inner pointer {:p} after Shared auto-deref",
                    inner,
                ),
            });
        }
        if trace {
            eprintln!("[getf-peel] in={} peeled to inner object {:p}", asking, inner);
        }
        return Ok(inner);
    }
    if trace {
        // THE ARM THAT ANSWERS WITH THE CARRIER ITSELF.  A field read then
        // lands on slot 0 — the refcount — which is T1202's `1`.
        // WHY THE READ PATH DID NOT ALREADY PEEL THIS.  Reaching this arm at
        // all means `Deref`'s two-hop peel declined for this same carrier —
        // in a healthy run `GetF` never sees a SHARED type_id, because the
        // `Deref` before it has handed over the inner object.  So the useful
        // fact here is not this arm's own verdict but the OTHER path's
        // refusal, which until now was invisible from here.
        eprintln!(
            "[getf-peel] in={} SHARED but inner is not a pointer (tag={:?}) \
             — returning the CARRIER, so the field read hits the refcount; \
             read-path peel says: {}",
            asking,
            unsafe { shared_cell_inner_value(ptr) }.tag(),
            match super::cbgr::shared_inner_cell_result(state, ptr as *mut u8) {
                Ok(slot) => format!("it would have peeled to {:p}", slot),
                Err(why) => why.to_string(),
            },
        );
    }
    Ok(ptr)
}

/// Peel `Shared<T>` carriers from a VALUE, returning the value the
/// outermost carrier ultimately holds.
///
/// The legacy value-level peel for Len, next to the pointer-level
/// [`shared_carrier_inner`] used by GetF/SetF. Both exist because the
/// two kinds of site ask different questions: a field read already
/// holds a pointer and needs the inner POINTER, while an opcode that
/// dispatches on the value's SHAPE — `Len` — must peel before
/// it can ask what shape it has.
///
/// That distinction is what the pointer-only peel got wrong: it fired
/// for `Shared<List<Int>>`, because a list is a heap pointer, and did
/// nothing for a carrier whose inner value is NaN-boxed inline. A small
/// string is exactly that, so `Shared.new("hello").len()` measured the
/// CARRIER — two slots, `[rc][inner]` — and answered a constant 2 for
/// every text.
///
/// The loop rather than a single peel is for `Shared<Shared<T>>`, wrong
/// for the same reason one level up. It is bounded because a malformed
/// carrier could otherwise point at itself.
fn peel_shared_value(mut val: Value) -> Value {
    for _ in 0..16 {
        if !val.is_ptr() || val.is_nil() {
            break;
        }
        let p = val.as_ptr::<u8>();
        if p.is_null() {
            break;
        }
        // SAFETY: non-null heap pointer; `ref_or_stub` tolerates a
        // non-object target by returning a stub header, whose type_id
        // is not SHARED, so the loop stops.
        let carrier = unsafe { heap::ObjectHeader::ref_or_stub(p) };
        if carrier.type_id != TypeId::SHARED {
            break;
        }
        // SAFETY: SHARED type-id established.
        val = unsafe { shared_cell_inner_value(p) };
    }
    val
}

/// Read the inner `Value` stored in a `Shared<T>` carrier cell.
/// Shared layout: `[ObjectHeader][rc:i64 @ slot0][inner:Value @ slot1]` —
/// the ONE layout authority for Shared auto-deref, shared by
/// [`shared_carrier_inner`] (GetF/SetF, T0107) and the deep-equality
/// path (T0273: `Shared<T> == Shared<T>` must compare inner values, not
/// `[rc][inner]` cells whose refcounts differ).
///
/// SAFETY: caller must have established that `ptr` is a live,
/// `TypeId::SHARED`-stamped heap object; `Shared.new(...)` initializes
/// slot1 as the inner Value.
pub(super) unsafe fn shared_cell_inner_value(ptr: *const u8) -> Value {
    // **KNOWN WRONG, AND KEPT (T1202)** — see the twin in
    // `cbgr.rs::shared_inner_cell` for the full record.  Index 1 is right
    // only for the interpreter's own `[refcount][value]` cell, whose
    // constructor was retired (T1159).  Reading the LAST slot instead was
    // tried and MEASURED: it changed the answer from 1 to 2 and fixed
    // nothing, so the wrapped value sits in no position of this object and a
    // third index would be a third guess.  `VERUM_TRACE_DEREF=1` prints what
    // this receives.
    let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
    unsafe { *data_ptr.add(1) }
}

pub(in super::super) fn handle_set_field(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (obj, field_idx, val) = read_operand_group(state, decode_set_field)?;
    set_field(state, obj, field_idx, val)
}

/// Shared by ordinary dispatch and the checked cursor region. The caller
/// publishes the end of the operands before the first failure is possible.
pub(super) fn set_field(
    state: &mut InterpreterState,
    obj: Reg,
    field_idx: usize,
    val: Reg,
) -> InterpreterResult<DispatchResult> {
    super::super::super::autodiff_record::reject_hessian_store(state, val);

    // Retain the actual write authority while resolving the receiver. A field
    // ticket is a checked Value slot, not an ObjectHeader or an untracked
    // interior pointer; the reader and writer use the same receiver resolver.
    let receiver = super::cbgr_helpers::resolve_receiver_place(
        state, state.get_reg(obj),
    )?.into_record(state)?;
    receiver.require_write()?;
    let obj_val = receiver.value;

    let field_offset = field_idx.checked_mul(std::mem::size_of::<Value>())
        .ok_or_else(|| InterpreterError::InvalidOperand { message: "field offset overflow".into() })?;
    if let Some(slot) = super::cbgr_helpers::raw_record_field_slot(state, obj_val, field_offset)? {
        // SAFETY: the complete aligned field lies inside a live allocation.
        unsafe { slot.write(state.get_reg(val)); }
        return Ok(DispatchResult::Continue);
    }

    if !obj_val.is_ptr() || obj_val.is_nil() {
        return Err(InterpreterError::NullPointer);
    }

    let mut ptr = obj_val.as_ptr::<u8>();
    if ptr.is_null() {
        return Err(InterpreterError::NullPointer);
    }

    // Auto-deref for CBGR Heap allocations (Heap.new(value)):
    // Same logic as GetF - follow pointer through CBGR data area to inner struct.
    {
        let header_addr = (ptr as usize).wrapping_sub(32);
        if state.cbgr_allocations.contains(&header_addr) {
            // SAFETY: See handle_get_field CBGR auto-deref — `ptr` is the
            // data area of a CBGR allocation whose first slot is a Value.
            let inner_value = unsafe { *(ptr as *const Value) };
            if inner_value.is_ptr() && !inner_value.is_nil() {
                ptr = inner_value.as_ptr::<u8>();
                if ptr.is_null() {
                    return Err(InterpreterError::NullPointer);
                }
            }
        }
    }

    if !state.heap.contains(ptr.cast::<heap::ObjectHeader>()) {
        return Err(InterpreterError::InvalidOperand {
            message: "field receiver has no live object or raw allocation".into(),
        });
    }

    // Auto-deref for a variant wrapper carrying a record payload
    // SAFETY: Validate pointer alignment before casting to ObjectHeader (requires 4-byte alignment).
    if !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
        return Err(InterpreterError::Panic {
            message: format!(
                "misaligned pointer {:p} for ObjectHeader (requires {}-byte alignment)",
                ptr,
                std::mem::align_of::<heap::ObjectHeader>()
            ),
        });
    }
    // SAFETY: See handle_get_field — alignment verified above, `ptr` is a
    // live heap object, and all objects begin with ObjectHeader.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    // T0107: Shared<T> carrier auto-deref — was MISSING on the write side, so a
    // `&mut self` write through a Shared carrier landed in the cell (field 0
    // clobbered the refcount) instead of reaching the inner T. ONE authority
    // with the reader (handle_get_field) so the two sides cannot drift.
    ptr = shared_carrier_inner(state, header, ptr)?;
    // SAFETY: aligned live object after Shared/CBGR receiver resolution.
    ptr = unsafe { super::cbgr_helpers::variant_record_inner(ptr) }?;
    // T0107: re-read the header AFTER the variant deref so the bounds check
    // below validates against the INNER object's size — the write side
    // previously used the stale OUTER header (the read side re-reads; the
    // write side did not, a latent under-/over-check).
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };

    if header.flags.contains(heap::ObjectFlags::NATIVE_ITERATOR) {
        return Err(InterpreterError::InvalidOperand { message: "SetF cannot write VM iterator state".into() });
    }
    let value = state.get_reg(val);
    let field_offset = field_idx
        .checked_mul(std::mem::size_of::<Value>())
        .ok_or_else(|| InterpreterError::Panic {
            message: "field offset overflow".into(),
        })?;
    // Bounds check: verify field fits within the object's data area.
    // This prevents writing to arbitrary memory locations via malformed bytecode.
    let field_end = field_offset
        .checked_add(std::mem::size_of::<Value>())
        .ok_or_else(|| InterpreterError::Panic {
            message: "field end offset overflow".into(),
        })?;
    if field_end > header.size as usize {
        // Diagnostic context — capture the call-stack tail and a
        // window of bytecode around the offending PC so the panic
        // message points at the actual user-side function rather
        // than a bare offset.  Key for triaging mis-shaped record
        // allocations (e.g. an intercept returning Unit where the
        // codegen expected a multi-field record), where the failing
        // SetField is far from the wrong-shape allocation site.
        let backtrace: Vec<String> = state
            .call_stack
            .iter_rev()
            .take(8)
            .map(|frame| {
                state
                    .module
                    .get_function(frame.function)
                    .and_then(|f| state.module.get_string(f.name))
                    .map(|s| format!("{}@pc={}", s, frame.pc))
                    .unwrap_or_else(|| format!("?@pc={}", frame.pc))
            })
            .collect();
        let type_name = state
            .module
            .types
            .iter()
            .find(|t| t.id == header.type_id)
            .and_then(|t| state.module.get_string(t.name))
            .unwrap_or("?");
        return Err(InterpreterError::Panic {
            message: format!(
                "field write out of bounds: field index {} (offset {}+{} = {}) \
                 exceeds object data size {} type_id={} type='{}' backtrace=[{}]",
                field_idx,
                field_offset,
                std::mem::size_of::<Value>(),
                field_end,
                header.size,
                header.type_id.0,
                type_name,
                backtrace.join(" <- ")
            ),
        });
    }
    // SAFETY: `field_offset` is bounds-checked against `header.size` above.
    // `ptr` is a live, aligned, mutable heap object.
    let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE + field_offset) as *mut Value };
    unsafe { *data_ptr = value };
    Ok(DispatchResult::Continue)
}

/// FATREF-ELEM-READ-1: THE FatRef slice element-read authority.
/// `reserved` carries the element size — 0 = NaN-boxed `Value`,
/// 1/2/4/8 = raw widths read little-endian and ZERO-extended (u8/u16/
/// u32 semantics; a sign-extending reader corrupts `[UInt32; N]`
/// lookup tables like CRC32 — Issue #2). Unknown sizes fall back to
/// the Value shape. Callers: `GetE`'s FatRef branch and `IterNext`'s
/// `ITER_TYPE_FATREF_SLICE` arm — index and iteration paths share this
/// single dispatch so they CANNOT drift.
///
/// SAFETY contract: `idx` must be `< fat_ref.len()` (both callers
/// bounds-check) and `fat_ref.ptr()` non-null (checked by callers).
pub(in super::super) fn fat_ref_read_element(
    fat_ref: &crate::value::FatRef,
    idx: usize,
) -> Value {
    let base_ptr = fat_ref.ptr();
    match fat_ref.reserved {
        0 => unsafe { *(base_ptr as *const Value).add(idx) },
        1 => Value::from_i64(unsafe { *base_ptr.add(idx) } as i64),
        2 => {
            let p = unsafe { base_ptr.add(idx * 2) as *const u16 };
            Value::from_i64(unsafe { std::ptr::read_unaligned(p) } as i64)
        }
        4 => {
            let p = unsafe { base_ptr.add(idx * 4) as *const u32 };
            Value::from_i64(unsafe { std::ptr::read_unaligned(p) } as i64)
        }
        8 => {
            let p = unsafe { base_ptr.add(idx * 8) as *const i64 };
            Value::from_i64(unsafe { std::ptr::read_unaligned(p) })
        }
        // SAFETY: the producer tagged the physical float format, and the caller
        // checked this index against the slice's element count.
        0x84 => Value::from_f64(f64::from(unsafe { base_ptr.cast::<f32>().add(idx).read_unaligned() })),
        0x88 => Value::from_f64(unsafe { base_ptr.cast::<f64>().add(idx).read_unaligned() }),
        _ => unsafe { *(base_ptr as *const Value).add(idx) },
    }
}

/// Write-side twin of `fat_ref_read_element` — ONE authority for every
/// stride-honouring store through a FatRef slice (#53 char_extended
/// leg; SET_E-FATREF's shape). `reserved` semantics identical to the
/// read side: 0 = NaN-boxed Value slot, 1/2/4/8 = raw truncating store.
pub(in super::super) fn fat_ref_write_element(
    fat_ref: &crate::value::FatRef,
    idx: usize,
    value: Value,
) {
    let base_ptr = fat_ref.ptr();
    match fat_ref.reserved {
        0 => unsafe { *(base_ptr as *mut Value).add(idx) = value },
        1 => unsafe { *base_ptr.add(idx) = value.as_i64() as u8 },
        2 => {
            let p = unsafe { base_ptr.add(idx * 2) as *mut u16 };
            unsafe { std::ptr::write_unaligned(p, value.as_i64() as u16) }
        }
        4 => {
            let p = unsafe { base_ptr.add(idx * 4) as *mut u32 };
            unsafe { std::ptr::write_unaligned(p, value.as_i64() as u32) }
        }
        8 => {
            let p = unsafe { base_ptr.add(idx * 8) as *mut i64 };
            unsafe { std::ptr::write_unaligned(p, value.as_i64()) }
        }
        // SAFETY: these format tags describe one float at this checked index.
        0x84 => unsafe { base_ptr.cast::<f32>().add(idx).write_unaligned(value.as_f64() as f32) },
        0x88 => unsafe { base_ptr.cast::<f64>().add(idx).write_unaligned(value.as_f64()) },
        _ => unsafe { *(base_ptr as *mut Value).add(idx) = value },
    }
}

/// GetE may encounter references on either side of a Shared carrier.
/// Re-resolve each exposed value with the ordinary read authority. Do not
/// re-read a register after checking it or reuse a borrow across instructions.
pub(super) fn index_receiver(state: &InterpreterState, mut value: Value) -> InterpreterResult<Value> {
    for depth in 0..=16 {
        value = super::cbgr_helpers::resolve_receiver_place(state, value)?.value;
        if !value.is_regular_ptr() {
            return Ok(value);
        }
        let owner = value.as_ptr::<heap::ObjectHeader>();
        if !state.heap.contains(owner) {
            return Err(InterpreterError::InvalidOperand {
                message: "GetE requires a live collection owner".into(),
            });
        }
        // SAFETY: exact membership establishes the aligned live header.
        let header = unsafe { &*owner };
        if header.type_id != TypeId::SHARED {
            return Ok(value);
        }
        if depth == 16 {
            break;
        }
        value = shared_index_value(state, owner.cast(), header)?;
    }
    Err(InterpreterError::InvalidOperand {
        message: "GetE Shared chain is cyclic or exceeds its depth limit".into(),
    })
}

/// A two-slot VM carrier has an inline payload. A source Shared instead
/// carries the allocation address and its generation/epoch snapshot.
fn shared_index_value(
    state: &InterpreterState,
    owner: *mut u8,
    header: &heap::ObjectHeader,
) -> InterpreterResult<Value> {
    use crate::interpreter::state::SourceHeapSlot;
    use crate::value::{Capabilities, ThinRef};
    use std::mem::size_of;

    let invalid = || InterpreterError::InvalidOperand {
        message: "GetE requires an initialized Shared payload".into(),
    };
    if !header.is_valid() || header.flags.contains(heap::ObjectFlags::VARIANT) {
        return Err(invalid());
    }
    if header.size as usize == 2 * size_of::<Value>() {
        // SAFETY: exact managed two-slot carrier checked by index_receiver.
        return Ok(unsafe { shared_cell_inner_value(owner) });
    }
    if header.size as usize != 3 * size_of::<Value>() {
        return Err(invalid());
    }
    let payload = super::cbgr::shared_inner_cell_result(state, owner).map_err(|_| invalid())?;
    let base = payload.wrapping_sub(crate::shared_payload::VALUE_SLOT) as usize;
    // SAFETY: exact managed membership and three complete carrier slots.
    let [address, generation, epoch] = unsafe {
        owner.add(heap::OBJECT_HEADER_SIZE).cast::<[Value; 3]>().read()
    };
    let exact_address = if address.is_regular_ptr() {
        Some(address.as_ptr::<u8>() as usize)
    } else {
        address.try_as_u128_bits().and_then(|n| usize::try_from(n).ok())
    };
    if exact_address != Some(base)
        || !matches!(state.source_heap_slots.get(&base), Some(SourceHeapSlot::Shared(Some(_))))
    {
        return Err(invalid());
    }
    let snapshot = ThinRef::new(
        base as *mut u8,
        generation.try_as_u128_bits().and_then(|n| u32::try_from(n).ok()).ok_or_else(invalid)?,
        epoch.try_as_u128_bits().and_then(|n| u16::try_from(n).ok()).ok_or_else(invalid)?,
        Capabilities::READ_ONLY,
    );
    let caps = super::cbgr_helpers::bridge_reference_capabilities(state, snapshot)?;
    if !caps.has(Capabilities::READ) {
        return Err(InterpreterError::CapabilityDenied {
            required: u64::from(Capabilities::READ),
            actual: u64::from(caps.0),
        });
    }
    // SAFETY: the bridge resolver bounded this aligned slot, its snapshot
    // is live and the owning family still records an initialized payload.
    Ok(unsafe { payload.read() })
}

/// Raw views may refer to caller-owned storage outside the interpreter.
/// When the bridge knows the allocation, its live generation and remaining
/// physical extent constrain the whole view, including interior pointers.
#[inline]
pub(super) fn check_raw_index_view(
    state: &InterpreterState,
    data: *mut u8,
    len: u64,
    stride: usize,
    op: &'static str,
) -> InterpreterResult<()> {
    if len == 0 {
        return Ok(());
    }
    if data.is_null() {
        return Err(InterpreterError::NullPointer);
    }
    let address = data.addr();
    let bytes = usize::try_from(len)
        .ok()
        .and_then(|n| n.checked_mul(stride))
        .filter(|&n| n <= isize::MAX as usize && address.checked_add(n).is_some())
        .ok_or_else(|| InterpreterError::InvalidOperand {
            message: format!("{op} slice byte extent overflow"),
        })?;
    if !state.cbgr_bridge_extents.is_empty()
        && let Some((base, size)) = super::cbgr::bridge_projection_extent(state, address)?
        && bytes > size - (address - base)
    {
        return Err(InterpreterError::InvalidOperand {
            message: format!("{op} slice exceeds its bridge allocation extent"),
        });
    }
    Ok(())
}

/// Call after readable_slice_access, directly or via resolve_receiver_place.
/// Issued array slices have already been bounded by their live owner. For
/// raw slices, check the physical extent once per uninterrupted read.
#[inline]
pub(super) fn check_raw_fat_view(
    state: &InterpreterState,
    view: &crate::value::FatRef,
    op: &'static str,
) -> InterpreterResult<()> {
    if view.offset != 0 || view.is_empty() {
        return Ok(());
    }
    // Unknown formats use the Value fallback in fat_ref_read_element
    // and SliceGet. They cannot claim a shorter stride.
    let stride = match view.reserved {
        1 | 2 | 4 | 8 | 0x84 | 0x88 => view.slice_element_size(),
        _ => {
            if !view.ptr().addr().is_multiple_of(align_of::<Value>()) {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("{op} requires aligned Value slots"),
                });
            }
            size_of::<Value>()
        }
    };
    check_raw_index_view(state, view.ptr(), view.len(), stride, op)
}

/// GetE (0x64) - Get element: dst = arr[idx]
pub(in super::super) fn handle_get_index(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, arr, idx) = read_reg3(state)?;
    get_index(state, dst, arr, idx)
}

pub(super) fn get_index(
    state: &mut InterpreterState,
    dst: Reg,
    arr: Reg,
    idx: Reg,
) -> InterpreterResult<DispatchResult> {
    let arr_val = index_receiver(state, state.get_reg(arr))?;
    if state.heap.projection_len(arr_val)?.is_some() {
        let value = state
            .heap
            .read_projected_index(arr_val, state.get_reg(idx).as_i64() as usize)?;
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }

    // Handle FatRef (slice) indexing first - FatRef also passes is_ptr() so check this before
    if arr_val.is_fat_ref() {
        // (element read shared with IterNext via fat_ref_read_element)
        let fat_ref = arr_val.as_fat_ref();
        let raw_idx_val = state.get_reg(idx);
        let idx_val = raw_idx_val.as_i64() as usize;
        let len = fat_ref.len() as usize;

        // Bounds check
        if idx_val >= len {
            return Err(InterpreterError::Panic {
                message: format!(
                    "Slice index out of bounds: index {} but length is {}",
                    idx_val, len
                ),
            });
        }

        check_raw_fat_view(state, &fat_ref, "GetE")?;

        // Element read via the ONE FatRef element authority (shared
        // with IterNext's FATREF_SLICE arm — index and iteration paths
        // cannot drift).
        let element = fat_ref_read_element(&fat_ref, idx_val);
        state.set_reg(dst, element);
        return Ok(DispatchResult::Continue);
    }

    // BYTE_SLICE byte view (ARCH-P5): typed arm reading through the
    // raw `{ptr, len}` payload.  Placed AFTER the reference auto-deref
    // so both a direct byte-view value and a `&view` CBGR/thin ref
    // land here, and BEFORE the generic heap-object path — the payload
    // words are NOT NaN-boxed element Values.  Two index shapes:
    //   * Int — bounds-checked raw byte read (`text.as_bytes()[i]`).
    //   * Range object — re-slice producing a NEW BYTE_SLICE view
    //     `{ptr + start, end - start}` (`bytes[a..b]`), mirroring the
    //     CbgrExtended SliceSubslice semantics.
    if let Some((base, len)) = heap::value_as_byte_slice(&arr_val) {
        let idx_raw = state.get_reg(idx);
        if idx_raw.is_int() {
            let idx_val = idx_raw.as_i64();
            if idx_val < 0 || (idx_val as u64) >= len {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "Slice index out of bounds: index {} but length is {}",
                        idx_val, len
                    ),
                });
            }
            check_raw_index_view(state, base, len, 1, "GetE")?;
            // SAFETY: bounds-checked above; the view addresses `len`
            // bytes at `base` (never-null producer contract).
            let byte = unsafe { *base.add(idx_val as usize) };
            state.set_reg(dst, Value::from_i64(byte as i64));
            return Ok(DispatchResult::Continue);
        }
        // Range index: `[ObjectHeader][start][end][inclusive]` RANGE object.
        if idx_raw.is_regular_ptr() {
            let idx_ptr = idx_raw.as_ptr::<u8>();
            if unsafe { heap::ObjectHeader::try_type_id(idx_ptr) } == Some(TypeId::RANGE) {
                let range_data =
                    unsafe { idx_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let start = unsafe { *range_data }.as_i64().max(0) as u64;
                let mut end = unsafe { *range_data.add(1) }.as_i64().max(0) as u64;
                let inclusive = unsafe { *range_data.add(2) };
                if inclusive.is_bool() && inclusive.as_bool() {
                    end += 1;
                }
                if start > end || end > len {
                    return Err(InterpreterError::Panic {
                        message: format!(
                            "Index out of bounds: slice [{}..{}] exceeds length {}",
                            start, end, len
                        ),
                    });
                }
                check_raw_index_view(state, base, len, 1, "GetE")?;
                // SAFETY: `start <= len` verified above.
                let new_ptr = unsafe { base.add(start as usize) };
                let obj = state.heap.alloc_byte_slice(new_ptr, end - start)?;
                state.record_allocation();
                state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
                return Ok(DispatchResult::Continue);
            }
        }
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "GetE: byte-slice index must be Int or Range, got tag={:?}",
                idx_raw.tag()
            ),
        });
    }

    if arr_val.is_nil() {
        return Err(InterpreterError::NullPointer);
    }
    if !arr_val.is_regular_ptr() {
        // Transparent newtype access: .0 on a scalar value returns the value itself.
        let idx_val = state.get_reg(idx);
        if idx_val.is_int() && idx_val.as_i64() == 0 {
            state.set_reg(dst, arr_val);
            return Ok(DispatchResult::Continue);
        }
        let backtrace: Vec<String> = state
            .call_stack
            .iter_rev()
            .take(8)
            .map(|frame| {
                state
                    .module
                    .get_function(frame.function)
                    .and_then(|f| state.module.strings.get(f.name))
                    .map(|s| format!("{}@pc={}", s, frame.pc))
                    .unwrap_or_else(|| format!("?@pc={}", frame.pc))
            })
            .collect();
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "GetE: expected pointer in R{}, got tag={:?} backtrace=[{}]",
                arr.0,
                arr_val.tag(),
                backtrace.join(" <- ")
            ),
        });
    }
    let ptr = arr_val.as_ptr::<u8>();
    if ptr.is_null() {
        return Err(InterpreterError::NullPointer);
    }

    // Check if this is a List (3 Values = len, cap, backing_ptr), byte array, or Value array
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let header_size = header.size as usize;
    // eprintln!("[DEBUG GetE] ptr={:p}, type_id={:?}, size={}", ptr, header.type_id, header_size);

    // Check for Map first (index may not be an integer)
    if header.type_id == TypeId::MAP {
        // Map index read: map[key] → delegate to map lookup
        let key = state.get_reg(idx);
        let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
        let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
        if capacity == 0 {
            state.set_reg(dst, Value::unit());
            return Ok(DispatchResult::Continue);
        }
        let entries_val = unsafe { *header_ptr.add(2) };
        if !entries_val.is_regular_ptr() {
            return Err(InterpreterError::NullPointer);
        }
        let entries_ptr = entries_val.as_ptr::<u8>();
        let entries_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
        let hash = value_hash(key, state);
        let mut map_idx = hash % capacity;
        let start_idx = map_idx;
        loop {
            let entry_key = unsafe { *entries_data.add(map_idx * 2) };
            if entry_key.is_vacant_hash_key() {
                state.set_reg(dst, Value::unit());
                break;
            }
            if value_eq(entry_key, key, state) {
                let entry_val = unsafe { *entries_data.add(map_idx * 2 + 1) };
                state.set_reg(dst, entry_val);
                break;
            }
            map_idx = (map_idx + 1) % capacity;
            if map_idx == start_idx {
                state.set_reg(dst, Value::unit());
                break;
            }
        }
    } else {
        // Check if index is a Range object (for slicing: arr[start..end])
        let idx_val = state.get_reg(idx);
        let is_range = idx_val.is_regular_ptr() && {
            let idx_ptr = idx_val.as_ptr::<u8>();
            !idx_ptr.is_null() && {
                let idx_header = unsafe { heap::ObjectHeader::ref_or_stub(idx_ptr) };
                idx_header.type_id == TypeId::RANGE
            }
        };

        if is_range {
            // Range indexing: arr[start..end] → create a new array with slice elements
            let idx_ptr = idx_val.as_ptr::<u8>();
            let range_data =
                unsafe { (idx_ptr as *const u8).add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let start_val = unsafe { *range_data };
            let end_val = unsafe { *range_data.add(1) };
            let inclusive_val = unsafe { *range_data.add(2) };

            let start = start_val.as_i64() as usize;
            let mut end = end_val.as_i64() as usize;
            if inclusive_val.is_bool() && inclusive_val.as_bool() {
                end += 1;
            }

            // Determine element count of the source array
            let element_count = if header.type_id.is_list_like() {
                // LIST and BYTE_LIST share the 3-Value-header shape;
                // `len` is at slot 0 in both layouts.
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                (unsafe { (*data_ptr).as_i64() }) as usize
            } else if header.type_id == TypeId::U8 {
                header_size
            } else {
                header_size / std::mem::size_of::<Value>()
            };

            // Bounds check
            if start > element_count || end > element_count || start > end {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "Index out of bounds: slice [{}..{}] exceeds length {}",
                        start, end, element_count
                    ),
                });
            }

            let slice_len = end - start;

            if header.type_id == TypeId::U8 {
                let new_obj = state.heap.alloc(TypeId::U8, slice_len)?;
                state.record_allocation();
                let src = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE + start) };
                let dst_data =
                    unsafe { (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) };
                unsafe {
                    std::ptr::copy_nonoverlapping(src, dst_data, slice_len);
                }
                state.set_reg(dst, Value::from_ptr(new_obj.as_ptr() as *mut u8));
            } else if header.type_id == TypeId::LIST {
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let backing = state
                    .heap
                    .backing_view(value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
                    .data;
                let new_obj = state.heap.alloc_array(TypeId::ARRAY, slice_len)?;
                state.record_allocation();
                let dst_data = unsafe {
                    (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                };
                for i in 0..slice_len {
                    let elem = unsafe {
                        *((backing as *const u8).add(
                            (start + i) * std::mem::size_of::<Value>(),
                        ) as *const Value)
                    };
                    unsafe {
                        *dst_data.add(i) = elem;
                    }
                }
                state.set_reg(dst, Value::from_ptr(new_obj.as_ptr() as *mut u8));
            } else if header.type_id == TypeId::BYTE_LIST {
                // Range-slice of a packed-byte list — produce a new
                // packed-byte list with the same layout discipline.
                let src_header_ptr =
                    unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let src_backing = state
                    .heap
                    .backing_view(value_as_addr(unsafe { *src_header_ptr.add(2) }) as *mut u8)
                    .data;

                // Allocate the new packed backing of `slice_len` bytes,
                // tagged with TypeId::BYTE_LIST so the GC / CBGR scan
                // skips Value-marking.
                let new_backing_cap = slice_len.max(16);
                let new_backing =
                    state.heap.alloc(TypeId::BYTE_LIST, new_backing_cap)?;
                state.record_allocation();
                let new_backing_data =
                    unsafe { (new_backing.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) };
                if slice_len > 0 {
                    let src_data = unsafe { src_backing.add(start) };
                    unsafe {
                        std::ptr::copy_nonoverlapping(src_data, new_backing_data, slice_len);
                    }
                }

                // Allocate the new BYTE_LIST header.
                let new_obj = state
                    .heap
                    .alloc(TypeId::BYTE_LIST, 3 * std::mem::size_of::<Value>())?;
                state.record_allocation();
                let new_data_ptr = unsafe {
                    (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                };
                unsafe {
                    *new_data_ptr = Value::from_i64(slice_len as i64);
                    *new_data_ptr.add(1) = Value::from_i64(new_backing_cap as i64);
                    *new_data_ptr.add(2) =
                        Value::from_ptr(new_backing.as_ptr() as *mut u8);
                }
                state.set_reg(dst, Value::from_ptr(new_obj.as_ptr() as *mut u8));
            } else {
                let new_obj = state.heap.alloc_array(TypeId::ARRAY, slice_len)?;
                state.record_allocation();
                let src_data = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let dst_data = unsafe {
                    (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                };
                for i in 0..slice_len {
                    unsafe {
                        *dst_data.add(i) = *src_data.add(start + i);
                    }
                }
                state.set_reg(dst, Value::from_ptr(new_obj.as_ptr() as *mut u8));
            }
        } else if header.type_id.is_list_like() {
            super::list_storage::get_index(state, dst, arr_val, idx_val)?;
        } else {
            // Non-range: index must be an integer
            let index = idx_val.as_i64();

            if let Some((stride, _is_float)) =
                heap::typed_array_element_spec(header.type_id)
            {
                // TYPED-ARRAY-ITER-1 unification: the six per-width
                // read legs collapsed onto the ONE element authority
                // shared with the iterator protocol
                // (`heap::typed_array_element{_spec,}`) — geometry and
                // decode can no longer drift between indexed reads and
                // iteration.
                let element_count = header_size / stride;
                if index < 0 || index as usize >= element_count {
                    return Err(InterpreterError::IndexOutOfBounds {
                        index,
                        length: element_count,
                    });
                }
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) };
                // SAFETY: bounds-checked against header_size/stride above.
                let element = unsafe {
                    heap::typed_array_element(header.type_id, data_ptr, index as usize)
                }
                .expect("spec matched above");
                state.set_reg(dst, element);
            } else {
                // Array/Tuple - elements are stored directly in the object data
                let element_count = header_size / std::mem::size_of::<Value>();

                if index < 0 || index as usize >= element_count {
                    return Err(InterpreterError::IndexOutOfBounds {
                        index,
                        length: element_count,
                    });
                }

                let elem_offset = index as usize * std::mem::size_of::<Value>();
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE + elem_offset) };
                let value = unsafe { *(data_ptr as *const Value) };
                state.set_reg(dst, value);
            }
        } // end non-range
    }
    Ok(DispatchResult::Continue)
}

/// SetE (0x65) - Set element: arr[idx] = val
pub(in super::super) fn handle_set_index(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (arr, idx, val) = read_reg3(state)?;
    set_index(state, arr, idx, val)
}

pub(super) fn set_index(
    state: &mut InterpreterState,
    arr: Reg,
    idx: Reg,
    val: Reg,
) -> InterpreterResult<DispatchResult> {
    super::super::super::autodiff_record::reject_hessian_store(state, val);

    let place = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(arr))?;
    if state.heap.projection_len(place.value)?.is_some() {
        state.heap.write_projected_index(
            place.value,
            state.get_reg(idx).as_i64() as usize,
            state.get_reg(val),
            place.capabilities,
        )?;
        return Ok(DispatchResult::Continue);
    }

    // Auto-dereference CBGR register-based references, same as GET_E.
    let arr_val = state.get_reg(arr);
    use super::super::handlers::cbgr_helpers::{
        decode_cbgr_ref as decode_cbgr_ref2, is_cbgr_ref as is_cbgr_ref2,
    };
    // SET_E-FATREF-1: FatRef (slice) writes FIRST — the exact mirror of
    // `handle_get_index`'s FatRef read branch, honoring the `reserved`
    // elem-size tag (0 = NaN-boxed Value, 1/2/4/8 = raw little-int).
    // Pre-fix SET_E had NO FatRef branch at all: a FatRef also passes
    // `is_ptr()`, so `buf[i] = v` through a `&mut [Int]` slice fell into
    // the header-probing object path, read the FatRef struct bytes as an
    // ObjectHeader, and stored NaN-BOXED Values where the elem_size=8
    // read path expects RAW i64 — `Char.encode_utf16`'s `buf[0] = code`
    // wrote box bits that read back as 0x7FF9_…_0041 (audit text/text
    // §Z4; read/write representation asymmetry is a kernel-soundness
    // class, so the write side must consult the SAME tag the read side
    // does).
    {
        let target = if is_cbgr_ref2(&arr_val) {
            let (abs_index, _gen) = decode_cbgr_ref2(arr_val);
            state.registers.get_absolute(abs_index)
        } else {
            arr_val
        };
        if target.is_fat_ref() {
            let fat = target.as_fat_ref();
            let idx_val = state.get_reg(idx).as_i64();
            let len = fat.len() as i64;
            if idx_val < 0 || idx_val >= len {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "Slice index out of bounds: index {} but length is {}",
                        idx_val, len
                    ),
                });
            }
            let base_ptr = fat.ptr();
            if base_ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }
            place.require_write()?;
            fat_ref_write_element(&fat, idx_val as usize, state.get_reg(val));
            state.heap.advance_epoch();
            return Ok(DispatchResult::Continue);
        }
    }
    let arr_val = if is_cbgr_ref2(&arr_val) {
        let (abs_index, _gen) = decode_cbgr_ref2(arr_val);
        state.registers.get_absolute(abs_index)
    } else if arr_val.is_thin_ref() {
        let thin_ref = state.heap.thin_ref(arr_val)?;
        if thin_ref.ptr.is_null() {
            return Err(InterpreterError::NullPointer);
        }
        unsafe { *(thin_ref.ptr as *const Value) }
    } else if arr_val.is_ptr()
        && !arr_val.is_nil()
        && state
            .cbgr_mutable_ptrs
            .contains(&(arr_val.as_ptr::<u8>() as usize))
    {
        // **Task #24 — interior-field-ref auto-deref for SetIdx**.
        // Mirrors `handle_get_index`: `&record.field` lowers to
        // `Value::from_ptr(field_ptr)` tracked in `cbgr_mutable_ptrs`.
        // Writes through `&self.list_field[i] = v` need the same deref
        // or they corrupt the parent record's header memory.
        unsafe { *(arr_val.as_ptr::<Value>()) }
    } else {
        arr_val
    };

    let ptr = checked_collection_ptr(arr_val, "array/list/map pointer", "SetE")?;

    let value = state.get_reg(val);

    // Check if this is a List (3 Values = len, cap, backing_ptr), byte array, or Value array
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let header_size = header.size as usize;

    // Check for Map first (index may not be an integer)
    if header.type_id == TypeId::MAP {
        let key = state.get_reg(idx);
        super::flat_map::insert(state, arr_val, key, value, true)?;
    } else {
        // Non-map: index must be an integer
        let index = state.get_reg(idx).as_i64();

        if let Some((stride, _is_float)) = heap::typed_array_element_spec(header.type_id) {
            // TYPED-ARRAY-ITER-1 unification, write dual — see the
            // read-side comment in `handle_get_index`.
            let element_count = header_size / stride;
            if index < 0 || index as usize >= element_count {
                return Err(InterpreterError::IndexOutOfBounds {
                    index,
                    length: element_count,
                });
            }
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) };
            // SAFETY: bounds-checked against header_size/stride above.
            unsafe {
                heap::typed_array_store_element(header.type_id, data_ptr, index as usize, value)
            }
            .expect("spec matched above");
        } else if header.type_id == TypeId::LIST {
            // List layout: [len: Value, cap: Value, backing_ptr: Value]
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let len = unsafe { (*data_ptr).as_i64() } as usize;
            let backing = state
                .heap
                .backing_view(value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
                .data;
            if index < 0 || index as usize >= len {
                return Err(InterpreterError::IndexOutOfBounds { index, length: len });
            }
            let elem_offset = index as usize * std::mem::size_of::<Value>();
            let data_ptr = unsafe { backing.add(elem_offset) };
            unsafe { *(data_ptr as *mut Value) = value };
        } else if header.type_id == TypeId::BYTE_LIST {
            // BYTE_LIST: write the value's low byte into the packed
            // backing.  Mirrors the LIST branch but with 1-byte
            // element stride.
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let len = unsafe { (*data_ptr).as_i64() } as usize;
            let backing = state
                .heap
                .backing_view(value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
                .data;
            if index < 0 || index as usize >= len {
                return Err(InterpreterError::IndexOutOfBounds { index, length: len });
            }
            let elem_ptr =
                unsafe { backing.add(index as usize) };
            unsafe { *(elem_ptr as *mut u8) = (value.as_i64() & 0xFF) as u8 };
        } else {
            // Array/Tuple - elements are stored directly
            let element_count = header_size / std::mem::size_of::<Value>();
            if index < 0 || index as usize >= element_count {
                return Err(InterpreterError::IndexOutOfBounds {
                    index,
                    length: element_count,
                });
            }
            let elem_offset = index as usize * std::mem::size_of::<Value>();
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE + elem_offset) };
            unsafe { *(data_ptr as *mut Value) = value };
        }
    }
    Ok(DispatchResult::Continue)
}

/// Len (0x66) - Get array/list length: dst = arr.len()
/// How many times the peel loop in `handle_array_len` may go round.
/// Four covers every shape the tree produces — a `Shared` carrier
/// holding a guard holding a reference is three — and a bound is
/// cheaper than trusting that no wrapper ever wraps a wrapper.
const PEEL_PASSES: usize = 4;

/// One `Deref` hop for the `Len` opcode: when `val` is a heap object
/// whose type declares `<Type>.deref`, call it and return what it
/// yields. Returns `val` unchanged otherwise, and when the hop does not
/// move the value.
fn deref_wrapper_once(state: &mut InterpreterState, val: Value) -> InterpreterResult<Value> {
    if !val.is_regular_ptr() || val.is_nil() {
        return Ok(val);
    }
    let ptr = val.as_ptr::<u8>();
    if ptr.is_null() {
        return Ok(val);
    }
    let Some(tid) = (unsafe { heap::ObjectHeader::try_type_id(ptr) }) else {
        return Ok(val);
    };
    // A builtin container is never a wrapper; skip the registry work on
    // the hot path.
    if tid.is_semantic_type() {
        return Ok(val);
    }
    let Some(name) = state
        .module
        .get_type(tid)
        .and_then(|td| state.module.strings.get(td.name))
        .map(|n| n.rsplit('.').next().unwrap_or(n).to_string())
    else {
        return Ok(val);
    };
    let Some(fid) = state.module.find_function_by_name(&format!("{name}.deref")) else {
        return Ok(val);
    };
    let inner = super::super::call_function_sync(state, fid, &[val])?;
    Ok(if inner == val { val } else { inner })
}

pub(in super::super) fn handle_array_len(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let arr = read_reg(state)?;
    // Native code uses the static hint. The VM has the live carrier identity.
    let type_hint = read_u8(state)?;

    let mut val = state.get_reg(arr);

    // PEEL TO THE THING BEING MEASURED, as a loop rather than a
    // sequence of one-shot steps.
    //
    // The steps were sequential — cbgr-ref, then ThinRef, then tracked
    // interior pointer, then `Shared` carrier — and each ran once, in
    // that order. That is enough while every wrapper sits outside every
    // reference, and a DEREF WRAPPER breaks the assumption from both
    // sides: `MutexGuard<T>.deref` hands back `&self.mutex.data`, a
    // REFERENCE, so peeling the wrapper produces a value that needs the
    // earlier steps again.
    //
    // Why the wrapper has to be peeled here at all: measured as itself
    // it answers its own field count, and that number is PLAUSIBLE.
    // `Mutex<Deque<Int>>` holding three elements, reached through a
    // `Shared` field, answered `len() = 1` — the guard declares one
    // field (`mutex`), the fall-through arm below divides its 8-byte
    // payload by `sizeof(Value)`, and 1 is a length a caller believes.
    // The same program WITHOUT the `Shared` hop answers 3, because
    // there the receiver arriving here is already the deque. The opcode
    // cannot tell those apart by inspecting the number it produced.
    //
    // The wrapper question is the registry's, not a list of type names
    // — "does this type declare `deref`?" — the same question the
    // method dispatcher's one-hop Deref walk asks. The loop is bounded
    // and stops as soon as a pass changes nothing, so a `deref` that
    // answers itself costs one extra pass and nothing else.
    for _ in 0..PEEL_PASSES {
        let before = val;

        // CBGR register-based reference: decode and dereference.
        if is_cbgr_ref(&val) {
            let (abs_index, _generation) = decode_cbgr_ref(val);
            val = state.registers.get_absolute(abs_index);
        }

        if let Some(len) = state.heap.projection_len(val)? {
            state.set_reg(dst, Value::from_i64(len as i64));
            return Ok(DispatchResult::Continue);
        }

        // ThinRef points to a Value in memory (e.g. a variant field).
        if val.is_thin_ref() {
            let thin_ref = state.heap.thin_ref(val)?;
            if thin_ref.ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }
            val = unsafe { *(thin_ref.ptr as *const Value) };
        }

        // A CBGR-tracked interior pointer addresses a Value, not an
        // ObjectHeader (the `GetVariantDataRef` shape).
        if val.is_ptr() && !val.is_nil() {
            let ptr_addr = val.as_ptr::<u8>() as usize;
            if state.cbgr_mutable_ptrs.contains(&ptr_addr) {
                val = unsafe { *(ptr_addr as *const Value) };
            }
        }

        // `Shared<T>` carriers, at the VALUE level — see
        // `peel_shared_value` for what the pointer-level peel further
        // down could not reach.
        val = peel_shared_value(val);

        // And one `Deref` hop, last, because it is the step that can
        // hand back something the steps above still have to peel.
        val = deref_wrapper_once(state, val)?;

        if val == before {
            break;
        }
    }

    // Handle small strings: return byte length directly from NaN-boxed value
    if val.is_small_string() {
        let ss = val.as_small_string();
        state.set_reg(dst, Value::from_i64(ss.len() as i64));
        return Ok(DispatchResult::Continue);
    }

    // Handle FatRef (slices): get length from metadata
    if val.is_fat_ref() {
        let fat_ref = val.as_fat_ref();
        state.set_reg(dst, Value::from_i64(fat_ref.len() as i64));
        return Ok(DispatchResult::Continue);
    }

    // Legacy StringIds are unsigned 32-bit indices. An unrelated scalar
    // must not wrap into the string table or be interpreted as an address.
    if let Some(id) = val.try_as_i64().and_then(|i| u32::try_from(i).ok())
        && let Some(s) = state.module.get_string(crate::types::StringId(id))
    {
        state.set_reg(dst, Value::from_i64(s.len() as i64));
        return Ok(DispatchResult::Continue);
    }
    if !val.is_regular_ptr() {
        return Err(InterpreterError::TypeMismatch {
            expected: "collection or text",
            got: "non-collection value",
            operation: "Len",
        });
    }

    let ptr = val.as_ptr::<u8>();
    if ptr.is_null() {
        return Err(InterpreterError::NullPointer);
    }

    // A `Shared<T>` carrier answers for the value it holds, here as
    // everywhere else. `xs.len()` compiles to this opcode directly — it
    // never becomes a method call, so the auto-deref the method
    // dispatcher performs never ran. The carrier is a two-slot cell
    // (`[header][rc][inner]`), so `Shared.new(list).len()` answered a
    // constant 2 for every list: a plausible number, reported by nothing.
    //
    // The peel itself now happens ABOVE, on the Value, so that a carrier
    // holding a NaN-boxed inner (a small string) is peeled too. This
    // call stays as the alignment check for a pointer-shaped inner —
    // `shared_carrier_inner` returns `ptr` unchanged once the header is
    // no longer SHARED, which after the loop above it never is.
    let ptr = {
        let carrier_header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
        shared_carrier_inner(state, carrier_header, ptr)?
    };

    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let header_size = header.size as usize;

    // Heuristic: If the type_id is very large or the size is unreasonable,
    // this might be a pointer to a Value (reference), not an ObjectHeader.
    // Try dereferencing as a Value and recursively getting its length.
    if header.type_id.0 > 0x8000 || header_size > 1_000_000_000 {
        // This looks like a reference to a Value, not an ObjectHeader
        let inner_val = unsafe { *(ptr as *const Value) };
        if inner_val.is_small_string() {
            let ss = inner_val.as_small_string();
            state.set_reg(dst, Value::from_i64(ss.len() as i64));
            return Ok(DispatchResult::Continue);
        } else if inner_val.is_ptr() && !inner_val.is_nil() {
            // Recursively get length from the inner value — canonical
            // TEXT record (ARCH-P5 final leg): len is record field 1.
            if let Some((_p, len)) = heap::value_as_text_record(&inner_val) {
                state.set_reg(dst, Value::from_i64(len as i64));
                return Ok(DispatchResult::Continue);
            }
        }
    }

    let length = if header.type_id == TypeId::U8 {
        // Byte array - size is the length
        header_size
    } else if header.type_id == TypeId::U16 {
        header_size / 2
    } else if header.type_id == TypeId::U32 {
        header_size / 4
    } else if header.type_id == TypeId::U64 {
        header_size / 8
    } else if header.type_id == TypeId::F64 {
        // 64-bit float array (TYPED-ARRAY-FLOAT-1, #28) — 8-byte elements.
        // Explicit rather than relying on the `sizeof(Value)` fall-through.
        header_size / 8
    } else if header.type_id == TypeId::F32 {
        // 32-bit float array — 4-byte elements (the fall-through would
        // divide by sizeof(Value)=8 and report half the true length).
        header_size / 4
    } else if header.type_id == TypeId::BYTE_SLICE {
        // BYTE_SLICE byte view (ARCH-P5): `{ptr: i64, len: i64}` raw
        // payload — len is slot 1.  `text.as_bytes().len()`.
        // SAFETY: header TypeId proves the 16-byte raw payload shape.
        let (_p, len) = unsafe { heap::byte_slice_payload(ptr) };
        len as usize
    } else if header.type_id.is_list_like() {
        // LIST and BYTE_LIST share the [len, cap, backing_ptr] header
        // shape — both read len from slot 0 of the header data.
        let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
        let len = (unsafe { (*data_ptr).as_i64() }) as usize;
        len
    } else if header.type_id == TypeId::MAP || header.type_id == TypeId::SET
        || (!header.type_id.is_builtin() && !header.type_id.is_semantic_type()
            && state.module.declared_runtime_carrier(header.type_id) == Some(WellKnownType::Map))
    {
        // A map literal and the source Map constructor share the count slot.
        // The source constructor allocates with its declaration's local ID.
        if header_size < std::mem::size_of::<Value>() {
            return Err(InterpreterError::InvalidOperand {
                message: "collection has no entry-count slot".into(),
            });
        }
        // SAFETY: the carrier identity establishes slot 0 and its allocation
        // has at least one aligned Value after the header.
        let count = unsafe { *ptr.add(heap::OBJECT_HEADER_SIZE).cast::<Value>() };
        count.try_as_i64().and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| InterpreterError::InvalidOperand {
                message: "collection entry count must be a nonnegative Int".into(),
            })?
    } else if header.type_id == crate::types::TypeId::TEXT {
        // Canonical heap Text record `{ptr, len, cap}` (ARCH-P5 final
        // leg — the `[len:u64][bytes…]` legacy layout is retired):
        // byte length is record field 1.
        // SAFETY: TEXT header established; producers guarantee the
        // record payload contract.
        match unsafe { heap::text_record_payload(ptr) } {
            Some((_p, len)) => len,
            None => 0,
        }
    } else if header.type_id == TypeId::CHANNEL {
        // A channel has no builtin length here. `TypeId::CHANNEL` tags
        // the stdlib's own `Channel<T>` record, whose slot 0 is an
        // `AtomicInt` — reading it as an i64 is what the retired 5-slot
        // intrinsic did. `ch.len()` must lower to the stdlib
        // `Channel.len` body (`WellKnownType::requires_builtin_len`
        // deliberately excludes Channel, so it does); reaching `Len`
        // with a channel means some other emission site forced the
        // opcode, and a plausible wrong number is worse than a stop.
        return Err(InterpreterError::Panic {
            message: "`Len` reached a Channel: Tier 0 has no builtin \
                      channel layout — `ch.len()` must compile to the \
                      stdlib `Channel.len` body, not to the `Len` opcode"
                .to_string(),
        });
    } else if header.type_id == TypeId::DEQUE {
        // Deque layout: [data, head, len, cap] — read len (field 2)
        let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
        (unsafe { (*data_ptr.add(2)).as_i64() }) as usize
    } else if type_hint == WellKnownType::Map.len_type_hint() {
        return Err(InterpreterError::InvalidOperand {
            message: "Map length requires its declared runtime carrier".into(),
        });
    } else {
        // Array/Tuple - elements stored directly, size / sizeof(Value)
        header_size / std::mem::size_of::<Value>()
    };

    state.set_reg(dst, Value::from_i64(length as i64));
    Ok(DispatchResult::Continue)
}

/// NewG (0x61) - Allocate generic type (T6748).
/// Wire format (authoritative in `bytecode.rs`):
///   `[0x61, dst: reg, type_id: varint(u32), type_arg_count: varint, type_args: reg * count]`
/// Field layout is resolved exclusively from `module.resolve_new_generic_layout`
/// (never read from the stream and never guessed from `type_arg_count`).
pub(in super::super) fn handle_new_generic(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let type_id_raw = read_varint(state)?;
    let type_id = u32::try_from(type_id_raw)
        .map(TypeId)
        .map_err(|_| InterpreterError::InvalidOperand {
            message: "NewG type_id exceeds u32 range".into(),
        })?;
    let type_arg_count_raw = read_varint(state)?;
    let type_arg_count = usize::try_from(type_arg_count_raw).map_err(|_| {
        InterpreterError::InvalidOperand {
            message: "NewG type_arg_count exceeds usize".into(),
        }
    })?;

    // Consume every encoded type-argument register so PC advances to the exact
    // boundary of the following instruction (including wide 2-byte registers).
    let reg_count = state
        .call_stack
        .current()
        .map(|f| f.reg_count)
        .unwrap_or(0);
    for _ in 0..type_arg_count {
        let arg_reg = read_reg(state)?;
        if arg_reg.0 >= reg_count {
            return Err(InterpreterError::InvalidRegister {
                reg: arg_reg,
                frame_size: reg_count,
            });
        }
    }

    let field_count = state
        .module
        .resolve_new_generic_layout(type_id, type_arg_count)
        .map_err(|message| InterpreterError::InvalidOperand {
            message: message.into(),
        })?;

    let size = field_count.max(1) * std::mem::size_of::<Value>();
    let obj = state.heap.alloc(type_id, size)?;
    state.record_allocation();

    state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
    Ok(DispatchResult::Continue)
}

mod growth;
pub(in crate::interpreter) use growth::{Growth, Locals};

/// NewList (0x68) - Create new list
pub(in super::super) fn handle_new_list(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    // Wire format: opcode + dst + varint(capacity_hint).
    // capacity_hint == 0 → runtime default; non-zero → pre-allocate.
    let capacity_hint = read_varint(state)? as usize;

    // List layout: [len: Value, cap: Value, backing_ptr: Value]
    let cap: usize = if capacity_hint > 0 { capacity_hint } else { 16 };

    let obj = state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();
    let data_ptr = unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };

    // Allocate backing array
    let backing = state.heap.alloc_array(TypeId::LIST, cap)?;
    state.record_allocation();

    // Initialize list: len=0, cap, backing_ptr
    unsafe {
        *data_ptr = Value::from_i64(0); // len
        *data_ptr.add(1) = Value::from_i64(cap as i64); // cap
        *data_ptr.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8); // backing_ptr
    }

    // Both fresh allocations have committed. A failed construction must
    // leave a previous temporary in the destination untouched.
    let retired = Locals::overwriting(state, dst);
    state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
    state.transient.growth = Growth::issue(state, dst, cap, &obj, &backing);
    if state.transient.growth.is_none() {
        Locals::builder(state, dst, cap, &obj, &backing, retired);
    }
    if state.transient.growth.is_none() && state.call_stack.depth() > 1 {
        Locals::return_candidate(state, dst, cap, &obj, &backing);
    }
    Ok(DispatchResult::Continue)
}

/// ListPush (0x69) - Push value to list.
///
/// Dispatches on the list's `TypeId`:
///   * `TypeId::LIST` — canonical 8-byte-Value-per-element backing.
///   * `TypeId::BYTE_LIST` — packed 1-byte-per-element backing
///     (red-team §4 fix).  Value's low byte is written directly.
/// Validate that a collection operand is a live non-null regular pointer before
/// extracting its raw address (T0379).
#[inline]
fn checked_collection_ptr(
    val: Value,
    expected: &'static str,
    operation: &'static str,
) -> InterpreterResult<*mut u8> {
    if val.is_nil() {
        return Err(InterpreterError::NullPointer);
    }
    if !val.is_regular_ptr() {
        return Err(InterpreterError::TypeMismatch {
            expected,
            got: "non-pointer",
            operation,
        });
    }
    let ptr = val.as_ptr::<u8>();
    if ptr.is_null() {
        return Err(InterpreterError::NullPointer);
    }
    Ok(ptr)
}

pub(in super::super) fn handle_list_push(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let list_reg = read_reg(state)?;
    let val_reg = read_reg(state)?;
    super::super::super::autodiff_record::reject_hessian_store(state, val_reg);

    let ptr = checked_collection_ptr(state.get_reg(list_reg), "List pointer", "ListPush")?;

    let value = state.get_reg(val_reg);

    // Distinguish canonical LIST from packed BYTE_LIST so the
    // backing-array stride is right.  Both layouts share the same
    // 3-Value header `[len, cap, backing_ptr]`.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let is_byte_list = header.type_id == TypeId::BYTE_LIST;
    let elem_size = if is_byte_list {
        std::mem::size_of::<u8>()
    } else {
        std::mem::size_of::<Value>()
    };

    // Read list header
    let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let len = unsafe { (*data_ptr).as_i64() } as usize;
    let cap = unsafe { (*data_ptr.add(1)).as_i64() } as usize;
    let mut backing_ptr = state
        .heap
        .backing_view(value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
        .data;

    if len == 0 && !is_byte_list && state.transient.growth.is_some()
        && Growth::fill(state, list_reg, value, cap, backing_ptr).is_some()
    {
        return Ok(DispatchResult::Continue);
    }

    let mut replacement = None;
    if len >= cap {
        // Grow list: double capacity (minimum 16)
        let new_cap = if cap == 0 { 16 } else { cap * 2 };

        // Allocate new backing array. For canonical LIST the backing
        // type tag has historically been TypeId::UNIT; for BYTE_LIST
        // we tag the backing with TypeId::BYTE_LIST so the GC / CBGR
        // scan recognises the packed-byte shape and skips Value-marking.
        let new_backing = if is_byte_list {
            state.heap.alloc(TypeId::BYTE_LIST, new_cap)?
        } else {
            state.heap.alloc_array(TypeId::UNIT, new_cap)?
        };
        state.record_allocation();
        let new_backing_ptr = new_backing.as_ptr() as *mut u8;

        // Copy existing elements
        if len > 0 {
            let old_data = backing_ptr;
            let new_data = unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) };
            unsafe {
                std::ptr::copy_nonoverlapping(old_data, new_data, len * elem_size);
            }
        }

        // Update list header with new capacity and backing pointer
        unsafe {
            *data_ptr.add(1) = Value::from_i64(new_cap as i64);
            *data_ptr.add(2) = Value::from_ptr(new_backing_ptr);
        }

        if !is_byte_list {
            replacement = Some((backing_ptr, new_backing));
        }
        backing_ptr = unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) };
    }

    // Write value to backing array.
    if is_byte_list {
        let elem_ptr =
            unsafe { backing_ptr.add(len * elem_size) };
        unsafe { *elem_ptr = (value.as_i64() & 0xFF) as u8 };
    } else {
        let elem_ptr = unsafe {
            backing_ptr.add(len * elem_size) as *mut Value
        };
        unsafe { *elem_ptr = value };
    }

    // Update length
    unsafe { *data_ptr = Value::from_i64((len + 1) as i64) };

    // The normal allocation, copy, element store and both header updates
    // have all committed. A fault before this point cannot retire storage.
    if let Some((old, new)) = replacement
        && let Some(permit) = state.transient.growth.take()
    {
        state.transient.growth = permit.replaced(state, list_reg, len, cap, old, &new);
    }

    Ok(DispatchResult::Continue)
}

/// ListPop (0x6A) - Pop value from list.
///
/// Dispatches on `TypeId::LIST` (canonical Value-per-element) vs
/// `TypeId::BYTE_LIST` (packed byte) to read the right stride.
pub(in super::super) fn handle_list_pop(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let list_reg = read_reg(state)?;

    let owner = state.get_reg(list_reg);
    let ptr = checked_collection_ptr(owner, "List pointer", "ListPop")?;
    if let Some(value) = super::list_storage::take_private_last(state, owner) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }

    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let is_byte_list = header.type_id == TypeId::BYTE_LIST;

    // Read list header
    let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let len = unsafe { (*data_ptr).as_i64() } as usize;

    if len == 0 {
        state.set_reg(dst, Value::unit());
        return Ok(DispatchResult::Continue);
    }

    let backing_ptr = state

        .heap

        .backing_view(value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)

        .data;

    // Read last element with the right stride for the layout.
    let value = if is_byte_list {
        let elem_ptr =
            unsafe { backing_ptr.add(len - 1) };
        Value::from_i64(unsafe { *elem_ptr } as i64)
    } else {
        let elem_ptr = unsafe {
            backing_ptr.add((len - 1) * std::mem::size_of::<Value>())
                as *const Value
        };
        unsafe { *elem_ptr }
    };

    // Update length
    unsafe { *data_ptr = Value::from_i64((len - 1) as i64) };

    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

/// Header access for keys and field reads requires an allocator-owned object.
/// A pointer field can instead be a raw buffer or a reference; its payload
/// bytes never establish a heap-object representation.
fn managed_object_header(v: Value, state: &InterpreterState) -> Option<&heap::ObjectHeader> {
    if !v.is_regular_ptr() {
        return None;
    }
    let ptr = v.as_ptr::<heap::ObjectHeader>();
    if !state.heap.contains(ptr) {
        return None;
    }
    // SAFETY: this allocator owns the live ObjectHeader at ptr.
    Some(unsafe { &*ptr })
}

fn key_is_heap_text(v: Value, state: &InterpreterState) -> bool {
    managed_object_header(v, state).is_some()
        && super::string_helpers::is_heap_string(&v)
}

/// Detect whether a value is a heap-allocated variant object.
/// Variants live at type IDs:
///   * `0x8000+tag` (synthetic, untyped MakeVariant)
///   * canonical `MAYBE` / `RESULT` / `ORDERING` identities (typed)
///
/// Both layouts begin with the canonical `(tag:u32, field_count:u32)`
/// pair at `VARIANT_TAG_OFFSET` followed by `field_count` `Value`
/// payload slots.  Used by `value_hash` / `value_eq` to switch from
/// pointer-bit hashing/equality (which silently de-dedups two
/// semantically-equal variants like `Some(1)` allocated separately)
/// to tag+payload-recursive hashing/equality.
#[inline]
fn variant_layout(v: &Value, state: &InterpreterState) -> Option<(*const u8, u32, u32)> {
    let header = managed_object_header(*v, state)?;
    let ptr = v.as_ptr::<u8>();
    let type_id = header.type_id.0;
    let is_well_known = type_id == crate::types::TypeId::MAYBE.0
        || type_id == crate::types::TypeId::RESULT.0
        || type_id == TypeId::ORDERING.0;
    let is_synthetic = verum_common::layout::is_synthetic_variant_type_id(type_id);
    if !is_well_known && !is_synthetic {
        return None;
    }
    // Bounds: the data section must be large enough for the
    // `(tag:u32, field_count:u32)` pair = 8 bytes.  `header.size`
    // is the DATA-section size (not total object size), so a
    // 1-payload variant has data size 8 (tag+fc) + 8 (payload Value)
    // = 16 bytes; a 0-payload variant has data size 8.
    if header.size < 8 {
        return None;
    }
    let (tag, field_count) = unsafe { heap::variant_header_pair(ptr) };
    if field_count as usize > (header.size as usize - 8) / std::mem::size_of::<Value>() {
        return None;
    }
    Some((ptr, tag, field_count))
}

/// A plain record is established by a tracked allocation and its declared
/// TypeKind, never by the numeric shape of an address or a type-id range.
/// General equality shares the semantic field-count authority with this path.
fn record_layout(v: Value, state: &InterpreterState) -> Option<(*const u8, u32, usize, u32)> {
    let header = managed_object_header(v, state)?;
    // These canonical runtime bands carry native representations. A stdlib
    // declaration may describe the same type without describing that storage
    // (for example Shared's native [refcount, value] carrier). The same band
    // authority excludes native objects from declared-record drop glue.
    if header.type_id.is_semantic_type() || header.type_id.is_meta_type() {
        return None;
    }
    let ptr = v.as_ptr::<u8>();
    let fields = super::string_helpers::record_field_count(state, header)?;
    Some((ptr, header.type_id.0, fields, header.size))
}

/// Compute hash for a Value using FNV-1a.
/// For heap-allocated strings (>6 bytes), hashes the string content
/// rather than the pointer address to ensure consistent hashing.
/// For variant heap objects (Maybe / Result / Ordering / any
/// synthetic-tagged sum-type variant), hashes the tag + payload
/// values recursively so two semantically-equal variants allocated
/// at different addresses produce the same hash. Declared records hash their
/// nominal type identity and semantic fields, excluding allocator padding.
#[inline]
pub(crate) fn value_hash(v: Value, state: &InterpreterState) -> usize {
    value_hash_depth(v, state, 0)
}

// A bounded traversal also supports recursive records without unbounded Rust
// recursion. Equality uses the same cutoff and identity fallback at that depth.
const MAX_KEY_DEPTH: usize = 64;

fn value_hash_depth(v: Value, state: &InterpreterState, depth: usize) -> usize {
    const FNV_OFFSET: u64 = 0xcbf29ce484222325;
    const FNV_PRIME: u64 = 0x100000001b3;

    if depth >= MAX_KEY_DEPTH {
        return v.to_bits() as usize;
    }

    // **Variant fast-path** (closes `Set<Maybe<T>>` / `Set<Result<T>>`
    // / `Map<Maybe<T>, _>` dedup-and-lookup class).  Pre-fix the bit-
    // pattern fall-through hashed two distinct `Some(1)` allocations
    // to different values because their pointer bits differed —
    // every duplicate insert landed in a fresh slot and every
    // `contains(&Some(1))` produced a slot miss.
    //
    // Architectural rule: variant equality is structural (tag +
    // payload), so the value-hash MUST be structural too —
    // otherwise the (hash, eq) pair violates the equivalence
    // contract that Map/Set's bucket walk depends on.
    if let Some((ptr, tag, field_count)) = variant_layout(&v, state) {
        let mut hash = FNV_OFFSET;
        // Mix in a variant discriminator so variants don't collide
        // with integers / strings.
        hash ^= 0xCE;
        hash = hash.wrapping_mul(FNV_PRIME);
        // Tag bytes (4)
        for byte in tag.to_le_bytes() {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(FNV_PRIME);
        }
        // Field count bytes (4) — mixes in arity so unit / tuple /
        // record variants with the same tag don't collide.
        for byte in field_count.to_le_bytes() {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(FNV_PRIME);
        }
        // Payload values share the record-key recursion bound and
        // identity fallback, including recursive variant/record graphs.
        for i in 0..(field_count as usize) {
            let inner = unsafe { heap::variant_payload(ptr, i) };
            let inner_hash = value_hash_depth(inner, state, depth + 1) as u64;
            // Mix inner hash byte-wise to spread bits through FNV-1a.
            for byte in inner_hash.to_le_bytes() {
                hash ^= byte as u64;
                hash = hash.wrapping_mul(FNV_PRIME);
            }
        }
        return hash as usize;
    }

    // For heap strings, hash the actual string bytes, not the pointer.
    // A heap Text is the canonical `{ptr, len, cap}` record (ARCH-P5
    // final leg); a BYTE_SLICE byte view carries `{ptr, len}` raw
    // slots.  Both classify as `is_heap_string`, so resolve the byte
    // range through the matching typed reader.
    if key_is_heap_text(v, state) {
        let ptr = v.as_ptr::<u8>();
        let (bytes_ptr, len): (*const u8, usize) =
            if let Some((p, l)) = heap::value_as_byte_slice(&v) {
                (p as *const u8, l as usize)
            } else {
                // SAFETY: `is_heap_string` established a TEXT header;
                // producers guarantee the record payload contract.
                match unsafe { heap::text_record_payload(ptr) } {
                    Some((p, l)) => (p, l),
                    None => (std::ptr::null(), 0),
                }
            };
        let mut hash = FNV_OFFSET;
        // Mix in a string discriminator so strings don't collide with ints
        hash ^= 0xFF;
        hash = hash.wrapping_mul(FNV_PRIME);
        if !bytes_ptr.is_null() {
            for i in 0..len {
                let byte = unsafe { *bytes_ptr.add(i) };
                hash ^= byte as u64;
                hash = hash.wrapping_mul(FNV_PRIME);
            }
        }
        return hash as usize;
    }

    // For small strings, hash the content bytes (not the tag bits)
    if v.is_small_string() {
        let ss = v.as_small_string();
        let s = ss.as_str();
        let mut hash = FNV_OFFSET;
        hash ^= 0xFF;
        hash = hash.wrapping_mul(FNV_PRIME);
        for byte in s.as_bytes() {
            hash ^= *byte as u64;
            hash = hash.wrapping_mul(FNV_PRIME);
        }
        return hash as usize;
    }

    // Boxed ints (|v| >= 2^47) store a global-table INDEX in their bits, not the
    // value, so two equal large ints created at different times have different
    // bits. Hash by the decoded value so a map lookup on a large-int key hits
    // (inline ints — |v| < 2^47 — encode the value in their bits directly and
    // are handled by the raw-bits path below; the two ranges are disjoint, so
    // there is no cross-encoding collision).
    if v.is_boxed_int() {
        let n = v.as_i64();
        let mut hash = FNV_OFFSET;
        for byte in n.to_le_bytes() {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(FNV_PRIME);
        }
        return hash as usize;
    }

    if let Some((ptr, type_id, field_count, _)) = record_layout(v, state) {
        let mut hash = FNV_OFFSET;
        for byte in [0xCD].into_iter().chain(type_id.to_le_bytes())
            .chain((field_count as u64).to_le_bytes())
        {
            hash ^= byte as u64;
            hash = hash.wrapping_mul(FNV_PRIME);
        }
        for i in 0..field_count {
            // SAFETY: record_layout bounds declared fields by the tracked
            // allocation's payload; record slots contain initialized Values.
            let field = unsafe { *ptr.add(heap::OBJECT_HEADER_SIZE).cast::<Value>().add(i) };
            for byte in (value_hash_depth(field, state, depth + 1) as u64).to_le_bytes() {
                hash ^= byte as u64;
                hash = hash.wrapping_mul(FNV_PRIME);
            }
        }
        return hash as usize;
    }

    // For all other values, hash the raw bits
    let bits = v.to_bits();
    let mut hash = FNV_OFFSET;
    for byte in bits.to_le_bytes() {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash as usize
}

/// Check if two Values are equal for map key comparison.
/// Text compares by content across inline and heap representations.
/// For variant heap objects, compares tag + payload values recursively
/// so two semantically-equal variants allocated at different addresses
/// compare equal — the (hash, eq) contract that `value_hash` requires.
/// Declared record keys use the same field-count authority as general equality.
#[inline]
pub(crate) fn value_eq(a: Value, b: Value, state: &InterpreterState) -> bool {
    value_eq_depth(a, b, state, 0)
}

fn value_eq_depth(a: Value, b: Value, state: &InterpreterState, depth: usize) -> bool {
    // Fast path: identical bits (covers small strings, ints, bools, same-address pointers)
    if a.to_bits() == b.to_bits() {
        return true;
    }

    if depth >= MAX_KEY_DEPTH {
        return false; // The identical-bits case above is the cutoff equality.
    }

    // Boxed ints compare by decoded value, not by their global-table index bits
    // (which differ for equal large ints created at different times) — pairs
    // with the boxed-int arm in `value_hash` so the (hash, eq) contract holds
    // for large-int map keys.
    if a.is_boxed_int() && b.is_boxed_int() {
        return a.as_i64() == b.as_i64();
    }

    // Text storage is not its identity: short Text can also be heap-backed,
    // for example when supplied by a runtime byte producer.
    let a_is_text = a.is_small_string() || key_is_heap_text(a, state);
    let b_is_text = b.is_small_string() || key_is_heap_text(b, state);
    if a_is_text && b_is_text {
        return text_content_eq(&a, &b);
    }

    // **Variant structural equality** (closes `Set<Maybe<T>>` /
    // `Set<Result<T>>` / `Map<Maybe<T>, _>` dedup-and-lookup
    // class — sibling of the `value_hash` variant-layout
    // fast-path).  Two heap variants compare equal iff their type
    // ids, tags, field counts AND each payload Value all compare
    // equal recursively.
    let a_v = variant_layout(&a, state);
    let b_v = variant_layout(&b, state);
    if let (Some((a_ptr, a_tag, a_fc)), Some((b_ptr, b_tag, b_fc))) = (a_v, b_v) {
        // Require type-id parity so e.g. Maybe.None (tag=0) doesn't
        // accidentally compare equal to Result.Ok (tag=0) — both
        // share tag 0 but their parent type ids differ.
        let a_header = unsafe { heap::ObjectHeader::ref_or_stub(a_ptr) };
        let b_header = unsafe { heap::ObjectHeader::ref_or_stub(b_ptr) };
        if a_header.type_id.0 != b_header.type_id.0 {
            return false;
        }
        if a_tag != b_tag || a_fc != b_fc {
            return false;
        }
        for i in 0..(a_fc as usize) {
            let ai = unsafe { heap::variant_payload(a_ptr, i) };
            let bi = unsafe { heap::variant_payload(b_ptr, i) };
            if !value_eq_depth(ai, bi, state, depth + 1) {
                return false;
            }
        }
        return true;
    }

    if let (Some((a_ptr, a_type, a_fields, a_size)), Some((b_ptr, b_type, b_fields, b_size))) =
        (record_layout(a, state), record_layout(b, state))
    {
        if a_type != b_type || a_fields != b_fields || a_size != b_size {
            return false;
        }
        for i in 0..a_fields {
            // SAFETY: both layouts are tracked, declaration-bounded records.
            let a_field = unsafe { *a_ptr.add(heap::OBJECT_HEADER_SIZE).cast::<Value>().add(i) };
            let b_field = unsafe { *b_ptr.add(heap::OBJECT_HEADER_SIZE).cast::<Value>().add(i) };
            if !value_eq_depth(a_field, b_field, state, depth + 1) {
                return false;
            }
        }
        return true;
    }

    false
}

/// Compare Text bytes across inline values, canonical heap records, and byte
/// views. The inline storage stays live until both byte slices are compared.
#[inline]
fn text_content_eq(a: &Value, b: &Value) -> bool {
    let inline_a = a.is_small_string().then(|| a.as_small_string());
    let inline_b = b.is_small_string().then(|| b.as_small_string());
    let a_bytes = if let Some(inline) = &inline_a {
        inline.as_str().as_bytes()
    } else {
        let (ptr, len) = text_value_bytes_and_len(a);
        if len == 0 {
            &[]
        } else if ptr.is_null() {
            return false;
        } else {
            // SAFETY: the caller established a Text/byte-view representation;
            // its producer guarantees len initialized bytes at ptr.
            unsafe { std::slice::from_raw_parts(ptr, len) }
        }
    };
    let b_bytes = if let Some(inline) = &inline_b {
        inline.as_str().as_bytes()
    } else {
        let (ptr, len) = text_value_bytes_and_len(b);
        if len == 0 {
            &[]
        } else if ptr.is_null() {
            return false;
        } else {
            // SAFETY: same representation contract as a_bytes above.
            unsafe { std::slice::from_raw_parts(ptr, len) }
        }
    };
    a_bytes == b_bytes
}

/// Extract (ptr, len) from a heap Text value: the canonical TEXT
/// `{ptr, len, cap}` record or a BYTE_SLICE byte view (ARCH-P5 —
/// the `[len:u64][bytes…]` legacy layout is retired).
#[inline]
fn text_value_bytes_and_len(v: &Value) -> (*const u8, usize) {
    if let Some((p, l)) = heap::value_as_byte_slice(v) {
        return (p as *const u8, l as usize);
    }
    if let Some((p, l)) = heap::value_as_text_record(v) {
        return (p, l);
    }
    (std::ptr::null(), 0)
}

/// NewMap (0x6B) - Create new map with default capacity.
///
/// Format: `NewMap dst`
/// Creates an empty map and stores pointer in dst.
pub(in super::super) fn handle_new_map(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _capacity_hint = read_varint(state)?; // consume capacity varint from bytecode

    // Map header: [count, capacity, entries_ptr]
    const DEFAULT_CAP: usize = verum_common::layout::DEFAULT_COLLECTION_CAPACITY as usize;

    let obj = state
        .heap
        .alloc(TypeId::MAP, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();

    let header_ptr =
        unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };

    // Allocate entries array: capacity * 2 Values (key, value pairs)
    let entries = state.heap.alloc_hash_buckets(DEFAULT_CAP)?;
    state.record_allocation();
    let entries_ptr = entries.as_ptr() as *mut u8;


    // Initialize header: count=0, capacity, entries_ptr
    unsafe {
        *header_ptr = Value::from_i64(0); // count
        *header_ptr.add(1) = Value::from_i64(DEFAULT_CAP as i64); // capacity
        *header_ptr.add(2) = Value::from_ptr(entries_ptr); // entries_ptr
    }

    state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
    Ok(DispatchResult::Continue)
}

/// MapGet (0x6C) - Get value from map.
///
/// Format: `MapGet dst, map, key`
/// Looks up key in map, stores value in dst (or unit if not found).
pub(in super::super) fn handle_map_get(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let map_reg = read_reg(state)?;
    let key_reg = read_reg(state)?;

    let map_ptr = checked_collection_ptr(state.get_reg(map_reg), "Map pointer", "MapGet")?;

    let key = state.get_reg(key_reg);

    // Read map header
    let header_ptr = unsafe { map_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
    if capacity == 0 {
        state.set_reg(dst, Value::from_i64(0));
        return Ok(DispatchResult::Continue);
    }
    let entries_ptr =
        checked_collection_ptr(unsafe { *header_ptr.add(2) }, "Map entries", "MapGet")?;

    let entries_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

    // Linear probing lookup
    let hash = value_hash(key, state);
    let mut idx = hash % capacity;
    let start_idx = idx;

    loop {
        let entry_key = unsafe { *entries_data.add(idx * 2) };

        if entry_key.is_vacant_hash_key() {
            // Empty slot - key not found
            // Return 0 (matching AOT sentinel) for interpreter/AOT consistency
            state.set_reg(dst, Value::from_i64(0));
            return Ok(DispatchResult::Continue);
        }

        if value_eq(entry_key, key, state) {
            // Found key
            let entry_val = unsafe { *entries_data.add(idx * 2 + 1) };
            state.set_reg(dst, entry_val);
            return Ok(DispatchResult::Continue);
        }

        // Linear probe
        idx = (idx + 1) % capacity;
        if idx == start_idx {
            // Full circle - key not found (shouldn't happen with proper load factor)
            state.set_reg(dst, Value::from_i64(0));
            return Ok(DispatchResult::Continue);
        }
    }
}

/// MapSet (0x6D) - Set value in map.
///
/// Format: `MapSet map, key, val`
/// Sets map[key] = val, growing the map if necessary.
pub(in super::super) fn handle_map_set(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let map_reg = read_reg(state)?;
    let key_reg = read_reg(state)?;
    let val_reg = read_reg(state)?;

    let map = state.get_reg(map_reg);
    let key = state.get_reg(key_reg);
    let value = state.get_reg(val_reg);
    super::flat_map::insert(state, map, key, value, true)?;
    Ok(DispatchResult::Continue)
}

/// MapContains (0x6E) - Check if key exists in map.
///
/// Format: `MapContains dst, map, key`
/// Sets dst to true if key exists, false otherwise.
pub(in super::super) fn handle_map_contains(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let map_reg = read_reg(state)?;
    let key_reg = read_reg(state)?;

    let map_ptr = checked_collection_ptr(state.get_reg(map_reg), "Map pointer", "MapContains")?;

    let key = state.get_reg(key_reg);

    // Read map header
    let header_ptr = unsafe { map_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
    if capacity == 0 {
        state.set_reg(dst, Value::from_bool(false));
        return Ok(DispatchResult::Continue);
    }
    let entries_ptr =
        checked_collection_ptr(unsafe { *header_ptr.add(2) }, "Map entries", "MapContains")?;

    let entries_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

    // Linear probing lookup
    let hash = value_hash(key, state);
    let mut idx = hash % capacity;
    let start_idx = idx;

    loop {
        let entry_key = unsafe { *entries_data.add(idx * 2) };

        if entry_key.is_vacant_hash_key() {
            // Empty slot - key not found
            state.set_reg(dst, Value::from_bool(false));
            return Ok(DispatchResult::Continue);
        }

        if value_eq(entry_key, key, state) {
            // Found key
            state.set_reg(dst, Value::from_bool(true));
            return Ok(DispatchResult::Continue);
        }

        // Linear probe
        idx = (idx + 1) % capacity;
        if idx == start_idx {
            // Full circle - key not found
            state.set_reg(dst, Value::from_bool(false));
            return Ok(DispatchResult::Continue);
        }
    }
}

/// What it MEANS to copy a value — the single answer.
///
/// A program can ask for a copy two ways: the `Clone` opcode codegen
/// emits for a value-semantic bind (`let b = a`), and the `.clone()`
/// a program writes by hand. They used to be answered by two separate
/// implementations, and each was wrong where the other was right —
/// the opcode gave a record a fresh object but left a `List` sharing
/// its backing store, while `.clone()` copied a `List`'s spine and
/// handed a record straight back. Which spelling you used decided
/// whether a later write stayed private. Both now route here.
///
/// The contract is ONE LEVEL DEEP, and that depth is not a compromise
/// — it is the same ownership depth reading an element hands out. A
/// copy owns its own object and its own backing store; the values
/// inside are copied bit-wise, so a nested heap element stays shared
/// exactly as `xs[0]` would have shared it.
///
/// Four kinds answer differently, each for a reason of its own:
///
/// * `Shared<T>` bumps its refcount and returns the SAME carrier
///   (SHARED-CLONE-IDENTITY-1, T0107). Forking the cell would give
///   the copy a private inner value, and every later write through
///   it would be lost to the original.
/// * Containers copy their SPINE — the header slots plus a fresh
///   backing array (T0499). Copying only the header would leave two
///   lists writing into one store.
/// * `Text` and other immutable values return themselves. Sharing
///   what cannot be written is unobservable, and a copy would be
///   pure allocation.
/// * A pointer that is not a tracked heap object — a raw buffer from
///   `alloc`, a CBGR cell — returns itself. Its bytes are not an
///   `ObjectHeader`, so reading one there would fabricate an object
///   out of the user's payload.
pub(crate) fn value_copy(
    state: &mut InterpreterState,
    value: Value,
) -> InterpreterResult<Value> {
    if !value.is_ptr() || value.is_nil() {
        // Primitives are their own copy.
        return Ok(value);
    }
    let src_ptr = value.as_ptr::<u8>();
    if src_ptr.is_null() || !state.heap.contains(src_ptr as *const heap::ObjectHeader) {
        // Raw buffer or foreign pointer — see the contract above.
        return Ok(value);
    }

    if let Some(signature) = state.heap.owned_callable_signature(&state.module, value)? {
        return super::copy_typed::copy_declared(state, value, &signature);
    }

    // SAFETY: `contains` verified `src_ptr` is the head of a tracked
    // heap object whose first `OBJECT_HEADER_SIZE` bytes are a real
    // `ObjectHeader`.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(src_ptr) };
    let type_id = header.type_id;
    let data_size = header.size as usize;

    // A `Heap<T>` CBGR cell's out-of-bounds header can read as SHARED;
    // the live-allocation membership test tells them apart.
    let is_cbgr_cell = state.cbgr_allocations.contains(
        &(src_ptr as usize)
            .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
    );
    if is_cbgr_cell {
        return Ok(value);
    }

    // Representation belongs to the allocation's producer. Synthetic variant
    // IDs can overlap semantic container IDs; their payload is never a spine.
    if header.flags.contains(heap::ObjectFlags::VARIANT) {
        return copy_object_data(state, src_ptr, type_id, data_size, heap::ObjectFlags::VARIANT);
    }

    // **SHARED-COPY-LAYOUT-1 (T1161)** — this arm assumes the
    // INTERCEPTION's object shape, so it must stand down with the rest
    // of the interception.
    //
    //     interception   [ObjectHeader][refcount@slot0][value@slot1]
    //     stdlib body    Shared { ptr@slot0, generation@slot1,
    //                             epoch@slot2 }
    //
    // Both carry `TypeId::SHARED` (520) — `Shared.new`'s compiled body
    // emits `New { type_id: 520, field_count: 3 }` — so keying on the
    // type id alone cannot tell them apart. Applied to a natively
    // constructed `Shared`, "increment slot 0" INCREMENTS THE POINTER:
    //
    //     let s = Shared.new(41);
    //     print(s.strong_count());   // 1
    //     let a = s;                 // a plain binding, compiled to
    //                                // the Clone opcode -> value_copy
    //     print(s.strong_count());   // 0
    //
    // and the FIELDADDR trace shows `self.ptr` going 0x…a0 -> 0x…a1
    // across that binding. Every later read follows a pointer one byte
    // off. No clone method is involved: `let a = s;` alone does it,
    // while `let a = s.strong_count();` does not.
    //
    // This is the FOURTH interception site for `Shared`; the other
    // three (wrapper_runtime's arms, `Shared.new`, the C0-carrier
    // block) already consult the switch, and its own comment calls a
    // half-gated switch "a HALF measurement" that "reads as a defect in
    // the stdlib bodies". This one was the missing half.
    if type_id == TypeId::SHARED {
        // TWO OBJECT SHAPES SHARE THIS TYPE ID, and the discriminator is
        // STRUCTURAL rather than an environment flag:
        //
        //     interception   2 slots  [refcount][value]
        //     stdlib body    3 slots  { ptr, generation, epoch }
        //
        // `Shared.new`'s compiled body emits
        // `New { type_id: 520, field_count: 3 }`, so the slot count tells
        // them apart with nothing to consult — and BOTH models work at
        // once, which a flag cannot give.
        //
        // Either way the answer is the SAME carrier with one more owner:
        // forking it would lose every later write through the other
        // handle, which the contract test pins.
        let slot = std::mem::size_of::<Value>();
        let rc_ptr = unsafe { src_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
        if data_size / slot <= 2 {
            // Interception layout: slot 0 IS the refcount.
            // SAFETY: slot 0 of a validated 2-slot SHARED object.
            unsafe {
                let refcount = (*rc_ptr).as_i64();
                *rc_ptr = Value::from_i64(refcount + 1);
            }
            return Ok(value);
        }
        // Stdlib layout: slot 0 holds `self.ptr`, a raw address naming a
        // `SharedInner { strong_count@0, weak_count@8, value@16 }` laid
        // down flat by `ptr_write` (T1160). The strong count is that
        // block's first slot.
        //
        // Reading slot 0 as an ADDRESS is the entire difference from the
        // arm above, and getting it wrong is what T1161 was: incrementing
        // slot 0 here increments the POINTER, and every later read then
        // follows it one byte off.
        let inner = unsafe { *rc_ptr };
        let inner_addr = if inner.is_ptr() {
            inner.as_ptr::<u8>() as usize
        } else if inner.is_int() {
            inner.as_i64() as usize
        } else {
            0
        };
        if inner_addr >= 0x1000 && inner_addr.is_multiple_of(slot) {
            // SAFETY: the address came from `cbgr_alloc` via the compiled
            // constructor and names a live block whose first slot is the
            // strong count; alignment and a non-tiny address checked.
            unsafe {
                let strong = inner_addr as *mut Value;
                let n = (*strong).as_i64();
                *strong = Value::from_i64(n + 1);
            }
        }
        return Ok(value);
    }

    // Immutable values: sharing them is unobservable.
    if type_id == TypeId::TEXT {
        return Ok(value);
    }

    let slot_size = std::mem::size_of::<Value>();
    let header_slots = data_size / slot_size;
    let known_container = match type_id {
        TypeId::LIST => Some(header_slots == 3),
        // Opcode/runtime maps have three slots; source maps also carry the
        // fourth tombstone slot. Copy only fields the producer allocated.
        TypeId::MAP | TypeId::SET => Some(matches!(header_slots, 3 | 4)),
        TypeId::DEQUE => Some(header_slots == 4),
        _ => None,
    };
    if known_container == Some(false) || (known_container.is_some() && data_size % slot_size != 0) {
        return Err(InterpreterError::InvalidOperand { message: "invalid container copy header".into() });
    }
    let slots = |i: usize| -> InterpreterResult<usize> {
        // SAFETY: the exact container header size was checked above.
        let value = unsafe { *((src_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value).add(i)) };
        if !value.is_int() || value.as_i64() < 0 {
            return Err(InterpreterError::InvalidOperand { message: "invalid container copy extent".into() });
        }
        usize::try_from(value.as_i64()).map_err(|_| InterpreterError::InvalidOperand {
            message: "container copy extent overflow".into(),
        })
    };

    match type_id {
        // [len, cap, backing] — copy `len` live elements.
        TypeId::LIST => {
            let len = slots(0)?;
            let cap = slots(1)?;
            copy_container_spine(state, src_ptr, TypeId::LIST, TypeId::LIST, 3, 2, cap, len)
        }
        // [count, cap, entries, tombstones] — `cap * 2` (key, value)
        // slots whose hash POSITIONS must survive, so the whole region
        // copies.
        TypeId::MAP | TypeId::SET => {
            let cap = slots(1)?;
            if slots(0)? > cap {
                return Err(InterpreterError::InvalidOperand { message: "container length exceeds capacity".into() });
            }
            let entries = cap.checked_mul(2).ok_or_else(|| InterpreterError::InvalidOperand {
                message: "container copy extent overflow".into(),
            })?;
            copy_container_spine(state, src_ptr, type_id, TypeId::UNIT, header_slots, 2, entries, entries)
        }
        // [data, head, len, cap] — a ring; head/len index into the
        // buffer, so the whole `cap` ring copies verbatim.
        TypeId::DEQUE => {
            let cap = slots(3)?;
            if slots(2)? > cap {
                return Err(InterpreterError::InvalidOperand { message: "container length exceeds capacity".into() });
            }
            copy_container_spine(state, src_ptr, TypeId::DEQUE, TypeId::UNIT, 4, 0, cap, cap)
        }
        // A standalone reallocated array may use UNIT for both slot and
        // byte storage. Preserve only its layout, never pin or borrow state.
        TypeId::UNIT => copy_object_data(
            state, src_ptr, type_id, data_size, header.flags & heap::ObjectFlags::HAS_REFS,
        ),
        // Records, variants, tuples: a fresh object carrying the same
        // slots.
        _ => copy_object_data(state, src_ptr, type_id, data_size, heap::ObjectFlags::empty()),
    }
}

fn copy_object_data(
    state: &mut InterpreterState, source: *const u8, type_id: TypeId, size: usize,
    representation: heap::ObjectFlags,
) -> InterpreterResult<Value> {
    let object = state.heap.alloc(type_id, size)?;
    state.record_allocation();
    // SAFETY: both tracked allocations have `size` payload bytes. Only the
    // producer's representation survives, never borrow/GC/lifetime state.
    unsafe {
        (*object.as_ptr()).flags |= representation;
        std::ptr::copy_nonoverlapping(source.add(heap::OBJECT_HEADER_SIZE), object.data_ptr(), size);
    }
    Ok(Value::from_ptr(object.as_ptr() as *mut u8))
}

/// Copies a container's header slots and gives the copy a backing
/// array of its own.
///
/// `header_slots` is the object's own slot count, `backing_slot` the
/// slot holding the backing pointer, `backing_alloc` the element
/// count to allocate and `copy_slots` the live prefix to copy — the
/// tail is unit-filled so no uninitialized slot ever leaks stale heap
/// bytes.
pub(crate) fn copy_container_spine(
    state: &mut InterpreterState,
    src_obj: *const u8,
    type_id: TypeId,
    backing_type: TypeId,
    header_slots: usize,
    backing_slot: usize,
    backing_alloc: usize,
    copy_slots: usize,
) -> InterpreterResult<Value> {
    let slot_size = std::mem::size_of::<Value>();
    if copy_slots > backing_alloc || backing_slot >= header_slots {
        return Err(InterpreterError::InvalidOperand { message: "container copy exceeds capacity".into() });
    }
    let src_data = unsafe { src_obj.add(heap::OBJECT_HEADER_SIZE) as *const Value };
    if backing_alloc == 0 {
        let absent = unsafe { *src_data.add(backing_slot) };
        if !absent.is_nil() && !(absent.is_int() && absent.as_i64() == 0) {
            return Err(InterpreterError::InvalidOperand { message: "zero capacity has a backing allocation".into() });
        }
        // Capacity and backing must stay consistent. An empty source owns no
        // backing allocation, and a copy must not manufacture one either.
        return copy_object_data(state, src_obj, type_id, header_slots * slot_size, heap::ObjectFlags::empty());
    }
    let allocation_bytes = backing_alloc.max(1).checked_mul(slot_size)
        .ok_or_else(|| InterpreterError::InvalidOperand { message: "container copy size overflow".into() })?;
    // A zero-capacity source may use an integer/raw null sentinel. There is
    // nothing to read from it, so do not interpret it as an object pointer.
    let src_backing = if copy_slots == 0 { None } else {
        let backing = unsafe { *src_data.add(backing_slot) };
        if !backing.is_ptr() || backing.is_nil()
            || !state.heap.contains(backing.as_ptr::<heap::ObjectHeader>()) {
            return Err(InterpreterError::InvalidOperand { message: "invalid container copy backing".into() });
        }
        let pointer = backing.as_ptr::<u8>();
        let header = unsafe { &*pointer.cast::<heap::ObjectHeader>() };
        if matches!(type_id, TypeId::MAP | TypeId::SET) && !header.flags.contains(heap::ObjectFlags::HASH_BUCKETS) {
            return Err(InterpreterError::InvalidOperand { message: "container copy lacks a hash table backing".into() });
        }
        if copy_slots > header.size as usize / slot_size {
            return Err(InterpreterError::InvalidOperand { message: "container copy exceeds backing allocation".into() });
        }
        Some(pointer)
    };
    let obj = state
        .heap
        .alloc(type_id, header_slots * std::mem::size_of::<Value>())?;
    state.record_allocation();
    let new_data =
        unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let backing = if matches!(type_id, TypeId::MAP | TypeId::SET) {
        state.heap.alloc_hash_buckets(backing_alloc / 2)?
    } else if backing_type == TypeId::UNIT {
        state.heap.alloc_array(backing_type, backing_alloc)?
    } else {
        state.heap.alloc(backing_type, allocation_bytes)?
    };
    state.record_allocation();
    // SAFETY: fresh allocations of the exact sizes above; the source is
    // a validated container object; backing arrays are header-carrying
    // heap arrays whose elements start at +OBJECT_HEADER_SIZE.
    unsafe {
        for i in 0..header_slots {
            *new_data.add(i) = *src_data.add(i);
        }
        *new_data.add(backing_slot) = Value::from_ptr(backing.as_ptr() as *mut u8);
        let dst_elems =
            (backing.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value;
        if let Some(src_backing) = src_backing {
            let src_elems = src_backing.add(heap::OBJECT_HEADER_SIZE) as *const Value;
            std::ptr::copy_nonoverlapping(src_elems, dst_elems, copy_slots);
        }
        for i in copy_slots..backing_alloc.max(1) {
            *dst_elems.add(i) = Value::unit();
        }
    }
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// Clone (0x78) — codegen's value-semantic bind/move.
///
/// Emitted where a binding, a field initializer or an argument must
/// take a value of its own rather than a second name for someone
/// else's. What "a value of its own" means is `value_copy`'s to
/// decide — this handler only names the registers.
pub(in super::super) fn handle_clone(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let value = state.get_reg(src);
    let copy = value_copy(state, value)?;
    state.set_reg(dst, copy);
    Ok(DispatchResult::Continue)
}

/// NewSet (0xC7) - Create new empty set.
///
/// Format: `NewSet dst`
/// Creates an empty set and stores pointer in dst.
pub(in super::super) fn handle_new_set(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _capacity_hint = read_varint(state)?; // consume capacity varint from bytecode

    // Set header: [count, capacity, entries_ptr]
    const DEFAULT_CAP: usize = verum_common::layout::DEFAULT_COLLECTION_CAPACITY as usize;

    let obj = state
        .heap
        .alloc(TypeId::SET, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();

    let header_ptr =
        unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };

    // Allocate entries array: capacity * 2 Values (key, dummy-value pairs)
    // Set uses the same [key, value] slot layout as Map to share the insert/contains
    // code paths. Each slot pair is 2 Values.
    let entries = state.heap.alloc_hash_buckets(DEFAULT_CAP)?;
    state.record_allocation();
    let entries_ptr = entries.as_ptr() as *mut u8;


    // Initialize header: count=0, capacity, entries_ptr
    unsafe {
        *header_ptr = Value::from_i64(0); // count
        *header_ptr.add(1) = Value::from_i64(DEFAULT_CAP as i64); // capacity
        *header_ptr.add(2) = Value::from_ptr(entries_ptr); // entries_ptr
    }

    state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
    Ok(DispatchResult::Continue)
}

/// SetInsert (0xC8) - Insert element into set.
///
/// Format: `SetInsert set, elem`
/// Inserts elem into set if not already present.
pub(in super::super) fn handle_set_insert(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let set_reg = read_reg(state)?;
    let elem_reg = read_reg(state)?;

    let set_ptr = checked_collection_ptr(state.get_reg(set_reg), "Set pointer", "SetInsert")?;

    let elem = state.get_reg(elem_reg);

    // Read set header
    let header_ptr = unsafe { set_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
    let mut capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
    let mut entries_ptr =
        checked_collection_ptr(unsafe { *header_ptr.add(2) }, "Set entries", "SetInsert")?;

    // Check load factor and grow if needed (> 70% full)
    if count * 10 >= capacity * 7 {
        let new_capacity = capacity * 2;
        // Two Values per slot: the set shares the Map's [key, value] slot
        // layout, which is what `handle_new_set` allocates and what the
        // iterator reads (`entries_data.add(idx * 2)`). Growing by
        // `new_capacity` alone would re-introduce the flat layout this
        // handler used to write with, and half the elements would again be
        // invisible to iteration (T0658).
        let new_entries = state.heap.alloc_hash_buckets(new_capacity)?;
        state.record_allocation();
        let new_entries_ptr = new_entries.as_ptr() as *mut u8;

        // Initialize new entries with unit
        let new_data = unsafe { new_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };

        // Rehash existing entries
        let old_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
        for i in 0..capacity {
            let old_elem = unsafe { *old_data.add(i * 2) };
            if !old_elem.is_vacant_hash_key() {
                let hash = value_hash(old_elem, state);
                let mut idx = hash % new_capacity;
                loop {
                    let slot = unsafe { *new_data.add(idx * 2) };
                    if slot.is_vacant_hash_key() {
                        unsafe {
                            *new_data.add(idx * 2) = old_elem;
                        }
                        break;
                    }
                    idx = (idx + 1) % new_capacity;
                }
            }
        }

        // Update header
        capacity = new_capacity;
        entries_ptr = new_entries_ptr;
        unsafe {
            *header_ptr.add(1) = Value::from_i64(new_capacity as i64);
            *header_ptr.add(2) = Value::from_ptr(new_entries_ptr);
        }
    }

    // Insert element (if not already present)
    let entries_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };

    let hash = value_hash(elem, state);
    let mut idx = hash % capacity;
    let start_idx = idx;

    loop {
        let slot = unsafe { *entries_data.add(idx * 2) };

        if slot.is_vacant_hash_key() {
            // Empty slot - insert new element
            unsafe {
                *entries_data.add(idx * 2) = elem;
            }
            count += 1;
            unsafe {
                *header_ptr = Value::from_i64(count as i64);
            }
            return Ok(DispatchResult::Continue);
        }

        if value_eq(slot, elem, state) {
            // Element already in set - no-op
            return Ok(DispatchResult::Continue);
        }

        // Linear probe
        idx = (idx + 1) % capacity;
        if idx == start_idx {
            // Full circle - this shouldn't happen with proper load factor
            return Err(InterpreterError::InvalidOperand {
                message: "Set is full".into(),
            });
        }
    }
}

/// SetContains (0xC9) - Check if set contains element.
///
/// Format: `SetContains dst, set, elem`
/// Sets dst to true if elem is in set, false otherwise.
pub(in super::super) fn handle_set_contains(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let set_reg = read_reg(state)?;
    let elem_reg = read_reg(state)?;

    let set_ptr = checked_collection_ptr(state.get_reg(set_reg), "Set pointer", "SetContains")?;

    let elem = state.get_reg(elem_reg);

    // Read set header
    let header_ptr = unsafe { set_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
    if capacity == 0 {
        state.set_reg(dst, Value::from_bool(false));
        return Ok(DispatchResult::Continue);
    }
    let entries_ptr =
        checked_collection_ptr(unsafe { *header_ptr.add(2) }, "Set entries", "SetContains")?;

    let entries_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

    // Linear probing lookup
    let hash = value_hash(elem, state);
    let mut idx = hash % capacity;
    let start_idx = idx;

    loop {
        let slot = unsafe { *entries_data.add(idx * 2) };

        if slot.is_vacant_hash_key() {
            // Empty slot - element not found
            state.set_reg(dst, Value::from_bool(false));
            return Ok(DispatchResult::Continue);
        }

        if value_eq(slot, elem, state) {
            // Found element
            state.set_reg(dst, Value::from_bool(true));
            return Ok(DispatchResult::Continue);
        }

        // Linear probe
        idx = (idx + 1) % capacity;
        if idx == start_idx {
            // Full circle - element not found
            state.set_reg(dst, Value::from_bool(false));
            return Ok(DispatchResult::Continue);
        }
    }
}

/// SetRemove (0xCA) - Remove element from set.
///
/// Format: `SetRemove set, elem`
/// Removes elem from set if present.
pub(in super::super) fn handle_set_remove(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let set_reg = read_reg(state)?;
    let elem_reg = read_reg(state)?;

    let set_ptr = checked_collection_ptr(state.get_reg(set_reg), "Set pointer", "SetRemove")?;

    let elem = state.get_reg(elem_reg);

    // Read set header
    let header_ptr = unsafe { set_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
    if capacity == 0 {
        return Ok(DispatchResult::Continue);
    }
    let entries_ptr =
        checked_collection_ptr(unsafe { *header_ptr.add(2) }, "Set entries", "SetRemove")?;

    let entries_data = unsafe { entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };

    // Find and remove element
    let hash = value_hash(elem, state);
    let mut idx = hash % capacity;
    let start_idx = idx;

    loop {
        let slot = unsafe { *entries_data.add(idx * 2) };

        if slot.is_vacant_hash_key() {
            // Empty slot - element not found, nothing to remove
            return Ok(DispatchResult::Continue);
        }

        if value_eq(slot, elem, state) {
            // Found element - remove it using tombstone-free deletion
            // We need to rehash subsequent elements in the probe chain
            unsafe {
                *entries_data.add(idx * 2) = Value::VACANT_HASH_KEY;
            }
            count -= 1;
            unsafe {
                *header_ptr = Value::from_i64(count as i64);
            }

            // Rehash subsequent elements in probe chain
            let mut next_idx = (idx + 1) % capacity;
            while !unsafe { *entries_data.add(next_idx * 2) }.is_vacant_hash_key() {
                let elem_to_rehash = unsafe { *entries_data.add(next_idx * 2) };
                unsafe {
                    *entries_data.add(next_idx * 2) = Value::VACANT_HASH_KEY;
                }

                // Reinsert the element
                let rehash = value_hash(elem_to_rehash, state);
                let mut new_idx = rehash % capacity;
                loop {
                    let new_slot = unsafe { *entries_data.add(new_idx * 2) };
                    if new_slot.is_vacant_hash_key() {
                        unsafe {
                            *entries_data.add(new_idx * 2) = elem_to_rehash;
                        }
                        break;
                    }
                    new_idx = (new_idx + 1) % capacity;
                }

                next_idx = (next_idx + 1) % capacity;
            }

            return Ok(DispatchResult::Continue);
        }

        // Linear probe
        idx = (idx + 1) % capacity;
        if idx == start_idx {
            // Full circle - element not found
            return Ok(DispatchResult::Continue);
        }
    }
}

/// NewDeque (0xCD) - Create an empty deque with the encoded capacity hint.
///
/// Format: `NewDeque dst, capacity_hint`
pub(in super::super) fn handle_new_deque(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let capacity = read_varint(state)? as usize;
    let deque = super::deque_storage::new(state, capacity)?;
    state.set_reg(dst, deque);
    Ok(DispatchResult::Continue)
}

/// NewChannel (0xDD) — retired producer, refused on sight.
///
/// Format: `NewChannel dst, capacity`
///
/// Nothing emits this opcode: `grep -rn 'Instruction::NewChannel'`
/// over `codegen/` and `verum_codegen/` finds no construction site,
/// only this handler and the dispatch-table entry that reaches it.
/// The body it used to have built the 5-slot
/// `[len, cap, head, buffer_ptr, closed]` object that Tier 0 no longer
/// recognises — `core/async/channel.vr` owns `Channel` at Tier 0 now,
/// and its record has eight fields under the same `TypeId::CHANNEL`.
/// Handing that shape back to a caller would recreate exactly the
/// mismatch that made `send` read `data` as `closed`.
///
/// The opcode byte stays reserved (removing it is a wire-format
/// change); the behaviour does not. If this ever fires, an emission
/// site was added without a representation to go with it, and the
/// message says so rather than returning a plausible object.
pub(in super::super) fn handle_new_channel(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let _dst = read_reg(state)?;
    let _cap_reg = read_reg(state)?;
    Err(InterpreterError::Panic {
        message: "`NewChannel` (0xDD) has no Tier-0 representation: the \
                  builtin 5-slot channel was retired and \
                  `core/async/channel.vr` builds `Channel` through its \
                  own constructor. Nothing should emit this opcode."
            .to_string(),
    })
}

/// Push (0xCE) - Push value to argument stack.
///
/// Format: `Push src`
/// Pushes the value from src register onto the argument stack.
pub(in super::super) fn handle_push(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let src = read_reg(state)?;
    let value = state.get_reg(src);
    state.arg_stack.push(value);
    Ok(DispatchResult::Continue)
}

/// Pop (0xCF) - Pop value from argument stack.
///
/// Format: `Pop dst`
/// Pops a value from the argument stack into dst register.
pub(in super::super) fn handle_pop(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let value = state.arg_stack.pop().unwrap_or_default();
    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

#[cfg(test)]
mod value_copy_contract {
    //! The copy contract, pinned at the one place that carries it.
    //!
    //! These four cases are the ones that used to be answered
    //! differently depending on whether a program wrote `let b = a`
    //! (the `Clone` opcode) or `a.clone()` (the method): each spelling
    //! got one of them right and the other wrong.

    use super::*;
    use crate::module::VbcModule;
    use std::sync::Arc;

    fn state() -> InterpreterState {
        InterpreterState::new(Arc::new(VbcModule::default()))
    }

    /// A record copy owns its own object: writing through the copy
    /// leaves the source's slots alone.
    #[test]
    fn record_copy_is_a_separate_object() {
        let mut st = state();
        let obj = st
            .heap
            .alloc(TypeId(9001), std::mem::size_of::<Value>())
            .expect("alloc");
        let src = Value::from_ptr(obj.as_ptr() as *mut u8);
        let slot = |v: Value| unsafe {
            v.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *mut Value
        };
        unsafe { *slot(src) = Value::from_i64(1) };

        let copy = value_copy(&mut st, src).expect("copy");
        assert_ne!(
            copy.as_ptr::<u8>(),
            src.as_ptr::<u8>(),
            "a record copy must be its own object"
        );
        unsafe { *slot(copy) = Value::from_i64(2) };
        assert_eq!(
            unsafe { (*slot(src)).as_i64() },
            1,
            "writing through the copy must not reach the source"
        );
    }

    #[test]
    fn variant_representation_overrides_container_and_wrapper_type_ids() {
        for type_id in [TypeId::LIST, TypeId::MAP, TypeId::SET, TypeId::DEQUE,
                        TypeId::TEXT, TypeId::SHARED] {
            let mut st = state();
            let object = st.heap.alloc_variant(type_id, 3, 2).unwrap();
            unsafe {
                let fields = object.data_ptr().add(8) as *mut Value;
                *fields = Value::from_i64(17);
                *fields.add(1) = Value::from_i64(29);
            }
            let source = Value::from_ptr(object.as_ptr() as *mut u8);
            let copy = value_copy(&mut st, source).expect("variant copy");
            assert_ne!(copy, source, "{type_id:?} variant must own its fields");
            let header = unsafe { &*copy.as_ptr::<heap::ObjectHeader>() };
            assert!(header.flags.contains(heap::ObjectFlags::VARIANT));
            let original = unsafe { std::slice::from_raw_parts(object.data_ptr(), 24) };
            let copied = unsafe {
                std::slice::from_raw_parts(copy.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE), 24)
            };
            assert_eq!(copied, original, "{type_id:?}");
        }
    }

    #[test]
    fn zero_capacity_map_copy_never_reads_its_sentinel_backing() {
        let mut st = state();
        let object = st.heap.alloc(TypeId::MAP, 4 * std::mem::size_of::<Value>()).unwrap();
        unsafe {
            let slots = object.data_ptr() as *mut Value;
            for index in 0..4 { *slots.add(index) = Value::from_i64(0); }
        }
        let source = Value::from_ptr(object.as_ptr() as *mut u8);
        let copy = value_copy(&mut st, source).expect("empty map copy");
        assert_ne!(copy, source);
        let copied = unsafe { copy.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *const Value };
        assert_eq!(unsafe { *copied }, Value::from_i64(0));
        assert_eq!(unsafe { *copied.add(1) }, Value::from_i64(0));
    }

    #[test]
    fn map_and_set_copies_preserve_actual_header_size_and_independent_slots() {
        for (type_id, headers) in [(TypeId::MAP, 3), (TypeId::MAP, 4), (TypeId::SET, 3)] {
            let mut st = state();
            let source = st.heap.alloc(type_id, headers * 8).unwrap();
            let backing = st.heap.alloc_hash_buckets(2).unwrap();
            unsafe {
                let head = source.data_ptr() as *mut Value;
                *head = Value::from_i64(1);
                *head.add(1) = Value::from_i64(2);
                *head.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8);
                if headers == 4 { *head.add(3) = Value::from_i64(1); }
                for index in 0..4 { *(backing.data_ptr() as *mut Value).add(index) = Value::from_i64(index as i64); }
            }
            let copy = value_copy(&mut st, Value::from_ptr(source.as_ptr() as *mut u8)).unwrap();
            let header = unsafe { &*copy.as_ptr::<heap::ObjectHeader>() };
            assert_eq!(header.size as usize, headers * 8);
            let head = unsafe { copy.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let copied_backing = unsafe { (*head.add(2)).as_ptr::<u8>() };
            assert_ne!(copied_backing, backing.as_ptr() as *mut u8);
            let slots = unsafe { copied_backing.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            for index in 0..4 { assert_eq!(unsafe { *slots.add(index) }, Value::from_i64(index as i64)); }
            unsafe { *slots = Value::from_i64(99); }
            assert_eq!(unsafe { *(backing.data_ptr() as *const Value) }, Value::from_i64(0));
        }
    }

    #[test]
    fn invalid_container_extents_are_refused_before_copying() {
        for (headers, capacity, backing_length) in [(2, 2, 4), (3, 3, 4), (3, -1, 4)] {
            let mut st = state();
            let source = st.heap.alloc(TypeId::MAP, headers * 8).unwrap();
            let backing = st.heap.alloc_hash_buckets(backing_length / 2).unwrap();
            unsafe {
                let head = source.data_ptr() as *mut Value;
                *head = Value::from_i64(1);
                *head.add(1) = Value::from_i64(capacity);
                if headers >= 3 { *head.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8); }
            }
            assert!(matches!(value_copy(&mut st, Value::from_ptr(source.as_ptr() as *mut u8)),
                Err(InterpreterError::InvalidOperand { .. })));
        }
    }

    /// A `Shared<T>` copy is the SAME carrier with one more owner —
    /// forking it would lose every later write to the other handle.
    #[test]
    fn shared_copy_bumps_the_refcount_and_keeps_the_carrier() {
        let mut st = state();
        let obj = st
            .heap
            .alloc(TypeId::SHARED, 2 * std::mem::size_of::<Value>())
            .expect("alloc");
        let src = Value::from_ptr(obj.as_ptr() as *mut u8);
        let rc = unsafe { src.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *mut Value };
        unsafe { *rc = Value::from_i64(1) };

        let copy = value_copy(&mut st, src).expect("copy");
        assert_eq!(
            copy.as_ptr::<u8>(),
            src.as_ptr::<u8>(),
            "Shared must clone by handle, not by forking the cell"
        );
        assert_eq!(unsafe { (*rc).as_i64() }, 2, "the new owner must be counted");
    }

    /// A container copy gets a backing store of its own; copying only
    /// the header would leave two lists writing into one array.
    #[test]
    fn list_copy_gets_its_own_backing_store() {
        let mut st = state();
        let backing = st.heap.alloc_array(TypeId::LIST, 4).expect("backing");
        let obj = st
            .heap
            .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())
            .expect("alloc");
        let src = Value::from_ptr(obj.as_ptr() as *mut u8);
        let head = unsafe { src.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *mut Value };
        unsafe {
            *head = Value::from_i64(2); // len
            *head.add(1) = Value::from_i64(4); // cap
            *head.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8);
        }

        let copy = value_copy(&mut st, src).expect("copy");
        let copy_head =
            unsafe { copy.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *const Value };
        assert_ne!(
            unsafe { (*copy_head.add(2)).as_ptr::<u8>() },
            backing.as_ptr() as *mut u8,
            "a list copy must not share the source's backing store"
        );
        assert_eq!(
            unsafe { (*copy_head).as_i64() },
            2,
            "the copy carries the source's length"
        );
    }

    /// A pointer the heap does not know — a raw buffer from `alloc` —
    /// is returned as itself: reading an `ObjectHeader` there would
    /// fabricate an object out of the user's payload.
    #[test]
    fn untracked_pointer_copies_as_itself() {
        let mut st = state();
        let mut payload = [0u8; 32];
        let raw = Value::from_ptr(payload.as_mut_ptr());
        let copy = value_copy(&mut st, raw).expect("copy");
        assert_eq!(copy.as_ptr::<u8>(), raw.as_ptr::<u8>());
    }

    /// Primitives are their own copy.
    #[test]
    fn primitive_copies_as_itself() {
        let mut st = state();
        let copy = value_copy(&mut st, Value::from_i64(42)).expect("copy");
        assert_eq!(copy.as_i64(), 42);
    }
}
