//! Portable memory operations borrow only the current VM's live, disjoint
//! storage. Ordinary indexed reads observe stores from the private window.
use super::*;
use crate::{
    TypeId,
    bytecode::encode_instruction,
    instruction::{Instruction, Opcode},
    interpreter::{
        CbgrTarget, CbgrViolationKind, Interpreter, InterpreterError, ObjectHeader,
        dispatch_table::{
            DISPATCH_TABLE,
            handlers::{cbgr_helpers, list_storage},
        },
    },
    module::{FunctionDescriptor, FunctionId, VbcModule},
    value::Capabilities,
};

const OWNER: Reg = Reg(0);
const INDEX: Reg = Reg(1);
const VALUE: Reg = Reg(2);
const OUT: Reg = Reg(3);

fn frame(words: &[Value]) -> Interpreter {
    let mut module = VbcModule::new("portable_arrays".into());
    let mut f = FunctionDescriptor::new(module.intern_string("read"));
    f.id = FunctionId(0);
    f.register_count = 6;
    encode_instruction(
        &Instruction::GetE {
            dst: OUT,
            arr: OWNER,
            idx: INDEX,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: OUT }, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32;
    module.add_function(f);
    let mut vm = Interpreter::new(module.into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 6, 0, OWNER)
        .unwrap();
    vm.state.registers.push_frame(6);
    vm.state.registers.prepare_entry();
    vm.state.config.cbgr_enabled = true;
    let owner = vm.alloc_list(words).unwrap();
    vm.state.set_reg(OWNER, owner);
    vm
}

fn param(element: ArrayElemKind, writable: bool) -> VerifiedArrayViewParam {
    VerifiedArrayViewParam {
        param_idx: OWNER.0,
        view_idx: 0,
        kind: ViewKind::DynamicArray { elem: element },
        writable,
    }
}

fn read(state: &mut InterpreterState, index: i64) -> Result<Value, InterpreterError> {
    state.set_reg(INDEX, Value::from_i64(index));
    state.set_pc(1);
    DISPATCH_TABLE[Opcode::GetE as usize](state)?;
    Ok(state.get_reg(OUT))
}

#[test]
fn ordered_store_survives_the_next_miss_and_is_visible_to_dispatch() {
    for (kind, initial, update) in [
        (
            ArrayElemKind::Int,
            Value::from_i64(12),
            Value::from_i64(-17),
        ),
        (
            ArrayElemKind::Float,
            Value::from_f64(0.5),
            Value::from_f64(-0.0),
        ),
    ] {
        let mut vm = frame(&[initial, initial]);
        let state = &mut vm.state;
        let params = [param(kind, true)];
        let idx = Value::from_i64(1);
        let original = read(state, 1).unwrap();
        state.set_reg(VALUE, update);
        let steps = state.global_instruction_count;
        let pc = state.pc();
        let mut arrays = Arrays::borrow(state, &params).unwrap();
        let (_, mut views) = arrays.segment();
        assert_eq!(
            views.get(0, OWNER, idx).unwrap().to_bits(),
            original.to_bits()
        );
        assert!(arrays.store_word(0, OWNER, idx, update));
        let (current, mut views) = arrays.segment();
        assert_eq!(
            (current.pc(), current.global_instruction_count),
            (pc, steps)
        );
        assert_eq!(
            views.get(0, OWNER, idx).unwrap().to_bits(),
            update.to_bits()
        );
        for bad in [
            Value::from_i64(-1),
            Value::from_i64(2),
            Value::from_i128(1i128 << 100),
            Value::from_f64(0.0),
        ] {
            assert!(arrays.segment().1.get(0, OWNER, bad).is_none());
            assert!(!arrays.store_word(0, OWNER, bad, initial));
        }
        assert!(matches!(
            read(state, 2),
            Err(InterpreterError::IndexOutOfBounds { .. })
        ));
        assert_eq!(read(state, 0).unwrap().to_bits(), initial.to_bits());
        assert_eq!(read(state, 1).unwrap().to_bits(), update.to_bits());
    }
}

#[test]
fn store_uses_pending_words_without_publishing_or_retiring_registers() {
    let mut vm = frame(&[Value::from_i64(11), Value::from_i64(19)]);
    let state = &mut vm.state;
    let stale_index = Value::from_i64(0);
    let stale_value = Value::from_i64(31);
    state.set_reg(INDEX, stale_index);
    state.set_reg(VALUE, stale_value);
    let snapshot = |s: &InterpreterState| {
        [OWNER, INDEX, VALUE, OUT].map(|reg| {
            let slot = s.reg_base() + u32::from(reg.0);
            (
                s.get_reg(reg).to_bits(),
                s.registers.get_generation_epoch(slot),
            )
        })
    };
    let before = snapshot(state);
    let index = Value::from_i64(1);
    let value = Value::from_i64(23);
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
    assert!(arrays.store_word(0, OWNER, index, value));
    // A pending DropTyped produces unit. Never borrow the earlier scalar
    // from the physical register to make a subsequent store succeed.
    assert!(!arrays.store_word(0, OWNER, Value::unit(), stale_value));
    assert!(!arrays.store_word(0, OWNER, index, Value::unit()));
    assert_eq!(snapshot(state), before);
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(11));
    assert_eq!(read(state, 1).unwrap().to_bits(), value.to_bits());
}

#[test]
fn mismatched_storage_identity_or_live_length_cannot_authorize_a_store() {
    let mut vm = frame(&[Value::from_i64(11)]);
    let state = &mut vm.state;
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
    let index = Value::from_i64(0);
    let value = Value::from_i64(23);
    // Simulate stale admission without mutating or dereferencing an address.
    let original = arrays.views[0].as_ref().unwrap().backing;
    arrays.views[0].as_mut().unwrap().backing = 0;
    assert!(!arrays.store_word(0, OWNER, index, value));
    let view = arrays.views[0].as_mut().unwrap();
    view.backing = original;
    view.len += 1;
    assert!(!arrays.store_word(0, OWNER, index, value));
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(11));
}

#[test]
fn segments_borrow_only_touched_lists_and_observe_each_store() {
    let mut vm = frame(&[Value::from_i64(1)]);
    let other = vm.alloc_list(&[Value::from_i64(7)]).unwrap();
    let mut reader = param(ArrayElemKind::Int, false);
    reader.param_idx = 5;
    reader.view_idx = 1;
    let idx = Value::from_i64(0);
    let state = &mut vm.state;
    state.set_reg(Reg(5), other);
    state.set_reg(INDEX, idx);
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true), reader]).unwrap();
    for (old, next) in [(1, 2), (2, 3)] {
        let (_, mut views) = arrays.segment();
        assert!(views.lists.iter().all(Option::is_none));
        assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(old));
        assert!(views.lists[0].is_some());
        assert!(views.lists[1].is_none());
        assert!(arrays.store_word(0, OWNER, idx, Value::from_i64(next)));
    }
    let (_, mut views) = arrays.segment();
    assert!(views.lists.iter().all(Option::is_none));
    assert_eq!(views.get(1, Reg(5), idx).unwrap().try_as_i64(), Some(7));
    assert!(views.lists[0].is_none());
    assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(3));
    assert!(!arrays.store_word(1, Reg(5), idx, Value::from_i64(3)));
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(3));
}

#[test]
fn publication_cannot_redirect_an_admitted_store_to_a_substitute_owner() {
    let mut vm = frame(&[Value::from_i64(1)]);
    let substitute = vm.alloc_list(&[Value::from_i64(2)]).unwrap();
    let state = &mut vm.state;
    let base = state.reg_base();
    let original = state.get_reg(OWNER);
    let idx = Value::from_i64(0);
    let value = Value::from_i64(3);
    state.set_reg(INDEX, idx);
    state.set_reg(VALUE, value);
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
    let (_, mut views) = arrays.segment();
    assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(1));
    // Simulate a malformed publication set, bypassing the linker's guard.
    arrays.registers_mut().set(base, OWNER, substitute);
    assert!(!arrays.store_word(0, OWNER, idx, value));
    let (_, mut views) = arrays.segment();
    assert!(views.get(0, OWNER, idx).is_none());
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(2));
    state.set_reg(OWNER, original);
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(1));
}

#[test]
fn tag_and_view_checks_guard_both_the_old_and_incoming_word() {
    let mut vm = frame(&[Value::from_i64(8), Value::from_bool(true)]);
    let index = Value::from_i64(0);
    let int = param(ArrayElemKind::Int, true);
    let mut arrays = Arrays::borrow(&mut vm.state, &[int]).unwrap();
    let (_, mut views) = arrays.segment();
    assert!(views.get(0, OWNER, Value::from_i64(1)).is_none());
    assert!(views.get(1, OWNER, index).is_none());
    assert!(views.get(0, INDEX, index).is_none());
    assert!(!arrays.store_word(0, OWNER, Value::from_i64(1), index));
    assert!(!arrays.store_word(0, OWNER, index, Value::from_f64(1.0)));
    assert!(!arrays.store_word(1, OWNER, index, index));
    assert!(!arrays.store_word(0, INDEX, index, index));
    let mut arrays = Arrays::borrow(&mut vm.state, &[param(ArrayElemKind::Int, false)]).unwrap();
    assert!(!arrays.store_word(0, OWNER, index, index));
    assert!(Arrays::borrow(&mut vm.state, &[]).is_some());
    assert_eq!(read(&mut vm.state, 0).unwrap().try_as_i64(), Some(8));
    assert_eq!(read(&mut vm.state, 1).unwrap().try_as_bool(), Some(true));
}

#[test]
fn simultaneous_views_reject_even_distinct_headers_sharing_storage() {
    let mut vm = frame(&[Value::from_i64(11)]);
    let state = &mut vm.state;
    let first = state.get_reg(OWNER);
    let mut second = param(ArrayElemKind::Int, true);
    second.param_idx = 5;
    second.view_idx = 1;
    let params = [param(ArrayElemKind::Int, false), second];
    state.set_reg(Reg(5), first);
    assert!(Arrays::borrow(state, &params).is_none());
    let fields = first.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let mut descriptor = [0u8; 3 * size_of::<Value>()];
    descriptor.copy_from_slice(state.heap.get_object(fields).unwrap().data_slice());
    let alias = state
        .heap
        .alloc_with_init(TypeId::LIST, descriptor.len(), |out| {
            out.copy_from_slice(&descriptor);
        })
        .unwrap();
    state.set_reg(Reg(5), Value::from_ptr(alias.as_ptr()));
    assert!(Arrays::borrow(state, &params).is_none());
    let separate = vm.alloc_list(&[Value::from_i64(13)]).unwrap();
    vm.state.set_reg(Reg(5), separate);
    let arrays = Arrays::borrow(&mut vm.state, &params).unwrap();
    let (_, mut views) = arrays.segment();
    assert_eq!(
        views
            .get(1, Reg(5), Value::from_i64(0))
            .unwrap()
            .try_as_i64(),
        Some(13)
    );
}

#[test]
fn permissions_are_reacquired_for_the_header_and_the_buffer() {
    for descriptor in [true, false] {
        let mut vm = frame(&[11, 19, 29].map(Value::from_i64));
        let state = &mut vm.state;
        let owner = state.get_reg(OWNER);
        let params = [param(ArrayElemKind::Int, true)];
        let mut views = Arrays::borrow(state, &params).unwrap();
        let middle = Value::from_i64(1);
        assert!(views.store_word(0, OWNER, middle, Value::from_i64(37)));
        let backing = views.views[0].as_ref().unwrap().backing;
        let address = if descriptor {
            owner.as_ptr::<ObjectHeader>().addr()
        } else {
            backing
        };
        // Use the saved address only for lookup. The object returned by the
        // heap carries the allocation's own pointer.
        let mut target = views.state.heap.get_live_header(address).unwrap();
        // SAFETY: the fixture's descriptor and managed backing are live.
        // The exclusive VM borrow holds only metadata. No read loan survives.
        unsafe { target.as_mut().attenuate_capabilities(!Capabilities::WRITE) };
        assert!(!views.store_word(0, OWNER, middle, Value::from_i64(99)));
        assert_eq!(state.get_reg(OWNER).to_bits(), owner.to_bits());
        assert_eq!(DirectList::borrow(state, owner).unwrap().len(), 3);
        assert!(Arrays::borrow(state, &params).is_none());
        assert!(!list_storage::store_frame_word(
            state,
            owner,
            backing,
            3,
            0,
            Value::from_i64(99),
        ));
        assert_eq!(
            [0, 1, 2].map(|i| read(state, i).unwrap().to_bits()),
            [11, 37, 29].map(|n| Value::from_i64(n).to_bits())
        );
        let reads = [param(ArrayElemKind::Int, false)];
        assert!(Arrays::borrow(state, &reads).is_some());
        let mut target = state.heap.get_live_header(address).unwrap();
        // SAFETY: the same allocation remains live and no read loan survives.
        unsafe { target.as_mut().attenuate_capabilities(!Capabilities::READ) };
        assert!(Arrays::borrow(state, &reads).is_none());
    }
}

#[test]
fn second_store_rechecks_interior_loans_without_publishing_the_window() {
    for mutable in [false, true] {
        let mut vm = frame(&[11, 19, 29].map(Value::from_i64));
        let state = &mut vm.state;
        let owner = state.get_reg(OWNER);
        let index = Value::from_i64(1);
        state.set_reg(INDEX, Value::from_i64(2));
        state.set_reg(VALUE, Value::from_i64(41));
        let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
        let backing = arrays.views[0].as_ref().unwrap().backing;
        let slot = backing + OBJECT_HEADER_SIZE + size_of::<Value>();
        assert!(arrays.store_word(0, OWNER, index, Value::from_i64(37)));

        // Inject a loan into the current visit, keeping the same owner,
        // buffer and length. The second store must consult the current slot.
        if mutable {
            assert!(arrays.state.cbgr_mutable_ptrs.insert(slot));
        } else {
            let epoch = arrays.state.heap.epoch();
            assert!(
                arrays
                    .state
                    .cbgr_ref_creation_epoch
                    .insert(slot, epoch)
                    .is_none()
            );
        }
        assert!(!arrays.store_word(0, OWNER, index, Value::from_i64(99)));
        if mutable {
            assert!(arrays.state.cbgr_mutable_ptrs.remove(&slot));
        } else {
            assert!(arrays.state.cbgr_ref_creation_epoch.remove(&slot).is_some());
        }
        let expected = [11, 37, 29].map(|n| Value::from_i64(n).to_bits());
        let (current, mut segment) = arrays.segment();
        assert_eq!(current.get_reg(OWNER).to_bits(), owner.to_bits());
        assert_eq!(DirectList::borrow(current, owner).unwrap().len(), 3);
        assert_eq!(current.get_reg(INDEX).try_as_i64(), Some(2));
        assert_eq!(current.get_reg(VALUE).try_as_i64(), Some(41));
        assert_eq!(
            [0, 1, 2].map(|i| segment.get(0, OWNER, Value::from_i64(i)).unwrap().to_bits()),
            expected
        );
        assert_eq!(
            [0, 1, 2].map(|i| read(state, i).unwrap().to_bits()),
            expected
        );
    }
}

#[test]
fn interior_loans_exclude_the_borrowed_word_before_access() {
    let mut vm = frame(&[Value::from_i64(11), Value::from_i64(19)]);
    let state = &mut vm.state;
    let params = [param(ArrayElemKind::Int, true)];
    let views = Arrays::borrow(state, &params).unwrap();
    let address =
        views.views[0].as_ref().unwrap().backing + OBJECT_HEADER_SIZE + size_of::<Value>();
    let first = Value::from_i64(0);
    let second = Value::from_i64(1);
    for mutable in [false, true] {
        if mutable {
            state.cbgr_mutable_ptrs.insert(address);
        } else {
            state
                .cbgr_ref_creation_epoch
                .insert(address, state.heap.epoch());
        }
        let mut arrays = Arrays::borrow(state, &params).unwrap();
        let (_, mut views) = arrays.segment();
        assert!(views.get(0, OWNER, first).is_some());
        assert!(views.get(0, OWNER, second).is_none());
        assert!(!arrays.store_word(0, OWNER, second, first));
        state.cbgr_mutable_ptrs.remove(&address);
        state.cbgr_ref_creation_epoch.remove(&address);
    }
    assert_eq!(read(state, 1).unwrap().try_as_i64(), Some(19));
}

#[test]
fn references_stale_generations_and_active_projections_stay_on_dispatch() {
    let mut vm = frame(&[Value::from_i64(19)]);
    let state = &mut vm.state;
    let owner = state.get_reg(OWNER);
    let params = [param(ArrayElemKind::Int, true)];
    state.set_reg(Reg(4), owner);
    let reference = Value::cbgr_regref(4, state.registers.get_generation(4), true);
    state.set_reg(OWNER, reference);
    assert!(Arrays::borrow(state, &params).is_none());
    state.registers.bump_generation(4);
    state.set_reg(Reg(4), owner);
    assert!(Arrays::borrow(state, &params).is_none());
    assert!(matches!(read(state, 0),
        Err(InterpreterError::CbgrPanic { failure, .. })
            if failure.kind == CbgrViolationKind::GenerationMismatch
                && failure.target == CbgrTarget::Register(4)));
    state.set_reg(OWNER, owner);
    let place = cbgr_helpers::resolve_receiver_place(state, owner).unwrap();
    let ticket = list_storage::project_element(state, &place, 0)
        .unwrap()
        .unwrap();
    assert!(Arrays::borrow(state, &params).is_none());
    state.set_reg(OWNER, ticket);
    assert!(Arrays::borrow(state, &params).is_none());
}
