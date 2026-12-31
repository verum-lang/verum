//! Portable memory operations borrow only the current VM's live, disjoint
//! storage and publish each store through the ordinary indexed handler.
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
        assert!(views.permits_store(0, OWNER, idx, update));
        assert!(arrays.store(0, OWNER, INDEX, VALUE));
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
            assert!(views.get(0, OWNER, bad).is_none());
            assert!(!views.permits_store(0, OWNER, bad, initial));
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
    let base = state.reg_base();
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true), reader]).unwrap();
    for (old, next) in [(1, 2), (2, 3)] {
        let (_, mut views) = arrays.segment();
        assert!(views.lists.iter().all(Option::is_none));
        assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(old));
        assert!(views.permits_store(0, OWNER, idx, Value::from_i64(next)));
        assert!(views.lists[0].is_some());
        assert!(views.lists[1].is_none());
        arrays
            .registers_mut()
            .set(base, VALUE, Value::from_i64(next));
        assert!(arrays.store(0, OWNER, INDEX, VALUE));
    }
    let (_, mut views) = arrays.segment();
    assert!(views.lists.iter().all(Option::is_none));
    assert_eq!(views.get(1, Reg(5), idx).unwrap().try_as_i64(), Some(7));
    assert!(views.lists[0].is_none());
    assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(3));
    assert!(!arrays.store(1, Reg(5), INDEX, VALUE));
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
    assert!(views.permits_store(0, OWNER, idx, value));
    // Simulate a malformed publication set, bypassing the linker's guard.
    arrays.registers_mut().set(base, OWNER, substitute);
    assert!(!arrays.store(0, OWNER, INDEX, VALUE));
    let (_, mut views) = arrays.segment();
    assert!(views.get(0, OWNER, idx).is_none());
    assert!(!views.permits_store(0, OWNER, idx, value));
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(2));
    state.set_reg(OWNER, original);
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(1));
}

#[test]
fn tag_and_view_checks_guard_both_the_old_and_incoming_word() {
    let mut vm = frame(&[Value::from_i64(8), Value::from_bool(true)]);
    let index = Value::from_i64(0);
    let int = param(ArrayElemKind::Int, true);
    let arrays = Arrays::borrow(&mut vm.state, &[int]).unwrap();
    let (_, mut views) = arrays.segment();
    assert!(views.get(0, OWNER, Value::from_i64(1)).is_none());
    assert!(!views.permits_store(0, OWNER, Value::from_i64(1), index));
    assert!(!views.permits_store(0, OWNER, index, Value::from_f64(1.0)));
    assert!(views.get(1, OWNER, index).is_none());
    assert!(views.get(0, INDEX, index).is_none());
    assert!(!views.permits_store(0, INDEX, index, index));
    let arrays = Arrays::borrow(&mut vm.state, &[param(ArrayElemKind::Int, false)]).unwrap();
    let (_, mut readers) = arrays.segment();
    assert!(!readers.permits_store(0, OWNER, index, index));
    assert!(Arrays::borrow(&mut vm.state, &[]).is_some());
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
        let mut vm = frame(&[Value::from_i64(11)]);
        let state = &mut vm.state;
        let owner = state.get_reg(OWNER);
        let params = [param(ArrayElemKind::Int, true)];
        let views = Arrays::borrow(state, &params).unwrap();
        let target = if descriptor {
            owner.as_ptr::<ObjectHeader>()
        } else {
            views.views[0].as_ref().unwrap().backing as *mut ObjectHeader
        };
        // SAFETY: the fixture's descriptor and managed backing are live.
        // No view is used across the capability change.
        unsafe { (*target).attenuate_capabilities(!Capabilities::WRITE) };
        assert!(Arrays::borrow(state, &params).is_none());
        let reads = [param(ArrayElemKind::Int, false)];
        assert!(Arrays::borrow(state, &reads).is_some());
        // SAFETY: the same allocation remains live and no read loan survives.
        unsafe { (*target).attenuate_capabilities(!Capabilities::READ) };
        assert!(Arrays::borrow(state, &reads).is_none());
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
        let arrays = Arrays::borrow(state, &params).unwrap();
        let (_, mut views) = arrays.segment();
        assert!(views.get(0, OWNER, first).is_some());
        assert!(views.get(0, OWNER, second).is_none());
        assert!(!views.permits_store(0, OWNER, second, first));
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
