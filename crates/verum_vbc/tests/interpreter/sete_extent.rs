//! Compare the ordinary SetE handler with the admission decision taken
//! before the native entry. These checks also run on non-JIT hosts.
use super::super::resolve_live_list_view;
use super::*;
use crate::{
    interpreter::{
        CbgrTarget, CbgrViolationKind,
        dispatch_table::handlers::{
            jit_views::{resolve_chain_owners, resolve_live_view_table},
            memory_collections::{get_index, set_field},
        },
    },
    jit::{
        JitArrayView,
        verify::{ArrayElemKind, VerifiedArrayViewParam, ViewKind},
    },
    value::Capabilities,
};

fn writer() -> Interpreter {
    let mut module = VbcModule::new("write_extent".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("update"));
    entry.id = FunctionId(0);
    entry.register_count = 5;
    encode_instruction(
        &Instruction::SetE {
            arr: Reg(0),
            idx: Reg(1),
            value: Reg(2),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    entry.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(entry);
    let mut vm = Interpreter::new(module.into());
    let state = &mut vm.state;
    state
        .call_stack
        .push_frame(FunctionId(0), 5, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(5);
    state.config.cbgr_enabled = true;
    vm
}

fn update(vm: &mut Interpreter, receiver: Value, index: Value) -> Result<(), InterpreterError> {
    update_value(vm, receiver, index, Value::from_i64(91))
}

fn update_value(
    vm: &mut Interpreter,
    receiver: Value,
    index: Value,
    value: Value,
) -> Result<(), InterpreterError> {
    let state = &mut vm.state;
    state.set_reg(Reg(0), receiver);
    state.set_reg(Reg(1), index);
    state.set_reg(Reg(2), value);
    state.set_pc(1);
    DISPATCH_TABLE[Opcode::SetE as usize](state).map(|_| ())
}

fn read_first(vm: &mut Interpreter, receiver: Value) -> Result<Value, InterpreterError> {
    vm.state.set_reg(Reg(0), receiver);
    vm.state.set_reg(Reg(1), Value::from_i64(0));
    get_index(&mut vm.state, Reg(2), Reg(0), Reg(1))?;
    Ok(vm.state.get_reg(Reg(2)))
}

fn element(vm: &Interpreter, owner: Value) -> i64 {
    super::super::Storage::from_owner(&vm.state, owner, super::super::Extent::LiveRead)
        .unwrap()
        .read(0)
        .unwrap()
        .try_as_i64()
        .unwrap()
}

fn denied(result: Result<(), InterpreterError>, bit: u16) {
    assert!(matches!(
        result,
        Err(InterpreterError::CapabilityDenied { required, actual })
            if required == u64::from(bit) && actual & required == 0
    ));
}

#[test]
fn direct_and_packed_array_fallback_preserves_the_entire_loan() {
    use super::super::{ViewStorage as Shape, resolve_live_indexed_view as resolve};
    use crate::interpreter::heap::typed_array_element_spec;
    let shape = Shape::Array { length: Some(1) };
    for kind in [
        TypeId::ARRAY,
        TypeId::U8,
        TypeId::U16,
        TypeId::U32,
        TypeId::U64,
        TypeId::F32,
        TypeId::F64,
    ] {
        let mut vm = writer();
        let (owner, zero, next) = if let Some((width, float)) = typed_array_element_spec(kind) {
            let object = vm
                .state
                .heap
                .alloc_with_init(kind, width, |data| data.fill(0))
                .unwrap();
            let (zero, next) = if float {
                (Value::from_f64(0.0), Value::from_f64(91.5))
            } else {
                (Value::from_i64(0), Value::from_i64(91))
            };
            (Value::from_ptr(object.as_ptr()), zero, next)
        } else {
            let zero = Value::from_i64(0);
            (slots(&mut vm, kind, &[zero]), zero, Value::from_i64(91))
        };
        vm.state.set_reg(Reg(4), owner);
        let outer = Value::cbgr_regref(3, vm.state.registers.get_generation(3), true);
        let generation = vm.state.registers.get_generation(4);
        for mutable in [false, true] {
            let inner = Value::cbgr_regref(4, generation, mutable);
            vm.state.set_reg(Reg(3), inner);
            for loan in [inner, outer] {
                assert_eq!(
                    resolve::<false>(&vm.state, loan, shape, true).is_some(),
                    kind == TypeId::ARRAY && mutable,
                );
                let result = update_value(&mut vm, loan, Value::from_i64(0), next);
                if mutable {
                    result.unwrap();
                } else {
                    denied(result, Capabilities::WRITE);
                }
                let expected = if mutable { next } else { zero };
                assert_eq!(read_first(&mut vm, loan).unwrap().bits(), expected.bits());
            }
        }
        vm.state.registers.bump_generation(4);
        assert!(resolve::<false>(&vm.state, outer, shape, true).is_none());
        assert!(matches!(
            update_value(&mut vm, outer, Value::from_i64(0), zero),
            Err(InterpreterError::CbgrPanic { failure, .. })
                if failure.kind == CbgrViolationKind::GenerationMismatch
        ));
        assert_eq!(read_first(&mut vm, owner).unwrap().bits(), next.bits());
    }
}

#[test]
fn fallback_checks_current_owner_rights_before_touching_the_element() {
    use super::super::{ViewStorage as Shape, resolve_live_indexed_view as resolve};
    let shape = Shape::Array { length: None };
    for missing in [Capabilities::READ, Capabilities::WRITE] {
        let mut vm = writer();
        let owner = slots(&mut vm, TypeId::ARRAY, &[Value::from_i64(73)]);
        assert!(resolve::<false>(&vm.state, owner, shape, true).is_some());
        let header = owner.as_ptr::<crate::interpreter::ObjectHeader>();
        // SAFETY: the live fixture has no outstanding view.
        unsafe { (*header).attenuate_capabilities(!missing) };
        assert!(resolve::<false>(&vm.state, owner, shape, true).is_none());
        assert_eq!(
            resolve::<false>(&vm.state, owner, shape, false).is_some(),
            missing != Capabilities::READ
        );
        denied(update(&mut vm, owner, Value::from_i64(0)), missing);
        let result = read_first(&mut vm, owner);
        if missing == Capabilities::READ {
            denied(result.map(|_| ()), missing);
            assert_eq!(vm.state.get_reg(Reg(2)).try_as_i64(), Some(91));
        } else {
            assert_eq!(result.unwrap().try_as_i64(), Some(73));
        }
    }
}

#[test]
fn shared_map_index_cannot_reach_insert_or_replace() {
    use crate::interpreter::dispatch_table::handlers::empty_collection::Storage;
    let mut vm = writer();
    let (object, _) = Storage::Map.allocate(&mut vm.state, 4).unwrap();
    let owner = Value::from_ptr(object.as_ptr());
    vm.state.set_reg(Reg(4), owner);
    let shared = Value::cbgr_regref(4, vm.state.registers.get_generation(4), false);
    let key = Value::from_i64(0);
    denied(update(&mut vm, shared, key), Capabilities::WRITE);
    assert_eq!(
        read_first(&mut vm, shared).unwrap().bits(),
        Value::unit().bits()
    );
    update_value(&mut vm, owner, key, Value::from_i64(42)).unwrap();
    denied(update(&mut vm, shared, key), Capabilities::WRITE);
    assert_eq!(read_first(&mut vm, owner).unwrap().try_as_i64(), Some(42));
}

#[test]
fn reference_chain_cannot_restore_a_shared_loan() {
    for kind in [TypeId::LIST, TypeId::BYTE_LIST] {
        let mut vm = writer();
        let backing = one_element(&mut vm, kind);
        let owner = list(&mut vm, kind, 1, 1, Value::from_ptr(backing.as_ptr()));
        vm.state.set_reg(Reg(4), owner);
        let generation = vm.state.registers.get_generation(4);
        let loan = Value::cbgr_regref(3, vm.state.registers.get_generation(3), true);
        for mutable in [false, true] {
            let inner = Value::cbgr_regref(4, generation, mutable);
            vm.state.set_reg(Reg(3), inner);
            let managed = kind == TypeId::LIST;
            assert_eq!(
                resolve_live_list_view(&vm.state, loan, false).is_some(),
                managed
            );
            assert_eq!(
                resolve_live_list_view(&vm.state, loan, true).is_some(),
                managed && mutable
            );
            if mutable {
                update(&mut vm, loan, Value::from_i64(0)).unwrap();
                assert_eq!(element(&vm, owner), 91);
            } else {
                for r in [inner, loan] {
                    denied(update(&mut vm, r, Value::from_i64(0)), Capabilities::WRITE);
                    assert_eq!(element(&vm, owner), 73);
                }
            }
        }
        vm.state.registers.bump_generation(4);
        vm.state.set_reg(Reg(4), owner);
        assert!(resolve_live_list_view(&vm.state, loan, true).is_none());
        assert!(matches!(
            update(&mut vm, loan, Value::from_i64(0)),
            Err(InterpreterError::CbgrPanic { failure, .. })
                if failure.kind == CbgrViolationKind::GenerationMismatch
                    && failure.target == CbgrTarget::Register(4)
        ));
        assert_eq!(element(&vm, owner), 91);
    }
}

#[test]
fn managed_views_recheck_both_allocations_for_each_access() {
    for descriptor in [false, true] {
        for missing in [Capabilities::READ, Capabilities::WRITE] {
            let mut vm = writer();
            let backing = one_element(&mut vm, TypeId::LIST);
            let owner = list(
                &mut vm,
                TypeId::LIST,
                1,
                1,
                Value::from_ptr(backing.as_ptr()),
            );
            assert!(resolve_live_list_view(&vm.state, owner, true).is_some());
            assert_eq!(read_first(&mut vm, owner).unwrap().try_as_i64(), Some(73));
            let header = if descriptor {
                owner.as_ptr::<crate::interpreter::ObjectHeader>()
            } else {
                backing.as_ptr()
            };
            // SAFETY: both headers belong to distinct, live fixture objects.
            // The previous view is gone and there is no outstanding loan.
            unsafe { (*header).attenuate_capabilities(!missing) };
            assert!(resolve_live_list_view(&vm.state, owner, true).is_none());
            assert_eq!(
                resolve_live_list_view(&vm.state, owner, false).is_some(),
                missing != Capabilities::READ
            );
            denied(update(&mut vm, owner, Value::from_i64(0)), missing);
            let read = read_first(&mut vm, owner);
            if missing == Capabilities::READ {
                denied(read.map(|_| ()), missing);
                assert_eq!(vm.state.get_reg(Reg(2)).try_as_i64(), Some(91));
            } else {
                assert_eq!(read.unwrap().try_as_i64(), Some(73));
            }
            // Inspect the fixture directly even when a language read is disallowed.
            // SAFETY: one_element allocated one initialized Value in this backing.
            let word = unsafe { backing.data_ptr().cast::<Value>().read_unaligned() };
            assert_eq!(word.try_as_i64(), Some(73));
        }
    }
}

#[test]
fn stores_use_the_live_prefix_and_preserve_the_spare_element() {
    let mut vm = writer();
    let backing = slots(
        &mut vm,
        TypeId::UNIT,
        &[Value::from_i64(1), Value::from_i64(2)],
    );
    let owner = list(&mut vm, TypeId::LIST, 1, 2, backing);
    for index in [-1, 1] {
        assert!(matches!(
            update(&mut vm, owner, Value::from_i64(index)),
            Err(InterpreterError::IndexOutOfBounds { index: actual, length: 1 }) if actual == index
        ));
    }
    assert!(update(&mut vm, owner, Value::from_u128(1u128 << 64)).is_err());
    let oversized = list(&mut vm, TypeId::LIST, 1, 3, backing);
    assert!(update(&mut vm, oversized, Value::from_i64(0)).is_err());
    assert!(resolve_live_list_view(&vm.state, oversized, true).is_none());
    let data = super::super::Storage::resolve(&vm.state, owner).unwrap();
    assert_eq!(data.read(0).unwrap().try_as_i64(), Some(1));
    assert_eq!(data.read(1).unwrap().try_as_i64(), Some(2));
}

#[test]
fn live_bridge_subrange_remains_interpreted_and_checks_retirement() {
    use super::super::super::ffi_extended::{
        cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_invalidate,
    };
    let mut vm = writer();
    let base = cbgr_user_allocate(&mut vm.state, 16, 8);
    assert_ne!(base, 0);
    let receiver = list(&mut vm, TypeId::LIST, 1, 1, Value::from_i64(base + 8));
    assert!(resolve_live_list_view(&vm.state, receiver, true).is_none());
    update(&mut vm, receiver, Value::from_i64(0)).unwrap();
    assert_eq!(element(&vm, receiver), 91);
    cbgr_user_invalidate(&mut vm.state, base).unwrap();
    assert!(matches!(
        update(&mut vm, receiver, Value::from_i64(0)),
        Err(InterpreterError::InvalidOperand { message })
            if message.contains("retired bridge allocation")
    ));
    cbgr_user_deallocate(&mut vm.state, base);
}

#[test]
fn native_indexed_view_selects_the_current_storage_each_time() {
    use super::super::{ViewStorage as Shape, resolve_live_indexed_view as resolve};
    let mut vm = writer();
    let direct = slots(&mut vm, TypeId::ARRAY, &[Value::from_i64(101)]);
    let backing = one_element(&mut vm, TypeId::LIST);
    let repeated = list(
        &mut vm,
        TypeId::LIST,
        1,
        1,
        Value::from_ptr(backing.as_ptr()),
    );
    let arg = Value::cbgr_regref(4, vm.state.registers.get_generation(4), true);
    let fixed = Shape::Array { length: Some(1) };
    let dynamic = Shape::Array { length: None };
    let field = Shape::ArrayField { length: 1 };
    let inline_data = direct
        .as_ptr::<u8>()
        .wrapping_add(crate::interpreter::OBJECT_HEADER_SIZE);
    for (receiver, data) in [
        (direct, inline_data),
        (repeated, backing.data_ptr()),
        (direct, inline_data),
    ] {
        vm.state.set_reg(Reg(4), receiver);
        let target = Some((data.cast::<u64>(), 1));
        for shape in [fixed, dynamic] {
            assert_eq!(resolve::<false>(&vm.state, arg, shape, true), target);
            assert_eq!(resolve::<false>(&vm.state, arg, shape, false), target);
        }
        assert_eq!(resolve::<false>(&vm.state, receiver, field, false), target);
        assert_eq!(resolve::<true>(&vm.state, receiver, field, false), target);
        assert!(resolve::<true>(&vm.state, arg, fixed, false).is_none());
        assert_eq!(
            resolve_live_list_view(&vm.state, arg, false).is_some(),
            receiver.bits() == repeated.bits()
        );
        for n in [0, 2, u64::MAX] {
            let mismatch = Shape::Array { length: Some(n) };
            assert!(resolve::<false>(&vm.state, arg, mismatch, false).is_none());
        }
    }
    // A field typed as a fixed array cannot introduce a new array loan.
    assert!(resolve::<false>(&vm.state, arg, field, false).is_none());
    let shared = Value::cbgr_regref(4, vm.state.registers.get_generation(4), false);
    for shape in [fixed, dynamic] {
        assert!(resolve::<false>(&vm.state, shared, shape, false).is_some());
        assert!(resolve::<false>(&vm.state, shared, shape, true).is_none());
    }
    vm.state.registers.bump_generation(4);
    vm.state.set_reg(Reg(4), direct);
    for shape in [fixed, dynamic] {
        assert!(resolve::<false>(&vm.state, arg, shape, false).is_none());
        assert!(resolve::<false>(&vm.state, arg, shape, true).is_none());
    }
}

#[test]
fn native_indexed_view_rejects_non_word_arrays_and_partial_descriptors() {
    use super::super::{ViewStorage as Shape, resolve_live_indexed_view as resolve};
    let mut vm = writer();
    let short = vm.state.heap.alloc(TypeId::ARRAY, 9).unwrap();
    let truncated = slots(&mut vm, TypeId::LIST, &[Value::from_i64(1)]);
    let packed = one_element(&mut vm, TypeId::BYTE_LIST);
    let bytes = list(
        &mut vm,
        TypeId::BYTE_LIST,
        1,
        1,
        Value::from_ptr(packed.as_ptr()),
    );
    let array = slots(&mut vm, TypeId::ARRAY, &[Value::from_i64(7)]);
    for kind in [
        Shape::Array { length: None },
        Shape::Array { length: Some(1) },
        Shape::ArrayField { length: 1 },
    ] {
        for receiver in [Value::from_ptr(short.as_ptr()), truncated, bytes] {
            assert!(resolve::<false>(&vm.state, receiver, kind, false).is_none());
            assert!(resolve::<false>(&vm.state, receiver, kind, true).is_none());
        }
        assert!(resolve::<false>(&vm.state, array, kind, true).is_some());
    }
    let header = array.as_ptr::<crate::interpreter::ObjectHeader>();
    // SAFETY: only the test owns this live fixture, with no pending view.
    unsafe { (*header).attenuate_capabilities(!Capabilities::WRITE) };
    for kind in [
        Shape::Array { length: None },
        Shape::Array { length: Some(1) },
        Shape::ArrayField { length: 1 },
    ] {
        assert!(resolve::<false>(&vm.state, array, kind, true).is_none());
        assert!(resolve::<false>(&vm.state, array, kind, false).is_some());
    }
}

const RECORD: TypeId = TypeId(2301);

fn field_params(length: Option<u64>, writable: bool) -> [VerifiedArrayViewParam; 2] {
    [
        VerifiedArrayViewParam {
            param_idx: 0,
            view_idx: 0,
            writable,
            kind: ViewKind::Record {
                type_id: RECORD,
                field_count: 1,
            },
        },
        VerifiedArrayViewParam {
            param_idx: 0,
            view_idx: 1,
            writable,
            kind: ViewKind::RecordFieldArray {
                owner_view_idx: 0,
                field_idx: 0,
                fixed_len: length,
                elem: ArrayElemKind::Int,
            },
        },
    ]
}

fn field_view(vm: &Interpreter, length: Option<u64>, writable: bool) -> Option<(*mut u64, u64)> {
    let params = field_params(length, writable);
    let mut views = [JitArrayView::default(); 2];
    resolve_live_view_table(&vm.state, vm.state.reg_base(), &params, &mut views)
        .then(|| (views[1].data, views[1].len))
}

#[test]
fn native_record_field_rebinds_after_setf_in_the_same_frame() {
    let mut vm = writer();
    let a = one_element(&mut vm, TypeId::LIST);
    let b = one_element(&mut vm, TypeId::LIST);
    let first = list(&mut vm, TypeId::LIST, 1, 1, Value::from_ptr(a.as_ptr()));
    let second = list(&mut vm, TypeId::LIST, 1, 1, Value::from_ptr(b.as_ptr()));
    let record = slots(&mut vm, RECORD, &[first]);
    let s = &mut vm.state;
    s.set_reg(Reg(0), record);
    let base = s.reg_base();
    let params = field_params(None, false);
    let mut views = [JitArrayView::default(); 2];
    // The record, its register generation and the view table all survive.
    // Only the current field selects the element buffer on each entry.
    for (field, data) in [
        (first, a.data_ptr()),
        (second, b.data_ptr()),
        (first, a.data_ptr()),
    ] {
        s.set_reg(Reg(4), field);
        set_field(s, Reg(0), 0, Reg(4)).unwrap();
        assert!(resolve_live_view_table(s, base, &params, &mut views));
        assert_eq!((views[1].data, views[1].len), (data.cast::<u64>(), 1));
        assert!(resolve_chain_owners(s, base, &params, params.len(), &mut views));
    }
}

#[test]
fn native_record_field_blocks_a_writable_tail_over_the_child_descriptor() {
    let mut vm = writer();
    let backing = one_element(&mut vm, TypeId::LIST);
    let data = Value::from_ptr(backing.as_ptr());
    // The two descriptors share their element buffer. Replacing the field
    // changes which descriptor is live without changing the element view.
    let first = list(&mut vm, TypeId::LIST, 1, 1, data);
    let second = list(&mut vm, TypeId::LIST, 1, 1, data);
    let tail = list(&mut vm, TypeId::LIST, 1, 1, second);
    let descriptor = second
        .as_ptr::<u8>()
        .wrapping_add(crate::interpreter::OBJECT_HEADER_SIZE);
    let record = slots(&mut vm, RECORD, &[first]);
    let s = &mut vm.state;
    let base = s.reg_base();
    s.set_reg(Reg(0), record);
    s.set_reg(Reg(1), tail);
    let [parent, child] = field_params(None, false);
    let mut views = [JitArrayView::default(); 3];
    for field in [first, second, first] {
        s.set_reg(Reg(4), field);
        set_field(s, Reg(0), 0, Reg(4)).unwrap();
        for writable in [false, true] {
            let extra = VerifiedArrayViewParam {
                param_idx: 1,
                view_idx: 2,
                writable,
                kind: ViewKind::DynamicArray {
                    elem: ArrayElemKind::Int,
                },
            };
            let params = [parent, child, extra];
            assert!(resolve_live_view_table(s, base, &params[..2], &mut views));
            assert!(resolve_live_view_table(s, base, &params[2..], &mut views));
            assert_eq!(views[1].data, backing.data_ptr().cast::<u64>());
            // A store via the tail would change the second descriptor's
            // length even though all three element ranges are disjoint.
            assert_eq!(views[2].data, descriptor.cast::<u64>());
            assert_eq!(
                resolve_chain_owners(s, base, &params, params.len(), &mut views),
                !writable
            );
        }
    }
}

#[test]
fn native_record_field_keeps_the_parent_and_child_loan_restrictions() {
    let mut vm = writer();
    let backing = one_element(&mut vm, TypeId::LIST);
    let descriptor = list(
        &mut vm,
        TypeId::LIST,
        1,
        1,
        Value::from_ptr(backing.as_ptr()),
    );
    let target = Some((backing.data_ptr().cast::<u64>(), 1));
    vm.state.set_reg(Reg(4), descriptor);
    for mutable in [false, true] {
        let inner = Value::cbgr_regref(4, vm.state.registers.get_generation(4), mutable);
        let record = slots(&mut vm, RECORD, &[inner]);
        vm.state.set_reg(Reg(3), record);
        for outer in [false, true] {
            let loan = Value::cbgr_regref(3, vm.state.registers.get_generation(3), outer);
            vm.state.set_reg(Reg(0), loan);
            for length in [None, Some(1)] {
                assert_eq!(field_view(&vm, length, false), target);
                assert_eq!(field_view(&vm, length, true).is_some(), mutable && outer);
            }
            assert!(field_view(&vm, Some(2), false).is_none());
        }
    }
    vm.state.registers.bump_generation(4);
    vm.state.set_reg(Reg(4), descriptor);
    assert!(field_view(&vm, None, false).is_none());
    assert!(field_view(&vm, Some(1), false).is_none());

    let direct = slots(&mut vm, TypeId::ARRAY, &[Value::from_i64(21)]);
    let record = slots(&mut vm, RECORD, &[direct]);
    vm.state.set_reg(Reg(0), record);
    assert!(field_view(&vm, Some(1), true).is_some());
    assert!(field_view(&vm, Some(0), false).is_none());
    assert!(field_view(&vm, None, false).is_none());
    for owner in [record, direct] {
        let address = owner.as_ptr::<u8>().addr();
        let ticket = vm
            .state
            .heap
            .project_object_field(address, 0, Capabilities::READ_ONLY)
            .unwrap();
        assert!(field_view(&vm, Some(1), true).is_none());
        assert!(field_view(&vm, Some(1), false).is_some());
        assert!(vm.state.heap.read_projected_element(ticket).is_ok());
        vm.state.heap.revoke_projections(address);
        assert!(field_view(&vm, Some(1), true).is_some());
    }
    let wrong_shape = slots(&mut vm, RECORD, &[direct, direct]);
    vm.state.set_reg(Reg(0), wrong_shape);
    assert!(field_view(&vm, Some(1), false).is_none());
}

#[test]
fn native_write_checks_the_projection_owner_and_the_list_backing() {
    use super::super::{Extent, Storage};
    let mut vm = writer();
    let backing = one_element(&mut vm, TypeId::LIST);
    let owner = list(
        &mut vm,
        TypeId::LIST,
        1,
        1,
        Value::from_ptr(backing.as_ptr()),
    );
    let record = slots(&mut vm, RECORD, &[owner]);
    vm.state.set_reg(Reg(0), record);
    let storage = Storage::from_owner(&vm.state, owner, Extent::LiveRead).unwrap();
    assert!(resolve_live_list_view(&vm.state, owner, true).is_some());
    let slice = storage
        .project(&mut vm.state, Capabilities::READ_ONLY)
        .unwrap();
    assert!(vm.state.heap.has_projections(owner.as_ptr::<u8>().addr()));
    assert!(!vm.state.heap.has_projections(backing.as_ptr().addr()));
    assert!(resolve_live_list_view(&vm.state, slice, false).is_none());
    assert!(resolve_live_list_view(&vm.state, owner, true).is_none());
    for length in [None, Some(1)] {
        assert!(field_view(&vm, length, true).is_none());
        assert!(field_view(&vm, length, false).is_some());
    }
    assert_eq!(
        vm.state
            .heap
            .read_projected_index(slice, 0)
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
    vm.state
        .heap
        .revoke_projections(owner.as_ptr::<u8>().addr());
    assert!(field_view(&vm, Some(1), true).is_some());
    let address = backing.as_ptr().addr();
    let element = vm
        .state
        .heap
        .project_object_field(address, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(field_view(&vm, Some(1), true).is_none());
    assert_eq!(
        vm.state
            .heap
            .read_projected_element(element)
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
    vm.state.heap.revoke_projections(address);
    assert!(field_view(&vm, Some(1), true).is_some());
}

#[test]
fn native_backing_identity_is_recomputed_for_the_same_descriptor_and_payload() {
    use super::super::{DirectList, ViewStorage as Shape, resolve_live_indexed_view as resolve};
    let mut vm = writer();
    let buffer = one_element(&mut vm, TypeId::LIST);
    let header = Value::from_ptr(buffer.as_ptr());
    let payload = Value::from_ptr(buffer.data_ptr());
    let owner = list(&mut vm, TypeId::LIST, 1, 1, header);
    let fields = vm
        .state
        .heap
        .backing_view(owner.as_ptr())
        .data
        .cast::<Value>();
    vm.state.set_reg(Reg(4), owner);
    let loan = Value::cbgr_regref(4, vm.state.registers.get_generation(4), true);
    for (word, exact) in [(header, true), (payload, false), (header, true)] {
        // SAFETY: the fixture owns this three-slot descriptor. No prior
        // indexed access or direct read is outstanding across this store.
        unsafe { fields.add(2).write_unaligned(word) };
        // The ordinary reader accepts both references to the same extent.
        let direct = DirectList::borrow(&vm.state, owner).unwrap();
        assert_eq!(direct.get(0).unwrap().try_as_i64(), Some(73));
        update(&mut vm, loan, Value::from_i64(0)).unwrap();
        assert_eq!(read_first(&mut vm, loan).unwrap().try_as_i64(), Some(91));
        update_value(&mut vm, loan, Value::from_i64(0), Value::from_i64(73)).unwrap();
        for shape in [
            Shape::List,
            Shape::Array { length: None },
            Shape::Array { length: Some(1) },
            Shape::ArrayField { length: 1 },
        ] {
            for writable in [false, true] {
                assert_eq!(
                    resolve::<false>(&vm.state, loan, shape, writable),
                    exact.then_some((buffer.data_ptr().cast(), 1))
                );
            }
        }
    }
    vm.state.registers.bump_generation(4);
    assert!(resolve_live_list_view(&vm.state, loan, false).is_none());
    assert!(resolve_live_list_view(&vm.state, owner, true).is_some());
}

#[test]
fn native_list_extent_preserves_exact_integer_and_empty_backing_rules() {
    let mut vm = writer();
    let buffer = one_element(&mut vm, TypeId::LIST);
    let data = Value::from_ptr(buffer.as_ptr());
    let one = Value::from_i64(1);
    let zero = Value::from_i64(0);
    let boxed = Value::try_from_i64_boxed(1).unwrap();
    let wide = Value::from_u128((1u128 << 64) | 1);
    for (fields, expected) in [
        ([zero, zero, Value::nil()], Some((std::ptr::null_mut(), 0))),
        (
            [zero, one, data],
            Some((buffer.data_ptr().cast::<u64>(), 0)),
        ),
        (
            [boxed, Value::from_i128(1), data],
            Some((buffer.data_ptr().cast(), 1)),
        ),
        ([wide, one, data], None),
        ([one, wide, data], None),
        ([one, one, Value::nil()], None),
        ([one, one, Value::from_i64(buffer.as_ptr() as i64)], None),
        ([one, Value::from_i64(2), data], None),
        ([Value::from_i64(-1), one, data], None),
    ] {
        let owner = slots(&mut vm, TypeId::LIST, &fields);
        for writable in [false, true] {
            assert_eq!(resolve_live_list_view(&vm.state, owner, writable), expected);
        }
    }
}
