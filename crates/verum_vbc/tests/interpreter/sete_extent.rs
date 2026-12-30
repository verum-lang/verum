//! Compare the ordinary SetE handler with the admission decision taken
//! before the native entry. These checks also run on non-JIT hosts.
use super::super::resolve_live_list_view;
use super::*;
use crate::{
    interpreter::{CbgrTarget, CbgrViolationKind},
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
    let state = &mut vm.state;
    state.set_reg(Reg(0), receiver);
    state.set_reg(Reg(1), index);
    state.set_reg(Reg(2), Value::from_i64(91));
    state.set_pc(1);
    DISPATCH_TABLE[Opcode::SetE as usize](state).map(|_| ())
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
