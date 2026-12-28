//! Run the ordinary CallM handler and stop at the same frame boundary on hits and misses.
use super::{Site, prepared_numeric_call};
use crate::bytecode::encode_instruction;
use crate::instruction::{Instruction, Opcode, Reg, RegRange};
use crate::interpreter::{
    InterpreterError, InterpreterState, dispatch_table::DISPATCH_TABLE, stack::CallStack,
};
use crate::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
use crate::types::{CbgrTier, Mutability, TypeId, TypeParamDescriptor, TypeParamId, TypeRef};
use crate::value::Value;
use std::sync::Arc;

const DST: Reg = Reg(128);
const RECEIVER: Reg = Reg(129);
const ARG: Reg = Reg(130);
const OTHER: Reg = Reg(131);
const COUNT: u16 = 132;
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const RESUME: u32 = 10; // opcode, three wide operands and a wide RegRange

fn image(selector: &str, receiver: Reg, ty: TypeRef) -> VbcModule {
    let mut module = VbcModule::new("probe".into());
    for n in 0..128 {
        module.intern_string(&format!("pad{n}"));
    }
    let selector = module.intern_string(selector);
    let mut caller = FunctionDescriptor::new(module.intern_string("caller"));
    caller.id = FunctionId(0);
    caller.register_count = COUNT;
    encode_instruction(
        &Instruction::CallM {
            dst: DST,
            receiver,
            method_id: selector.0,
            args: RegRange::new(ARG, 1),
        },
        &mut module.bytecode,
    );
    assert_eq!(module.bytecode.len(), RESUME as usize);
    encode_instruction(&Instruction::Ret { value: DST }, &mut module.bytecode);
    caller.bytecode_length = module.bytecode.len() as u32;
    module.add_function(caller);

    let mut body = FunctionDescriptor::new(selector);
    body.id = FunctionId(1);
    body.register_count = 2;
    body.has_source_body = true;
    for (name, type_ref) in [("self", ty), ("value", INT)] {
        body.params.push(ParamDescriptor {
            name: module.intern_string(name),
            type_ref,
            ..Default::default()
        });
    }
    body.bytecode_offset = module.bytecode.len() as u32;
    encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut module.bytecode);
    body.bytecode_length = module.bytecode.len() as u32 - body.bytecode_offset;
    module.add_function(body);
    module
}

fn start(module: VbcModule) -> InterpreterState {
    let mut s = InterpreterState::new(Arc::new(module));
    s.call_stack
        .push_frame(FunctionId(0), COUNT, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(COUNT);
    s.set_reg(RECEIVER, Value::from_i64(11));
    s.set_reg(ARG, Value::from_i64(23));
    s.set_reg(OTHER, Value::from_i64(37));
    s.set_pc(1);
    s
}

fn hit(s: &InterpreterState) -> bool {
    Site::numeric(s)
        .and_then(|site| prepared_numeric_call(s, site))
        .is_some()
}

fn invoke(s: &mut InterpreterState) -> Result<(), InterpreterError> {
    assert_eq!(s.pc(), 1);
    DISPATCH_TABLE[Opcode::CallM as usize](s).map(|_| ())
}

fn leave(s: &mut InterpreterState) {
    let frame = s.call_stack.pop_frame().unwrap();
    assert_eq!(frame.function, FunctionId(1));
    assert_eq!(frame.return_pc, RESUME);
    assert_eq!(frame.return_reg, DST);
    assert!(!frame.parameter_convention_checked);
    s.registers.pop_frame(frame.reg_base);
    assert_eq!(s.pc(), RESUME);
    s.set_pc(1);
}

fn warm() -> InterpreterState {
    let mut s = start(image("Int.probe", RECEIVER, INT));
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(11));
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(23));
    leave(&mut s);
    assert!(hit(&s));
    s
}

// Exercise the same entry used by both bound plans and freshly selected
// methods. Distinct spellings, a missing string, and a missing parameter
// have different legacy behavior even at the same target slot.
#[test]
fn resolved_entry_rebinds_named_self_and_checks_the_live_borrow_each_time() {
    let mut s = start(image("Example.method", RECEIVER, INT));
    let invoke_target = |s: &mut InterpreterState, value: Value| {
        s.set_pc(RESUME);
        super::enter_resolved_method(
            s,
            FunctionId(1),
            value,
            RECEIVER,
            RegRange::new(ARG, 1),
            DST,
            None,
        )
        .map(|_| ())
    };
    for mutable in [false, true] {
        let kind = if mutable {
            Mutability::Mutable
        } else {
            Mutability::Immutable
        };
        let body = &mut Arc::make_mut(&mut s.module).functions[1];
        body.params[0].type_ref = TypeRef::reference(INT, kind, CbgrTier::Tier0);
        for value in [11, 17] {
            s.set_reg(RECEIVER, Value::from_i64(value));
            let slot = s.registers.physical_slot(u32::from(RECEIVER.0));
            let expected = Value::cbgr_regref(slot, s.registers.get_generation(slot), mutable);
            invoke_target(&mut s, Value::from_i64(value)).unwrap();
            assert_eq!(s.get_reg(Reg(0)).to_bits(), expected.to_bits());
            assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(23));
            leave(&mut s);
            assert!(matches!(
                invoke_target(&mut s, Value::from_i64(value + 1)),
                Err(InterpreterError::InvalidOperand { .. })
            ));
            assert_eq!(s.pc(), RESUME);
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.registers.top(), usize::from(COUNT));
        }
    }
    // Missing string remains an unborrowed positional receiver, even with
    // a reference ABI. A present non-self parameter takes argument zero.
    Arc::make_mut(&mut s.module).functions[1].params[0].name = crate::types::StringId(u32::MAX);
    invoke_target(&mut s, Value::from_i64(99)).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(99));
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(23));
    leave(&mut s);
    let other = s.module.functions[1].params[1].name;
    Arc::make_mut(&mut s.module).functions[1].params[0].name = other;
    invoke_target(&mut s, Value::from_i64(99)).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(23));
    leave(&mut s);
    Arc::make_mut(&mut s.module).functions[1].params.clear();
    invoke_target(&mut s, Value::from_i64(99)).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(23));
    leave(&mut s);
}

#[test]
fn prepared_call_reads_live_values_and_respects_polymorphic_receivers() {
    let mut s = warm();
    for protocol in [true, false] {
        let bound = Site::current(&s, protocol).unwrap();
        assert!(s.bound_cache.prefix(&s.module, bound).is_none());
    }
    s.set_reg(RECEIVER, Value::from_i64(-15));
    s.set_reg(ARG, Value::from_i64(41));
    assert!(hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(-15));
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(41));
    assert!(s.call_stack.current_generic_witnesses().is_none());
    leave(&mut s);
    for other in [
        Value::from_f64(1.5),
        Value::from_bool(true),
        Value::from_i64(i64::MAX),
    ] {
        s.set_reg(RECEIVER, other);
        assert!(!hit(&s));
    }
    let slot = s.registers.physical_slot(u32::from(OTHER.0));
    let borrowed = Value::cbgr_regref(slot, s.registers.get_generation(slot), false);
    s.set_reg(RECEIVER, borrowed);
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(37));
    leave(&mut s);
    assert_eq!(s.get_reg(RECEIVER).to_bits(), borrowed.to_bits());
    s.set_reg(RECEIVER, Value::from_i64(9));
    assert!(hit(&s));
}

#[test]
fn plain_float_plan_rechecks_carrier_and_uses_the_current_frame_layout() {
    let ty = TypeRef::Concrete(TypeId::FLOAT);
    let mut s = start(image("Float.probe", RECEIVER, ty.clone()));
    for (index, x) in [1.5, -0.0, f64::INFINITY, -7.25].into_iter().enumerate() {
        let value = Value::from_f64(x);
        s.set_reg(RECEIVER, value);
        s.set_reg(ARG, Value::from_i64(index as i64));
        assert_eq!(hit(&s), index > 0);
        invoke(&mut s).unwrap();
        assert_eq!(s.get_reg(Reg(0)).bits(), value.bits());
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(index as i64));
        assert_eq!(s.call_stack.current().unwrap().reg_count, 2);
        leave(&mut s);
    }
    let slot = u32::from(OTHER.0);
    for other in [
        Value::from_i64(1),
        Value::from_i64(i64::MAX),
        Value::cbgr_regref(slot, s.registers.get_generation(slot), false),
    ] {
        s.set_reg(RECEIVER, other);
        assert!(!hit(&s));
    }
    s.set_reg(RECEIVER, Value::from_f64(2.0));
    assert!(hit(&s));
    Arc::make_mut(&mut s.module).functions[1].register_count = 4;
    for cached in [false, true] {
        assert_eq!(hit(&s), cached);
        invoke(&mut s).unwrap();
        assert_eq!(s.call_stack.current().unwrap().reg_count, 4);
        leave(&mut s);
    }
    let body = &mut Arc::make_mut(&mut s.module).functions[1];
    body.params[0].type_ref = TypeRef::reference(ty, Mutability::Mutable, CbgrTier::Tier0);
    for _ in 0..2 {
        assert!(!hit(&s));
        invoke(&mut s).unwrap();
        let receiver = s.get_reg(Reg(0));
        assert!(receiver.is_cbgr_regref() && receiver.cbgr_regref_is_mut());
        assert_eq!(receiver.cbgr_regref_abs(), u32::from(RECEIVER.0));
        leave(&mut s);
    }
}

#[test]
fn float_plan_preserves_observers_and_never_grants_a_generic_call() {
    let ty = TypeRef::Concrete(TypeId::FLOAT);
    let mut generic = image("Float.probe", RECEIVER, ty.clone());
    let param = TypeParamDescriptor {
        name: generic.intern_string("T"),
        id: TypeParamId(0),
        ..Default::default()
    };
    generic.functions[1].type_params.push(param);
    let mut s = start(generic);
    s.set_reg(RECEIVER, Value::from_f64(5.5));
    invoke(&mut s).unwrap();
    leave(&mut s);
    assert!(!hit(&s));
    *Arc::make_mut(&mut s.module) = image("Float.probe", RECEIVER, ty);
    invoke(&mut s).unwrap();
    leave(&mut s);
    assert!(hit(&s));
    s.grad_recording = true;
    assert!(!hit(&s));
    s.grad_recording = false;
    s.pending_deref_receiver = Some(Value::from_f64(3.25));
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).bits(), Value::from_f64(3.25).bits());
    leave(&mut s);
    assert!(hit(&s));
    s.enable_method_dispatch_profile(2).unwrap();
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    leave(&mut s);
    let report = s.method_dispatch_report().unwrap();
    assert_eq!(report.rows.len(), 1);
    assert_eq!(report.rows[0].pc, 0);
    assert_eq!(report.rows[0].count, 1);
}

#[test]
fn replacing_the_image_redecodes_the_register_and_rechecks_intercepts() {
    let mut s = warm();
    *Arc::make_mut(&mut s.module) = image("Int.probe", OTHER, INT);
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(37));
    leave(&mut s);
    assert!(hit(&s));
    *Arc::make_mut(&mut s.module) = image("Int.block_on", RECEIVER, INT);
    for _ in 0..2 {
        assert!(!hit(&s));
        invoke(&mut s).unwrap();
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(DST).try_as_i64(), Some(23));
        assert_eq!(s.pc(), RESUME);
        s.set_pc(1);
    }
}

#[test]
fn declaration_controls_admission_independently_of_the_integer_carrier() {
    let mut generic = image("Int.probe", RECEIVER, INT);
    let param = TypeParamDescriptor {
        name: generic.intern_string("T"),
        id: TypeParamId(0),
        ..Default::default()
    };
    generic.functions[1].type_params.push(param);
    for module in [
        generic,
        image("Float.probe", RECEIVER, TypeRef::Concrete(TypeId::FLOAT)),
    ] {
        let mut s = start(module);
        invoke(&mut s).unwrap();
        leave(&mut s);
        assert!(!hit(&s));
    }
    let mut s = start(image(
        "Int.write",
        RECEIVER,
        TypeRef::Reference {
            inner: Box::new(INT),
            tier: CbgrTier::Tier1,
            mutability: Mutability::Mutable,
        },
    ));
    invoke(&mut s).unwrap();
    let borrowed = s.get_reg(Reg(0));
    assert!(borrowed.is_cbgr_regref() && borrowed.cbgr_regref_is_mut());
    assert_eq!(borrowed.cbgr_regref_abs(), u32::from(RECEIVER.0));
    leave(&mut s);
    assert!(!hit(&s));
}

#[test]
fn sidecars_redispatch_ad_and_profiling_remain_observable() {
    let mut s = warm();
    s.pending_deref_receiver = Some(Value::from_i64(47));
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(47));
    leave(&mut s);
    assert!(s.pending_deref_receiver.is_none());
    s.pending_call_witness = Some(Box::new([TypeRef::Generic(TypeParamId(0))]));
    assert!(!hit(&s));
    assert!(matches!(
        invoke(&mut s),
        Err(InterpreterError::InvalidBytecode { pc: 0, .. })
    ));
    assert!(s.pending_call_witness.is_none());
    assert_eq!(s.call_stack.depth(), 1);
    s.set_pc(1);
    s.pending_call_witness = Some(Box::new([INT]));
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    assert_eq!(s.call_stack.current_generic_witnesses().unwrap(), &[INT]);
    leave(&mut s);
    s.grad_recording = true;
    assert!(!hit(&s));
    s.grad_recording = false;
    assert!(hit(&s));
    s.enable_method_dispatch_profile(2).unwrap();
    assert!(!hit(&s));
    invoke(&mut s).unwrap();
    leave(&mut s);
    let report = s.method_dispatch_report().unwrap();
    assert_eq!(report.rows.len(), 1);
    assert_eq!(report.rows[0].pc, 0);
    assert_eq!(report.rows[0].count, 1);
}

#[test]
fn shortened_operands_and_exhausted_stack_keep_their_error_pcs() {
    let mut s = warm();
    for end in 1..RESUME {
        s.call_stack.current_mut().unwrap().operand_end = end;
        assert!(!hit(&s));
        let expected = match end {
            1 | 2 => 1,
            3 | 4 => 3,
            5 | 6 => 5,
            _ => 7,
        };
        assert!(
            matches!(invoke(&mut s), Err(InterpreterError::InvalidBytecode { pc, .. }) if pc == expected as usize)
        );
        assert_eq!(s.pc(), expected);
        s.set_pc(1);
    }
    s.call_stack = CallStack::with_max_depth(1);
    s.call_stack
        .push_frame(FunctionId(0), COUNT, 0, Reg(0))
        .unwrap();
    s.set_pc(1);
    assert!(hit(&s));
    assert!(matches!(
        invoke(&mut s),
        Err(InterpreterError::StackOverflow {
            depth: 1,
            max_depth: 1
        })
    ));
    assert_eq!(s.pc(), RESUME);
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.registers.top(), usize::from(COUNT));
}
