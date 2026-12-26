//! Enter the actual instruction handlers. Stop at frame entry to inspect
//! live values, witnesses and the caller's return PC, including on failure.
use super::*;
use crate::bytecode::encode_instruction;
use crate::instruction::{Instruction, Opcode, Reg, RegRange};
use crate::interpreter::{InterpreterError, InterpreterState, dispatch_table::DISPATCH_TABLE};
use crate::module::{FunctionDescriptor, ParamDescriptor};
use crate::types::{
    ProtocolImpl, TypeDescriptor, TypeKind, TypeParamDescriptor, TypeParamId, VariantDescriptor,
};
use crate::value::Value;

const OWNER: TypeId = TypeId(700);
const PROTOCOL: TypeId = TypeId(701);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const ARG: Reg = Reg(130);
const RECEIVER: Reg = Reg(129);

fn activation(element: TypeRef) -> (InterpreterState, u32, u32) {
    let mut m = VbcModule::new("probe".into());
    let mut proto = TypeDescriptor {
        id: PROTOCOL,
        name: m.intern_string("Read"),
        kind: TypeKind::Protocol,
        ..Default::default()
    };
    proto.variants.push(VariantDescriptor {
        name: m.intern_string("read"),
        ..Default::default()
    });
    m.types.push(proto);
    let param = TypeParamDescriptor {
        name: m.intern_string("T"),
        id: TypeParamId(0),
        ..Default::default()
    };
    let mut owner = TypeDescriptor {
        id: OWNER,
        name: m.intern_string("Reader"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    owner.type_params.push(param.clone());
    owner.protocols.push(ProtocolImpl {
        protocol: ProtocolId(PROTOCOL.0),
        methods: vec![1],
        source_implementation: None,
        application: None,
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    });
    m.types.push(owner);
    for i in 0..128 {
        m.intern_string(&format!("padding{i}"));
    }
    let selector = m.intern_string("dyn:probe.Read.read");
    let mut caller = FunctionDescriptor::new(m.intern_string("caller"));
    caller.id = FunctionId(0);
    caller.register_count = ARG.0 + 1;
    if element.is_generic() {
        caller.type_params.push(param.clone());
    }
    encode_instruction(
        &Instruction::BindMethodReceiver {
            type_ref: TypeRef::instantiated(OWNER, [element]),
        },
        &mut m.bytecode,
    );
    let call = m.bytecode.len() as u32;
    encode_instruction(
        &Instruction::CallM {
            dst: Reg(128),
            receiver: RECEIVER,
            method_id: selector.0,
            args: RegRange::new(ARG, 1),
        },
        &mut m.bytecode,
    );
    let resume = m.bytecode.len() as u32;
    assert_eq!(resume, call + 10); // opcode, three wide operands and RegRange
    encode_instruction(&Instruction::Ret { value: Reg(128) }, &mut m.bytecode);
    caller.bytecode_length = m.bytecode.len() as u32;
    m.add_function(caller);

    let mut body = FunctionDescriptor::new(m.intern_string("Reader.read"));
    body.id = FunctionId(1);
    body.parent_type = Some(OWNER);
    body.register_count = 2;
    body.has_source_body = true;
    let pattern = TypeRef::instantiated(OWNER, [TypeRef::Generic(param.id)]);
    body.type_params.push(param);
    body.semantic_params = Some(List::from_iter([Some(pattern.clone()), Some(INT)]));
    for (name, ty) in [("self", pattern), ("value", INT)] {
        body.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: ty,
            ..Default::default()
        });
    }
    body.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut m.bytecode);
    body.bytecode_length = m.bytecode.len() as u32 - body.bytecode_offset;
    m.add_function(body);

    let mut s = InterpreterState::new(Arc::new(m));
    s.call_stack
        .push_frame(FunctionId(0), ARG.0 + 1, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(ARG.0 + 1);
    (s, call, resume)
}

fn invoke(s: &mut InterpreterState) -> Result<(), InterpreterError> {
    s.set_pc(1);
    DISPATCH_TABLE[Opcode::Extended as usize](s).map(|_| ())
}

fn leave(s: &mut InterpreterState, resume: u32) {
    let frame = s.call_stack.pop_frame().unwrap();
    assert_eq!(frame.function, FunctionId(1));
    assert_eq!(frame.return_pc, resume);
    assert_eq!(frame.return_reg, Reg(128));
    assert!(!frame.parameter_convention_checked);
    s.registers.pop_frame(frame.reg_base);
    assert_eq!(s.pc(), resume);
}

#[test]
fn a_closed_prefix_shares_the_witness_but_reads_the_live_frame() {
    let (mut s, call, resume) = activation(INT);
    for n in [31, 69] {
        s.set_reg(RECEIVER, Value::from_i64(n));
        s.set_reg(ARG, Value::from_i64(n + 2));
        invoke(&mut s).unwrap();
        assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(n));
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(n + 2));
        let (_, plan) = s.bound_cache.prefixes.iter().flatten().next().unwrap();
        let frame = s.call_stack.current_generic_witnesses().unwrap();
        assert_eq!(frame, &[INT]);
        assert!(std::ptr::eq(frame, plan.witnesses.as_deref().unwrap()));
        leave(&mut s, resume);
        assert!(s.call_stack.current_generic_witnesses().is_none());
    }
    assert_eq!(s.bound_cache.application_hits, 0);

    s.pending_deref_receiver = Some(Value::from_i64(71));
    invoke(&mut s).unwrap();
    assert!(s.pending_deref_receiver.is_none());
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(71));
    leave(&mut s, resume);
    assert_eq!(s.get_reg(RECEIVER).try_as_i64(), Some(69));
    assert_eq!(s.bound_cache.application_hits, 1);

    s.pending_call_witness = Some(Box::new([TypeRef::Generic(TypeParamId(0))]));
    assert!(
        matches!(invoke(&mut s), Err(InterpreterError::InvalidBytecode { pc, .. }) if pc == call as usize)
    );
    assert!(s.pending_call_witness.is_none());
    assert_eq!(s.call_stack.depth(), 1);
    s.enable_method_dispatch_profile(2).unwrap();
    invoke(&mut s).unwrap();
    leave(&mut s, resume);
    let report = s.method_dispatch_report().unwrap();
    assert_eq!(report.rows.len(), 1);
    assert_eq!(report.rows[0].pc, call);
    assert_eq!(report.rows[0].count, 1);
}

#[test]
fn a_substituted_receiver_is_not_a_closed_prefix() {
    let (mut s, _, resume) = activation(TypeRef::Generic(TypeParamId(0)));
    for ty in [TypeId::INT, TypeId::BOOL, TypeId::INT] {
        let expected = [TypeRef::Concrete(ty)];
        s.call_stack
            .set_generic_witnesses(Box::new(expected.clone()));
        invoke(&mut s).unwrap();
        assert_eq!(s.call_stack.current_generic_witnesses().unwrap(), &expected);
        assert!(s.bound_cache.prefixes.is_empty());
        leave(&mut s, resume);
        assert_eq!(s.call_stack.current_generic_witnesses().unwrap(), &expected);
        s.call_stack.clear_current_generic_witnesses();
    }
}

#[test]
fn wide_operands_keep_their_error_pc_on_plain_and_warm_bound_calls() {
    let (mut s, call, resume) = activation(INT);
    invoke(&mut s).unwrap();
    leave(&mut s, resume);
    for end in 1..10 {
        let expected = call
            + match end {
                1 | 2 => 1,
                3 | 4 => 3,
                5 | 6 => 5,
                _ => 7,
            };
        s.call_stack.current_mut().unwrap().operand_end = call + end;
        for op in [Opcode::CallM, Opcode::Extended] {
            s.set_pc(if op == Opcode::CallM { call + 1 } else { 1 });
            let err = DISPATCH_TABLE[op as usize](&mut s).unwrap_err();
            assert!(
                matches!(err, InterpreterError::InvalidBytecode { pc, .. } if pc == expected as usize)
            );
            assert_eq!(s.pc(), expected);
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.registers.top(), usize::from(ARG.0 + 1));
        }
    }
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    Arc::make_mut(&mut s.module).bytecode[call as usize] = Opcode::RetV as u8;
    assert!(matches!(
        invoke(&mut s),
        Err(InterpreterError::Panic { .. })
    ));
    assert_eq!(s.pc(), call + 1);
    assert_eq!(s.call_stack.depth(), 1);
}
