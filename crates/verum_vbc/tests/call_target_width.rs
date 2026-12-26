//! Calls must not ignore high bits of a function id or method selector.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, VbcModule,
    bytecode::{decode_instruction, encode_instruction},
    encoding::{decode_varint, encode_varint},
    instruction::{Reg, RegRange},
    interpreter::{Interpreter, InterpreterError, InterpreterImage},
    module::XMOD_CALL_ID_BAND_BASE,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn check(op: I, operand: usize) {
    let mut bytes = vec![];
    encode_instruction(&op, &mut bytes);
    let mut end = operand;
    assert_eq!(
        decode_varint(&bytes, &mut end).unwrap(),
        u64::from(u32::MAX)
    );
    assert_eq!(decode_instruction(&bytes, &mut 0).unwrap(), op);
    let reason = match op {
        I::Spawn { .. } => "invalid spawn target",
        _ => "call target exceeds its wire bound",
    };
    // Both a concrete function and an external band number must remain
    // inaccessible through a wider operand, regardless of its suffix.
    for low in [0, XMOD_CALL_ID_BAND_BASE] {
        let mut module = VbcModule::new("width".into());
        for name in ["main", "unused"] {
            let mut f = FunctionDescriptor::new(module.intern_string(name));
            f.id = FunctionId(module.functions.len() as u32);
            f.register_count = 1;
            f.has_source_body = true;
            f.bytecode_offset = module.bytecode.len() as u32;
            if name == "unused" {
                module.bytecode.extend_from_slice(&bytes[..operand]);
                encode_varint((1_u64 << 32) | u64::from(low), &mut module.bytecode);
                module.bytecode.extend_from_slice(&bytes[end..]);
            }
            encode_instruction(&I::RetV, &mut module.bytecode);
            f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
            module.add_function(f);
        }
        module.header.function_table_count = 2;
        let wire = serialize_module(&module).unwrap();
        let rejected = InterpreterImage::decode(&wire)
            .err()
            .expect("invalid unused call");
        assert!(rejected.to_string().contains(reason), "{op:?}: {rejected}");

        let mut vm = Interpreter::try_new(module.into()).unwrap();
        let error = vm.execute_function(FunctionId(1)).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::InvalidBytecode { pc, message }
            if *pc == operand && message.contains(reason)),
            "{op:?}: {error:?}"
        );
    }
}

#[test]
fn call_selectors_are_checked_before_dispatch() {
    let dst = Reg(0);
    let args = RegRange::default();
    let func_id = u32::MAX;
    check(I::Call { dst, func_id, args }, 2);
    check(I::TailCall { func_id, args }, 1);
    check(
        I::CallG {
            dst,
            func_id,
            type_args: vec![],
            args,
        },
        2,
    );
    check(
        I::CallM {
            dst,
            receiver: dst,
            method_id: func_id,
            args,
        },
        3,
    );
    check(
        I::CallV {
            dst,
            receiver: dst,
            vtable_slot: func_id,
            args,
        },
        3,
    );
}

#[test]
fn deferred_targets_are_checked_before_capture_or_spawn() {
    let dst = Reg(0);
    let args = RegRange::default();
    let func_id = u32::MAX;
    check(I::GenCreate { dst, func_id, args }, 2);
    for lexical_types in [vec![], vec![TypeRef::Concrete(TypeId::INT)]] {
        let operand = if lexical_types.is_empty() { 2 } else { 3 };
        check(
            I::Spawn {
                dst,
                func_id,
                lexical_types,
                args,
            },
            operand,
        );
    }
    for (typed, owns_captures) in [(false, false), (true, false), (true, true)] {
        check(
            I::NewClosure {
                dst,
                func_id,
                captures: vec![],
                owns_captures,
                capture_types: typed.then(|| vec![]),
                lexical_types: vec![],
            },
            if typed { 3 } else { 2 },
        );
    }
}
