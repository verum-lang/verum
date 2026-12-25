//! A cache slot carries no callable identity. Even a slot numerically
//! equal to a valid function ID must never authorize a call.

use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Opcode, Reg, RegRange, TypeId, TypeRef, VbcError,
    VbcModule,
    bytecode::{decode_instruction, encode_instruction},
    deserialize::{deserialize_archive_member_validated, deserialize_module_validated},
    interpreter::{Interpreter, InterpreterError},
    serialize::serialize_module,
    validate::validate_module,
};

const RETIRED: u8 = 0x82;

fn call_module() -> (VbcModule, usize) {
    let mut module = VbcModule::new("call_identity".into());
    let mut caller = FunctionDescriptor::new(module.strings.intern("probe"));
    caller.has_source_body = true;
    caller.register_count = 1;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    let zero = Reg(0);
    encode_instruction(&Instruction::LoadUnit { dst: zero }, &mut module.bytecode);
    let site = module.bytecode.len();
    encode_instruction(
        &Instruction::Call {
            dst: zero,
            func_id: 1,
            args: RegRange::new(zero, 0),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: zero }, &mut module.bytecode);
    caller.bytecode_length = module.bytecode.len() as u32;
    module.add_function(caller);

    let mut callee = FunctionDescriptor::new(module.strings.intern("answer"));
    callee.has_source_body = true;
    callee.id = FunctionId(1);
    callee.register_count = 1;
    callee.return_type = TypeRef::Concrete(TypeId::INT);
    callee.bytecode_offset = module.bytecode.len() as u32;
    encode_instruction(
        &Instruction::LoadI {
            dst: zero,
            value: 73,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: zero }, &mut module.bytecode);
    callee.bytecode_length = module.bytecode.len() as u32 - callee.bytecode_offset;
    module.add_function(callee);
    (module, site)
}

#[test]
fn a_direct_call_uses_its_declared_callee_and_returns_to_the_next_instruction() {
    let (module, mut pc) = call_module();
    let call = decode_instruction(&module.bytecode, &mut pc).unwrap();
    assert!(matches!(call, Instruction::Call { func_id: 1, .. }));
    assert_eq!(
        decode_instruction(&module.bytecode, &mut pc).unwrap(),
        Instruction::Ret { value: Reg(0) }
    );
    assert_eq!(pc, module.functions[1].bytecode_offset as usize);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let mut vm = Interpreter::try_new_validated(wire.into()).unwrap();
    assert_eq!(
        vm.execute_function(FunctionId(0)).unwrap().try_as_i64(),
        Some(73)
    );
}

#[test]
fn retired_call_fails_before_operand_decoding_for_every_old_layout() {
    assert_eq!(Opcode::from_byte(RETIRED), None);
    for suffix in [
        &[][..],
        &[0, 0x80],             // truncated varint
        &[0, 1, 0, 0],          // old encoder, cache slot 1
        &[0, 1, 0, 0, 0],       // old VM, function 1 and an extra byte
        &[0, 0xff, 0x7f, 0, 0], // unbound slot
    ] {
        let (mut module, site) = call_module();
        module.functions.truncate(1);
        module.bytecode.truncate(site);
        module.bytecode.push(RETIRED);
        module.bytecode.extend_from_slice(suffix);
        module.functions[0].bytecode_length = module.bytecode.len() as u32;
        let mut pc = site;
        assert!(matches!(
            decode_instruction(&module.bytecode, &mut pc),
            Err(VbcError::InvalidOpcode(RETIRED))
        ));
        assert_eq!(pc, site + 1, "{suffix:?}");
        // Even callers that explicitly skipped validation see the correct PC.
        let mut vm = Interpreter::try_new(module.into()).unwrap();
        let error = vm.execute_function(FunctionId(0)).unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidOpcode { opcode: RETIRED, pc } if pc == site),
            "{suffix:?}: {error:?}"
        );
    }
}

#[test]
fn replacing_only_the_opcode_cannot_turn_a_slot_into_a_call() {
    let (original, site) = call_module();
    // Let the writer finalize the table counts. Prove this exact image
    // is admissible before changing the single opcode.
    let bytes = serialize_module(&original).unwrap();
    let mut module = deserialize_module_validated(&bytes).unwrap();
    validate_module(&module).unwrap();
    assert_eq!(module.bytecode[site], Opcode::Call.to_byte());
    module.bytecode[site] = RETIRED;
    let reason = VbcError::InvalidOpcode(RETIRED).to_string();
    let error = validate_module(&module).unwrap_err();
    assert!(
        matches!(&error, VbcError::InvalidInstructionEncoding { offset, reason: cause }
            if *offset == site && cause == &reason),
        "{error:?}"
    );
    let bytes = serialize_module(&module).unwrap();
    for load in [
        deserialize_module_validated,
        deserialize_archive_member_validated,
    ] {
        let error = load(&bytes).unwrap_err();
        assert!(error.to_string().contains(&reason), "{error:?}");
    }
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    assert!(matches!(
        vm.execute_function(FunctionId(0)),
        Err(InterpreterError::InvalidOpcode { opcode: RETIRED, pc }) if pc == site
    ));
}
