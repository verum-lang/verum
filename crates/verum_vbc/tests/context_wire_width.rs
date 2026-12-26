//! A malformed context operand must fail before selecting a dense slot.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, VbcModule,
    bytecode::{decode_instruction, encode_instruction},
    encoding::{encode_signed_varint, encode_varint},
    instruction::{ExtendedSubOpcode as Ext, Opcode, Reg},
    interpreter::{Interpreter, InterpreterError, InterpreterImage},
    serialize::serialize_module,
};

enum Operand {
    Unsigned(u64),
    Offset(i64),
}

fn reject(prefix: &[u8], bad: Operand, suffix: &[u8]) {
    let mut module = VbcModule::new("width".into());
    for name in ["main", "unused"] {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = FunctionId(module.functions.len() as u32);
        f.register_count = 1;
        f.has_source_body = true;
        f.bytecode_offset = module.bytecode.len() as u32;
        if name == "unused" {
            module.bytecode.extend_from_slice(prefix);
            match bad {
                Operand::Unsigned(n) => encode_varint(n, &mut module.bytecode),
                Operand::Offset(n) => encode_signed_varint(n, &mut module.bytecode),
            };
            module.bytecode.extend_from_slice(suffix);
        }
        encode_instruction(&Instruction::RetV, &mut module.bytecode);
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_function(f);
    }
    module.header.function_table_count = 2;
    let bytes = serialize_module(&module).unwrap();
    let error = InterpreterImage::decode(&bytes)
        .err()
        .expect("unused invalid operand");
    assert!(
        error.to_string().contains("wire bound"),
        "{prefix:?}: {error}"
    );

    // Bypass strict admission to exercise the live dispatch reader as well.
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    let error = vm.execute_function(FunctionId(1)).unwrap_err();
    assert!(
        matches!(&error, InterpreterError::InvalidBytecode { pc, message }
        if *pc == prefix.len() && message.contains("wire bound")),
        "{prefix:?}: {error:?}"
    );
    assert!(vm.state.context_stack.is_empty());
}

#[test]
fn context_keys_and_offsets_preserve_the_declared_boundaries() {
    for body_offset in [i32::MIN, i32::MAX] {
        let expected = Instruction::CtxProvide {
            ctx_type: u32::MAX,
            value: Reg(0),
            body_offset,
        };
        let mut bytes = vec![];
        encode_instruction(&expected, &mut bytes);
        let mut offset = 0;
        assert_eq!(decode_instruction(&bytes, &mut offset).unwrap(), expected);
        assert_eq!(offset, bytes.len());
    }
}

#[test]
fn widened_context_operands_cannot_alias_or_publish_a_binding() {
    use Operand::{Offset, Unsigned};
    let ext = Opcode::Extended.to_byte();
    let negative = Ext::CtxCheckNegative.to_byte();
    let wide = u64::from(u32::MAX) + 1;
    reject(&[Opcode::CtxGet.to_byte(), 0], Unsigned(wide), &[]);
    reject(&[Opcode::CtxProvide.to_byte()], Unsigned(wide), &[0, 0]);
    reject(&[Opcode::PushContext.to_byte()], Unsigned(wide), &[0]);
    reject(&[Opcode::PopContext.to_byte()], Unsigned(wide), &[]);
    reject(&[ext, negative], Unsigned(wide), &[0]);
    reject(&[ext, negative, 0], Unsigned(wide), &[]);
    for n in [i64::from(i32::MIN) - 1, i64::from(i32::MAX) + 1] {
        reject(&[Opcode::CtxProvide.to_byte(), 0, 0], Offset(n), &[]);
        // The offset must fail before the absent receiver is read.
        reject(
            &[ext, Ext::ProvideContextMethods.to_byte(), 0, 0],
            Offset(n),
            &[],
        );
    }
    reject(
        &[ext, Ext::CallContextMethod.to_byte(), 0, 0, 0],
        Unsigned(u64::from(u16::MAX) + 1),
        &[0, 0],
    );
}
