//! ZextI consumes the low source bits of a VBC word, including for aliased registers.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::context::Context;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcError,
    VbcModule, bytecode::encode_instructions, deserialize::deserialize_module_validated,
    encoding::encode_reg, instruction::ArithSubOpcode, interpreter::Interpreter,
    module::ParamDescriptor, serialize::serialize_module, validate::validate_module,
};

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[path = "support/native_library.rs"]
mod native_library;

fn zext(operands: &[u8]) -> I {
    I::ArithExtended {
        sub_op: ArithSubOpcode::ZextI.to_byte(),
        operands: operands.to_vec(),
    }
}

fn append(module: &mut VbcModule, name: &str, src: Reg, dst: Reg, op: I) {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(module.functions.len() as u32);
    f.params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.register_count = 258;
    let body = vec![
        I::Mov {
            dst: src,
            src: Reg(0),
        },
        op,
        I::Ret { value: dst },
    ];
    f.bytecode_offset = module.bytecode.len() as u32;
    f.bytecode_length = encode_instructions(&body, &mut module.bytecode) as u32;
    f.instructions = Some(body);
    module.add_function(f);
    module.header.function_table_count = module.functions.len() as u32;
}

#[test]
fn vm_and_native_words_match_before_and_after_serialization() {
    // Name, export, source, destination, widths, live input and independent expected word.
    let cases = [
        ("byte_word", "run_byte_word", 128, 257, 8, 64, -1, 255),
        ("byte_half", "run_byte_half", 1, 2, 8, 16, 0x12ab, 0xab),
        (
            "half_word",
            "run_half_word",
            127,
            128,
            16,
            64,
            0x12ab,
            0x12ab,
        ),
        (
            "half_double",
            "run_half_double",
            257,
            1,
            16,
            32,
            0x1234_8001,
            0x8001,
        ),
        (
            "double_word",
            "run_double_word",
            128,
            128,
            32,
            64,
            -1,
            0xffff_ffff_i64,
        ),
        ("alias_byte", "run_alias_byte", 1, 1, 8, 8, 256, 0),
        (
            "alias_word",
            "run_alias_word",
            257,
            257,
            64,
            64,
            i64::MIN + 1,
            i64::MIN + 1,
        ),
    ];
    let mut module = VbcModule::new("zero_extension".into());
    for (name, _, src, dst, from, to, _, _) in cases {
        let mut operands = vec![];
        encode_reg(Reg(dst), &mut operands);
        encode_reg(Reg(src), &mut operands);
        operands.extend([from, to]);
        append(&mut module, name, Reg(src), Reg(dst), zext(&operands));
    }
    let bytes = serialize_module(&module).unwrap();
    let wire = deserialize_module_validated(&bytes).unwrap();
    for image in [&module, &wire] {
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        for (id, (name, _, _, _, _, _, input, expected)) in cases.into_iter().enumerate() {
            let result = vm
                .execute_function_with_args(FunctionId(id as u32), &[Value::from_i64(input)])
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(expected), "{name}");
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let exports = cases.map(|(name, exported, ..)| (name, exported));
            native_library::with_library(image, &exports, |lib| {
                for (name, exported, _, _, _, _, input, expected) in cases {
                    // SAFETY: each exported wrapper takes and returns a single Int word.
                    let result = unsafe {
                        lib.get::<unsafe extern "C" fn(i64) -> i64>(exported.as_bytes())
                            .unwrap()(input)
                    };
                    assert_eq!(result, expected, "{name}");
                }
            });
        }
    }
}

fn reject_native(module: &VbcModule) {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::debug("bad_zext"));
    assert!(lowering.lower_module(module).is_err());
}

#[test]
fn malformed_extensions_are_rejected_by_validation_dispatch_and_lowering() {
    for bytes in [
        &[2, 0x80][..],       // truncated source register
        &[0x80, 2, 1, 8, 64], // overlong destination
        &[2, 0x80, 1, 8, 64], // overlong source
        &[2, 0xc0, 0, 8, 64], // outside the VBC register domain
        &[0x81, 2, 1, 8, 64], // destination outside frame
        &[2, 0x81, 2, 8, 64], // source outside frame
        &[2, 1, 8],
        &[2, 1, 8, 64, 0],
        &[2, 1, 0, 64],
        &[2, 1, 24, 64],
        &[2, 1, 8, 65],
        &[2, 1, 32, 16],
    ] {
        let mut module = VbcModule::new("bad_zext".into());
        append(&mut module, "invalid", Reg(1), Reg(2), zext(bytes));
        let wire = serialize_module(&module).unwrap();
        for error in [
            validate_module(&module).unwrap_err(),
            deserialize_module_validated(&wire).unwrap_err(),
        ] {
            assert!(
                matches!(
                    error,
                    VbcError::InvalidInstructionEncoding { .. }
                        | VbcError::RegisterOutOfBounds { .. }
                ),
                "{bytes:?}: {error}"
            );
        }
        reject_native(&module);
        // The unvalidated embedding entry still needs to reject the operation at dispatch.
        let mut vm = Interpreter::new(module.into());
        assert!(
            vm.execute_function_with_args(FunctionId(0), &[Value::from_i64(-1)])
                .is_err(),
            "{bytes:?}"
        );
    }
}

#[test]
fn a_valid_wire_body_cannot_mask_a_malformed_structured_projection() {
    let mut module = VbcModule::new("projected_zext".into());
    append(
        &mut module,
        "projected",
        Reg(1),
        Reg(2),
        zext(&[2, 1, 8, 64]),
    );
    validate_module(&module).unwrap();
    module.functions[0].instructions.as_mut().unwrap()[1] = zext(&[2, 1, 32, 8]);
    assert!(matches!(
        validate_module(&module),
        Err(VbcError::InvalidInstructionEncoding { .. })
    ));
    reject_native(&module);
}
