//! T6656. A wire round trip must preserve the operation selected by the VM.
use verum_vbc::{
    FunctionId, VbcError, VbcModule,
    bytecode::{decode_instruction, decode_instructions, encode_instruction},
    instruction::{Instruction as I, Opcode, Reg, UnaryFloatOp as F, UnaryIntOp as Z},
    module::FunctionDescriptor,
    validate::validate_module,
};

const FLOATS: [F; 30] = [
    F::Neg,
    F::Abs,
    F::Sqrt,
    F::Exp,
    F::Log,
    F::Sin,
    F::Cos,
    F::Tan,
    F::Floor,
    F::Ceil,
    F::Round,
    F::Asin,
    F::Acos,
    F::Atan,
    F::Sinh,
    F::Cosh,
    F::Tanh,
    F::Asinh,
    F::Acosh,
    F::Atanh,
    F::Log10,
    F::Log2,
    F::Exp2,
    F::Cbrt,
    F::Expm1,
    F::Ln1p,
    F::Signum,
    F::Trunc,
    F::Fract,
    F::Recip,
];

fn check_pair(wire: &[u8], expected: I) {
    // Reject truncation in either register, even after a valid operation.
    for end in 1..wire.len() {
        assert!(
            decode_instruction(&wire[..end], &mut 0).is_err(),
            "{wire:?} end={end}"
        );
    }
    let mut stream = verum_common::List::from_iter(wire.iter().copied());
    stream.push(Opcode::RetV.to_byte());
    let mut pc = 0;
    assert_eq!(decode_instruction(&stream, &mut pc).unwrap(), expected);
    assert_eq!(pc, wire.len());
    assert_eq!(decode_instruction(&stream, &mut pc).unwrap(), I::RetV);
    assert_eq!(pc, stream.len());
    assert_eq!(
        decode_instructions(&stream).unwrap().as_slice(),
        &[expected, I::RetV]
    );
}

#[test]
fn every_unary_float_selector_keeps_its_meaning_and_register_boundaries() {
    for (byte, op) in (0u8..).zip(FLOATS) {
        assert_eq!(F::try_from(byte), Ok(op));
        let instruction = I::UnaryF {
            op,
            dst: Reg(300),
            src: Reg(128),
        };
        let mut encoded = Default::default();
        encode_instruction(&instruction, &mut encoded);
        assert_eq!(encoded.as_slice(), &[0x25, byte, 0x81, 0x2c, 0x80, 0x80]);
        check_pair(&encoded, instruction);
    }
}

#[test]
fn unknown_unary_float_selectors_fail_at_the_selector_before_registers() {
    for sub in 30..=u8::MAX {
        assert!(F::try_from(sub).is_err());
        let stream = [
            Opcode::Nop.to_byte(),
            0x25,
            sub,
            0,
            1,
            Opcode::RetV.to_byte(),
        ];
        let mut pc = 1;
        assert!(matches!(
            decode_instruction(&stream, &mut pc),
            Err(VbcError::InvalidInstructionEncoding { offset: 2, reason })
                if reason.contains("UnaryF") && reason.contains(&format!("{sub:#04x}"))
        ));
        assert_eq!(pc, 3);
        assert!(decode_instructions(&stream).is_err());
    }
}

#[test]
fn unary_integers_and_standalone_float_abs_have_no_selector() {
    // 0xbf would be an invalid sub-opcode. Here it starts a wide register.
    let (dst, src) = (Reg(0x3f01), Reg(9));
    for (opcode, op) in [
        (0x15, Z::Neg),
        (0x16, Z::Abs),
        (0x18, Z::Inc),
        (0x19, Z::Dec),
    ] {
        let instruction = I::UnaryI { op, dst, src };
        let mut encoded = Default::default();
        encode_instruction(&instruction, &mut encoded);
        assert_eq!(encoded.as_slice(), &[opcode, 0xbf, 1, 9]);
        check_pair(&encoded, instruction);
    }
    check_pair(
        &[0x26, 0xbf, 1, 9],
        I::UnaryF {
            op: F::Abs,
            dst,
            src,
        },
    );
}

#[test]
fn module_validation_rejects_an_unknown_operation_in_an_otherwise_valid_body() {
    let mut module = VbcModule::new("unary".into());
    let mut function = FunctionDescriptor::new(module.intern_string("main"));
    function.id = FunctionId(0);
    function.register_count = 2;
    encode_instruction(
        &I::LoadF {
            dst: Reg(0),
            value: 2.0,
        },
        &mut module.bytecode,
    );
    let selector = module.bytecode.len() + 1;
    encode_instruction(
        &I::UnaryF {
            op: F::Recip,
            dst: Reg(1),
            src: Reg(0),
        },
        &mut module.bytecode,
    );
    encode_instruction(&I::Ret { value: Reg(1) }, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    module.add_function(function);
    module.header.function_table_count = 1;
    validate_module(&module).unwrap();
    for bad in [30, 255] {
        module.bytecode[selector] = bad;
        assert!(validate_module(&module).is_err());
    }
}
