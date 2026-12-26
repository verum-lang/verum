//! The interpreter consumes the same keyed Switch table as the image decoder.
use verum_vbc::{
    bytecode::{
        decode_instruction, decode_instructions, encode_instruction,
        encode_instructions_with_fixup, jump_offsets_to_instr_indices,
    },
    encoding::{encode_signed_varint, encode_varint},
    instruction::{Instruction as I, Opcode, Reg},
    interpreter::{Interpreter, InterpreterError, InterpreterImage},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn finish(m: &mut VbcModule) {
    let mut f = FunctionDescriptor::new(m.intern_string("main"));
    f.has_source_body = true;
    f.register_count = 129;
    f.bytecode_length = m.bytecode.len() as u32;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    m.add_function(f);
    m.header.function_table_count = 1;
}

fn check(body: &[I], expected: i64) {
    let mut m = VbcModule::new("switch_wire".into());
    encode_instructions_with_fixup(body, &mut m.bytecode);
    finish(&mut m);
    let mut decoded = decode_instructions(&m.bytecode).unwrap();
    jump_offsets_to_instr_indices(&mut decoded);
    assert_eq!(decoded.as_slice(), body);
    let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
    for mut vm in [
        Interpreter::new(m.into()),
        image.instantiate(Default::default()).unwrap(),
    ] {
        vm.state.config.max_instructions = 20;
        let result = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(result.try_as_i64(), Some(expected));
    }
}

#[test]
fn sparse_keys_and_default_use_the_end_of_the_complete_table() {
    for (selector, expected) in [
        (0, 41),
        (1, 41),
        (7, 73),
        (i64::from(u32::MAX), 91),
        (-1, 41),
        ((1_i64 << 32) + 7, 41),
    ] {
        // More than a byte of count, a wide selector, an early match and
        // a trailing multi-byte key exercise every part of the wire layout.
        let mut cases = vec![(7, 3)];
        cases.extend((100..360).map(|key| (key, 1)));
        cases.push((u32::MAX, 5));
        check(
            &[
                I::LoadI {
                    dst: Reg(128),
                    value: selector,
                },
                I::Switch {
                    value: Reg(128),
                    default_offset: 1,
                    cases,
                },
                I::LoadI {
                    dst: Reg(0),
                    value: 41,
                },
                I::Ret { value: Reg(0) },
                I::LoadI {
                    dst: Reg(0),
                    value: 73,
                },
                I::Ret { value: Reg(0) },
                I::LoadI {
                    dst: Reg(0),
                    value: 91,
                },
                I::Ret { value: Reg(0) },
            ],
            expected,
        );
    }
}

#[test]
fn empty_table_and_backward_arm_obey_signed_offsets() {
    for cases in [vec![], vec![(7, -2)]] {
        let expected = if cases.is_empty() { 41 } else { 73 };
        check(
            &[
                I::LoadI {
                    dst: Reg(0),
                    value: 7,
                },
                I::Jmp { offset: 3 },
                I::LoadI {
                    dst: Reg(0),
                    value: 73,
                },
                I::Ret { value: Reg(0) },
                I::Switch {
                    value: Reg(0),
                    default_offset: 1,
                    cases,
                },
                I::LoadI {
                    dst: Reg(0),
                    value: 41,
                },
                I::Ret { value: Reg(0) },
            ],
            expected,
        );
    }
}

fn reject(table_prefix: &[u8], bad: &[u8], tail: bool) {
    let mut m = VbcModule::new("bad_switch".into());
    encode_instruction(
        &I::LoadI {
            dst: Reg(0),
            value: 7,
        },
        &mut m.bytecode,
    );
    let mut pc = m.bytecode.len();
    m.bytecode.extend_from_slice(&[Opcode::Switch as u8, 0]);
    m.bytecode.extend_from_slice(table_prefix);
    let operand = m.bytecode.len();
    m.bytecode.extend_from_slice(bad);
    if tail {
        encode_instruction(&I::Ret { value: Reg(0) }, &mut m.bytecode);
    }
    finish(&mut m);
    assert!(decode_instruction(&m.bytecode, &mut pc).is_err());
    assert!(InterpreterImage::decode(&serialize_module(&m).unwrap()).is_err());
    let mut vm = Interpreter::new(m.into());
    vm.state.config.max_instructions = 20;
    let err = vm.execute_function(FunctionId(0)).unwrap_err();
    assert!(
        matches!(&err, InterpreterError::InvalidBytecode { pc, .. } if *pc == operand),
        "expected operand {operand}, got {err:?}"
    );
}

#[test]
fn duplicate_keys_are_rejected_on_both_sides_of_inline_capacity() {
    for count in [8, 9] {
        let mut prefix = vec![0, count];
        for key in 0..count - 1 {
            prefix.extend_from_slice(&[key, 0]);
        }
        reject(&prefix, &[0, 0], true);
        reject(&prefix, &[count - 2, 0], true);
    }
}

#[test]
fn an_early_match_does_not_authorize_an_ambiguous_or_damaged_table() {
    // Default +0, two cases, first selector matches and also targets +0.
    let prefix = [0, 2, 7, 0];
    reject(&prefix, &[7, 0], true);
    let mut high = vec![];
    encode_varint((1_u64 << 32) + 8, &mut high);
    high.push(0);
    reject(&prefix, &high, true);
    reject(&prefix, &[0x80], false);
    reject(&[0, 2, 7, 0, 8], &[0x80], false);
    reject(&[0], &[0x80], false);
    for n in [1_i64 << 32, -(1_i64 << 32)] {
        let mut invalid = vec![];
        encode_signed_varint(n, &mut invalid);
        reject(&[0, 2, 7, 0, 8], &invalid, true);
        invalid.extend_from_slice(&[1, 7, 0]);
        reject(&[], &invalid, true);
    }
}
