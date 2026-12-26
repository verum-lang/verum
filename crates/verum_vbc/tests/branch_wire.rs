//! A signed wire branch cannot acquire a valid target by truncation.
use verum_vbc::{
    bytecode::{decode_instruction, encode_instruction},
    encoding::encode_signed_varint,
    instruction::{Instruction as I, Opcode, Reg},
    interpreter::{Interpreter, InterpreterError, InterpreterImage},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    serialize::serialize_module,
};

const JUMPS: &[Opcode] = &[
    Opcode::Jmp,
    Opcode::JmpIf,
    Opcode::JmpNot,
    Opcode::JmpEq,
    Opcode::JmpNe,
    Opcode::JmpLt,
    Opcode::JmpLe,
    Opcode::JmpGt,
    Opcode::JmpGe,
];

// The scalar window may consume LoadI, but it must leave a malformed
// branch to the ordinary handler at exactly the same PC as single stepping.
fn image(op: Opcode, operand: &[u8], tail: bool) -> (VbcModule, usize, usize) {
    let mut m = VbcModule::new("branch_wire".into());
    let mut f = FunctionDescriptor::new(m.intern_string("main"));
    f.has_source_body = true;
    f.register_count = 1;
    encode_instruction(
        &I::LoadI {
            dst: Reg(0),
            value: 1,
        },
        &mut m.bytecode,
    );
    let branch = m.bytecode.len();
    m.bytecode.push(op as u8);
    let prefix: &[u8] = match op {
        Opcode::Jmp | Opcode::TryBegin => &[],
        Opcode::JmpIf | Opcode::JmpNot | Opcode::MatchGuard => &[0],
        Opcode::Select => &[0, 0, 1], // dst, zero futures, one handler
        Opcode::Guard => &[0, 1],     // receiver, type
        _ => &[0, 0],                 // compare r0, r0
    };
    m.bytecode.extend_from_slice(prefix);
    let start = m.bytecode.len();
    m.bytecode.extend_from_slice(operand);
    if tail {
        m.bytecode
            .extend_from_slice(&[Opcode::Nop as u8, Opcode::RetV as u8]);
    }
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    (m, branch, start)
}

fn reject(op: Opcode, operand: &[u8], tail: bool) {
    let (m, mut branch, start) = image(op, operand, tail);
    // MatchGuard currently has a raw handler only.
    if op != Opcode::MatchGuard {
        assert!(
            decode_instruction(&m.bytecode, &mut branch).is_err(),
            "{op:?}"
        );
        assert!(
            InterpreterImage::decode(&serialize_module(&m).unwrap()).is_err(),
            "{op:?}"
        );
    }
    for counted in [true, false] {
        let mut vm = Interpreter::new(m.clone().into());
        vm.state.config.max_instructions = 20;
        vm.state.config.count_instructions = counted;
        let err = vm.execute_function(FunctionId(0)).unwrap_err();
        assert!(
            matches!(&err, InterpreterError::InvalidBytecode { pc, .. } if *pc == start),
            "{op:?}, counted={counted}, expected operand {start}, got {err:?}"
        );
        assert_eq!(vm.state.global_instruction_count, 2);
    }
}

#[test]
fn overflow_must_not_land_on_an_in_bounds_return_even_if_not_taken() {
    for &op in JUMPS {
        for n in [(1_i64 << 32) + 1, -(1_i64 << 32) + 1] {
            let mut bytes = vec![];
            encode_signed_varint(n, &mut bytes);
            // The truncated low bits would skip Nop and land exactly at RetV.
            reject(op, &bytes, true);
        }
        reject(op, &[0x80], false);
    }
}

#[test]
fn guard_and_handler_operands_have_the_same_width_and_error_pc() {
    for op in [
        Opcode::TryBegin,
        Opcode::Select,
        Opcode::Guard,
        Opcode::MatchGuard,
    ] {
        for n in [i64::from(i32::MAX) + 1, i64::from(i32::MIN) - 1] {
            let mut bytes = vec![];
            encode_signed_varint(n, &mut bytes);
            reject(op, &bytes, true);
        }
        reject(op, &[0x80], false);
    }
}

#[test]
fn signed_boundaries_are_decodable_independently_of_target_validity() {
    for &op in JUMPS {
        for n in [i32::MIN, -65, -64, 63, 64, i32::MAX] {
            let mut bytes = vec![];
            encode_signed_varint(i64::from(n), &mut bytes);
            let (m, mut pc, _) = image(op, &bytes, false);
            match decode_instruction(&m.bytecode, &mut pc).unwrap() {
                I::Jmp { offset }
                | I::JmpIf { offset, .. }
                | I::JmpNot { offset, .. }
                | I::JmpCmp { offset, .. } => assert_eq!(offset, n),
                other => panic!("{other:?}"),
            }
            assert_eq!(pc, m.bytecode.len());
        }
    }
}

#[test]
fn valid_targets_and_charges_match_for_single_steps_and_scalar_windows() {
    for &op in JUMPS {
        let (m, _, _) = image(op, &[2], true); // ZigZag +1
        let wire = serialize_module(&m).unwrap();
        let taken = matches!(
            op,
            Opcode::Jmp | Opcode::JmpIf | Opcode::JmpEq | Opcode::JmpLe | Opcode::JmpGe
        );
        for counted in [true, false] {
            let mut vm = InterpreterImage::decode(&wire)
                .unwrap()
                .instantiate(Default::default())
                .unwrap();
            vm.state.config.count_instructions = counted;
            vm.state.config.max_instructions = 20;
            vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(
                vm.state.global_instruction_count,
                if taken { 3 } else { 4 },
                "{op:?}"
            );
        }
    }
}
