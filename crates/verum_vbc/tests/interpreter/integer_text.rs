//! Integer interpolation must publish exactly one independent guest value.
use super::super::{extended::handle_extended, string_helpers::extract_text_bytes};
use super::{InterpreterError, InterpreterState, Value, handle_text_extended};
use crate::{
    FunctionDescriptor, FunctionId, Instruction, Reg, TypeId, TypeRef, VbcModule,
    bytecode::encode_instruction,
    instruction::TextSubOpcode::{self, IntToText, UIntToText},
    interpreter::dispatch_loop_table,
};

fn frame(op: TextSubOpcode) -> (InterpreterState, u32) {
    let mut m = VbcModule::new("numeric".into());
    let mut f = FunctionDescriptor::new(m.intern_string("render"));
    f.id = FunctionId(0);
    f.register_count = 1;
    encode_instruction(
        &Instruction::TextExtended {
            sub_op: op as u8,
            // The source and destination may be the same live register.
            operands: vec![0, 0],
        },
        &mut m.bytecode,
    );
    let drop_pc = m.bytecode.len() as u32;
    encode_instruction(
        &Instruction::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        &mut m.bytecode,
    );
    encode_instruction(&Instruction::RetV, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    let mut s = InterpreterState::new(m.into());
    s.call_stack.push_frame(FunctionId(0), 1, 0, Reg(0)).unwrap();
    s.registers.push_frame(1);
    (s, drop_pc)
}

#[test]
fn decimal_width_and_opcode_signedness_survive_the_inline_boundary() {
    for (op, input, expected) in [
        (IntToText, Value::from_i64(0), "0"),
        (IntToText, Value::from_i64(-99999), "-99999"),
        (IntToText, Value::from_i64(-100000), "-100000"),
        (UIntToText, Value::from_i64(999999), "999999"),
        (UIntToText, Value::from_i64(1000000), "1000000"),
        (IntToText, Value::from_i64(i64::MIN), "-9223372036854775808"),
        (UIntToText, Value::from_i64(-1), "18446744073709551615"),
        (IntToText, Value::from_u128(u128::MAX), "-1"),
        (IntToText, Value::from_i128(i128::MIN), "-170141183460469231731687303715884105728"),
        (UIntToText, Value::from_i128(-1), "340282366920938463463374607431768211455"),
    ] {
        let (mut s, drop_pc) = frame(op);
        let before = s.heap.object_count();
        let inline = expected.len() <= 6;
        for _ in 0..3 {
            s.set_reg(Reg(0), input);
            s.set_pc(1);
            handle_text_extended(&mut s).unwrap();
            assert_eq!(s.pc(), drop_pc);
            let result = s.get_reg(Reg(0));
            assert_eq!(result.is_small_string(), inline);
            assert_eq!(extract_text_bytes(&result, &s), expected.as_bytes());
            assert_eq!(s.heap.object_count(), before + usize::from(!inline));
            s.set_pc(drop_pc + 1);
            handle_extended(&mut s).unwrap();
            assert!(s.get_reg(Reg(0)).is_unit());
            assert_eq!(s.heap.object_count(), before);
        }
    }
}

#[test]
fn stopped_before_drop_preserves_the_complete_rendered_owner() {
    let (mut s, drop_pc) = frame(IntToText);
    s.set_reg(Reg(0), Value::from_i64(1_000_000));
    s.config.max_instructions = 1;
    assert!(matches!(
        dispatch_loop_table(&mut s),
        Err(InterpreterError::InstructionLimitExceeded { count: 2, limit: 1 })
    ));
    assert_eq!(s.pc(), drop_pc);
    let owner = s.get_reg(Reg(0));
    assert!(s.heap.contains(owner.as_ptr()));
    assert_eq!(extract_text_bytes(&owner, &s), b"1000000");
}
