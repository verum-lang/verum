//! Use the same integer workloads as Criterion, without timing assertions.

#[path = "../benches/interpreter_benchmarks/programs.rs"]
mod programs;

use programs::{Arithmetic, arithmetic};
use verum_vbc::bytecode::decode_instructions;
use verum_vbc::instruction::{Instruction, Reg};
use verum_vbc::value::MAX_SMALL_INT;
use verum_vbc::{Value, reset_global_value_tables};

#[test]
fn additions_differ_only_in_the_initial_accumulator() {
    for n in [1, 1_000, 10_000, 100_000] {
        let small = arithmetic(n, Arithmetic::Inline);
        let wide = arithmetic(n, Arithmetic::BoxedLhs);
        let mut code = decode_instructions(&small.module.bytecode).unwrap();
        assert_eq!(
            code[2],
            Instruction::LoadI {
                dst: Reg(2),
                value: 1
            }
        );
        code[2] = Instruction::LoadI {
            dst: Reg(2),
            value: MAX_SMALL_INT + 1,
        };
        assert_eq!(code, decode_instructions(&wide.module.bytecode).unwrap());
        assert_eq!(small.instructions, wide.instructions);
        let inline = small.run_checked();
        assert_eq!(wide.run_checked() - inline, MAX_SMALL_INT);
        assert_eq!(programs::sum(n).run_checked(), (0..n).sum::<i64>());
    }
}

#[test]
fn wrapping_fibonacci_crosses_the_inline_boundary() {
    for (n, expected) in [
        (33, 117_669_030_460_994),
        (34, 308_061_521_170_129),
        (1_000, -8_458_903_759_435_982_935),
        (10_000, -3_770_444_279_196_002_103),
        (50_000, -5_326_262_067_650_116_811),
        (100_000, 892_485_860_023_570_441),
    ] {
        assert_eq!(
            arithmetic(n, Arithmetic::WrappingFibonacci).run_checked(),
            expected
        );
    }
}

#[test]
fn boxed_integer_slots_do_not_accumulate_between_samples() {
    // Compare only the raw allocation index encoding. No live Value or
    // interpreter may cross a thread-local table reset.
    reset_global_value_tables();
    let first = Value::from_i64(i64::MAX).bits();
    reset_global_value_tables();
    for shape in [Arithmetic::BoxedLhs, Arithmetic::WrappingFibonacci] {
        let program = arithmetic(1_000, shape);
        for _ in 0..4 {
            program.run_checked();
            assert_eq!(Value::from_i64(i64::MAX).bits(), first);
            reset_global_value_tables();
        }
    }
}

#[test]
#[should_panic(expected = "expected an inline Int")]
fn a_boxed_result_cannot_be_reported_as_inline() {
    let mut program = arithmetic(1_000, Arithmetic::BoxedLhs);
    program.expected = 4_001;
    program.run_checked();
}

#[test]
#[should_panic(expected = "the arithmetic loop checks its counter after the body")]
fn do_while_workloads_reject_zero_iterations() {
    arithmetic(0, Arithmetic::Inline);
}
