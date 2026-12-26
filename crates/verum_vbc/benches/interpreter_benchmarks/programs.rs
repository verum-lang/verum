#[path = "../support/checked_loop.rs"]
mod checked_loop;

use checked_loop::Program;
pub(super) use checked_loop::sum;
use verum_vbc::instruction::{BinaryIntOp, CompareOp, Instruction, Reg, UnaryIntOp};
use verum_vbc::value::MAX_SMALL_INT;

#[derive(Clone, Copy)]
pub(super) enum Arithmetic {
    Inline,
    BoxedLhs,
    WrappingFibonacci,
}

/// Inline and BoxedLhs differ only in the accumulator's initial literal.
/// Both execute two additions with a small right operand per iteration.
/// The historical recurrence instead updates both operands and wraps.
pub(super) fn arithmetic(n: i64, shape: Arithmetic) -> Program {
    assert!(
        n > 0,
        "the arithmetic loop checks its counter after the body"
    );
    let (initial, feedback, expected) = match shape {
        Arithmetic::Inline => {
            assert!(n <= (MAX_SMALL_INT - 1) / 4);
            (1, Reg(2), 1 + 4 * n)
        }
        Arithmetic::BoxedLhs => {
            let seed = MAX_SMALL_INT + 1;
            assert!(n <= (i64::MAX - seed) / 4);
            (seed, Reg(2), seed + 4 * n)
        }
        Arithmetic::WrappingFibonacci => {
            // Starting at F2, F3 the result is F(2n+3), modulo 2^64.
            let (mut a, mut b) = (1i64, 2i64);
            for _ in 0..2 * n {
                (a, b) = (b, a.wrapping_add(b));
            }
            (1, Reg(3), b)
        }
    };

    let instructions = [
        // 0: r0 = iterations
        Instruction::LoadI {
            dst: Reg(0),
            value: n,
        },
        // 1: r1 = counter = 0
        Instruction::LoadI {
            dst: Reg(1),
            value: 0,
        },
        // 2: r2 = initial accumulator
        Instruction::LoadI {
            dst: Reg(2),
            value: initial,
        },
        // 3: r3 = 2
        Instruction::LoadI {
            dst: Reg(3),
            value: 2,
        },
        // 4: loop: r4 = a + b
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(3),
        },
        // 5: r2 = r4
        Instruction::Mov {
            dst: Reg(2),
            src: Reg(4),
        },
        // 6: r4 = a + b using the updated a
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(3),
        },
        // 7: feed the sum back into the accumulator or advance the Fibonacci pair
        Instruction::Mov {
            dst: feedback,
            src: Reg(4),
        },
        // 8: counter++
        Instruction::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        // 9: r5 = counter < iterations
        Instruction::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(1),
            b: Reg(0),
        },
        // 10: JmpIf r5, loop
        Instruction::JmpIf {
            cond: Reg(5),
            offset: -6, // Relative: from 10 to 4
        },
        // 11: return r4
        Instruction::Ret { value: Reg(4) },
    ];

    // Four initializers, seven instructions per trip and the final Ret.
    Program::new("bench_arith", &instructions, 6, expected, 5 + 7 * n)
}
