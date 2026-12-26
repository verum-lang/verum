//! Exact workloads shared by Criterion and the production benchmark regression tests.

use std::sync::Arc;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{BinaryIntOp, CompareOp, Instruction, Reg, UnaryIntOp};
use verum_vbc::interpreter::{InterpreterState, execute_table};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::{TypeId, TypeRef};

pub(super) struct Program {
    pub(super) module: Arc<VbcModule>,
    pub(super) expected: i64,
    pub(super) instructions: u64,
}

impl Program {
    fn new(name: &str, code: &[Instruction], registers: u16, expected: i64, count: i64) -> Self {
        let mut module = VbcModule::new(name.into());
        let mut entry = FunctionDescriptor::new(module.intern_string(name));
        entry.id = FunctionId(0);
        entry.return_type = TypeRef::Concrete(TypeId::INT);
        entry.register_count = registers;
        entry.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
        module.add_function(entry);
        module.header.function_table_count = 1;
        verum_vbc::validate::validate_module(&module).expect("invalid benchmark program");
        Self {
            module: Arc::new(module),
            expected,
            instructions: u64::try_from(count).unwrap(),
        }
    }

    pub(super) fn run_checked(&self) -> i64 {
        let result = {
            let mut state = InterpreterState::new(Arc::clone(&self.module));
            state.config.max_instructions = self.instructions;
            let value = execute_table(&mut state, FunctionId(0)).expect("benchmark VM failed");
            assert_eq!(
                state.global_instruction_count, self.instructions,
                "wrong work count"
            );
            assert_eq!(state.call_stack.depth(), 0);
            assert_eq!(state.registers.top(), 0);
            assert!(
                value.is_inline_int() || value.is_boxed_int(),
                "expected an Int"
            );
            value.try_as_i64().expect("missing boxed Int")
        };
        // The arithmetic loop creates boxed integers. No VM or boxed Value
        // survives this scope, so iterations can safely release their storage.
        verum_vbc::reset_global_value_tables();
        assert_eq!(result, self.expected, "wrong benchmark result");
        result
    }
}

/// Sum loop: sum = 0; for i in 0..n { sum += i; } return sum
pub(super) fn sum(n: i64) -> Program {
    let instructions = [
        Instruction::LoadI {
            dst: Reg(0),
            value: n,
        },
        Instruction::LoadI {
            dst: Reg(1),
            value: 0,
        }, // sum
        Instruction::LoadI {
            dst: Reg(2),
            value: 0,
        }, // i
        // loop:
        Instruction::CmpI {
            op: CompareOp::Lt,
            dst: Reg(3),
            a: Reg(2),
            b: Reg(0),
        },
        Instruction::JmpNot {
            cond: Reg(3),
            offset: 4,
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(1),
            a: Reg(1),
            b: Reg(2),
        },
        Instruction::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(2),
            src: Reg(2),
        },
        Instruction::Jmp { offset: -4 },
        // end:
        Instruction::Ret { value: Reg(1) },
    ];
    // Initializers, final comparison, branch and return, plus five instructions per item.
    Program::new("sum_loop", &instructions, 4, n * (n - 1) / 2, 6 + 5 * n)
}

/// Nested loop: sum = 0; for i in 0..n { for j in 0..n { sum += 1; } } return sum
pub(super) fn nested(n: i64) -> Program {
    let instructions = [
        // r0 = n, r1 = sum, r2 = i, r3 = j, r4 = cmp_i, r5 = cmp_j
        Instruction::LoadI {
            dst: Reg(0),
            value: n,
        },
        Instruction::LoadI {
            dst: Reg(1),
            value: 0,
        }, // sum
        Instruction::LoadI {
            dst: Reg(2),
            value: 0,
        }, // i = 0
        // outer loop:
        Instruction::CmpI {
            op: CompareOp::Lt,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(0),
        },
        Instruction::JmpNot {
            cond: Reg(4),
            offset: 9,
        }, // to end
        Instruction::LoadI {
            dst: Reg(3),
            value: 0,
        }, // j = 0
        // inner loop:
        Instruction::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(3),
            b: Reg(0),
        },
        Instruction::JmpNot {
            cond: Reg(5),
            offset: 4,
        }, // to outer_inc
        Instruction::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        }, // sum++
        Instruction::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(3),
            src: Reg(3),
        }, // j++
        Instruction::Jmp { offset: -4 }, // to inner loop
        // outer_inc:
        Instruction::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(2),
            src: Reg(2),
        }, // i++
        Instruction::Jmp { offset: -9 }, // to outer loop
        // end:
        Instruction::Ret { value: Reg(1) },
    ];
    // Each row also does its own failed inner comparison and branch.
    Program::new("nested_loop", &instructions, 6, n * n, 6 + n * (7 + 5 * n))
}

/// Arithmetic-heavy: repeated multiply-add operations
pub(super) fn arithmetic(n: i64) -> Program {
    let instructions = [
        // r0 = n, r1 = counter, r2 = a, r3 = b, r4 = tmp
        Instruction::LoadI {
            dst: Reg(0),
            value: n,
        },
        Instruction::LoadI {
            dst: Reg(1),
            value: 0,
        },
        Instruction::LoadI {
            dst: Reg(2),
            value: 1,
        },
        Instruction::LoadI {
            dst: Reg(3),
            value: 2,
        },
        // loop:
        Instruction::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(1),
            b: Reg(0),
        },
        Instruction::JmpNot {
            cond: Reg(5),
            offset: 9,
        },
        // a = a * 3 + b
        Instruction::LoadI {
            dst: Reg(4),
            value: 3,
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(4),
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(2),
            a: Reg(4),
            b: Reg(3),
        },
        // b = b + a % 7
        Instruction::LoadI {
            dst: Reg(4),
            value: 7,
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Mod,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(4),
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(3),
            a: Reg(3),
            b: Reg(4),
        },
        Instruction::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        Instruction::Jmp { offset: -9 },
        // end:
        Instruction::Ret { value: Reg(2) },
    ];
    // Independent host recurrence with the VM's signed, wrapping Int semantics.
    let (mut a, mut b) = (1i64, 2i64);
    for _ in 0..n {
        a = a.wrapping_mul(3).wrapping_add(b);
        b = b.wrapping_add(a % 7);
    }
    Program::new("arith_heavy", &instructions, 6, a, 7 + 10 * n)
}
