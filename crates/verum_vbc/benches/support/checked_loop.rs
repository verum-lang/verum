//! Bounded, checked execution of single-function integer benchmark programs.

use std::sync::Arc;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{BinaryIntOp, CompareOp, Instruction, Reg, UnaryIntOp};
use verum_vbc::interpreter::{InterpreterState, execute_table};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::{TypeId, TypeRef};
use verum_vbc::value::{MAX_SMALL_INT, MIN_SMALL_INT};

pub(crate) struct Program {
    pub(crate) module: Arc<VbcModule>,
    pub(crate) expected: i64,
    pub(crate) instructions: u64,
}

impl Program {
    pub(crate) fn new(
        name: &str,
        code: &[Instruction],
        registers: u16,
        expected: i64,
        count: i64,
    ) -> Self {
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

    pub(crate) fn run_checked(&self) -> i64 {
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
            if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&self.expected) {
                assert!(value.is_inline_int(), "expected an inline Int");
            } else {
                assert!(value.is_boxed_int(), "expected a boxed Int");
            }
            value.try_as_i64().expect("missing boxed Int")
        };
        // Arithmetic can create boxed integers. No VM or boxed Value
        // survives this scope, so iterations can safely release their storage.
        verum_vbc::reset_global_value_tables();
        assert_eq!(result, self.expected, "wrong benchmark result");
        result
    }
}

/// Sum loop: sum = 0; for i in 0..n { sum += i; } return sum
pub(crate) fn sum(n: i64) -> Program {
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
