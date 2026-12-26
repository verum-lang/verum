//! Differential VM tests. Counting selects single-step dispatch even when
//! the same bytes are eligible for a scalar run.
use std::sync::{Arc, atomic::AtomicBool};
use verum_common::{List, Text};
use verum_vbc::{
    FunctionId, Instruction, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Reg},
    interpreter::Interpreter,
    module::FunctionDescriptor,
    types::{TypeId, TypeRef},
};

fn image(code: &[Instruction], registers: u16) -> VbcModule {
    let mut module = VbcModule::new("scalar_test".into());
    let mut f = FunctionDescriptor::new(module.intern_string("main"));
    f.id = FunctionId(0);
    f.register_count = registers;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
    module.add_function(f);
    module.header.function_table_count = 1;
    module
}

#[derive(PartialEq, Debug)]
struct Observation {
    result: Result<i64, Text>,
    count: u64,
    generation: u32,
    depth: usize,
    top: usize,
}

fn check(code: &[Instruction], limit: u64, cancelled: bool, zero_work: bool) -> Observation {
    let module = Arc::new(image(code, 133));
    let run = |counted| {
        let mut vm = Interpreter::try_new_validated(module.clone()).expect("valid test image");
        vm.state.config.max_instructions = limit;
        vm.state.config.count_instructions = counted;
        vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancelled)));
        if zero_work {
            vm.state.config.typed_copy_limits.max_work = 0;
        }
        let result = vm
            .execute_function(FunctionId(0))
            .map(|v| v.try_as_i64().expect("integer result"))
            .map_err(|e| Text::from(format!("{e:?}")));
        let top = vm.state.registers.top();
        // Inspect a retired slot only after making it live again.
        if top == 0 {
            assert_eq!(vm.state.registers.try_push_frame(2), Ok(0));
        }
        Observation {
            result,
            count: vm.state.global_instruction_count,
            generation: vm.state.registers.get_generation(1),
            depth: vm.state.call_stack.depth(),
            top,
        }
    };
    let reference = run(true);
    assert_eq!(run(false), reference);
    reference
}

#[test]
fn typed_copy_and_retirement_match_single_step_at_every_exit() {
    use Instruction::*;
    let int = TypeRef::Concrete(TypeId::INT);
    for dst in [Reg(0), Reg(1), Reg(128)] {
        let mut code = [
            LoadI {
                dst: Reg(0),
                value: 41,
            },
            CloneTyped {
                dst,
                src: Reg(0),
                type_ref: int.clone(),
            },
            CloneTyped {
                dst: Reg(2),
                src: dst,
                type_ref: int.clone(),
            },
            DropTyped {
                src: dst,
                type_ref: int.clone(),
            },
            Ret { value: Reg(2) },
        ];
        assert_eq!(check(&code, 0, false, false).result, Ok(41));
        for limit in 1..=10 {
            check(&code, limit, false, false);
        }
        assert!(check(&code, 0, false, true).result.is_err());
        code[2] = CloneTyped {
            dst: Reg(2),
            src: dst,
            type_ref: TypeRef::Generic(verum_vbc::types::TypeParamId(0)),
        };
        // This function declares no type parameters. A previous concrete
        // copy cannot supply a witness, even if the same value is reused.
        assert!(matches!(
            Interpreter::try_new_validated(Arc::new(image(&code, 133))),
            Err(verum_vbc::interpreter::InterpreterError::ValidationFailed { reason, .. })
                if reason.contains("invalid type parameter reference")
        ));
    }
}

#[test]
fn runs_stop_before_branch_targets_and_do_not_hide_fuel_exhaustion() {
    use Instruction::*;
    for (op, pass) in [
        (CompareOp::Gt, true),
        (CompareOp::Ge, true),
        (CompareOp::Lt, false),
        (CompareOp::Le, false),
    ] {
        let code = [
            LoadI {
                dst: Reg(0),
                value: 513,
            },
            LoadI {
                dst: Reg(1),
                value: 511,
            },
            CmpI {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            JmpNot {
                cond: Reg(2),
                offset: 2,
            },
            LoadI {
                dst: Reg(0),
                value: 17,
            },
            Mov {
                dst: Reg(3),
                src: Reg(0),
            },
            Ret { value: Reg(3) },
        ];
        assert_eq!(
            check(&code, 0, false, false).result,
            Ok(if pass { 17 } else { 513 })
        );
        for n in 1..=8 {
            let row = check(&code, n, false, false);
            assert_eq!(row.result.is_ok(), n >= if pass { 8 } else { 7 });
        }
        assert!(check(&code, 0, false, true).result.is_err());
    }
}

#[test]
fn wide_registers_boxed_operands_and_traps_resume_at_the_next_operation() {
    use Instruction::*;
    for (op, value, expected) in [
        (BinaryIntOp::Add, 2, Some(83)),
        (BinaryIntOp::Sub, 2, Some(79)),
        (BinaryIntOp::Mul, 2, Some(162)),
        (BinaryIntOp::Add, i64::MAX, Some(i64::MAX.wrapping_add(81))),
        (BinaryIntOp::Div, 0, None),
    ] {
        let code = [
            LoadI {
                dst: Reg(0),
                value: 80,
            },
            LoadI {
                dst: Reg(1),
                value: 1,
            },
            BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
            LoadI { dst: Reg(1), value },
            BinaryI {
                op,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
            Mov {
                dst: Reg(132),
                src: Reg(0),
            },
            Ret { value: Reg(132) },
        ];
        assert_eq!(check(&code, 0, false, false).result.ok(), expected);
    }
}

#[test]
fn interrupt_is_observed_on_the_same_logical_instruction() {
    use Instruction::*;
    let mut code = List::new();
    for value in 0..270 {
        code.push(LoadI { dst: Reg(0), value });
    }
    code.push(Ret { value: Reg(0) });
    let row = check(&code, 0, true, false);
    assert!(row.result.is_err());
    assert_eq!(row.count, 256);
    for limit in [8, 9, 10, 244, 248, 249, 254, 255, 256, 257, 269, 270] {
        let row = check(&code, limit, false, false);
        assert!(row.result.is_err());
        assert_eq!(row.count, limit + 1);
    }
    assert_eq!(check(&code, 271, false, false).result, Ok(269));
}
