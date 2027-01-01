//! A returned array is still visible at the end of its binding's scope.
//! Only a later completed scope can observe that both slots were reused.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Case {
    Overwritten,
    StillInResult,
    Escaped,
}

fn scopes(case: Case) -> [Interpreter; 3] {
    scope_with_reuse(case, None)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Reuse {
    Scalar,
    NoCheckpoint,
    RetiredOutput,
}

fn scope_with_reuse(case: Case, reuse: Option<Reuse>) -> [Interpreter; 3] {
    let mut module = VbcModule::new("scopes".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("read"));
    caller.id = ID;
    caller.register_count = 6;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from(vec![
        I::TryBegin { handler_offset: 13 },
        I::TryBegin { handler_offset: 12 },
        I::Call {
            dst: ARRAY,
            func_id: 1,
            args: RegRange::default(),
        },
        I::Mov {
            dst: Reg(2),
            src: ARRAY,
        },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::GetE {
            dst: Reg(3),
            arr: Reg(2),
            idx: Reg(0),
        },
        if case == Case::Escaped {
            I::Mov {
                dst: Reg(4),
                src: Reg(2),
            }
        } else {
            I::Nop
        },
        I::DropTyped {
            src: Reg(2),
            type_ref: array_type(),
        },
        I::TryEnd,
        if case == Case::StillInResult {
            I::Nop
        } else {
            I::LoadI {
                dst: ARRAY,
                value: 123,
            }
        },
        I::TryEnd,
        I::LoadUnit { dst: Reg(5) },
        I::Ret { value: Reg(3) },
        I::RethrowException,
    ]);
    if let Some(mode) = reuse {
        // The first cleanup sees the original result and a vacant binding.
        // Reuse the latter for a scalar before the outer cleanup. Without
        // the inner checkpoint we must not infer the old drop retroactively.
        ops[0] = I::TryBegin { handler_offset: 16 };
        ops[1] = I::TryBegin { handler_offset: 15 };
        if mode == Reuse::NoCheckpoint {
            ops[8] = I::Nop;
        }
        let retire = |src| I::DropTyped {
            src,
            type_ref: TypeRef::Concrete(TypeId::INT),
        };
        ops.insert(
            10,
            I::LoadI {
                dst: Reg(2),
                value: 7,
            },
        );
        ops.insert(11, retire(Reg(2)));
        ops.insert(
            12,
            match mode {
                Reuse::Scalar => I::Nop,
                Reuse::NoCheckpoint => I::TryEnd,
                Reuse::RetiredOutput => retire(ARRAY),
            },
        );
    }
    caller.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(caller);
    let mut producer = FunctionDescriptor::new(module.intern_string("pair"));
    producer.id = FunctionId(1);
    producer.register_count = 4;
    producer.return_type = array_type();
    let mut make = pair(false);
    make.extend([
        I::Mov {
            dst: Reg(3),
            src: ARRAY,
        },
        I::Ret { value: Reg(3) },
    ]);
    producer.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&make, &mut module.bytecode);
    producer.bytecode_length = module.bytecode.len() as u32 - producer.bytecode_offset;
    module.add_function(producer);
    module_machines(module)
}

#[test]
fn scalar_reuse_requires_a_witnessed_binding_drop_and_the_original_output_stamp() {
    for (case, mode) in [
        (Case::Overwritten, Reuse::Scalar),
        (Case::Overwritten, Reuse::NoCheckpoint),
        (Case::Overwritten, Reuse::RetiredOutput),
        (Case::StillInResult, Reuse::Scalar),
        (Case::Escaped, Reuse::Scalar),
    ] {
        for extra in [0, 1] {
            for (index, mut vm) in scope_with_reuse(case, Some(mode)).into_iter().enumerate() {
                for _ in 0..2 {
                    assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                }
                let before = vm.state.heap.stats().total_frees;
                let limit = vm.state.global_instruction_count + 14 + 8 + extra;
                vm.state.config.max_instructions = limit;
                assert!(matches!(
                    vm.execute_function(ID),
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
                ));
                let retired =
                    case == Case::Overwritten && mode == Reuse::Scalar && index != 0 && extra == 1;
                assert_eq!(
                    vm.state.heap.stats().total_frees - before,
                    2 * u64::from(retired),
                    "{case:?} {mode:?} {index} {extra}"
                );
                assert!(vm.state.get_reg(Reg(2)).is_unit());
                if case != Case::Overwritten {
                    let slot = if case == Case::Escaped { Reg(4) } else { ARRAY };
                    let data = backing_of(&vm, vm.state.get_reg(slot), 2);
                    assert_contents(&vm, data, 2, 2);
                } else if mode == Reuse::RetiredOutput {
                    assert!(vm.state.get_reg(ARRAY).is_unit());
                } else {
                    assert_eq!(vm.state.get_reg(ARRAY).try_as_i64(), Some(123));
                }
            }
        }
    }
}

#[test]
fn a_completed_outer_scope_can_only_retire_an_overwritten_unaliased_return() {
    for case in [Case::Overwritten, Case::StillInResult, Case::Escaped] {
        for extra in [0, 1] {
            for (index, mut vm) in scopes(case).into_iter().enumerate() {
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                let before = vm.state.heap.stats().total_frees;
                // Eleven caller operations through the outer TryEnd, eight
                // in the producer. Do not retire at an immediate fuel stop.
                let limit = vm.state.global_instruction_count + 11 + 8 + extra;
                vm.state.config.max_instructions = limit;
                assert!(matches!(
                    vm.execute_function(ID),
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
                ));
                let release = case == Case::Overwritten && index != 0 && extra == 1;
                assert_eq!(
                    vm.state.heap.stats().total_frees - before,
                    2 * u64::from(release),
                    "{case:?} {index} {extra}"
                );
                assert!(vm.state.get_reg(Reg(2)).is_unit());
                if case != Case::StillInResult {
                    assert_eq!(vm.state.get_reg(ARRAY).try_as_i64(), Some(123));
                }
                if case != Case::Overwritten {
                    let slot = if case == Case::Escaped { Reg(4) } else { ARRAY };
                    let data = backing_of(&vm, vm.state.get_reg(slot), 2);
                    assert_contents(&vm, data, 2, 2);
                }
            }
        }
    }
}
