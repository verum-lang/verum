//! A tested empty sum stays live until its actual branch and any intervening
//! calls establish that neither the value nor its address was observed.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Arm {
    Skip,
    Normal,
    Explicit,
    Borrow,
    Handler,
    BackEdge,
    Intercept,
    Fallback,
    Throw,
}

fn program(arm: Arm) -> VbcModule {
    let mut module = VbcModule::new("turn".into());
    declarations(&mut module, Path::Empty);
    let mut main = FunctionDescriptor::new(module.intern_string("turn.main"));
    main.return_type = INT;
    let read = || I::IsVar {
        dst: Reg(3),
        value: Reg(2),
        tag: 0,
    };
    // The scalar run may combine the LoadI and the second conditional.
    // The bypass jumps straight to replacement. The other edge crosses
    // both an ordinary call and an unbound method before normal cleanup.
    let ops = List::from_iter([
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(0), 1),
        },
        read(),
        I::JmpIf {
            cond: Reg(3),
            offset: 2,
        },
        I::Ret { value: Reg(0) },
        I::LoadI {
            dst: Reg(5),
            value: i64::from(arm != Arm::Skip),
        },
        I::JmpNot {
            cond: Reg(5),
            offset: 10,
        },
        I::Call {
            dst: Reg(4),
            func_id: 2,
            args: RegRange::new(Reg(0), 1),
        },
        I::TryBegin { handler_offset: 5 },
        I::CallM {
            dst: Reg(1),
            receiver: Reg(4),
            method_id: module
                .intern_string(if arm == Arm::Fallback {
                    "signum"
                } else {
                    "count_ones"
                })
                .0,
            args: RegRange::default(),
        },
        match arm {
            Arm::Explicit => read(),
            Arm::Borrow => I::RefLocal {
                dst: Reg(4),
                src: Reg(2),
            },
            Arm::BackEdge => I::JmpNot {
                cond: Reg(5),
                offset: -4,
            },
            Arm::Throw => I::Throw { error: Reg(0) },
            _ => I::Nop,
        },
        I::TryEnd,
        I::Jmp { offset: 4 },
        I::GetException { dst: Reg(4) },
        if arm == Arm::Handler { read() } else { I::Nop },
        I::Ret { value: Reg(0) },
        I::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
        // Change the slot generation. A stale deferred receipt cannot
        // rely on frame exit to disguise a missed retirement point.
        I::DropTyped {
            src: Reg(2),
            type_ref: INT,
        },
        I::Ret { value: Reg(0) },
    ]);
    add(&mut module, main, ops);
    producer(&mut module, Path::Empty);
    let mut next = FunctionDescriptor::new(module.intern_string(if arm == Arm::Intercept {
        "Heap.into_raw"
    } else {
        "turn.identity"
    }));
    next.return_type = INT;
    next.params.push(ParamDescriptor {
        name: module.intern_string("argument"),
        type_ref: INT,
        ..Default::default()
    });
    add(
        &mut module,
        next,
        List::from_single(I::Ret { value: Reg(0) }),
    );
    module
}

fn image(arm: Arm, counted: bool) -> Interpreter {
    let bytes = serialize_module(&program(arm)).unwrap();
    let mut vm = InterpreterImage::decode(&bytes)
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.run_global_ctors().unwrap();
    vm.state.config.count_instructions = counted;
    vm
}

#[test]
fn only_the_skipped_or_fully_observed_arm_can_retire_an_empty_shell() {
    for arm in [
        Arm::Skip,
        Arm::Normal,
        Arm::Explicit,
        Arm::Borrow,
        Arm::Handler,
        Arm::BackEdge,
        Arm::Intercept,
        Arm::Fallback,
        Arm::Throw,
    ] {
        for counted in [true, false] {
            let mut vm = image(arm, counted);
            for run in 0..3 {
                // On the first ordinary call there is no live proof that
                // the selected body consumes only the declared arguments.
                let retired = u64::from(arm == Arm::Skip || (arm == Arm::Normal && run != 0));
                let before = vm.state.heap.stats().clone();
                let steps = vm.state.global_instruction_count;
                let value = vm.execute_function(FunctionId(0)).unwrap();
                assert_eq!(value.try_as_i64(), Some(73));
                let after = vm.state.heap.stats();
                let expected = match arm {
                    Arm::Skip => 11,
                    Arm::Throw => 16,
                    _ => 18,
                };
                assert_eq!(
                    vm.state.global_instruction_count - steps,
                    expected,
                    "{arm:?}"
                );
                assert_eq!(after.total_allocs - before.total_allocs, 1);
                assert_eq!(after.elided_allocs, before.elided_allocs);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    retired,
                    "{arm:?} counted={counted} run={run}"
                );
                assert!(vm.state.exception_handlers.is_empty());
            }
        }
    }
}

#[test]
fn an_interrupted_arm_cannot_retire_at_a_future_try_end() {
    for counted in [true, false] {
        for fuel in 8..=15 {
            let mut vm = image(Arm::Normal, counted);
            consume_then_call(&mut vm, 0);
            vm.state.config.max_instructions = vm.state.global_instruction_count + fuel;
            let before = vm.state.heap.stats().total_frees;
            assert!(matches!(
                vm.execute_function(FunctionId(0)),
                Err(verum_vbc::interpreter::InterpreterError::InstructionLimitExceeded { .. })
            ));
            // Step 14 successfully pops the matching handler.
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                u64::from(fuel >= 14),
                "counted={counted} fuel={fuel}"
            );
            vm.reset();
            vm.state.config.max_instructions = 0;
            consume_then_call(&mut vm, 0);
            consume_then_call(&mut vm, 1);
        }
    }
}

#[test]
fn a_shared_cleanup_can_retire_an_overwritten_shell_only_after_the_observer() {
    for (alias, skip, handler, retired) in [
        (false, false, false, 1),
        (true, false, false, 0),
        (true, true, false, 1),
        (false, false, true, 0),
    ] {
        let mut module = VbcModule::new("cleanup".into());
        declarations(&mut module, Path::Empty);
        let mut main = FunctionDescriptor::new(module.intern_string("cleanup.main"));
        main.return_type = INT;
        let copy = || I::Mov {
            dst: Reg(4),
            src: Reg(2),
        };
        let ops = List::from_iter([
            I::TryBegin { handler_offset: 16 },
            I::LoadI {
                dst: Reg(0),
                value: 73,
            },
            I::Call {
                dst: Reg(2),
                func_id: 1,
                args: RegRange::new(Reg(0), 1),
            },
            I::IsVar {
                dst: Reg(3),
                value: Reg(2),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(3),
                offset: 2,
            },
            I::Ret { value: Reg(0) },
            if skip {
                I::JmpIf {
                    cond: Reg(3),
                    offset: 5,
                }
            } else {
                I::JmpNot {
                    cond: Reg(3),
                    offset: 5,
                }
            },
            I::Not {
                dst: Reg(5),
                src: Reg(3),
            },
            if alias { copy() } else { I::Nop },
            I::LoadUnit { dst: Reg(2) },
            I::Jmp { offset: 2 },
            I::LoadUnit { dst: Reg(2) },
            copy(), // Copies Unit after the join, never the old owner.
            I::TryEnd,
            // A missed checkpoint cannot be hidden by frame departure.
            I::DropTyped {
                src: Reg(2),
                type_ref: INT,
            },
            I::Ret { value: Reg(0) },
            I::GetException { dst: Reg(5) },
            if handler { copy() } else { I::Nop },
            I::Ret { value: Reg(0) },
        ]);
        add(&mut module, main, ops);
        producer(&mut module, Path::Empty);
        let bytes = serialize_module(&module).unwrap();
        for counted in [true, false] {
            let mut vm = InterpreterImage::decode(&bytes)
                .unwrap()
                .instantiate(InterpreterConfig::default())
                .unwrap();
            vm.run_global_ctors().unwrap();
            vm.state.config.count_instructions = counted;
            for _ in 0..2 {
                assert_eq!(consume_then_call(&mut vm, retired).0, 73);
            }
        }
    }
}
