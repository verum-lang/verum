//! A proven scalar use can retire a private projected sum before the next
//! method. All other continuations still observe the ordinary owner.
use super::*;
use verum_vbc::{Value, module::Constant};

#[derive(Clone, Copy)]
enum Tail {
    Plain,
    Reread,
    Zero,
    Wide,
    Overlap,
    Condition,
}

fn image(method: &str, tail: Tail) -> Interpreter {
    let mut m = VbcModule::new("turn".into());
    declarations(&mut m, Path::Present);
    let mut main = FunctionDescriptor::new(m.intern_string("turn.main"));
    main.params.push(ParamDescriptor {
        name: m.intern_string("factor"),
        type_ref: INT,
        ..Default::default()
    });
    main.return_type = INT;
    let modulus = m.add_constant(Constant::Int(if matches!(tail, Tail::Zero) {
        0
    } else {
        97
    }));
    let project = || I::GetVariantData {
        dst: Reg(4),
        variant: Reg(2),
        field: 0,
    };
    let ops = List::from_iter([
        I::LoadI {
            dst: Reg(1),
            value: 73,
        },
        I::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(1), 1),
        },
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 10,
        },
        project(),
        I::Mov {
            dst: Reg(1),
            src: if matches!(tail, Tail::Condition) {
                Reg(3)
            } else {
                Reg(4)
            },
        },
        I::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(5),
            a: Reg(4),
            b: Reg(0),
        },
        I::LoadK {
            dst: Reg(1),
            const_id: modulus.0,
        },
        I::BinaryI {
            op: if matches!(tail, Tail::Wide) {
                BinaryIntOp::Add
            } else {
                BinaryIntOp::Mod
            },
            dst: Reg(5),
            a: Reg(5),
            b: Reg(1),
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(5),
        },
        I::CallM {
            dst: Reg(5),
            receiver: Reg(1),
            method_id: m.intern_string(method).0,
            args: RegRange::default(),
        },
        match tail {
            Tail::Reread => project(),
            Tail::Overlap => I::Mov {
                dst: Reg(4),
                src: Reg(2),
            },
            _ => I::Nop,
        },
        if matches!(tail, Tail::Overlap) {
            I::GetVariantData {
                dst: Reg(4),
                variant: Reg(4),
                field: 0,
            }
        } else {
            I::Ret { value: Reg(4) }
        },
        I::Ret { value: Reg(1) },
    ]);
    add(&mut m, main, ops);
    producer(&mut m, Path::Present);
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.run_global_ctors().unwrap();
    vm.state.heap.alloc(TypeId::U64, 16).unwrap();
    vm.state.config.count_instructions = false;
    vm
}

fn step(vm: &mut Interpreter, input: i64, offset: u64, elided: bool) -> i64 {
    let before = vm.state.heap.stats().clone();
    vm.state.global_instruction_count = offset;
    let result = vm
        .execute_function_with_args(FunctionId(0), &[Value::from_i64(input)])
        .unwrap();
    let after = vm.state.heap.stats();
    assert_eq!(after.total_allocs - before.total_allocs, 1);
    assert_eq!(
        after.elided_allocs - before.elided_allocs,
        u64::from(elided)
    );
    result.try_as_i64().unwrap()
}

#[test]
fn a_selected_projection_rechecks_its_inputs_and_the_poll_window() {
    for method in ["count_ones", "Int.to_f64"] {
        let mut vm = image(method, Tail::Plain);
        // The product doesn't fit an inline register. The later version does.
        let factor = 1 << 45;
        for (arg, start, elided) in [
            (factor, 0, false),
            (factor, 0, true),
            (i64::MAX, 0, false),
            (factor, 244, false),
            (factor, 0, true),
        ] {
            assert_eq!(step(&mut vm, arg, start, elided), 73);
            assert_eq!(vm.state.global_instruction_count - start, 18);
        }
        vm.state.config.count_instructions = true;
        assert_eq!(step(&mut vm, factor, 0, false), 73);
    }
}

#[test]
fn later_aliases_a_different_method_and_unproven_versions_keep_the_shell() {
    for (method, tail) in [
        ("count_ones", Tail::Reread),
        ("count_ones", Tail::Overlap),
        ("count_ones", Tail::Wide),
        ("count_ones", Tail::Condition),
        ("abs", Tail::Plain),
    ] {
        let mut vm = image(method, tail);
        for _ in 0..3 {
            step(&mut vm, 13, 0, false);
        }
    }
    let mut vm = image("count_ones", Tail::Zero);
    let result = vm.execute_function_with_args(FunctionId(0), &[Value::from_i64(13)]);
    assert!(result.is_err());
    assert_eq!(vm.state.heap.stats().elided_allocs, 0);
}

#[test]
fn a_stop_before_the_selection_still_has_the_real_owner() {
    for fuel in 10..16 {
        for count in [false, true] {
            let mut vm = image("count_ones", Tail::Plain);
            assert_eq!(step(&mut vm, 5, 0, false), 73);
            vm.state.global_instruction_count = 0;
            vm.state.config.max_instructions = fuel;
            vm.state.config.count_instructions = count;
            let before = vm.state.heap.stats().clone();
            let result = vm.execute_function_with_args(FunctionId(0), &[Value::from_i64(13)]);
            assert!(result.is_err());
            let after = vm.state.heap.stats();
            assert_eq!(after.elided_allocs, before.elided_allocs);
            assert_eq!(after.total_frees, before.total_frees);
            assert_eq!(after.total_allocs - before.total_allocs, 1);
        }
    }
}

// The projected payload flows through r5. The comparison overwrites the
// same register, so using the post-comparison value as its input is invalid.
fn bypass_module(op: CompareOp, on_true: bool, reread: bool) -> VbcModule {
    let mut m = VbcModule::new("turn".into());
    declarations(&mut m, Path::Present);
    let mut main = FunctionDescriptor::new(m.intern_string("turn.main"));
    main.params.push(ParamDescriptor {
        name: m.intern_string("threshold"),
        type_ref: INT,
        ..Default::default()
    });
    main.return_type = INT;
    let project = || I::GetVariantData {
        dst: Reg(4),
        variant: Reg(2),
        field: 0,
    };
    let ops = List::from_iter([
        I::LoadI {
            dst: Reg(1),
            value: 73,
        },
        I::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(1), 1),
        },
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 8,
        },
        project(),
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        I::CmpI {
            op,
            dst: Reg(5),
            a: Reg(0),
            b: Reg(5),
        },
        if on_true {
            I::JmpIf {
                cond: Reg(5),
                offset: 2,
            }
        } else {
            I::JmpNot {
                cond: Reg(5),
                offset: 2,
            }
        },
        I::CallM {
            dst: Reg(4),
            receiver: Reg(4),
            method_id: m.intern_string("count_ones").0,
            args: RegRange::default(),
        },
        if reread {
            project()
        } else {
            I::Ret { value: Reg(4) }
        },
        I::Ret { value: Reg(4) },
        I::Ret { value: Reg(1) },
    ]);
    add(&mut m, main, ops);
    producer(&mut m, Path::Present);
    m
}

fn bypass_vm(module: VbcModule, counted: bool) -> Interpreter {
    let image = InterpreterImage::decode(&serialize_module(&module).unwrap()).unwrap();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    vm.run_global_ctors().unwrap();
    vm.state.heap.alloc(TypeId::U64, 16).unwrap();
    vm.state.config.count_instructions = counted;
    vm
}

#[test]
fn a_proven_bypass_observes_the_current_registers_on_every_visit() {
    for (op, on_true, skips, calls) in [
        (CompareOp::Ne, false, 73, 72),
        (CompareOp::Eq, true, 73, 74),
        (CompareOp::Gt, true, 74, -1),
        (CompareOp::Le, false, 74, 73),
        (CompareOp::Lt, true, -1, 74),
        (CompareOp::Ge, false, -1, 73),
    ] {
        for counted in [false, true] {
            let mut vm = bypass_vm(bypass_module(op, on_true, false), counted);
            for (arg, skip, start, elide) in [
                (skips, true, 0, true),
                (calls, false, 0, false),
                (skips, true, 244, false), // poll between projection and branch
                (skips, true, 0, true),
            ] {
                let result = step(&mut vm, arg, start, !counted && elide);
                assert_eq!(result, if skip { 73 } else { 3 });
                assert_eq!(
                    vm.state.global_instruction_count - start,
                    if skip { 14 } else { 15 }
                );
            }
        }
    }
    let mut vm = bypass_vm(bypass_module(CompareOp::Gt, true, false), false);
    assert_eq!(step(&mut vm, i64::MAX, 0, false), 73);
    let mut vm = bypass_vm(bypass_module(CompareOp::Ne, false, true), false);
    assert_eq!(step(&mut vm, 73, 0, false), 73);
}

#[test]
fn a_stop_before_the_bypass_keeps_the_owner_and_exact_resume_state() {
    for limit in 8..=14 {
        let run = |counted| {
            let mut vm = bypass_vm(bypass_module(CompareOp::Ne, false, false), counted);
            vm.state.config.max_instructions = limit;
            let result = vm.execute_function_with_args(FunctionId(0), &[Value::from_i64(73)]);
            let frames = vm
                .state
                .call_stack
                .iter()
                .map(|f| (f.function, f.pc))
                .collect::<List<_>>();
            let top = vm.state.registers.top();
            let generations = (0..top)
                .map(|slot| vm.state.registers.get_generation_epoch(slot as u32))
                .collect::<List<_>>();
            let heap = &mut vm.state.heap;
            assert_eq!(
                heap.stats().elided_allocs,
                u64::from(!counted && limit >= 13)
            );
            assert_eq!(result.is_ok(), limit >= 14);
            (
                result
                    .map(|v| v.to_bits())
                    .map_err(|e| verum_common::Text::from(format!("{e:?}"))),
                frames,
                top,
                generations,
                vm.state.global_instruction_count,
                heap.object_count(),
                heap.allocated(),
                heap.stats().total_allocs,
                heap.stats().total_frees,
                heap.next_generation(),
            )
        };
        assert_eq!(run(false), run(true), "fuel={limit}");
    }
}
