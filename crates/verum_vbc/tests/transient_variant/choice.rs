//! Select a field version on the actual edge of a shared return.
use super::*;
use verum_vbc::Value;

fn set(src: u16) -> I {
    I::SetVariantData {
        variant: Reg(3),
        field: 0,
        value: Reg(src),
    }
}

fn program(inverse: bool, other: List<I>) -> impl Fn(bool) -> Interpreter {
    with_calls(inverse, other, 0)
}

fn with_calls(inverse: bool, other: List<I>, calls: usize) -> impl Fn(bool) -> Interpreter {
    let mut module = VbcModule::new("turn".into());
    declarations(&mut module, Path::Present);
    let mut descriptor = |name, result| {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.return_type = result;
        for (param, ty) in [
            ("left", INT),
            ("right", INT),
            ("select", TypeRef::Concrete(TypeId::BOOL)),
        ] {
            f.params.push(ParamDescriptor {
                name: module.intern_string(param),
                type_ref: ty,
                ..Default::default()
            });
        }
        f
    };
    let caller = descriptor("turn.main", INT);
    let producer = descriptor("turn.choose", TypeRef::Concrete(STEP));
    let mut caller_ops = List::from_iter([
        I::Call {
            dst: Reg(3),
            func_id: 1,
            args: RegRange::new(Reg(0), 3),
        },
        I::IsVar {
            dst: Reg(4),
            value: Reg(3),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(4),
            offset: 3 + calls as i32,
        },
        I::GetVariantData {
            dst: Reg(5),
            variant: Reg(3),
            field: 0,
        },
    ]);
    for _ in 0..calls {
        caller_ops.push(I::Call {
            dst: Reg(4),
            func_id: 2,
            args: RegRange::new(Reg(5), 1),
        });
    }
    caller_ops.push(I::Ret { value: Reg(5) });
    caller_ops.push(I::Ret { value: Reg(0) });
    add(&mut module, caller, caller_ops);
    let mut ops = List::from_iter([
        I::MakeVariantTyped {
            dst: Reg(3),
            type_id: STEP.0,
            tag: 1,
            field_count: 1,
        },
        if inverse {
            I::JmpNot {
                cond: Reg(2),
                offset: 3,
            }
        } else {
            I::JmpIf {
                cond: Reg(2),
                offset: 3,
            }
        },
        set(0),
        I::Jmp {
            offset: 1 + other.len() as i32,
        },
    ]);
    ops.extend(other);
    ops.push(I::Ret { value: Reg(3) });
    add(&mut module, producer, ops);
    if calls > 0 {
        let mut pass = FunctionDescriptor::new(module.intern_string("turn.pass"));
        pass.params.push(ParamDescriptor {
            name: module.intern_string("input"),
            type_ref: INT,
            ..Default::default()
        });
        pass.return_type = INT;
        add(
            &mut module,
            pass,
            List::from_iter([I::Ret { value: Reg(0) }]),
        );
    }
    let bytes = serialize_module(&module).unwrap();
    move |counted| {
        let mut vm = InterpreterImage::decode(&bytes)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.run_global_ctors().unwrap();
        vm.state.heap.alloc(TypeId::U64, 16).unwrap();
        vm.state.config.count_instructions = counted;
        vm
    }
}

fn args(left: i64, cond: bool) -> [Value; 3] {
    [
        Value::from_i64(left),
        Value::from_i64(-left),
        Value::from_bool(cond),
    ]
}

#[test]
fn both_edges_keep_their_field_version_and_exact_wire_cost() {
    for inverse in [false, true] {
        let make = program(inverse, List::from_iter([set(1)]));
        for counted in [true, false] {
            let mut vm = make(counted);
            for (left, cond) in [(13, true), (42, false), (73, true), (19, false)] {
                let before = vm.state.heap.stats().clone();
                let start = vm.state.global_instruction_count;
                let value = vm
                    .execute_function_with_args(FunctionId(0), &args(left, cond))
                    .unwrap();
                let taken = cond != inverse;
                assert_eq!(value.try_as_i64(), Some(if taken { -left } else { left }));
                assert_eq!(
                    vm.state.global_instruction_count - start,
                    if taken { 9 } else { 10 }
                );
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 1);
                assert_eq!(after.total_frees - before.total_frees, 1);
                assert_eq!(
                    after.elided_allocs - before.elided_allocs,
                    u64::from(!counted)
                );
            }
        }
    }
}

#[test]
fn a_stop_before_the_actual_projection_cannot_fold_the_shorter_path_instead() {
    let make = program(false, List::from_iter([set(1)]));
    for cond in [false, true] {
        let due = if cond { 8 } else { 9 };
        for limit in 2..=due {
            let run = |counted| {
                let mut vm = make(counted);
                vm.state.config.max_instructions = limit;
                let before = vm.state.heap.stats().clone();
                let error = vm
                    .execute_function_with_args(FunctionId(0), &args(13, cond))
                    .unwrap_err();
                let after = vm.state.heap.stats();
                assert_eq!(
                    after.elided_allocs - before.elided_allocs,
                    u64::from(!counted && limit == due)
                );
                assert_eq!(
                    after.total_frees - before.total_frees,
                    u64::from(limit == due)
                );
                (
                    format!("{error:?}"),
                    vm.state.global_instruction_count,
                    vm.state
                        .call_stack
                        .iter()
                        .map(|f| (f.function, f.pc))
                        .collect::<List<_>>(),
                    vm.state.registers.top(),
                    vm.state.heap.object_count(),
                )
            };
            assert_eq!(run(false), run(true), "cond={cond} limit={limit}");
        }
    }
}

#[test]
fn even_the_untaken_arm_must_initialize_exactly_once_and_keep_the_owner_private() {
    for other in [
        List::new(),
        List::from_iter([set(1), set(0)]),
        (0..16)
            .map(|_| I::Jmp { offset: 1 })
            .chain([set(1)])
            .collect(),
        List::from_iter([
            I::Mov {
                dst: Reg(4),
                src: Reg(3),
            },
            set(1),
        ]),
    ] {
        let mut vm = program(false, other)(false);
        // Only execute the initialized, unaliased arm.
        let before = vm.state.heap.stats().clone();
        let result = vm
            .execute_function_with_args(FunctionId(0), &args(27, false))
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(27));
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 1);
        assert_eq!(after.elided_allocs, before.elided_allocs);
        assert_eq!(after.total_frees, before.total_frees);
    }
}

#[test]
fn a_non_boolean_condition_cannot_reuse_an_earlier_selection() {
    let mut vm = program(false, List::from_iter([set(1)]))(false);
    let mut inputs = args(11, true);
    assert_eq!(
        vm.execute_function_with_args(FunctionId(0), &inputs)
            .unwrap()
            .try_as_i64(),
        Some(-11)
    );
    let before = vm.state.heap.stats().clone();
    inputs[2] = Value::from_i64(0);
    assert_eq!(
        vm.execute_function_with_args(FunctionId(0), &inputs)
            .unwrap()
            .try_as_i64(),
        Some(11)
    );
    assert_eq!(vm.state.heap.stats().elided_allocs, before.elided_allocs);
}

#[test]
fn five_direct_calls_remain_deferred_on_both_edges() {
    // The fifth obligation exceeds the immediate direct-operand proof.
    // A checked producer alone cannot discharge a future observation.
    let mut vm = with_calls(false, List::from_iter([set(1)]), 5)(false);
    for cond in [false, true, false, true] {
        let before = vm.state.heap.stats().clone();
        let result = vm
            .execute_function_with_args(FunctionId(0), &args(8, cond))
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(if cond { -8 } else { 8 }));
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 1);
        assert_eq!(after.elided_allocs, before.elided_allocs);
    }
}
