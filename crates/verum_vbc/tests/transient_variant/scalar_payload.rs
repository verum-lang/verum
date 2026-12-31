//! A protocol call projects a Value. A later numeric observer needs its own guards.
use super::*;
use verum_vbc::Value;

fn protocol(id: TypeId, observe: bool) -> impl Fn(bool) -> Interpreter {
    protocol_with_drop(id, id, observe)
}

fn protocol_with_drop(id: TypeId, drop_id: TypeId, observe: bool) -> impl Fn(bool) -> Interpreter {
    let ty = TypeRef::Concrete(id);
    let mut m = VbcModule::new("turn".into());
    declarations_for(&mut m, Path::Method, ty.clone());
    let mut caller = FunctionDescriptor::new(m.intern_string("turn.main"));
    caller.params.push(ParamDescriptor {
        name: m.intern_string("item"),
        type_ref: ty.clone(),
        ..Default::default()
    });
    caller.return_type = ty.clone();
    let method_id = m.intern_string("dyn:turn.Source.advance").0;
    let continuation = if observe {
        I::CallM {
            dst: Reg(5),
            receiver: Reg(4),
            method_id: m.intern_string("count_ones").0,
            args: RegRange::default(),
        }
    } else {
        I::LoadUnit { dst: Reg(2) }
    };
    add(
        &mut m,
        caller,
        List::from_iter([
            I::New {
                dst: Reg(1),
                type_id: CELL.0,
                field_count: 1,
            },
            I::SetF {
                obj: Reg(1),
                field_idx: 0,
                value: Reg(0),
            },
            I::BindMethodReceiver {
                type_ref: TypeRef::Concrete(CELL),
            },
            I::CallM {
                dst: Reg(2),
                receiver: Reg(1),
                method_id,
                args: RegRange::default(),
            },
            I::IsVar {
                dst: Reg(3),
                value: Reg(2),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(3),
                offset: 4,
            },
            I::GetVariantData {
                dst: Reg(4),
                variant: Reg(2),
                field: 0,
            },
            continuation,
            I::Ret { value: Reg(4) },
            I::Ret { value: Reg(0) },
        ]),
    );
    // With a receiver parameter, this declaration controls only DropTyped.
    producer_for(&mut m, Path::Method, TypeRef::Concrete(drop_id));
    let bytes = serialize_module(&m).unwrap();
    move |counted| {
        let image = InterpreterImage::decode(&bytes).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.run_global_ctors().unwrap();
        // Give the one-field variant a real vacant slot before the first call.
        vm.state.heap.alloc(TypeId::U64, 16).unwrap();
        vm.state.config.count_instructions = counted;
        vm
    }
}

#[test]
fn protocol_projection_preserves_scalar_bits_without_publishing_the_shell() {
    for (id, values) in [
        (
            TypeId::FLOAT,
            [
                Value::from_f64(-0.0),
                Value::from_f64(f64::from_bits(0xfff8_0000_0000_1234)),
            ],
        ),
        (
            TypeId::BOOL,
            [Value::from_bool(false), Value::from_bool(true)],
        ),
        (TypeId::UNIT, [Value::unit(); 2]),
        (
            TypeId::INT,
            [Value::from_i64(i64::MIN), Value::from_i64(i64::MAX)],
        ),
        (
            TypeId::I128,
            [Value::from_i128(i128::MIN), Value::from_i128(i128::MAX)],
        ),
    ] {
        let machine = protocol(id, false);
        for counted in [true, false] {
            let mut vm = machine(counted);
            for value in values {
                let start = vm.state.global_instruction_count;
                let before = vm.state.heap.stats().clone();
                let result = vm
                    .execute_function_with_args(FunctionId(0), &[value])
                    .unwrap();
                assert_eq!(result.to_bits(), value.to_bits(), "{id:?}");
                assert_eq!(vm.state.global_instruction_count - start, 14);
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 2);
                assert_eq!(after.total_frees - before.total_frees, 1);
                assert_eq!(
                    after.elided_allocs - before.elided_allocs,
                    u64::from(!counted),
                    "{id:?}"
                );
            }
        }
    }
}

#[test]
fn an_inline_text_value_does_not_grant_trivial_cleanup_to_its_declaration() {
    let mut vm = protocol(TypeId::TEXT, false)(false);
    let value = Value::from_small_string("item").unwrap();
    let before = vm.state.heap.stats().clone();
    let result = vm
        .execute_function_with_args(FunctionId(0), &[value])
        .unwrap();
    assert_eq!(result.to_bits(), value.to_bits());
    let after = vm.state.heap.stats();
    assert_eq!(after.total_allocs - before.total_allocs, 2);
    assert_eq!(after.elided_allocs, before.elided_allocs);
}

#[test]
fn a_mismatched_text_drop_must_fail_before_return_even_after_an_image_change() {
    let invalid = protocol_with_drop(TypeId::FLOAT, TypeId::TEXT, false);
    let valid = protocol(TypeId::FLOAT, false);
    let value = Value::from_f64(-3.5);
    for replace in [false, true] {
        for counted in [true, false] {
            let mut vm = if replace {
                let mut warm = valid(counted);
                let result = warm
                    .execute_function_with_args(FunctionId(0), &[value])
                    .unwrap();
                assert_eq!(result.to_bits(), value.to_bits());
                // The producer, destination, tag and PCs of the cached plan
                // are unchanged. The operand of DropTyped is now Text.
                warm.state.module = invalid(counted).state.module.clone();
                warm
            } else {
                invalid(counted)
            };
            let start = vm.state.global_instruction_count;
            let before = vm.state.heap.stats().clone();
            let error = vm
                .execute_function_with_args(FunctionId(0), &[value])
                .unwrap_err();
            assert!(
                matches!(&error, verum_vbc::interpreter::InterpreterError::InvalidOperand { message }
                    if message == "Text requires a live record allocation"),
                "{error}"
            );
            assert_eq!(vm.state.global_instruction_count - start, 8);
            assert_eq!(vm.state.call_stack.current().unwrap().function, FunctionId(1));
            assert_eq!(vm.state.get_reg(Reg(0)).to_bits(), value.to_bits());
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 2);
            assert_eq!(after.total_frees, before.total_frees);
            assert_eq!(after.elided_allocs, before.elided_allocs);
        }
    }
}

#[test]
fn a_warm_integer_observer_does_not_preapprove_a_boxed_projection() {
    let mut vm = protocol(TypeId::INT, true)(false);
    for (input, elided) in [(7, 0), (9, 1), (i64::MAX, 0), (11, 1)] {
        let value = Value::from_i64(input);
        let before = vm.state.heap.stats().elided_allocs;
        let result = vm
            .execute_function_with_args(FunctionId(0), &[value])
            .unwrap();
        assert_eq!(result.to_bits(), value.to_bits());
        assert_eq!(
            vm.state.heap.stats().elided_allocs - before,
            elided,
            "{input}"
        );
    }
}

#[test]
fn every_stop_before_projection_keeps_the_real_owner_and_drop_obligation() {
    let machine = protocol(TypeId::FLOAT, false);
    let run = |counted, limit, zero_work| {
        let mut vm = machine(counted);
        vm.state.config.max_instructions = limit;
        if zero_work {
            vm.state.config.typed_copy_limits.max_work = 0;
        }
        let before = vm.state.heap.stats().clone();
        let outcome = vm.execute_function_with_args(FunctionId(0), &[Value::from_f64(-0.0)]);
        assert!(outcome.is_err());
        let heap = vm.state.heap.stats();
        // BindMethodReceiver and CallM share a dispatch. The projection
        // is the twelfth instruction, after the producer's typed retirement.
        let folded = !counted && !zero_work && limit >= 12;
        assert_eq!(heap.elided_allocs - before.elided_allocs, u64::from(folded));
        let top = vm.state.registers.top();
        if top < 12 {
            vm.state
                .registers
                .try_push_frame((12 - top) as u16)
                .unwrap();
        }
        (
            format!("{:?}", outcome.unwrap_err()),
            vm.state.global_instruction_count,
            vm.state
                .call_stack
                .iter()
                .map(|f| (f.function, f.pc))
                .collect::<List<_>>(),
            top,
            (0..12)
                .map(|slot| vm.state.registers.get_generation_epoch(slot))
                .collect::<List<_>>(),
            vm.state.heap.object_count(),
            vm.state.heap.stats().total_frees - before.total_frees,
        )
    };
    for limit in 1..14 {
        assert_eq!(run(false, limit, false), run(true, limit, false), "{limit}");
    }
    assert_eq!(run(false, 0, true), run(true, 0, true));
}
