//! Exercise warmed register sequences against ordinary single-op dispatch.
//! Wide-box markers count actual publications in this test thread.
use super::{Constant, InterpreterState, Reg, Value};
use crate::{
    FunctionDescriptor, Instruction as I, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::BinaryIntOp::{self, *},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    module::FunctionId,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

const SLOTS: u16 = 8;
const ID: FunctionId = FunctionId(0);
const X: i64 = 1 << 32;
const Y: i64 = 1 << 25;
const PRODUCT: i64 = X * Y;

fn expr(op: BinaryIntOp, dst: u16, a: u16, b: u16) -> I {
    I::BinaryI {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn frame(sequence: &[I]) -> Interpreter {
    let mut m = VbcModule::new("wide".into());
    m.add_constant(Constant::Int(-173));
    instantiate(program(m, sequence, TypeId::INT))
}

fn program(mut m: VbcModule, sequence: &[I], result: TypeId) -> VbcModule {
    let mut f = FunctionDescriptor::new(m.intern_string("evaluate"));
    f.id = ID;
    f.register_count = SLOTS;
    f.return_type = TypeRef::Concrete(result);
    f.bytecode_length = encode_instructions_with_fixup(sequence, &mut m.bytecode) as u32;
    m.add_function(f);
    m
}

fn instantiate(mut m: VbcModule) -> Interpreter {
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(ID, SLOTS, 0, Reg(0)).unwrap();
    s.registers.push_frame(SLOTS);
    validate_frame_parameter_convention(s).unwrap();
    s.config.count_instructions = false;
    s.global_instruction_count = 1;
    s.set_reg(Reg(0), Value::from_i64(X));
    s.set_reg(Reg(1), Value::from_i64(Y));
    vm
}

fn ordinary(s: &mut InterpreterState, steps: usize) {
    for i in 0..steps {
        let op = s.module.bytecode[s.pc() as usize];
        s.global_instruction_count += u64::from(i != 0);
        s.set_pc(s.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[usize::from(op)](s),
            Ok(DispatchResult::Continue)
        ));
    }
}

fn marker() -> u64 {
    Value::from_i64(i64::MAX).bits()
}

fn conversion(name: &str, number: f64) -> Interpreter {
    instantiate(conversion_program(Some(name), number))
}

fn conversion_program(name: Option<&str>, number: f64) -> VbcModule {
    use crate::instruction::{BinaryFloatOp, RegRange};
    let mut m = VbcModule::new("arithmetic".into());
    let cast = match name {
        Some(name) => I::CallM {
            dst: Reg(5),
            receiver: Reg(2),
            method_id: m.intern_string(name).0,
            args: RegRange::new(Reg(0), 0),
        },
        None => I::CvtIF { dst: Reg(5), src: Reg(2) },
    };
    m.add_constant(Constant::Float(number));
    program(
        m,
        &[
            expr(Mul, 2, 0, 1),
            expr(Add, 4, 2, 0),
            expr(Mod, 2, 4, 3),
            cast,
            I::LoadK {
                dst: Reg(6),
                const_id: 0,
            },
            I::BinaryF {
                op: BinaryFloatOp::Div,
                dst: Reg(4),
                a: Reg(5),
                b: Reg(6),
            },
            I::Mov {
                dst: Reg(7),
                src: Reg(4),
            },
            I::Ret { value: Reg(7) },
        ],
        TypeId::FLOAT,
    )
}

#[test]
fn declared_method_with_the_same_spelling_never_confirms_a_cast() {
    let mut m = conversion_program(Some("Int.to_float"), 42.);
    let mut body = FunctionDescriptor::new(m.intern_string("Int.to_float"));
    body.id = FunctionId(1);
    body.has_source_body = true;
    body.register_count = 2;
    body.return_type = TypeRef::Concrete(TypeId::FLOAT);
    body.params.push(crate::module::ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    body.bytecode_offset = m.bytecode.len() as u32;
    body.bytecode_length = encode_instructions_with_fixup(
        &[
            I::LoadK {
                dst: Reg(1),
                const_id: 0,
            },
            I::Ret { value: Reg(1) },
        ],
        &mut m.bytecode,
    ) as u32;
    m.add_function(body);
    let mut reference = instantiate(m.clone());
    let mut vm = instantiate(m);
    let image = vm.state.module.clone();
    // Production dispatch hands the region exactly the caller's bytecode.
    // The complete module also contains the separate declaration below it.
    let code = &image.bytecode[..image.functions[0].bytecode_length as usize];
    for _ in 0..3 {
        for (s, prepared) in [(&mut reference.state, false), (&mut vm.state, true)] {
            s.set_reg(Reg(3), Value::from_i64(137));
            s.set_pc(0);
            s.global_instruction_count = 1;
            if prepared {
                assert!(super::super::run(s, code, 0));
            } else {
                ordinary(s, 3);
            }
            assert_eq!(s.global_instruction_count, 3);
            assert_eq!(s.get_reg(Reg(4)).as_i64(), PRODUCT + X);
            ordinary(s, 1);
            assert_eq!(s.call_stack.depth(), 2);
            let frame = s.call_stack.pop_frame().unwrap();
            assert_eq!(frame.function, FunctionId(1));
            s.registers.pop_frame(frame.reg_base);
        }
    }
}

fn warm_conversion(vm: &mut Interpreter) -> u32 {
    let s = &mut vm.state;
    let image = s.module.clone();
    s.set_reg(Reg(3), Value::from_i64(211));
    assert!(super::super::run(s, &image.bytecode, 0));
    let pc = s.pc();
    assert_eq!(s.global_instruction_count, 3);
    assert_eq!(s.get_reg(Reg(4)).as_i64(), PRODUCT + X);
    assert_eq!(image.bytecode[pc as usize], super::Opcode::CallM as u8);
    ordinary(s, 1);
    s.set_pc(0);
    s.global_instruction_count = 1;
    pc
}

#[test]
fn conversion_uses_only_a_real_primitive_selection_and_forwards_rounded_floats() {
    for name in [Some("to_float"), Some("to_f64"), None] {
        for divisor in [-3.25, 0.0] {
            let mut fast = instantiate(conversion_program(name, divisor));
            let mut slow = instantiate(conversion_program(name, divisor));
            if name.is_some() {
                warm_conversion(&mut fast);
            }
            let image = fast.state.module.clone();
            // Direct region tests bypass the outer dispatcher's timer setup.
            // Match its armed state before checking a run across a poll.
            fast.state.dispatch_deadline = Some(
                std::time::Instant::now() + std::time::Duration::from_secs(30),
            );
            for start in 249..=256 {
                for s in [&mut fast.state, &mut slow.state] {
                    s.set_pc(0);
                    s.global_instruction_count = start;
                    s.set_reg(Reg(3), Value::from_i64(1007 + start as i64));
                }
                ordinary(&mut slow.state, 7);
                let before = marker();
                assert!(super::super::run(&mut fast.state, &image.bytecode, 0));
                assert_eq!(marker(), before + 1);
                assert_eq!(fast.state.global_instruction_count, start + 6);
                assert_eq!(fast.state.pc(), slow.state.pc());
                for i in 0..SLOTS {
                    assert_eq!(
                        fast.state.get_reg(Reg(i)).bits(),
                        slow.state.get_reg(Reg(i)).bits()
                    );
                    assert_eq!(
                        fast.state.registers.get_generation_epoch(i.into()),
                        slow.state.registers.get_generation_epoch(i.into())
                    );
                }
            }
        }
    }
}

#[test]
fn method_sidecars_unknown_operations_and_failed_float_inputs_keep_all_integer_outputs() {
    for (name, divisor, sidecar) in [
        ("count_ones", 2., false),
        ("to_float", f64::from_bits(0x7ff9_0000_0000_0000), false),
        ("to_float", 2., true),
    ] {
        let mut vm = conversion(name, divisor);
        let pc = warm_conversion(&mut vm);
        let s = &mut vm.state;
        let image = s.module.clone();
        if sidecar {
            s.pending_deref_receiver = Some(Value::from_i64(37));
        }
        let before = marker();
        assert!(super::super::run(s, &image.bytecode, 0));
        assert_eq!(marker(), before + 2);
        assert_eq!(s.pc(), pc);
        assert_eq!(s.get_reg(Reg(4)).as_i64(), PRODUCT + X);
        if sidecar {
            ordinary(s, 1);
            assert_eq!(s.get_reg(Reg(5)).try_as_f64(), Some(37.));
            assert!(s.pending_deref_receiver.is_none());
        }
    }
}

#[test]
fn a_warm_conversion_cannot_bypass_a_partial_budget_or_change_carrier() {
    let mut vm = conversion("to_float", 1.);
    let pc = warm_conversion(&mut vm);
    let s = &mut vm.state;
    let image = s.module.clone();
    for limit in 3..7 {
        s.set_pc(0);
        s.global_instruction_count = 1;
        s.config.max_instructions = limit;
        assert!(super::super::run(s, &image.bytecode, 0));
        assert_eq!(s.pc(), pc);
        assert_eq!(s.global_instruction_count, 3);
        assert_eq!(s.get_reg(Reg(4)).as_i64(), PRODUCT + X);
    }
    s.set_pc(0);
    s.global_instruction_count = 1;
    s.config.max_instructions = 0;
    s.set_reg(Reg(3), Value::from_i64(i64::MAX));
    assert!(super::super::run(s, &image.bytecode, 0));
    assert_eq!(s.pc(), pc);
    assert_eq!(s.get_reg(Reg(2)).as_i64(), PRODUCT + X);
}

#[test]
fn overwritten_versions_never_box_and_preserve_the_whole_frame() {
    let body = [
        I::Mov {
            dst: Reg(6),
            src: Reg(1),
        },
        expr(Mul, 2, 0, 6),
        I::LoadI {
            dst: Reg(3),
            value: 123,
        },
        expr(Sub, 4, 2, 3),
        I::LoadK {
            dst: Reg(3),
            const_id: 0,
        },
        expr(Mod, 2, 4, 3),
        expr(Add, 4, 2, 2),
        I::Mov {
            dst: Reg(7),
            src: Reg(4),
        },
        I::Ret { value: Reg(7) },
    ];
    let mut fast = frame(&body);
    let mut slow = frame(&body);
    let image = fast.state.module.clone();
    for y in [Y, -Y, 1 << 31, -(1 << 31), Y + 7] {
        for s in [&mut fast.state, &mut slow.state] {
            s.set_pc(0);
            s.global_instruction_count = 1;
            s.set_reg(Reg(1), Value::from_i64(y));
        }
        ordinary(&mut slow.state, 8);
        let before = marker();
        assert!(super::super::run(&mut fast.state, &image.bytecode, 0));
        assert_eq!(marker(), before + 1);
        assert_eq!(fast.state.pc(), slow.state.pc());
        assert_eq!(fast.state.global_instruction_count, 8);
        for i in 0..SLOTS {
            assert_eq!(
                fast.state.get_reg(Reg(i)).bits(),
                slow.state.get_reg(Reg(i)).bits()
            );
            assert_eq!(
                fast.state.registers.get_generation_epoch(i.into()),
                slow.state.registers.get_generation_epoch(i.into())
            );
        }
    }
}

#[test]
fn materialize_once_per_live_version_including_moved_scratch_slots() {
    let body = [
        expr(Mul, 2, 0, 1),
        expr(Add, 4, 2, 0),
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        expr(Add, 6, 2, 0),
        expr(Mod, 2, 4, 1),
        I::Ret { value: Reg(2) },
    ];
    let mut vm = frame(&body);
    let s = &mut vm.state;
    let image = s.module.clone();
    let before = marker();
    assert!(super::super::run(s, &image.bytecode, 0));
    assert_eq!(marker(), before + 3);
    assert_eq!(s.get_reg(Reg(4)).as_i64(), PRODUCT + X);
    assert_eq!(s.get_reg(Reg(4)).bits(), s.get_reg(Reg(5)).bits());
    assert_ne!(s.get_reg(Reg(6)).bits(), s.get_reg(Reg(5)).bits());
    assert_eq!(s.get_reg(Reg(6)).as_i64(), PRODUCT + X);
    assert_eq!(s.get_reg(Reg(2)).as_i64(), (PRODUCT + X) % Y);
}

#[test]
fn capacity_covers_the_dead_first_result_before_any_region_write() {
    use crate::value::{BoxedIntegerCapacityGuard, ValueTableUsage};

    let mut vm = frame(&[
        expr(Mul, 2, 0, 1),
        I::LoadI { dst: Reg(3), value: -PRODUCT },
        I::LoadI { dst: Reg(2), value: PRODUCT + 1 },
        I::Mov { dst: Reg(4), src: Reg(2) },
        I::Ret { value: Reg(4) },
    ]);
    let s = &mut vm.state;
    let image = s.module.clone();
    let count = || ValueTableUsage::current_thread().boxed_i64.entries as u64;
    let before = count();
    let outputs = |s: &InterpreterState| {
        [2u16, 3, 4].map(|r| {
            (s.get_reg(Reg(r)).bits(), s.registers.get_generation_epoch(r.into()))
        })
    };
    let initial = outputs(s);
    // Two boxes suffice for the survivors, but ordinary Mul and both
    // loads need three. Reject before publishing even the first survivor.
    for free in 0..3 {
        let _guard = BoxedIntegerCapacityGuard::with_max_entries(before + free, 0);
        assert!(super::run(s, &image.bytecode, 0, 0, 2, PRODUCT).is_none());
        assert_eq!(count(), before);
        assert_eq!(outputs(s), initial);
        assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
    }
    // A move costs a step without needing a fresh handle.
    let _guard = BoxedIntegerCapacityGuard::with_max_entries(before + 3, 0);
    assert!(super::run(s, &image.bytecode, 0, 0, 2, PRODUCT).is_some());
    assert_eq!(count(), before + 2);
    assert_eq!(s.get_reg(Reg(2)).as_i64(), PRODUCT + 1);
    assert_eq!(s.get_reg(Reg(3)).as_i64(), -PRODUCT);
    assert_eq!(s.get_reg(Reg(4)).bits(), s.get_reg(Reg(2)).bits());
    assert_eq!(s.global_instruction_count, 4);
}

#[test]
fn an_alias_of_the_first_result_outlives_its_original_register() {
    let mut vm = frame(&[
        expr(Mul, 2, 0, 1),
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        expr(Mod, 2, 3, 1),
        I::Ret { value: Reg(2) },
    ]);
    let s = &mut vm.state;
    let image = s.module.clone();
    let before = marker();
    assert!(super::run(s, &image.bytecode, 0, 0, 2, PRODUCT).is_none());
    assert_eq!(marker(), before + 1);
    assert_eq!(s.pc(), 0);
    ordinary(s, 3);
    assert_eq!(s.get_reg(Reg(3)).as_i64(), PRODUCT);
}

#[test]
fn dynamic_operands_budget_and_zero_divisor_replay_at_the_wire_pc() {
    for op in [Div, Mod] {
        let mut vm = frame(&[
            expr(Mul, 2, 0, 1),
            expr(op, 2, 2, 3),
            I::Ret { value: Reg(2) },
        ]);
        let s = &mut vm.state;
        let image = s.module.clone();
        let code = &image.bytecode;
        s.set_reg(Reg(3), Value::from_i64(-1));
        s.set_reg(Reg(1), Value::from_i64(1 << 31));
        let before = marker();
        assert!(super::super::run(s, code, 0));
        let expected = if op == Div { i64::MIN } else { 0 };
        assert_eq!(s.get_reg(Reg(2)).as_i64(), expected);
        assert_eq!(marker(), before + 1 + u64::from(op == Div));
        s.set_pc(0);
        s.global_instruction_count = 1;
        s.set_reg(Reg(1), Value::from_i64(Y));
        s.config.max_instructions = 1;
        assert!(super::run(s, code, 0, 0, 2, PRODUCT).is_none());
        s.config.max_instructions = 0;
        s.global_instruction_count = 255;
        assert!(s.config.timeout_ms > 0 && s.dispatch_deadline.is_none());
        assert!(super::run(s, code, 0, 0, 2, PRODUCT).is_none());
        assert_eq!((s.pc(), s.global_instruction_count), (0, 255));
        s.dispatch_deadline = Some(std::time::Instant::now());
        assert!(super::run(s, code, 0, 0, 2, PRODUCT).is_none());
        s.global_instruction_count = 1;
        s.dispatch_deadline = None;
        for input in [
            Value::from_f64(1.),
            Value::from_i128_raw_signed(7, true),
            Value::from_i64(0),
        ] {
            s.set_reg(Reg(3), input);
            let before = marker();
            assert!(super::run(s, code, 0, 0, 2, PRODUCT).is_none());
            assert_eq!(marker(), before + 1);
            assert_eq!(s.pc(), 0);
            assert_eq!(s.global_instruction_count, 1);
            assert_eq!(s.get_reg(Reg(2)).as_i64(), expected);
        }
        assert!(super::super::run(s, code, 0));
        assert_eq!(s.pc(), 4);
        assert_eq!(s.get_reg(Reg(2)).as_i64(), PRODUCT);
        s.set_pc(5);
        assert!(matches!(
            DISPATCH_TABLE[code[4] as usize](s),
            Err(InterpreterError::DivisionByZero)
        ));
    }
}

fn full_prefix() -> [I; 10] {
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    [
        mov(3, 1),
        mov(4, 3),
        mov(5, 4),
        mov(6, 5),
        mov(7, 6),
        mov(4, 7),
        mov(3, 4),
        expr(Mul, 2, 0, 3),
        expr(Mod, 2, 2, 3),
        I::Ret { value: Reg(2) },
    ]
}

#[test]
fn warmed_region_keeps_the_wide_result_when_a_full_prefix_reaches_the_poll() {
    use crate::interpreter::dispatch_table::dispatch_loop_table;
    use std::sync::{Arc, atomic::AtomicBool};

    // Starting at instruction 248, seven moves put the product at 255.
    // The poll at 256 precedes both the budget check and the Mod overwrite.
    let body = full_prefix();
    let mut fast = frame(&body);
    let mut slow = frame(&body);
    let image = fast.state.module.clone();
    let s = &mut fast.state;
    s.global_instruction_count = 248;
    s.config.max_instructions = 256;
    s.dispatch_deadline = Some(std::time::Instant::now() + std::time::Duration::from_secs(30));
    let before = marker();
    assert!(super::super::run(s, &image.bytecode, 0));
    assert_eq!(marker(), before + 1);
    assert_eq!(s.global_instruction_count, 256);
    assert_eq!(s.get_reg(Reg(2)).as_i64(), 0);
    // The public dispatcher opens a fresh transient scope on each entry.
    s.transient.leave(false);
    slow.state.transient.leave(false);
    slow.state.config.count_instructions = true;
    for (budget, cancel, expired) in [
        (255, false, false),
        (0, true, false),
        (255, true, false),
        (0, false, true),
    ] {
        for s in [&mut fast.state, &mut slow.state] {
            for slot in 2..SLOTS {
                s.set_reg(Reg(slot), Value::unit());
            }
            s.set_pc(0);
            s.global_instruction_count = 247;
            s.config.max_instructions = budget;
            s.config.cancel_flag = cancel.then(|| Arc::new(AtomicBool::new(true)));
            s.dispatch_deadline = expired.then(std::time::Instant::now);
            let expected = if cancel || expired { 0 } else { budget };
            let error = dispatch_loop_table(s).unwrap_err();
            assert!(matches!(
                error,
                InterpreterError::InstructionLimitExceeded { count: 256, limit } if limit == expected
            ));
            assert_eq!(s.pc(), 7 * 3 + 4);
            assert_eq!(s.global_instruction_count, 256);
            assert_eq!(s.get_reg(Reg(2)).as_i64(), PRODUCT);
        }
        for i in 0..SLOTS {
            let a = &fast.state;
            let b = &slow.state;
            assert_eq!(a.get_reg(Reg(i)).as_i64(), b.get_reg(Reg(i)).as_i64());
            assert_eq!(
                a.registers.get_generation_epoch(i.into()),
                b.registers.get_generation_epoch(i.into())
            );
        }
    }
}

#[test]
fn word_poll_integer_prefix() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    let mut vm = frame(&full_prefix());
    let s = &mut vm.state;
    let image = s.module.clone();
    let opening = s.heap.stats().clone();
    // Revisit the same cached plan with an armed poll and a short budget,
    // then prove that the full window is usable again.
    for (cancel, expired, budget) in [
        (None, false, 256),
        (Some(false), false, 256),
        (Some(true), false, 256),
        (None, true, 256),
        (None, false, 255),
        (None, false, 256),
    ] {
        let crossed = cancel.is_none() && !expired && budget == 256;
        s.global_instruction_count = 248;
        s.set_pc(0);
        s.config.max_instructions = budget;
        s.config.cancel_flag = cancel.map(|flag| Arc::new(AtomicBool::new(flag)));
        s.dispatch_deadline =
            Some(Instant::now() + Duration::from_secs(if expired { 0 } else { 60 }));
        let before = marker();
        assert!(super::super::run(s, &image.bytecode, 0));
        assert_eq!(s.heap.stats().total_allocs, opening.total_allocs);
        assert_eq!(s.heap.stats().total_frees, opening.total_frees);
        assert_eq!(s.get_reg(Reg(3)).as_i64(), Y);
        if crossed {
            assert_eq!(marker(), before + 1);
            assert_eq!((s.pc(), s.global_instruction_count), (29, 256));
            assert_eq!(s.get_reg(Reg(2)).as_i64(), 0);
        } else {
            // The prefix and Mul are paid, but the Mod overwrite is not.
            assert_eq!(marker(), before + 2);
            assert_eq!((s.pc(), s.global_instruction_count), (25, 255));
            assert_eq!(s.get_reg(Reg(2)).as_i64(), PRODUCT);
        }
    }
}

#[test]
fn word_poll_integer_float_suffix() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    let mut vm = conversion("to_float", 2.);
    warm_conversion(&mut vm);
    let s = &mut vm.state;
    let image = s.module.clone();
    s.dispatch_deadline = Some(Instant::now() + Duration::from_secs(60));
    s.config.max_instructions = 256;
    let opening = s.heap.stats().clone();
    for cancel in [None, Some(false), Some(true), None] {
        s.config.cancel_flag = cancel.map(|flag| Arc::new(AtomicBool::new(flag)));
        s.set_pc(0);
        s.global_instruction_count = 250;
        s.set_reg(Reg(7), Value::unit());
        let before = marker();
        assert!(super::super::run(s, &image.bytecode, 0));
        assert_eq!(s.heap.stats().total_allocs, opening.total_allocs);
        assert_eq!(s.heap.stats().total_frees, opening.total_frees);
        if cancel.is_some() {
            // Only the last floating-point move crosses the poll.
            // Replay from the paid Mul, before publishing any suffix slot.
            assert_eq!((s.pc(), s.global_instruction_count), (4, 250));
            assert_eq!(s.get_reg(Reg(2)).as_i64(), PRODUCT);
            assert!(s.get_reg(Reg(7)).is_unit());
            assert_eq!(marker(), before + 2);
        } else {
            assert_eq!(s.global_instruction_count, 256);
            assert_eq!(
                s.get_reg(Reg(7)).try_as_f64(),
                Some(((PRODUCT + X) % 211) as f64 / 2.)
            );
            assert_eq!(marker(), before + 1);
        }
    }
}
