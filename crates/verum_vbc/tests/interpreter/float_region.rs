//! Compare a prepared block against individual table handlers on an admitted
//! image. Check every slot, including scratch slots and their generations.
use super::{FunctionId, InterpreterState, Reg, TypeId, TypeRef, Value, prepare, run};
use crate::{
    FunctionDescriptor, Instruction as I, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::BinaryFloatOp,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    serialize::serialize_module,
};
use verum_common::List;

const SLOTS: u16 = 8;
const ID: FunctionId = FunctionId(0);
const STEPS: u64 = 11;

fn expr(op: BinaryFloatOp, dst: u16, a: u16, b: u16) -> I {
    I::BinaryF {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn body() -> List<I> {
    use BinaryFloatOp::*;
    vec![
        expr(Mul, 3, 0, 1),
        expr(Sub, 4, 3, 2),
        expr(Add, 3, 4, 1),
        expr(Mul, 3, 3, 1),
        I::Mov {
            dst: Reg(5),
            src: Reg(3),
        },
        expr(Div, 3, 0, 1),
        expr(Add, 0, 3, 5),
        expr(Sub, 1, 0, 2),
        I::DropTyped {
            src: Reg(3),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::Jmp { offset: 2 },
        I::LoadI {
            dst: Reg(0),
            value: 77,
        },
        I::Ret { value: Reg(0) },
    ]
    .into()
}

fn frame(sequence: &[I]) -> Interpreter {
    let mut m = VbcModule::new("arithmetic".into());
    let mut f = FunctionDescriptor::new(m.intern_string("step"));
    f.id = ID;
    f.register_count = SLOTS;
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    encode_instructions_with_fixup(sequence, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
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
    reset(s, [2., 3., 4.]);
    vm
}

fn reset(s: &mut InterpreterState, args: [f64; 3]) {
    s.set_pc(0);
    s.global_instruction_count = 1;
    for (slot, n) in args.into_iter().enumerate() {
        s.set_reg(Reg(slot as u16), Value::from_f64(n));
    }
}

fn snapshot(s: &InterpreterState) -> (u32, u64, List<(u64, (u32, u16))>) {
    (
        s.pc(),
        s.global_instruction_count,
        (0..SLOTS)
            .map(|r| {
                (
                    s.get_reg(Reg(r)).to_bits(),
                    s.registers.get_generation_epoch(u32::from(r)),
                )
            })
            .collect(),
    )
}

fn ordinary(s: &mut InterpreterState, steps: u64) {
    for i in 0..steps {
        let op = s.module.bytecode[s.pc() as usize];
        if i > 0 {
            s.global_instruction_count += 1;
        }
        s.set_pc(s.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[usize::from(op)](s),
            Ok(DispatchResult::Continue)
        ));
    }
}

fn refused(s: &mut InterpreterState) {
    let image = s.module.clone();
    let before = snapshot(s);
    assert!(!run(s, &image.bytecode, 0, 0));
    assert_eq!(snapshot(s), before);
}

#[test]
fn warm_register_versions_preserve_rounding_aliases_retirements_and_jump() {
    let mut vm = frame(&body());
    let mut oracle = frame(&body());
    let s = &mut vm.state;
    let image = s.module.clone();
    let dx = 1. / 134_217_728.;
    for (i, args) in [
        [1. + dx, 1. - dx, 1.],
        [-0., 2., 0.],
        [f64::from_bits(1), 0.5, -1.],
    ]
    .into_iter()
    .enumerate()
    {
        reset(s, args);
        reset(&mut oracle.state, args);
        ordinary(&mut oracle.state, STEPS);
        let generation = s.registers.get_generation(3);
        assert!(super::super::run(s, &image.bytecode, 0));
        assert_eq!(snapshot(s), snapshot(&oracle.state));
        assert_eq!(s.global_instruction_count, STEPS);
        assert_eq!(s.registers.get_generation(3), generation + 1);
        assert_eq!(s.pc() as usize + 2, image.bytecode.len());
        if i == 0 {
            // A multiply-add contraction would give -2^-54 instead.
            assert_eq!(s.get_reg(Reg(4)).to_bits(), 0.0_f64.to_bits());
        }
    }
}

#[test]
fn exact_fuel_and_poll_include_an_already_executed_prefix() {
    let mut sequence = body();
    sequence.insert(
        0,
        I::Mov {
            dst: Reg(7),
            src: Reg(0),
        },
    );
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    let image = s.module.clone();
    let code = &image.bytecode;
    let mut oracle = frame(&sequence);
    s.config.max_instructions = 255;
    s.global_instruction_count = 255 - STEPS;
    oracle.state.global_instruction_count = s.global_instruction_count;
    ordinary(&mut oracle.state, STEPS + 1);
    assert!(super::super::run(s, code, 0));
    assert_eq!(snapshot(s), snapshot(&oracle.state));
    assert_eq!(s.global_instruction_count, 255);
    for (limit, count) in [(256, 256 - STEPS), (254, 255 - STEPS)] {
        reset(s, [2., 3., 4.]);
        s.config.max_instructions = limit;
        s.global_instruction_count = count;
        ordinary(s, 1);
        let before = snapshot(s);
        assert!(!run(s, code, 3, 1));
        assert_eq!(snapshot(s), before);
    }
}

#[test]
fn a_hit_rechecks_operand_tags_recording_image_and_limits_before_writing() {
    let mut vm = frame(&body());
    let s = &mut vm.state;
    let image = s.module.clone();
    assert!(run(s, &image.bytecode, 0, 0));
    for value in [
        Value::from_i64(4),
        Value::projected_slot(1).unwrap(),
        Value::from_f64(f64::from_bits(0x7ff8_0000_0000_002a)),
        Value::cbgr_regref(0, s.registers.get_generation(0), false),
    ] {
        reset(s, [1., 2., 3.]);
        s.set_reg(Reg(2), value);
        refused(s);
    }
    // The first op produces NaN, re-read by the second.
    reset(s, [f64::INFINITY, 0., 1.]);
    refused(s);
    reset(s, [1., 2., 3.]);
    s.grad_recording = true;
    refused(s);
    s.grad_recording = false;
    s.config.count_instructions = true;
    refused(s);
    s.config.count_instructions = false;
    s.config.typed_copy_limits.max_work = 0;
    refused(s);
    s.config.typed_copy_limits.max_work = 1;
    s.call_stack.current_mut().unwrap().operand_end = 9;
    refused(s);
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    let copy = image.bytecode.clone();
    assert!(!run(s, &copy, 0, 0));
    s.module = frame(&body()).state.module.clone();
    refused(s);
    s.module = image.clone();
    assert!(run(s, &image.bytecode, 0, 0));
}

#[test]
fn a_middle_entry_observes_current_values_and_a_dynamic_fault_resumes_precisely() {
    let mut vm = frame(&body());
    let s = &mut vm.state;
    let image = s.module.clone();
    assert!(run(s, &image.bytecode, 0, 0));
    reset(s, [2., 3., 4.]);
    s.set_pc(8);
    s.set_reg(Reg(4), Value::from_f64(-1.));
    assert!(run(s, &image.bytecode, 8, 0));
    assert_eq!(s.get_reg(Reg(5)).as_f64(), 6.);
    assert_eq!(s.global_instruction_count, STEPS - 2);
    reset(s, [2., 3., 4.]);
    s.set_reg(Reg(2), Value::projected_slot(1).unwrap());
    assert!(super::super::run(s, &image.bytecode, 0));
    assert_eq!((s.pc(), s.global_instruction_count), (4, 1));
    assert_eq!(s.get_reg(Reg(3)).as_f64(), 6.);
}

#[test]
fn malformed_or_unproved_operations_cannot_extend_a_short_prefix() {
    let mut bytes = Default::default();
    encode_instructions_with_fixup(&body(), &mut bytes);
    for end in 0..16 {
        assert!(prepare(&bytes[..end], 0, SLOTS).is_none());
    }
    assert!(prepare(&bytes, 0, 4).is_none());
    bytes[12 + 1] = 128;
    assert!(prepare(&bytes, 0, SLOTS).is_none());
    let mut code = body();
    code[3] = I::Mov {
        dst: Reg(3),
        src: Reg(0),
    };
    bytes.clear();
    encode_instructions_with_fixup(&code, &mut bytes);
    assert!(prepare(&bytes, 0, SLOTS).is_none());
}

#[test]
fn linked_inputs_recheck_fresh_and_forwarded_versions_after_rebasing() {
    let mut vm = frame(&body());
    let mut oracle = frame(&body());
    let s = &mut vm.state;
    // Two destinations share one forwarded value. The third input is
    // fresh. Seven arithmetic results fill the remaining lanes up to 63.
    let mut outputs = [(Reg(0), 55), (Reg(1), 55)];
    let edge =
        super::Continuation::link::<64>(&s.module.bytecode, 0, SLOTS, &mut outputs, 56).unwrap();
    assert_eq!(edge.plan.operands, (1_u64 << 55) | (1_u64 << 56));
    let mut values = [Value::unit(); 64];
    let base = s.reg_base();
    for x in [2.5, -3.0] {
        reset(s, [0., 0., 1.25]);
        reset(&mut oracle.state, [x, x, 1.25]);
        values[55] = Value::from_f64(x);
        edge.evaluate(&s.registers, base, &mut values, 0).unwrap();
        let pc = edge.publish(&mut s.registers, base, &values, &outputs);
        s.set_pc(pc);
        s.global_instruction_count = edge.steps();
        ordinary(&mut oracle.state, STEPS);
        assert_eq!(snapshot(s), snapshot(&oracle.state));
        for bad in [
            Value::from_i64(5),
            Value::projected_slot(1).unwrap(),
            Value::from_f64(f64::NAN),
        ] {
            for forwarded in [true, false] {
                values[55] = if forwarded { bad } else { Value::from_f64(x) };
                s.set_reg(Reg(2), if forwarded { Value::from_f64(x) } else { bad });
                let prefix = values[55].bits();
                let before = snapshot(s);
                assert!(edge.evaluate(&s.registers, base, &mut values, 0).is_none());
                assert_eq!(values[55].bits(), prefix);
                assert_eq!(snapshot(s), before);
            }
        }
    }
}

#[test]
fn moved_float_versions_keep_signed_zero_and_guard_only_arithmetic_nan_uses() {
    use BinaryFloatOp::*;
    for reuse in [false, true] {
        let seq = [
            expr(Mul, 3, 0, 1),
            I::Mov {
                dst: Reg(4),
                src: Reg(3),
            },
            expr(Sub, 3, 2, 2),
            expr(Div, 6, 1, if reuse { 4 } else { 2 }),
            expr(Mul, 7, 6, 2),
            I::Ret { value: Reg(4) },
        ];
        let mut vm = frame(&seq);
        let mut oracle = frame(&seq);
        let s = &mut vm.state;
        let image = s.module.clone();
        // A signalling NaN is a direct input. Its quieted result can be
        // boxed. The old r3 survives through r4 even after the overwrite.
        for x in [0.0, -0.0, f64::from_bits(0x7ff0_0000_0000_002a)] {
            reset(s, [x, 1., 2.]);
            reset(&mut oracle.state, [x, 1., 2.]);
            ordinary(&mut oracle.state, 5);
            let moved = oracle.state.get_reg(Reg(4));
            if reuse && moved.is_nan_float() {
                refused(s);
                ordinary(s, 5);
            } else {
                assert!(run(s, &image.bytecode, 0, 0));
            }
            assert_eq!(snapshot(s), snapshot(&oracle.state));
            if !x.is_nan() {
                assert_eq!(moved.bits(), x.to_bits());
                if reuse {
                    assert_eq!(s.get_reg(Reg(7)).bits(), (1.0 / x).to_bits());
                }
            }
        }
    }
}

#[test]
fn floating_region_checks_the_live_poll_before_retiring_slots() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};
    let mut vm = frame(&body());
    let s = &mut vm.state;
    let image = s.module.clone();
    let live = Instant::now() + Duration::from_secs(60);
    for offset in 1..STEPS {
        reset(s, [2., 3., 4.]);
        s.global_instruction_count = 256 - offset;
        s.dispatch_deadline = Some(Instant::now());
        refused(s);
        s.dispatch_deadline = Some(live);
        s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
        refused(s);
        s.config.cancel_flag = None;
        let mut oracle = frame(&body());
        oracle.state.global_instruction_count = s.global_instruction_count;
        ordinary(&mut oracle.state, STEPS);
        let before = s.registers.get_generation(2);
        assert!(run(s, &image.bytecode, 0, 0));
        assert_eq!(s.pc(), oracle.state.pc());
        assert_eq!(s.global_instruction_count, 256 - offset + STEPS - 1);
        assert_eq!(s.registers.get_generation(2), before + 1);
        for reg in 0..SLOTS {
            assert_eq!(
                s.get_reg(Reg(reg)).bits(),
                oracle.state.get_reg(Reg(reg)).bits()
            );
        }
    }
}

#[test]
fn word_poll_floating_retire() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    let mut vm = frame(&body());
    let mut oracle = frame(&body());
    let s = &mut vm.state;
    let image = s.module.clone();
    let objects = s.heap.object_count();
    let opening = s.heap.stats().clone();
    s.global_instruction_count = 257 - STEPS;
    oracle.state.global_instruction_count = s.global_instruction_count;
    s.dispatch_deadline = Some(Instant::now());
    refused(s);
    s.dispatch_deadline = Some(Instant::now() + Duration::from_secs(60));
    s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
    refused(s);
    s.config.cancel_flag = None;
    s.config.max_instructions = 255;
    refused(s);
    s.config.max_instructions = 256;
    ordinary(&mut oracle.state, STEPS);
    assert!(run(s, &image.bytecode, 0, 0));
    assert_eq!(snapshot(s), snapshot(&oracle.state));
    assert_eq!(s.heap.object_count(), objects);
    // A warmed plan still owes both DropTyped operations. Neither slot
    // may be retired speculatively on a rejected entry.
    reset(s, [7., 8., 9.]);
    reset(&mut oracle.state, [7., 8., 9.]);
    s.global_instruction_count = 257 - STEPS;
    oracle.state.global_instruction_count = s.global_instruction_count;
    let work = s.config.typed_copy_limits.max_work;
    s.config.typed_copy_limits.max_work = 0;
    refused(s);
    s.config.typed_copy_limits.max_work = work;
    s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    refused(s);
    s.config.cancel_flag = None;
    ordinary(&mut oracle.state, STEPS);
    assert!(run(s, &image.bytecode, 0, 0));
    assert_eq!(snapshot(s), snapshot(&oracle.state));
    assert_eq!(s.global_instruction_count, 256);
    assert_eq!(s.heap.stats().total_allocs, opening.total_allocs);
    assert_eq!(s.heap.stats().total_frees, opening.total_frees);
}

fn unary_program() -> List<I> {
    use crate::instruction::UnaryFloatOp::{Abs, Sqrt};
    let mut code = body();
    code[0] = I::UnaryF {
        op: Abs,
        dst: Reg(3),
        src: Reg(0),
    };
    code[1] = I::UnaryF {
        op: Sqrt,
        dst: Reg(4),
        src: Reg(3),
    };
    code
}

#[test]
fn unary_versions_match_table_and_forwarded_lanes_after_overwrite() {
    let seq = unary_program();
    let mut oracle = frame(&seq);
    let mut vm = frame(&seq);
    let mut linked = frame(&seq);
    let mut outputs = [(Reg(0), 54)];
    let image = vm.state.module.clone();
    let code = &image.bytecode;
    let edge = super::Continuation::link::<64>(code, 0, SLOTS, &mut outputs, 55).unwrap();
    assert_eq!(edge.plan.operands, 7_u64 << 54);
    for x in [-4., -0., -81.] {
        let args = [x, 2., 3.];
        reset(&mut oracle.state, args);
        ordinary(&mut oracle.state, STEPS);
        reset(&mut vm.state, args);
        assert!(super::super::run(&mut vm.state, code, 0));
        assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
        let s = &mut linked.state;
        reset(s, [81., 2., 3.]);
        let mut values = [Value::unit(); 64];
        values[54] = Value::from_f64(x);
        let base = s.reg_base();
        edge.evaluate(&s.registers, base, &mut values, 0).unwrap();
        let pc = edge.publish(&mut s.registers, base, &values, &outputs);
        s.set_pc(pc);
        s.global_instruction_count = edge.steps();
        assert_eq!(snapshot(s), snapshot(&oracle.state));
    }
    // The two-register encoding omits the extended operation byte.
    let mut short = code.clone();
    short[0] = super::Opcode::AbsF as u8;
    short.remove(1);
    assert!(super::candidate(&short, 0));
    let plan = prepare(&short, 0, SLOTS).unwrap();
    assert_eq!(u64::from(plan.steps), STEPS);
    assert_eq!(plan.resume, vm.state.pc() - 1);
    let mut bad = code.clone();
    bad[1] = u8::MAX;
    assert!(prepare(&bad, 0, SLOTS).is_none());
}

#[test]
fn unary_unpublished_versions_preserve_ad_and_reject_boxed_reuse() {
    let mut seq = unary_program();
    let mut vm = frame(&seq);
    let s = &mut vm.state;
    reset(s, [-4., 2., 3.]);
    s.config.trace_enabled = true;
    refused(s);
    s.config.trace_enabled = false;
    s.grad_recording = true;
    refused(s);
    s.grad_recording = false;
    s.set_reg(
        Reg(0),
        Value::cbgr_regref(1, s.registers.get_generation(1), false),
    );
    refused(s);
    seq[0] = I::UnaryF {
        op: crate::instruction::UnaryFloatOp::Sqrt,
        dst: Reg(3),
        src: Reg(0),
    };
    let mut bad = frame(&seq);
    reset(&mut bad.state, [-4., 2., 3.]);
    refused(&mut bad.state);
}
