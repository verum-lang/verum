//! Exercise the ordinary Call handler at one exact operand PC, including
//! transitions back to the complete resolver.
use super::super::calls::handle_call;
use super::super::wrapper_runtime::allocate_heap_cell;
use super::*;
use crate::bytecode::encode_instruction;
use crate::interpreter::{CallStack, InterpreterError, autodiff::TensorId, dispatch_loop_table};
use crate::module::{FunctionDescriptor, ParamDescriptor};
use crate::types::{TypeId, TypeRef};
use crate::{Instruction, Value};

fn image(arg: Reg, target: u32) -> VbcModule {
    let mut m = VbcModule::new("ordinary".into());
    let mut caller = FunctionDescriptor::new(m.intern_string("caller"));
    caller.id = FunctionId(0);
    caller.register_count = arg.0 + 1;
    encode_instruction(
        &Instruction::Call {
            dst: Reg(0),
            func_id: target,
            args: RegRange::new(arg, 1),
        },
        &mut m.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    caller.bytecode_length = m.bytecode.len() as u32;
    m.add_function(caller);
    while m.functions.len() < target as usize {
        let mut padding = FunctionDescriptor::new(m.intern_string("unused"));
        padding.id = FunctionId(m.functions.len() as u32);
        m.add_function(padding);
    }
    let mut step = FunctionDescriptor::new(m.intern_string("step"));
    step.id = FunctionId(target);
    step.register_count = 2;
    step.params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        ..Default::default()
    });
    step.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    step.bytecode_length = m.bytecode.len() as u32 - step.bytecode_offset;
    m.add_function(step);
    m
}

fn driver(arg: Reg, target: u32) -> InterpreterState {
    let mut s = InterpreterState::new(Arc::new(image(arg, target)));
    s.call_stack
        .push_frame(FunctionId(0), arg.0 + 1, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(arg.0 + 1);
    s.set_reg(arg, Value::from_f64(12.));
    s.set_pc(1); // dispatcher consumed the opcode
    s
}

fn leave(s: &mut InterpreterState) -> u32 {
    let frame = s.call_stack.pop_frame().unwrap();
    s.registers.pop_frame(frame.reg_base);
    assert_eq!(s.pc(), frame.return_pc);
    s.set_pc(1);
    frame.return_pc
}

fn warm(s: &mut InterpreterState) -> Site {
    let site = Sites::current(s).unwrap();
    handle_call(s).unwrap();
    let resume = leave(s);
    assert_eq!(s.direct_calls.lookup(site).unwrap().resume, resume);
    site
}

#[test]
fn repeated_operands_enter_fresh_unchecked_frames_and_transfer_live_ad_origins() {
    for (arg, target) in [(Reg(1), 1), (Reg(128), 129)] {
        let mut s = driver(arg, target);
        let site = warm(&mut s);
        let body = s.direct_calls.lookup(site).unwrap();
        assert_eq!(body.args.start, arg);
        let slot = s.registers.top() as u32;
        let generation = s.registers.get_generation(slot);
        s.grad_recording = true;
        for (step, track) in [true, false].into_iter().enumerate() {
            let n = (30 + step) as f64;
            let origin = (TensorId(5), n.to_bits());
            let src = s.registers.physical_slot(arg.0.into());
            s.set_reg(arg, Value::from_f64(n));
            if track {
                s.grad_reg_nodes.insert(src, origin);
            } else {
                s.grad_reg_nodes.remove(&src);
            }
            handle_call(&mut s).unwrap();
            let frame = s.call_stack.current().unwrap();
            assert_eq!(frame.function, FunctionId(target));
            assert!(!frame.parameter_convention_checked);
            assert_eq!(frame.reg_base, slot);
            assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(n));
            assert!(s.get_reg(Reg(1)).is_unit());
            let dst = s.registers.physical_slot(slot);
            assert_eq!(s.grad_reg_nodes.get(&dst).copied(), track.then_some(origin));
            s.set_reg(Reg(1), Value::from_f64(88.));
            assert_eq!(leave(&mut s), body.resume);
        }
        assert_eq!(s.registers.get_generation(slot), generation + 4);
    }
}

#[test]
fn shorter_envelopes_refuse_at_the_same_operand_even_after_a_wide_hit() {
    let mut hot = driver(Reg(128), 129);
    let site = warm(&mut hot);
    let resume = hot.direct_calls.lookup(site).unwrap().resume;
    handle_call(&mut hot).unwrap();
    assert_eq!(leave(&mut hot), 7);
    assert_eq!(resume, 7);
    for limit in 1..resume {
        let mut cold = driver(Reg(128), 129);
        // dst at 1, two-byte target at 2, RegRange at 4 (including its count).
        let expected = match limit {
            1 => 1,
            2..=3 => 2,
            _ => 4,
        };
        let fail = |s: &mut InterpreterState| {
            s.set_pc(1);
            s.call_stack.current_mut().unwrap().operand_end = limit;
            let err = handle_call(s).unwrap_err();
            assert!(matches!(
                &err,
                InterpreterError::InvalidBytecode { pc, .. } if *pc == expected as usize
            ));
            assert_eq!(s.pc(), expected);
            assert_eq!(s.call_stack.depth(), 1);
            err.to_string()
        };
        assert_eq!(fail(&mut hot), fail(&mut cold));
        assert_eq!(hot.direct_calls.lookup(site).unwrap().resume, resume);
    }
}

#[test]
fn same_width_target_mutation_cannot_reuse_a_warm_plan_or_consume_arguments() {
    let mut s = driver(Reg(1), 1);
    let m = Arc::make_mut(&mut s.module);
    // A nonminimal five-byte encoding of 1 keeps every subsequent PC fixed
    // when the high bit of the target changes across images.
    m.bytecode.splice(2..3, [0x81, 0x80, 0x80, 0x80, 0x00]);
    m.functions[0].bytecode_length += 4;
    m.functions[1].bytecode_offset += 4;
    let site = warm(&mut s);
    handle_call(&mut s).unwrap();
    assert_eq!(s.call_stack.current().unwrap().function, FunctionId(1));
    assert_eq!(leave(&mut s), 9);

    Arc::make_mut(&mut s.module).bytecode[6] = 0x10; // 2^32 + 1
    // Repeat at identical bounds, then hide the entire argument suffix.
    for limit in [site.limit, site.limit, 7] {
        s.set_pc(1);
        s.call_stack.current_mut().unwrap().operand_end = limit;
        let err = handle_call(&mut s).unwrap_err();
        assert!(matches!(
            &err,
            InterpreterError::InvalidBytecode { pc: 2, message }
                if message.contains("call target exceeds its wire bound")
        ));
        assert_eq!(s.pc(), 2);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.registers.top(), 2);
        assert!(s.direct_calls.bodies.is_empty());
    }
}

#[test]
fn replacing_the_image_discards_plain_body_and_intercept_verdict_together() {
    let mut s = driver(Reg(1), 1);
    let site = warm(&mut s);
    let m = Arc::make_mut(&mut s.module);
    let name = m.intern_string("Heap.into_raw");
    m.functions[1].name = name;
    // The same spelling can use a source representation or a real Heap.
    handle_call(&mut s).unwrap();
    leave(&mut s);
    assert!(s.direct_calls.lookup(site).is_none());
    let cell = allocate_heap_cell(&mut s, Value::from_i64(19), None).unwrap();
    s.set_reg(Reg(1), cell);
    handle_call(&mut s).unwrap();
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.get_reg(Reg(0)).as_ptr::<u8>(), cell.as_ptr::<u8>());
    assert!(s.direct_calls.lookup(site).is_none());
    s.module = Arc::new(image(Reg(1), 2));
    s.set_pc(1);
    handle_call(&mut s).unwrap();
    assert_eq!(s.call_stack.current().unwrap().function, FunctionId(2));
    leave(&mut s);
    assert_eq!(s.direct_calls.lookup(site).unwrap().target, FunctionId(2));
    s.reset();
    assert!(s.direct_calls.slots.is_empty());
    assert!(s.intercept_verdicts.is_empty());
}

#[test]
fn a_typed_call_before_the_first_direct_call_cannot_transfer_image_authority() {
    let mut s = driver(Reg(1), 1);
    let m = Arc::make_mut(&mut s.module);
    let float = TypeRef::Concrete(TypeId::FLOAT);
    m.functions[1].semantic_params = Some(List::from_iter([Some(float.clone())]));
    m.functions[1].semantic_return = Some(float.clone());
    m.functions[1].return_type = float.clone();
    let mut typed = FunctionDescriptor::new(m.intern_string("typed"));
    typed.id = FunctionId(2);
    typed.register_count = 2;
    typed.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(
        &Instruction::CallClosureTyped {
            dst: Reg(0),
            closure: Reg(0),
            args: RegRange::new(Reg(1), 1),
            type_ref: TypeRef::Function {
                is_async: false,
                params: vec![float.clone()],
                return_type: Box::new(float),
                contexts: Default::default(),
            },
        },
        &mut m.bytecode,
    );
    typed.bytecode_length = m.bytecode.len() as u32 - typed.bytecode_offset;
    m.add_function(typed);
    let activate = |s: &mut InterpreterState| {
        s.call_stack.current_mut().unwrap().function = FunctionId(2);
        s.set_pc(1);
        s.set_reg(Reg(0), Value::from_function(FunctionId(1)));
        super::super::extended::handle_extended(s)
    };
    activate(&mut s).unwrap();
    leave(&mut s);
    assert!(s.typed_call.is_some());
    assert!(s.intercept_verdicts.is_empty());
    s.call_stack.current_mut().unwrap().function = FunctionId(0);
    let site = warm(&mut s);
    let m = Arc::make_mut(&mut s.module);
    let name = m.intern_string("Heap.into_raw");
    m.functions[1].name = name;
    m.functions[1].semantic_return = Some(TypeRef::Concrete(TypeId::BOOL));
    assert!(
        activate(&mut s)
            .unwrap_err()
            .to_string()
            .contains("does not match")
    );
    assert!(s.typed_call.is_none());
    s.call_stack.current_mut().unwrap().function = FunctionId(0);
    s.set_pc(1);
    let cell = allocate_heap_cell(&mut s, Value::from_i64(31), None).unwrap();
    s.set_reg(Reg(1), cell);
    handle_call(&mut s).unwrap();
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.get_reg(Reg(0)).as_ptr::<u8>(), cell.as_ptr::<u8>());
    assert!(s.direct_calls.lookup(site).is_none());
}

#[test]
fn collisions_and_changed_callers_cannot_reuse_a_foreign_target() {
    let mut s = driver(Reg(1), 1);
    let m = Arc::make_mut(&mut s.module);
    let mut second = m.functions[0].clone();
    second.id = FunctionId(2);
    second.name = m.intern_string("another");
    second.bytecode_offset = m.bytecode.len() as u32;
    encode_instruction(
        &Instruction::Call {
            dst: Reg(1),
            func_id: 1,
            args: RegRange::new(Reg(0), 1),
        },
        &mut m.bytecode,
    );
    second.bytecode_length = m.bytecode.len() as u32 - second.bytecode_offset;
    m.add_function(second);
    let first = warm(&mut s);
    let body = s.direct_calls.lookup(first).unwrap();
    // Deliberately shift inside the same group; indexing alone must not hit.
    let shifted = Site {
        pc: first.pc + 1,
        ..first
    };
    assert_eq!(
        shifted.pc as usize / MIN_CALL_BYTES,
        first.pc as usize / MIN_CALL_BYTES
    );
    assert!(s.direct_calls.lookup(shifted).is_none());
    s.direct_calls.remember(
        &s.module,
        shifted,
        Body {
            target: FunctionId(77),
            ..body
        },
    );
    assert!(s.direct_calls.lookup(shifted).is_none());
    assert_eq!(s.direct_calls.lookup(first).unwrap().target, FunctionId(1));
    s.call_stack.current_mut().unwrap().function = FunctionId(2);
    let other = Sites::current(&mut s).unwrap();
    assert_eq!(first.pc, other.pc);
    assert!(s.direct_calls.lookup(other).is_none());
    handle_call(&mut s).unwrap();
    assert_eq!(s.call_stack.current().unwrap().return_reg, Reg(1));
    assert_eq!(s.direct_calls.lookup(other).unwrap().dst, Reg(1));
    assert_eq!(s.direct_calls.lookup(first).unwrap().dst, Reg(0));
    assert_eq!(s.direct_calls.bodies.len(), 2);
}

#[test]
fn reached_calls_are_dense_and_exhaustion_only_prevents_admission() {
    let mut s = driver(Reg(1), 1);
    let m = Arc::make_mut(&mut s.module);
    let first_byte = m.bytecode.len() as u32;
    for _ in 0..=MAX_BODIES {
        encode_instruction(
            &Instruction::Call {
                dst: Reg(0),
                func_id: 1,
                args: RegRange::new(Reg(1), 1),
            },
            &mut m.bytecode,
        );
    }
    m.functions[0].bytecode_offset = first_byte;
    m.functions[0].bytecode_length = m.bytecode.len() as u32 - first_byte;
    let first = Sites::current(&mut s).unwrap();
    let mut pc = 1;
    for i in 0..=MAX_BODIES {
        s.set_pc(pc);
        let site = Sites::current(&mut s).unwrap();
        handle_call(&mut s).unwrap();
        assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(12.));
        pc = leave(&mut s) + 1;
        assert_eq!(s.direct_calls.lookup(site).is_some(), i < MAX_BODIES);
    }
    assert_eq!(s.direct_calls.bodies.len(), MAX_BODIES);
    assert_eq!(s.direct_calls.lookup(first).unwrap().target, FunctionId(1));
    // A very long caller must not allocate a partial index or lose execution.
    let m = Arc::make_mut(&mut s.module);
    let size = MAX_WORDS * MIN_CALL_BYTES;
    m.bytecode.resize(first_byte as usize + size, 0);
    m.functions[0].bytecode_length = size as u32;
    handle_call(&mut s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(12.));
    assert!(s.direct_calls.slots.is_empty());
    assert!(s.direct_calls.bodies.is_empty());
}

#[test]
fn recursive_entry_reuses_only_operands_and_keeps_each_caller_window() {
    let mut s = driver(Reg(1), 1);
    let m = Arc::make_mut(&mut s.module);
    m.functions[0].params = m.functions[1].params.clone();
    let start = m.bytecode.len() as u32;
    encode_instruction(
        &Instruction::Call {
            dst: Reg(0),
            func_id: 0,
            args: RegRange::new(Reg(1), 1),
        },
        &mut m.bytecode,
    );
    m.functions[0].bytecode_offset = start;
    m.functions[0].bytecode_length = m.bytecode.len() as u32 - start;
    for n in 1..=40 {
        s.set_pc(1);
        s.set_reg(Reg(1), Value::from_f64(n as f64));
        handle_call(&mut s).unwrap();
        assert_eq!(s.reg_base(), n * 2);
        assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(n as f64));
        assert!(s.get_reg(Reg(1)).is_unit());
    }
    assert_eq!(s.direct_calls.bodies.len(), 1);
    for n in (1..=40).rev() {
        leave(&mut s);
        assert_eq!(s.get_reg(Reg(1)).try_as_f64(), Some(n as f64));
    }
}

#[test]
fn stack_and_instruction_limits_still_intercept_a_cached_call() {
    for prepared in [false, true] {
        let mut s = driver(Reg(1), 1);
        if prepared {
            warm(&mut s);
        }
        let site = Sites::current(&mut s).unwrap();
        s.call_stack = CallStack::with_max_depth(1);
        s.call_stack
            .push_frame(FunctionId(0), 2, 0, Reg(0))
            .unwrap();
        s.set_pc(1);
        assert!(matches!(
            handle_call(&mut s),
            Err(InterpreterError::StackOverflow { depth: 1, .. })
        ));
        assert_eq!(s.pc(), 5);
        assert_eq!(s.registers.top(), 2);
        assert_eq!(s.direct_calls.lookup(site).is_some(), prepared);
    }
    let mut s = driver(Reg(1), 1);
    warm(&mut s);
    s.set_pc(0);
    s.config.max_instructions = 1;
    assert!(matches!(
        dispatch_loop_table(&mut s),
        Err(InterpreterError::InstructionLimitExceeded { count: 2, limit: 1 })
    ));
    let frame = s.call_stack.current().unwrap();
    assert_eq!(frame.function, FunctionId(1));
    assert_eq!(frame.pc, 0);
}
