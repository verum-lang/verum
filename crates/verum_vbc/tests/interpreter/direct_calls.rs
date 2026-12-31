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

fn marked_driver() -> InterpreterState {
    let mut s = driver(Reg(1), 1);
    let m = Arc::make_mut(&mut s.module);
    let marker = m.intern_string("sqrt_f64");
    let step = &mut m.functions[1];
    step.intrinsic_name = Some(marker);
    step.has_source_body = true;
    step.return_type = TypeRef::Concrete(TypeId::FLOAT);
    // Bind before warming so entry through the dispatcher keeps this cache.
    s.bind_image();
    s
}

#[test]
fn marked_source_body_caches_operands_and_keeps_live_arguments() {
    let mut s = marked_driver();
    let site = warm(&mut s);
    assert!(Sites::reads_only_arguments(&s, site.caller, 1));
    s.set_reg(Reg(1), Value::from_f64(49.));
    s.set_pc(0);
    // The selected source body is the identity. Invoking the marker would yield 7.
    assert_eq!(dispatch_loop_table(&mut s).unwrap().try_as_f64(), Some(49.));
    assert_eq!(s.direct_calls.lookup(site).unwrap().target, FunctionId(1));
}

#[test]
fn marked_stub_cannot_inherit_a_source_body_at_the_same_site() {
    let mut s = marked_driver();
    let site = warm(&mut s);
    // Keep the same nonempty bytecode as a generated placeholder.
    Arc::make_mut(&mut s.module).functions[1].has_source_body = false;
    for input in [9., 25.] {
        s.set_pc(1);
        s.set_reg(Reg(1), Value::from_f64(input));
        handle_call(&mut s).unwrap();
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(input.sqrt()));
        assert!(s.direct_calls.lookup(site).is_none());
        assert!(!Sites::reads_only_arguments(&s, site.caller, 1));
    }
}

#[test]
fn marked_wrapper_rechecks_the_operand_after_a_source_frame() {
    let mut s = marked_driver();
    let m = Arc::make_mut(&mut s.module);
    let name = m.intern_string("Heap.into_raw");
    m.functions[1].name = name;
    let site = Sites::current(&mut s).unwrap();
    handle_call(&mut s).unwrap();
    leave(&mut s);
    assert!(s.direct_calls.lookup(site).is_none());
    let cell = allocate_heap_cell(&mut s, Value::from_i64(17), None).unwrap();
    s.set_reg(Reg(1), cell);
    handle_call(&mut s).unwrap();
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.get_reg(Reg(0)).as_ptr::<u8>(), cell.as_ptr::<u8>());
    assert!(s.direct_calls.lookup(site).is_none());
}

#[test]
fn marked_source_requires_exact_arity_and_no_implicit_inputs() {
    #[track_caller]
    fn uncacheable(change: impl FnOnce(&mut FunctionDescriptor)) {
        let mut s = marked_driver();
        change(&mut Arc::make_mut(&mut s.module).functions[1]);
        let site = Sites::current(&mut s).unwrap();
        for _ in 0..2 {
            handle_call(&mut s).unwrap();
            assert_eq!(s.call_stack.current().unwrap().function, FunctionId(1));
            leave(&mut s);
            assert!(s.direct_calls.lookup(site).is_none());
        }
    }
    uncacheable(|f| f.params.push(ParamDescriptor::default()));
    uncacheable(|f| f.contexts.push(crate::types::ContextRef(0)));
    uncacheable(|f| f.closure_capture_count = Some(1));
    uncacheable(|f| f.is_generator = true);
    uncacheable(|f| f.is_const = true);
    uncacheable(|f| f.is_generic = true);
    uncacheable(|f| f.invocation_type_params = 1);
}

#[test]
fn repeated_operands_enter_fresh_unchecked_frames_and_transfer_live_ad_origins() {
    for (arg, target) in [(Reg(1), 1), (Reg(128), 129)] {
        let mut s = driver(arg, target);
        let site = Sites::current(&mut s).unwrap();
        let slot = s.registers.top() as u32;
        handle_call(&mut s).unwrap();
        // The generation belongs to the live physical slot. Snapshot the
        // first invocation before popping it, then observe each reuse.
        let physical = s.registers.physical_slot(slot);
        let generation = s.registers.get_generation(physical);
        let resume = leave(&mut s);
        assert!(!s.registers.is_live_slot(physical));
        let body = s.direct_calls.lookup(site).unwrap();
        assert_eq!(body.resume, resume);
        assert_eq!(body.args.start, arg);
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
            assert_eq!(dst, physical);
            assert_eq!(
                s.registers.get_generation(dst),
                generation + 2 * (step as u32 + 1)
            );
            assert_eq!(s.grad_reg_nodes.get(&dst).copied(), track.then_some(origin));
            s.set_reg(Reg(1), Value::from_f64(88.));
            assert_eq!(leave(&mut s), body.resume);
            assert!(!s.registers.is_live_slot(physical));
        }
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

mod generic {
    use super::super::super::calls::handle_call_generic;
    use super::*;
    use crate::types::{TypeParamDescriptor, TypeParamId};

    fn machine() -> InterpreterState {
        machine_with([TypeRef::Generic(TypeParamId(3)), TypeRef::Generic(TypeParamId(7))])
    }

    fn machine_with<const N: usize>(type_args: [TypeRef; N]) -> InterpreterState {
        let mut m = VbcModule::new("generic".into());
        let mut caller = FunctionDescriptor::new(m.intern_string("caller"));
        caller.id = FunctionId(0);
        caller.register_count = 2;
        for id in [7, 3] {
            caller.type_params.push(TypeParamDescriptor {
                id: TypeParamId(id),
                ..Default::default()
            });
        }
        encode_instruction(
            &Instruction::CallG {
                dst: Reg(0),
                func_id: 1,
                args: RegRange::new(Reg(1), 1),
                type_args: type_args.into(),
            },
            &mut m.bytecode,
        );
        encode_instruction(&Instruction::RetV, &mut m.bytecode);
        caller.bytecode_length = m.bytecode.len() as u32;
        m.add_function(caller);
        let mut callee = FunctionDescriptor::new(m.intern_string("callee"));
        callee.id = FunctionId(1);
        callee.register_count = 2;
        callee.bytecode_offset = m.bytecode.len() as u32;
        encode_instruction(&Instruction::RetV, &mut m.bytecode);
        callee.bytecode_length = m.bytecode.len() as u32 - callee.bytecode_offset;
        m.add_function(callee);
        let mut state = InterpreterState::new(Arc::new(m));
        state
            .call_stack
            .push_frame(FunctionId(0), 2, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(2);
        state.set_pc(1);
        state
    }

    fn bind(s: &mut InterpreterState, args: [TypeRef; 2]) {
        s.call_stack.clear_current_generic_witnesses();
        s.call_stack.set_generic_witnesses(Box::new(args));
    }

    #[test]
    fn closed_generic_call_caches_operands_without_installing_a_table() {
        let mut s = machine_with([]);
        for explicit_empty in [false, true] {
            if explicit_empty {
                s.call_stack.set_generic_witnesses(Box::new([]));
            }
            let key = GenericSite::current(&mut s).unwrap();
            assert!(key.lookup(&s.direct_calls).is_none());
            for n in [25., 47.] {
                s.set_reg(Reg(1), Value::from_f64(n));
                s.pending_call_witness = Some([TypeRef::Concrete(TypeId::INT)].into());
                // Enable recording only on the hit. The cached operands must
                // still follow the live transfer path for this invocation.
                s.grad_recording = n == 47.;
                let origin = (TensorId(5), n.to_bits());
                if s.grad_recording {
                    let src = s.registers.physical_slot(1);
                    s.grad_reg_nodes.insert(src, origin);
                }
                handle_call_generic(&mut s).unwrap();
                assert!(s.pending_call_witness.is_none());
                assert!(s.call_stack.current_generic_witnesses().is_none());
                assert!(!s.call_stack.current().unwrap().parameter_convention_checked);
                assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(n));
                if s.grad_recording {
                    let dst = s.registers.physical_slot(s.reg_base());
                    assert_eq!(s.grad_reg_nodes.get(&dst), Some(&origin));
                }
                let (body, table) = key.lookup(&s.direct_calls).unwrap();
                assert!(table.is_none());
                assert_eq!(body.target, FunctionId(1));
                assert_eq!(leave(&mut s), body.resume);
                assert_eq!(s.call_stack.current_generic_witnesses().is_some(), explicit_empty);
            }
        }
        s.reset();
        assert!(s.direct_calls.generics.is_empty());
    }

    #[test]
    fn closed_generic_call_checks_envelope_and_live_wrapper_after_image_replacement() {
        let mut s = machine_with([]);
        let key = GenericSite::current(&mut s).unwrap();
        handle_call_generic(&mut s).unwrap();
        let resume = leave(&mut s);
        let frame = s.call_stack.current_mut().unwrap();
        let end = frame.operand_end;
        frame.operand_end = resume - 1;
        assert!(matches!(
            handle_call_generic(&mut s),
            Err(InterpreterError::InvalidBytecode { pc: 4, .. })
        ));
        assert_eq!(s.call_stack.depth(), 1);
        s.call_stack.current_mut().unwrap().operand_end = end;
        s.set_pc(1);
        assert!(key.lookup(&s.direct_calls).is_some());
        let m = Arc::make_mut(&mut s.module);
        let name = m.intern_string("Heap.into_raw");
        m.functions[1].name = name;
        // An ordinary operand falls through to the body. This is not evidence
        // that a subsequent heap cell may skip the wrapper.
        s.set_reg(Reg(1), Value::from_f64(11.));
        handle_call_generic(&mut s).unwrap();
        leave(&mut s);
        assert!(key.lookup(&s.direct_calls).is_none());
        let cell = allocate_heap_cell(&mut s, Value::from_i64(19), None).unwrap();
        s.set_reg(Reg(1), cell);
        handle_call_generic(&mut s).unwrap();
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(0)).as_ptr::<u8>(), cell.as_ptr::<u8>());
        assert!(key.lookup(&s.direct_calls).is_none());
    }

    #[test]
    fn empty_arguments_do_not_authorize_open_callees_or_bypass_stack_limits() {
        let mut s = machine_with([]);
        let key = GenericSite::current(&mut s).unwrap();
        Arc::make_mut(&mut s.module).functions[1].is_generic = true;
        handle_call_generic(&mut s).unwrap();
        leave(&mut s);
        assert!(key.lookup(&s.direct_calls).is_none());
        Arc::make_mut(&mut s.module).functions[1].is_generic = false;
        handle_call_generic(&mut s).unwrap();
        let resume = leave(&mut s);
        assert!(key.lookup(&s.direct_calls).is_some());
        s.call_stack = CallStack::with_max_depth(1);
        s.call_stack.push_frame(FunctionId(0), 2, 0, Reg(0)).unwrap();
        s.set_pc(1);
        assert!(matches!(
            handle_call_generic(&mut s),
            Err(InterpreterError::StackOverflow { depth: 1, .. })
        ));
        assert_eq!(s.pc(), resume);
        assert_eq!(s.registers.top(), 2);
    }

    #[test]
    fn nested_generic_call_only_forwards_the_current_closed_identity() {
        use crate::interpreter::WitnessTable;

        let mut s = machine_with([TypeRef::Generic(TypeParamId(7))]);
        Arc::make_mut(&mut s.module).functions[0].type_params.truncate(1);
        s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        s.registers.prepare_entry();
        for (element, verified, observing, share) in [
            (TypeId::INT, 0, false, false),
            (TypeId::INT, 1, false, true),
            (TypeId::BOOL, 1, true, false),
            (TypeId::BOOL, 1, false, true),
        ] {
            let table: Arc<[TypeRef]> = [TypeRef::instantiated(
                TypeId::LIST, [TypeRef::Concrete(element)],
            )].into();
            s.transient.admit(&s.module, verified);
            s.grad_recording = observing;
            s.call_stack.clear_current_generic_witnesses();
            s.call_stack.attach_witnesses(WitnessTable::Shared(table.clone()));
            assert!(GenericSite::current(&mut s).is_none());
            handle_call_generic(&mut s).unwrap();
            let active = s.call_stack.current_generic_witnesses().unwrap();
            assert_eq!(active, table.as_ref());
            assert_eq!(std::ptr::eq(active, table.as_ref()), share);
            leave(&mut s);
            let parent = s.call_stack.current_generic_witnesses().unwrap();
            assert!(std::ptr::eq(parent, table.as_ref()));
        }

        // An array extent cannot be a type, even a concrete one. The
        // substituter must reject this before the child frame is pushed.
        let invalid = TypeRef::instantiated(
            TypeId::ARRAY, [TypeRef::Concrete(TypeId::INT), TypeRef::Concrete(TypeId::BOOL)],
        );
        s.call_stack.clear_current_generic_witnesses();
        s.call_stack.attach_witnesses(WitnessTable::Shared([invalid].into()));
        assert!(matches!(handle_call_generic(&mut s), Err(InterpreterError::InvalidBytecode { .. })));
        assert_eq!(s.call_stack.depth(), 1);
    }

    #[test]
    fn warm_frame_preserves_binder_order_and_reads_live_inputs() {
        let mut s = machine();
        let a = TypeRef::Concrete(TypeId::INT);
        let b = TypeRef::Concrete(TypeId::BOOL);
        for (i, values) in [
            [a.clone(), b.clone()],
            [b.clone(), a.clone()],
            [
                a.clone(),
                TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: vec![b.clone()],
                },
            ],
        ]
        .into_iter()
        .enumerate()
        {
            bind(&mut s, values.clone());
            let mut previous = None;
            for n in [25., 47.] {
                s.set_reg(Reg(1), Value::from_f64(n));
                let key = GenericSite::current(&mut s);
                assert_eq!(key.is_some(), i < 2);
                handle_call_generic(&mut s).unwrap();
                assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(n));
                assert!(!s.call_stack.current().unwrap().parameter_convention_checked);
                let active = s.call_stack.current_generic_witnesses().unwrap();
                assert_eq!(active, [values[1].clone(), values[0].clone()]);
                if let Some(key) = key {
                    let (_, plan) = key.lookup(&s.direct_calls).unwrap();
                    let plan = plan.expect("nonempty type arguments need a shared table");
                    assert!(std::ptr::eq(active, plan.as_ref()));
                    if let Some(old) = previous {
                        assert!(Arc::ptr_eq(&plan, &old));
                    }
                    previous = Some(plan);
                }
                leave(&mut s);
                assert_eq!(s.call_stack.current_generic_witnesses().unwrap(), values);
            }
        }
    }

    #[test]
    fn a_warm_site_cannot_bypass_bounds_errors_or_a_changed_image() {
        let prepare = || {
            let mut s = machine();
            bind(
                &mut s,
                [
                    TypeRef::Concrete(TypeId::INT),
                    TypeRef::Concrete(TypeId::BOOL),
                ],
            );
            s
        };
        let mut hot = prepare();
        handle_call_generic(&mut hot).unwrap();
        let resume = leave(&mut hot);
        for limit in 1..resume {
            let fail = |s: &mut InterpreterState| {
                s.set_pc(1);
                s.call_stack.current_mut().unwrap().operand_end = limit;
                let err = handle_call_generic(s).unwrap_err();
                assert_eq!(s.call_stack.depth(), 1);
                (err.to_string(), s.pc())
            };
            assert_eq!(fail(&mut hot), fail(&mut prepare()));
        }
        let mut hot = prepare();
        handle_call_generic(&mut hot).unwrap();
        leave(&mut hot);
        Arc::make_mut(&mut hot.module).bytecode[2] = 5;
        assert!(matches!(
            handle_call_generic(&mut hot),
            Err(InterpreterError::FunctionNotFound(FunctionId(5)))
        ));
        assert_eq!(hot.call_stack.depth(), 1);
        assert_eq!(hot.pc(), resume);
        assert!(hot.direct_calls.generics.is_empty());
    }

    #[test]
    fn reset_discards_interrupted_caller_callee_and_pending_method_arguments() {
        let mut s = machine();
        bind(
            &mut s,
            [
                TypeRef::Concrete(TypeId::INT),
                TypeRef::Concrete(TypeId::BOOL),
            ],
        );
        handle_call_generic(&mut s).unwrap();
        let old = Arc::downgrade(
            s.direct_calls
                .generics
                .iter()
                .flatten()
                .next()
                .unwrap()
                .witnesses.as_ref().expect("nonempty witnesses"),
        );
        s.pending_call_witness = Some([TypeRef::Concrete(TypeId::INT)].into());
        s.pending_deref_receiver = Some(Value::from_f64(9.));
        s.reset();
        assert!(s.pending_call_witness.is_none());
        assert!(s.pending_deref_receiver.is_none());
        assert!(old.upgrade().is_none());
        for depth in 1..=2 {
            s.call_stack
                .push_frame(FunctionId(0), 2, 0, Reg(0))
                .unwrap();
            assert_eq!(s.call_stack.depth(), depth);
            assert!(s.call_stack.current_generic_witnesses().is_none());
        }
        s.call_stack.pop_frame().unwrap();
        assert!(s.call_stack.current_generic_witnesses().is_none());
    }

    #[test]
    fn a_warm_plan_cannot_supply_missing_or_invalid_caller_evidence() {
        let mut s = machine();
        bind(
            &mut s,
            [
                TypeRef::Concrete(TypeId::INT),
                TypeRef::Concrete(TypeId::BOOL),
            ],
        );
        handle_call_generic(&mut s).unwrap();
        leave(&mut s);
        s.call_stack.clear_current_generic_witnesses();
        handle_call_generic(&mut s).unwrap();
        let unresolved = s.call_stack.current_generic_witnesses().unwrap();
        assert_eq!(
            unresolved,
            [
                TypeRef::Generic(TypeParamId(3)),
                TypeRef::Generic(TypeParamId(7))
            ]
        );
        leave(&mut s);
        bind(
            &mut s,
            [
                TypeRef::Concrete(TypeId::INT),
                TypeRef::RecordFieldProjection {
                    owner: TypeId(2048),
                    ordinal: 0,
                },
            ],
        );
        assert!(matches!(
            handle_call_generic(&mut s),
            Err(InterpreterError::InvalidBytecode { .. })
        ));
        assert_eq!(s.call_stack.depth(), 1);
    }
}
