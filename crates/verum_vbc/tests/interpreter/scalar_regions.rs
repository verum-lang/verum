//! The reference arm steps individual unbatched handlers. These checks also
//! require the optimized arm to commit, so an always-decline plan fails.
use super::super::run;
use super::{
    FunctionId, I, InterpreterState, List, Opcode, Reg, TypeId, TypeRef, Value,
};
use crate::{
    FunctionDescriptor, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, RegRange},
    interpreter::{
        CallStack, Interpreter, InterpreterConfig, InterpreterError, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, POLL_MASK, validate_frame_parameter_convention},
    },
    module::ParamDescriptor,
    serialize::serialize_module,
    value::MAX_SMALL_INT,
};
use std::{
    sync::{Arc, atomic::AtomicBool},
    time::{Duration, Instant},
};

const ROOT: FunctionId = FunctionId(0);
const WIDTH: u16 = 7;

fn retire(src: u16) -> I {
    I::DropTyped {
        src: Reg(src),
        type_ref: TypeRef::Concrete(TypeId::INT),
    }
}

fn binary(op: BinaryIntOp, dst: u16, a: u16, b: u16) -> I {
    I::BinaryI {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn diamond(invert: bool) -> List<I> {
    List::from(vec![
        I::LoadI {
            dst: Reg(2),
            value: 7,
        },
        I::CmpI {
            op: CompareOp::Gt,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(2),
        },
        retire(2),
        if invert {
            I::JmpIf {
                cond: Reg(3),
                offset: 4,
            }
        } else {
            I::JmpNot {
                cond: Reg(3),
                offset: 4,
            }
        },
        I::LoadI {
            dst: Reg(3),
            value: 3,
        },
        binary(BinaryIntOp::Sub, 1, 0, 3),
        I::Jmp { offset: 3 },
        I::LoadI {
            dst: Reg(2),
            value: 5,
        },
        binary(BinaryIntOp::Add, 1, 0, 2),
    ])
}

fn append(module: &mut VbcModule, name: &str, slots: u16, ops: &[I]) {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(module.functions.len() as u32);
    f.params.push(ParamDescriptor {
        name: module.intern_string("arg"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.register_count = slots;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_offset = module.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    module.add_function(f);
}

fn make(inline: bool, invert: bool, final_op: BinaryIntOp) -> Interpreter {
    let mut m = VbcModule::new("scope".into());
    let mut root = List::new();
    for _ in 0..2 {
        if inline {
            root.extend(diamond(invert));
        } else {
            root.push(I::Call {
                dst: Reg(1),
                func_id: 1,
                args: RegRange::new(Reg(0), 1),
            });
        }
        root.push(I::Mov {
            dst: Reg(0),
            src: Reg(1),
        });
    }
    root.push(if matches!(final_op, BinaryIntOp::Mod) {
        // The second result now occupies both slots. Compute zero
        // from their difference after completing both callees.
        binary(BinaryIntOp::Sub, 4, 0, 1)
    } else {
        I::LoadI {
            dst: Reg(4),
            value: 2,
        }
    });
    root.push(binary(final_op, 0, 0, 4));
    root.push(retire(4));
    root.push(I::Ret { value: Reg(0) });
    append(&mut m, "compose", WIDTH, &root);
    if !inline {
        let mut callee = diamond(invert);
        callee.push(I::Ret { value: Reg(1) });
        append(&mut m, "adjust", 4, &callee);
    }
    m.header.function_table_count = m.functions.len() as u32;
    let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    vm.state.config.count_instructions = false;
    vm
}

fn enter(vm: &mut Interpreter, x: i64) -> &mut InterpreterState {
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(ROOT, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    s.set_reg(Reg(0), Value::from_i64(x));
    s.set_reg(Reg(6), Value::from_i64(41));
    validate_frame_parameter_convention(s).unwrap();
    s.global_instruction_count = 1;
    s
}

fn ready(vm: &mut Interpreter, x: i64) -> &mut InterpreterState {
    vm.execute_function_with_args(ROOT, &[Value::from_i64(10)])
        .unwrap();
    enter(vm, x)
}

fn step_to_return(state: &mut InterpreterState) -> u64 {
    for n in 0..128 {
        let frame = state.call_stack.current().unwrap();
        if !frame.parameter_convention_checked {
            validate_frame_parameter_convention(state).unwrap();
        }
        let frame = state.call_stack.current().unwrap();
        let f = state.module.get_function(frame.function).unwrap();
        let opcode = state.module.bytecode[(f.bytecode_offset + frame.pc) as usize];
        if frame.function == ROOT && opcode == Opcode::Ret as u8 {
            return n;
        }
        state.set_pc(frame.pc + 1);
        DISPATCH_TABLE[opcode as usize](state).unwrap();
    }
    panic!("missing return");
}

fn compare_slots(a: &mut InterpreterState, b: &mut InterpreterState) {
    assert_eq!(a.pc(), b.pc());
    assert_eq!(a.registers.top(), b.registers.top());
    assert_eq!(a.call_stack.depth(), b.call_stack.depth());
    for i in 0..WIDTH + 4 {
        assert_eq!(
            a.registers.get(0, Reg(i)).bits(),
            b.registers.get(0, Reg(i)).bits(),
            "slot {i}"
        );
    }
    // Reacquire the scratch storage before querying its generation.
    for state in [&mut *a, &mut *b] {
        state.registers.push_frame(4);
    }
    for i in 0..u32::from(WIDTH + 4) {
        assert_eq!(
            a.registers.get_generation_epoch(i),
            b.registers.get_generation_epoch(i),
            "generation {i}"
        );
    }
}

#[test]
fn both_diamond_edges_join_across_overwrites_and_exact_call_returns() {
    for inline in [true, false] {
        for invert in [true, false] {
            for x in [-9, 3, 7, 8, 16] {
                let mut fast = make(inline, invert, BinaryIntOp::Mul);
                let mut slow = make(inline, invert, BinaryIntOp::Mul);
                let a = ready(&mut fast, x);
                let b = ready(&mut slow, x);
                for state in [&mut *a, &mut *b] {
                    state.context_stack.provide(1, Value::unit(), 1);
                    state.context_stack.provide(2, Value::unit(), 2);
                }
                let steps = step_to_return(b);
                a.config.max_instructions = steps;
                assert!(run(a, ROOT));
                assert_eq!(a.global_instruction_count, steps);
                let plan = &a.transient.leaves.regions.plans[0];
                assert_eq!(plan.calls.len(), if inline { 0 } else { 2 });
                assert_eq!(plan.nodes.len(), 3);
                assert!(!plan.merges.is_empty());
                assert!(a.context_stack.get(1).is_some());
                assert_eq!(a.context_stack.get(2).is_some(), inline);
                compare_slots(a, b);
            }
        }
    }
}

#[test]
fn every_short_budget_replays_at_the_same_live_instruction() {
    let mut oracle = make(false, false, BinaryIntOp::Mul);
    let steps = step_to_return(ready(&mut oracle, 7));
    for limit in 1..steps {
        let mut fast = make(false, false, BinaryIntOp::Mul);
        let mut slow = make(false, false, BinaryIntOp::Mul);
        for vm in [&mut fast, &mut slow] {
            vm.execute_function_with_args(ROOT, &[Value::from_i64(10)])
                .unwrap();
            vm.state.global_instruction_count = 0;
            vm.state.config.max_instructions = limit;
        }
        slow.state.config.count_instructions = true;
        for vm in [&mut fast, &mut slow] {
            assert!(
                matches!(vm.execute_function_with_args(ROOT, &[Value::from_i64(7)]),
                Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit+1)
            );
        }
        let a = &mut fast.state;
        let b = &mut slow.state;
        assert_eq!(a.transient.leaves.regions.plans.len(), 1);
        assert_eq!(
            a.call_stack.current().unwrap().function,
            b.call_stack.current().unwrap().function
        );
        compare_slots(a, b);
    }
}

#[test]
fn decline_is_atomic_for_stack_poll_deadline_overflow_or_changed_site() {
    let mut vm = make(false, false, BinaryIntOp::Mul);
    let state = ready(&mut vm, 3);
    state.global_instruction_count = POLL_MASK - 4;
    let mut oracle = make(false, false, BinaryIntOp::Mul);
    let reference = ready(&mut oracle, 3);
    // The first instruction was paid before preview. Even one missing
    // step must leave the live caller and both virtual windows untouched.
    let end = state.global_instruction_count + step_to_return(reference) - 1;
    assert!(end > POLL_MASK);
    state.dispatch_deadline = Some(Instant::now() + Duration::from_secs(90));
    let opening = state.heap.stats().clone();
    state.config.max_instructions = end - 1;
    assert!(!run(state, ROOT));
    assert_eq!(state.pc(), 0);
    assert_eq!(state.global_instruction_count, POLL_MASK - 4);
    assert!(state.get_reg(Reg(1)).is_unit());
    state.config.max_instructions = 0;
    state.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
    assert!(!run(state, ROOT));
    state.config.cancel_flag = None;
    state.dispatch_deadline = Some(Instant::now());
    assert!(!run(state, ROOT));
    state.dispatch_deadline = Some(Instant::now() + Duration::from_secs(90));
    state.set_reg(Reg(0), Value::from_i64(MAX_SMALL_INT));
    assert!(!run(state, ROOT));
    state.set_reg(Reg(0), Value::from_i64(3));
    let saved = state.intercept_verdicts[1];
    state.intercept_verdicts[1] = 0;
    assert!(!run(state, ROOT));
    state.intercept_verdicts[1] = saved;
    let mut shallow = CallStack::with_max_depth(1);
    shallow.push_frame(ROOT, WIDTH, 0, Reg(0)).unwrap();
    core::mem::swap(&mut state.call_stack, &mut shallow);
    validate_frame_parameter_convention(state).unwrap();
    assert!(!run(state, ROOT));
    core::mem::swap(&mut state.call_stack, &mut shallow);
    assert_eq!(state.pc(), 0);
    assert_eq!(state.global_instruction_count, POLL_MASK - 4);
    assert!(state.get_reg(Reg(1)).is_unit());
    state.config.max_instructions = end;
    assert!(run(state, ROOT));
    assert_eq!(state.global_instruction_count, end);
    assert_eq!(state.heap.stats().total_allocs, opening.total_allocs);
    assert_eq!(state.heap.stats().total_frees, opening.total_frees);
    compare_slots(state, reference);
}

#[test]
fn virtual_calls_preserve_the_callers_handler_and_decline_a_deeper_one() {
    use crate::interpreter::state::ExceptionHandler;

    let mut fast = make(false, false, BinaryIntOp::Mul);
    let mut slow = make(false, false, BinaryIntOp::Mul);
    let a = ready(&mut fast, 3);
    let b = ready(&mut slow, 3);
    let handler = ExceptionHandler {
        stack_depth: a.call_stack.depth(),
        reg_base: a.reg_base() as usize,
        func_id: ROOT,
        handler_pc: 0,
        grad_guard_watermark: 0,
        hessian_watermark: None,
    };
    for state in [&mut *a, &mut *b] {
        state.exception_handlers.push(handler.clone());
    }
    // A real child return cuts handlers at its own depth. The scalar region
    // must decline before touching this extra entry or any virtual frame.
    a.exception_handlers.push(ExceptionHandler {
        stack_depth: handler.stack_depth + 1,
        reg_base: a.registers.top(),
        func_id: FunctionId(1),
        ..handler.clone()
    });
    assert!(!run(a, ROOT));
    assert_eq!(a.exception_handlers.len(), 2);
    assert_eq!(a.exception_handlers.pop().unwrap().func_id, FunctionId(1));
    assert_eq!((a.pc(), a.global_instruction_count), (0, 1));
    assert_eq!(a.registers.top(), b.registers.top());
    // Scratch generations are only observable after reacquiring their slots
    // in compare_slots below. Here the caller alone is live.
    for i in 0..WIDTH {
        assert_eq!(a.get_reg(Reg(i)).bits(), b.get_reg(Reg(i)).bits());
        assert_eq!(
            a.registers.get_generation_epoch(u32::from(i)),
            b.registers.get_generation_epoch(u32::from(i))
        );
    }

    let steps = step_to_return(b);
    assert!(run(a, ROOT));
    assert_eq!(a.global_instruction_count, steps);
    for state in [&mut *a, &mut *b] {
        assert_eq!(state.exception_handlers.len(), 1);
        let remaining = state.exception_handlers.peek().unwrap();
        assert_eq!(remaining.stack_depth, handler.stack_depth);
        assert_eq!(remaining.func_id, handler.func_id);
        assert_eq!(remaining.reg_base, handler.reg_base);
        assert_eq!(remaining.handler_pc, handler.handler_pc);
    }
    compare_slots(a, b);
}

#[test]
fn verified_owner_and_instruction_envelope_are_mandatory() {
    let mut vm = make(false, true, BinaryIntOp::Mul);
    let state = ready(&mut vm, 4);
    state.call_stack.current_mut().unwrap().operand_end = 1;
    assert!(!run(state, ROOT));
    state.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    state.set_pc(1);
    assert!(!run(state, ROOT));
    state.set_pc(0);
    state.grad_recording = true;
    assert!(!run(state, ROOT));
    state.grad_recording = false;
    state.config.count_instructions = true;
    assert!(!run(state, ROOT));
    state.config.count_instructions = false;
    assert!(run(state, ROOT));
    state.set_pc(0);
    Arc::make_mut(&mut state.module).bytecode.clear();
    assert!(!run(state, ROOT));
}

#[test]
fn faults_after_a_direct_call_are_replayed_once_from_entry() {
    let mut fast = make(false, false, BinaryIntOp::Mod);
    let mut slow = make(false, false, BinaryIntOp::Mod);
    // Both entries fault. The first warms the exact direct sites and
    // state is reconstructed for a fresh invocation of the same image.
    for vm in [&mut fast, &mut slow] {
        assert!(matches!(
            vm.execute_function_with_args(ROOT, &[Value::from_i64(7)]),
            Err(InterpreterError::DivisionByZero)
        ));
        let f = vm.state.call_stack.pop_frame().unwrap();
        vm.state.registers.pop_frame(f.reg_base);
    }
    slow.state.config.count_instructions = true;
    for vm in [&mut fast, &mut slow] {
        assert!(matches!(
            vm.execute_function_with_args(ROOT, &[Value::from_i64(7)]),
            Err(InterpreterError::DivisionByZero)
        ));
    }
    assert_eq!(fast.state.transient.leaves.regions.plans.len(), 1);
    assert_eq!(
        fast.state.global_instruction_count,
        slow.state.global_instruction_count
    );
    compare_slots(&mut fast.state, &mut slow.state);
}

#[test]
fn stopped_edges_unmovable_merges_and_truncated_bodies_are_rejected() {
    let candidate = |ops: &[I]| {
        let mut m = VbcModule::new("guards".into());
        append(&mut m, "branch", WIDTH, ops);
        m.header.function_table_count = 1;
        InterpreterState::new(Arc::new(m))
    };
    let mut ops = diamond(false);
    ops.push(I::Ret { value: Reg(1) });
    let mut state = candidate(&ops);
    assert!(super::build(&state, ROOT).is_some());
    let len = state.module.bytecode.len();
    for n in 0..len {
        Arc::make_mut(&mut state.module).functions[0].bytecode_length = n as u32;
        assert!(super::build(&state, ROOT).is_none());
    }
    for change in [
        I::Jmp { offset: -2 },
        I::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::TryEnd,
        I::Mov {
            dst: Reg(1),
            src: Reg(WIDTH),
        },
    ] {
        let mut altered = ops.clone();
        altered[7] = change;
        assert!(super::build(&candidate(&altered), ROOT).is_none());
    }
    // Only one successor writes r5. A residual r5 may be kept in place
    // on the untouched edge but cannot serve as an input to a new write.
    ops[7] = I::LoadI {
        dst: Reg(5),
        value: 5,
    };
    ops[8] = binary(BinaryIntOp::Add, 1, 0, 5);
    assert!(super::build(&candidate(&ops), ROOT).is_some());
    ops.insert(
        9,
        I::Mov {
            dst: Reg(6),
            src: Reg(5),
        },
    );
    assert!(super::build(&candidate(&ops), ROOT).is_none());
}
