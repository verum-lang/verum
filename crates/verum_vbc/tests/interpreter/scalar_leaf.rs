use super::{FunctionId, Reg, TypeId, TypeRef, Value, prepare, run};
use crate::{
    FunctionDescriptor, Instruction as I, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage, dispatch_loop_table,
        dispatch_table::{DISPATCH_TABLE, validate_frame_parameter_convention},
    },
    module::ParamDescriptor,
    serialize::serialize_module,
};
use verum_common::List;

fn body() -> List<I> {
    List::from(vec![
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(1),
            a: Reg(2),
            b: Reg(2),
        },
        I::Mov {
            dst: Reg(0),
            src: Reg(1),
        },
        I::Ret { value: Reg(0) },
    ])
}

#[test]
fn verified_leaf_commits_all_slots_and_resumes_at_ordinary_return() {
    let mut m = VbcModule::new("project".into());
    let id = FunctionId(0);
    let mut f = FunctionDescriptor::new(m.intern_string("square"));
    f.id = id;
    f.register_count = 3;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    encode_instructions_with_fixup(&body(), &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let state = &mut vm.state;
    assert!(!state.transient.enter(0, &state.module));
    state.call_stack.push_frame(id, 3, 0, Reg(0)).unwrap();
    state.registers.push_frame(3);
    state.global_instruction_count = 1;
    state.config.count_instructions = false;
    assert!(!run(state, id));
    validate_frame_parameter_convention(state).unwrap();
    // A zero-argument host entry has no register store yet. It enters the
    // ordinary path until the register file confirms flat access.
    assert!(!run(state, id));
    state.set_reg(Reg(1), Value::unit());
    assert!(crate::interpreter::transient::verified_entry(state, id));
    let key = state
        .transient
        .leaves
        .lookup(&state.module, id)
        .expect("checked pure scalar body");
    let plan = &state.transient.leaves.plans[key];
    assert_eq!(plan.slots, 3);
    assert_eq!(plan.inputs, 0);
    assert_eq!(plan.fallthrough.steps, 5);
    assert_eq!(state.call_stack.current().unwrap().operand_end, u32::MAX);
    let before = state.registers.get_generation(1);
    state.config.max_instructions = 4;
    assert!(!run(state, id));
    assert_eq!(state.pc(), 0);
    assert_eq!(state.registers.get_generation(1), before);
    state.config.max_instructions = 5;
    assert!(run(state, id));
    assert_eq!(state.global_instruction_count, 5);
    assert_eq!(state.registers.get_generation(1), before + 1);
    for (index, n) in [16, 16, 4].into_iter().enumerate() {
        assert_eq!(
            state.get_reg(Reg(index as u16)).bits(),
            Value::from_i64(n).bits()
        );
    }
    let mut pc = state.pc() as usize;
    assert!(matches!(
        crate::bytecode::decode_instruction(&state.module.bytecode, &mut pc),
        Ok(I::Ret { value: Reg(0) })
    ));
    state.set_pc(0);
    std::sync::Arc::make_mut(&mut state.module).bytecode.clear();
    assert!(!run(state, id));
}

#[test]
fn partial_instructions_opaque_drops_and_cyclic_paths_never_form_a_plan() {
    let mut code = Default::default();
    let mut ops = body();
    encode_instructions_with_fixup(&ops, &mut code);
    assert!(prepare(&code, 3, 0).is_some());
    for n in 0..code.len() {
        assert!(prepare(&code[..n], 3, 0).is_none());
    }
    for change in [
        I::Jmp { offset: -1 },
        I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(99),
        },
    ] {
        code.clear();
        ops[2] = change;
        encode_instructions_with_fixup(&ops, &mut code);
        assert!(prepare(&code, 3, 0).is_none());
    }
}

#[test]
fn exception_pad_is_not_an_executable_successor() {
    use crate::instruction::ArithSubOpcode;
    use crate::types::TypeParamId;
    let drop = |r| I::DropTyped {
        src: Reg(r),
        type_ref: TypeRef::Generic(TypeParamId(7)),
    };
    let mut ops = [
        I::TryBegin { handler_offset: 7 },
        I::ArithExtended {
            sub_op: ArithSubOpcode::PolyAdd.to_byte(),
            operands: vec![2, 0, 1],
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        drop(1),
        drop(0),
        I::TryEnd,
        I::Ret { value: Reg(3) },
        drop(1),
        drop(0),
        I::RethrowException,
    ];
    let mut bytes = Default::default();
    encode_instructions_with_fixup(&ops, &mut bytes);
    let plan = prepare(&bytes, 4, 2).unwrap();
    assert_eq!(plan.fallthrough.steps, 6);
    assert_eq!(plan.witness, Some(TypeParamId(7)));
    ops[6] = I::Jmp { offset: 1 };
    bytes.clear();
    encode_instructions_with_fixup(&ops, &mut bytes);
    assert!(prepare(&bytes, 4, 2).is_none());
}

// The two exits have different Ret PCs, step counts and slot lifetimes.
// An implementation that always declines the plan must fail these tests.
fn conditional_leaf(jump_if: bool) -> Interpreter {
    let mut module = VbcModule::new("branches".into());
    let mut f = FunctionDescriptor::new(module.intern_string("choose"));
    f.id = FunctionId(0);
    f.params.push(ParamDescriptor {
        name: module.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.register_count = 4;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let ops = [
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
        I::CmpI {
            op: CompareOp::Gt,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        if jump_if {
            I::JmpIf {
                cond: Reg(2),
                offset: 4,
            }
        } else {
            I::JmpNot {
                cond: Reg(2),
                offset: 4,
            }
        },
        I::BinaryI {
            op: BinaryIntOp::Sub,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(1),
        },
        I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::Ret { value: Reg(3) },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(1),
        },
        I::Ret { value: Reg(1) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(f);
    module.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let state = &mut vm.state;
    state.config.count_instructions = false;
    assert!(!state.transient.enter(0, &state.module));
    state
        .call_stack
        .push_frame(FunctionId(0), 4, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(4);
    state.set_reg(Reg(0), Value::from_i64(4));
    validate_frame_parameter_convention(state).unwrap();
    vm
}

#[test]
fn warmed_leaf_takes_both_exits_with_the_ordinary_pc_slots_and_generations() {
    for jump_if in [true, false] {
        let fast = &mut conditional_leaf(jump_if).state;
        let slow = &mut conditional_leaf(jump_if).state;
        for x in [4, 5, -1, 9] {
            for state in [&mut *fast, &mut *slow] {
                state.set_pc(0);
                state.set_reg(Reg(0), Value::from_i64(x));
                state.global_instruction_count = 1;
            }
            let taken = (x > 4) == jump_if;
            let steps = if taken { 4 } else { 5 };
            for _ in 0..steps {
                let pc = slow.pc();
                let opcode = slow.module.bytecode[pc as usize];
                slow.set_pc(pc + 1);
                DISPATCH_TABLE[opcode as usize](slow).unwrap();
            }
            assert!(run(fast, FunctionId(0)));
            assert_eq!(fast.transient.leaves.plans.len(), 1);
            assert_eq!(
                (fast.pc(), fast.global_instruction_count),
                (slow.pc(), steps)
            );
            for i in 0..4 {
                assert_eq!(fast.get_reg(Reg(i)).bits(), slow.get_reg(Reg(i)).bits());
                assert_eq!(
                    fast.registers.get_generation_epoch(u32::from(i)),
                    slow.registers.get_generation_epoch(u32::from(i))
                );
            }
            let mut pc = fast.pc() as usize;
            let I::Ret { value } =
                crate::bytecode::decode_instruction(&fast.module.bytecode, &mut pc).unwrap()
            else {
                panic!("expected an ordinary return");
            };
            assert_eq!(value, if taken { Reg(1) } else { Reg(3) });
            assert_eq!(
                fast.get_reg(value).as_i64(),
                if taken { x + 4 } else { x - 4 }
            );
        }
    }
}

#[test]
fn warmed_leaf_stops_before_a_poll_on_the_last_drop() {
    use std::sync::{Arc, atomic::AtomicBool};
    let state = &mut conditional_leaf(true).state;
    let id = FunctionId(0);
    state.global_instruction_count = 1;
    assert!(run(state, id));
    let poll = super::POLL_MASK + 1;
    state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    // The first opcode is charged. The four remaining steps fit through poll-1.
    state.set_pc(0);
    state.global_instruction_count = poll - 5;
    assert!(run(state, id));
    assert_eq!(state.global_instruction_count, poll - 1);

    state.set_pc(0);
    state.set_reg(Reg(3), Value::from_i64(71));
    state.global_instruction_count = poll - 4;
    let generation = state.registers.get_generation_epoch(1);
    assert!(!run(state, id));
    assert_eq!((state.pc(), state.global_instruction_count), (0, poll - 4));
    assert_eq!(state.registers.get_generation_epoch(1), generation);
    assert!(state.get_reg(Reg(1)).is_unit());
    assert_eq!(state.get_reg(Reg(3)).as_i64(), 71);

    // Re-enter dispatch before charging the first opcode. It must observe
    // cancellation after the subtraction, before retiring the literal slot.
    state.transient.leave(false);
    state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = false;
    state.global_instruction_count -= 1;
    assert!(matches!(
        dispatch_loop_table(state),
        Err(InterpreterError::InstructionLimitExceeded { count, limit: 0 }) if count == poll
    ));
    assert_eq!(state.registers.get_generation_epoch(1), generation);
    assert_eq!(state.get_reg(Reg(1)).as_i64(), 4);
    assert_eq!(state.get_reg(Reg(3)).as_i64(), 0);
    let mut pc = state.pc() as usize;
    assert!(matches!(
        crate::bytecode::decode_instruction(&state.module.bytecode, &mut pc),
        Ok(I::DropTyped { src: Reg(1), .. })
    ));
}
