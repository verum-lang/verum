//! Exact typed closure sites, function ownership and runtime activation.
use super::super::extended::handle_extended;
use super::*;
use crate::bytecode::encode_instruction;
use crate::instruction::{Instruction, Reg, RegRange};
use crate::interpreter::autodiff::TensorId;
use crate::module::{FunctionDescriptor, ParamDescriptor};
use crate::types::{TypeId, TypeParamDescriptor, TypeParamId};

const FLOAT: TypeRef = TypeRef::Concrete(TypeId::FLOAT);
const BOOL: TypeRef = TypeRef::Concrete(TypeId::BOOL);
const GENERIC: TypeRef = TypeRef::Generic(TypeParamId(7));

fn signature(input: TypeRef) -> TypeRef {
    TypeRef::Function {
        is_async: false,
        params: vec![input],
        return_type: Box::new(FLOAT),
        contexts: Default::default(),
    }
}

fn caller(m: &mut VbcModule, name: &str, ty: TypeRef) -> FunctionId {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    let TypeRef::Function { params, .. } = &ty else {
        panic!("call site")
    };
    let count = u8::try_from(params.len()).unwrap();
    f.id = FunctionId(m.functions.len() as u32);
    f.register_count = 4.max(2 + u16::from(count));
    f.bytecode_offset = m.bytecode.len() as u32;
    if ty.is_generic() {
        f.type_params.push(TypeParamDescriptor {
            id: TypeParamId(7),
            ..Default::default()
        });
        f.is_generic = true;
    }
    encode_instruction(
        &Instruction::CallClosureTyped {
            dst: Reg(0),
            closure: Reg(1),
            args: RegRange::new(Reg(2), count),
            type_ref: ty,
        },
        &mut m.bytecode,
    );
    encode_instruction(
        &Instruction::NewClosure {
            dst: Reg(1),
            func_id: 4,
            captures: vec![Reg(3)],
            owns_captures: true,
            capture_types: Some(vec![Some(FLOAT)]),
            lexical_types: Default::default(),
        },
        &mut m.bytecode,
    );
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.add_function(f)
}

fn image() -> VbcModule {
    let mut m = VbcModule::new("typed_calls".into());
    caller(&mut m, "drive", signature(FLOAT));
    for (name, input) in [
        ("first", FLOAT),
        ("second", FLOAT),
        ("wrong", BOOL),
        ("capture", FLOAT),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 2;
        let mut semantic = List::new();
        if name == "capture" {
            f.closure_capture_count = Some(1);
            f.params.push(ParamDescriptor {
                type_ref: TypeRef::Concrete(TypeId::PTR),
                ..Default::default()
            });
            semantic.push(None);
        }
        f.params.push(ParamDescriptor {
            type_ref: input.clone(),
            ..Default::default()
        });
        semantic.push(Some(input));
        f.semantic_params = Some(semantic);
        f.semantic_return = Some(FLOAT);
        f.return_type = FLOAT;
        m.add_function(f);
    }
    caller(&mut m, "other", signature(BOOL));
    caller(&mut m, "generic", signature(GENERIC));
    m
}

fn frame(s: &mut InterpreterState, caller: u32) {
    let registers = s.module.functions[caller as usize].register_count;
    let base = s
        .call_stack
        .push_frame(FunctionId(caller), registers, 0, Reg(0))
        .unwrap();
    assert_eq!(base, s.registers.push_frame(registers));
    s.set_reg(Reg(2), Value::from_f64(25.0));
}

fn state() -> InterpreterState {
    let mut s = InterpreterState::new(Arc::new(image()));
    frame(&mut s, 0);
    s
}

fn enter(s: &mut InterpreterState, value: Value) -> InterpreterResult<()> {
    s.set_reg(Reg(1), value);
    s.set_pc(1); // the dispatcher already consumed Opcode::Extended
    handle_extended(s).map(|_| ())
}

fn leave(s: &mut InterpreterState) {
    let callee = s.call_stack.pop_frame().unwrap();
    s.registers.pop_frame(callee.reg_base);
    assert_eq!(s.pc(), callee.return_pc);
}

fn bare(id: u32) -> Value {
    Value::from_function(FunctionId(id))
}

fn warm(s: &mut InterpreterState) {
    enter(s, bare(1)).unwrap();
    leave(s);
    let entry = s.typed_call.as_ref().unwrap().checked()[0];
    assert_eq!(entry.target, FunctionId(1));
    let (start, end) = (entry.site.start, entry.resume);
    s.set_pc(start);
    assert!(matches!(
        Operand::read(s, 1).unwrap(),
        Operand::Prepared(_, FunctionId(1), 0)
    ));
    assert_eq!(s.pc(), end);
}

#[test]
fn the_same_operand_keeps_two_producers_but_never_borrows_another_sites_target() {
    let mut s = state();
    warm(&mut s);
    let resume = s.pc();
    let mut cold = state();
    let failure = enter(&mut cold, bare(3)).unwrap_err();
    assert!(
        failure
            .to_string()
            .contains("does not match the parameter signature")
    );
    assert_eq!(
        enter(&mut s, bare(3)).unwrap_err().to_string(),
        failure.to_string()
    );
    assert_eq!(s.pc(), cold.pc());
    assert_eq!(s.pc(), resume);
    assert_eq!(s.typed_call.as_ref().unwrap().checked().len(), 1);
    for id in [2, 2, 1, 2, 1, 2] {
        enter(&mut s, bare(id)).unwrap();
        assert_eq!(s.call_stack.current().unwrap().function, FunctionId(id));
        leave(&mut s);
        assert_eq!(s.pc(), resume);
        let plan = s.typed_call.as_ref().unwrap();
        assert_eq!(plan.next, 2);
        assert_eq!(plan.checked().len(), 2);
        assert_eq!(plan.entries[0].target, FunctionId(1));
        assert_eq!(plan.entries[1].target, FunctionId(2));
        assert!(plan.entries[0].site == plan.entries[1].site);
    }
    s.call_stack.current_mut().unwrap().function = FunctionId(5);
    assert!(enter(&mut s, bare(2)).is_err());
    enter(&mut s, bare(3)).unwrap();
    leave(&mut s);
    assert_eq!(
        s.typed_call.as_ref().unwrap().checked()[2].site.caller,
        FunctionId(5)
    );
    s.call_stack.current_mut().unwrap().function = FunctionId(0);
    assert!(enter(&mut s, bare(3)).is_err());
    assert_eq!(s.typed_call.as_ref().unwrap().next, 3);
}

#[test]
fn more_sites_than_slots_rotate_without_reusing_an_evicted_result() {
    assert!(std::mem::size_of::<Plan>() <= 256);
    let mut m = image();
    let mut positions = List::new();
    let offset = m.bytecode.len() as u32;
    for i in 0..CAPACITY + 3 {
        let pc = m.bytecode.len() as u32 - offset + 1;
        let (input, pass, fail) = if i % 2 == 0 {
            (FLOAT, 1, 3)
        } else {
            (BOOL, 3, 1)
        };
        encode_instruction(
            &Instruction::CallClosureTyped {
                dst: Reg(0),
                closure: Reg(1),
                args: RegRange::new(Reg(2), 1),
                type_ref: signature(input),
            },
            &mut m.bytecode,
        );
        positions.push((pc, m.bytecode.len() as u32 - offset, pass, fail));
    }
    m.functions[0].bytecode_offset = offset;
    m.functions[0].bytecode_length = m.bytecode.len() as u32 - offset;
    let mut s = InterpreterState::new(Arc::new(m));
    frame(&mut s, 0);
    // The VM already tracks its bound image. The typed dispatch table must
    // add exactly one weak handle for the whole window, never one per site.
    assert!(s.typed_call.is_none());
    let bound_handles = Arc::weak_count(&s.module);
    for (index, &(pc, end, pass, fail)) in positions
        .iter()
        .cycle()
        .take(positions.len() * 3)
        .enumerate()
    {
        s.set_reg(
            Reg(2),
            if pass == 1 {
                Value::from_f64(5.)
            } else {
                Value::from_bool(true)
            },
        );
        for _ in 0..2 {
            s.set_reg(Reg(1), bare(pass));
            s.set_pc(pc);
            handle_extended(&mut s).unwrap();
            leave(&mut s);
            assert_eq!(s.pc(), end);
            s.set_reg(Reg(1), bare(fail));
            s.set_pc(pc);
            assert!(
                handle_extended(&mut s)
                    .unwrap_err()
                    .to_string()
                    .contains("does not match")
            );
            assert_eq!(s.pc(), end);
            let plan = s.typed_call.as_ref().unwrap();
            assert_eq!(plan.checked().len(), (index + 1).min(CAPACITY));
            assert_eq!(usize::from(plan.next), (index + 1) % CAPACITY);
            assert_eq!(plan.entries[index % CAPACITY].resume, end);
            assert_eq!(Arc::weak_count(&s.module), bound_handles + 1);
        }
    }
    s.reset();
    assert!(s.typed_call.is_none());
    assert_eq!(Arc::weak_count(&s.module), bound_handles);
}

#[test]
fn a_relinked_image_or_reset_cannot_reuse_declaration_success() {
    let mut s = state();
    warm(&mut s);
    Arc::make_mut(&mut s.module).functions[1].semantic_return = Some(BOOL);
    assert!(
        enter(&mut s, bare(1))
            .unwrap_err()
            .to_string()
            .contains("does not match")
    );
    assert!(s.typed_call.is_none());
    s.module = Arc::new(image());
    warm(&mut s);
    let mut changed = image();
    changed.functions[1].id = FunctionId(2);
    s.module = Arc::new(changed);
    assert!(
        enter(&mut s, bare(1))
            .unwrap_err()
            .to_string()
            .contains("identity")
    );
    assert!(s.typed_call.is_none());
    s.module = Arc::new(image());
    warm(&mut s);
    s.reset();
    assert!(s.typed_call.is_none());
}

#[test]
fn bounds_count_and_register_traps_keep_their_original_pc() {
    let mut s = state();
    warm(&mut s);
    let end = s.pc();
    let start = s.typed_call.as_ref().unwrap().checked()[0].site.start;
    s.set_pc(start);
    assert!(matches!(
        Operand::read(&mut s, 0),
        Err(InterpreterError::InvalidOperand { .. })
    ));
    assert_eq!(s.pc(), end);
    for truncated in [true, false] {
        let mut cold = state();
        for state in [&mut cold, &mut s] {
            let frame = state.call_stack.current_mut().unwrap();
            frame.operand_end = if truncated { end - 1 } else { u32::MAX };
            if !truncated {
                frame.reg_count = 2;
            }
            let err = enter(state, Value::nil()).unwrap_err();
            if truncated {
                assert!(
                    matches!(err, InterpreterError::InvalidBytecode{pc,..} if pc == start as usize)
                );
                assert_eq!(state.pc(), start);
            } else {
                assert!(matches!(
                    err,
                    InterpreterError::InvalidRegister { reg: Reg(2), .. }
                ));
                assert_eq!(state.pc(), end);
            }
        }
    }
}

#[test]
fn captures_and_tape_origins_are_live_and_a_retired_receipt_never_hits() {
    let mut s = state();
    warm(&mut s);
    let make = s.pc() + 1;
    s.grad_recording = true;
    for i in [1, 2] {
        s.set_pc(make);
        s.set_reg(Reg(3), Value::from_f64(i as f64));
        handle_extended(&mut s).unwrap();
        let closure = s.get_reg(Reg(1));
        let owner = s
            .heap
            .validate_callable(&s.module, closure, &signature(FLOAT))
            .unwrap()
            .unwrap();
        for track in [true, false] {
            let source = s.registers.physical_slot(2);
            let origin = (TensorId(i), 25f64.to_bits());
            if track {
                s.grad_reg_nodes.insert(source, origin);
            } else {
                s.grad_reg_nodes.remove(&source);
            }
            enter(&mut s, closure).unwrap();
            assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(i as f64));
            assert_eq!(s.get_reg(Reg(1)).try_as_f64(), Some(25.0));
            let dest = s.registers.physical_slot(s.reg_base() + 1);
            assert_eq!(
                s.grad_reg_nodes.get(&dest).copied(),
                track.then_some(origin)
            );
            leave(&mut s);
        }
        assert_eq!(s.typed_call.as_ref().unwrap().checked()[1].captures, 1);
        assert!(s.heap.release_callable(owner).unwrap());
        assert!(
            enter(&mut s, closure)
                .unwrap_err()
                .to_string()
                .contains("receipt")
        );
        assert_eq!(s.pc() + 1, make);
    }
}

#[test]
fn generic_actuals_and_ranked_invocations_never_install_a_monomorphic_plan() {
    let mut s = state();
    s.call_stack.current_mut().unwrap().function = FunctionId(6);
    for (input, producer, other) in [(FLOAT, 1, 3), (BOOL, 3, 1)] {
        s.call_stack.clear_current_generic_witnesses();
        s.call_stack.set_generic_witnesses(Box::new([input]));
        enter(&mut s, bare(producer)).unwrap();
        leave(&mut s);
        assert!(
            enter(&mut s, bare(other))
                .unwrap_err()
                .to_string()
                .contains("does not match")
        );
        assert!(s.typed_call.is_none());
    }
    let mut s = state();
    let f = &mut Arc::make_mut(&mut s.module).functions[1];
    f.type_params.push(TypeParamDescriptor {
        id: TypeParamId(7),
        ..Default::default()
    });
    f.invocation_type_params = 1;
    f.is_generic = true;
    f.semantic_params = Some(List::from_iter([Some(GENERIC)]));
    f.semantic_return = Some(GENERIC);
    for _ in 0..2 {
        enter(&mut s, bare(1)).unwrap();
        assert_eq!(s.call_stack.current_generic_witnesses().unwrap(), &[FLOAT]);
        leave(&mut s);
        assert!(s.typed_call.is_none());
    }
}

#[test]
fn wide_operands_do_not_install_plans_or_erase_the_last_parameter() {
    for count in [8, 9, usize::from(u8::MAX)] {
        let mut m = image();
        let mut ty = signature(FLOAT);
        let TypeRef::Function { params, .. } = &mut ty else {
            unreachable!()
        };
        params.resize(count, FLOAT);
        let driver = caller(&mut m, "wide", ty);
        for target in [1, 2] {
            let f = &mut m.functions[target];
            f.register_count = count as u16;
            f.params.resize(count, f.params[0].clone());
            let semantic = f.semantic_params.as_mut().unwrap();
            semantic.resize(count, Some(FLOAT));
            if target == 2 {
                semantic[count - 1] = Some(BOOL);
            }
        }
        let mut s = InterpreterState::new(Arc::new(m));
        frame(&mut s, driver.0);
        s.set_reg(Reg(count as u16 + 1), Value::from_f64(73.));
        for _ in 0..2 {
            enter(&mut s, bare(1)).unwrap();
            assert_eq!(s.get_reg(Reg(count as u16 - 1)).try_as_f64(), Some(73.));
            leave(&mut s);
            assert_eq!(s.typed_call.is_some(), count == 8);
            assert!(
                enter(&mut s, bare(2))
                    .unwrap_err()
                    .to_string()
                    .contains("does not match")
            );
        }
    }
}

#[test]
fn alias_resolution_keeps_the_operand_and_declaration_independent() {
    use crate::types::{TypeDescriptor, TypeKind};
    for alias_in_operand in [true, false] {
        let mut m = image();
        let id = TypeId(12345);
        let name = m.intern_string("Reading");
        m.types.push(TypeDescriptor {
            id,
            name,
            kind: TypeKind::Alias,
            alias_target: Some(FLOAT),
            ..Default::default()
        });
        let alias = TypeRef::Concrete(id);
        let driver = if alias_in_operand {
            caller(&mut m, "alias", signature(alias.clone())).0
        } else {
            m.functions[1].semantic_params = Some(List::from_iter([Some(alias.clone())]));
            0
        };
        let mut s = InterpreterState::new(Arc::new(m));
        frame(&mut s, driver);
        for _ in 0..2 {
            enter(&mut s, bare(1)).unwrap();
            leave(&mut s);
            assert!(s.typed_call.is_none());
        }
        if !alias_in_operand {
            assert_eq!(
                s.module.functions[1].semantic_parameter_types().unwrap(),
                &[Some(alias)]
            );
        }
        Arc::make_mut(&mut s.module).types[0].alias_target = Some(BOOL);
        assert!(
            enter(&mut s, bare(1))
                .unwrap_err()
                .to_string()
                .contains("does not match")
        );
        assert!(s.typed_call.is_none());
        Arc::make_mut(&mut s.module).types[0].alias_target = None;
        assert!(
            enter(&mut s, bare(1))
                .unwrap_err()
                .to_string()
                .contains("alias lacks")
        );
    }
}
