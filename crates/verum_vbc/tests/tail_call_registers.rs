//! A tail transfer replaces a register window but preserves its caller's continuation.
use std::sync::Arc;
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, RegRange, TypeId, TypeRef, VbcModule,
    bytecode::{encode_instructions_with_fixup, instruction_size},
    instruction::BinaryIntOp,
    interpreter::{
        DebugControl, DebugRunOutcome, Interpreter, InterpreterError, RegisterFile,
        dispatch_loop_debug, dispatch_loop_table,
    },
    module::ParamDescriptor,
};

const OUTER: FunctionId = FunctionId(0);
const FORWARD: FunctionId = FunctionId(1);
const TARGET: FunctionId = FunctionId(2);
const CHILD: FunctionId = FunctionId(3);
const BASE: u32 = 3;

fn append(m: &mut VbcModule, name: &str, width: u16, args: &[&str], code: &[I]) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.register_count = width;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    for &arg in args {
        f.params.push(ParamDescriptor {
            name: m.intern_string(arg),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
    m.add_function(f);
}

fn image(old: u16, new: u16, start: u16, args: RegRange) -> (Arc<VbcModule>, u32) {
    use I::*;
    let mut m = VbcModule::new("tail_windows".into());
    append(
        &mut m,
        "outer",
        BASE as u16,
        &[],
        &[
            LoadI {
                dst: Reg(1),
                value: 100,
            },
            Call {
                dst: Reg(2),
                func_id: FORWARD.0,
                args: RegRange::default(),
            },
            BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            },
            Ret { value: Reg(0) },
        ],
    );
    let code = [
        LoadI {
            dst: Reg(0),
            value: -91,
        },
        LoadI {
            dst: Reg(3),
            value: -73,
        },
        LoadI {
            dst: Reg(start),
            value: 47,
        },
        LoadI {
            dst: Reg(start + 1),
            value: 5,
        },
        TailCall {
            func_id: TARGET.0,
            args,
        },
    ];
    let tail_pc = code[..4].iter().map(instruction_size).sum::<usize>() as u32;
    append(&mut m, "forward", old, &[], &code);
    let high = Reg(new - 1);
    append(
        &mut m,
        "target",
        new,
        &["left", "right"],
        &[
            LoadI {
                dst: high,
                value: 19,
            },
            Call {
                dst: Reg(2),
                func_id: CHILD.0,
                args: RegRange::new(Reg(0), 2),
            },
            BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(2),
                a: Reg(2),
                b: high,
            },
            Ret { value: Reg(2) },
        ],
    );
    append(
        &mut m,
        "difference",
        7,
        &["a", "b"],
        &[
            BinaryI {
                op: BinaryIntOp::Sub,
                dst: Reg(6),
                a: Reg(0),
                b: Reg(1),
            },
            Ret { value: Reg(6) },
        ],
    );
    m.header.function_table_count = m.functions.len() as u32;
    (Arc::new(m), tail_pc)
}

fn start(vm: &mut Interpreter, width: u16) {
    let s = &mut vm.state;
    s.registers = RegisterFile::with_capacity(BASE as usize + usize::from(width));
    assert_eq!(
        s.call_stack
            .push_frame(OUTER, BASE as u16, 0, Reg(0))
            .unwrap(),
        0
    );
    assert_eq!(s.registers.try_push_frame(BASE as u16), Ok(0));
}

fn stop(vm: &mut Interpreter, target: FunctionId, offset: u32) {
    let outcome = dispatch_loop_debug(&mut vm.state, |_, id, pc| {
        if (id, pc) == (target, offset) {
            DebugControl::Stop
        } else {
            DebugControl::Continue
        }
    })
    .unwrap();
    assert!(matches!(outcome, DebugRunOutcome::Stopped { function, pc }
        if (function, pc) == (target, offset)));
}

#[test]
fn replacement_retires_old_slots_and_moves_the_base_of_the_nested_call() {
    // The first source overlaps the destination. The second sits wholly
    // outside the narrower replacement. Reusing the same width also retires locals.
    for (old, new, source) in [(4, 132, 1), (132, 4, 130), (4, 4, 1)] {
        let (m, tail_pc) = image(old, new, source, RegRange::new(Reg(source), 2));
        for debug in [false, true] {
            let mut vm = Interpreter::try_new_validated(m.clone()).unwrap();
            start(&mut vm, old);
            if debug {
                stop(&mut vm, FORWARD, tail_pc);
                let s = &vm.state;
                let old_slots: List<_> = (BASE..BASE + u32::from(old))
                    .map(|i| (i, s.registers.get_generation_epoch(i)))
                    .collect();
                let parent = s.registers.get_generation_epoch(1);
                let resume = s.call_stack.current().unwrap().return_pc;
                stop(&mut vm, TARGET, 0);
                let s = &vm.state;
                let frame = s.call_stack.current().unwrap();
                assert_eq!((frame.reg_base, frame.reg_count), (BASE, new));
                assert_eq!((frame.return_pc, frame.return_reg), (resume, Reg(2)));
                assert_eq!(s.call_stack.depth(), 2);
                assert_eq!(s.registers.top(), BASE as usize + usize::from(new));
                for (i, (generation, epoch)) in old_slots {
                    assert!(!s.registers.validate_ref(i, generation, epoch));
                }
                assert_eq!(s.registers.get_generation_epoch(1), parent);
                assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(47));
                assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(5));
                assert!((2..new).all(|i| s.get_reg(Reg(i)).is_unit()));
                stop(&mut vm, CHILD, 0);
                let base = BASE + u32::from(new);
                assert_eq!(vm.state.reg_base(), base);
                assert_eq!(vm.state.registers.top(), base as usize + 7);
                stop(&mut vm, OUTER, resume);
                assert_eq!(vm.state.registers.top(), BASE as usize);
                assert_eq!(vm.state.get_reg(Reg(2)).try_as_i64(), Some(61));
            }
            assert_eq!(
                dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
                Some(161)
            );
            assert_eq!(vm.state.call_stack.depth(), 0);
            assert_eq!(vm.state.registers.top(), 0);
        }
    }
}

#[test]
fn invalid_tail_windows_leave_the_original_frame_and_generations_live() {
    for (old, new, args) in [
        (4, 132, RegRange::new(Reg(3), 2)), // outside the original frame
        (6, 4, RegRange::new(Reg(1), 5)),   // too many for the replacement
    ] {
        let (m, tail_pc) = image(old, new, 1, args);
        assert!(Interpreter::try_new_validated(m.clone()).is_err());
        // Exercise the dynamic guard even when the host skipped image validation.
        let mut vm = Interpreter::new(m);
        start(&mut vm, old);
        stop(&mut vm, FORWARD, tail_pc);
        let s = &mut vm.state;
        let previous = s.registers.get_generation_epoch(BASE + 3);
        let error = dispatch_loop_table(s).unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidBytecode { pc, .. }
            if pc == tail_pc as usize),
            "{error:?}"
        );
        assert_eq!(s.call_stack.depth(), 2);
        assert_eq!(s.call_stack.current().unwrap().function, FORWARD);
        assert_eq!(s.registers.top(), BASE as usize + usize::from(old));
        assert_eq!(s.registers.get_generation_epoch(BASE + 3), previous);
        assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(-73));
    }
}

#[test]
fn tail_return_rejects_a_replaced_slot_but_preserves_a_live_parent_borrow() {
    use I::*;
    use verum_vbc::{
        interpreter::{CbgrTarget, CbgrViolationKind},
        types::{CbgrTier, Mutability},
    };

    for borrow_local in [false, true] {
        let mut m = VbcModule::new("tail_borrow".into());
        append(
            &mut m,
            "outer",
            BASE as u16,
            &[],
            &[
                LoadI {
                    dst: Reg(1),
                    value: 47,
                },
                Ref {
                    dst: Reg(0),
                    src: Reg(1),
                },
                Call {
                    dst: Reg(2),
                    func_id: FORWARD.0,
                    args: RegRange::new(Reg(0), 1),
                },
                // Reading the new value proves the returned address still aliases r1.
                LoadI {
                    dst: Reg(1),
                    value: 91,
                },
                Deref {
                    dst: Reg(0),
                    ref_reg: Reg(2),
                },
                Ret { value: Reg(0) },
            ],
        );
        let mut forward = List::new();
        if borrow_local {
            forward.push(LoadI {
                dst: Reg(1),
                value: 47,
            });
            forward.push(Ref {
                dst: Reg(0),
                src: Reg(1),
            });
        }
        forward.push(TailCall {
            func_id: TARGET.0,
            args: RegRange::new(Reg(0), 1),
        });
        append(&mut m, "forward", 2, &["address"], &forward);
        append(
            &mut m,
            "target",
            2,
            &["address"],
            &[
                // Same payload as the former slot. Only its generation differs.
                LoadI {
                    dst: Reg(1),
                    value: 47,
                },
                Ret { value: Reg(0) },
            ],
        );
        for id in [FORWARD, TARGET] {
            let f = m.get_function_mut(id).unwrap();
            let ty = TypeRef::reference(
                TypeRef::Concrete(TypeId::INT),
                Mutability::Immutable,
                CbgrTier::Tier0,
            );
            f.params[0].type_ref = ty.clone();
            f.return_type = ty;
        }
        m.header.function_table_count = m.functions.len() as u32;
        let mut vm = Interpreter::try_new_validated(Arc::new(m)).unwrap();
        vm.state.config.cbgr_enabled = true;
        start(&mut vm, 2);
        let result = dispatch_loop_table(&mut vm.state);
        if borrow_local {
            let err = result.unwrap_err();
            let InterpreterError::CbgrPanic { failure, .. } = err else {
                panic!("expected stale tail reference, got {err:?}");
            };
            assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
            assert_eq!(failure.target, CbgrTarget::Register(BASE + 1));
            // Reject at Ret, before the caller's Deref can observe the reference.
            assert_eq!(vm.state.call_stack.current().unwrap().function, TARGET);
        } else {
            assert_eq!(result.unwrap().try_as_i64(), Some(91));
        }
        assert!(vm.state.escape_cells.is_empty());
    }
}
