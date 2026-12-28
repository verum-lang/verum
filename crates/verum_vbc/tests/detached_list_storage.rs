//! Only a sealed producer, consumer and completed owning destructor may
//! retire the managed backing. All bytecode runs on both dispatch paths.
use verum_common::List;
use verum_vbc::{
    bytecode::encode_instructions_with_fixup,
    instruction::{CbgrSubOpcode, Instruction as I, MemSubOpcode, Reg, RegRange},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{
        CbgrTier, Mutability, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeParamId,
        TypeRef,
    },
};

#[derive(Clone, Copy, Debug)]
enum Mode {
    Private,
    Export,
    Borrow,
    Project,
    InspectInGlue,
    InspectStorage,
    MutateAfterResize,
    NoResize,
    ThrowAfterResize,
}

fn append(m: &mut VbcModule, mut f: FunctionDescriptor, ops: &[I]) {
    f.has_source_body = true;
    f.register_count = 8;
    f.id = FunctionId(m.functions.len() as u32);
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
    m.add_function(f);
}

fn fixture(mode: Mode, verified: bool) -> Interpreter {
    let mut m = VbcModule::new("core.collections.list".into());
    let owner = TypeRef::Instantiated {
        base: TypeId(7001),
        args: vec![TypeRef::Concrete(TypeId::INT)],
    };
    let mut descriptor = TypeDescriptor {
        name: m.intern_string("List"),
        id: TypeId(7001),
        kind: TypeKind::Record,
        drop_fn: Some(2),
        ..Default::default()
    };
    descriptor.type_params.push(TypeParamDescriptor {
        id: TypeParamId(0),
        ..Default::default()
    });
    m.types.push(descriptor);
    let mut caller = FunctionDescriptor::new(m.intern_string("consume"));
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from(vec![
        I::Call {
            func_id: 1,
            dst: Reg(1),
            args: RegRange::new(Reg(0), 0),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(4),
        },
    ]);
    match mode {
        Mode::Export => ops.push(I::GetF {
            obj: Reg(2),
            field_idx: 2,
            dst: Reg(6),
        }),
        Mode::Borrow => ops.push(I::Ref {
            src: Reg(2),
            dst: Reg(6),
        }),
        Mode::Project => ops.push(I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefListElement as u8,
            operands: [6, 2, 4, 1].into_iter().collect(),
        }),
        _ => {}
    }
    ops.push(I::DropTyped {
        src: Reg(3),
        type_ref: owner.clone(),
    });
    ops.push(I::Ret {
        value: if matches!(mode, Mode::Export) {
            Reg(6)
        } else {
            Reg(5)
        },
    });
    append(&mut m, caller, &ops);
    let mut make = FunctionDescriptor::new(m.intern_string("produce"));
    make.return_type = owner.clone();
    let method_id = m.intern_string("push").0;
    append(
        &mut m,
        make,
        &[
            I::NewList {
                dst: Reg(0),
                capacity_hint: 4,
            },
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            I::LoadI {
                dst: Reg(3),
                value: 42,
            },
            I::RefLocal {
                dst: Reg(2),
                src: Reg(1),
            },
            I::CallM {
                method_id,
                dst: Reg(4),
                receiver: Reg(2),
                args: RegRange::new(Reg(3), 1),
            },
            I::Ret { value: Reg(1) },
        ],
    );
    let mut glue = FunctionDescriptor::new(m.intern_string("retire"));
    let receiver = TypeRef::Reference {
        inner: Box::new(owner.clone()),
        mutability: Mutability::Mutable,
        tier: CbgrTier::Tier0,
    };
    glue.params.push(ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: receiver.clone(),
        ..Default::default()
    });
    glue.semantic_params = Some(vec![Some(receiver)].into());
    let mut ops = List::new();
    if matches!(mode, Mode::InspectInGlue) {
        ops.push(I::GetF {
            obj: Reg(0),
            field_idx: 2,
            dst: Reg(5),
        });
    }
    ops.push(I::LoadI {
        dst: Reg(1),
        value: 0,
    });
    ops.push(I::SetF {
        obj: Reg(0),
        field_idx: 0,
        value: Reg(1),
    });
    if !matches!(mode, Mode::NoResize) {
        ops.push(I::CallG {
            dst: Reg(2),
            func_id: 3,
            type_args: vec![],
            args: RegRange::new(Reg(0), 2),
        });
    }
    if matches!(mode, Mode::MutateAfterResize) {
        // The resize did commit, but the final state of the owner is
        // inconsistent. A normal RetV cannot certify that transaction.
        ops.push(I::LoadI {
            dst: Reg(1),
            value: 1,
        });
        ops.push(I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(1),
        });
    }
    ops.push(if matches!(mode, Mode::ThrowAfterResize) {
        I::Throw { error: Reg(1) }
    } else {
        I::RetV
    });
    append(&mut m, glue, &ops);
    let mut leaf = FunctionDescriptor::new(m.intern_string("shrink"));
    leaf.return_type = TypeRef::Concrete(TypeId::BOOL);
    for (name, ty) in [
        ("list", owner),
        ("capacity", TypeRef::Concrete(TypeId::INT)),
    ] {
        leaf.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: ty,
            ..Default::default()
        });
    }
    let mut body = List::new();
    if matches!(mode, Mode::InspectStorage) {
        body.push(I::Mov {
            dst: Reg(3),
            src: Reg(0),
        });
        body.push(I::GetF {
            obj: Reg(3),
            field_idx: 2,
            dst: Reg(4),
        });
    }
    body.push(I::MemExtended {
        sub_op: MemSubOpcode::ListStorageResize as u8,
        operands: [2, 0, 1].into_iter().collect(),
    });
    body.push(I::Ret { value: Reg(2) });
    append(&mut m, leaf, &body);
    m.header.function_table_count = 4;
    m.header.type_table_count = 1;
    let mut vm = if verified {
        InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap()
    } else {
        Interpreter::try_new_validated(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn actual_detachment_survives_one_nested_drop_and_no_other_escape() {
    for mode in [
        Mode::Private,
        Mode::Export,
        Mode::Borrow,
        Mode::Project,
        Mode::InspectInGlue,
        Mode::InspectStorage,
        Mode::MutateAfterResize,
        Mode::NoResize,
        Mode::ThrowAfterResize,
    ] {
        let mut counts = List::new();
        for verified in [false, true] {
            let mut vm = fixture(mode, verified);
            let before = vm.state.heap.stats().clone();
            let result = vm.execute_function(FunctionId(0));
            if matches!(mode, Mode::ThrowAfterResize) {
                assert!(result.is_err());
            } else {
                let value = result.unwrap().try_as_i64().unwrap();
                if matches!(mode, Mode::Export) {
                    let buf = vm.state.heap.get_object(value as *mut u8).unwrap();
                    assert_eq!(
                        verum_vbc::Value::from_bits(u64::from_ne_bytes(
                            buf.data_slice()[..8].try_into().unwrap()
                        ))
                        .try_as_i64(),
                        Some(42)
                    );
                } else {
                    assert_eq!(value, 42);
                }
            }
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 2, "{mode:?}");
            assert_eq!(
                after.total_frees - before.total_frees,
                if verified && matches!(mode, Mode::Private) {
                    2
                } else {
                    1
                },
                "{mode:?} verified={verified}"
            );
            counts.push(vm.state.global_instruction_count);
        }
        assert_eq!(counts[0], counts[1]);
    }
}

#[test]
fn repeated_verified_entries_reclaim_only_the_current_buffer() {
    let mut vm = fixture(Mode::Private, true);
    let bytes = vm.state.heap.allocated();
    let before = vm.state.heap.stats().clone();
    for entry in 1..=256 {
        let result = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(result.try_as_i64(), Some(42));
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_allocs - before.total_allocs, entry * 2);
        assert_eq!(stats.total_frees - before.total_frees, entry * 2);
        assert_eq!(vm.state.heap.allocated(), bytes);
    }
}

#[test]
fn debug_dispatch_cannot_certify_a_private_returned_list() {
    for resume_in_table in [false, true] {
        observe_returned_list(resume_in_table);
    }
}

fn observe_returned_list(resume_in_table: bool) {
    use verum_vbc::interpreter::{
        DebugControl, DebugRunOutcome, OBJECT_HEADER_SIZE, dispatch_loop_debug, dispatch_loop_table,
    };

    let mut vm = fixture(Mode::Private, true);
    let state = &mut vm.state;
    state
        .call_stack
        .push_frame(FunctionId(0), 8, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(8);
    let before = state.heap.stats().clone();
    let mut observed = None;
    let result = dispatch_loop_debug(state, |state, function, pc| {
        if function == FunctionId(0) && pc != 0 && observed.is_none() {
            let value = state.get_reg(Reg(1));
            let owner = state
                .heap
                .get_object(value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
                .unwrap();
            let pointer = verum_vbc::Value::from_bits(u64::from_ne_bytes(
                owner.data_slice()[16..24].try_into().unwrap(),
            ));
            observed = Some(pointer.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE));
            if resume_in_table {
                return DebugControl::Stop;
            }
        }
        DebugControl::Continue
    })
    .unwrap();
    // Returning to normal dispatch must not grant authority retroactively.
    let value = match (resume_in_table, result) {
        (
            true,
            DebugRunOutcome::Stopped {
                function: FunctionId(0),
                ..
            },
        ) => dispatch_loop_table(state).unwrap(),
        (false, DebugRunOutcome::Terminated(value)) => value,
        _ => panic!("unexpected debugger stop"),
    };
    assert_eq!(value.try_as_i64(), Some(42));
    let storage = state.heap.get_object(observed.unwrap()).unwrap();
    assert_eq!(
        verum_vbc::Value::from_bits(u64::from_ne_bytes(
            storage.data_slice()[..8].try_into().unwrap(),
        ))
        .try_as_i64(),
        Some(42)
    );
    let after = state.heap.stats();
    assert_eq!(after.total_allocs - before.total_allocs, 2);
    assert_eq!(after.total_frees - before.total_frees, 1);
}

#[test]
fn cancellation_after_resize_before_either_return_cannot_commit_storage() {
    use std::sync::{Arc, atomic::AtomicBool};
    use verum_vbc::interpreter::InterpreterError;
    // 1 call, 6 constructor instructions, 4 caller reads, owning Drop,
    // 3 destructor instructions and the actual resize. Poll on the next
    // instruction or the one after it, before the leaf or Glue returns.
    for poll in [17, 18] {
        for verified in [false, true] {
            let mut vm = fixture(Mode::Private, verified);
            let before = vm.state.heap.stats().clone();
            vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
            vm.state.global_instruction_count = 256 - poll;
            let result = vm.execute_function(FunctionId(0));
            assert!(
                matches!(
                    result,
                    Err(InterpreterError::InstructionLimitExceeded {
                        count: 256,
                        limit: 0
                    })
                ),
                "{poll} {verified} {result:?}"
            );
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 2);
            assert_eq!(after.total_frees - before.total_frees, 1);
        }
    }
}
