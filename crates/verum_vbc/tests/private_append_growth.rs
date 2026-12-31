//! A fresh list can release replaced buffers only while its address remains
//! confined to the actual append operation. No element or final list dies.
use std::sync::{Arc, atomic::AtomicBool};
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{RegRange, TextSubOpcode},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage, OBJECT_HEADER_SIZE,
        dispatch_loop_table,
    },
    serialize::serialize_module,
};

#[derive(Clone, Copy)]
enum Observation {
    Private,
    HeaderCopy,
    ReferenceCopy,
    AddressedReceiver,
    UnresolvedMethod,
}

fn machine(mode: Observation, witness: bool, verified: bool) -> Interpreter {
    let mut m = VbcModule::new("buffer".into());
    let mut f = FunctionDescriptor::new(m.intern_string("construct"));
    f.id = FunctionId(0);
    f.register_count = 8;
    f.return_type = if matches!(mode, Observation::HeaderCopy | Observation::ReferenceCopy) {
        TypeRef::Concrete(TypeId::INT)
    } else {
        TypeRef::Concrete(TypeId::LIST)
    };
    f.has_source_body = true;
    let method_id = m.intern_string("push").0;
    let mut ops = List::from(vec![
        I::NewList {
            dst: Reg(0),
            capacity_hint: 1,
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
    ]);
    if matches!(mode, Observation::AddressedReceiver) {
        // This address can observe r2 after the next RefLocal overwrites
        // it with a reference to the list. Reject on addressability alone.
        ops.push(I::LoadUnit { dst: Reg(2) });
        ops.push(I::Ref {
            dst: Reg(5),
            src: Reg(2),
        });
    }
    for value in 1..=9 {
        ops.push(I::LoadI { dst: Reg(3), value });
        if value == 1 && matches!(mode, Observation::UnresolvedMethod) {
            // Zero explicit arguments do not certify an empty read set.
            // The range starts on the owner. This harmless unbound call
            // must not give a general permission to all runtime methods.
            ops.push(I::CallM {
                dst: Reg(5),
                receiver: Reg(3),
                method_id: m.intern_string("to_text").0,
                args: RegRange::new(Reg(0), 0),
            });
        }
        ops.push(I::RefLocal {
            dst: Reg(2),
            src: Reg(1),
        });
        if witness {
            ops.push(I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            });
        }
        ops.push(I::CallM {
            dst: Reg(4),
            receiver: Reg(2),
            method_id,
            args: RegRange::new(Reg(3), 1),
        });
        if value == 1 && matches!(mode, Observation::HeaderCopy | Observation::ReferenceCopy) {
            ops.push(I::Mov {
                dst: Reg(5),
                src: if matches!(mode, Observation::HeaderCopy) {
                    Reg(1)
                } else {
                    Reg(2)
                },
            });
            ops.push(I::GetF {
                dst: Reg(6),
                obj: Reg(5),
                field_idx: 2,
            });
        }
    }
    ops.push(I::Ret {
        value: Reg(
            if matches!(
                mode,
                Observation::Private
                    | Observation::AddressedReceiver
                    | Observation::UnresolvedMethod
            ) {
                1
            } else {
                6
            },
        ),
    });
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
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
fn an_existing_reference_to_the_borrow_slot_disqualifies_the_builder() {
    let mut vm = machine(Observation::AddressedReceiver, false, true);
    let before = vm.state.heap.stats().total_frees;
    let list = vm.execute_function(FunctionId(0)).unwrap();
    check_result(&vm, list);
    assert_eq!(vm.state.heap.stats().total_frees, before);
}

fn word(vm: &Interpreter, ptr: Value, index: usize) -> Value {
    assert!(ptr.is_regular_ptr());
    let object = vm
        .state
        .heap
        .get_object(ptr.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
        .unwrap();
    let offset = 8 * index;
    Value::from_bits(u64::from_ne_bytes(
        object.data_slice()[offset..offset + 8].try_into().unwrap(),
    ))
}

fn check_result(vm: &Interpreter, owner: Value) {
    assert_eq!(word(vm, owner, 0).try_as_i64(), Some(9));
    assert_eq!(word(vm, owner, 1).try_as_i64(), Some(16));
    let storage = word(vm, owner, 2);
    for i in 0..9 {
        assert_eq!(word(vm, storage, i).try_as_i64(), Some(i as i64 + 1));
    }
}

#[test]
fn growth_keeps_all_elements_and_the_returned_header_live() {
    for witness in [false, true] {
        let mut counts = List::new();
        for verified in [false, true] {
            let mut vm = machine(Observation::Private, witness, verified);
            let start = vm.state.heap.stats().clone();
            let first = vm.execute_function(FunctionId(0)).unwrap();
            let second = vm.execute_function(FunctionId(0)).unwrap();
            assert_ne!(first.to_bits(), second.to_bits());
            check_result(&vm, first);
            check_result(&vm, second);
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - start.total_allocs, 8);
            assert_eq!(
                stats.total_frees - start.total_frees,
                if verified { 4 } else { 0 }
            );
            counts.push(vm.state.global_instruction_count);
        }
        assert_eq!(counts[0], counts[1]);
    }
}

#[test]
fn copied_owner_and_copied_borrow_can_retain_the_initial_storage() {
    for mode in [Observation::HeaderCopy, Observation::ReferenceCopy] {
        let mut vm = machine(mode, true, true);
        let before = vm.state.heap.stats().total_frees;
        let first = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(vm.state.heap.stats().total_frees, before);
        // GetF exports the address of element zero as an integer. The
        // internal header word checked by check_result is a different ABI.
        let data = first.try_as_i64().unwrap() as *mut u8;
        let retained = vm.state.heap.get_object(data).unwrap();
        assert_eq!(retained.data_ptr(), data);
        let bits = u64::from_ne_bytes(retained.data_slice().try_into().unwrap());
        assert_eq!(Value::from_bits(bits).try_as_i64(), Some(1));
    }
}

#[test]
fn cancellation_between_borrow_and_append_revokes_retirement() {
    let mut vm = machine(Observation::Private, false, true);
    let before = vm.state.heap.stats().total_frees;
    vm.state.global_instruction_count = 251;
    vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    assert!(matches!(
        vm.execute_function(FunctionId(0)),
        Err(InterpreterError::InstructionLimitExceeded {
            count: 256,
            limit: 0
        })
    ));
    let original = word(&vm, vm.state.get_reg(Reg(0)), 2);
    vm.state.config.cancel_flag = None;
    let result = dispatch_loop_table(&mut vm.state).unwrap();
    check_result(&vm, result);
    assert_eq!(word(&vm, original, 0).try_as_i64(), Some(1));
    assert_eq!(vm.state.heap.stats().total_frees, before);
}

#[test]
fn an_unrelated_dynamic_call_cannot_authorize_retirement_from_an_empty_range() {
    for witness in [false, true] {
        let mut vm = machine(Observation::UnresolvedMethod, witness, true);
        let before = vm.state.heap.stats().total_frees;
        let list = vm.execute_function(FunctionId(0)).unwrap();
        check_result(&vm, list);
        assert_eq!(vm.state.heap.stats().total_frees, before);
    }
}

#[test]
fn an_unselected_branch_cannot_revoke_or_extend_the_next_builders_grant() {
    use verum_vbc::module::ParamDescriptor;

    let mut m = VbcModule::new("branch".into());
    let mut f = FunctionDescriptor::new(m.intern_string("make"));
    f.id = FunctionId(0);
    f.register_count = 8;
    f.return_type = TypeRef::Concrete(TypeId::LIST);
    f.has_source_body = true;
    f.params.push(ParamDescriptor {
        name: m.intern_string("observe"),
        type_ref: TypeRef::Concrete(TypeId::BOOL),
        ..Default::default()
    });
    let push = m.intern_string("push").0;
    let mut ops = List::from(vec![
        I::NewList {
            dst: Reg(1),
            capacity_hint: 1,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
    ]);
    for value in 1..=9 {
        ops.push(I::LoadI { dst: Reg(3), value });
        // This exact concrete source body has no intercept. Its argument
        // range stops before any alias and the result feeds the append.
        ops.push(I::CallG {
            dst: Reg(4),
            func_id: 1,
            type_args: vec![],
            args: RegRange::new(Reg(3), 1),
        });
        if value == 2 {
            ops.push(I::JmpNot {
                cond: Reg(0),
                offset: 2,
            });
            // A disjoint non-empty range alone is not evidence either.
            // This runtime builtin never enters a source frame.
            ops.push(I::CallM {
                dst: Reg(7),
                receiver: Reg(3),
                method_id: m.intern_string("max").0,
                args: RegRange::new(Reg(4), 1),
            });
        }
        ops.push(I::RefLocal {
            dst: Reg(5),
            src: Reg(2),
        });
        ops.push(I::CallM {
            dst: Reg(6),
            receiver: Reg(5),
            method_id: push,
            args: RegRange::new(Reg(4), 1),
        });
    }
    ops.push(I::Ret { value: Reg(2) });
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    m.add_function(f);

    let mut read = FunctionDescriptor::new(m.intern_string("identity"));
    read.id = FunctionId(1);
    read.register_count = 1;
    read.return_type = TypeRef::Concrete(TypeId::INT);
    read.has_source_body = true;
    read.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    read.bytecode_offset = m.bytecode.len() as u32;
    read.bytecode_length =
        encode_instructions_with_fixup(&[I::Ret { value: Reg(0) }], &mut m.bytecode) as u32;
    m.add_function(read);
    m.header.function_table_count = 2;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.run_global_ctors().unwrap();

    for observe in [false, true, true, false] {
        let before = vm.state.heap.stats().total_frees;
        let list = vm
            .execute_function_with_args(FunctionId(0), &[Value::from_bool(observe)])
            .unwrap();
        check_result(&vm, list);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            if observe { 0 } else { 2 }
        );
    }
}

// A local builder after a nontrivial prefix. A read after the last
// possible append can expose the final list.
#[derive(Clone, Copy, Debug)]
enum Local {
    Private,
    TextReaders,
    TextOwner,
    Direct,
    Caught,
    CopyHeader,
    CopyLoan,
    AddressReceiver,
    PriorLoan,
    Repeat,
    RepeatViaPrefix,
    RepeatHandler,
    BypassConstructor,
    BypassBorrow,
    HandlerEntry,
    HiddenArgument,
    OverlappingArgument,
}

fn local_builder(case: Local) -> Interpreter {
    let mut m = VbcModule::new("local_buffer".into());
    let mut f = FunctionDescriptor::new(m.intern_string("local"));
    f.id = FunctionId(0);
    f.register_count = 9;
    f.return_type = TypeRef::Concrete(TypeId::LIST);
    f.has_source_body = true;
    let push = m.intern_string("push").0;
    let mut ops = List::from(vec![I::Nop; 18]);
    ops.push(I::LoadFalse { dst: Reg(6) });
    match case {
        Local::AddressReceiver => {
            ops.push(I::LoadUnit { dst: Reg(2) });
            ops.push(I::Ref {
                dst: Reg(7),
                src: Reg(2),
            });
        }
        Local::PriorLoan => ops.extend([
            I::LoadUnit { dst: Reg(2) },
            I::RefLocal {
                dst: Reg(7),
                src: Reg(2),
            },
            // Hiding the address from the runtime scan cannot undo a loan.
            I::LoadUnit { dst: Reg(7) },
        ]),
        Local::RepeatViaPrefix => ops.push(I::Nop),
        Local::BypassConstructor => ops.push(I::JmpIf {
            cond: Reg(6),
            offset: 2,
        }),
        Local::HandlerEntry => ops.push(I::TryBegin { handler_offset: 3 }),
        _ => {}
    }
    if matches!(case, Local::TextReaders | Local::TextOwner) {
        let text = m.intern_string("label");
        let const_id = m.add_constant(verum_vbc::module::Constant::String(text)).0;
        ops.extend([
            I::LoadK {
                dst: Reg(5),
                const_id,
            },
            // A different list can be materialized before the constructor.
            // Keep this edge cold so only the tested builder allocates lists.
            I::JmpNot {
                cond: Reg(6),
                offset: 2,
            },
            I::TextExtended {
                sub_op: TextSubOpcode::Split as u8,
                operands: vec![8, 5, 5],
            },
        ]);
    }
    let constructor = ops.len() as i32;
    ops.extend([
        I::NewList {
            dst: Reg(0),
            capacity_hint: 1,
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
    ]);
    for value in 1..=9 {
        ops.push(I::LoadI { dst: Reg(3), value });
        if value == 2 {
            match case {
                Local::TextReaders | Local::TextOwner => ops.extend([
                    I::LoadSmallI {
                        dst: Reg(7),
                        value: 0,
                    },
                    I::TextExtended {
                        sub_op: TextSubOpcode::Trim as u8,
                        operands: vec![8, 5, 7],
                    },
                    I::TextExtended {
                        sub_op: TextSubOpcode::HasPrefix as u8,
                        operands: vec![7, 8, 5],
                    },
                    // Only the second input on the untaken arm changes.
                    I::JmpNot {
                        cond: Reg(6),
                        offset: 2,
                    },
                    I::TextExtended {
                        sub_op: TextSubOpcode::HasSuffix as u8,
                        operands: vec![
                            7,
                            8,
                            if matches!(case, Local::TextOwner) {
                                1
                            } else {
                                5
                            },
                        ],
                    },
                ]),
                Local::Direct => ops.push(I::Call {
                    dst: Reg(3),
                    func_id: 1,
                    args: RegRange::new(Reg(3), 1),
                }),
                Local::Caught => ops.extend([
                    I::TryBegin { handler_offset: 2 },
                    I::Throw { error: Reg(3) },
                    I::GetException { dst: Reg(3) },
                ]),
                Local::Repeat | Local::RepeatViaPrefix => {
                    let prefix = i32::from(matches!(case, Local::RepeatViaPrefix));
                    // A real second visit. Remove the visible borrow first so
                    // the register scan alone would accept the second list.
                    let back = constructor - prefix - (ops.len() as i32 + 3);
                    ops.extend([
                        I::JmpIf {
                            cond: Reg(6),
                            offset: 4,
                        },
                        I::LoadTrue { dst: Reg(6) },
                        I::LoadUnit { dst: Reg(2) },
                        I::Jmp { offset: back },
                    ]);
                }
                Local::RepeatHandler => {
                    let back = constructor - ops.len() as i32;
                    ops.push(I::TryBegin {
                        handler_offset: back,
                    });
                    ops.push(I::TryEnd);
                }
                Local::CopyHeader | Local::CopyLoan => {
                    ops.push(I::Mov {
                        dst: Reg(7),
                        src: if matches!(case, Local::CopyHeader) {
                            Reg(1)
                        } else {
                            Reg(2)
                        },
                    });
                    ops.push(I::GetF {
                        dst: Reg(8),
                        obj: Reg(7),
                        field_idx: 2,
                    });
                }
                Local::BypassBorrow => ops.push(I::JmpIf {
                    cond: Reg(6),
                    offset: 3,
                }),
                Local::HiddenArgument => ops.push(I::CallM {
                    dst: Reg(7),
                    receiver: Reg(3),
                    method_id: m.intern_string("to_text").0,
                    args: RegRange::new(Reg(1), 0),
                }),
                Local::OverlappingArgument => {
                    // A cold path would store the owner in its own buffer.
                    ops.extend([
                        I::JmpIf {
                            cond: Reg(6),
                            offset: 2,
                        },
                        I::Jmp { offset: 3 },
                        I::RefLocal {
                            dst: Reg(2),
                            src: Reg(1),
                        },
                        I::CallM {
                            dst: Reg(4),
                            receiver: Reg(2),
                            method_id: push,
                            args: RegRange::new(Reg(1), 1),
                        },
                    ]);
                }
                _ => {}
            }
        }
        ops.extend([
            I::RefLocal {
                dst: Reg(2),
                src: Reg(1),
            },
            I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            },
            I::CallM {
                dst: Reg(4),
                receiver: Reg(2),
                method_id: push,
                args: RegRange::new(Reg(3), 1),
            },
        ]);
    }
    if matches!(case, Local::HandlerEntry) {
        ops.push(I::TryEnd);
    }
    ops.push(I::GetF {
        dst: Reg(7),
        obj: Reg(1),
        field_idx: 2,
    });
    ops.push(I::Ret { value: Reg(1) });
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    if matches!(case, Local::Direct) {
        let mut helper = FunctionDescriptor::new(m.intern_string("forward"));
        helper.id = FunctionId(1);
        helper.register_count = 1;
        helper.return_type = TypeRef::Concrete(TypeId::INT);
        helper.has_source_body = true;
        helper.params.push(verum_vbc::module::ParamDescriptor {
            name: m.intern_string("n"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        helper.bytecode_offset = m.bytecode.len() as u32;
        helper.bytecode_length =
            encode_instructions_with_fixup(&[I::Nop, I::Ret { value: Reg(0) }], &mut m.bytecode)
                as u32;
        m.add_function(helper);
        m.header.function_table_count = 2;
    }
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn a_local_prefix_can_release_replaced_buffers_before_a_final_read() {
    for case in [Local::Private, Local::Direct, Local::TextReaders] {
        let mut vm = local_builder(case);
        for _ in 0..3 {
            let before = vm.state.heap.stats().total_frees;
            let list = vm.execute_function(FunctionId(0)).unwrap();
            check_result(&vm, list);
            assert_eq!(vm.state.heap.stats().total_frees - before, 2, "{case:?}");
        }
    }
}

#[test]
fn a_suspended_local_append_cannot_reuse_the_entry_proof() {
    let mut vm = local_builder(Local::Private);
    let before = vm.state.heap.stats().total_frees;
    // Prefix, constructor, binding, one append and the next load and borrow.
    vm.state.global_instruction_count = 256 - (19 + 2 + 4 + 2);
    vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    assert!(matches!(
        vm.execute_function(FunctionId(0)),
        Err(InterpreterError::InstructionLimitExceeded {
            count: 256,
            limit: 0
        })
    ));
    let original = word(&vm, vm.state.get_reg(Reg(1)), 2);
    vm.state.config.cancel_flag = None;
    let list = dispatch_loop_table(&mut vm.state).unwrap();
    check_result(&vm, list);
    assert_eq!(word(&vm, original, 0).try_as_i64(), Some(1));
    assert_eq!(vm.state.heap.stats().total_frees, before);
}

#[test]
fn a_local_prefix_rejects_aliases_bypasses_and_unconfirmed_operands() {
    for case in [
        Local::Caught,
        Local::TextOwner,
        Local::CopyHeader,
        Local::CopyLoan,
        Local::AddressReceiver,
        Local::PriorLoan,
        Local::Repeat,
        Local::RepeatViaPrefix,
        Local::RepeatHandler,
        Local::BypassConstructor,
        Local::BypassBorrow,
        Local::HandlerEntry,
        Local::HiddenArgument,
        Local::OverlappingArgument,
    ] {
        let mut vm = local_builder(case);
        let before = vm.state.heap.stats().total_frees;
        let list = vm.execute_function(FunctionId(0)).unwrap();
        check_result(&vm, list);
        assert_eq!(vm.state.heap.stats().total_frees, before, "{case:?}");
    }
}
