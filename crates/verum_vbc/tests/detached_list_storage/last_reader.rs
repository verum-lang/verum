//! No permission arises from a method name or from an emptied list.
//! Exercise both dispatch and the actual two-stage storage destructor.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) enum Case {
    Private,
    Direct { cold_copy: Maybe<Reg> },
    EndedCleanup,
    LiveCleanup,
    Shared,
    SharedCursor,
    ColdCursor { src: u16, dst: u16 },
    ColdStore,
    UncachedDirect,
    NumericMethod { generic: bool },
    NumericContext,
    Numeric,
    Forward { physical: bool },
    Constant,
    HiddenArgument,
    ColdMutable,
    ThrowAfterResize,
    RawField,
    CopyBefore,
    CopyAfter,
    CopyLoan,
    AliasedReceiver,
    NoResize,
    MutateAfterResize,
}

pub(super) fn install(m: &mut VbcModule, caller: FunctionDescriptor, owner: &TypeRef, case: Case) {
    let mut ops = List::from(vec![I::Nop; 18]);
    if matches!(case, Case::EndedCleanup | Case::LiveCleanup) {
        // The constructor reuses r0. Only the outer handler can touch it.
        // Popping the nested handler alone does not end that obligation.
        ops[0] = I::LoadI {
            dst: Reg(0),
            value: 7,
        };
        ops[1] = I::TryBegin { handler_offset: 5 };
        ops[2] = I::TryBegin { handler_offset: 6 };
        ops[3] = I::TryEnd;
        if matches!(case, Case::EndedCleanup) {
            ops[4] = I::TryEnd;
        }
        ops[5] = I::Jmp { offset: 4 };
        ops[6] = I::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
        };
        ops[7] = I::RethrowException;
        ops[8] = I::RethrowException;
    }
    ops.extend([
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
            dst: Reg(4),
            receiver: Reg(2),
            method_id: m.intern_string("push").0,
            args: RegRange::new(Reg(3), 1),
        },
    ]);
    if matches!(case, Case::CopyLoan) {
        ops.push(I::Mov {
            src: Reg(2),
            dst: Reg(7),
        });
        ops.push(I::LoadUnit { dst: Reg(7) });
    }
    if let Case::Direct { cold_copy: Some(src) } = case {
        // All executions take the same branch. Only the untaken edge
        // can export the constructor, binding, or outstanding borrow.
        ops.extend([
            I::LoadFalse { dst: Reg(4) },
            I::JmpNot { cond: Reg(4), offset: 1 },
            I::Mov { dst: Reg(7), src },
        ]);
    }
    ops.push(I::LoadUnit { dst: Reg(2) });
    if matches!(case, Case::CopyBefore) {
        ops.push(I::Mov {
            src: Reg(0),
            dst: Reg(7),
        });
    }
    ops.push(if matches!(case, Case::Direct { .. }) {
        I::Len { dst: Reg(5), arr: Reg(1), type_hint: 1 }
    } else {
        I::CallM {
            dst: Reg(5),
            receiver: Reg(1),
            method_id: m.intern_string("probe").0,
            args: RegRange::new(Reg(3), 1),
        }
    });
    if matches!(case, Case::CopyAfter) {
        ops.push(I::Mov {
            src: Reg(1),
            dst: Reg(7),
        });
    }
    ops.extend([
        I::DropTyped {
            src: Reg(1),
            type_ref: owner.clone(),
        },
        I::Ret { value: Reg(5) },
    ]);
    if matches!(case, Case::LiveCleanup) {
        ops.insert(ops.len() - 1, I::TryEnd);
    }
    append(m, caller, &ops);
    let mut method = FunctionDescriptor::new(m.intern_string("List.probe"));
    let receiver = TypeRef::Reference {
        inner: Box::new(owner.clone()),
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    };
    method.params.push(ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: receiver.clone(),
        ..Default::default()
    });
    let int = TypeRef::Concrete(TypeId::INT);
    method.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: int.clone(),
        ..Default::default()
    });
    method.semantic_params = Some(vec![Some(receiver), Some(int.clone())].into());
    method.return_type = int;
    let mut body = List::from(vec![I::GetF {
        dst: Reg(4),
        obj: Reg(0),
        field_idx: 0,
    }]);
    match case {
        Case::Forward { .. } => body.extend([
            I::Call {
                dst: Reg(5),
                func_id: 4,
                args: RegRange::new(Reg(1), 1),
            },
            I::Call {
                dst: Reg(5),
                func_id: 5,
                args: RegRange::new(Reg(5), 1),
            },
            I::DropTyped {
                src: Reg(5),
                type_ref: TypeRef::Concrete(SIBLING_RECORD),
            },
        ]),
        Case::NumericMethod { .. } | Case::NumericContext => body.push(I::CallM {
            dst: Reg(4),
            receiver: Reg(1),
            method_id: m.intern_string("Int.reader_add").0,
            args: RegRange::new(Reg(4), 1),
        }),
        Case::Numeric => body.extend([
            I::LoadK {
                dst: Reg(5),
                const_id: m.add_constant(verum_vbc::module::Constant::Float(3.5)).0,
            },
            I::Call {
                dst: Reg(5),
                func_id: 4,
                args: RegRange::new(Reg(5), 1),
            },
        ]),
        Case::UncachedDirect => body.push(I::Call {
            dst: Reg(5),
            func_id: 4,
            args: RegRange::new(Reg(1), 1),
        }),
        Case::Constant => body.push(I::Call {
            dst: Reg(5),
            func_id: 4,
            args: RegRange::new(Reg(0), 0),
        }),
        Case::HiddenArgument => body.push(I::CallM {
            dst: Reg(5),
            receiver: Reg(1),
            method_id: m.intern_string("to_text").0,
            // An intercept can consult r0 even if the range is empty.
            args: RegRange::new(Reg(0), 0),
        }),
        Case::ColdCursor { src, dst } => body.extend([
            I::Jmp { offset: 2 },
            I::UnaryI {
                op: verum_vbc::instruction::UnaryIntOp::Inc,
                dst: Reg(dst),
                src: Reg(src),
            },
        ]),
        Case::ColdStore => body.extend([
            I::Jmp { offset: 2 },
            I::SetF {
                obj: Reg(1),
                field_idx: 0,
                value: Reg(0),
            },
        ]),
        Case::Shared | Case::SharedCursor | Case::ColdMutable => {
            if matches!(case, Case::ColdMutable) {
                body.push(I::Jmp { offset: 3 });
            }
            let access = if matches!(case, Case::ColdMutable) { 2 } else { 1 };
            body.extend([
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::CbgrExtended {
                    sub_op: CbgrSubOpcode::RefListElement as u8,
                    operands: [3, 0, 2, access].into_iter().collect(),
                },
            ]);
            if matches!(case, Case::SharedCursor) {
                body.push(I::UnaryI {
                    op: verum_vbc::instruction::UnaryIntOp::Inc,
                    dst: Reg(2),
                    src: Reg(2),
                });
            }
        }
        Case::RawField => body.push(I::GetF {
            dst: Reg(3),
            obj: Reg(0),
            field_idx: 2,
        }),
        Case::AliasedReceiver => body.push(I::Mov {
            dst: Reg(3),
            src: Reg(0),
        }),
        _ => {}
    }
    body.push(I::Ret { value: Reg(4) });
    append(m, method, &body);
}

pub(super) fn install_forward(m: &mut VbcModule, physical: bool) {
    assert_eq!(m.functions.len(), 4);
    let name = m.intern_string("Token");
    m.types.push(TypeDescriptor {
        name,
        id: SIBLING_RECORD,
        kind: TypeKind::Record,
        ..Default::default()
    });
    let mut make = FunctionDescriptor::new(m.intern_string("token"));
    make.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    make.return_type = TypeRef::Concrete(SIBLING_RECORD);
    append(
        m,
        make,
        &[
            I::New {
                dst: Reg(1),
                type_id: SIBLING_RECORD.0,
                field_count: 0,
            },
            I::Ret { value: Reg(1) },
        ],
    );

    let mut forward = FunctionDescriptor::new(m.intern_string("forward"));
    let token = TypeRef::Concrete(SIBLING_RECORD);
    forward.params.push(ParamDescriptor {
        name: m.intern_string("arg"),
        type_ref: token.clone(),
        ..Default::default()
    });
    forward.semantic_params = Some(List::from_iter([Some(token.clone())]));
    forward.semantic_return = Some(token.clone());
    forward.return_type = token;
    let mut ops = List::new();
    if physical {
        // Same identity, outside the terminal transfer vocabulary.
        ops.push(I::Nop);
    }
    ops.extend([
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
        I::Ret { value: Reg(1) },
    ]);
    append(m, forward, &ops);
    // Direct edges and the reader method must all use the owned convention.
    for f in &mut m.functions {
        f.owned_value_parameters = true;
    }
}

#[test]
fn a_warm_identity_inside_the_last_reader_still_retires_the_backing() {
    let run = |physical| {
        let mut vm = fixture(Mode::Last(Case::Forward { physical }), true);
        vm.state.config.count_instructions = false;
        // The first two entries warm direct dispatch and the terminal plan.
        // The observer must still see the nested call on every later entry.
        for pass in 1..=5 {
            let bytes = vm.state.heap.allocated();
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(1));
            let stats = vm.state.heap.stats();
            let case = (physical, pass);
            assert_eq!(stats.total_allocs - before.total_allocs, 3, "{case:?}");
            assert_eq!(stats.total_frees - before.total_frees, 3, "{case:?}");
            assert_eq!(vm.state.heap.allocated(), bytes, "{case:?}");
        }
    };
    run(true);
    run(false);
}

pub(super) fn install_numeric_method(m: &mut VbcModule, generic: bool) {
    let mut f = FunctionDescriptor::new(m.intern_string("Int.reader_add"));
    if generic {
        // An unused parameter keeps this declaration out of the prefix cache.
        f.is_generic = true;
        f.type_params.push(TypeParamDescriptor {
            id: TypeParamId(0),
            name: m.intern_string("T"),
            ..Default::default()
        });
    }
    for name in ["self", "length"] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    f.return_type = TypeRef::Concrete(TypeId::INT);
    append(
        m,
        f,
        &[
            I::BinaryI {
                op: verum_vbc::instruction::BinaryIntOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            I::Ret { value: Reg(2) },
        ],
    );
}

#[test]
fn numeric_method_in_a_last_reader_retires_on_every_entry() {
    let observations = [false, true].map(|generic| {
        let mut vm = fixture(Mode::Last(Case::NumericMethod { generic }), true);
        let base = vm.state.heap.allocated();
        std::array::from_fn::<_, 4, _>(|_| {
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            // The declared method must have consumed both n and the list length.
            assert_eq!(value.try_as_i64(), Some(43));
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 2);
            (
                stats.total_frees - before.total_frees,
                vm.state.heap.allocated() - base,
            )
        })
    });
    assert_eq!(observations, [[(2, 0); 4]; 2]);
}

#[test]
fn numeric_method_in_a_last_reader_rejects_implicit_operands_on_warm_entries() {
    for (case, result) in [(Case::HiddenArgument, 1), (Case::NumericContext, 43)] {
        let mut vm = fixture(Mode::Last(case), true);
        let freed = std::array::from_fn::<_, 4, _>(|_| {
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(result));
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 2);
            stats.total_frees - before.total_frees
        });
        assert_eq!(freed, [1; 4], "{case:?}");
    }
}

pub(super) fn install_numeric(m: &mut VbcModule) {
    assert_eq!(m.functions.len(), 4);
    let mut f = FunctionDescriptor::new(m.intern_string("twice"));
    f.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    append(
        m,
        f,
        &[
            I::BinaryF {
                op: verum_vbc::instruction::BinaryFloatOp::Add,
                dst: Reg(1),
                a: Reg(0),
                b: Reg(0),
            },
            I::Ret { value: Reg(1) },
        ],
    );
}

#[test]
fn a_verified_last_reader_and_completed_resize_retire_the_final_buffer() {
    for case in [
        Case::Private,
        Case::Direct { cold_copy: None },
        Case::EndedCleanup,
        Case::Shared,
        Case::SharedCursor,
        Case::Numeric,
        Case::UncachedDirect,
        Case::Constant,
    ] {
        let mut vm = fixture(Mode::Last(case), true);
        let bytes = vm.state.heap.allocated();
        for pass in 1..=4 {
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(1), "{case:?} on entry {pass}");
            let stats = vm.state.heap.stats();
            assert_eq!(
                stats.total_allocs - before.total_allocs,
                2,
                "{case:?} on entry {pass}"
            );
            assert_eq!(
                stats.total_frees - before.total_frees,
                2,
                "{case:?} on entry {pass}"
            );
            assert_eq!(vm.state.heap.allocated(), bytes, "{case:?} on entry {pass}");
        }
    }
}

#[test]
fn ambiguous_last_readers_and_incomplete_ownership_transfers_keep_the_backing() {
    for case in [
        Case::LiveCleanup,
        Case::Direct { cold_copy: Some(Reg(0)) },
        Case::Direct { cold_copy: Some(Reg(1)) },
        Case::Direct { cold_copy: Some(Reg(2)) },
        Case::CopyLoan,
        Case::HiddenArgument,
        Case::ColdMutable,
        Case::ColdCursor { src: 0, dst: 2 },
        Case::ColdCursor { src: 2, dst: 0 },
        Case::ColdStore,
        Case::CopyBefore,
        Case::CopyAfter,
        Case::RawField,
        Case::AliasedReceiver,
        Case::NoResize,
        Case::MutateAfterResize,
        Case::Private,
    ] {
        let mut vm = fixture(Mode::Last(case), !matches!(case, Case::Private));
        let before = vm.state.heap.stats().clone();
        let value = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(value.try_as_i64(), Some(1), "{case:?}");
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_allocs - before.total_allocs, 2, "{case:?}");
        assert_eq!(stats.total_frees - before.total_frees, 1, "{case:?}");
    }
}

#[test]
fn an_exception_or_suspension_never_commits_the_last_storage() {
    use std::sync::{Arc, atomic::AtomicBool};
    use verum_vbc::interpreter::InterpreterError;
    for verified in [false, true] {
        let mut vm = fixture(Mode::Last(Case::ThrowAfterResize), verified);
        let before = vm.state.heap.stats().clone();
        assert!(vm.execute_function(FunctionId(0)).is_err());
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_allocs - before.total_allocs, 2);
        assert_eq!(stats.total_frees - before.total_frees, 1);

        // 18 prefix instructions, 7 to call the observer, 2 in it,
        // Drop, 3 in glue and one resize. Poll just before the storage
        // leaf returns, or just before the destructor returns.
        for poll in [33, 34] {
            let mut vm = fixture(Mode::Last(Case::Private), verified);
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
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 2);
            assert_eq!(stats.total_frees - before.total_frees, 1);
        }
    }
}
