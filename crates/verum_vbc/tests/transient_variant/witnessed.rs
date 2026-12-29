//! A real typed destructor and an ordinary frame consume the same
//! independent scalar step. Neither relies on a collection selector.
use super::*;
use verum_vbc::types::{CbgrTier, Mutability, TypeParamDescriptor, TypeParamId};

const GUARD: TypeId = TypeId(TypeId::FIRST_USER + 3);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Read,
    Reuse,
    Observe,
    Borrow,
    Bypass,
    Unreachable,
    Incomplete,
    Empty,
    EmptyHandler,
    EmptyBorrow,
    Throw,
    Catch,
    CatchObserve,
    Panic,
}

fn program(glue: bool, case: Case) -> VbcModule {
    let mut m = VbcModule::new("turn".into());
    declarations(&mut m, Path::Method);
    let mut main = FunctionDescriptor::new(m.intern_string("turn.main"));
    main.return_type = INT;
    let method = m.intern_string("Cell.accept");
    let mut body = List::from_iter([
        I::LoadI {
            dst: Reg(5),
            value: 73,
        },
        I::New {
            dst: Reg(1),
            type_id: CELL.0,
            field_count: 1,
        },
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(5),
        },
        I::BindMethodReceiver {
            type_ref: TypeRef::Concrete(CELL),
        },
        I::CallM {
            dst: Reg(2),
            receiver: Reg(1),
            method_id: m.intern_string("dyn:turn.Source.advance").0,
            args: RegRange::default(),
        },
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 0,
        },
        I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        },
        I::TypeResource {
            dst: Reg(3),
            type_ref: INT,
        },
        I::LoadTrue { dst: Reg(3) },
        I::Assert {
            cond: Reg(3),
            message_id: m.intern_string("expected true").0,
        },
        match case {
            Case::Borrow | Case::EmptyBorrow => I::RefLocal {
                dst: Reg(3),
                src: Reg(2),
            },
            // Even an untaken alternate entry would bypass the witness.
            Case::Bypass => I::JmpNot {
                cond: Reg(3),
                offset: 2,
            },
            Case::Unreachable if glue => I::RetV,
            Case::Unreachable => I::Ret { value: Reg(5) },
            _ => I::Nop,
        },
        I::SetCallWitness {
            type_args: vec![INT],
        },
        I::CallM {
            dst: Reg(5),
            receiver: Reg(1),
            method_id: method.0,
            args: RegRange::new(Reg(4), 1),
        },
        match case {
            Case::Observe => I::GetVariantData {
                dst: Reg(5),
                variant: Reg(2),
                field: 0,
            },
            Case::Reuse => I::Mov {
                dst: Reg(2),
                src: Reg(5),
            },
            _ => I::Nop,
        },
    ]);
    let tail = if case == Case::Reuse { Reg(2) } else { Reg(5) };
    body.push(if glue {
        I::RetV
    } else {
        I::Ret { value: tail }
    });
    body[6] = I::JmpIf {
        cond: Reg(3),
        offset: body.len() as i32 - 6,
    };
    if case == Case::EmptyHandler {
        // A read after an exception, reachable only on the empty edge,
        // still observes the actual owner. No early retirement at IsVar.
        body.push(I::TryBegin { handler_offset: 2 });
        body.push(I::Throw { error: Reg(5) });
        body.push(I::GetException { dst: Reg(5) });
        body.push(I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        });
        body.push(I::JmpIf {
            cond: Reg(3),
            offset: 2,
        });
        body.push(I::Throw { error: Reg(5) });
    }
    body.push(if glue {
        I::RetV
    } else {
        I::Ret { value: Reg(5) }
    });
    if matches!(case, Case::Catch | Case::CatchObserve | Case::Panic) {
        let handler_offset = body.len() as i32 + 1;
        body.insert(0, I::TryBegin { handler_offset });
        body.push(I::GetException { dst: Reg(5) });
        if case == Case::CatchObserve {
            body.push(I::GetVariantData {
                dst: Reg(5),
                variant: Reg(2),
                field: 0,
            });
        }
        if case == Case::Panic {
            body.push(I::LoadI {
                dst: Reg(5),
                value: 88,
            });
        }
        body.push(if glue {
            I::RetV
        } else {
            I::Ret { value: Reg(5) }
        });
    }
    let mut destructor = None;
    if glue {
        let mut guard = TypeDescriptor {
            id: GUARD,
            name: m.intern_string("Guard"),
            kind: TypeKind::Record,
            drop_fn: Some(3),
            ..Default::default()
        };
        guard.fields.push(field(&mut m, "sequence", INT));
        m.types.push(guard);
        m.header.type_table_count = m.types.len() as u32;
        add(
            &mut m,
            main,
            List::from_iter([
                I::LoadI {
                    dst: Reg(0),
                    value: 91,
                },
                I::New {
                    dst: Reg(1),
                    type_id: GUARD.0,
                    field_count: 1,
                },
                I::SetF {
                    obj: Reg(1),
                    field_idx: 0,
                    value: Reg(0),
                },
                I::DropTyped {
                    src: Reg(1),
                    type_ref: TypeRef::Concrete(GUARD),
                },
                I::Ret { value: Reg(0) },
            ]),
        );
        destructor = Some(body);
    } else {
        add(&mut m, main, body);
    }
    if matches!(case, Case::Empty | Case::EmptyBorrow | Case::EmptyHandler) {
        let mut end = FunctionDescriptor::new(m.intern_string("Cell.advance"));
        end.parent_type = Some(CELL);
        end.return_type = TypeRef::Concrete(STEP);
        end.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: TypeRef::Concrete(CELL),
            ..Default::default()
        });
        add(
            &mut m,
            end,
            List::from_iter([
                I::MakeVariantTyped {
                    dst: Reg(1),
                    type_id: STEP.0,
                    tag: 0,
                    field_count: 0,
                },
                I::Ret { value: Reg(1) },
            ]),
        );
    } else {
        producer(&mut m, Path::Method);
    }
    let mut accept = FunctionDescriptor::new(method);
    accept.parent_type = Some(CELL);
    accept.return_type = INT;
    accept.is_generic = true;
    accept.type_params.push(TypeParamDescriptor {
        id: TypeParamId(0),
        ..Default::default()
    });
    if case == Case::Incomplete {
        accept.type_params.push(TypeParamDescriptor {
            id: TypeParamId(1),
            ..Default::default()
        });
    }
    for (name, ty) in [("self", TypeRef::Concrete(CELL)), ("item", INT)] {
        accept.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: ty,
            ..Default::default()
        });
    }
    let accepted = if case == Case::Panic {
        let message_id = m.intern_string("intentional failure").0;
        List::from_iter([
            I::LoadFalse { dst: Reg(2) },
            I::Assert {
                cond: Reg(2),
                message_id,
            },
            I::Ret { value: Reg(1) },
        ])
    } else {
        List::from_single(
            if matches!(case, Case::Throw | Case::Catch | Case::CatchObserve) {
                I::Throw { error: Reg(1) }
            } else {
                I::Ret { value: Reg(1) }
            },
        )
    };
    add(&mut m, accept, accepted);
    if let Some(ops) = destructor {
        let mut dropper = FunctionDescriptor::new(m.intern_string("Guard.drop"));
        dropper.parent_type = Some(GUARD);
        dropper.return_type = TypeRef::Concrete(TypeId::UNIT);
        dropper.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: TypeRef::Reference {
                inner: verum_common::Heap::new(TypeRef::Concrete(GUARD)),
                mutability: Mutability::Mutable,
                tier: CbgrTier::Tier0,
            },
            ..Default::default()
        });
        add(&mut m, dropper, ops);
    }
    m
}

fn image(glue: bool, case: Case) -> InterpreterImage {
    InterpreterImage::decode(&serialize_module(&program(glue, case)).unwrap()).unwrap()
}

#[test]
fn witnessed_step_retires_in_ordinary_and_typed_glue_frames_only_after_selection() {
    for glue in [false, true] {
        for (case, enabled, retired) in [
            (Case::Read, true, 1),
            (Case::Reuse, true, 1),
            (Case::Observe, true, 0),
            (Case::Borrow, true, 0),
            (Case::Bypass, true, 0),
            (Case::Unreachable, true, 0),
            (Case::Incomplete, true, 0),
            (Case::Empty, true, 1),
            (Case::Empty, false, 0),
            (Case::EmptyHandler, true, 0),
            (Case::EmptyBorrow, true, 0),
            (Case::Read, false, 0),
        ] {
            let mut vm = image(glue, case)
                .instantiate(InterpreterConfig::default())
                .unwrap();
            vm.state.config.cbgr_enabled = enabled;
            for _ in 0..2 {
                let before = vm.state.heap.stats().clone();
                let value = vm.execute_function(FunctionId(0)).unwrap();
                assert_eq!(value.try_as_i64(), Some(if glue { 91 } else { 73 }));
                let after = vm.state.heap.stats();
                assert_eq!(
                    after.total_allocs - before.total_allocs,
                    2 + u64::from(glue)
                );
                assert_eq!(
                    after.total_frees - before.total_frees,
                    retired + u64::from(glue),
                    "{case:?}, glue={glue}, cbgr={enabled}"
                );
            }
        }
    }
}

#[test]
fn witnessed_step_cannot_retire_during_throw_from_selected_method() {
    for glue in [false, true] {
        let mut vm = image(glue, Case::Throw)
            .instantiate(InterpreterConfig::default())
            .unwrap();
        let before = vm.state.heap.stats().total_frees;
        assert!(vm.execute_function(FunctionId(0)).is_err());
        assert_eq!(vm.state.heap.stats().total_frees - before, u64::from(glue));
    }
}

#[test]
fn caught_witnessed_step_rechecks_the_handler_before_retiring_on_return() {
    for glue in [false, true] {
        for case in [Case::Catch, Case::CatchObserve, Case::Panic] {
            let mut v = image(glue, case)
                .instantiate(InterpreterConfig::default())
                .unwrap();
            for _ in 0..3 {
                let before = v.state.heap.stats().total_frees;
                let value = v.execute_function(FunctionId(0)).unwrap().try_as_i64();
                assert_eq!(
                    value,
                    Some(if glue {
                        91
                    } else if case == Case::Panic {
                        88
                    } else {
                        73
                    })
                );
                assert_eq!(
                    v.state.heap.stats().total_frees - before,
                    u64::from(glue) + u64::from(case != Case::CatchObserve),
                    "{case:?}, glue={glue}"
                );
            }
        }
    }
}
