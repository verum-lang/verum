//! No permission arises from a method name or from an emptied list.
//! Exercise both dispatch and the actual two-stage storage destructor.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) enum Case {
    Private,
    Shared,
    UncachedDirect,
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
    ops.push(I::LoadUnit { dst: Reg(2) });
    if matches!(case, Case::CopyBefore) {
        ops.push(I::Mov {
            src: Reg(0),
            dst: Reg(7),
        });
    }
    ops.push(I::CallM {
        dst: Reg(5),
        receiver: Reg(1),
        method_id: m.intern_string("probe").0,
        args: RegRange::new(Reg(3), 1),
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
        Case::Shared | Case::ColdMutable => {
            if matches!(case, Case::ColdMutable) {
                body.push(I::Jmp { offset: 3 });
            }
            let access = if matches!(case, Case::Shared) { 1 } else { 2 };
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

#[test]
fn a_verified_last_reader_and_completed_resize_retire_the_final_buffer() {
    for case in [
        Case::Private,
        Case::Shared,
        Case::UncachedDirect,
        Case::Constant,
    ] {
        let mut vm = fixture(Mode::Last(case), true);
        let bytes = vm.state.heap.allocated();
        for _ in 0..4 {
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(1), "{case:?}");
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 2, "{case:?}");
            assert_eq!(stats.total_frees - before.total_frees, 2, "{case:?}");
            assert_eq!(vm.state.heap.allocated(), bytes, "{case:?}");
        }
    }
}

#[test]
fn ambiguous_last_readers_and_incomplete_ownership_transfers_keep_the_backing() {
    for case in [
        Case::CopyLoan,
        Case::HiddenArgument,
        Case::ColdMutable,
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
