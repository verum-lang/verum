//! The first element feeds the second push. Compare ordinary execution
//! with verified execution across both growth and the final typed drop.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) enum Case {
    Private,
    NoGrowth,
    PriorLoan,
    InitializerLoan,
    BackToPrefix,
    HandlerLoan,
    ColdIndexLoan,
    ColdCapture,
    NonInteger,
    ColdReadAfterDrop,
}

pub(super) fn install(m: &mut VbcModule, caller: FunctionDescriptor, owner: &TypeRef, case: Case) {
    let int = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from(vec![
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(7),
            a: Reg(4),
            b: Reg(4),
        },
        I::JmpIf {
            cond: Reg(7),
            offset: 2,
        },
        I::Ret { value: Reg(4) },
    ]);
    if matches!(case, Case::PriorLoan) {
        ops.extend([
            I::Ref {
                dst: Reg(6),
                src: Reg(2),
            },
            I::LoadUnit { dst: Reg(6) },
        ]);
    }
    ops.extend([
        I::Call {
            func_id: 1,
            dst: Reg(1),
            args: RegRange::new(Reg(0), 0),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(2),
            idx: Reg(4),
        },
        I::DropTyped {
            src: Reg(2),
            type_ref: owner.clone(),
        },
    ]);
    if matches!(case, Case::BackToPrefix) {
        // Never executed, but would re-enter the initializer after release.
        ops.push(I::JmpNot {
            cond: Reg(7),
            offset: -(ops.len() as i32),
        });
    }
    if matches!(case, Case::HandlerLoan) {
        ops.extend([
            I::TryBegin { handler_offset: 3 },
            I::TryEnd,
            I::Jmp { offset: 4 },
            I::GetException { dst: Reg(6) },
            I::Ref {
                dst: Reg(7),
                src: Reg(1),
            },
            I::Throw { error: Reg(6) },
        ]);
    }
    if matches!(case, Case::ColdReadAfterDrop) {
        ops.extend([
            I::JmpIf {
                cond: Reg(7),
                offset: 2,
            },
            I::GetE {
                dst: Reg(5),
                arr: Reg(1),
                idx: Reg(4),
            },
        ]);
    }
    ops.push(I::Ret { value: Reg(5) });
    append(m, caller, &ops);

    let mut make = FunctionDescriptor::new(m.intern_string("build_table"));
    make.return_type = owner.clone();
    let method_id = m.intern_string("push").0;
    let push = || {
        [
            I::RefLocal {
                dst: Reg(2),
                src: Reg(1),
            },
            I::SetCallWitness {
                type_args: vec![int.clone()],
            },
            I::CallM {
                method_id,
                dst: Reg(4),
                receiver: Reg(2),
                args: RegRange::new(Reg(3), 1),
            },
        ]
    };
    let mut body = List::from(vec![
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::LoadI {
            dst: Reg(6),
            value: 42,
        },
        I::CallG {
            func_id: 4,
            dst: Reg(3),
            type_args: vec![int.clone()],
            args: RegRange::new(Reg(6), 1),
        },
        I::NewList {
            dst: Reg(0),
            capacity_hint: if matches!(case, Case::NoGrowth) { 2 } else { 1 },
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
    ]);
    if matches!(case, Case::InitializerLoan) {
        // No reference is left in a register when allocation starts.
        // The prefix itself must still be proved address-free.
        body.insert(0, I::LoadUnit { dst: Reg(1) });
        body.insert(
            1,
            I::Ref {
                dst: Reg(7),
                src: Reg(1),
            },
        );
        body.insert(2, I::LoadUnit { dst: Reg(7) });
    }
    body.extend(push());
    if matches!(case, Case::ColdIndexLoan | Case::ColdCapture) {
        // Even a cold arm cannot read through a surviving mutable loan
        // or publish the backing through a field projection.
        body.extend([
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(7),
                a: Reg(5),
                b: Reg(5),
            },
            I::JmpIf {
                cond: Reg(7),
                offset: 2,
            },
            if matches!(case, Case::ColdCapture) {
                I::GetF {
                    obj: Reg(1),
                    field_idx: 2,
                    dst: Reg(6),
                }
            } else {
                I::GetE {
                    dst: Reg(6),
                    arr: Reg(1),
                    idx: Reg(2),
                }
            },
        ]);
    }
    body.extend([
        I::GetE {
            dst: Reg(6),
            arr: Reg(1),
            idx: Reg(5),
        },
        I::CloneTyped {
            dst: Reg(3),
            src: Reg(6),
            type_ref: int.clone(),
        },
    ]);
    if matches!(case, Case::NonInteger) {
        // A nominal List<Int> and a witness do not certify the stored bits.
        body.push(I::LoadTrue { dst: Reg(3) });
    }
    body.extend(push());
    body.extend([
        I::Mov {
            dst: Reg(7),
            src: Reg(1),
        },
        I::Ret { value: Reg(7) },
    ]);
    append(m, make, &body);
}

#[test]
fn indexed_builder_requires_the_real_push_and_a_closed_reader() {
    for case in [
        Case::Private,
        Case::NoGrowth,
        Case::PriorLoan,
        Case::InitializerLoan,
        Case::BackToPrefix,
        Case::HandlerLoan,
        Case::ColdIndexLoan,
        Case::ColdCapture,
        Case::NonInteger,
        Case::ColdReadAfterDrop,
    ] {
        let mut counts = List::new();
        for verified in [false, true] {
            let mut vm = fixture(Mode::Indexed(case), verified);
            for attempt in 0..4 {
                let before = vm.state.heap.stats().clone();
                let result = vm.execute_function(FunctionId(0)).unwrap();
                assert_eq!(result.try_as_i64(), Some(42), "{case:?}");
                let stats = vm.state.heap.stats();
                let allocs = if matches!(case, Case::NoGrowth) { 2 } else { 3 };
                let frees = if !verified {
                    1
                } else {
                    match case {
                        Case::Private | Case::NoGrowth => allocs,
                        // Consumer rejection does not invalidate a closed
                        // growth that completed before the caller saw the list.
                        Case::PriorLoan
                        | Case::ColdReadAfterDrop
                        | Case::BackToPrefix
                        | Case::HandlerLoan => 2,
                        _ => 1,
                    }
                };
                assert_eq!(stats.total_allocs - before.total_allocs, allocs, "{case:?}");
                assert_eq!(
                    stats.total_frees - before.total_frees,
                    frees,
                    "{case:?} verified={verified} attempt={attempt}"
                );
            }
            counts.push(vm.state.global_instruction_count);
        }
        assert_eq!(counts[0], counts[1], "{case:?}");
    }
}
