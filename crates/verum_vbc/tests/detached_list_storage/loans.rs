//! A private reader returns an integer table. Both byte loans remain
//! live across its destructor and a subsequent read in the caller.
use super::*;
use verum_vbc::{Value, instruction::BinaryIntOp, interpreter::OBJECT_HEADER_SIZE};

#[derive(Clone, Copy, Debug)]
pub(super) enum Case {
    Local,
    Shared,
    ReadAfterDrop,
    Republish,
    LeakingReader,
    Integer,
    Guarded,
    BackIntoGuard,
    BypassGuard,
    HiddenGuardSlot,
    StaleGuardValue,
    IntegerReadAfterDrop,
    IntegerRepublish,
    IntegerLeakingReader,
    IntegerEscapingReturn,
    LoopCopy,
    LoopOtherOrigin,
    LoopExport,
    Paired,
    PairedSecondMove,
    PairedReadAtExit,
    PairedDropAtExit,
}

impl Case {
    fn paired(self) -> bool {
        matches!(
            self,
            Self::Paired | Self::PairedSecondMove | Self::PairedReadAtExit | Self::PairedDropAtExit
        )
    }

    fn integer(self) -> bool {
        !matches!(
            self,
            Self::Local
                | Self::Shared
                | Self::ReadAfterDrop
                | Self::Republish
                | Self::LeakingReader
        )
    }
}

fn borrowed(inner: TypeRef) -> TypeRef {
    TypeRef::Reference {
        tier: CbgrTier::Tier0,
        mutability: Mutability::Immutable,
        inner: Box::new(inner),
    }
}

fn bytes_ref() -> TypeRef {
    borrowed(TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8))))
}

pub(super) fn install(
    m: &mut VbcModule,
    mut caller: FunctionDescriptor,
    owner: &TypeRef,
    case: Case,
) {
    for name in ["left", "right"] {
        caller.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
            ..Default::default()
        });
    }
    caller.return_type = TypeRef::Concrete(if case.integer() {
        TypeId::INT
    } else {
        TypeId::MAYBE
    });
    let bytes = |dst, src| I::TextExtended {
        sub_op: TextSubOpcode::AsBytes as u8,
        operands: vec![dst, src],
    };
    let mut ops = List::new();
    if matches!(
        case,
        Case::Guarded | Case::BackIntoGuard | Case::BypassGuard | Case::HiddenGuardSlot
    ) {
        // A conditional early return, including reuse of the method result
        // register for a fresh loan. Only the two parameters are eligible
        // implicit operands. No result fact crosses the acquisition cut.
        ops.extend([
            I::CallM {
                dst: Reg(3),
                receiver: Reg(0),
                method_id: m.intern_string("is_empty").0,
                args: RegRange::new(
                    if matches!(case, Case::HiddenGuardSlot) {
                        Reg(3)
                    } else {
                        Reg(0)
                    },
                    0,
                ),
            },
            I::JmpNot {
                cond: Reg(3),
                offset: 5,
            },
            // The cold arm may call a second method and add to its result.
            // Neither operand can flow into the first AsBytes.
            I::CallM {
                dst: Reg(5),
                receiver: Reg(1),
                method_id: m.intern_string("len").0,
                args: RegRange::new(Reg(0), 0),
            },
            I::LoadI {
                dst: Reg(7),
                value: 1,
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(5),
                a: Reg(5),
                b: Reg(7),
            },
            I::Ret { value: Reg(5) },
        ]);
        if matches!(case, Case::BypassGuard) {
            // Cold edge skips the first descriptor. A dynamic non-taken
            // branch is not proof of a closed prefix.
            ops.extend([
                I::LoadFalse { dst: Reg(12) },
                I::JmpIf {
                    cond: Reg(12),
                    offset: 2,
                },
            ]);
        }
    }
    if matches!(case, Case::StaleGuardValue) {
        ops.push(I::LoadI {
            dst: Reg(5),
            value: 0,
        });
    }
    ops.extend([bytes(2, 0), bytes(3, 1)]);
    if case.paired() {
        caller.register_count = 40;
        paired_loop(&mut ops, owner, case);
        append(m, caller, &ops);
        return tabulate(m, owner);
    }
    if matches!(case, Case::BackIntoGuard) {
        ops.push(I::LoadFalse { dst: Reg(12) });
        ops.push(I::JmpIf {
            cond: Reg(12),
            offset: -(ops.len() as i32),
        });
    }
    let repeated = matches!(case, Case::LoopCopy | Case::LoopOtherOrigin | Case::LoopExport);
    if repeated {
        caller.register_count = 15;
    } else if !matches!(case, Case::Local) {
        caller.register_count = 13;
        // Keep the view outside the backedge. A repeated publisher must
        // fail independently of overwriting any descriptor slot.
        ops.push(I::Mov {
            dst: Reg(9),
            src: Reg(2),
        });
    }
    let publisher = ops.len() as i32;
    ops.push(I::Call {
        dst: Reg(4),
        func_id: 1,
        args: RegRange::new(Reg(2), 1),
    });
    if !matches!(case, Case::StaleGuardValue) {
        ops.push(I::LoadI {
            dst: Reg(5),
            value: 0,
        });
    }
    let binding = if matches!(case, Case::Local) {
        ops.push(I::GetE {
            dst: Reg(6),
            arr: Reg(4),
            idx: Reg(5),
        });
        Reg(4)
    } else {
        // The reader writes its integer result into the address temporary.
        // A copy of that loan remains in the caller's argument window.
        ops.push(I::Mov {
            dst: Reg(8),
            src: Reg(4),
        });
        let mut head = 0;
        if repeated {
            // The reader's argument slot r9 is first written inside the
            // loop. It is still Unit on the zero-trip edge.
            ops.extend([
                I::GetE { dst: Reg(6), arr: Reg(2), idx: Reg(5) },
                I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(5) },
                I::Mov { dst: Reg(13), src: Reg(6) },
                I::LoadI { dst: Reg(14), value: 1 },
            ]);
            head = ops.len();
            ops.extend([
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(12),
                    a: Reg(13),
                    b: Reg(7),
                },
                I::JmpNot { cond: Reg(12), offset: 0 },
                I::Mov { dst: Reg(9), src: Reg(2) },
            ]);
            // A cold alternate producer or escape invalidates the
            // contract even when the executed arm uses the expected copy.
            if !matches!(case, Case::LoopCopy) {
                ops.push(I::JmpIf { cond: Reg(12), offset: 2 });
                ops.push(if matches!(case, Case::LoopOtherOrigin) {
                    I::Mov { dst: Reg(9), src: Reg(3) }
                } else {
                    I::Ret { value: Reg(9) }
                });
            }
        }
        ops.extend([
            I::Ref {
                dst: Reg(11),
                src: Reg(8),
            },
            I::Mov {
                dst: Reg(10),
                src: Reg(11),
            },
            I::Call {
                dst: Reg(11),
                func_id: 4,
                args: RegRange::new(Reg(9), 2),
            },
            I::Mov {
                dst: Reg(6),
                src: Reg(11),
            },
        ]);
        if repeated {
            ops.push(I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(13),
                a: Reg(13),
                b: Reg(14),
            });
            ops.push(I::Jmp { offset: head as i32 - ops.len() as i32 });
            ops[head + 1] = I::JmpNot {
                cond: Reg(12),
                offset: (ops.len() - head - 1) as i32,
            };
        }
        if matches!(case, Case::Republish | Case::IntegerRepublish) {
            ops.push(I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(12),
                a: Reg(5),
                b: Reg(5),
            });
            ops.push(I::JmpNot {
                cond: Reg(12),
                offset: publisher - ops.len() as i32,
            });
        }
        Reg(8)
    };
    if matches!(case, Case::Guarded) {
        // Both arms borrow the table, but only one runs its destructor.
        ops.extend([
            I::GetE {
                dst: Reg(7),
                arr: Reg(3),
                idx: Reg(5),
            },
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(12),
                a: Reg(6),
                b: Reg(7),
            },
            I::JmpNot {
                cond: Reg(12),
                offset: 2,
            },
            I::Ret { value: Reg(6) },
        ]);
    }
    ops.push(I::DropTyped {
        src: binding,
        type_ref: owner.clone(),
    });
    if matches!(case, Case::ReadAfterDrop | Case::IntegerReadAfterDrop) {
        ops.extend([
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(12),
                a: Reg(5),
                b: Reg(5),
            },
            I::JmpIf {
                cond: Reg(12),
                offset: 2,
            },
            I::Mov {
                dst: Reg(12),
                src: Reg(10),
            },
        ]);
    }
    ops.extend([
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(5),
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(6),
            a: Reg(6),
            b: Reg(5),
        },
    ]);
    if case.integer() {
        if matches!(case, Case::IntegerEscapingReturn) {
            // A declared Int does not rule out a view on the cold path.
            ops.extend([
                I::CmpI {
                    op: CompareOp::Eq,
                    dst: Reg(12),
                    a: Reg(6),
                    b: Reg(6),
                },
                I::JmpIf {
                    cond: Reg(12),
                    offset: 2,
                },
                I::Ret { value: Reg(3) },
            ]);
        }
        ops.push(I::Ret { value: Reg(6) });
    } else {
        ops.extend([
            I::MakeVariantTyped {
                dst: Reg(7),
                type_id: TypeId::MAYBE.0,
                tag: 1,
                field_count: 1,
            },
            I::SetVariantData {
                variant: Reg(7),
                field: 0,
                value: Reg(6),
            },
            I::Ret { value: Reg(7) },
        ]);
    }
    append(m, caller, &ops);
    tabulate(m, owner);
}

fn tabulate(m: &mut VbcModule, owner: &TypeRef) {
    let mut reader = FunctionDescriptor::new(m.intern_string("tabulate"));
    reader.params.push(ParamDescriptor {
        name: m.intern_string("bytes"),
        type_ref: bytes_ref(),
        ..Default::default()
    });
    reader.return_type = owner.clone();
    let method_id = m.intern_string("push").0;
    append(
        m,
        reader,
        &[
            I::NewList {
                dst: Reg(1),
                capacity_hint: 2,
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(1),
            },
            I::LoadI {
                dst: Reg(3),
                value: 0,
            },
            I::GetE {
                dst: Reg(4),
                arr: Reg(0),
                idx: Reg(3),
            },
            I::RefLocal {
                dst: Reg(5),
                src: Reg(2),
            },
            I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            },
            I::CallM {
                method_id,
                dst: Reg(6),
                receiver: Reg(5),
                args: RegRange::new(Reg(4), 1),
            },
            I::Ret { value: Reg(2) },
        ],
    );
}

// Two distinct loans, a shared table and an integer in a single argument
// window. The counter yields zero trips, an early break or a real backedge.
// Use slots above bit 31 to cover both halves of the static mask.
fn paired_loop(ops: &mut List<I>, owner: &TypeRef, case: Case) {
    let mov = |dst, src| I::Mov { dst: Reg(dst), src: Reg(src) };
    let drop_table = || I::DropTyped { src: Reg(29), type_ref: owner.clone() };
    ops.extend([
        mov(6, 2),
        mov(7, 3),
        I::LoadI { dst: Reg(5), value: 0 },
        I::GetE { dst: Reg(30), arr: Reg(6), idx: Reg(5) },
        I::GetE { dst: Reg(13), arr: Reg(7), idx: Reg(5) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(17), a: Reg(30), b: Reg(13) },
        I::LoadI { dst: Reg(10), value: 1 },
        mov(28, 6),
        I::Call { dst: Reg(21), func_id: 1, args: RegRange::new(Reg(28), 1) },
        mov(29, 21),
    ]);
    let guard = ops.len();
    ops.push(I::TryBegin { handler_offset: 0 });
    let head = ops.len();
    ops.extend([
        I::CmpI { op: CompareOp::Lt, dst: Reg(31), a: Reg(30), b: Reg(13) },
        I::JmpNot { cond: Reg(31), offset: 0 },
        I::Ref { dst: Reg(31), src: Reg(29) },
        mov(32, 6),
        mov(33, 7),
        mov(34, 31),
        mov(35, 5),
        I::Call { dst: Reg(31), func_id: 4, args: RegRange::new(Reg(32), 4) },
        mov(17, 31),
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(30), a: Reg(30), b: Reg(10) },
        I::CmpI { op: CompareOp::Eq, dst: Reg(39), a: Reg(30), b: Reg(13) },
    ]);
    if matches!(case, Case::PairedSecondMove) {
        // Same source, distinct static writer. Never executed.
        ops.extend([
            I::LoadTrue { dst: Reg(37) },
            I::JmpIf { cond: Reg(37), offset: 2 },
            mov(33, 7),
        ]);
    }
    ops.push(I::JmpIf { cond: Reg(39), offset: 2 });
    ops.push(I::Jmp { offset: head as i32 - ops.len() as i32 });
    ops[head + 1] = I::JmpNot {
        cond: Reg(31),
        offset: (ops.len() - head - 1) as i32,
    };
    if matches!(case, Case::PairedReadAtExit | Case::PairedDropAtExit) {
        // The zero-trip edge and the early break join here. Neither a
        // read nor a generation change is valid on a conditional alias.
        ops.extend([
            I::LoadTrue { dst: Reg(37) },
            I::JmpIf { cond: Reg(37), offset: 2 },
            if matches!(case, Case::PairedReadAtExit) {
                mov(38, 33)
            } else {
                I::DropTyped { src: Reg(33), type_ref: bytes_ref() }
            },
        ]);
    }
    ops.extend([
        mov(39, 17),
        drop_table(),
        I::DropTyped { src: Reg(7), type_ref: bytes_ref() },
        I::DropTyped { src: Reg(6), type_ref: bytes_ref() },
        I::TryEnd,
        I::Jmp { offset: 3 },
    ]);
    ops[guard] = I::TryBegin { handler_offset: (ops.len() - guard) as i32 };
    ops.extend([drop_table(), I::RethrowException, I::Ret { value: Reg(39) }]);
}

pub(super) fn reader(m: &mut VbcModule, owner: &TypeRef, case: Case) {
    if matches!(case, Case::Local) {
        return;
    }
    let mut f = FunctionDescriptor::new(m.intern_string("index_of"));
    f.return_type = TypeRef::Concrete(TypeId::INT);
    if case.paired() {
        for (name, ty) in [
            ("left", bytes_ref()),
            ("right", bytes_ref()),
            ("table", borrowed(owner.clone())),
            ("index", TypeRef::Concrete(TypeId::INT)),
        ] {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref: ty,
                ..Default::default()
            });
        }
        return append(m, f, &[
            I::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(3) },
            I::GetE { dst: Reg(5), arr: Reg(1), idx: Reg(3) },
            I::GetE { dst: Reg(6), arr: Reg(2), idx: Reg(3) },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(7), a: Reg(6), b: Reg(5) },
            I::Ret { value: Reg(7) },
        ]);
    }
    for (name, ty) in [("needle", bytes_ref()), ("table", borrowed(owner.clone()))] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: ty,
            ..Default::default()
        });
    }
    let mut ops = List::from(vec![
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        I::GetE {
            dst: Reg(3),
            arr: Reg(0),
            idx: Reg(2),
        },
        I::GetE {
            dst: Reg(4),
            arr: Reg(1),
            idx: Reg(2),
        },
    ]);
    if matches!(case, Case::LeakingReader | Case::IntegerLeakingReader) {
        ops.extend([
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(5),
                a: Reg(3),
                b: Reg(4),
            },
            I::JmpIf {
                cond: Reg(5),
                offset: 2,
            },
            I::Ret { value: Reg(1) },
        ]);
    }
    ops.push(I::Ret { value: Reg(4) });
    append(m, f, &ops);
}

#[test]
fn a_shared_table_requires_one_publisher_and_no_late_aliases() {
    for case in [
        Case::Shared,
        Case::ReadAfterDrop,
        Case::Republish,
        Case::LeakingReader,
    ] {
        check(Mode::Private, case);
    }
}

#[test]
fn only_completed_detachment_can_restore_a_byte_loan() {
    for mode in [
        Mode::Private,
        Mode::NoResize,
        Mode::InspectInGlue,
        Mode::MutateAfterResize,
        Mode::ThrowAfterResize,
    ] {
        check(mode, Case::Local);
    }
}

#[test]
fn integer_loans_require_a_closed_suffix_and_fresh_facts() {
    for case in [
        Case::Integer,
        Case::Guarded,
        Case::BackIntoGuard,
        Case::BypassGuard,
        Case::HiddenGuardSlot,
        Case::StaleGuardValue,
        Case::IntegerReadAfterDrop,
        Case::IntegerRepublish,
        Case::IntegerLeakingReader,
        Case::IntegerEscapingReturn,
    ] {
        check(Mode::Private, case);
    }
    check(Mode::InspectInGlue, Case::Integer);
    check(Mode::MutateAfterResize, Case::Integer);
    check(Mode::ThrowAfterResize, Case::Integer);
}

#[test]
fn integer_exits_only_retire_loans_issued_and_closed_on_this_path() {
    let [ordinary, checked] = [false, true].map(|verified| {
        let mut vm = build(Mode::Private, verified, Some(Case::Guarded));
        // Reuse one image across all three paths. Skipping DropTyped
        // preserves the header and backing even after a previous success.
        for _ in 0..2 {
            for (left, right, result, allocs, frees, private_frees) in [
                ("", "+", 2, 0, 0, 0),
                ("*", "+", 85, 4, 1, 4),
                ("*", "*", 42, 4, 0, 2),
            ] {
                let args = [left, right].map(|s| Value::from_small_string(s).unwrap());
                let old = vm.state.heap.stats().clone();
                let value = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
                assert_eq!(value.try_as_i64(), Some(result));
                let stats = vm.state.heap.stats();
                assert_eq!(stats.total_allocs - old.total_allocs, allocs);
                assert_eq!(
                    stats.total_frees - old.total_frees,
                    if verified { private_frees } else { frees },
                    "{left:?} {right:?} verified={verified}"
                );
            }
        }
        vm.state.global_instruction_count
    });
    assert_eq!(ordinary, checked);
}

#[test]
fn optional_loop_copy_is_cleared_only_with_a_closed_reader() {
    for case in [
        Case::LoopCopy,
        Case::LoopOtherOrigin,
        Case::LoopExport,
        Case::Paired,
        Case::PairedSecondMove,
        Case::PairedReadAtExit,
        Case::PairedDropAtExit,
    ] {
        let [ordinary, checked] = [false, true].map(|verified| {
            let mut vm = build(Mode::Private, verified, Some(case));
            let closed = verified && matches!(case, Case::LoopCopy | Case::Paired);
            let mut steps = List::new();
            for (right, expected, copied) in [
                ("*", 84, false),
                ("+", 85, true),
                (",", 86, true),
                ("*", 84, false),
            ] {
                let args = ["*", right].map(|s| Value::from_small_string(s).unwrap());
                let before = vm.state.heap.stats().clone();
                let start = vm.state.global_instruction_count;
                let answer = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
                steps.push(vm.state.global_instruction_count - start);
                assert_eq!(answer.try_as_i64(), Some(expected));
                let stats = vm.state.heap.stats();
                assert_eq!(stats.total_allocs - before.total_allocs, 4);
                assert_eq!(
                    stats.total_frees - before.total_frees,
                    if closed { 4 } else { 1 },
                    "{case:?} {right:?} verified={verified}"
                );
                // RegisterFile::get can see the backing word after pop.
                let copies: &[(u16, u16)] = if case.paired() {
                    for reg in [6, 7] {
                        assert!(vm.state.registers.get(0, Reg(reg)).is_unit());
                    }
                    &[(32, 2), (33, 3)]
                } else {
                    &[(9, 2)]
                };
                for &(slot, source) in copies {
                    let value = vm.state.registers.get(0, Reg(slot));
                    if closed || !copied {
                        assert!(value.is_unit(), "{case:?} {right:?} r{slot}");
                    } else {
                        assert!(value.is_regular_ptr());
                        assert_eq!(value.to_bits(), vm.state.registers.get(0, Reg(source)).to_bits());
                    }
                }
            }
            assert!(steps[0] < steps[1] && steps[1] < steps[2]);
            steps
        });
        assert_eq!(ordinary, checked, "{case:?}");
    }
}

fn check(mode: Mode, case: Case) {
    let [ordinary, checked] = [false, true].map(|verified| {
        let mut vm = build(mode, verified, Some(case));
        let throwing = matches!(mode, Mode::ThrowAfterResize);
        let args = ["*", "+"].map(|s| Value::from_small_string(s).unwrap());
        for _ in 0..if throwing { 1 } else { 3 } {
            let old = vm.state.heap.stats().clone();
            let result = vm.execute_function_with_args(FunctionId(0), &args);
            if throwing {
                assert!(result.is_err());
            } else if case.integer() {
                assert_eq!(result.unwrap().try_as_i64(), Some(85), "{case:?}");
            } else {
                let value = result.unwrap();
                let object = vm
                    .state
                    .heap
                    .get_object(value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
                    .unwrap();
                let payload = Value::from_bits(u64::from_ne_bytes(
                    object.data_slice()[8..16].try_into().unwrap(),
                ));
                assert_eq!(payload.try_as_i64(), Some(85));
            }
            let stats = vm.state.heap.stats();
            assert_eq!(
                stats.total_allocs - old.total_allocs,
                if throwing || case.integer() { 4 } else { 5 }
            );
            // Normal typed drop always consumes the list header.
            // One backing and two descriptors require separate proofs.
            assert_eq!(
                stats.total_frees - old.total_frees,
                if verified
                    && matches!(mode, Mode::Private)
                    && matches!(
                        case,
                        Case::Local | Case::Shared | Case::Integer | Case::Guarded
                    )
                {
                    4
                } else {
                    1
                },
                "{mode:?} {case:?} verified={verified}"
            );
        }
        vm.state.global_instruction_count
    });
    assert_eq!(ordinary, checked, "{mode:?} {case:?}");
}
