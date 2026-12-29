//! Control-flow admission remains structural even for unreachable instructions.
use super::InstructionFlow;
use verum_common::List;
use verum_vbc::{
    Instruction as I, Reg, VbcModule,
    instruction::{ArithSubOpcode as Arithmetic, CompareOp},
};

fn flow(instructions: &[I]) -> crate::llvm::Result<InstructionFlow> {
    InstructionFlow::build(&VbcModule::new("flow".into()), instructions)
}

#[test]
fn callable_flow_retains_loop_inputs_across_receiver_witnesses_only_while_live() {
    use super::callable::Origin;
    use verum_vbc::{TypeId, TypeRef, instruction::RegRange};
    let int = TypeRef::Concrete(TypeId::INT);
    let signature = TypeRef::Function {
        params: vec![int.clone()],
        return_type: Box::new(TypeRef::Concrete(TypeId::BOOL)),
        is_async: false,
        contexts: Default::default(),
    };
    let module = VbcModule::new("callback_loop".into());
    let observe = |body: &[I]| {
        let graph = flow(body).unwrap();
        let origins = graph
            .callable_inputs(&module, body, &[(Reg(1), 0)], &[])
            .unwrap();
        origins.get(&(4, Reg(1))).cloned()
    };
    // A loop calls an unrelated method using a pending receiver declaration.
    // The comparator is neither an argument nor the receiver of that call.
    let body = [
        I::BindMethodReceiver {
            type_ref: int.clone(),
        },
        I::CallM {
            dst: Reg(2),
            receiver: Reg(0),
            method_id: 1,
            args: RegRange::new(Reg(3), 0),
        },
        I::TypeResource {
            dst: Reg(5),
            type_ref: signature.clone(),
        },
        I::Assert {
            cond: Reg(6),
            message_id: 0,
        },
        I::CallClosureTyped {
            dst: Reg(4),
            closure: Reg(1),
            args: RegRange::new(Reg(2), 1),
            type_ref: signature.clone(),
        },
        I::JmpIf {
            cond: Reg(4),
            offset: -5,
        },
        I::RetV,
    ];
    for binding in [
        body[0].clone(),
        I::BindProtocolReceiver {
            receiver: int.clone(),
            application: int.clone(),
        },
        I::SetCallWitness {
            type_args: vec![int.clone()],
        },
    ] {
        let mut changed = body.clone();
        changed[0] = binding;
        assert_eq!(observe(&changed).unwrap().as_slice(), &[Origin::Input(1)]);
    }
    for (pc, op) in [
        (
            1,
            I::CallM {
                dst: Reg(1),
                receiver: Reg(0),
                method_id: 1,
                args: RegRange::new(Reg(3), 0),
            },
        ),
        (
            1,
            I::CallM {
                dst: Reg(2),
                receiver: Reg(1),
                method_id: 1,
                args: RegRange::new(Reg(3), 0),
            },
        ),
        (
            1,
            I::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id: 1,
                args: RegRange::new(Reg(1), 1),
            },
        ),
        (
            2,
            I::TypeResource {
                dst: Reg(1),
                type_ref: signature.clone(),
            },
        ),
        (
            3,
            I::DropTyped {
                src: Reg(1),
                type_ref: signature,
            },
        ),
        (
            3,
            I::RefLocal {
                dst: Reg(5),
                src: Reg(1),
            },
        ),
        (3, I::TryBegin { handler_offset: 1 }),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert!(observe(&changed).is_none(), "mutation at {pc}");
    }
}

#[test]
fn a_terminal_instruction_has_no_normal_successor() {
    for terminal in [
        I::RetV,
        I::Ret { value: Reg(0) },
        I::Panic { message_id: 0 },
        I::PanicValue { message: Reg(0) },
        I::Unreachable,
        I::Throw { error: Reg(0) },
    ] {
        let flow = flow(&[terminal, I::Nop]).unwrap();
        assert_eq!(flow.reachable.as_slice(), &[true, false, false]);
        assert_eq!(flow.starts.as_slice(), &[0]);
        assert!(!flow.entry_is_target);
    }
}

#[test]
fn field_borrow_survives_only_along_paths_that_keep_its_register_or_a_copy() {
    let field = I::CbgrExtended {
        sub_op: verum_vbc::instruction::CbgrSubOpcode::RefField as u8,
        operands: vec![4, 0, 0],
    };
    for replacement in [
        I::LoadFalse { dst: Reg(4) },
        I::LoadTrue { dst: Reg(4) },
        I::LoadK { dst: Reg(4), const_id: 0 },
        I::LoadF { dst: Reg(4), value: 1.0 },
        I::LoadNil { dst: Reg(4) },
        I::BinaryI { op: verum_vbc::instruction::BinaryIntOp::Sub, dst: Reg(4), a: Reg(1), b: Reg(2) },
        I::UnaryI { op: verum_vbc::instruction::UnaryIntOp::Neg, dst: Reg(4), src: Reg(1) },
        I::Not { dst: Reg(4), src: Reg(1) },
        I::CmpI { dst: Reg(4), a: Reg(1), b: Reg(2), op: CompareOp::Eq },
        I::CmpU { dst: Reg(4), a: Reg(1), b: Reg(2), sub_op: verum_vbc::instruction::CmpSubOpcode::LtU },
        I::CmpF { dst: Reg(4), a: Reg(1), b: Reg(2), op: CompareOp::Eq },
        I::CvtIF { dst: Reg(4), src: Reg(1) },
        I::CvtFI { dst: Reg(4), src: Reg(1), mode: verum_vbc::instruction::FloatToIntMode::Trunc },
        I::CvtIC { dst: Reg(4), src: Reg(1) },
        I::CvtCI { dst: Reg(4), src: Reg(1) },
        I::CvtBI { dst: Reg(4), src: Reg(1) },
        I::CvtToI { dst: Reg(4), src: Reg(1) },
        I::CvtToF { dst: Reg(4), src: Reg(1) },
        I::New { dst: Reg(4), type_id: 515, field_count: 2 },
        I::NewG { dst: Reg(4), type_id: 515, type_args: vec![Reg(2)] },
        I::MakeVariant { dst: Reg(4), tag: 0, field_count: 0 },
        I::MakeVariantTyped { dst: Reg(4), type_id: 515, tag: 0, field_count: 0 },
        I::Unpack { dst_start: Reg(3), tuple: Reg(1), count: 2 },
        I::IterNext { dst: Reg(3), has_next: Reg(4), iter: Reg(1) },
        field.clone(),
    ] {
        let returns = I::Ret { value: Reg(4) };
        let killed = [field.clone(), replacement.clone(), returns.clone()];
        assert!(!super::field_borrow_needs_address(&killed, 0, Reg(4)).unwrap());

        let branch = [
            field.clone(), I::JmpIf { cond: Reg(0), offset: 2 },
            replacement.clone(), returns,
        ];
        assert!(super::field_borrow_needs_address(&branch, 0, Reg(4)).unwrap());

        let copy = [
            field.clone(), I::Mov { dst: Reg(5), src: Reg(4) },
            replacement.clone(), I::Ret { value: Reg(5) },
        ];
        assert!(super::field_borrow_needs_address(&copy, 0, Reg(4)).unwrap());

        // Semaphore.try_acquire_many shape (T5640): field borrow in r7 is passed
        // to a method call, then every downstream branch reuses r7 (via Sub or
        // LoadFalse) before moving r7 into the returned register.
        let try_acquire_shape = [
            I::CbgrExtended {
                sub_op: verum_vbc::instruction::CbgrSubOpcode::RefField as u8,
                operands: vec![7, 0, 0],
            },
            I::CallM {
                dst: Reg(3),
                receiver: Reg(7),
                method_id: 0,
                args: verum_vbc::instruction::RegRange::new(Reg(6), 1),
            },
            I::JmpNot { cond: Reg(2), offset: 3 },
            I::BinaryI { op: verum_vbc::instruction::BinaryIntOp::Sub, dst: Reg(7), a: Reg(8), b: Reg(1) },
            I::Ret { value: Reg(2) },
            I::LoadFalse { dst: Reg(7) },
            I::Mov { dst: Reg(17), src: Reg(7) },
            I::Ret { value: Reg(17) },
        ];
        assert!(
            !super::field_borrow_needs_address(&try_acquire_shape, 0, Reg(7)).unwrap(),
            "reused RefField register overwritten by Sub/LoadFalse must not demand slot address"
        );
    }
}

const EXTENDED_CONVERSIONS: [(Arithmetic, &[u8]); 9] = [
    (Arithmetic::SextI, &[8, 64]),
    (Arithmetic::ZextI, &[16, 32]),
    (Arithmetic::FptruncF, &[]),
    (Arithmetic::FpextF, &[]),
    (Arithmetic::IntTrunc, &[8]),
    (Arithmetic::F32ToBits, &[]),
    (Arithmetic::F32FromBits, &[]),
    (Arithmetic::F64ToBits, &[]),
    (Arithmetic::F64FromBits, &[]),
];

fn conversion(kind: Arithmetic, dst: Reg, src: Reg, tail: &[u8]) -> I {
    let mut operands = List::new().into();
    verum_vbc::encoding::encode_reg(dst, &mut operands);
    verum_vbc::encoding::encode_reg(src, &mut operands);
    operands.extend_from_slice(tail);
    I::ArithExtended { sub_op: kind.to_byte(), operands }
}

#[test]
fn extended_conversion_roles_are_exact_for_every_opcode() {
    use crate::llvm::array_storage::operands::{Assignment, Operands};
    use verum_common::Set;
    use verum_vbc::instruction::ArithCategory;

    let declared = (0..=u8::MAX)
        .filter_map(Arithmetic::from_byte)
        .filter(|op| op.meta().category == ArithCategory::TypeConversions);
    for kind in declared {
        assert!(EXTENDED_CONVERSIONS.iter().any(|(op, _)| *op == kind), "{kind:?}");
    }
    for (kind, tail) in EXTENDED_CONVERSIONS {
        assert_eq!(kind.meta().category, ArithCategory::TypeConversions);
        for (dst, src) in [(4, 1), (127, 128), (128, 127), (270, 257), (270, 270), (Reg::MAX, 0)] {
            let (dst, src) = (Reg(dst), Reg(src));
            let op = conversion(kind, dst, src, tail);
            let roles = Operands::for_returned_projection(&op).unwrap();
            assert!(matches!(roles.assignment, Assignment::Overwrite(r) if r == dst), "{op:?}");
            assert_eq!(roles.escapes.as_slice(), &[src], "{op:?}");
            assert!(!roles.preserves_slice_parameters(&Set::from_iter([src])), "{op:?}");
            assert!(!roles.preserves_slice_parameters(&Set::from_iter([dst])), "{op:?}");
            assert!(roles.preserves_slice_parameters(&Set::from_iter([Reg(2)])), "{op:?}");
            assert!(super::overwrites_register(&op, dst), "{op:?}");
            assert_eq!(super::overwrites_register(&op, src), src == dst, "{op:?}");
            assert!(!super::overwrites_register(&op, Reg(2)), "{op:?}");
            assert_eq!(
                Operands::float_truncation(&op),
                (kind == Arithmetic::FptruncF).then_some((dst, src))
            );
        }
    }
    // A matching byte count is insufficient to classify an unrelated unary op.
    let other = conversion(Arithmetic::CheckedNeg, Reg(4), Reg(1), &[]);
    assert!(Operands::scalar_conversion(&other).is_none());
}

#[test]
fn extended_conversion_rejects_malformed_registers_and_widths() {
    use crate::llvm::array_storage::operands::Operands;

    let reject = |op: I| {
        assert!(Operands::for_returned_projection(&op).is_none(), "{op:?}");
        assert!(!super::overwrites_register(&op, Reg(4)), "{op:?}");
        let body = [op, I::Ret { value: Reg(4) }];
        assert!(super::register_reaches_return(&body, 0, Reg(4)).unwrap(), "{body:?}");
    };
    for (kind, tail) in EXTENDED_CONVERSIONS {
        for raw in [vec![], vec![0x81], vec![4], vec![4, 0x81]] {
            reject(I::ArithExtended { sub_op: kind.to_byte(), operands: raw });
        }
        // Nonminimal and out-of-range encodings of each operand.
        for mut raw in [
            vec![0x80, 4, 1], vec![4, 0x80, 1], vec![0xc0, 0, 1], vec![4, 0xc0, 0],
        ] {
            raw.extend_from_slice(tail);
            reject(I::ArithExtended { sub_op: kind.to_byte(), operands: raw });
        }
        let mut trailing = conversion(kind, Reg(4), Reg(257), tail);
        if let I::ArithExtended { operands, .. } = &mut trailing {
            operands.push(0);
        }
        reject(trailing);
    }
    for kind in [Arithmetic::SextI, Arithmetic::ZextI] {
        for tail in [&[][..], &[16], &[0, 64], &[7, 64], &[8, 0], &[16, 128], &[64, 16]] {
            reject(conversion(kind, Reg(4), Reg(1), tail));
        }
        for width in [8, 16, 32, 64] {
            let op = conversion(kind, Reg(4), Reg(1), &[width, width]);
            assert!(super::overwrites_register(&op, Reg(4)), "{op:?}");
        }
    }
    for tail in [&[][..], &[0], &[65], &[255]] {
        reject(conversion(Arithmetic::IntTrunc, Reg(4), Reg(1), tail));
    }
    for width in [1, 64] {
        let op = conversion(Arithmetic::IntTrunc, Reg(4), Reg(1), &[width]);
        assert!(super::overwrites_register(&op, Reg(4)), "{op:?}");
    }
}

#[test]
fn extended_conversion_kills_only_the_replaced_borrow_on_each_path() {
    use super::{SlotAddressFate, caller_slot_address_fate, field_borrow_needs_address};
    use verum_vbc::instruction::{CbgrSubOpcode, RegRange};

    let field = I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefField.to_byte(),
        operands: vec![4, 0, 0],
    };
    let call = I::Call { dst: Reg(4), func_id: 0, args: RegRange::new(Reg(0), 0) };
    let branch = I::JmpIf { cond: Reg(2), offset: 2 };
    let ret = I::Ret { value: Reg(4) };
    for (kind, tail) in EXTENDED_CONVERSIONS {
        let write = |dst| conversion(kind, Reg(dst), Reg(1), tail);
        let fate = |op| caller_slot_address_fate(&[call.clone(), op, ret.clone()], 0, Reg(4));
        assert_eq!(fate(write(4)), SlotAddressFate::Dropped, "{kind:?}");
        assert_eq!(fate(write(3)), SlotAddressFate::Returned, "{kind:?}");
        let direct = [field.clone(), write(4), ret.clone()];
        assert!(!field_borrow_needs_address(&direct, 0, Reg(4)).unwrap(), "{kind:?}");

        // The variant register is reusable as a scalar. No caller should
        // receive an address solely because the same register reaches Ret.
        let escapes = |suffix: &[I]| {
            let mut body = List::from_iter([
                field.clone(),
                I::MakeVariant { dst: Reg(6), tag: 0, field_count: 1 },
                I::SetVariantData { variant: Reg(6), field: 0, value: Reg(4) },
            ]);
            body.extend_from_slice(suffix);
            field_borrow_needs_address(&body, 0, Reg(4)).unwrap()
        };
        let returned = I::Ret { value: Reg(6) };
        assert!(!escapes(&[write(6), returned.clone()]), "{kind:?}");
        assert!(escapes(&[write(3), returned.clone()]), "{kind:?}");
        assert!(escapes(&[branch.clone(), write(6), returned.clone()]), "{kind:?}");
        assert!(!escapes(&[
            write(6), I::JmpIf { cond: Reg(2), offset: -1 }, returned.clone(),
        ]), "{kind:?}");
        assert!(!escapes(&[
            I::JmpIf { cond: Reg(2), offset: 3 }, write(6), I::Jmp { offset: 2 },
            write(6), returned,
        ]), "{kind:?}");
        assert!(escapes(&[
            I::Mov { dst: Reg(5), src: Reg(6) }, write(6), I::Ret { value: Reg(5) },
        ]), "{kind:?}");
    }
}

#[test]
fn field_borrow_analysis_limits_many_simultaneous_aliases() {
    let mut body = List::from_iter([I::CbgrExtended {
        sub_op: verum_vbc::instruction::CbgrSubOpcode::RefField as u8,
        operands: vec![1, 0, 0],
    }]);
    for dst in 2..802 {
        body.push(I::Mov { dst: Reg(dst), src: Reg(1) });
    }
    body.push(I::RetV);
    let err = super::field_borrow_needs_address(&body, 0, Reg(1)).unwrap_err();
    assert!(err.to_string().contains("native field-borrow analysis limit"));
}

mod variant_scalar_flow {
    use super::super::scalars::ScalarClass;
    use super::{I, InstructionFlow, List, Reg, VbcModule};
    use verum_common::{Map, Set};
    use verum_vbc::instruction::UnaryFloatOp;

    fn payload(dst: u16) -> I {
        I::GetVariantData {
            dst: Reg(dst),
            variant: Reg(0),
            field: 0,
        }
    }

    fn absolute(reg: u16) -> I {
        I::UnaryF {
            op: UnaryFloatOp::Abs,
            dst: Reg(reg),
            src: Reg(reg),
        }
    }

    fn float_extractions(body: &[I]) -> List<usize> {
        let module = VbcModule::new("scalar_flow".into());
        let graph = InstructionFlow::build(&module, body).unwrap();
        let inputs = graph
            .scalar_inputs(&module, body, &Set::new(), &Map::new())
            .unwrap();
        body.iter()
            .enumerate()
            .filter_map(|(pc, op)| {
                (matches!(op, I::GetVariantData { .. })
                    && inputs.get(&pc) == Some(&ScalarClass::Float))
                .then_some(pc)
            })
            .collect()
    }

    #[test]
    fn a_payload_copy_must_reach_the_projection_on_every_path() {
        let module = VbcModule::new("typed_variant".into());
        let mut parameters = Map::new();
        parameters.insert(Reg(0), ScalarClass::Integer);
        let mut body = [
            I::Mov { dst: Reg(1), src: Reg(0) },
            I::JmpIf { cond: Reg(3), offset: 2 },
            I::Mov { dst: Reg(1), src: Reg(2) },
            I::GetVariantData { dst: Reg(1), variant: Reg(1), field: 0 },
            I::RetV,
        ];
        let projected = |body: &[I]| {
            InstructionFlow::build(&module, body)
                .unwrap()
                .scalar_inputs(&module, body, &Set::new(), &parameters)
                .unwrap()
                .get(&3)
                .copied()
        };
        assert!(projected(&body).is_none());
        body[2] = I::Mov { dst: Reg(1), src: Reg(0) };
        assert!(projected(&body) == Some(ScalarClass::Integer));
    }

    #[test]
    fn independent_floats_do_not_exhaust_the_payload_queue() {
        // Without pruning, each use walks past 599 unrelated instructions
        // to reach its own load. Only the last use can see a payload.
        let mut body = List::from_iter([payload(1), payload(2)]);
        for r in 3..603 {
            body.push(I::LoadF {
                dst: Reg(r),
                value: 1.25,
            });
        }
        for r in 3..603 {
            body.push(absolute(r));
        }
        body.push(absolute(2));
        body.push(I::RetV);
        assert_eq!(float_extractions(&body).as_slice(), &[1]);
    }

    #[test]
    fn backedge_preserves_a_copy_until_its_own_slot_is_overwritten() {
        // Only the backedge carries the extracted value to the loop head.
        let mut body = [
            I::LoadF {
                dst: Reg(1),
                value: 0.0,
            },
            absolute(1),
            I::JmpIf {
                cond: Reg(3),
                offset: 6,
            },
            payload(2),
            I::Mov {
                dst: Reg(1),
                src: Reg(2),
            },
            I::LoadI {
                dst: Reg(2),
                value: 7,
            },
            I::Nop,
            I::Jmp { offset: -6 },
            I::RetV,
        ];
        assert_eq!(float_extractions(&body).as_slice(), &[3]);
        body[6] = I::LoadF {
            dst: Reg(1),
            value: 1.0,
        };
        assert!(float_extractions(&body).is_empty());
    }

    #[test]
    fn handler_resets_incoming_payloads_but_preserves_local_evidence() {
        let mut body = [
            payload(1),
            payload(2),
            I::TryBegin { handler_offset: 4 },
            absolute(1),
            I::TryEnd,
            I::RetV,
            absolute(2),
            payload(4),
            absolute(4),
            I::RetV,
        ];
        assert_eq!(float_extractions(&body).as_slice(), &[0, 7]);

        // The same graph with an ordinary branch preserves r2 on that edge.
        body[2] = I::JmpIf {
            cond: Reg(3),
            offset: 4,
        };
        body[4] = I::Nop;
        assert_eq!(float_extractions(&body).as_slice(), &[0, 1, 7]);
    }
}

#[test]
fn word_width_requires_a_word_on_every_loop_and_recovery_edge() {
    use verum_common::Set;
    use verum_vbc::instruction::UnaryIntOp;
    use verum_vbc::module::Constant;

    let mut module = VbcModule::new("integer_flow".into());
    module.constants.push(Constant::Int128 { raw: 1 << 100, signed: false });
    let word = I::LoadI { dst: Reg(2), value: -2 };
    let wide = I::LoadK { dst: Reg(2), const_id: 0 };
    let use_value = I::UnaryI { op: UnaryIntOp::Neg, dst: Reg(3), src: Reg(2) };
    let words_at = |body: &[I]| {
        InstructionFlow::build(&module, body).unwrap()
            .integer_word_inputs(&module, body, Set::new(), Set::new(), &Set::from_iter([2])).unwrap()
    };
    for (producer, word_expected) in [(word.clone(), true), (wide, false)] {
        let backedge = [
            word.clone(), use_value.clone(), I::JmpNot { cond: Reg(0), offset: 3 },
            producer, I::Jmp { offset: -3 }, I::RetV,
        ];
        let plan = words_at(&backedge)[&1];
        assert_eq!(plan.words[0] == Some(Reg(2)), word_expected);
        assert_eq!(plan.conditional[0] == Some(Reg(2)), !word_expected);
    }
    let opaque_write = [
        word.clone(),
        I::Call { dst: Reg(4), func_id: 0, args: verum_vbc::instruction::RegRange::new(Reg(0), 1) },
        use_value.clone(),
        I::RetV,
    ];
    assert!(!words_at(&opaque_write).contains_key(&2));
    let recovery = [
        word, I::TryBegin { handler_offset: 3 }, use_value.clone(), I::RetV, use_value, I::RetV,
    ];
    let facts = words_at(&recovery);
    assert!(facts.contains_key(&2));
    assert!(!facts.contains_key(&4));
}

#[test]
fn recovery_and_conditional_edges_keep_both_possible_successors() {
    for branch in [
        I::TryBegin { handler_offset: 3 },
        I::JmpIf {
            cond: Reg(0),
            offset: 3,
        },
        I::JmpNot {
            cond: Reg(0),
            offset: 3,
        },
        I::JmpCmp {
            op: CompareOp::Lt,
            a: Reg(0),
            b: Reg(1),
            offset: 3,
        },
    ] {
        let flow = flow(&[branch, I::RetV, I::Nop, I::RetV]).unwrap();
        assert_eq!(flow.reachable.as_slice(), &[true, true, false, true, false]);
        assert!(flow.starts.contains(&1));
        assert!(flow.starts.contains(&3));
    }
}

#[test]
fn switches_visit_only_their_case_and_default_successors() {
    let flow = flow(&[
        I::Switch {
            value: Reg(0),
            default_offset: 4,
            cases: vec![(7, 2)],
        },
        I::Nop,
        I::RetV,
        I::Nop,
        I::RetV,
    ])
    .unwrap();
    assert_eq!(
        flow.reachable.as_slice(),
        &[true, false, true, false, true, false]
    );
    assert!(flow.starts.contains(&2));
    assert!(flow.starts.contains(&4));
}

#[test]
fn backward_edges_finish_without_recursion_or_revisiting_nodes() {
    let cycle = flow(&[I::Nop, I::Jmp { offset: -1 }, I::Nop]).unwrap();
    assert!(cycle.entry_is_target);
    assert_eq!(cycle.reachable.as_slice(), &[true, true, false, false]);
    let mut body = List::new();
    body.resize(100_000, I::Nop);
    body.push(I::Jmp { offset: -100_000 });
    let flow = flow(body.as_slice()).unwrap();
    assert_eq!(
        flow.reachable.iter().filter(|value| **value).count(),
        body.len()
    );
    assert!(!flow.reachable[body.len()]);
}

#[test]
fn invalid_targets_are_rejected_even_after_a_terminal_instruction() {
    for branch in [
        I::Jmp { offset: -2 },
        I::JmpIf {
            cond: Reg(0),
            offset: 2,
        },
        I::JmpNot {
            cond: Reg(0),
            offset: i32::MAX,
        },
        I::JmpCmp {
            op: CompareOp::Eq,
            a: Reg(0),
            b: Reg(1),
            offset: i32::MIN,
        },
        I::TryBegin { handler_offset: 2 },
        I::Switch {
            value: Reg(0),
            default_offset: 0,
            cases: vec![(7, 2)],
        },
    ] {
        let error = flow(&[I::RetV, branch]).err().unwrap();
        assert!(
            error
                .to_string()
                .contains("control-flow target is outside the function"),
            "{error}"
        );
    }
}

#[test]
fn array_projections_require_one_live_allocation_on_every_path() {
    use verum_vbc::{array_storage::ArrayResultFact, instruction::{CbgrSubOpcode, MemSubOpcode, RegRange}};
    let allocate = I::MemExtended {
        sub_op: MemSubOpcode::NewTypedArray as u8,
        operands: vec![10, 1, 4, 2],
    };
    let read = |src: u8| I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefSlice as u8,
        operands: vec![18, src, 2, 1, 4, 1],
    };
    let origin = |middle: &[I], register: u8| {
        let mut body = List::from_iter([
            I::LoadI { dst: Reg(1), value: 7 },
            I::LoadI { dst: Reg(2), value: 0 },
            allocate.clone(),
            I::Mov { dst: Reg(11), src: Reg(10) },
        ]);
        body.extend_from_slice(middle);
        let pc = body.len();
        body.push(read(register));
        body.push(I::RetV);
        flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap().0.get(&pc).copied()
    };
    let geometry = ArrayResultFact::Packed { width: 4, float: false, count: 7 };
    let addressed = |local| I::LocalStorage {
        local,
        type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::U8),
    };
    assert_eq!(origin(&[addressed(Reg(8))], 11), Some((Reg(11), Some(geometry))));
    assert_eq!(origin(&[addressed(Reg(10))], 11), Some((Reg(11), None)));
    let aggregate = [
        I::New { dst: Reg(14), type_id: 42, field_count: 1 },
        I::MakeVariantTyped { dst: Reg(15), type_id: 43, tag: 1, field_count: 1 },
        I::SetVariantData { variant: Reg(15), field: 0, value: Reg(14) },
        I::GetVariantData { dst: Reg(16), variant: Reg(15), field: 0 },
        I::GetF { dst: Reg(17), obj: Reg(16), field_idx: 0 },
        I::IsVar { dst: Reg(16), value: Reg(15), tag: 1 },
        I::JmpIf { cond: Reg(16), offset: 2 },
        I::Panic { message_id: 0 },
    ];
    assert_eq!(origin(&aggregate, 11), Some((Reg(11), Some(geometry))));
    let spawn = |source| I::Spawn {
        dst: Reg(19), func_id: 42, lexical_types: vec![], args: RegRange::new(Reg(source), 1),
    };
    let asynchronous = [
        I::Unpack { dst_start: Reg(13), tuple: Reg(0), count: 2 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: vec![15, 1] },
        I::ListPush { list: Reg(15), val: Reg(13) },
        spawn(14), I::AsyncYield, I::Await { dst: Reg(17), task: Reg(19) },
        I::Assert { cond: Reg(17), message_id: 0 },
    ];
    assert_eq!(origin(&asynchronous, 11), Some((Reg(11), Some(geometry))));
    let unpack = I::Unpack { dst_start: Reg(10), tuple: Reg(0), count: 2 };
    assert_eq!(origin(&[unpack], 11), None);
    let overflow = I::Unpack { dst_start: Reg(u16::MAX), tuple: Reg(0), count: 2 };
    assert_eq!(origin(&[overflow], 11), None);
    let branch = I::JmpIf { cond: Reg(0), offset: 3 };
    let opaque = |reg| I::Call { dst: Reg(19), func_id: 42, args: RegRange { start: Reg(reg), count: 1 } };
    let receiver = I::BindMethodReceiver { type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT) };
    assert_eq!(origin(&[receiver.clone(), opaque(14)], 11), Some((Reg(11), Some(geometry))));
    assert_eq!(origin(&[receiver, opaque(10)], 11), Some((Reg(11), None)));
    // A projected element view may escape. It gives the callee no address
    // through which it could replace the local array handle.
    assert_eq!(origin(&[read(11), opaque(18), I::JmpIf { cond: Reg(0), offset: -2 }], 11),
        Some((Reg(11), Some(geometry))));
    assert_eq!(origin(&[branch.clone(), I::DropRef { src: Reg(10) }, I::RetV], 11),
        Some((Reg(11), Some(geometry))));
    let mut alternatives = List::from_iter([
        branch, I::Mov { dst: Reg(12), src: Reg(11) }, I::Jmp { offset: 2 },
        I::LoadUnit { dst: Reg(12) },
    ]);
    assert_eq!(origin(&alternatives, 12), Some((Reg(12), None)));
    alternatives.push(I::DropRef { src: Reg(12) });
    assert_eq!(origin(&alternatives, 11), Some((Reg(11), None)));
    for exposure in [
        I::DropRef { src: Reg(10) },
        I::RefMut { dst: Reg(14), src: Reg(11) },
        I::SetF { obj: Reg(14), field_idx: 0, value: Reg(10) },
        I::SetVariantData { variant: Reg(15), field: 0, value: Reg(11) },
        I::ListPush { list: Reg(14), val: Reg(10) }, spawn(10),
        opaque(10),
    ] {
        assert_eq!(origin(&[exposure], 11), Some((Reg(11), None)));
    }
}

#[test]
fn a_reused_byte_allocation_requires_the_actual_private_receiver_slot() {
    use verum_vbc::instruction::{CbgrSubOpcode, MemSubOpcode, RegRange};
    let call = |count| I::CallM {
        dst: Reg(0), receiver: Reg(7), method_id: 31, args: RegRange::new(Reg(7), count),
    };
    let mut body = [
        call(0),
        I::DropRef { src: Reg(7) },
        I::LoadI { dst: Reg(1), value: 4 },
        I::LoadI { dst: Reg(2), value: 0 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![7, 1, 2] },
        I::Mov { dst: Reg(9), src: Reg(7) },
        I::IterNext { dst: Reg(6), has_next: Reg(12), iter: Reg(3) },
        I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![15, 9, 2, 1, 1, 1] },
        I::RetV,
    ];
    let (inputs, slots) = flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap();
    assert!(inputs[&7].1.is_some());
    assert_eq!(slots.len(), 1);
    assert!(slots.contains(&(0, Reg(7))));
    for (pc, changed) in [
        (0, call(1)), // independently passed as an argument
        (1, I::Ref { dst: Reg(5), src: Reg(7) }),
        (6, call(0)), // reached the new allocation
        (6, I::IterNext { dst: Reg(9), has_next: Reg(12), iter: Reg(3) }),
        (6, I::IterNext { dst: Reg(6), has_next: Reg(9), iter: Reg(3) }),
    ] {
        let old = std::mem::replace(&mut body[pc], changed);
        let (inputs, slots) = flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap();
        assert!(inputs.get(&7).is_none_or(|(_, shape)| shape.is_none()), "{body:?}");
        assert!(slots.is_empty());
        body[pc] = old;
    }
}

#[test]
fn packed_owner_survives_only_an_independent_capture_free_callback() {
    use verum_vbc::{TypeId, TypeRef, array_storage::ArrayResultFact, instruction::{CbgrSubOpcode, MemSubOpcode}};
    let mut body = [
        I::LoadI { dst: Reg(1), value: 128 },
        I::LoadI { dst: Reg(3), value: 0 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![2, 1, 3] },
        I::Mov { dst: Reg(4), src: Reg(2) },
        I::TryBegin { handler_offset: 6 },
        I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![9, 4, 3, 1, 1] },
        I::NewClosure {
            dst: Reg(9), func_id: 1, captures: vec![], owns_captures: false,
            capture_types: Some(vec![]), lexical_types: vec![],
        },
        I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![6, 4, 3, 1, 1, 1] },
        I::TryEnd,
        I::RetV,
        I::DropTyped { src: Reg(4), type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)), length: 128,
        } },
        I::RethrowException,
    ];
    let expected = (Reg(4), Some(ArrayResultFact::Packed { width: 1, float: false, count: 128 }));
    let check = |ops: &[I], preserved| {
        let flow = flow(ops).unwrap();
        assert!(flow.reachable[7]);
        let inputs = flow.packed_projections(ops, &Default::default()).unwrap().0;
        assert_eq!(inputs.get(&5), Some(&expected));
        assert_eq!(inputs.get(&7) == Some(&expected), preserved);
    };
    check(&body, true);
    if let I::NewClosure { dst, .. } = &mut body[6] {
        *dst = Reg(4);
    }
    check(&body, false);
    if let I::NewClosure { dst, captures, capture_types, .. } = &mut body[6] {
        *dst = Reg(9);
        captures.push(Reg(4));
        *capture_types = Some(vec![Some(TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)), length: 128,
        })]);
    }
    check(&body, false);
}

#[test]
fn generic_comparison_preserves_only_unrelated_packed_slices_at_a_join() {
    use verum_vbc::{array_storage::ArrayResultFact, instruction::{CbgrSubOpcode, MemSubOpcode}};
    let compare = |eq, dst, a, b| I::CmpG {
        eq, dst: Reg(dst), a: Reg(a), b: Reg(b), protocol_id: 0,
    };
    let projected = |op| {
        let body = [
            I::LoadI { dst: Reg(0), value: 4 },
            I::LoadI { dst: Reg(1), value: 0 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![2, 0, 1] },
            I::Mov { dst: Reg(6), src: Reg(2) },
            I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![5, 6, 1, 0, 1] },
            I::JmpNot { cond: Reg(7), offset: 2 },
            op,
            I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![8, 6, 1, 0, 1] },
            I::RetV,
        ];
        let (inputs, _) = flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap();
        let packed = ArrayResultFact::Packed { width: 1, float: false, count: 4 };
        assert_eq!(inputs.get(&4), Some(&(Reg(6), Some(packed))));
        inputs.get(&7).copied()
    };
    let packed = ArrayResultFact::Packed { width: 1, float: false, count: 4 };
    for eq in [true, false] {
        assert_eq!(projected(compare(eq, 9, 10, 11)), Some((Reg(6), Some(packed))));
        for op in [
            compare(eq, 9, 2, 11),  // left input aliases the owner
            compare(eq, 9, 10, 6),  // right input is the source
            compare(eq, 6, 10, 11), // one predecessor replaces the source
            compare(eq, 2, 2, 11),  // read the old alias before overwriting it
        ] {
            assert_eq!(projected(op), Some((Reg(6), None)));
        }
    }
}

#[test]
fn a_rethrow_only_owner_cleanup_preserves_the_normal_packed_projection() {
    use verum_vbc::{TypeId, TypeRef, array_storage::ArrayResultFact, instruction::{CbgrSubOpcode, MemSubOpcode}};
    let mut body = [
        I::LoadI { dst: Reg(1), value: 7 },
        I::LoadI { dst: Reg(2), value: 0 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![3, 1, 2] },
        I::TryBegin { handler_offset: 4 },
        I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![6, 3, 2, 1, 1, 1] },
        I::TryEnd,
        I::RetV,
        I::DropTyped { src: Reg(5), type_ref: TypeRef::Concrete(TypeId::TEXT) },
        I::RethrowException,
    ];
    let known = flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap().0;
    assert_eq!(known.get(&4), Some(&(Reg(3), Some(ArrayResultFact::Packed { width: 1, float: false, count: 7 }))));
    body[8] = I::RetV;
    assert!(flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap().0.is_empty());
}

#[test]
fn lexical_context_cleanup_uses_reachable_paths() {
    let provide = I::CtxProvide { ctx_type: 1, value: Reg(0), body_offset: 0 };
    let early = [
        provide.clone(), I::JmpIf { cond: Reg(0), offset: 3 }, I::CtxEnd,
        I::RetV, I::CtxEnd, I::RetV, I::CtxEnd,
    ];
    flow(&early).unwrap().check_context_scopes(&early).unwrap();
    let loop_body = [
        provide.clone(), I::JmpIf { cond: Reg(0), offset: 2 },
        I::Jmp { offset: -1 }, I::CtxEnd, I::RetV,
    ];
    flow(&loop_body).unwrap().check_context_scopes(&loop_body).unwrap();

    let underflow = [I::CtxEnd, I::RetV];
    let err = flow(&underflow).unwrap().check_context_scopes(&underflow).unwrap_err();
    assert!(err.to_string().contains("without a reachable CtxProvide"));
    let other = I::CtxProvide { ctx_type: 2, value: Reg(0), body_offset: 0 };
    let join = [
        I::JmpIf { cond: Reg(0), offset: 3 }, provide,
        I::Jmp { offset: 2 }, other, I::CtxEnd, I::RetV,
    ];
    let err = flow(&join).unwrap().check_context_scopes(&join).unwrap_err();
    assert!(err.to_string().contains("incompatible lexical context scopes"));
}

#[test]
fn an_opaque_operation_only_blocks_projections_it_can_reach() {
    use verum_vbc::{array_storage::ArrayResultFact, instruction::{CbgrSubOpcode, MemSubOpcode}};
    let project = I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: vec![6, 3, 2, 1, 1, 1],
    };
    // This invalid register range cannot be given a decoded operand role.
    let opaque = I::Unpack { dst_start: Reg(u16::MAX), tuple: Reg(4), count: 2 };
    let inputs = |tail: &[I]| {
        let mut body = List::from_iter([
            I::LoadI { dst: Reg(1), value: 4 },
            I::LoadI { dst: Reg(2), value: 0 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![3, 1, 2] },
        ]);
        body.extend_from_slice(tail);
        body.push(I::RetV);
        flow(&body).unwrap().packed_projections(&body, &Default::default()).unwrap().0
    };
    let known = inputs(&[project.clone(), opaque.clone(), project.clone()]);
    let bytes = ArrayResultFact::Packed { width: 1, float: false, count: 4 };
    assert_eq!(known.get(&3), Some(&(Reg(3), Some(bytes))));
    assert!(!known.contains_key(&5));

    let jump = |offset| I::JmpIf { cond: Reg(0), offset };
    assert!(inputs(&[project.clone(), opaque.clone(), jump(-2)]).is_empty());
    assert!(inputs(&[jump(2), opaque.clone(), project.clone()]).is_empty());
    let separate = inputs(&[jump(3), opaque, I::RetV, project]);
    assert_eq!(separate.get(&6), Some(&(Reg(3), Some(bytes))));
}

#[test]
fn list_ownership_tracks_every_path_to_the_actual_container_read() {
    use super::byte_lists::Obligation;
    use verum_vbc::instruction::{MemSubOpcode, RegRange};
    let prefix = [
        I::LoadI {
            dst: Reg(0),
            value: 4,
        },
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: vec![2, 0, 1],
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteList.to_byte(),
            operands: vec![3, 0],
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
    ];
    let borrow = I::RefLocal {
        dst: Reg(5),
        src: Reg(4),
    };
    let pass = I::Mov {
        dst: Reg(6),
        src: Reg(5),
    };
    let call = I::Call {
        dst: Reg(7),
        func_id: 10,
        args: RegRange::new(Reg(6), 1),
    };
    let load = I::Len {
        dst: Reg(7),
        arr: Reg(4),
        type_hint: 1,
    };
    let branch = |offset| I::JmpIf {
        cond: Reg(1),
        offset,
    };
    let read = |tail: &[I]| {
        let mut body = List::from_iter(prefix.clone());
        body.extend_from_slice(tail);
        body.push(load.clone());
        body.push(I::RetV);
        flow(&body).unwrap().byte_list_inputs(&body).unwrap()
    };
    let (_, required) = read(&[borrow.clone(), pass.clone(), call.clone()]).unwrap();
    assert!(required.contains(&Obligation::Slot(5, Reg(5))));
    assert!(required.contains(&Obligation::Forward {
        pc: 7,
        source: Reg(6),
        index: 0,
        carrier: Reg(4)
    }));

    let replace = I::Mov {
        dst: Reg(4),
        src: Reg(2),
    };
    let store = I::DerefMut {
        ref_reg: Reg(5),
        value: Reg(2),
    };
    assert!(read(&[replace.clone()]).is_none());
    assert!(read(&[branch(2), replace.clone()]).is_none());
    assert!(read(&[load.clone(), replace, branch(-2)]).is_none());
    assert!(read(&[borrow.clone(), branch(2), store]).is_none());
    assert!(read(&[I::DropRef { src: Reg(3) }]).is_none());
    // A later worklist visit may bring another representation into the
    // argument register. Neither incoming ordering authorizes substitution.
    for other in [
        I::Mov {
            dst: Reg(6),
            src: Reg(2),
        },
        I::LoadUnit { dst: Reg(6) },
    ] {
        assert!(
            read(&[
                borrow.clone(),
                branch(3),
                pass.clone(),
                I::Jmp { offset: 2 },
                other.clone(),
                call.clone()
            ])
            .is_none()
        );
        assert!(
            read(&[
                borrow.clone(),
                branch(3),
                other,
                I::Jmp { offset: 2 },
                pass.clone(),
                call.clone()
            ])
            .is_none()
        );
    }
    let indirect = I::CallClosure {
        dst: Reg(7),
        closure: Reg(1),
        args: RegRange::new(Reg(6), 1),
    };
    assert!(read(&[borrow.clone(), pass.clone(), indirect.clone()]).is_none());
    let expose = I::SetF {
        obj: Reg(2),
        field_idx: 0,
        value: Reg(6),
    };
    assert!(read(&[borrow, pass, expose.clone()]).is_none());
    for forbidden in [indirect, expose, I::Ret { value: Reg(6) }] {
        let body = [
            I::Mov {
                dst: Reg(6),
                src: Reg(0),
            },
            forbidden,
            I::RetV,
        ];
        assert!(
            flow(&body)
                .unwrap()
                .forwarded_list_uses(&body, Reg(0), false)
                .unwrap()
                .is_none()
        );
    }
}
#[test]
fn list_source_receiver_only_preserves_selected_object_operations() {
    use super::byte_lists::Obligation;
    use verum_vbc::instruction::RegRange;
    let accepted = |ops: &[I], receiver| {
        flow(ops)
            .unwrap()
            .forwarded_list_uses(ops, Reg(0), receiver)
            .unwrap()
    };
    let read = I::GetF {
        dst: Reg(3),
        obj: Reg(0),
        field_idx: 0,
    };
    let update = I::SetF {
        obj: Reg(0),
        field_idx: 0,
        value: Reg(2),
    };
    let nested = I::CallM {
        dst: Reg(4),
        receiver: Reg(0),
        method_id: 77,
        args: RegRange::new(Reg(2), 1),
    };
    let operations = [read.clone(), update.clone(), nested.clone(), I::RetV];
    let proof =
        accepted(&operations, true).expect("track the selected method and its nested receiver");
    assert!(proof.contains(&Obligation::Receiver {
        pc: 2,
        source: Reg(0),
        carrier: Reg(0),
        slot: false
    }));
    assert!(
        accepted(&operations, false).is_none(),
        "no receiver evidence"
    );
    for forbidden in [
        I::Mov {
            dst: Reg(0),
            src: Reg(2),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(0),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 1,
            value: Reg(2),
        },
        I::GetF {
            dst: Reg(2),
            obj: Reg(0),
            field_idx: 2,
        },
        I::RefLocal {
            dst: Reg(2),
            src: Reg(0),
        },
        I::DropTyped {
            src: Reg(0),
            type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::LIST),
        },
        I::CallM {
            dst: Reg(4),
            receiver: Reg(0),
            method_id: 77,
            args: RegRange::new(Reg(0), 1),
        },
        I::Ret { value: Reg(0) },
    ] {
        let variant = [
            read.clone(),
            I::JmpNot {
                cond: Reg(2),
                offset: 2,
            },
            forbidden.clone(),
            nested.clone(),
            I::RetV,
        ];
        assert!(accepted(&variant, true).is_none(), "{forbidden:?}");
    }
}

#[test]
fn list_slot_storage_rejects_address_leaks_and_malformed_operands() {
    use verum_vbc::instruction::MemSubOpcode as Mem;
    let accepted = |code: Mem, operands| {
        let body = [
            I::MemExtended {
                sub_op: code.to_byte(),
                operands,
            },
            I::RetV,
        ];
        flow(&body)
            .unwrap()
            .forwarded_list_uses(&body, Reg(0), false)
            .unwrap()
            .is_some()
    };
    for (code, valid) in [
        (Mem::ListStorageStride, vec![1, 0]),
        (Mem::ListStorageRead, vec![1, 0, 2]),
        (Mem::ListStorageResize, vec![1, 0, 2]),
        (Mem::ListStorageWrite, vec![1, 0, 2, 3]),
    ] {
        assert!(accepted(code, valid.clone()));
        let mut truncated = valid.clone();
        truncated.pop();
        assert!(!accepted(code, truncated));
        let mut trailing = valid.clone();
        trailing.push(4);
        assert!(!accepted(code, trailing));
        for index in 0..valid.len() {
            let mut mutated = valid.clone();
            mutated[index] = if index == 1 { 2 } else { 0 };
            assert!(!accepted(code, mutated));
        }
    }
}

#[test]
fn independent_loan_needs_the_same_live_owner_on_every_path() {
    use super::byte_lists::Obligation;
    use verum_vbc::instruction::{MemSubOpcode as Mem, RegRange};
    let mut body = [
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
        I::MemExtended {
            sub_op: Mem::NewByteList.to_byte(),
            operands: vec![2, 1],
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::RefLocal {
            dst: Reg(4),
            src: Reg(3),
        },
        I::JmpIf {
            cond: Reg(0),
            offset: 2,
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(4),
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        I::Call {
            dst: Reg(6),
            func_id: 0,
            args: RegRange::new(Reg(5), 1),
        },
        I::RetV,
    ];
    let admitted = |ops: &[I]| {
        flow(ops)
            .unwrap()
            .local_list_loans(ops, &mut 4096)
            .unwrap()
            .iter()
            .any(|(reg, uses)| {
                *reg == Reg(3)
                    && uses.contains(&Obligation::Forward {
                        pc: 7,
                        index: 0,
                        source: Reg(5),
                        carrier: Reg(3),
                    })
            })
    };
    assert!(admitted(&body));
    for mutation in [
        I::Mov {
            dst: Reg(3),
            src: Reg(0),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(0),
        },
        I::RefLocal {
            dst: Reg(4),
            src: Reg(1),
        },
        I::RefMut {
            dst: Reg(4),
            src: Reg(3),
        },
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(4),
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(4),
        },
        I::CallClosure {
            dst: Reg(1),
            closure: Reg(0),
            args: RegRange::new(Reg(4), 1),
        },
    ] {
        body[5] = mutation.clone();
        assert!(!admitted(&body), "{mutation:?}");
    }
}

#[test]
fn a_live_table_at_try_entry_needs_a_non_throwing_release_tail() {
    use verum_vbc::{
        instruction::{MemSubOpcode as Mem, RegRange},
        types::{TypeId, TypeRef},
    };

    let release = |src| I::DropTyped {
        src,
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 1,
        },
    };
    // The table is live before installing the cleanup handler. The normal
    // path still needs to release a scalar before leaving the protected scope.
    let body = [
        I::LoadUnit { dst: Reg(5) },
        I::Nop,
        I::LoadI {
            dst: Reg(2),
            value: 1,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::MemExtended {
            sub_op: Mem::NewTypedArray.to_byte(),
            operands: vec![4, 2, 8, 3],
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        I::TryBegin { handler_offset: 7 },
        I::MemExtended {
            sub_op: Mem::TypedArrayLoad.to_byte(),
            operands: vec![6, 5, 3, 8],
        },
        I::SetE {
            arr: Reg(0),
            idx: Reg(6),
            value: Reg(2),
        },
        release(Reg(5)),
        I::DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::TryEnd,
        I::RetV,
        release(Reg(5)),
        I::RethrowException,
    ];
    let admits = |ops: &[I]| {
        flow(ops)
            .unwrap()
            .private_typed_tables(ops, 2, &Default::default(), &[])
            .unwrap()
            .allocations
            .contains(&Reg(4))
    };
    assert!(admits(&body));
    for (pc, replacement) in [
        // A call may unwind into the handler after the table was released.
        (
            10,
            I::Call {
                dst: Reg(7),
                func_id: 0,
                args: RegRange::new(Reg(0), 0),
            },
        ),
        (10, release(Reg(5))),
        (11, I::Nop),
        (8, I::TryEnd),
        (8, I::TryBegin { handler_offset: 5 }),
        (
            10,
            I::DropTyped {
                src: Reg(4),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
        ),
        (
            13,
            I::DropTyped {
                src: Reg(5),
                type_ref: TypeRef::Array {
                    element: Box::new(TypeRef::Concrete(TypeId::INT)),
                    length: 2,
                },
            },
        ),
        (13, release(Reg(4))),
        (13, I::Nop),
        (9, I::Nop),
        (
            8,
            I::SetE {
                arr: Reg(5),
                idx: Reg(6),
                value: Reg(2),
            },
        ),
        (
            8,
            I::SetE {
                arr: Reg(0),
                idx: Reg(6),
                value: Reg(5),
            },
        ),
        // Bypassing allocation sends UNIT and OWNED to the same TryBegin.
        (
            1,
            I::JmpIf {
                cond: Reg(1),
                offset: 5,
            },
        ),
    ] {
        let mut mutated = body.clone();
        mutated[pc] = replacement;
        assert!(!admits(&mutated), "accepted {pc}: {:?}", mutated[pc]);
    }
}

#[test]
fn byte_list_literals_preserve_the_owner_through_initialization_and_a_loan() {
    use super::byte_lists::Obligation;
    use verum_vbc::{
        array_storage::ArrayResultFact,
        instruction::{MemSubOpcode as Mem, RegRange},
    };

    let load = |dst, value| I::LoadI {
        dst: Reg(dst),
        value,
    };
    let push = |list, val| I::ListPush {
        list: Reg(list),
        val: Reg(val),
    };
    let program = |init: &[I]| {
        let mut body = List::from_iter([
            load(2, 16),
            load(3, 0),
            I::MemExtended {
                sub_op: Mem::NewByteArray.to_byte(),
                operands: vec![1, 2, 3],
            },
            I::LoadTrue { dst: Reg(4) },
            I::Nop,
            I::MemExtended {
                sub_op: Mem::NewByteList.to_byte(),
                operands: vec![0, 2],
            },
        ]);
        // Reuse the capacity register for literal bytes, then for a loan.
        body.extend_from_slice(init);
        body.extend([
            I::Mov {
                dst: Reg(5),
                src: Reg(0),
            },
            I::RefLocal {
                dst: Reg(2),
                src: Reg(5),
            },
            I::Mov {
                dst: Reg(9),
                src: Reg(2),
            },
            I::Call {
                dst: Reg(2),
                func_id: 0,
                args: RegRange::new(Reg(9), 1),
            },
            I::Len {
                dst: Reg(6),
                arr: Reg(5),
                type_hint: 1,
            },
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(7),
                a: Reg(3),
                b: Reg(6),
            },
            I::JmpNot {
                cond: Reg(7),
                offset: 2,
            },
            I::GetE {
                dst: Reg(8),
                arr: Reg(5),
                idx: Reg(3),
            },
            I::RetV,
        ]);
        body
    };
    let inspect = |ops: &[I]| flow(ops).unwrap().byte_list_inputs(ops).unwrap();
    let one = [load(2, 191), push(0, 2)];
    let many = [
        load(2, 0),
        push(0, 2),
        load(2, 191),
        push(0, 2),
        load(6, 255),
        push(0, 6),
    ];
    for init in [&[][..], &one[..], &many[..]] {
        let moved = 6 + init.len();
        let (inputs, required) = inspect(&program(init)).unwrap();
        assert_eq!(inputs.len(), 2);
        for pc in [moved + 4, moved + 7] {
            assert_eq!(
                inputs.get(&pc),
                Some(&(Reg(5), Some(ArrayResultFact::List)))
            );
        }
        assert!(required.contains(&Obligation::Slot(moved + 1, Reg(2))));
        assert!(required.contains(&Obligation::Forward {
            pc: moved + 3,
            source: Reg(9),
            index: 0,
            carrier: Reg(5),
        }));
    }

    for init in [
        [load(2, -1), push(0, 2)],
        [load(2, 256), push(0, 2)],
        [load(0, 191), push(0, 0)],
        [load(5, 191), push(0, 5)],
        [load(2, 191), push(1, 2)],
        [load(2, 191), push(0, 3)],
        [load(2, 191), push(0, 0)],
        [
            I::Mov {
                dst: Reg(2),
                src: Reg(3),
            },
            push(0, 2),
        ],
        [
            I::Mov {
                dst: Reg(2),
                src: Reg(0),
            },
            push(0, 2),
        ],
        [
            load(2, 191),
            I::SetF {
                obj: Reg(1),
                field_idx: 0,
                value: Reg(0),
            },
        ],
    ] {
        assert!(inspect(&program(&init)).is_none(), "admitted {init:?}");
    }
    // Even a second entry into the final move must invalidate the proof.
    for target in 6..=6 + many.len() {
        let mut body = program(&many);
        body[4] = I::JmpIf {
            cond: Reg(4),
            offset: (target - 4) as i32,
        };
        assert!(inspect(&body).is_none(), "branch into {target}");
    }
    for operands in [vec![0], vec![0, 2, 3]] {
        let mut body = program(&one);
        body[5] = I::MemExtended {
            sub_op: Mem::NewByteList.to_byte(),
            operands,
        };
        assert!(inspect(&body).is_none());
    }
    let mut replaced = program(&one);
    replaced[9] = I::Mov {
        dst: Reg(5),
        src: Reg(1),
    };
    assert!(inspect(&replaced).is_none());
}

#[test]
fn forwarded_byte_list_slice_requires_a_shared_object_read() {
    use super::byte_lists::Obligation;
    use verum_vbc::instruction::CbgrSubOpcode;
    let inspect = |bytes: &[u8], type_hint| {
        let body = [
            I::LoadI { dst: Reg(1), value: 0 },
            I::Len { dst: Reg(2), arr: Reg(0), type_hint },
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::RefSlice.to_byte(),
                operands: bytes.iter().copied().collect(),
            },
            I::Ret { value: Reg(3) },
        ];
        flow(&body).unwrap().forwarded_list_uses(&body, Reg(0), true).unwrap()
    };
    let shared = &[3, 0, 1, 2, 0, 1];
    let uses = inspect(shared, 0).expect("unspecified hint needs an object read");
    assert!(uses.contains(&Obligation::ValueInput(1, Reg(0))));
    assert!(inspect(shared, 2).is_none());
    let uses = inspect(shared, 1).expect("shared view of the selected object");
    assert!(uses.contains(&Obligation::ValueInput(2, Reg(0))));
    for invalid in [
        &[3, 0, 1, 2][..],       // inherited authority
        &[3, 0, 1, 2, 1, 1],     // static stride
        &[3, 0, 0, 2, 0, 1],     // start aliases the owner
        &[3, 0, 1, 0, 0, 1],     // length aliases the owner
        &[0, 0, 1, 2, 0, 1],     // overwrites the owner
        &[3, 0, 1, 2, 0, 1, 0],  // trailing operand
    ] {
        assert!(inspect(invalid, 1).is_none(), "{invalid:?}");
    }
}

#[test]
fn tuple_unpack_must_be_disjoint_from_a_forwarded_list() {
    let inspect = |first, tuple| {
        let body = [
            I::Mov { dst: Reg(7), src: Reg(2) },
            I::Unpack { dst_start: Reg(first), tuple: Reg(tuple), count: 2 },
            I::Len { dst: Reg(12), arr: Reg(2), type_hint: 1 },
            I::Ret { value: Reg(12) },
        ];
        flow(&body).unwrap().forwarded_list_uses(&body, Reg(2), false).unwrap()
    };
    assert!(inspect(4, 0).is_some());
    for first in [1, 2, 6, 7, u16::MAX] {
        assert!(inspect(first, 0).is_none(), "destination {first}");
    }
    for source in [2, 7] {
        assert!(inspect(4, source).is_none(), "source {source}");
    }
}

#[test]
fn forwarded_list_does_not_authorize_an_unrelated_view_of_its_owner() {
    use verum_vbc::instruction::{CbgrSubOpcode, TextSubOpcode};
    let inspect = |view| {
        let body = [
            I::Mov { dst: Reg(7), src: Reg(2) },
            view,
            I::Len { dst: Reg(4), arr: Reg(2), type_hint: 1 },
            I::Ret { value: Reg(4) },
        ];
        flow(&body).unwrap().forwarded_list_uses(&body, Reg(2), false).unwrap()
    };
    for (kind, bytes) in [(0, &[4, 3][..]), (1, &[4, 3, 0]), (2, &[4, 3, 65, 0])] {
        let op = |bytes: &[u8]| match kind {
            0 => I::TextExtended {
                sub_op: TextSubOpcode::AsBytes as u8,
                operands: bytes.iter().copied().collect(),
            },
            _ => I::CbgrExtended {
                sub_op: if kind == 1 { CbgrSubOpcode::RefField } else { CbgrSubOpcode::CapAttenuate }.to_byte(),
                operands: bytes.iter().copied().collect(),
            },
        };
        assert!(inspect(op(bytes)).is_some());
        assert!(inspect(op(&bytes[..bytes.len() - 1])).is_none());
        let mut changed: List<_> = bytes.iter().copied().collect();
        changed.push(0);
        assert!(inspect(op(&changed)).is_none());
        changed.pop();
        for source in [2, 7] {
            changed[1] = source;
            assert!(inspect(op(&changed)).is_none());
        }
    }
}

#[test]
fn repeated_local_list_loans_require_retirement_and_fresh_aliases() {
    use super::byte_lists::Obligation;
    use verum_vbc::{TypeId, TypeRef, instruction::{MemSubOpcode, RegRange}};
    let release = I::DropTyped {
        src: Reg(3),
        type_ref: TypeRef::instantiated(TypeId::LIST, [TypeRef::Concrete(TypeId::U8)]),
    };
    let body = [
        I::LoadI { dst: Reg(1), value: 16 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: vec![2, 1] },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::RefLocal { dst: Reg(4), src: Reg(3) },
        I::Mov { dst: Reg(5), src: Reg(4) },
        I::Call { dst: Reg(4), func_id: 0, args: RegRange::new(Reg(5), 1) },
        release.clone(),
        I::Nop,
        I::JmpIf { cond: Reg(0), offset: -7 },
        I::RetV,
    ];
    let inspect = |ops: &[I]| {
        flow(ops).unwrap().local_list_loans(ops, &mut 4096).unwrap()
    };
    let proofs = inspect(&body);
    assert_eq!(proofs.len(), 1);
    assert!(proofs[0].1.contains(&Obligation::Retire(6, Reg(3), TypeId::LIST)));
    for (pc, op) in [
        (6, I::Nop),
        (6, I::DropTyped { src: Reg(3), type_ref: TypeRef::Concrete(TypeId::INT) }),
        (7, release),
        (7, I::Mov { dst: Reg(8), src: Reg(5) }),
        (7, I::Len { dst: Reg(8), arr: Reg(3), type_hint: 1 }),
    ] {
        let mut bad = body.clone();
        bad[pc] = op;
        assert!(inspect(&bad).is_empty(), "{bad:?}");
    }
}

#[test]
fn length_in_a_repeated_local_loan_requires_the_live_owner_word() {
    use super::byte_lists::Obligation;
    use verum_vbc::{TypeId, TypeRef, instruction::{MemSubOpcode, RegRange}};
    let body = [
        I::LoadI { dst: Reg(1), value: 16 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: vec![2, 1] },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::RefLocal { dst: Reg(4), src: Reg(3) },
        I::Mov { dst: Reg(5), src: Reg(4) },
        I::Call { dst: Reg(4), func_id: 0, args: RegRange::new(Reg(5), 1) },
        I::Len { dst: Reg(6), arr: Reg(3), type_hint: 0 },
        I::DropTyped {
            src: Reg(3),
            type_ref: TypeRef::instantiated(TypeId::LIST, [TypeRef::Concrete(TypeId::U8)]),
        },
        I::JmpIf { cond: Reg(0), offset: -7 },
        I::RetV,
    ];
    let inspect = |ops: &[I]| {
        flow(ops).unwrap().local_list_loans(ops, &mut 4096).unwrap()
    };
    let proofs = inspect(&body);
    assert_eq!(proofs.len(), 1);
    assert!(proofs[0].1.contains(&Obligation::ValueInput(6, Reg(3))));
    assert!(proofs[0].1.contains(&Obligation::Retire(7, Reg(3), TypeId::LIST)));
    for (arr, type_hint) in [(Reg(3), 2), (Reg(2), 0), (Reg(5), 0)] {
        let mut bad = body.clone();
        bad[6] = I::Len { dst: Reg(6), arr, type_hint };
        assert!(inspect(&bad).is_empty());
    }
    let mut bad = body;
    bad.swap(6, 7);
    assert!(inspect(&bad).is_empty());
}

#[test]
fn direct_byte_list_receivers_need_a_live_literal_and_the_exact_call() {
    use super::byte_lists::Obligation;
    use verum_common::{Map, Set};
    use verum_vbc::instruction::{MemSubOpcode, RegRange};
    let body = [
        I::LoadI { dst: Reg(1), value: 16 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: vec![2, 1] },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::Nop,
        I::CallM {
            dst: Reg(4), receiver: Reg(3), method_id: 0, args: RegRange::new(Reg(0), 0),
        },
        I::RetV,
    ];
    let inspect = |body: &[I], pc, mut budget| {
        let mut selected = Map::<Reg, Set<usize>>::new();
        selected.entry(Reg(3)).or_default().insert(pc);
        flow(body).unwrap().owned_list_receivers(body, &selected, &mut budget).unwrap()
    };
    assert!(inspect(&body, 4, 100).contains(&Obligation::Receiver {
        pc: 4, source: Reg(3), carrier: Reg(3), slot: false,
    }));
    assert!(inspect(&body, 2, 100).is_empty());
    assert!(inspect(&body, 4, 1).is_empty());
    for (pc, op) in [
        (1, I::Nop),
        (3, I::LoadUnit { dst: Reg(3) }),
        (3, I::Mov { dst: Reg(5), src: Reg(3) }),
    ] {
        let mut bad = body.clone();
        bad[pc] = op;
        assert!(inspect(&bad, 4, 100).is_empty());
    }
}

#[test]
fn shared_local_list_arguments_keep_their_physical_carrier() {
    use super::byte_lists::Obligation;
    use verum_vbc::instruction::{MemSubOpcode, RegRange};
    let body = [
        I::LoadI { dst: Reg(1), value: 16 },
        I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: vec![2, 1] },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::Ref { dst: Reg(4), src: Reg(3) },
        I::Nop,
        I::Nop,
        I::Mov { dst: Reg(5), src: Reg(4) },
        I::Call { dst: Reg(4), func_id: 0, args: RegRange::new(Reg(5), 1) },
        I::RetV,
    ];
    let inspect = |ops: &[I]| {
        flow(ops).unwrap().local_list_loans(ops, &mut 4096).unwrap()
    };
    let proofs = inspect(&body);
    assert_eq!(proofs.len(), 1);
    assert!(proofs[0].1.contains(&Obligation::SharedObject(3, Reg(4), Reg(3))));
    assert!(proofs[0].1.contains(&Obligation::SharedForward { pc: 7, source: Reg(5), index: 0 }));
    let mut bad = body.clone();
    bad[5] = I::LoadI { dst: Reg(4), value: 1 };
    assert!(inspect(&bad).is_empty());
    bad[4] = I::JmpIf { cond: Reg(0), offset: 2 };
    bad[5] = I::RefLocal { dst: Reg(4), src: Reg(3) };
    assert!(inspect(&bad).is_empty());
    bad[5] = I::Ref { dst: Reg(4), src: Reg(4) };
    assert!(inspect(&bad).is_empty());
}

#[test]
fn private_table_indices_commit_only_after_every_owner_path_is_checked() {
    use verum_vbc::{
        instruction::MemSubOpcode as Mem,
        types::{TypeId, TypeRef},
    };
    let store = |operands| I::MemExtended {
        sub_op: Mem::TypedArrayStore.to_byte(),
        operands,
    };
    let drop_table = || I::DropTyped {
        src: Reg(6),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 2,
        },
    };
    let body = [
        I::LoadI {
            dst: Reg(4),
            value: 2,
        },
        I::LoadI {
            dst: Reg(5),
            value: -1,
        },
        I::MemExtended {
            sub_op: Mem::NewTypedArray.to_byte(),
            operands: vec![3, 4, 8, 5],
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(3),
        },
        I::TryBegin { handler_offset: 10 },
        I::GetE {
            dst: Reg(7),
            arr: Reg(0),
            idx: Reg(2),
        },
        I::JmpNot {
            cond: Reg(7),
            offset: 3,
        },
        store(vec![6, 1, 2, 8]),
        I::Jmp { offset: -3 },
        I::MemExtended {
            sub_op: Mem::TypedArrayLoad.to_byte(),
            operands: vec![8, 6, 2, 8],
        },
        I::Nop,
        drop_table(),
        I::TryEnd,
        I::Ret { value: Reg(8) },
        drop_table(),
        I::RethrowException,
    ];
    let proof = |ops: &[I]| flow(ops).unwrap().private_typed_tables(ops, 3, &Default::default(), &[]).unwrap();
    let good = proof(&body);
    assert!(good.allocations.contains(&Reg(3)));
    assert_eq!(good.bounds.len(), 2);
    assert_eq!(good.bounds.get(&7), Some(&(Reg(1), 2)));
    assert_eq!(good.bounds.get(&9), Some(&(Reg(2), 2)));
    for (pc, op) in [
        (7, store(vec![3, 1, 2, 8])),
        (7, store(vec![6, 6, 2, 8])),
        (7, store(vec![6, 1, 3, 8])),
        (7, store(vec![6, 1, 2, 4])),
        (7, store(vec![6, 1, 2, 8, 0])),
        (
            7,
            I::SetE {
                arr: Reg(6),
                idx: Reg(1),
                value: Reg(2),
            },
        ),
        (
            8,
            I::Mov {
                dst: Reg(0),
                src: Reg(6),
            },
        ),
        (
            10,
            I::RefLocal {
                dst: Reg(9),
                src: Reg(6),
            },
        ),
        (10, drop_table()),
        (11, I::Nop),
        (12, store(vec![6, 1, 2, 8])),
        (14, I::Nop),
    ] {
        let mut bad = body.clone();
        bad[pc] = op;
        let rejected = proof(&bad);
        assert!(
            rejected.allocations.is_empty(),
            "accepted {pc}: {:?}",
            bad[pc]
        );
        assert!(rejected.bounds.is_empty());
    }
}

#[test]
fn table_extent_survives_private_seed_evaluation_but_never_an_exposed_count() {
    use verum_vbc::{
        instruction::{MemSubOpcode as Mem, RegRange, UnaryIntOp},
        types::{TypeId, TypeRef},
    };
    let call = |dst, first| I::Call {
        dst: Reg(dst),
        func_id: 27,
        args: RegRange::new(Reg(first), 1),
    };
    let body = [
        I::Nop,
        I::LoadSmallI {
            dst: Reg(3),
            value: 2,
        },
        I::LoadI {
            dst: Reg(5),
            value: 1,
        },
        I::UnaryI {
            dst: Reg(6),
            src: Reg(5),
            op: UnaryIntOp::Neg,
        },
        I::MemExtended {
            sub_op: Mem::NewTypedArray.to_byte(),
            operands: vec![4, 3, 8, 6],
        },
        I::Mov {
            dst: Reg(7),
            src: Reg(4),
        },
        I::GetE {
            dst: Reg(8),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::MemExtended {
            sub_op: Mem::TypedArrayStore.to_byte(),
            operands: vec![7, 1, 8, 8],
        },
        I::DropTyped {
            src: Reg(7),
            type_ref: TypeRef::Array {
                element: Box::new(TypeRef::Concrete(TypeId::INT)),
                length: 2,
            },
        },
        I::RetV,
    ];
    let bound = |ops: &[I]| {
        flow(ops)
            .unwrap()
            .private_typed_tables(ops, 3, &Default::default(), &[])
            .unwrap()
            .bounds
            .get(&7)
            .copied()
    };
    for producer in [
        body[3].clone(),
        call(6, 5),
        I::LoadK {
            dst: Reg(6),
            const_id: 0,
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(2),
        },
    ] {
        let mut good = body.clone();
        good[3] = producer;
        assert_eq!(bound(&good), Some((Reg(1), 2)));
    }
    let mut from_call = body.clone();
    from_call[3] = call(6, 5);
    for (pc, op) in [
        (
            0,
            I::RefLocal {
                dst: Reg(9),
                src: Reg(3),
            },
        ),
        (
            0,
            I::RefLocal {
                dst: Reg(9),
                src: Reg(6),
            },
        ),
        (
            0,
            I::JmpIf {
                cond: Reg(0),
                offset: 2,
            },
        ),
        (
            1,
            I::LoadI {
                dst: Reg(3),
                value: i64::MAX,
            },
        ),
        (
            2,
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
        ),
        (3, call(6, 3)),
        (3, call(3, 5)),
        (3, I::Nop),
        (3, I::LoadUnit { dst: Reg(6) }),
    ] {
        let mut bad = from_call.clone();
        bad[pc] = op;
        assert_eq!(bound(&bad), None, "accepted {pc}: {:?}", bad[pc]);
    }
}

#[test]
fn a_private_byte_output_crosses_loops_but_cannot_become_a_generic_input() {
    use verum_vbc::{
        TypeId, TypeRef,
        instruction::{MemSubOpcode as M, RegRange},
    };
    let memory = |kind: M, operands| I::MemExtended {
        sub_op: kind.to_byte(),
        operands,
    };
    let drop_owner = |length| I::DropTyped {
        src: Reg(6),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length,
        },
    };
    let body = [
        I::LoadUnit { dst: Reg(6) },
        I::TryBegin { handler_offset: 13 },
        I::Nop,
        I::LoadI {
            dst: Reg(4),
            value: 7,
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        memory(M::NewByteArray, vec![3, 4, 5]),
        I::Mov {
            dst: Reg(6),
            src: Reg(3),
        },
        I::GetE {
            dst: Reg(8),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::JmpIf {
            cond: Reg(2),
            offset: 3,
        },
        memory(M::ByteArrayStore, vec![6, 1, 8]),
        I::Jmp { offset: -3 },
        I::Mov {
            dst: Reg(9),
            src: Reg(6),
        },
        I::TryEnd,
        I::Jmp { offset: 3 },
        drop_owner(7),
        I::RethrowException,
        I::Ret { value: Reg(9) },
    ];
    let prove = |ops: &[I], n| flow(ops).unwrap().private_byte_output(ops, 3, n).unwrap();
    let (temp, bounds) = prove(&body, 7).expect("bounded output");
    assert_eq!(temp, Reg(3));
    assert_eq!(bounds.len(), 1);
    assert_eq!(bounds.get(&9), Some(&(Reg(1), 7)));
    assert!(prove(&body, 8).is_none());

    for (pc, changed) in [
        (0, I::Nop),
        (
            2,
            I::RefMut {
                dst: Reg(10),
                src: Reg(3),
            },
        ),
        (
            2,
            I::RefMut {
                dst: Reg(10),
                src: Reg(9),
            },
        ),
        (
            2,
            I::JmpIf {
                cond: Reg(2),
                offset: 4,
            },
        ),
        (
            2,
            I::JmpIf {
                cond: Reg(2),
                offset: 5,
            },
        ),
        (
            7,
            I::GetE {
                dst: Reg(8),
                arr: Reg(6),
                idx: Reg(1),
            },
        ),
        (
            7,
            I::Mov {
                dst: Reg(8),
                src: Reg(3),
            },
        ),
        (
            7,
            I::Call {
                dst: Reg(8),
                func_id: 0,
                args: RegRange {
                    start: Reg(6),
                    count: 1,
                },
            },
        ),
        (7, I::LoadUnit { dst: Reg(6) }),
        (9, memory(M::ByteArrayStore, vec![6, 6, 8])),
        (9, memory(M::ByteArrayStore, vec![6, 1, 3])),
        (9, memory(M::TypedArrayStore, vec![6, 1, 8, 4])),
        (9, memory(M::NewByteArray, vec![3, 4, 5])),
        (10, I::Jmp { offset: -5 }),
        (
            11,
            I::Mov {
                dst: Reg(9),
                src: Reg(0),
            },
        ),
        (14, drop_owner(8)),
        (16, I::Ret { value: Reg(0) }),
    ] {
        let mut disputed = body.clone();
        disputed[pc] = changed;
        assert!(
            prove(&disputed, 7).is_none(),
            "site {pc}: {:?}",
            disputed[pc]
        );
    }
}

#[test]
fn argument_field_proof_requires_the_actual_stored_array() {
    use super::parameter_fields::{self, Source};
    use verum_common::Map;
    use verum_vbc::{
        array_storage::ArrayResultFact as Fact,
        instruction::{MemSubOpcode, RegRange},
        module::{FunctionDescriptor, ParamDescriptor},
        types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeRef},
    };
    let id = TypeId(TypeId::FIRST_USER);
    let value = TypeRef::Concrete(id);
    let words = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U32)),
        length: 8,
    };
    let bytes = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U8)),
        length: 64,
    };
    let mut module = VbcModule::new("parameter_fields".into());
    let mut owner = TypeDescriptor {
        id,
        kind: TypeKind::Record,
        resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        ..Default::default()
    };
    for (index, field) in [words.clone(), bytes.clone()].into_iter().enumerate() {
        owner.fields.push(FieldDescriptor {
            offset: (index * 8) as u32,
            type_ref: field.clone(),
            declaration_type: Some(field),
            ..Default::default()
        });
    }
    module.add_type(owner);
    let mut f = FunctionDescriptor {
        semantic_params: Some(List::from_iter([Some(value.clone())])),
        register_count: 12,
        ..Default::default()
    };
    f.params.push(ParamDescriptor {
        type_ref: value.clone(),
        ..Default::default()
    });
    let body = [
        I::TryBegin { handler_offset: 12 },
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::CloneTyped {
            dst: Reg(2),
            src: Reg(1),
            type_ref: words,
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::Jmp { offset: 6 },
        I::GetF {
            dst: Reg(4),
            obj: Reg(0),
            field_idx: 1,
        },
        I::CloneTyped {
            dst: Reg(5),
            src: Reg(4),
            type_ref: bytes.clone(),
        },
        I::TryEnd,
        I::Ret { value: Reg(5) },
        I::Unreachable,
        I::LoadUnit { dst: Reg(7) },
        I::Jmp { offset: -6 },
        I::DropTyped {
            src: Reg(0),
            type_ref: value.clone(),
        },
        I::RethrowException,
    ];
    let analyze = |f: &FunctionDescriptor, body: &[I]| {
        let graph = InstructionFlow::build(&module, body).unwrap();
        let mut inputs = Map::new();
        let reads = parameter_fields::requirements(&module, f, body, &graph, &mut inputs);
        assert_eq!(inputs.len(), reads.len());
        reads
    };
    let reads = analyze(&f, &body);
    assert_eq!(reads.len(), 2);
    assert_eq!(reads[0].expected, Fact::List);
    assert_eq!(
        reads[1].expected,
        Fact::Packed {
            width: 1,
            float: false,
            count: 64
        }
    );

    let mut erased = f.clone();
    erased.semantic_params = None;
    assert!(analyze(&erased, &body).is_empty());
    let mut rebound = body.clone();
    rebound[3] = I::Mov {
        dst: Reg(0),
        src: Reg(2),
    };
    assert_eq!(analyze(&f, &rebound).len(), 1);
    let mut looped = body.clone();
    looped[8] = I::Jmp { offset: -7 };
    assert!(analyze(&f, &looped).is_empty());
    let mut changed = body.clone();
    changed[2] = I::CloneTyped {
        dst: Reg(2),
        src: Reg(1),
        type_ref: bytes,
    };
    assert!(analyze(&f, &changed).is_empty());

    let mut caller = vec![
        I::New {
            dst: Reg(0),
            type_id: id.0,
            field_count: 2,
        },
        I::NewList {
            dst: Reg(1),
            capacity_hint: 8,
        },
        I::LoadI {
            dst: Reg(2),
            value: 7,
        },
    ];
    for _ in 0..8 {
        caller.push(I::ListPush {
            list: Reg(1),
            val: Reg(2),
        });
    }
    let field0 = caller.len();
    caller.extend([
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(1),
        },
        I::LoadI {
            dst: Reg(1),
            value: 64,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: vec![2, 1, 3],
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 1,
            value: Reg(2),
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(0),
        },
        I::Call {
            dst: Reg(7),
            func_id: 123,
            args: RegRange::new(Reg(6), 1),
        },
        I::Ret { value: Reg(7) },
    ]);
    let source = |ops: &[I], index: usize| {
        let supplier = FunctionDescriptor {
            instructions: Some(ops.to_vec()),
            ..Default::default()
        };
        parameter_fields::source(
            &module,
            &supplier,
            Some((ops.len() - 2, Reg(6))),
            reads[index],
        )
    };
    for (i, pc) in [field0, field0 + 4].into_iter().enumerate() {
        assert_eq!(
            source(&caller, i),
            Some(Source::Stored {
                allocation: 0,
                pc,
                object: Reg(0),
                array: None
            })
        );
    }
    let mut wrong_extent = caller.clone();
    wrong_extent[field0 + 1] = I::LoadI {
        dst: Reg(1),
        value: 32,
    };
    assert_eq!(source(&wrong_extent, 1), None);
    let mut wrong_source = caller.clone();
    wrong_source[field0] = I::SetF {
        obj: Reg(0),
        field_idx: 0,
        value: Reg(2),
    };
    assert_eq!(source(&wrong_source, 0), None);
    for barrier in [
        I::RefMut {
            dst: Reg(8),
            src: Reg(6),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(3),
        },
        I::DropTyped {
            src: Reg(0),
            type_ref: value.clone(),
        },
        I::CloneTyped {
            dst: Reg(6),
            src: Reg(0),
            type_ref: value.clone(),
        },
        I::JmpIf {
            cond: Reg(1),
            offset: 1,
        },
    ] {
        let mut changed = caller.clone();
        changed.insert(changed.len() - 2, barrier);
        assert_eq!(source(&changed, 0), None);
    }
}
#[test]
fn field_loans_require_preservation_and_a_compatible_transaction() {
    use super::field_transfer::{elements_only, packed_children, preserves, transfers};
    use verum_vbc::{
        instruction::{CbgrSubOpcode as Cbgr, MemSubOpcode as Mem, RegRange},
        module::{FunctionDescriptor, ParamDescriptor},
        types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
    };
    let mut module = VbcModule::new("private_record".into());
    let id = TypeId(TypeId::FIRST_USER);
    let user = TypeRef::Concrete(id);
    let array = |id, length| TypeRef::Array {
        element: Box::new(TypeRef::Concrete(id)),
        length,
    };
    let words = array(TypeId::U32, 3);
    let bytes = array(TypeId::U8, 9);
    let mut record = TypeDescriptor {
        id,
        kind: TypeKind::Record,
        resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        ..Default::default()
    };
    for (i, ty) in [words.clone(), bytes.clone(), TypeRef::Concrete(TypeId::INT)]
        .into_iter()
        .enumerate()
    {
        record.fields.push(FieldDescriptor {
            type_ref: ty.clone(),
            declaration_type: Some(ty),
            offset: i as u32 * 8,
            ..Default::default()
        });
    }
    module.add_type(record);
    let call = |dst, start, count| I::Call {
        dst: Reg(dst),
        func_id: 1,
        args: RegRange::new(Reg(start), count),
    };
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let mut caller = FunctionDescriptor {
        register_count: 9,
        instructions: Some(vec![
            call(0, 0, 0),
            mov(1, 0),
            I::RefLocal {
                dst: Reg(2),
                src: Reg(1),
            },
            mov(3, 2),
            call(2, 3, 1),
            I::CloneTyped {
                dst: Reg(4),
                src: Reg(1),
                type_ref: user.clone(),
            },
            mov(5, 4),
            call(6, 5, 1),
            I::RetV,
        ]),
        ..Default::default()
    };
    let tr = transfers(&module, &caller).pop().unwrap();
    let body = caller.instructions.as_deref().unwrap();
    assert_eq!(tr.needs.len(), 2);
    assert!(tr.supplies(body, (7, Reg(5)), tr.needs[0]));
    assert!(!tr.supplies(body, (7, Reg(1)), tr.needs[1]));
    let mut rebound = body.to_vec();
    rebound[6] = mov(5, 1);
    assert!(!tr.supplies(&rebound, (7, Reg(5)), tr.needs[0]));
    let plan = verum_vbc::copy_plan::build(&module, &user).unwrap();
    let packed = packed_children(&module, &plan, &tr).unwrap();
    assert_eq!(packed.len(), 1);
    assert_eq!(packed.values().next().copied(), Some(9));
    let mut mismatch = tr.clone();
    mismatch.needs[1].expected = tr.needs[0].expected;
    assert!(packed_children(&module, &plan, &mismatch).is_none());
    mismatch.needs.pop();
    assert!(packed_children(&module, &plan, &mismatch).is_none());
    caller.instructions.as_mut().unwrap()[3] = mov(3, 0);
    assert!(transfers(&module, &caller).is_empty());

    let borrowed = |ty: TypeRef, ops| {
        let mut f = FunctionDescriptor {
            return_type: TypeRef::Concrete(TypeId::UNIT),
            semantic_return: Some(TypeRef::Concrete(TypeId::UNIT)),
            semantic_params: Some(List::from_iter([Some(TypeRef::Reference {
                inner: Box::new(ty.clone()),
                mutability: Mutability::Mutable,
                tier: CbgrTier::Tier0,
            })])),
            register_count: 10,
            instructions: Some(ops),
            ..Default::default()
        };
        f.params.push(ParamDescriptor {
            type_ref: ty,
            ..Default::default()
        });
        f
    };
    let method = borrowed(
        user,
        vec![
            I::LoadI {
                dst: Reg(2),
                value: 0,
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 2,
                value: Reg(2),
            },
            I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx: 1,
            },
            I::MemExtended {
                sub_op: Mem::ByteArrayStore.to_byte(),
                operands: vec![1, 2, 2],
            },
            I::CbgrExtended {
                sub_op: Cbgr::RefField.to_byte(),
                operands: vec![3, 0, 0],
            },
            mov(4, 3),
            call(5, 4, 1),
            I::RetV,
        ],
    );
    let check = |f: &FunctionDescriptor| preserves(&module, f, id, &mut 1000);
    let proof = check(&method).unwrap();
    assert!(proof.projections.contains(&(4, Reg(3))));
    assert!(proof.calls.contains(&(6, 0)));
    assert!(preserves(&module, &method, id, &mut 2).is_none());
    for (pc, replacement) in [
        (
            1,
            I::SetF {
                obj: Reg(0),
                field_idx: 1,
                value: Reg(2),
            },
        ),
        (
            1,
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(2),
            },
        ),
        (1, mov(2, 0)),
        (3, call(5, 1, 1)),
        (3, I::Ret { value: Reg(1) }),
        (
            5,
            I::SetF {
                obj: Reg(0),
                field_idx: 2,
                value: Reg(3),
            },
        ),
        (
            4,
            I::CbgrExtended {
                sub_op: Cbgr::RefField.to_byte(),
                operands: vec![3, 0, 0, 1],
            },
        ),
        (
            7,
            I::DropTyped {
                src: Reg(4),
                type_ref: words.clone(),
            },
        ),
    ] {
        let mut changed = method.clone();
        changed.instructions.as_mut().unwrap()[pc] = replacement;
        assert!(check(&changed).is_none(), "instruction {pc}");
    }
    let leaf = borrowed(
        words.clone(),
        vec![
            I::LoadI {
                dst: Reg(1),
                value: 0,
            },
            I::GetE {
                dst: Reg(2),
                arr: Reg(0),
                idx: Reg(1),
            },
            I::SetE {
                arr: Reg(0),
                idx: Reg(1),
                value: Reg(2),
            },
            I::RetV,
        ],
    );
    assert!(elements_only(&leaf, &words));
    assert!(!elements_only(&leaf, &bytes));
    let mut erased = leaf.clone();
    erased.semantic_params = None;
    assert!(!elements_only(&erased, &words));
    for change in [
        mov(3, 0),
        mov(0, 3),
        call(4, 0, 1),
        I::Ret { value: Reg(0) },
        I::SetE {
            arr: Reg(0),
            idx: Reg(1),
            value: Reg(0),
        },
    ] {
        let mut replaced = leaf.clone();
        replaced.instructions.as_mut().unwrap()[2] = change;
        assert!(!elements_only(&replaced, &words));
    }
}

#[test]
fn list_loan_uses_need_exact_incoming_places_and_an_independent_table() {
    use super::{
        list_loans::{Loan, copied, loan, reader},
        parameter_fields::Requirement,
    };
    use crate::llvm::array_storage::scalar_lists::ScalarList;
    use verum_vbc::{
        array_storage::ArrayResultFact as Fact,
        instruction::{CbgrSubOpcode, RegRange},
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
        types::{CbgrTier, Mutability, TypeId, TypeRef},
    };
    let module = VbcModule::new("word_loans".into());
    let array = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U32)),
        length: 3,
    };
    let mut f = FunctionDescriptor {
        return_type: TypeRef::Concrete(TypeId::UNIT),
        semantic_return: Some(TypeRef::Concrete(TypeId::UNIT)),
        semantic_params: Some(List::from_iter([Some(TypeRef::Reference {
            inner: Box::new(array.clone()),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier0,
        })])),
        register_count: 12,
        ..Default::default()
    };
    f.params.push(ParamDescriptor {
        type_ref: array.clone(),
        ..Default::default()
    });
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let call = |start, count| I::Call {
        dst: Reg(2),
        func_id: 71,
        args: RegRange::new(Reg(start), count),
    };
    let get = |arr| I::GetE {
        dst: Reg(5),
        arr: Reg(arr),
        idx: Reg(1),
    };
    let set = |arr| I::SetE {
        arr: Reg(arr),
        idx: Reg(1),
        value: Reg(5),
    };
    let flow = |body: &[I]| InstructionFlow::build(&module, body).unwrap();
    let table = ScalarList {
        target: FunctionId(71),
        length: 4,
        maximum: u32::MAX as u64,
    };
    let inspect = |body: &[I], selected| {
        let mut leaf = f.clone();
        leaf.instructions = Some(body.to_vec());
        reader(&flow(body), &leaf, |_, _| selected)
    };
    let body = [
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        call(0, 0),
        mov(3, 2),
        get(0),
        set(0),
        get(3),
        I::RetV,
    ];
    let use_sites = inspect(&body, Some(table)).unwrap();
    assert_eq!(use_sites.producers[&1], (Reg(2), table));
    assert_eq!(use_sites.inputs.len(), 3);
    assert_eq!(use_sites.inputs[&5], (Reg(3), Some(Fact::List)));
    assert!(inspect(&body, None).is_none());
    for (pc, op) in [
        (
            0,
            I::JmpIf {
                cond: Reg(6),
                offset: 3,
            },
        ),
        (2, mov(3, 5)),
        (3, mov(3, 6)),
        (4, set(3)),
        (3, mov(5, 0)),
        (5, get(4)),
        (4, mov(0, 1)),
    ] {
        let mut altered = body.clone();
        altered[pc] = op;
        assert!(
            inspect(&altered, Some(table)).is_none(),
            "replacement at {pc}"
        );
    }
    let need = Requirement {
        read: 0,
        parameter: Reg(0),
        owner: TypeId(TypeId::FIRST_USER),
        field: 0,
        expected: Fact::List,
    };
    let caller = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::CloneTyped {
            dst: Reg(2),
            src: Reg(1),
            type_ref: array.clone(),
        },
        mov(3, 2),
        I::RefMut {
            dst: Reg(4),
            src: Reg(3),
        },
        mov(6, 4),
        I::Call {
            dst: Reg(8),
            func_id: 87,
            args: RegRange::new(Reg(6), 1),
        },
        get(3),
        I::RetV,
    ];
    let checked = copied(&flow(&caller), &caller, need).unwrap();
    assert_eq!(checked.reads[&6], (Reg(3), Some(Fact::List)));
    assert!(checked.calls.contains(&(
        5,
        Loan::Copy {
            site: 3,
            source: Reg(3),
            reg: Reg(4)
        }
    )));
    for (pc, op) in [
        (3, mov(4, 3)),
        (4, mov(6, 7)),
        (
            4,
            I::JmpIf {
                cond: Reg(7),
                offset: 1,
            },
        ),
        (6, I::Ret { value: Reg(4) }),
        (
            6,
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(4),
            },
        ),
    ] {
        let mut altered = caller.clone();
        altered[pc] = op;
        assert!(
            copied(&flow(&altered), &altered, need).is_none(),
            "loan at {pc}"
        );
    }
    let mut retired = caller.to_vec();
    retired.insert(
        5,
        I::DropTyped {
            src: Reg(3),
            type_ref: array,
        },
    );
    assert!(copied(&flow(&retired), &retired, need).is_none());
    let mut from_field = [
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefField.to_byte(),
            operands: vec![4, 0, 1],
        },
        mov(6, 4),
        call(6, 1),
        I::RetV,
    ];
    assert_eq!(
        loan(&flow(&from_field), &from_field, 2),
        Some(Loan::Projected {
            site: 0,
            field: 1,
            reg: Reg(4)
        })
    );
    from_field[1] = I::JmpIf {
        cond: Reg(5),
        offset: 1,
    };
    assert!(loan(&flow(&from_field), &from_field, 2).is_none());
}

/// A by-value record owns a numeric buffer. The read happens after a
/// conditional element update, in a different block from the fresh copy.
#[test]
fn packed_record_copy_requires_one_live_origin_at_each_slice() {
    use super::parameter_fields;
    use crate::llvm::array_storage::ContainerInputs;
    use verum_vbc::{
        array_storage::ArrayResultFact as Fact,
        instruction::{CbgrSubOpcode, MemSubOpcode as Mem, RegRange},
        module::{FunctionDescriptor, ParamDescriptor},
        types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeRef},
    };
    let id = TypeId(TypeId::FIRST_USER);
    let holder = TypeRef::Concrete(id);
    let bytes = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U8)),
        length: 5,
    };
    let mut module = VbcModule::new("array_projection".into());
    let mut record = TypeDescriptor {
        id,
        kind: TypeKind::Record,
        resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        ..Default::default()
    };
    record.fields.push(FieldDescriptor {
        type_ref: bytes.clone(),
        declaration_type: Some(bytes.clone()),
        ..Default::default()
    });
    module.add_type(record);
    let mut consumer = FunctionDescriptor {
        register_count: 12,
        semantic_params: Some(List::from_iter([Some(holder.clone())])),
        ..Default::default()
    };
    consumer.params.push(ParamDescriptor {
        type_ref: holder,
        ..Default::default()
    });
    let mem = |op: Mem, ops| I::MemExtended {
        sub_op: op.to_byte(),
        operands: ops,
    };
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let slice = I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefSlice.to_byte(),
        operands: vec![8, 6, 3, 4, 1, 1],
    };
    let body = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::CloneTyped {
            dst: Reg(2),
            src: Reg(1),
            type_ref: bytes.clone(),
        },
        mov(6, 2),
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::LoadI {
            dst: Reg(4),
            value: 5,
        },
        I::LoadTrue { dst: Reg(5) },
        I::JmpNot {
            cond: Reg(5),
            offset: 2,
        },
        mem(Mem::ByteArrayStore, vec![6, 3, 3]),
        slice.clone(),
        I::RetV,
    ];
    let graph = |ops: &[I]| InstructionFlow::build(&module, ops).unwrap();
    let mut seeds = ContainerInputs::new();
    let required =
        parameter_fields::requirements(&module, &consumer, &body, &graph(&body), &mut seeds);
    assert_eq!(required.len(), 1);
    let fact = Fact::Packed {
        width: 1,
        float: false,
        count: 5,
    };
    assert_eq!(seeds[&1], (Reg(1), Some(fact)));

    let mut caller = FunctionDescriptor {
        instructions: Some(vec![
            I::New {
                dst: Reg(0),
                type_id: id.0,
                field_count: 1,
            },
            I::LoadI {
                dst: Reg(1),
                value: 5,
            },
            I::LoadI {
                dst: Reg(2),
                value: 0,
            },
            mem(Mem::NewByteArray, vec![3, 1, 2]),
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(3),
            },
            I::Call {
                dst: Reg(5),
                func_id: 1,
                args: RegRange::new(Reg(0), 1),
            },
            I::RetV,
        ]),
        ..Default::default()
    };
    let origin = |f: &FunctionDescriptor| {
        parameter_fields::source(&module, f, Some((5, Reg(0))), required[0])
    };
    assert!(matches!(
        origin(&caller),
        Some(parameter_fields::Source::Stored { pc: 4, .. })
    ));
    caller.instructions.as_mut().unwrap()[3] = I::NewList {
        dst: Reg(3),
        capacity_hint: 5,
    };
    assert!(origin(&caller).is_none());

    let at_slice = |instructions: &[I], roots: &ContainerInputs| {
        graph(instructions)
            .packed_projections(instructions, roots)
            .unwrap()
            .0
            .get(&(instructions.len() - 2))
            .copied()
            .and_then(|(_, f)| f)
    };
    assert_eq!(at_slice(&body, &seeds), Some(fact));
    assert_eq!(at_slice(&body, &ContainerInputs::new()), None);
    assert!(
        graph(&body)
            .returned_projection_sources(&body)
            .unwrap()
            .is_empty()
    );
    for (source, shape) in [
        (Reg(7), fact),
        (Reg(1), Fact::List),
        (
            Reg(1),
            Fact::Packed {
                width: 1,
                float: false,
                count: 4,
            },
        ),
        (
            Reg(1),
            Fact::Packed {
                width: 2,
                float: false,
                count: 5,
            },
        ),
    ] {
        let mut altered = seeds.clone();
        altered.insert(1, (source, Some(shape)));
        assert_eq!(at_slice(&body, &altered), None);
    }
    for instruction in [
        I::NewList {
            dst: Reg(6),
            capacity_hint: 5,
        },
        mem(Mem::NewByteArray, vec![6, 4, 3]),
        I::DropTyped {
            src: Reg(2),
            type_ref: bytes.clone(),
        },
        I::RefLocal {
            dst: Reg(9),
            src: Reg(6),
        },
        mov(6, 7),
    ] {
        let mut altered = body.clone();
        altered[7] = instruction;
        assert_eq!(at_slice(&altered, &seeds), None);
    }
    let mut looped = body.to_vec();
    looped.insert(7, I::Jmp { offset: -1 });
    looped[6] = I::JmpNot {
        cond: Reg(5),
        offset: 3,
    };
    assert_eq!(at_slice(&looped, &seeds), Some(fact));
    looped[7] = I::DropTyped {
        src: Reg(2),
        type_ref: bytes,
    };
    looped[8] = I::Jmp { offset: -2 };
    assert_eq!(at_slice(&looped, &seeds), None);
}

#[test]
fn runtime_array_copy_requires_the_original_parameter_on_every_path() {
    use super::runtime_arrays;
    use verum_common::Map;
    use verum_vbc::{
        TypeId, TypeRef,
        array_storage::ArrayResultFact,
        module::{FunctionDescriptor, ParamDescriptor},
    };
    let array = TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: vec![TypeRef::Concrete(TypeId::INT)],
    };
    let mut f = FunctionDescriptor {
        register_count: 4,
        semantic_params: Some(List::from_iter([Some(array.clone())])),
        ..Default::default()
    };
    f.params.push(ParamDescriptor {
        type_ref: array.clone(),
        ..Default::default()
    });
    let body = [
        I::TryBegin { handler_offset: 8 },
        I::Len {
            dst: Reg(1),
            arr: Reg(0),
            type_hint: 0,
        },
        I::TypeResource {
            dst: Reg(2),
            type_ref: array.clone(),
        },
        I::JmpIf {
            cond: Reg(2),
            offset: 3,
        },
        I::LoadUnit { dst: Reg(0) },
        I::Jmp { offset: 2 },
        I::CloneTyped {
            src: Reg(0),
            dst: Reg(3),
            type_ref: array.clone(),
        },
        I::RetV,
        I::RethrowException,
    ];
    let inspect = |f: &FunctionDescriptor, ops: &[I]| {
        let mut inputs = Map::new();
        let needs = runtime_arrays::copies(f, ops, &flow(ops).unwrap(), &mut inputs).unwrap();
        assert_eq!(needs.is_empty(), inputs.is_empty());
        inputs.get(&6).copied()
    };
    assert_eq!(
        inspect(&f, &body),
        Some((Reg(0), Some(ArrayResultFact::List)))
    );
    for (pc, op) in [
        (0, I::TryBegin { handler_offset: 6 }),
        (
            1,
            I::RefLocal {
                dst: Reg(1),
                src: Reg(0),
            },
        ),
        (
            1,
            I::NewList {
                dst: Reg(0),
                capacity_hint: 1,
            },
        ),
        (
            2,
            I::TypeResource {
                dst: Reg(0),
                type_ref: array.clone(),
            },
        ),
        (5, I::Jmp { offset: 1 }),
        (7, I::Jmp { offset: -1 }),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert_eq!(inspect(&f, &changed), None, "mutation at {pc}");
    }
    f.params[0].is_mut = true;
    assert_eq!(inspect(&f, &body), None);
    f.params[0].is_mut = false;
    f.semantic_params = None;
    assert_eq!(inspect(&f, &body), None);
}

#[test]
fn runtime_array_literal_tracks_the_argument_and_rejects_nonlocal_or_opaque_producers() {
    use super::runtime_arrays::literal;
    use verum_vbc::instruction::RegRange;
    let body = [
        I::NewList {
            dst: Reg(0),
            capacity_hint: 1,
        },
        I::LoadI {
            dst: Reg(1),
            value: 7,
        },
        I::ListPush {
            list: Reg(0),
            val: Reg(1),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
        I::Call {
            dst: Reg(0),
            func_id: 1,
            args: RegRange::new(Reg(2), 1),
        },
        I::RetV,
    ];
    assert!(literal(&body, 4, Reg(2)));
    assert!(!literal(&body, 4, Reg(1)));
    let mut twice = body[..5].to_vec();
    twice.extend_from_slice(&body);
    assert!(literal(&twice, 9, Reg(2)));
    twice[5] = I::Nop;
    assert!(!literal(&twice, 9, Reg(2)));
    for (pc, op) in [
        (0, I::Nop),
        (
            1,
            I::JmpIf {
                cond: Reg(1),
                offset: 3,
            },
        ),
        (
            2,
            I::RefLocal {
                dst: Reg(3),
                src: Reg(0),
            },
        ),
        (
            3,
            I::Mov {
                dst: Reg(2),
                src: Reg(1),
            },
        ),
        (3, I::LoadUnit { dst: Reg(2) }),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert!(!literal(&changed, 4, Reg(2)), "mutation at {pc}");
    }
}

#[test]
fn selected_integer_overwrite_cannot_reauthorize_a_container() {
    use crate::llvm::{LlvmLoweringError, array_storage::SelectedContainer};
    use verum_vbc::{
        array_storage::ArrayResultFact,
        instruction::{BinaryIntOp, BitwiseOp, RegRange, UnaryIntOp},
    };
    let neg = |dst, src| I::UnaryI {
        op: UnaryIntOp::Neg,
        dst: Reg(dst),
        src: Reg(src),
    };
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let mul = |dst, a, b| I::BinaryI {
        op: BinaryIntOp::Mul,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    };
    let inspect = |op, restore, array, index| {
        let body = [
            I::Call {
                dst: Reg(1),
                func_id: 9,
                args: RegRange::new(Reg(0), 0),
            },
            mov(2, 1),
            op,
            restore,
            I::GetE {
                dst: Reg(4),
                arr: Reg(array),
                idx: Reg(index),
            },
            I::Ret { value: Reg(4) },
        ];
        flow(&body)
            .unwrap()
            .selected_container_inputs(&body, |id, argc| {
                (id == 9 && argc == 0).then_some(SelectedContainer::Array(ArrayResultFact::List))
            })
            .unwrap()
    };
    for (op, next, arr) in [
        (mul(3, 2, 0), I::Nop, 2),
        (mul(3, 0, 2), I::Nop, 2),
        (mul(2, 0, 0), I::Nop, 2),
        (mul(2, 0, 0), mov(3, 2), 3),
        (neg(3, 2), I::Nop, 2),
        (neg(2, 0), I::Nop, 2),
        (neg(2, 0), mov(3, 2), 3),
    ] {
        let check = inspect(op, next, arr, 0);
        assert!(check.inputs.is_none());
        assert!(matches!(
            check.checked(),
            Err(LlvmLoweringError::UnprovenArrayStorage(_))
        ));
    }
    // Recycle the array register as an integer index, or restore an
    // independent live alias. Neither use consumes an integer as an array.
    for (op, next, arr, index) in [
        (mul(2, 0, 0), I::Nop, 1, 2),
        (mul(2, 0, 0), mov(2, 1), 2, 0),
        (neg(2, 0), I::Nop, 1, 2),
        (neg(2, 0), mov(2, 1), 2, 0),
        (
            I::Bitwise {
                op: BitwiseOp::Not,
                dst: Reg(3),
                a: Reg(0),
                b: Reg(2),
            },
            I::Nop,
            2,
            0,
        ),
    ] {
        let inputs = inspect(op, next, arr, index).checked().unwrap().unwrap();
        assert_eq!(
            inputs.get(&4),
            Some(&(Reg(arr), Some(ArrayResultFact::List)))
        );
    }
}

#[test]
fn nested_arrays_require_matching_installed_and_forwarded_child_words() {
    use super::field_transfer::{
        Origin, Parent, forwarded, installation, packed_children, transfers,
    };
    use verum_vbc::{
        instruction::{CbgrSubOpcode as Cbgr, RegRange},
        module::{FunctionDescriptor, ParamDescriptor},
        types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
    };
    let mut module = VbcModule::new("nested_arrays".into());
    let child = TypeId(TypeId::FIRST_USER);
    let parent = Parent {
        owner: TypeId(child.0 + 1),
        field: 0,
    };
    let inner = TypeRef::Concrete(child);
    let outer = TypeRef::Concrete(parent.owner);
    let bytes = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U8)),
        length: 11,
    };
    for (id, ty) in [(child, bytes), (parent.owner, inner.clone())] {
        let mut record = TypeDescriptor {
            id,
            kind: TypeKind::Record,
            resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
            ..Default::default()
        };
        record.fields.push(FieldDescriptor {
            type_ref: ty.clone(),
            declaration_type: Some(ty),
            offset: 0,
            ..Default::default()
        });
        module.add_type(record);
    }
    let call = |dst, start, count| I::Call {
        dst: Reg(dst),
        func_id: 0,
        args: RegRange::new(Reg(start), count),
    };
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let local = |dst, src| I::RefLocal {
        dst: Reg(dst),
        src: Reg(src),
    };
    let copy = |dst, src, ty: &TypeRef| I::CloneTyped {
        dst: Reg(dst),
        src: Reg(src),
        type_ref: ty.clone(),
    };
    let function = |body| FunctionDescriptor {
        register_count: 16,
        instructions: Some(body),
        ..Default::default()
    };
    let mut constructor = function(vec![
        I::LoadUnit { dst: Reg(5) },
        call(2, 0, 0),
        mov(3, 2),
        local(4, 3),
        I::CallM {
            dst: Reg(7),
            receiver: Reg(1),
            method_id: 1,
            args: RegRange::new(Reg(0), 0),
        },
        mov(8, 4),
        mov(9, 7),
        call(7, 8, 2),
        I::New {
            dst: Reg(7),
            type_id: parent.owner.0,
            field_count: 1,
        },
        copy(4, 3, &inner),
        I::SetF {
            obj: Reg(7),
            field_idx: 0,
            value: Reg(4),
        },
        mov(4, 7),
        I::DropTyped {
            src: Reg(3),
            type_ref: inner.clone(),
        },
        I::Jmp { offset: 1 },
        I::Ret { value: Reg(4) },
    ]);
    constructor.return_type = outer.clone();
    constructor.semantic_return = Some(outer.clone());
    let installed = |f: &FunctionDescriptor| {
        let transfer = transfers(&module, f).pop()?;
        installation(&module, f, parent, child, &transfer)
    };
    let actual = installed(&constructor).unwrap();
    assert_eq!((actual.allocation, actual.object), (8, Reg(7)));
    assert_eq!(actual.stores.as_slice(), &[(10, 0)]);
    for (pc, op) in [
        (0, I::Jmp { offset: 10 }),
        (0, local(1, 3)),
        (6, mov(9, 11)),
        (
            4,
            I::CallM {
                dst: Reg(7),
                receiver: Reg(3),
                method_id: 1,
                args: RegRange::new(Reg(0), 0),
            },
        ),
        (
            4,
            I::LoadI {
                dst: Reg(4),
                value: 0,
            },
        ),
        (6, mov(9, 4)),
        (
            8,
            I::New {
                dst: Reg(3),
                type_id: parent.owner.0,
                field_count: 1,
            },
        ),
        (
            10,
            I::SetF {
                obj: Reg(7),
                field_idx: 0,
                value: Reg(3),
            },
        ),
        (11, mov(4, 3)),
        (
            12,
            I::DropTyped {
                src: Reg(7),
                type_ref: outer.clone(),
            },
        ),
        (13, I::Ret { value: Reg(3) }),
    ] {
        let mut malformed = constructor.clone();
        malformed.instructions.as_mut().unwrap()[pc] = op;
        assert!(installed(&malformed).is_none(), "producer at {pc}");
    }
    let mut caller = function(vec![
        mov(2, 0),
        call(3, 2, 1),
        mov(4, 3),
        local(5, 4),
        mov(6, 5),
        mov(7, 1),
        call(5, 6, 2),
        copy(8, 4, &outer),
        mov(9, 8),
        call(8, 9, 1),
        I::RetV,
    ]);
    for _ in 0..2 {
        caller.params.push(ParamDescriptor {
            type_ref: TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8))),
            ..Default::default()
        });
    }
    let tr = transfers(&module, &caller).pop().unwrap();
    assert_eq!(tr.parent, Some(parent));
    let body = caller.instructions.as_deref().unwrap();
    assert!(tr.reaches(body, (9, Reg(9))));
    assert!(!tr.supplies(body, (9, Reg(9)), tr.needs[0]));
    let plan = verum_vbc::copy_plan::build(&module, &outer).unwrap();
    assert_eq!(
        packed_children(&module, &plan, &tr)
            .unwrap()
            .values()
            .next()
            .copied(),
        Some(11)
    );
    let mut mismatched = tr.clone();
    mismatched.parent.as_mut().unwrap().field = 1;
    assert!(packed_children(&module, &plan, &mismatched).is_none());

    let slice = TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)));
    let mut forwarding = function(vec![
        I::CbgrExtended {
            sub_op: Cbgr::RefField.to_byte(),
            operands: vec![2, 0, 0],
        },
        mov(4, 2),
        mov(5, 4),
        mov(6, 1),
        call(2, 5, 2),
        mov(3, 2),
        I::RetV,
    ]);
    for ty in [outer.clone(), slice.clone()] {
        forwarding.params.push(ParamDescriptor {
            type_ref: ty,
            ..Default::default()
        });
    }
    forwarding.semantic_params = Some(List::from_iter([
        Some(TypeRef::Reference {
            inner: Box::new(outer.clone()),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier0,
        }),
        Some(TypeRef::Reference {
            inner: Box::new(slice),
            mutability: Mutability::Immutable,
            tier: CbgrTier::Tier0,
        }),
    ]));
    forwarding.return_type = TypeRef::Concrete(TypeId::UNIT);
    forwarding.semantic_return = Some(forwarding.return_type.clone());
    let loan = forwarded(&forwarding, parent).unwrap();
    assert_eq!((loan.borrow.dst, loan.call), (Reg(2), 4));
    for (pc, op) in [
        (
            0,
            I::CbgrExtended {
                sub_op: Cbgr::RefField.to_byte(),
                operands: vec![2, 0, 1],
            },
        ),
        (
            0,
            I::CbgrExtended {
                sub_op: Cbgr::RefField.to_byte(),
                operands: vec![2, 0, 0, 0],
            },
        ),
        (1, mov(4, 0)),
        (2, mov(5, 1)),
        (3, mov(6, 2)),
        (4, call(2, 4, 2)),
        (5, mov(3, 0)),
    ] {
        let mut malformed = forwarding.clone();
        malformed.instructions.as_mut().unwrap()[pc] = op;
        assert!(forwarded(&malformed, parent).is_none(), "forwarder at {pc}");
    }

    let mut reader = function(vec![
        I::GetF {
            dst: Reg(15),
            obj: Reg(0),
            field_idx: 0,
        },
        copy(2, 15, &inner),
        mov(3, 2),
        call(2, 3, 1),
        call(5, 0, 0),
        mov(6, 5),
        local(7, 6),
        mov(11, 7),
        mov(12, 1),
        call(9, 11, 2),
        local(9, 6),
        I::LoadSmallI {
            dst: Reg(7),
            value: 0,
        },
        I::LoadI {
            dst: Reg(8),
            value: 3,
        },
        I::CbgrExtended {
            sub_op: Cbgr::RefSlice.to_byte(),
            operands: vec![10, 2, 7, 8, 0, 1],
        },
        mov(11, 9),
        mov(12, 10),
        call(10, 11, 2),
        copy(13, 6, &inner),
        mov(14, 13),
        call(13, 14, 1),
        I::RetV,
    ]);
    reader.params.push(ParamDescriptor {
        type_ref: outer.clone(),
        ..Default::default()
    });
    reader.semantic_params = Some(List::from_iter([Some(outer)]));
    reader.params.push(ParamDescriptor {
        type_ref: TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8))),
        ..Default::default()
    });
    reader
        .semantic_params
        .as_mut()
        .unwrap()
        .push(Some(reader.params[1].type_ref.clone()));
    let both = transfers(&module, &reader);
    assert_eq!(both.len(), 2);
    assert!(matches!(both[0].origin,Origin::Projected{input:Reg(0),read:0,parent:p} if p==parent));
    let body = reader.instructions.as_deref().unwrap();
    assert!(both[0].supplies(body, (3, Reg(3)), both[1].needs[0]));
    assert!(both[1].supplies(body, (19, Reg(14)), both[0].needs[0]));
    assert_eq!(
        both[1]
            .loans
            .iter()
            .map(|loan| loan.call)
            .collect::<List<_>>(),
        List::from_iter([9, 16])
    );
    for (pc, op) in [
        (
            0,
            I::GetF {
                dst: Reg(15),
                obj: Reg(0),
                field_idx: 1,
            },
        ),
        (9, call(9, 12, 2)),
        (10, local(9, 5)),
        (
            11,
            I::LoadSmallI {
                dst: Reg(6),
                value: 0,
            },
        ),
        (
            13,
            I::CbgrExtended {
                sub_op: Cbgr::RefSlice.to_byte(),
                operands: vec![10, 6, 7, 8, 0, 1],
            },
        ),
        (15, mov(12, 6)),
        (15, mov(12, 7)),
        (
            13,
            I::LoadI {
                dst: Reg(10),
                value: 0,
            },
        ),
        (16, call(10, 11, 1)),
    ] {
        let mut malformed = reader.clone();
        malformed.instructions.as_mut().unwrap()[pc] = op;
        assert_eq!(transfers(&module, &malformed).len(), 1, "reader at {pc}");
    }
}

#[test]
fn lexical_context_keeps_unrelated_packed_float_storage_private() {
    use verum_vbc::{
        instruction::{CbgrSubOpcode, MemSubOpcode},
        module::Constant,
        types::{TypeId, TypeRef},
    };
    let provide = |value| I::CtxProvide { ctx_type: 1, value: Reg(value), body_offset: 0 };
    let drop_owner = || I::DropTyped {
        src: Reg(5),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: 1,
        },
    };
    // Like probe_accuracy, jump to the out-of-line cleanup setup before
    // projecting the Float array alongside an unrelated generic list.
    let body = [
        I::LoadTrue { dst: Reg(0) },
        provide(0),
        I::LoadI { dst: Reg(1), value: 1 },
        I::LoadI { dst: Reg(3), value: 0 },
        I::MemExtended {
            sub_op: MemSubOpcode::NewTypedArray.to_byte(),
            operands: vec![2, 1, 0x88, 3],
        },
        I::LoadK { dst: Reg(3), const_id: 0 },
        I::LoadI { dst: Reg(4), value: 0 },
        I::MemExtended {
            sub_op: MemSubOpcode::TypedArrayStore.to_byte(),
            operands: vec![2, 4, 3, 8],
        },
        I::Mov { dst: Reg(5), src: Reg(2) },
        I::Jmp { offset: 10 },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefSlice.to_byte(),
            operands: vec![6, 5, 4, 1, 8, 1],
        },
        I::NewList { dst: Reg(7), capacity_hint: 1 },
        I::ListPush { list: Reg(7), val: Reg(1) },
        provide(0),
        I::CtxEnd,
        I::CtxEnd,
        drop_owner(),
        I::TryEnd,
        I::RetV,
        I::TryBegin { handler_offset: 2 },
        I::Jmp { offset: -10 },
        drop_owner(),
        I::RethrowException,
    ];
    let admits = |ops: &[I]| {
        let graph = flow(ops).unwrap();
        let (inputs, _) = graph.packed_projections(ops, &Default::default()).unwrap();
        graph.private_typed_tables(ops, 0, &inputs, &[Constant::Float(3.0)]).unwrap()
            .allocations.contains(&Reg(2))
    };
    assert!(admits(&body));
    // Neither the owner nor the original temporary may be published,
    // even if the provider is immediately popped after the projection.
    for published in [2, 5] {
        let mut changed = body.clone();
        changed[13] = provide(published);
        assert!(!admits(&changed), "published r{published}");
    }
}

#[test]
fn private_float_slice_checks_the_literal_lane_before_handoff() {
    use verum_vbc::{
        instruction::{ArithSubOpcode, CbgrSubOpcode, MemSubOpcode, UnaryFloatOp},
        module::Constant,
        types::{TypeId, TypeRef},
    };
    let mem = |op: MemSubOpcode, operands| I::MemExtended {
        sub_op: op.to_byte(),
        operands,
    };
    let narrow = |operands| I::ArithExtended {
        sub_op: ArithSubOpcode::FptruncF.to_byte(),
        operands,
    };
    let drop_owner = |id| I::DropTyped {
        src: Reg(4),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(id)),
            length: 1,
        },
    };
    let body = [
        I::LoadI { dst: Reg(0), value: 1 },
        I::LoadI { dst: Reg(2), value: 0 },
        mem(MemSubOpcode::NewTypedArray, vec![1, 0, 0x84, 2]),
        I::LoadK { dst: Reg(2), const_id: 0 },
        I::UnaryF { op: UnaryFloatOp::Neg, dst: Reg(3), src: Reg(2) },
        narrow(vec![3, 3]),
        I::LoadI { dst: Reg(2), value: 0 },
        mem(MemSubOpcode::TypedArrayStore, vec![1, 2, 3, 4]),
        I::Mov { dst: Reg(4), src: Reg(1) },
        I::TryBegin { handler_offset: 6 },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefSlice.to_byte(),
            operands: vec![5, 4, 2, 0, 4, 1],
        },
        I::CmpF { op: CompareOp::Eq, dst: Reg(6), a: Reg(3), b: Reg(3) },
        drop_owner(TypeId::F32),
        I::TryEnd,
        I::Ret { value: Reg(6) },
        drop_owner(TypeId::F32),
        I::RethrowException,
    ];
    let admits = |ops: &[I], constants: &[Constant]| {
        let graph = flow(ops).unwrap();
        let (inputs, _) = graph.packed_projections(ops, &Default::default()).unwrap();
        graph.private_typed_tables(ops, 0, &inputs, constants).unwrap()
            .allocations.contains(&Reg(1))
    };
    let constants = [Constant::Float(3.5)];
    assert!(admits(&body, &constants));
    assert!(!admits(&body, &[]));
    assert!(!admits(&body, &[Constant::Int(3)]));
    for (pc, op) in [
        (2, mem(MemSubOpcode::NewTypedArray, vec![1, 0, 4, 2])),
        (5, narrow(vec![3, 1])),
        (5, narrow(vec![3, 3, 4])),
        (5, I::LoadI { dst: Reg(3), value: 0 }),
        (6, I::LoadI { dst: Reg(3), value: 0 }),
        (6, I::LoadI { dst: Reg(2), value: 1 }),
        (7, mem(MemSubOpcode::TypedArrayStore, vec![1, 2, 3, 0x84])),
        (7, mem(MemSubOpcode::TypedArrayStore, vec![1, 2, 3, 8])),
        (12, drop_owner(TypeId::U32)),
        (15, drop_owner(TypeId::U32)),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert!(!admits(&changed, &constants), "mutation at {pc}");
    }
}

#[test]
fn private_shared_slice_requires_the_live_exact_packed_owner_on_every_path() {
    use verum_vbc::{
        instruction::{CbgrSubOpcode, MemSubOpcode, UnaryFloatOp},
        types::{TypeId, TypeRef},
    };
    let slice = |operands| I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefSlice.to_byte(),
        operands,
    };
    let drop_owner = || I::DropTyped {
        src: Reg(6),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U64)),
            length: 4,
        },
    };
    // Reuse the old list register for a fresh array, then project the owner.
    let body = [
        I::NewList {
            dst: Reg(3),
            capacity_hint: 1,
        },
        I::UnaryF {
            op: UnaryFloatOp::Neg,
            dst: Reg(4),
            src: Reg(2),
        },
        I::ListPush {
            list: Reg(3),
            val: Reg(4),
        },
        I::Len {
            dst: Reg(5),
            arr: Reg(3),
            type_hint: 0,
        },
        I::LoadI {
            dst: Reg(4),
            value: 4,
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewTypedArray.to_byte(),
            operands: vec![3, 4, 8, 5],
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(3),
        },
        I::TryBegin { handler_offset: 7 },
        I::Nop,
        slice(vec![7, 6, 0, 1, 8, 1]),
        I::Nop,
        drop_owner(),
        I::TryEnd,
        I::Ret { value: Reg(1) },
        drop_owner(),
        I::RethrowException,
    ];
    let admitted = |ops: &[I]| {
        let graph = flow(ops).unwrap();
        let (projections, _) = graph.packed_projections(ops, &Default::default()).unwrap();
        let proof = graph.private_typed_tables(ops, 3, &projections, &[]).unwrap();
        assert!(proof.bounds.is_empty());
        proof.allocations.contains(&Reg(3))
    };
    assert!(admitted(&body));
    assert!(
        flow(&body)
            .unwrap()
            .private_typed_tables(&body, 3, &Default::default(), &[])
            .unwrap()
            .allocations
            .is_empty()
    );
    for (pc, op) in [
        (
            1,
            I::RefLocal {
                dst: Reg(4),
                src: Reg(3),
            },
        ),
        (
            3,
            I::JmpIf {
                cond: Reg(2),
                offset: 7,
            },
        ),
        (
            9,
            I::Mov {
                dst: Reg(4),
                src: Reg(6),
            },
        ),
        (
            9,
            I::UnaryF {
                op: UnaryFloatOp::Neg,
                dst: Reg(6),
                src: Reg(2),
            },
        ),
        (
            9,
            I::Len {
                dst: Reg(4),
                arr: Reg(3),
                type_hint: 0,
            },
        ),
        (10, slice(vec![7, 6, 0, 1, 4, 1])),
        (10, slice(vec![7, 6, 0, 1, 8])),
        (10, slice(vec![7, 6, 0, 1, 8, 1, 1])),
        (10, slice(vec![7, 3, 0, 1, 8, 1])),
        (10, slice(vec![6, 6, 0, 1, 8, 1])),
        (10, slice(vec![7, 6, 0, 3, 8, 1])),
        (
            11,
            I::GetE {
                dst: Reg(5),
                arr: Reg(6),
                idx: Reg(1),
            },
        ),
        (
            11,
            I::JmpIf {
                cond: Reg(1),
                offset: -4,
            },
        ),
        (12, I::Nop),
        (15, I::Nop),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert!(!admitted(&changed), "accepted pc {pc}: {:?}", changed[pc]);
    }
}

#[test]
fn unresolved_method_witness_stops_only_the_mandatory_call_fallthrough() {
    use verum_vbc::{
        instruction::RegRange,
        types::{TypeId, TypeParamId, TypeRef},
    };
    let staged = I::SetCallWitness {
        type_args: vec![TypeRef::Generic(TypeParamId(0))],
    };
    let call = I::CallM {
        dst: Reg(2),
        receiver: Reg(0),
        method_id: 0,
        args: RegRange::new(Reg(1), 0),
    };
    let body = [I::Nop, staged, call, I::Ret { value: Reg(2) }];
    let reaches_return = |ops: &[I]| flow(ops).unwrap().reachable[ops.len() - 1];
    let cfg = flow(&body).unwrap();
    assert!(cfg.reachable[2]); // The existing executable refusal is emitted.
    assert!(!cfg.reachable[3]);

    for (pc, replacement) in [
        (
            0,
            I::JmpIf {
                cond: Reg(1),
                offset: 2,
            },
        ), // Alternate entry at CallM
        (
            0,
            I::JmpIf {
                cond: Reg(1),
                offset: 3,
            },
        ), // Alternate entry after CallM
        (0, I::TryBegin { handler_offset: 3 }), // Exceptional edge
        (1, I::Nop),
        (
            1,
            I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::FLOAT)],
            },
        ),
        (
            1,
            I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::PTR)],
            },
        ),
        (
            2,
            I::Call {
                dst: Reg(2),
                func_id: 0,
                args: RegRange::new(Reg(0), 1),
            },
        ),
    ] {
        let mut changed = body.clone();
        changed[pc] = replacement;
        assert!(reaches_return(&changed), "{changed:?}");
    }
    // Staged side effects must remain local to a proven adjacent pair.
    assert!(reaches_return(&[
        body[1].clone(),
        I::Nop,
        body[2].clone(),
        body[3].clone()
    ]));
}

#[test]
fn immutable_slice_moves_keep_their_abi_only_when_all_origins_agree() {
    use crate::llvm::array_storage::ArrayStorage;
    use verum_vbc::{
        instruction::{MemSubOpcode, RegRange},
        module::ParamDescriptor,
        types::{CbgrTier, Mutability, TypeId, TypeRef},
    };
    let byte = TypeRef::Concrete(TypeId::U8);
    let slice = TypeRef::Slice(Box::new(byte.clone()));
    let inspect = |ops: &[I], ty: TypeRef| {
        let params = [
            ParamDescriptor {
                type_ref: ty,
                ..Default::default()
            },
            ParamDescriptor {
                type_ref: slice.clone(),
                ..Default::default()
            },
            ParamDescriptor {
                type_ref: TypeRef::Concrete(TypeId::BOOL),
                ..Default::default()
            },
        ];
        let cfg = flow(ops).unwrap();
        let mut storage = ArrayStorage::for_body(ops, &params);
        let (mut inputs, _) = cfg.packed_projections(ops, &Default::default()).unwrap();
        storage
            .classify_inputs(&cfg, ops, &params, &mut inputs, None, |_, _| None)
            .unwrap();
        storage.discharge_proved_generic_accesses(&cfg, ops, &params, &inputs);
        storage.preflight_allocations(&cfg, ops)
    };
    let get = |arr| I::GetE {
        dst: Reg(7),
        arr,
        idx: Reg(4),
    };
    let direct = [
        I::LoadI {
            dst: Reg(3),
            value: 4,
        },
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: vec![5, 3, 4],
        },
        I::Nop,
        I::JmpIf {
            cond: Reg(2),
            offset: 2,
        },
        I::Nop,
        get(Reg(0)),
        I::DropTyped {
            src: Reg(5),
            type_ref: TypeRef::Array {
                element: Box::new(byte),
                length: 4,
            },
        },
        I::Ret { value: Reg(7) },
    ];
    inspect(&direct, slice.clone()).expect("direct immutable slice");
    let mut moved = direct.clone();
    moved[3] = I::Mov {
        dst: Reg(6),
        src: Reg(0),
    };
    moved[6] = get(Reg(6));
    inspect(&moved, slice.clone()).expect("same immutable slice after a dominating move");
    let shared = TypeRef::reference(slice.clone(), Mutability::Immutable, CbgrTier::Tier0);
    inspect(&moved, shared).expect("immutable slice reference");
    let exclusive = TypeRef::reference(slice.clone(), Mutability::Mutable, CbgrTier::Tier0);
    assert_eq!(inspect(&moved, exclusive).unwrap_err().0, 2);
    let mut chained = moved.clone();
    chained[4] = I::Mov { dst: Reg(8), src: Reg(6) };
    chained[5] = I::Jmp { offset: 1 };
    chained[6] = get(Reg(8));
    inspect(&chained, slice.clone()).expect("both moves dominate the read");
    chained[5] = I::Ref { dst: Reg(9), src: Reg(6) };
    assert_eq!(inspect(&chained, slice.clone()).unwrap_err().0, 2);
    for change in [
        I::Mov {
            dst: Reg(6),
            src: Reg(5),
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(1),
        },
        I::Mov {
            dst: Reg(0),
            src: Reg(5),
        },
        I::Ref {
            dst: Reg(8),
            src: Reg(6),
        },
        I::DropRef { src: Reg(0) },
        I::DropTyped { src: Reg(8), type_ref: TypeRef::Concrete(TypeId(222)) },
        I::CloneTyped { dst: Reg(9), src: Reg(8), type_ref: TypeRef::Concrete(TypeId(222)) },
        I::Call {
            dst: Reg(8),
            func_id: 0,
            args: RegRange::new(Reg(6), 1),
        },
        I::SetE {
            arr: Reg(6),
            idx: Reg(4),
            value: Reg(3),
        },
    ] {
        let mut altered = moved.clone();
        altered[5] = change;
        assert_eq!(
            inspect(&altered, slice.clone()).unwrap_err().0,
            2,
            "{:?}",
            altered[5]
        );
    }
    let mut skipped = moved.clone();
    skipped[3] = moved[4].clone();
    skipped[4] = moved[3].clone();
    assert_eq!(inspect(&skipped, slice.clone()).unwrap_err().0, 2);
    let mut recovered = moved.clone();
    recovered[4] = I::TryBegin { handler_offset: 2 };
    recovered[5] = I::RetV;
    assert_eq!(inspect(&recovered, slice.clone()).unwrap_err().0, 2);
}

#[test]
fn returned_repetition_requires_both_conversion_operands_to_be_disjoint() {
    use verum_vbc::{
        TypeId, TypeRef,
        instruction::{FloatToIntMode, UnaryIntOp},
    };

    let module = VbcModule::new("conversion_loan".into());
    let list = Reg(2);
    let owner = Reg(6);
    // r0 is the incoming scalar and r1 selects the branch. Both the builder
    // and the handed-off owner remain protected on either arm of the join.
    let inspect = |conversion| {
        let body = [
            I::LoadI { dst: Reg(7), value: 3 },
            I::NewList { dst: list, capacity_hint: 3 },
            I::LoadI { dst: Reg(3), value: 7 },
            I::Mov { dst: Reg(4), src: Reg(3) },
            I::LoadI { dst: Reg(3), value: 0 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(3), b: Reg(7) },
            I::JmpNot { cond: Reg(5), offset: 5 },
            I::CloneTyped {
                dst: Reg(5),
                src: Reg(4),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            I::ListPush { list, val: Reg(5) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) },
            I::Jmp { offset: -5 },
            I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::INT) },
            I::Mov { dst: owner, src: list },
            I::JmpIf { cond: Reg(1), offset: 2 },
            conversion,
            I::Ret { value: owner },
        ];
        InstructionFlow::build(&module, &body)
            .unwrap()
            .returned_repeated_list(&module, &body, TypeId::INT, 3)
    };
    let conversions = |dst, src| [
        I::CvtIF { dst, src },
        I::CvtFI { dst, src, mode: FloatToIntMode::Trunc },
        I::CvtIC { dst, src },
        I::CvtCI { dst, src },
        I::CvtBI { dst, src },
        I::CvtToI { dst, src },
        I::CvtToF { dst, src },
    ];
    for op in conversions(Reg(8), Reg(0)) {
        assert_eq!(inspect(op.clone()), Some(Default::default()), "{op:?}");
    }
    for protected in [list, owner] {
        for op in conversions(Reg(8), protected)
            .into_iter()
            .chain(conversions(protected, Reg(0)))
        {
            assert_eq!(inspect(op.clone()), None, "{op:?}");
        }
    }
}

#[test]
fn float_arithmetic_preserves_only_independent_array_carriers_at_a_join() {
    use verum_vbc::{
        TypeId, TypeRef, array_storage::ArrayResultFact as Fact, instruction::BinaryFloatOp,
    };
    let ty = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
        length: 1,
    };
    let packed = || I::InitMemory {
        dst: Reg(2),
        type_ref: ty.clone(),
        zeroed: true,
    };
    let selected = |init, fill, branch| {
        // r2 and r6 initially name the same owner. The arm at pc 5
        // can affect either alias, or merely compute an unrelated value.
        let body = [
            init,
            fill,
            I::Mov {
                dst: Reg(6),
                src: Reg(2),
            },
            I::JmpNot {
                cond: Reg(7),
                offset: 3,
            },
            I::Nop,
            branch,
            I::CloneTyped {
                src: Reg(6),
                dst: Reg(8),
                type_ref: ty.clone(),
            },
            I::Ret { value: Reg(8) },
        ];
        let inputs = flow(&body)
            .unwrap()
            .packed_projections(&body, &Default::default())
            .unwrap()
            .0;
        inputs.get(&6).copied()
    };
    let list = |branch| {
        selected(
            I::NewList {
                dst: Reg(2),
                capacity_hint: 0,
            },
            I::ListPush {
                list: Reg(2),
                val: Reg(3),
            },
            branch,
        )
    };
    for op in [
        BinaryFloatOp::Add,
        BinaryFloatOp::Sub,
        BinaryFloatOp::Mul,
        BinaryFloatOp::Div,
        BinaryFloatOp::Mod,
        BinaryFloatOp::Pow,
    ] {
        let arithmetic = |dst, a, b| I::BinaryF {
            op,
            dst: Reg(dst),
            a: Reg(a),
            b: Reg(b),
        };
        assert_eq!(list(arithmetic(9, 3, 4)), Some((Reg(6), Some(Fact::List))));
        assert_eq!(
            selected(packed(), I::Nop, arithmetic(9, 3, 4)),
            Some((
                Reg(6),
                Some(Fact::Packed {
                    width: 8,
                    float: true,
                    count: 1
                })
            ))
        );
        for branch in [
            arithmetic(9, 2, 4), // left input is an alias of the owner
            arithmetic(9, 3, 6), // right input is the eventual source
            arithmetic(2, 2, 4), // read an alias before overwriting it
            arithmetic(6, 3, 4), // one arm overwrites the eventual source
        ] {
            assert_eq!(list(branch.clone()), Some((Reg(6), None)));
            assert_eq!(selected(packed(), I::Nop, branch), Some((Reg(6), None)));
        }
    }
    assert_eq!(
        list(I::SetF {
            obj: Reg(10),
            field_idx: 0,
            value: Reg(2)
        }),
        Some((Reg(6), None))
    );
    assert_eq!(
        list(I::InitMemory {
            dst: Reg(6),
            type_ref: ty.clone(),
            zeroed: true
        }),
        Some((Reg(6), None))
    );
}
