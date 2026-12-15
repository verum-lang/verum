//! Control-flow admission remains structural even for unreachable instructions.
use super::InstructionFlow;
use verum_common::List;
use verum_vbc::{Instruction as I, Reg, VbcModule, instruction::CompareOp};

fn flow(instructions: &[I]) -> crate::llvm::Result<InstructionFlow> {
    InstructionFlow::build(&VbcModule::new("flow".into()), instructions)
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
            replacement, I::Ret { value: Reg(5) },
        ];
        assert!(super::field_borrow_needs_address(&copy, 0, Reg(4)).unwrap());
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
        flow(&body).unwrap().packed_projections(&body).unwrap().0.get(&pc).copied()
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
    let (inputs, slots) = flow(&body).unwrap().packed_projections(&body).unwrap();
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
        let (inputs, slots) = flow(&body).unwrap().packed_projections(&body).unwrap();
        assert!(inputs.get(&7).is_none_or(|(_, shape)| shape.is_none()), "{body:?}");
        assert!(slots.is_empty());
        body[pc] = old;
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
    let known = flow(&body).unwrap().packed_projections(&body).unwrap().0;
    assert_eq!(known.get(&4), Some(&(Reg(3), Some(ArrayResultFact::Packed { width: 1, float: false, count: 7 }))));
    body[8] = I::RetV;
    assert!(flow(&body).unwrap().packed_projections(&body).unwrap().0.is_empty());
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
        flow(&body).unwrap().packed_projections(&body).unwrap().0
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
            .private_typed_tables(ops, 2)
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
    let proof = |ops: &[I]| flow(ops).unwrap().private_typed_tables(ops, 3).unwrap();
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
            .private_typed_tables(ops, 3)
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
