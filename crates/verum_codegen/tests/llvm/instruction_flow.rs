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
        flow(&body).unwrap().packed_projections(&body).unwrap().get(&pc).copied()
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
    let known = flow(&body).unwrap().packed_projections(&body).unwrap();
    assert_eq!(known.get(&4), Some(&(Reg(3), Some(ArrayResultFact::Packed { width: 1, float: false, count: 7 }))));
    body[8] = I::RetV;
    assert!(flow(&body).unwrap().packed_projections(&body).unwrap().is_empty());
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
        flow(&body).unwrap().packed_projections(&body).unwrap()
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
