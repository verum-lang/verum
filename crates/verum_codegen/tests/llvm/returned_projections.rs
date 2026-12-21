//! The projection must follow the live result of one direct call.
use super::InstructionFlow;
use verum_vbc::{
    VbcModule,
    array_storage::ArrayResultFact,
    instruction::{CbgrSubOpcode as C, Instruction as I, MemSubOpcode as M, Reg, RegRange},
};

fn graph(body: &[I]) -> InstructionFlow {
    InstructionFlow::build(&VbcModule::new("results".into()), body).unwrap()
}
fn direct(dst: u16, arg: u16) -> I {
    I::Call {
        dst: Reg(dst),
        func_id: 41,
        args: RegRange::new(Reg(arg), 1),
    }
}
fn slice() -> I {
    I::CbgrExtended {
        sub_op: C::RefSlice.to_byte(),
        operands: vec![5, 4, 1, 2, 0, 1],
    }
}

#[test]
fn loop_result_requires_the_same_unpublished_allocation_at_every_exit() {
    let body = [
        I::LoadI {
            dst: Reg(2),
            value: 4,
        },
        I::LoadSmallI {
            dst: Reg(1),
            value: 0,
        },
        I::MemExtended {
            sub_op: M::NewByteArray.to_byte(),
            operands: vec![3, 2, 1],
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::JmpNot {
            cond: Reg(0),
            offset: 4,
        },
        direct(6, 0),
        I::MemExtended {
            sub_op: M::ByteArrayStore.to_byte(),
            operands: vec![4, 1, 6],
        },
        I::Jmp { offset: -3 },
        I::Mov {
            dst: Reg(7),
            src: Reg(4),
        },
        I::Ret { value: Reg(7) },
    ];
    let returned = |b: &[I]| graph(b).returned_word(b).unwrap();
    assert_eq!(
        returned(&body),
        Some((
            2,
            Some(ArrayResultFact::Packed {
                width: 1,
                float: false,
                count: 4
            }),
            None
        ))
    );
    for op in [
        direct(6, 3), // publication of an alias on one loop iteration
        I::LoadUnit { dst: Reg(4) },
        I::RefLocal {
            dst: Reg(5),
            src: Reg(3),
        },
        I::RetV,
        I::TailCall {
            func_id: 42,
            args: RegRange::new(Reg(0), 1),
        },
        slice(),
    ] {
        let mut bad = body.clone();
        bad[5] = op;
        assert_eq!(returned(&bad), None);
    }
}

#[test]
fn multiple_slices_keep_a_call_dependency_across_cleanup_and_unrelated_calls() {
    let body = [
        I::CbgrExtended {
            sub_op: C::RefField.to_byte(),
            operands: vec![3, 0, 1],
        },
        I::CbgrExtended {
            sub_op: C::CapAttenuate.to_byte(),
            operands: vec![3, 3, 65, 0],
        },
        direct(3, 0),
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::Jmp { offset: 5 },
        slice(),
        direct(6, 5),
        slice(),
        I::Jmp { offset: 5 },
        I::TryBegin { handler_offset: 2 },
        I::Jmp { offset: -5 },
        I::DropTyped {
            src: Reg(4),
            type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT),
        },
        I::RethrowException,
        I::TryEnd,
        I::RetV,
    ];
    let projections = |b: &[I]| graph(b).returned_projection_sources(b).unwrap();
    let uses = projections(&body);
    assert_eq!(uses.len(), 2);
    assert_eq!(uses.get(&5), Some(&(Reg(4), 2)));
    assert_eq!(uses.get(&7), Some(&(Reg(4), 2)));
    assert!(graph(&body).packed_projections(&body, &Default::default()).unwrap().0.is_empty());
    for op in [
        direct(6, 3),
        I::LoadUnit { dst: Reg(4) },
        I::DropRef { src: Reg(4) },
    ] {
        let mut bad = body.clone();
        bad[6] = op;
        assert_eq!(projections(&bad).get(&7), None);
    }
    for op in [
        I::JmpIf {
            cond: Reg(0),
            offset: 8,
        },
        I::CbgrExtended {
            sub_op: C::CapAttenuate.to_byte(),
            operands: vec![3, 3, 0],
        },
        I::CbgrExtended {
            sub_op: C::RefField.to_byte(),
            operands: vec![3, 0, 1, 1],
        },
    ] {
        let mut bad = body.clone();
        bad[1] = op;
        assert!(projections(&bad).is_empty());
    }
}

fn read() -> I {
    I::GetE {
        dst: Reg(6),
        arr: Reg(4),
        idx: Reg(1),
    }
}

#[test]
fn loop_reads_are_bound_to_one_private_result_despite_other_containers() {
    let body = [
        I::TextExtended {
            sub_op: verum_vbc::instruction::TextSubOpcode::AsBytes.to_byte(),
            operands: vec![2, 0],
        },
        I::GetE {
            dst: Reg(1),
            arr: Reg(2),
            idx: Reg(1),
        },
        direct(3, 2),
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::TryBegin { handler_offset: 7 },
        I::Len {
            dst: Reg(7),
            arr: Reg(8),
            type_hint: 1,
        },
        read(),
        direct(7, 6),
        I::JmpIf {
            cond: Reg(7),
            offset: -3,
        },
        I::TryEnd,
        I::Jmp { offset: 3 },
        I::DropTyped {
            src: Reg(4),
            type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT),
        },
        I::RethrowException,
        read(),
        I::Ret { value: Reg(6) },
    ];
    let projections = |b: &[I]| graph(b).returned_projection_sources(b).unwrap();
    let uses = projections(&body);
    assert_eq!(uses.len(), 2);
    assert_eq!(uses.get(&6), Some(&(Reg(4), 2)));
    assert_eq!(uses.get(&13), Some(&(Reg(4), 2)));
    for op in [
        direct(7, 3),
        direct(4, 6),
        I::LoadUnit { dst: Reg(4) },
        I::RefLocal {
            dst: Reg(5),
            src: Reg(3),
        },
        I::SetE {
            arr: Reg(3),
            idx: Reg(1),
            value: Reg(6),
        },
        I::DropTyped {
            src: Reg(3),
            type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT),
        },
        I::GetE {
            dst: Reg(6),
            arr: Reg(2),
            idx: Reg(3),
        },
        I::Mov {
            dst: Reg(8),
            src: Reg(3),
        },
    ] {
        let mut bad = body.clone();
        bad[7] = op;
        assert!(projections(&bad).is_empty());
    }
    for op in [
        I::RefLocal {
            dst: Reg(8),
            src: Reg(4),
        },
        I::TextExtended {
            sub_op: verum_vbc::instruction::TextSubOpcode::AsBytes.to_byte(),
            operands: vec![2, 0, 0],
        },
        I::JmpIf {
            cond: Reg(0),
            offset: 4,
        },
    ] {
        let mut bad = body.clone();
        bad[0] = op;
        assert!(projections(&bad).is_empty());
    }
    // A later publication also withdraws earlier GetE authorizations.
    let mut bad = body.clone();
    bad[14] = I::Ret { value: Reg(3) };
    assert!(projections(&bad).is_empty());

    // RefListElement on an unrelated container preserves a returned array's
    // checked GetE reads, while projecting the returned array itself or a
    // malformed encoding rejects.
    let mut with_elem = body.to_vec();
    with_elem.insert(
        2,
        I::CbgrExtended {
            sub_op: C::RefListElement.to_byte(),
            operands: vec![9, 8, 1, 1],
        },
    );
    let elem_uses = projections(&with_elem);
    assert_eq!(elem_uses.get(&7), Some(&(Reg(4), 3)));
    assert_eq!(elem_uses.get(&14), Some(&(Reg(4), 3)));

    let mut bad_elem = with_elem.clone();
    bad_elem[2] = I::CbgrExtended {
        sub_op: C::RefListElement.to_byte(),
        operands: vec![9, 8, 1, 1, 0], // trailing garbage
    };
    assert!(projections(&bad_elem).is_empty());

    let mut escape_elem = body.to_vec();
    escape_elem[7] = I::CbgrExtended {
        sub_op: C::RefListElement.to_byte(),
        operands: vec![9, 4, 1, 1], // exposes returned array r4
    };
    assert!(projections(&escape_elem).is_empty());
}
