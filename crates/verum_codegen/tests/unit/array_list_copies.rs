//! T6660: only a selected producer licenses a physical List access.
use super::packed_returns::ProjectedReturn;
use super::*;
use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
use verum_fast_parser::Parser;
use verum_vbc::{
    TypeId,
    codegen::VbcCodegen,
    instruction::{Instruction as I, RegRange},
};

#[test]
fn typed_copy_intersects_the_call_site_and_seals_the_selected_result() {
    let module = VbcCodegen::new()
        .compile_module(
            &Parser::new("fn values() -> [Byte; 2] { [2 as Byte, 3 as Byte] }")
                .parse_module()
                .unwrap(),
        )
        .unwrap();
    let target = module.functions[0].id;
    let list = ProjectedReturn {
        target,
        fact: ArrayResultFact::List,
        edge: None,
        receiver: None,
    };
    let call = I::Call {
        dst: Reg(0),
        func_id: target.0,
        args: RegRange::new(Reg(0), 0),
    };
    let copy = I::CloneTyped {
        dst: Reg(2),
        src: Reg(1),
        type_ref: module.functions[0].return_type.clone(),
    };
    let mut body = [
        call.clone(),
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
        I::Jmp { offset: 4 },
        copy.clone(),
        I::TryEnd,
        I::Ret { value: Reg(2) },
        I::LoadUnit { dst: Reg(2) },
        I::TryBegin { handler_offset: 2 },
        I::Jmp { offset: -5 },
        I::RethrowException,
    ];
    let inspect = |body: &[I], select: Option<ProjectedReturn>| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        let mut storage = ArrayStorage::for_body(body, &[]);
        let mut inputs = ContainerInputs::new();
        storage
            .list_copy_inputs(&module, &flow, body, &mut inputs, |id| {
                (id == target.0).then_some(select).flatten()
            })
            .unwrap();
        (inputs, storage.projection_calls)
    };
    let (inputs, calls) = inspect(&body, Some(list));
    assert_eq!(inputs.get(&3), Some(&(Reg(1), Some(ArrayResultFact::List))));
    assert_eq!(calls.get(&0), Some(&(Reg(0), target)));
    assert!(inspect(&body, None).0.is_empty());
    let raw = ProjectedReturn {
        fact: ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 2,
        },
        ..list
    };
    assert!(inspect(&body, Some(raw)).0.is_empty());
    body[9] = copy.clone();
    let (inputs, _) = inspect(&body, Some(list));
    assert!(inputs.contains_key(&3) && !inputs.contains_key(&9));
    body[9] = I::RethrowException;
    for invalidate in [
        I::Ref {
            dst: Reg(3),
            src: Reg(0),
        },
        I::DropRef { src: Reg(0) },
        I::LoadUnit { dst: Reg(1) },
        I::NewList {
            dst: Reg(1),
            capacity_hint: 2,
        },
        call.clone(),
    ] {
        body[6] = invalidate;
        let (inputs, calls) = inspect(&body, Some(list));
        assert!(inputs.is_empty() && calls.is_empty(), "{:?}", body[6]);
    }
    // Each branch uses the same name, type and register but a different
    // producing site. Revisiting the join must revoke the tentative receipt.
    let mut split = [
        call.clone(),
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 3,
        },
        call,
        I::Mov {
            dst: Reg(1),
            src: Reg(0),
        },
        copy,
        I::Ret { value: Reg(2) },
    ];
    assert!(inspect(&split, Some(list)).0.is_empty());
    split[3] = I::Nop;
    assert!(inspect(&split, Some(list)).0.contains_key(&5));
    if let I::CloneTyped {
        type_ref: TypeRef::Array { length, .. },
        ..
    } = &mut split[5]
    {
        *length = 3;
    }
    assert!(inspect(&split, Some(list)).0.is_empty());
}

#[test]
fn record_array_read_needs_a_live_clone_and_an_independent_element_store() {
    let module = VbcCodegen::new()
        .compile_module(
            &Parser::new("type Token is { count: Int };")
                .parse_module()
                .unwrap(),
        )
        .unwrap();
    let owner = module
        .types
        .iter()
        .find(|t| module.get_string(t.name) == Some("Token"))
        .unwrap()
        .id;
    let ty = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(owner)),
        length: 1,
    };
    let mut body = [
        I::NewList {
            dst: Reg(0),
            capacity_hint: 1,
        },
        I::New {
            dst: Reg(1),
            type_id: owner.0,
            field_count: 1,
        },
        I::LoadI {
            dst: Reg(2),
            value: 73,
        },
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(2),
        },
        I::ListPush {
            list: Reg(0),
            val: Reg(1),
        },
        I::CloneTyped {
            dst: Reg(3),
            src: Reg(0),
            type_ref: ty.clone(),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::GetE {
            dst: Reg(6),
            arr: Reg(0),
            idx: Reg(5),
        },
        I::SetF {
            obj: Reg(6),
            field_idx: 0,
            value: Reg(5),
        },
        I::Nop,
        I::GetE {
            dst: Reg(6),
            arr: Reg(4),
            idx: Reg(5),
        },
        I::Ret { value: Reg(6) },
    ];
    let inspect = |body: &[I], prove: bool| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        let mut inputs = if prove {
            flow.packed_projections(body, &ContainerInputs::new())
                .unwrap()
                .0
        } else {
            ContainerInputs::new()
        };
        let mut storage = ArrayStorage::for_body(body, &[]);
        storage
            .list_copy_inputs(&module, &flow, body, &mut inputs, |_| None)
            .unwrap();
        inputs
    };
    assert_eq!(
        inspect(&body, true).get(&11),
        Some(&(Reg(4), Some(ArrayResultFact::List)))
    );
    assert!(!inspect(&body, false).contains_key(&11));
    for invalidate in [
        I::DropTyped {
            src: Reg(3),
            type_ref: ty,
        },
        I::Ref {
            dst: Reg(7),
            src: Reg(4),
        },
        I::SetF {
            obj: Reg(6),
            field_idx: 0,
            value: Reg(3),
        },
        I::SetF {
            obj: Reg(3),
            field_idx: 0,
            value: Reg(5),
        },
        I::SetF {
            obj: Reg(6),
            field_idx: 1,
            value: Reg(5),
        },
        I::Call {
            dst: Reg(2),
            func_id: 0,
            args: RegRange::new(Reg(3), 1),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(6),
        },
        I::LoadI {
            dst: Reg(5),
            value: 1,
        },
        I::LoadI {
            dst: Reg(5),
            value: -1,
        },
    ] {
        body[10] = invalidate;
        assert!(!inspect(&body, true).contains_key(&11), "{:?}", body[10]);
    }
    body[10] = I::Nop;
    if let I::CloneTyped {
        type_ref: TypeRef::Array { element, .. },
        ..
    } = &mut body[5]
    {
        **element = TypeRef::Concrete(TypeId::INT);
    }
    assert!(!inspect(&body, true).contains_key(&11));
}
