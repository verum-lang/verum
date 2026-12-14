//! T1704: native selected-body and instruction-boundary proof controls.
use super::*;
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_vbc::codegen::VbcCodegen;

#[test]
fn final_source_body_and_unique_selected_target_own_the_summary() {
    let source = r#"
fn packed() -> [Byte; 2] { let bytes: [Byte; 2] = [7, 9]; bytes }
fn listed() -> [Byte; 2] { [7 as Byte, 9 as Byte] }
"#;
    let mut module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().expect("grammar"))
        .expect("source bodies");
    let context = Context::create();
    let native = context.create_module("selected_array_returns");
    let signature = context.i64_type().fn_type(&[], false);
    let mut targets = Map::new();
    for descriptor in &module.functions {
        let name = module.get_string(descriptor.name).expect("source name");
        targets.insert(descriptor.id.0, native.add_function(name, signature, None));
    }
    let packed = module
        .functions
        .iter()
        .position(|f| module.get_string(f.name) == Some("packed"))
        .unwrap();
    let listed = module
        .functions
        .iter()
        .position(|f| module.get_string(f.name) == Some("listed"))
        .unwrap();
    let packed_target = targets[&module.functions[packed].id.0];
    let listed_target = targets[&module.functions[listed].id.0];
    let summaries = selected_source_returns(&module, |id| targets.get(&id).copied()).arrays;
    assert_eq!(
        summaries.get(&packed_target),
        Some(&ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 2
        })
    );
    assert_eq!(summaries.get(&listed_target), Some(&ArrayResultFact::List));
    module.functions[packed].has_source_body = false;
    assert!(
        !selected_source_returns(&module, |id| targets.get(&id).copied()).arrays
            .contains_key(&packed_target)
    );
    module.functions[packed].has_source_body = true;
    let saved_body = module.functions[packed].instructions.clone();
    module.functions[packed].instructions = None;
    assert!(
        !selected_source_returns(&module, |id| targets.get(&id).copied()).arrays
            .contains_key(&packed_target)
    );
    module.functions[packed].instructions = saved_body;
    let block = context.append_basic_block(packed_target, "preexisting_native_body");
    let builder = context.create_builder();
    builder.position_at_end(block);
    builder
        .build_return(Some(&context.i64_type().const_zero()))
        .unwrap();
    assert!(
        !selected_source_returns(&module, |id| targets.get(&id).copied()).arrays
            .contains_key(&packed_target)
    );
    // Matching signatures or names cannot select one of two descriptors that
    // the actual backend map resolves to the same native function.
    assert!(selected_source_returns(&module, |_| Some(listed_target)).arrays.is_empty());
}

#[test]
fn native_instruction_transfer_snapshots_same_register_moves_and_overwrites() {
    let body = [Instruction::GetE {
        dst: Reg(301),
        arr: Reg(300),
        idx: Reg(128),
    }];
    let mut storage = ArrayStorage::for_body(&body, &[]);
    let call = Instruction::Call {
        dst: Reg(270),
        func_id: 42,
        args: verum_vbc::instruction::RegRange {
            start: Reg(0),
            count: 0,
        },
    };
    storage.begin_instruction(&call);
    storage.forget_value(Reg(270));
    let packed = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: 2,
    };
    storage.call_result(Reg(270), Some(packed)).unwrap();
    storage.finish_instruction(&call).unwrap();
    for destination in [Reg(270), Reg(300)] {
        let mov = Instruction::Mov {
            dst: destination,
            src: Reg(270),
        };
        storage.begin_instruction(&mov);
        storage.forget_value(destination); // actual native set_register
        storage.finish_instruction(&mov).unwrap();
        assert_eq!(storage.get(destination), Some(packed));
        assert!(storage.is_array(destination));
    }
    let overwrite = Instruction::NewList {
        dst: Reg(300),
        capacity_hint: 0,
    };
    storage.begin_instruction(&overwrite);
    storage.forget_value(Reg(300));
    storage.finish_instruction(&overwrite).unwrap();
    assert_eq!(storage.get(Reg(300)), Some(ArrayResultFact::List));
    assert!(!storage.is_array(Reg(300)));
}

#[test]
fn unknown_native_control_flow_cannot_authorize_array_call_reads() {
    let body = [
        Instruction::Jmp { offset: 1 },
        Instruction::GetE {
            dst: Reg(2),
            arr: Reg(0),
            idx: Reg(1),
        },
    ];
    for fact in [
        None,
        Some(ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 2,
        }),
    ] {
        let mut storage = ArrayStorage::for_body(&body, &[]);
        assert!(matches!(
            storage.call_result(Reg(0), fact),
            Err(LlvmLoweringError::UnprovenArrayStorage(_))
        ));
    }
    let mut storage = ArrayStorage::for_body(&body, &[]);
    storage
        .call_result(Reg(0), Some(ArrayResultFact::List))
        .unwrap();
}

#[test]
fn only_an_independent_slice_parameter_can_cross_an_unrelated_array_allocation() {
    use verum_vbc::instruction::RegRange;
    use verum_vbc::module::ParamDescriptor;
    use verum_vbc::types::TypeId;
    let parameters = [ParamDescriptor {
        type_ref: TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8))),
        ..Default::default()
    }];
    let allocation = Instruction::MemExtended {
        sub_op: MemSubOpcode::NewByteArray.to_byte(),
        operands: vec![8, 1, 2],
    };
    let read = Instruction::GetE { dst: Reg(5), arr: Reg(0), idx: Reg(3) };
    let mut body = vec![allocation.clone(), Instruction::JmpIf { cond: Reg(4), offset: 1 }, read];
    let mut storage = ArrayStorage::for_body(&body, &parameters);
    storage.finish_instruction(&allocation).unwrap();
    for disputed in [
        Instruction::GetE { dst: Reg(6), arr: Reg(8), idx: Reg(3) },
        Instruction::Mov { dst: Reg(0), src: Reg(8) },
        Instruction::RefMut { dst: Reg(1), src: Reg(0) },
        Instruction::Call { dst: Reg(1), func_id: 0, args: RegRange { start: Reg(0), count: 1 } },
        Instruction::CbgrExtended { sub_op: verum_vbc::instruction::CbgrSubOpcode::SliceLen as u8, operands: vec![0, 6] },
    ] {
        body.push(disputed);
        let mut storage = ArrayStorage::for_body(&body, &parameters);
        assert!(matches!(storage.finish_instruction(&allocation), Err(LlvmLoweringError::UnprovenArrayStorage(_))),
            "unproved input accepted: {:?}", body.last());
        body.pop();
    }
}

#[test]
fn independent_slice_admission_checks_even_the_exceptional_cleanup_operands() {
    use verum_vbc::{module::ParamDescriptor, types::TypeId};
    let slice = TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)));
    let parameters = [ParamDescriptor { type_ref: slice.clone(), ..Default::default() }];
    let allocation = Instruction::MemExtended {
        sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![8, 1, 2],
    };
    for (released, admitted) in [(Reg(8), true), (Reg(0), false)] {
        let body = [
            Instruction::TryBegin { handler_offset: 4 },
            allocation.clone(),
            Instruction::TryEnd,
            Instruction::Jmp { offset: 3 },
            Instruction::DropTyped { src: released, type_ref: slice.clone() },
            Instruction::RethrowException,
            Instruction::GetE { dst: Reg(5), arr: Reg(0), idx: Reg(3) },
        ];
        let mut storage = ArrayStorage::for_body(&body, &parameters);
        assert_eq!(storage.finish_instruction(&allocation).is_ok(), admitted);
    }
}

#[test]
fn native_array_admission_uses_the_receiver_of_each_source_index() {
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    let independent = include_str!("../fixtures/independent_array_slice.vr");
    let mixed = r#"
        fn sample(input: &[Byte], other: [Byte; 2], high: Bool) -> Int {
            let octet = if high { input[1] } else { other[0] };
            octet as Int
        }
        fn main() -> Int { sample(b"AB", [1 as Byte, 2 as Byte], false) }
    "#;
    for (source, admitted) in [(independent, true), (mixed, false)] {
        let module = VbcCodegen::new()
            .compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
        let body = module.get_function(module.find_function_by_name("sample").unwrap())
            .unwrap().instructions.as_ref().unwrap();
        assert!(body.iter().any(|op| generic_container(op) == Some(Reg(0))));
        if admitted {
            assert!(body.iter().any(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
                if MemSubOpcode::from_byte(*sub_op) == Some(MemSubOpcode::NewTypedArray))));
        } else {
            assert!(body.iter().any(|op| generic_container(op) == Some(Reg(1))));
        }
        let frozen = verum_vbc::serialize::serialize_module(&module).unwrap();
        let mut wire = verum_vbc::deserialize::deserialize_module_validated(&frozen).unwrap();
        for function in &mut wire.functions {
            let start = function.bytecode_offset as usize;
            let end = start + function.bytecode_length as usize;
            let mut instructions = verum_vbc::bytecode::decode_instructions(&wire.bytecode[start..end]).unwrap();
            verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
            function.instructions = Some(instructions);
        }
        for image in [&module, &wire] {
            let context = Context::create();
            let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::debug("array_operands"));
            let result = lowering.lower_module(image);
            if admitted {
                result.unwrap();
                lowering.module().verify().unwrap();
            } else {
                assert!(matches!(result, Err(LlvmLoweringError::UnprovenArrayStorage(_))), "{result:?}");
            }
        }
    }
}

#[test]
fn indexed_store_preserves_the_straight_line_selected_result() {
    let call = Instruction::Call {
        dst: Reg(270),
        func_id: 42,
        args: verum_vbc::instruction::RegRange {
            start: Reg(0),
            count: 0,
        },
    };
    let store = Instruction::SetE {
        arr: Reg(270),
        idx: Reg(128),
        value: Reg(257),
    };
    let read = Instruction::GetE {
        dst: Reg(300),
        arr: Reg(270),
        idx: Reg(128),
    };
    let mut storage = ArrayStorage::for_body(&[call.clone(), store.clone(), read], &[]);
    let fact = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: 2,
    };
    storage.begin_instruction(&call);
    storage
        .call_result(Reg(270), Some(fact))
        .expect("straight-line mutation");
    storage.finish_instruction(&call).unwrap();
    storage.begin_instruction(&store);
    storage.finish_instruction(&store).unwrap();
    assert_eq!(storage.get(Reg(270)), Some(fact));
    assert!(storage.is_array(Reg(270)));
}

#[test]
fn caller_cleanup_allows_prior_access_but_discards_every_storage_fact() {
    let call = Instruction::Call {
        dst: Reg(270),
        func_id: 42,
        args: verum_vbc::instruction::RegRange {
            start: Reg(0),
            count: 0,
        },
    };
    let read = Instruction::GetE {
        dst: Reg(300),
        arr: Reg(270),
        idx: Reg(128),
    };
    let cleanup = Instruction::DropRef { src: Reg(1) };
    let mut storage = ArrayStorage::for_body(&[
        call.clone(),
        read.clone(),
        cleanup.clone(),
        Instruction::Ret { value: Reg(300) },
    ], &[]);
    let fact = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: 2,
    };
    storage.begin_instruction(&call);
    storage
        .call_result(Reg(270), Some(fact))
        .expect("cleanup is not a local branch");
    storage.finish_instruction(&call).unwrap();
    storage.begin_instruction(&read);
    storage.finish_instruction(&read).unwrap();
    assert_eq!(storage.get(Reg(270)), Some(fact));
    storage.begin_instruction(&cleanup);
    storage.finish_instruction(&cleanup).unwrap();
    assert_eq!(storage.get(Reg(270)), None, "user drop glue discards proof");
    assert!(
        storage.is_array(Reg(270)),
        "a later unknown read must still refuse"
    );
}

#[test]
fn only_unpublished_packed_allocations_keep_their_geometry_across_a_call() {
    use verum_vbc::instruction::RegRange;

    let call = |argument, count| Instruction::Call {
        dst: Reg(10), func_id: 0,
        args: RegRange { start: Reg(argument), count },
    };
    let shape = ArrayResultFact::Packed { width: 1, float: false, count: 2 };
    let simulate = |before: &[Instruction], after: &[Instruction]| {
        let mut body = before.to_vec();
        body.extend([
            Instruction::LoadI { dst: Reg(0), value: 2 },
            Instruction::LoadI { dst: Reg(2), value: 0 },
            Instruction::MemExtended {
                sub_op: MemSubOpcode::NewByteArray as u8, operands: vec![1, 0, 2],
            },
            Instruction::Mov { dst: Reg(4), src: Reg(1) },
        ]);
        body.extend_from_slice(after);
        body.push(call(8, 1));
        let mut storage = ArrayStorage::for_body(&body, &[]);
        for op in &body {
            storage.begin_instruction(op);
            storage.finish_instruction(op).unwrap();
        }
        (storage.get(Reg(1)), storage.get(Reg(4)))
    };
    let borrow = |src| Instruction::RefLocal { dst: Reg(8), src: Reg(src) };
    assert_eq!(simulate(&[], &[borrow(7)]), (Some(shape), Some(shape)));
    for (prior, after) in [
        (vec![], vec![call(1, 1)]),
        (vec![], vec![borrow(4)]),
        (vec![borrow(1)], vec![]),
        (vec![borrow(4)], vec![]),
        (vec![call(4, 1)], vec![]),
        (vec![], vec![Instruction::SetF { obj: Reg(8), field_idx: 0, value: Reg(4) }]),
        (vec![], vec![Instruction::JmpIf { cond: Reg(7), offset: 1 }]),
    ] {
        assert_eq!(simulate(&prior, &after), (None, None), "{prior:?}, {after:?}");
    }
}

#[test]
fn text_length_proof_intersects_incoming_edges_and_rechecks_backedges() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::RegRange;
    let module = VbcModule::new("text_lengths".into());
    let call = Instruction::Call {
        dst: Reg(1), func_id: 8, args: RegRange { start: Reg(0), count: 0 },
    };
    let read = Instruction::Len { dst: Reg(3), arr: Reg(1), type_hint: 5 };
    let test = |body: &[Instruction]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_container_inputs(body, |id, argc| {
            (id == 8 && argc == 0).then_some(SelectedContainer::Text)
        }).unwrap().is_some()
    };
    let mut body = [
        call.clone(), Instruction::JmpNot { cond: Reg(0), offset: 2 },
        call.clone(), read.clone(), Instruction::RetV,
    ];
    assert!(test(&body));
    body[2] = Instruction::Mov { dst: Reg(1), src: Reg(4) };
    assert!(!test(&body));
    body[2] = Instruction::RefMut { dst: Reg(2), src: Reg(1) };
    assert!(!test(&body));
    let mut repeat = [
        call, read, Instruction::Nop,
        Instruction::JmpIf { cond: Reg(0), offset: -2 }, Instruction::RetV,
    ];
    assert!(test(&repeat));
    repeat[2] = Instruction::LoadUnit { dst: Reg(1) };
    assert!(!test(&repeat));
}

#[test]
fn tuple_formation_exposes_all_sources_and_overwrites_the_destination() {
    use super::operands::{Assignment, Operands};
    let packet = |dst, start, count| Instruction::Pack { dst: Reg(dst), src_start: Reg(start), count };
    let decoded = Operands::decode(&packet(8, 7, 3)).unwrap();
    assert!(matches!(decoded.assignment, Assignment::Overwrite(Reg(8))));
    assert_eq!(decoded.escapes.as_slice(), &[Reg(7), Reg(8), Reg(9)]);
    assert!(decoded.preserves_slice_parameters(&Set::from_iter([Reg(6), Reg(10)])));
    assert!(!decoded.preserves_slice_parameters(&Set::from_iter([Reg(9)])));
    assert!(Operands::decode(&packet(0, u16::MAX, 2)).is_none());
    assert!(Operands::decode(&packet(0, u16::MAX, 0)).is_some());
}

#[test]
fn local_list_lengths_need_a_live_producer_on_every_edge() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{MemSubOpcode, RegRange};
    let module = VbcModule::new("list_lengths".into());
    let analyze = |body: &[Instruction]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_container_inputs(body, |_, _| None).unwrap()
    };
    let allocate = Instruction::NewList { dst: Reg(1), capacity_hint: 0 };
    let bytes = Instruction::MemExtended {
        sub_op: MemSubOpcode::NewByteList.to_byte(),
        operands: vec![1, 0].into(),
    };
    let len = Instruction::Len { dst: Reg(3), arr: Reg(2), type_hint: 1 };
    let mut body = [
        allocate.clone(),
        Instruction::Mov { dst: Reg(2), src: Reg(1) },
        Instruction::JmpNot { cond: Reg(0), offset: 2 },
        Instruction::LoadUnit { dst: Reg(1) },
        len.clone(),
        Instruction::RetV,
    ];
    for producer in [allocate, bytes] {
        body[0] = producer;
        let inputs = analyze(&body).expect("live List after branch");
        assert_eq!(inputs.get(&4), Some(&(Reg(2), Some(ArrayResultFact::List))));
    }
    for invalid in [
        Instruction::LoadUnit { dst: Reg(2) },
        Instruction::Mov { dst: Reg(2), src: Reg(7) },
        Instruction::RefMut { dst: Reg(4), src: Reg(2) },
        Instruction::DropRef { src: Reg(1) },
        Instruction::ListPush { list: Reg(2), val: Reg(1) },
        Instruction::ListPush { list: Reg(2), val: Reg(2) },
        Instruction::Call {
            dst: Reg(4), func_id: 7, args: RegRange { start: Reg(1), count: 1 },
        },
    ] {
        body[3] = invalid;
        assert!(analyze(&body).is_none());
    }
    body[3] = Instruction::Nop;
    body[0] = Instruction::MemExtended {
        sub_op: MemSubOpcode::NewByteList.to_byte(),
        operands: vec![1, 0, 0].into(),
    };
    assert!(analyze(&body).is_none());
    let mut loop_body = [
        Instruction::NewList { dst: Reg(2), capacity_hint: 0 },
        len,
        Instruction::Nop,
        Instruction::JmpIf { cond: Reg(0), offset: -2 },
        Instruction::RetV,
    ];
    assert!(analyze(&loop_body).is_some());
    loop_body[2] = Instruction::LoadUnit { dst: Reg(2) };
    assert!(analyze(&loop_body).is_none());
    loop_body[2] = Instruction::Nop;
    loop_body[1] = Instruction::Len { dst: Reg(3), arr: Reg(2), type_hint: 5 };
    assert!(analyze(&loop_body).is_none());
}
