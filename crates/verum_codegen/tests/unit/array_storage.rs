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
    let selected = selected_source_returns(&module, |id| targets.get(&id).copied());
    let summaries = &selected.arrays;
    let listed_projection = &selected.projections[&listed_target];
    assert_eq!(listed_projection.target, module.functions[listed].id);
    assert_eq!(listed_projection.fact, ArrayResultFact::List);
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
    let ambiguous = selected_source_returns(&module, |_| Some(listed_target));
    assert!(ambiguous.arrays.is_empty());
    assert!(ambiguous.projections.is_empty());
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
        let flow = crate::llvm::vbc_lowering::instruction_flow::InstructionFlow::build(
            &verum_vbc::VbcModule::new("preflight".into()), &body,
        ).unwrap();
        let (pc, error) = storage.preflight_allocations(&flow, &body).unwrap_err();
        assert_eq!(pc, 0);
        assert!(error.to_string().contains("NewByteArray produces r8"));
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
fn private_table_lowering_checks_each_dynamic_index_before_the_byte_offset() {
    use crate::llvm::{
        context::FunctionContext, instruction::lower_instruction,
        vbc_lowering::instruction_flow::InstructionFlow,
    };
    use verum_vbc::{Instruction as I, TypeId};

    let packed = |opcode: MemSubOpcode, operands| I::MemExtended {
        sub_op: opcode.to_byte(),
        operands,
    };
    let body = [
        I::LoadI {
            dst: Reg(4),
            value: 2,
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        packed(MemSubOpcode::NewTypedArray, vec![3, 4, 8, 5]),
        I::Mov {
            dst: Reg(6),
            src: Reg(3),
        },
        I::GetE {
            dst: Reg(7),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::JmpIf {
            cond: Reg(7),
            offset: 2,
        },
        packed(MemSubOpcode::TypedArrayStore, vec![6, 1, 2, 8]),
        packed(MemSubOpcode::TypedArrayLoad, vec![8, 6, 2, 8]),
        I::DropTyped {
            src: Reg(6),
            type_ref: TypeRef::Array {
                element: Box::new(TypeRef::Concrete(TypeId::INT)),
                length: 2,
            },
        },
        I::Ret { value: Reg(8) },
    ];
    let flow = InstructionFlow::build(&VbcModule::new("typed".into()), &body).unwrap();
    let mut storage = ArrayStorage::for_body(&body, &[]);
    let mut inputs = ContainerInputs::new();
    storage
        .classify_inputs(&flow, &body, &[], &mut inputs, None, |_, _| None)
        .unwrap();
    assert!(inputs.is_empty());
    assert_eq!(storage.table_bounds.get(&6), Some(&(Reg(1), 2)));
    assert_eq!(storage.table_bounds.get(&7), Some(&(Reg(2), 2)));

    // Give both instructions distinct SSA indices. The address calculation
    // must use the very word compared against the allocation extent.
    let context = Context::create();
    let module = context.create_module("typed_access");
    let ptr = context.ptr_type(Default::default());
    let word = context.i64_type();
    let signature = context
        .void_type()
        .fn_type(&[ptr.into(), word.into(), word.into()], false);
    let function = module.add_function("access", signature, None);
    let mut ctx = FunctionContext::new(&context, &module, function, "access");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(6, function.get_nth_param(0).unwrap());
    ctx.set_register(1, function.get_nth_param(1).unwrap());
    ctx.set_register(2, function.get_nth_param(2).unwrap());
    ctx.array_storage = storage;
    for pc in [6, 7] {
        ctx.set_current_vbc_instr_idx(pc);
        lower_instruction(&mut ctx, &body[pc]).unwrap();
    }
    ctx.builder().build_return(None).unwrap();
    module.verify().unwrap();
    let ir = module.print_to_string().to_string();
    assert_eq!(ir.matches("call void @verum_panic").count(), 2, "{ir}");
    for index in ["%1", "%2"] {
        let compare = ir
            .find(&format!("icmp ult i64 {index}, 2"))
            .expect("unsigned bound");
        let offset = ir
            .find(&format!("mul i64 {index}, 8"))
            .expect("byte offset");
        assert!(compare < offset, "{ir}");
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
        }).unwrap().inputs.is_some()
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
    use verum_vbc::instruction::{MemSubOpcode, RegRange, UnaryIntOp};
    let module = VbcModule::new("list_lengths".into());
    let analyze = |body: &[Instruction]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_container_inputs(body, |_, _| None).unwrap().inputs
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
    // A signed stride literal prepares a fresh List by negating the lane
    // before pushing it. Only an unrelated operand may preserve the List.
    let negate = |dst, src| Instruction::UnaryI {
        op: UnaryIntOp::Neg, dst: Reg(dst), src: Reg(src),
    };
    let signed = [
        Instruction::NewList { dst: Reg(2), capacity_hint: 1 },
        Instruction::LoadI { dst: Reg(1), value: 3 },
        negate(1, 1),
        Instruction::ListPush { list: Reg(2), val: Reg(1) },
        Instruction::Len { dst: Reg(3), arr: Reg(2), type_hint: 0 },
        Instruction::RetV,
    ];
    assert_eq!(
        analyze(&signed).unwrap().get(&4),
        Some(&(Reg(2), Some(ArrayResultFact::List))),
    );
    for invalid in [
        negate(2, 4),
        negate(4, 2),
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

#[test]
fn scalar_initializer_preserves_only_disjoint_local_list_headers() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        Instruction as I, TypeId, bytecode,
        instruction::{CompareOp, UnaryIntOp},
        module::Constant,
    };
    let mut module = VbcModule::new("scalar_initializer".into());
    module.constants.push(Constant::Float(-0.0));
    let clone = |dst, src, id| I::CloneTyped {
        dst: Reg(dst), src: Reg(src), type_ref: TypeRef::Concrete(id),
    };
    let body = [
        I::LoadI { dst: Reg(1), value: 5 },
        I::NewList { dst: Reg(2), capacity_hint: 0 },
        I::LoadK { dst: Reg(3), const_id: 0 },
        I::Mov { dst: Reg(4), src: Reg(3) },
        I::LoadI { dst: Reg(3), value: 0 },
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(3), b: Reg(1) },
        I::JmpNot { cond: Reg(5), offset: 5 },
        clone(5, 4, TypeId::FLOAT),
        I::ListPush { list: Reg(2), val: Reg(5) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) },
        I::Jmp { offset: -5 },
        I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
        I::Mov { dst: Reg(6), src: Reg(2) },
        I::Len { dst: Reg(7), arr: Reg(6), type_hint: 1 },
        I::RetV,
    ];
    let check = |ops: &[I], accepted| {
        let mut wire = Default::default();
        bytecode::encode_instructions_with_fixup(ops, &mut wire);
        let decoded = bytecode::decode_relocatable(&wire).unwrap();
        for ops in [ops, decoded.as_slice()] {
            let flow = InstructionFlow::build(&module, ops).unwrap();
            let inputs = flow.selected_container_inputs(ops, |_, _| None).unwrap().inputs;
            if accepted {
                assert_eq!(inputs.unwrap().get(&13), Some(&(Reg(6), Some(ArrayResultFact::List))));
            } else {
                assert!(inputs.is_none(), "{ops:?}");
            }
        }
    };
    check(&body, true);
    // The empty-loop exit has a live header. Any incompatible backedge
    // must invalidate it, including a clone of the header itself.
    for invalid in [
        clone(2, 4, TypeId::FLOAT),
        clone(5, 2, TypeId::FLOAT),
        clone(5, 4, TypeId::TEXT),
        clone(5, 4, TypeId(TypeId::FIRST_USER + 1)),
        I::RefMut { dst: Reg(5), src: Reg(2) },
        I::LoadUnit { dst: Reg(2) },
    ] {
        let mut altered = body.clone();
        altered[7] = invalid;
        check(&altered, false);
    }
    // No initialized prefix or fixed extent follows from a header alone.
    for op in [
        I::GetE { dst: Reg(7), arr: Reg(6), idx: Reg(3) },
        I::SetE { arr: Reg(6), idx: Reg(3), value: Reg(5) },
    ] {
        let mut altered = body.clone();
        altered[13] = op;
        check(&altered, false);
    }
}

#[test]
fn repeated_list_access_requires_the_complete_loop_and_live_origin() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        Instruction as I, TypeId, bytecode,
        instruction::{CompareOp, RegRange, UnaryIntOp},
        module::{Constant, ParamDescriptor},
        types::StringId,
    };
    let mut module = VbcModule::new("local_repeat".into());
    module.constants.push(Constant::Float(-0.0));
    module.constants.push(Constant::Int(0));
    let params = [ParamDescriptor {
        name: StringId(0),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: 5,
        },
        is_mut: false,
        default: None,
        type_name: StringId(0),
    }];
    let body = [
        I::LoadI { dst: Reg(1), value: 5 },
        I::NewList { dst: Reg(2), capacity_hint: 17 },
        I::LoadK { dst: Reg(3), const_id: 0 },
        I::Mov { dst: Reg(4), src: Reg(3) },
        I::LoadI { dst: Reg(3), value: 0 },
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(3), b: Reg(1) },
        I::JmpNot { cond: Reg(5), offset: 5 },
        I::CloneTyped { dst: Reg(5), src: Reg(4), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
        I::ListPush { list: Reg(2), val: Reg(5) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) },
        I::Jmp { offset: -5 },
        I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
        I::Mov { dst: Reg(6), src: Reg(2) },
        I::Nop,
        I::GetE { dst: Reg(3), arr: Reg(0), idx: Reg(1) },
        I::Call { func_id: 7, dst: Reg(8), args: RegRange::new(Reg(3), 1) },
        I::SetE { arr: Reg(6), idx: Reg(7), value: Reg(8) },
        I::GetE { dst: Reg(9), arr: Reg(6), idx: Reg(7) },
        I::Nop,
        I::JmpIf { cond: Reg(10), offset: -5 },
        I::RetV,
    ];
    let inspect = |ops: &[I], expected: bool| {
        let mut wire = Default::default();
        bytecode::encode_instructions_with_fixup(ops, &mut wire);
        let decoded = bytecode::decode_relocatable(&wire).unwrap();
        for body in [ops, decoded.as_slice()] {
            let flow = InstructionFlow::build(&module, body).unwrap();
            let mut storage = ArrayStorage::for_body_in(Some(&module), body, &params);
            let mut inputs = ContainerInputs::new();
            storage.classify_inputs(&flow, body, &params, &mut inputs, Some(&module), |_, _| None)
                .unwrap();
            for pc in [16, 17] {
                assert_eq!(storage.table_bounds.get(&pc).copied(), expected.then_some((Reg(7), 5)),
                    "site {pc} in {body:?}");
                assert_eq!(inputs.get(&pc).copied(), expected.then_some((Reg(6), Some(ArrayResultFact::List))));
            }
            // A proved local cannot certify the separate reference arriving in r0.
            assert!(!inputs.contains_key(&14));
            let report = storage.discharge_proved_generic_accesses(&flow, body, &params, &inputs);
            assert!(storage.check_parameters(&params).is_err());
            if expected {
                assert!(report.describe(body, &inputs).contains("GetE r0 at VBC ordinal 14"));
            }
        }
    };
    inspect(&body, true);
    // A former method receiver may be the destination of the next
    // NewList. Neither register reuse nor a declaration authorizes a
    // read. Each surviving use requires a sealed private LLVM alloca.
    let prior = I::CallM {
        dst: Reg(11), receiver: Reg(2), method_id: 7, args: RegRange::new(Reg(0), 0),
    };
    // A fact supplied by a different proof must not inherit this
    // receiver's obligation. Any one chosen access still requires it.
    {
        let mut ops = verum_common::List::from_iter([I::Nop, prior.clone()]);
        ops.extend(body[..20].iter().cloned());
        ops.push(I::CloneTyped {
            dst: Reg(12), src: Reg(6),
            type_ref: TypeRef::Array { element: Box::new(TypeRef::Concrete(TypeId::FLOAT)), length: 5 },
        });
        ops.push(I::RetV);
        let flow = InstructionFlow::build(&module, ops.as_slice()).unwrap();
        let known = (Reg(6), Some(ArrayResultFact::List));
        for selected in [0u8, 1, 2, 4, 7, 8] {
            let mut inputs = ContainerInputs::new();
            let mut bounds = verum_common::Map::new();
            let mut required = verum_common::Set::new();
            required.insert((17, Reg(3))); // independent Call argument
            if selected & 1 == 0 { inputs.insert(18, known); }
            if selected & 2 == 0 { bounds.insert(19, (Reg(7), 5)); }
            let original_copy = match selected {
                8 => (Reg(8), None), // incompatible operand
                4 | 7 => (Reg(6), None), // refinable operand
                _ => known,
            };
            inputs.insert(22, original_copy);
            flow.local_list_inputs(ops.as_slice(), Some(&module), &mut inputs, &mut bounds, &mut required)
                .unwrap();
            let used = selected & 7 != 0;
            assert!(required.contains(&(17, Reg(3))));
            assert_eq!(required.contains(&(1, Reg(2))), used, "selection {selected}");
            assert_eq!(required.len(), 1 + usize::from(used));
            assert_eq!(bounds.contains_key(&18), selected & 1 != 0);
            assert_eq!(inputs.contains_key(&19), selected & 2 != 0);
            assert_eq!(inputs[&22], if selected == 8 { original_copy } else { known });
        }
    }
    let copy = |length, id| I::CloneTyped {
        dst: Reg(12), src: Reg(6),
        type_ref: TypeRef::Array { element: Box::new(TypeRef::Concrete(id)), length },
    };
    let check_slot = |ops: &[I], receiver: Reg, live: bool, copied: bool| {
        let mut wire = Default::default();
        bytecode::encode_instructions_with_fixup(ops, &mut wire);
        let decoded = bytecode::decode_relocatable(&wire).unwrap();
        for code in [ops, decoded.as_slice()] {
            let flow = InstructionFlow::build(&module, code).unwrap();
            let mut storage = ArrayStorage::for_body_in(Some(&module), code, &params);
            let (mut inputs, _) = flow.packed_projections(code, &Default::default()).unwrap();
            storage.classify_inputs(&flow, code, &params, &mut inputs, Some(&module), |_, _| None)
                .unwrap();
            assert_eq!(storage.copy_slots.contains(&(1, receiver)), live, "{code:?}");
            assert_eq!(storage.copy_slots.len(), usize::from(live));
            for pc in [18, 19] {
                assert_eq!(storage.table_bounds.get(&pc).copied(), live.then_some((Reg(7), 5)));
                assert_eq!(inputs.get(&pc).copied(), live.then_some((Reg(6), Some(ArrayResultFact::List))));
            }
            assert_eq!(inputs.get(&22) == Some(&(Reg(6), Some(ArrayResultFact::List))), copied);
            storage.discharge_proved_generic_accesses(&flow, code, &params, &inputs);
            assert!(storage.check_parameters(&params).is_err());
        }
    };
    let step = body[7].clone();
    let valid = copy(5, TypeId::FLOAT);
    let mut reused = verum_common::List::from_iter([I::Nop, prior.clone()]);
    reused.extend(body[..20].iter().cloned());
    reused.push(valid.clone());
    reused.push(I::RetV);
    let reuse = |before: I, step: I, after: I, copy: I, live: bool, copied: bool| {
        let mut ops = reused.clone();
        ops[0] = before;
        ops[9] = step;
        ops[15] = after;
        ops[22] = copy;
        check_slot(ops.as_slice(), Reg(2), live, copied);
    };
    reuse(I::Nop, step.clone(), I::Nop, valid.clone(), true, true);
    reuse(I::Nop, step.clone(), I::Nop, copy(4, TypeId::FLOAT), true, false);
    reuse(I::Nop, step.clone(), I::Nop, copy(5, TypeId::INT), true, false);
    reuse(I::Nop, I::Nop, I::Nop, valid.clone(), false, false);
    let leak = I::RefLocal { src: Reg(2), dst: Reg(11) };
    reuse(leak.clone(), step.clone(), I::Nop, valid.clone(), false, false);
    reuse(I::Nop, step, leak, valid, false, false);
    // Rebinding the old slot is harmless once r6 holds the exact handle.
    // Rebinding r6, or taking an address from either live alias, is not.
    for (pc, mutation, live) in [
        (15, I::LoadUnit { dst: Reg(2) }, true),
        (15, I::Mov { dst: Reg(6), src: Reg(0) }, false),
        (15, I::RefMut { dst: Reg(11), src: Reg(6) }, false),
        (0, I::RefLocal { dst: Reg(11), src: Reg(6) }, false),
        (1, I::CallM {
            dst: Reg(11), receiver: Reg(2), method_id: 7, args: RegRange::new(Reg(1), 2),
        }, false),
        // An alternate path bypasses allocation and initialization.
        (0, I::JmpIf { cond: Reg(10), offset: 15 }, false),
        // Late edges must retract the tentative proofs of earlier accesses.
        (20, I::LoadUnit { dst: Reg(6) }, false),
        (20, I::RefLocal { dst: Reg(11), src: Reg(2) }, false),
        (20, I::DropRef { src: Reg(6) }, false),
    ] {
        let mut changed = reused.clone();
        changed[pc] = mutation;
        check_slot(changed.as_slice(), Reg(2), live, live);
    }
    // Variable-width wire operands cannot alias registers sharing the low byte.
    let high = Reg(258);
    let mut wide = reused.clone();
    wide[0] = I::RefLocal { src: Reg(2), dst: Reg(11) };
    wide[1] = I::CallM { dst: Reg(11), receiver: high, method_id: 7, args: RegRange::new(Reg(0), 0) };
    wide[3] = I::NewList { dst: high, capacity_hint: 17 };
    wide[10] = I::ListPush { list: high, val: Reg(5) };
    wide[14] = I::Mov { dst: Reg(6), src: high };
    check_slot(wide.as_slice(), high, true, true);
    wide[0] = I::RefLocal { src: high, dst: Reg(11) };
    check_slot(wide.as_slice(), high, false, false);
    for (pc, mutation) in [
        (2, I::LoadK { dst: Reg(3), const_id: 1 }),
        (4, I::LoadI { dst: Reg(3), value: 1 }),
        (6, I::JmpNot { cond: Reg(5), offset: 6 }),
        (7, I::CloneTyped { dst: Reg(5), src: Reg(4), type_ref: TypeRef::Concrete(TypeId::INT) }),
        (8, I::Nop),
        (9, I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(3) }),
        (10, I::Jmp { offset: -6 }),
        (13, I::RefMut { src: Reg(2), dst: Reg(11) }),
        (13, I::ListPush { list: Reg(6), val: Reg(4) }),
        (15, I::Call { func_id: 7, dst: Reg(8), args: RegRange::new(Reg(6), 1) }),
        (16, I::SetE { arr: Reg(6), idx: Reg(7), value: Reg(2) }),
        (18, I::LoadUnit { dst: Reg(6) }),
        (18, I::DropRef { src: Reg(2) }),
        // An additional entry to the handoff bypasses the induction proof.
        (18, I::JmpIf { cond: Reg(10), offset: -6 }),
    ] {
        let mut changed = body.clone();
        changed[pc] = mutation;
        inspect(&changed, false);
    }
}

#[test]
fn returned_repeated_list_requires_fresh_storage_and_an_exact_normal_exit() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_common::Set;
    use verum_vbc::{
        Instruction as I, TypeId, bytecode,
        instruction::{CompareOp, RegRange, UnaryIntOp},
        module::Constant,
    };
    let mut module = VbcModule::new("repeated_result".into());
    module.constants.push(Constant::Float(-0.0));
    module.constants.push(Constant::Int(0));
    let float = TypeId::FLOAT;
    let scalar_drop = |src| I::DropTyped {
        src: Reg(src),
        type_ref: TypeRef::Concrete(float),
    };
    let array_drop = |length| I::DropTyped {
        src: Reg(6),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(float)),
            length,
        },
    };
    let call = |src| I::Call {
        dst: Reg(3),
        func_id: 9,
        args: RegRange::new(Reg(src), 1),
    };
    let method = |recv, arg| I::CallM {
        dst: Reg(8),
        receiver: Reg(recv),
        method_id: 12,
        args: RegRange::new(Reg(arg), 1),
    };
    let body = [
        I::LoadI {
            dst: Reg(1),
            value: 5,
        },
        I::NewList {
            dst: Reg(2),
            capacity_hint: 17,
        },
        I::LoadK {
            dst: Reg(3),
            const_id: 0,
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(3),
            b: Reg(1),
        },
        I::JmpNot {
            cond: Reg(5),
            offset: 5,
        },
        I::CloneTyped {
            dst: Reg(5),
            src: Reg(4),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::ListPush {
            list: Reg(2),
            val: Reg(5),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(3),
            src: Reg(3),
        },
        I::Jmp { offset: -5 },
        I::DropTyped {
            src: Reg(4),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(2),
        },
        I::TryBegin { handler_offset: 15 },
        call(3),
        I::TryBegin { handler_offset: 7 },
        I::LoadI {
            dst: Reg(7),
            value: 1,
        },
        method(3, 7),
        I::SetE {
            arr: Reg(6),
            idx: Reg(7),
            value: Reg(8),
        },
        I::JmpIf {
            cond: Reg(9),
            offset: -3,
        },
        I::TryEnd,
        I::Jmp { offset: 3 },
        scalar_drop(8),
        I::RethrowException,
        I::Nop,
        I::Mov {
            dst: Reg(3),
            src: Reg(6),
        },
        I::TryEnd,
        I::Jmp { offset: 3 },
        array_drop(5),
        I::RethrowException,
        I::Ret { value: Reg(3) },
    ];
    let inspect = |ops: &[I], element, length, expected: Option<Set<(usize, Reg)>>| {
        let mut wire = Default::default();
        bytecode::encode_instructions_with_fixup(ops, &mut wire);
        let decoded = bytecode::decode_relocatable(&wire).unwrap();
        for code in [ops, decoded.as_slice()] {
            let flow = InstructionFlow::build(&module, code).unwrap();
            assert_eq!(
                flow.returned_repeated_list(&module, code, element, length),
                expected,
                "{code:?}"
            );
        }
    };
    inspect(
        &body,
        float,
        5,
        Some(Set::from_iter([(14, Reg(3)), (17, Reg(3))])),
    );
    inspect(&body, float, 17, None);
    inspect(&body, TypeId::INT, 5, None);
    let mut direct = verum_common::List::from_iter(body[..13].iter().cloned());
    direct.push(I::Ret { value: Reg(6) });
    inspect(direct.as_slice(), float, 5, Some(Set::new()));
    for (pc, op) in [
        (
            2,
            I::LoadK {
                dst: Reg(3),
                const_id: 1,
            },
        ),
        (8, I::Nop),
        (
            9,
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(1),
                src: Reg(3),
            },
        ),
        (
            12,
            I::Mov {
                dst: Reg(6),
                src: Reg(0),
            },
        ),
        (13, I::TryBegin { handler_offset: 12 }),
        (14, call(6)),
        (14, call(2)),
        (
            14,
            I::Ref {
                dst: Reg(7),
                src: Reg(3),
            },
        ),
        (17, method(6, 7)),
        (17, method(3, 2)),
        (17, method(9, 3)),
        (
            17,
            I::ListPush {
                list: Reg(6),
                val: Reg(8),
            },
        ),
        (17, I::LoadUnit { dst: Reg(2) }),
        (
            17,
            I::Mov {
                dst: Reg(11),
                src: Reg(6),
            },
        ),
        (
            18,
            I::SetE {
                arr: Reg(6),
                idx: Reg(2),
                value: Reg(8),
            },
        ),
        (
            18,
            I::SetE {
                arr: Reg(6),
                idx: Reg(7),
                value: Reg(6),
            },
        ),
        (
            19,
            I::JmpIf {
                cond: Reg(9),
                offset: -7,
            },
        ),
        (
            19,
            I::JmpIf {
                cond: Reg(9),
                offset: 3,
            },
        ),
        (
            19,
            I::JmpIf {
                cond: Reg(9),
                offset: 6,
            },
        ),
        (22, array_drop(5)),
        (23, I::Ret { value: Reg(6) }),
        (
            24,
            I::JmpIf {
                cond: Reg(9),
                offset: 2,
            },
        ),
        (
            24,
            I::RefMut {
                dst: Reg(4),
                src: Reg(2),
            },
        ),
        (24, array_drop(5)),
        (
            25,
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
        ),
        (28, array_drop(6)),
        (29, I::Ret { value: Reg(3) }),
        (30, I::Ret { value: Reg(4) }),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        inspect(&changed, float, 5, None);
    }
}

#[test]
fn parameter_admission_distinguishes_deferred_reads_from_unproved_local_stores() {
    use crate::llvm::{FunctionContext, vbc_lowering::instruction_flow::InstructionFlow};
    use verum_common::Shared;
    use verum_vbc::{
        Instruction as I, TypeId,
        module::{Constant, ParamDescriptor},
        types::StringId,
    };
    let mut module = VbcModule::new("array_admission".into());
    module.constants.push(Constant::Float(1.5));
    let params = [ParamDescriptor {
        name: StringId(0),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: 5,
        },
        is_mut: false,
        default: None,
        type_name: StringId(0),
    }];
    let body = [
        I::LoadI { dst: Reg(1), value: 0 },
        I::NewList { dst: Reg(2), capacity_hint: 0 },
        I::LoadK { dst: Reg(5), const_id: 0 },
        I::ListPush { list: Reg(2), val: Reg(5) },
        I::LoadFalse { dst: Reg(3) },
        I::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(1) },
        I::SetE { arr: Reg(2), idx: Reg(1), value: Reg(4) },
        I::JmpIf { cond: Reg(3), offset: -2 },
        I::RetV,
    ];
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let context = Context::create();
    let native = context.create_module("array_admission");
    let signature = context.void_type().fn_type(&[context.i64_type().into()], false);
    let function = native.add_function("fill", signature, None);
    let diagnose = |mut inputs: ContainerInputs| {
        let mut ctx = FunctionContext::with_vbc_module(&context, &native, &module, function, "fill");
        let err = ctx.initialize_array_storage(
            Shared::new(ArrayReturns::default()), &mut inputs, &flow, &body, &params,
        ).expect_err("the array parameter needs its own proof");
        let LlvmLoweringError::UnprovenArrayStorage(detail) = err else { panic!("{err}") };
        assert!(detail.starts_with("fill while checking parameters: fixed-array parameter"), "{detail}");
        assert!(detail.contains(&format!("r0, element type #{}, length 5", TypeId::FLOAT.0)), "{detail}");
        detail
    };
    let mut inputs = ContainerInputs::new();
    let detail = diagnose(inputs.clone());
    assert!(detail.contains("unproved operand SetE r2 at VBC ordinal 6"), "{detail}");
    assert!(detail.contains("first deferred read GetE r0 at VBC ordinal 5"), "{detail}");
    inputs.insert(6, (Reg(5), Some(ArrayResultFact::List)));
    assert!(diagnose(inputs.clone()).contains("SetE r2 at VBC ordinal 6 (input refers to r5)"));
    inputs.insert(6, (Reg(2), None));
    assert!(diagnose(inputs.clone()).contains("SetE r2 at VBC ordinal 6 (unknown layout)"));
    inputs.insert(6, (Reg(2), Some(ArrayResultFact::List)));
    let detail = diagnose(inputs);
    assert!(detail.contains("slice-move proof failed for reads starting with GetE r0 at VBC ordinal 5"), "{detail}");
    assert!(!detail.contains("SetE"), "{detail}");
}

#[test]
fn local_list_reads_survive_shared_views_but_not_release_or_rebinding() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{CbgrSubOpcode, Instruction as I, RegRange};
    let module = VbcModule::new("list_view_join".into());
    let body = [
        I::LoadI { dst: Reg(0), value: 1 },
        I::LoadI { dst: Reg(1), value: 0 },
        I::MemExtended {
            sub_op: MemSubOpcode::NewTypedArray.to_byte(),
            operands: vec![2, 0, 136, 1],
        },
        I::NewList { dst: Reg(3), capacity_hint: 1 },
        I::CloneTyped { src: Reg(1), dst: Reg(4), type_ref: TypeRef::Concrete(verum_vbc::TypeId::INT) },
        I::ListPush { list: Reg(3), val: Reg(4) },
        I::Mov { dst: Reg(5), src: Reg(3) },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefSlice.to_byte(),
            operands: vec![6, 5, 1, 0, 0, 1],
        },
        I::Call { dst: Reg(7), func_id: 42, args: RegRange::new(Reg(6), 1) },
        I::JmpIf { cond: Reg(7), offset: 2 },
        I::Nop,
        I::GetE { dst: Reg(8), arr: Reg(5), idx: Reg(1) },
        I::Len { dst: Reg(9), arr: Reg(5), type_hint: 0 },
        I::Nop,
        I::RetV,
    ];
    let inspect = |body: &[I]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        let mut storage = ArrayStorage::for_body(body, &[]);
        let (mut inputs, _) = flow.packed_projections(body, &ContainerInputs::new()).unwrap();
        storage.classify_inputs(&flow, body, &[], &mut inputs, None, |_, _| None).unwrap();
        storage.discharge_proved_generic_accesses(&flow, body, &[], &inputs);
        (inputs, storage.preflight_allocations(&flow, body).is_ok())
    };
    let (inputs, admitted) = inspect(&body);
    assert!(admitted);
    for pc in [11, 12] {
        assert_eq!(inputs.get(&pc), Some(&(Reg(5), Some(ArrayResultFact::List))));
    }
    for (site, change) in [
        (3, I::LoadUnit { dst: Reg(3) }),
        (8, I::Call { dst: Reg(7), func_id: 42, args: RegRange::new(Reg(3), 1) }),
        (10, I::Mov { dst: Reg(5), src: Reg(2) }),
        (10, I::RefMut { dst: Reg(10), src: Reg(5) }),
        (10, I::DropRef { src: Reg(3) }),
        (11, I::SetE { arr: Reg(5), idx: Reg(1), value: Reg(0) }),
        (12, I::Len { dst: Reg(9), arr: Reg(5), type_hint: 5 }),
    ] {
        let mut altered = body.clone();
        altered[site] = change;
        assert!(!inspect(&altered).1, "change at {site}: {:?}", altered[site]);
    }
    let mut escaped = body.clone();
    escaped[7] = I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefSlice.to_byte(),
        operands: vec![6, 5, 1, 0],
    };
    assert!(!inspect(&escaped).1, "a writable projection is not a shared view");
    escaped[7] = I::RefMut { dst: Reg(6), src: Reg(1) };
    assert!(!inspect(&escaped).1, "the index was exposed to a call");
    // Capacity never proves initialization. Change only the index after
    // the call so the slice's offset and extent remain valid.
    let mut one = body.clone();
    one[3] = I::NewList { dst: Reg(3), capacity_hint: 4 };
    one[9] = I::JmpIf { cond: Reg(7), offset: 1 };
    for value in [-1, 1, i64::MAX] {
        one[10] = I::LoadI { dst: Reg(1), value };
        assert!(!inspect(&one).1, "invalid index {value}");
    }
    let mut two = one.clone();
    two[4] = I::ListPush { list: Reg(3), val: Reg(1) };
    two[5] = I::ListPush { list: Reg(3), val: Reg(1) };
    two[10] = I::LoadSmallI { dst: Reg(1), value: 1 };
    assert!(inspect(&two).1, "element one was initialized on both paths");
    two[10] = I::LoadI { dst: Reg(1), value: 2 };
    assert!(!inspect(&two).1, "index equal to length");
    let mut conditional = body.clone();
    conditional[1] = I::LoadI { dst: Reg(1), value: 1 };
    conditional[7] = I::LoadUnit { dst: Reg(6) };
    conditional[10] = I::ListPush { list: Reg(5), val: Reg(1) };
    assert!(!inspect(&conditional).1, "only one edge pushes a second value");
    let mut joined = body.clone();
    joined[10] = I::LoadI { dst: Reg(1), value: 1 };
    assert!(!inspect(&joined).1, "conflicting indices at the join");
    let mut loop_body = body;
    loop_body[12] = I::DropRef { src: Reg(3) };
    loop_body[13] = I::JmpIf { cond: Reg(7), offset: -2 };
    assert!(!inspect(&loop_body).1, "backedge revokes the first tentative read");
}

#[test]
fn shared_list_view_requires_the_selected_field_borrow_and_live_read() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        FunctionDescriptor, Instruction as I, TypeId,
        instruction::{CbgrSubOpcode, RegRange},
        module::ParamDescriptor,
        types::{CbgrTier, Mutability},
    };
    let source = "type Frame is { sizes: List<Int>, data: [Byte; 3] }; fn dummy() -> Int { 0 }";
    let mut module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let frame = module.types.iter().find(|ty| module.get_string(ty.name) == Some("Frame"))
        .unwrap().id;
    let shared = |ty| TypeRef::reference(ty, Mutability::Immutable, CbgrTier::Tier0);
    let mut accessor = FunctionDescriptor::new(module.intern_string("dimensions"));
    accessor.params.push(ParamDescriptor {
        type_ref: shared(TypeRef::Concrete(frame)),
        ..Default::default()
    });
    let int = TypeRef::Concrete(TypeId::INT);
    accessor.return_type = shared(TypeRef::Slice(verum_common::Heap::new(int.clone())));
    let field = |index| I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefField.to_byte(),
        operands: vec![3, 0, index],
    };
    let invoke = |method_id| I::CallM {
        dst: Reg(2), receiver: Reg(3), method_id, args: RegRange::new(Reg(0), 0),
    };
    let body = [
        I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
        field(0),
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::CapAttenuate.to_byte(),
            operands: vec![3, 3, 65, 0],
        },
        I::SetCallWitness { type_args: vec![int] },
        invoke(module.intern_string("as_slice").0),
        I::Mov { dst: Reg(1), src: Reg(2) },
        I::Ret { value: Reg(1) },
    ];
    let wrong_selector = invoke(module.intern_string("Other.as_slice").0);
    let proven = |ops: &[I]| sealed_fields::returns_shared_list_view(&module, &accessor, ops);
    assert!(proven(&body));
    for (pc, replacement) in [
        (1, field(1)),
        (2, I::Nop),
        (3, I::SetCallWitness { type_args: vec![TypeRef::Concrete(TypeId::U8)] }),
        (4, wrong_selector),
        (5, I::Mov { dst: Reg(1), src: Reg(3) }),
        (5, I::LoadUnit { dst: Reg(1) }),
    ] {
        let mut modified = body.clone();
        modified[pc] = replacement;
        assert!(!proven(&modified), "{modified:?}");
    }

    let check = |alternate, access| {
        let body = [
            I::Call { dst: Reg(3), func_id: 7, args: RegRange::new(Reg(8), 1) },
            I::JmpNot { cond: Reg(2), offset: 2 },
            alternate,
            access,
            I::RetV,
        ];
        InstructionFlow::build(&module, &body).unwrap()
            .selected_container_inputs(&body, |id, count| {
                (id == 7 && count == 1).then_some(SelectedContainer::SharedListView)
            })
            .unwrap().inputs
    };
    let get = I::GetE { dst: Reg(1), arr: Reg(3), idx: Reg(0) };
    assert!(check(I::Nop, get.clone()).unwrap().is_empty());
    assert!(check(I::LoadUnit { dst: Reg(3) }, get.clone()).is_none());
    assert!(check(I::RefMut { dst: Reg(1), src: Reg(3) }, get).is_none());
    assert!(check(I::Nop, I::SetE { arr: Reg(3), idx: Reg(0), value: Reg(1) }).is_none());
}

#[test]
fn shared_list_view_follows_the_witnessed_specialization() {
    use verum_vbc::{
        Instruction as I, TypeId,
        instruction::CbgrSubOpcode,
        mono::{InstantiationGraph, SourceLocation, monomorphize_minimal},
    };
    let source = r#"
        module core.collections.list;
        public type List<T> is { public len: Int };
        implement<T> List<T> {
            public fn as_slice(&self) -> &[T] { &self[..] }
        }
    "#;
    let module =
        VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
    let generic = module.find_function_by_name("core.collections.list.List.as_slice").unwrap();
    let selector = module.get_function(generic).unwrap().name;
    let element = TypeRef::Concrete(TypeId::INT);
    let mut graph = InstantiationGraph::new();
    graph.record_instantiation(generic, vec![element.clone()], SourceLocation::default());
    let module = monomorphize_minimal(module, &graph).unwrap().module;
    let selected = module.specialized_function_id(generic, std::slice::from_ref(&element)).unwrap();
    let proven = |image: &VbcModule| sealed_fields::witnessed_list_view(image, selector, &element);
    assert!(proven(&module), "{:?}", module.get_function(selected));
    let mut absent = module.clone();
    absent.specializations.clear();
    assert!(!proven(&absent));
    assert!(!sealed_fields::witnessed_list_view(&module, selector, &TypeRef::Concrete(TypeId::U8)));

    for mutation in ["stride", "access", "base", "count", "result"] {
        let mut altered = module.clone();
        let body = altered.get_function_mut(selected).unwrap().instructions.as_mut().unwrap();
        let op = body
            .iter_mut()
            .find(|op| {
                matches!(op, I::CbgrExtended { sub_op, .. }
            if *sub_op == CbgrSubOpcode::RefSlice.to_byte())
            })
            .unwrap();
        let I::CbgrExtended { operands, .. } = op else { unreachable!() };
        match mutation {
            "stride" => operands[4] = 1,
            "access" => {
                operands.pop();
            }
            "base" => operands[1] = operands[2],
            "count" => operands[3] = operands[2],
            _ => *body.last_mut().unwrap() = I::Ret { value: Reg(0) },
        }
        assert!(!proven(&altered), "{mutation}");
    }
}

#[test]
fn inferred_list_lengths_preserve_packed_float_slice_evidence() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::bytecode;
    use verum_vbc::instruction::{CbgrSubOpcode, Instruction as I};

    // The shape and stride literals have their own list headers. Their Len
    // instructions carry no collection hint, even for an empty scalar shape.
    let body = [
        I::LoadI {
            dst: Reg(0),
            value: 3,
        },
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewTypedArray.to_byte(),
            operands: vec![1, 0, 0x84, 2],
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(1),
        },
        I::Jmp { offset: 1 },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefSlice.to_byte(),
            operands: vec![5, 4, 2, 0, 4, 1],
        },
        I::NewList {
            dst: Reg(6),
            capacity_hint: 1,
        },
        I::ListPush {
            list: Reg(6),
            val: Reg(0),
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 2,
        },
        I::Nop,
        I::Len {
            dst: Reg(7),
            arr: Reg(6),
            type_hint: 0,
        },
        I::NewList {
            dst: Reg(7),
            capacity_hint: 0,
        },
        I::Len {
            dst: Reg(6),
            arr: Reg(7),
            type_hint: 0,
        },
        I::RetV,
    ];
    let module = VbcModule::new("inferred_list_lengths".into());
    let mut wire = body.clone();
    bytecode::fixup_jump_offsets(&mut wire);
    let mut bytes = Default::default();
    bytecode::encode_instructions(&wire, &mut bytes);
    let mut decoded = bytecode::decode_instructions(&bytes).unwrap();
    bytecode::jump_offsets_to_instr_indices(&mut decoded);
    for ops in [body.as_slice(), decoded.as_slice()] {
        let flow = InstructionFlow::build(&module, ops).unwrap();
        let (mut inputs, _) = flow.packed_projections(ops, &Default::default()).unwrap();
        let mut storage = ArrayStorage::for_body(ops, &[]);
        storage
            .classify_inputs(&flow, ops, &[], &mut inputs, None, |_, _| None)
            .unwrap();
        let packed = ArrayResultFact::Packed {
            width: 4,
            count: 3,
            float: true,
        };
        assert_eq!(inputs.get(&5), Some(&(Reg(4), Some(packed))));
        assert_eq!(
            inputs.get(&10),
            Some(&(Reg(6), Some(ArrayResultFact::List)))
        );
        assert_eq!(
            inputs.get(&12),
            Some(&(Reg(7), Some(ArrayResultFact::List)))
        );
        assert!(!storage.has_generic_access);
        assert!(storage.preflight_allocations(&flow, ops).is_ok());
    }

    // Unknown does not prove storage. A missing producer, a possible packed
    // alias or a release on either incoming edge invalidates the length proof.
    for change in [
        I::LoadUnit { dst: Reg(6) },
        I::Mov {
            dst: Reg(6),
            src: Reg(4),
        },
        I::DropRef { src: Reg(6) },
    ] {
        let mut altered = body.clone();
        altered[9] = change;
        let flow = InstructionFlow::build(&module, &altered).unwrap();
        assert!(
            flow.selected_container_inputs(&altered, |_, _| None)
                .unwrap()
                .inputs
                .is_none()
        );
    }
    for type_hint in [2, 3, 4, 5, 6, 7, 255] {
        let mut altered = body.clone();
        altered[10] = I::Len {
            dst: Reg(7),
            arr: Reg(6),
            type_hint,
        };
        let flow = InstructionFlow::build(&module, &altered).unwrap();
        assert!(
            flow.selected_container_inputs(&altered, |_, _| None)
                .unwrap()
                .inputs
                .is_none()
        );
    }
}

#[test]
fn private_returned_table_is_separate_from_stable_slice_arguments() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        instruction::{Instruction as I, RegRange},
        module::ParamDescriptor,
        types::TypeId,
    };

    let module = VbcModule::new("returned_table".into());
    let params = [ParamDescriptor {
        type_ref: TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8))),
        ..Default::default()
    }];
    let shape = ArrayResultFact::Packed {
        width: 4,
        float: false,
        count: 16,
    };
    let fresh = SelectedContainer::FreshPacked(shape);
    let empty = RegRange {
        start: Reg(0),
        count: 0,
    };
    let drop_table = I::DropTyped {
        src: Reg(2),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U32)),
            length: 16,
        },
    };
    let body = [
        I::Call {
            dst: Reg(1),
            func_id: 8,
            args: empty.clone(),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::CallM {
            dst: Reg(4),
            receiver: Reg(0),
            method_id: 9,
            args: empty.clone(),
        },
        I::JmpNot {
            cond: Reg(4),
            offset: 5,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(0),
            idx: Reg(3),
        },
        I::GetE {
            dst: Reg(6),
            arr: Reg(2),
            idx: Reg(5),
        },
        I::Nop,
        I::Jmp { offset: -5 },
        drop_table.clone(),
        I::RetV,
    ];
    let inspect = |ops: &[I], source| {
        InstructionFlow::build(&module, ops)
            .unwrap()
            .private_table_reads(ops, &params, |id, argc| {
                (id == 8 && argc == 0).then_some(source)
            })
            .unwrap()
    };
    let found = inspect(&body, fresh).expect("read after a loop backedge");
    assert_eq!(found.len(), 1);
    assert_eq!(found[&6], (Reg(2), Some(shape)));
    assert!(inspect(&body, SelectedContainer::Array(shape)).is_none());
    let slice_len = |bytes: &[u8]| I::CbgrExtended {
        sub_op: verum_vbc::instruction::CbgrSubOpcode::SliceLen as u8,
        operands: bytes.iter().copied().collect(),
    };
    let mut measured = body.clone();
    measured[3] = slice_len(&[4, 0]);
    assert_eq!(inspect(&measured, fresh).unwrap(), found);
    for mutation in [
        slice_len(&[2, 0]),
        slice_len(&[4, 2]),
        slice_len(&[4, 0, 1]),
        slice_len(&[4]),
        I::Mov {
            dst: Reg(1),
            src: Reg(2),
        },
        I::LoadUnit { dst: Reg(0) },
        I::RefMut {
            dst: Reg(8),
            src: Reg(2),
        },
        I::LoadUnit { dst: Reg(2) },
        I::Mov {
            dst: Reg(7),
            src: Reg(1),
        },
        I::GetE {
            arr: Reg(1),
            dst: Reg(7),
            idx: Reg(3),
        },
        I::CallM {
            dst: Reg(7),
            receiver: Reg(2),
            method_id: 9,
            args: empty.clone(),
        },
        I::CallM {
            dst: Reg(7),
            receiver: Reg(0),
            method_id: 9,
            args: RegRange {
                start: Reg(2),
                count: 1,
            },
        },
        I::JmpIf {
            cond: Reg(4),
            offset: -6,
        },
        drop_table,
    ] {
        let mut invalid = body.clone();
        invalid[7] = mutation;
        assert!(
            inspect(&invalid, fresh).is_none(),
            "accepted {:?}",
            invalid[7]
        );
    }
}

#[test]
fn fresh_packed_counted_builders_require_a_closed_selected_chain() {
    let source = r#"
module sample.numeric;
fn build() -> [UInt32; 7] {
    let mut cells: [UInt32; 7] = [0; 7];
    let mut i: Int = 0;
    while i < 7 {
        cells[i] = i as UInt32;
        i = i + 1;
    }
    cells
}
fn pass() -> [UInt32; 7] { build() }
fn twice() -> [UInt32; 7] { pass() }
"#;
    let module = VbcCodegen::with_config(verum_vbc::codegen::CodegenConfig::new("sample.numeric"))
        .compile_module(&Parser::new(source).parse_module().expect("grammar"))
        .expect("source bodies");
    let context = Context::create();
    let native = context.create_module("closed_fresh_targets");
    let signature = context.i64_type().fn_type(&[], false);
    let mut targets = Map::new();
    for f in &module.functions {
        let name = module.get_string(f.name).unwrap();
        targets.insert(f.id.0, native.add_function(name, signature, None));
    }
    let id = |name| module.find_function_by_name(name).unwrap().0;
    let build = id("sample.numeric.build");
    let pass = id("sample.numeric.pass");
    let twice = id("sample.numeric.twice");
    let summaries = |m: &VbcModule| selected_source_returns(m, |id| targets.get(&id).copied());
    let facts = summaries(&module);
    let expected = ArrayResultFact::Packed {
        width: 4,
        float: false,
        count: 7,
    };
    for target in [build, pass, twice] {
        assert!(facts.fresh_packed.contains(&targets[&target]));
        assert_eq!(facts.arrays.get(&targets[&target]), Some(&expected));
    }
    let reject = |m: &VbcModule| {
        let facts = summaries(m);
        for target in [pass, twice] {
            assert!(!facts.fresh_packed.contains(&targets[&target]));
            assert!(!facts.arrays.contains_key(&targets[&target]));
        }
    };
    // An absent or pre-existing body, a shared target or a different ABI
    // cannot authorize the selected wrapper through its declared type.
    for mutation in 0..10 {
        let mut bad = module.clone();
        let producer = &mut bad.functions[build as usize];
        match mutation {
            0 => producer.has_source_body = false,
            1 => producer.instructions = None,
            2 => producer.semantic_return = Some(TypeRef::Concrete(verum_vbc::types::TypeId::INT)),
            3 => producer.intrinsic_name = Some(producer.name),
            4 => producer.register_count = 1,
            5 => producer.instructions.as_mut().unwrap().truncate(4),
            6 => bad.functions[pass as usize].has_source_body = false,
            7 => bad.functions[pass as usize].instructions = None,
            8 => bad.functions[pass as usize].func_id_base = u32::MAX,
            _ => bad.functions[pass as usize].is_generic = true,
        }
        reject(&bad);
    }
    let missing = selected_source_returns(&module, |id| (id != build).then(|| targets[&id]));
    assert!(missing.fresh_packed.is_empty());
    let shared = selected_source_returns(&module, |id| {
        Some(targets[&if id == build { twice } else { id }])
    });
    assert!(shared.fresh_packed.is_empty());
    let wrong_word =
        native.add_function("wrong_word", context.i32_type().fn_type(&[], false), None);
    let foreign = selected_source_returns(&module, |id| {
        Some(if id == build {
            wrong_word
        } else {
            targets[&id]
        })
    });
    assert!(foreign.fresh_packed.is_empty());

    for mutation in 0..4 {
        let mut bad = module.clone();
        let body = bad.functions[pass as usize].instructions.as_mut().unwrap();
        let Instruction::Call { func_id, args, .. } = &mut body[0] else {
            panic!("direct call")
        };
        match mutation {
            0 => *func_id = twice, // a mutually recursive pair has no allocation
            1 => *func_id = crate::llvm::context::UNRESOLVED_CALL_ID,
            2 => args.count = 1,
            _ => {
                body[1] = Instruction::LoadI {
                    dst: Reg(1),
                    value: 0,
                }
            }
        }
        reject(&bad);
    }
    for mutation in 0..8 {
        let mut bad = module.clone();
        let body = bad.functions[build as usize].instructions.as_mut().unwrap();
        let store=body.iter().position(|op|matches!(op,Instruction::MemExtended{sub_op,..} if *sub_op==MemSubOpcode::TypedArrayStore.to_byte())).unwrap();
        let Instruction::MemExtended { operands, .. } = &mut body[store] else {
            unreachable!()
        };
        match mutation {
            0 => operands.push(0), // non-canonical width payload
            1 => *operands.last_mut().unwrap() = 8,
            2 => operands[0] = 1, // wrong storage
            3 => operands[1] = 1, // the index no longer comes from the guard
            4 => {
                body[store + 1] = Instruction::LoadI {
                    dst: Reg(5),
                    value: 2,
                }
            }
            5 => {
                body[store - 1] = Instruction::Mov {
                    dst: Reg(5),
                    src: Reg(3),
                }
            }
            6 => body[store - 1] = Instruction::Jmp { offset: 2 },
            _ => {
                body[0] = Instruction::LoadI {
                    dst: Reg(1),
                    value: 6,
                }
            }
        }
        reject(&bad);
        assert!(!summaries(&bad).fresh_packed.contains(&targets[&build]));
    }
    let block = context.append_basic_block(targets[&build], "foreign_implementation");
    let builder = context.create_builder();
    builder.position_at_end(block);
    builder
        .build_return(Some(&context.i64_type().const_zero()))
        .unwrap();
    reject(&module);
}

#[test]
fn bare_calls_cannot_certify_a_forwarded_array_before_native_dispatch() {
    let source = r#"
fn build() -> [UInt32; 7] {
    let mut table: [UInt32; 7] = [0; 7];
    let mut i = 0;
    while i < 7 {
        table[i] = i as UInt32;
        i = i + 1;
    }
    table
}
fn get_table() -> [UInt32; 7] { build() }
"#;
    let mut module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().expect("grammar"))
        .expect("bare source bodies");
    let build = module.find_function_by_name("build").unwrap();
    let getter = module.find_function_by_name("get_table").unwrap();
    let context = Context::create();
    let native = context.create_module("bare_dispatch");
    let signature = context.i64_type().fn_type(&[], false);
    let allocation = native.add_function("allocation", signature, None);
    let caller = native.add_function("caller", signature, None);
    let selected = |id| {
        if id == build.0 {
            Some(allocation)
        } else if id == getter.0 {
            Some(caller)
        } else {
            None
        }
    };

    // The allocation itself is proven. A direct Call may still be
    // intercepted before the backend consults its declaration table.
    // Until dispatch shares a selection predicate, bare source names
    // cannot propagate that allocation proof through a wrapper.
    let reject = |m: &VbcModule| {
        let facts = selected_source_returns(m, selected);
        assert!(facts.fresh_packed.contains(&allocation));
        assert_eq!(
            facts.arrays.get(&allocation),
            Some(&ArrayResultFact::Packed {
                width: 4,
                float: false,
                count: 7,
            })
        );
        assert!(!facts.fresh_packed.contains(&caller));
        assert!(!facts.arrays.contains_key(&caller));
    };
    reject(&module);
    for intercepted in [
        "time_now",
        "sample.__time_now_ms_raw",
        "Channel.new",
        "llvm.sqrt",
    ] {
        let name = module.intern_string(intercepted);
        module.functions[build.0 as usize].name = name;
        reject(&module);
    }
}

#[test]
fn mixed_list_fallback_cannot_revive_a_rejected_final_access() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{CbgrSubOpcode, Instruction as I};
    let module = VbcModule::new("mixed_final_access".into());
    let classify = |producer: I, previous: I, read: I| {
        let body = [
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
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::RefSlice as u8,
                operands: vec![8, 2, 1, 0, 1, 1],
            },
            producer,
            I::Mov {
                dst: Reg(4),
                src: Reg(3),
            },
            I::JmpNot {
                cond: Reg(1),
                offset: 2,
            },
            previous,
            read,
            I::RetV,
        ];
        let flow = InstructionFlow::build(&module, &body).unwrap();
        let mut inputs = flow.packed_projections(&body, &Default::default()).unwrap().0;
        let mut storage = ArrayStorage::for_body(&body, &[]);
        storage
            .classify_inputs(&flow, &body, &[], &mut inputs, None, |_, _| None)
            .unwrap();
        // Earlier unrelated slice evidence survives both admission and refusal.
        let packed = ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 4,
        };
        assert_eq!(inputs.get(&3), Some(&(Reg(2), Some(packed))));
        assert!(storage.list_uses.is_empty());
        let result = inputs.get(&8).copied();
        assert_eq!(storage.has_generic_access, result.is_none());
        assert_eq!(
            storage.finish_instruction(&body[2]).is_ok(),
            result.is_some()
        );
        result
    };
    let bytes = I::MemExtended {
        sub_op: MemSubOpcode::NewByteList.to_byte(),
        operands: vec![3, 0],
    };
    let len = I::Len {
        dst: Reg(7),
        arr: Reg(4),
        type_hint: 1,
    };
    let get = I::GetE {
        dst: Reg(7),
        arr: Reg(4),
        idx: Reg(1),
    };
    let list = Some((Reg(4), Some(ArrayResultFact::List)));
    // The local List path proves lengths. Only the separate byte List
    // analysis can justify element reads in the same mixed body.
    let local = I::NewList {
        dst: Reg(3),
        capacity_hint: 4,
    };
    assert_eq!(classify(local.clone(), I::Nop, len.clone()), list);
    assert!(classify(local, I::Nop, get.clone()).is_none());
    assert_eq!(classify(bytes.clone(), I::Nop, len.clone()), list);
    assert_eq!(classify(bytes.clone(), I::Nop, get.clone()), list);
    for rejected in [
        I::Len {
            dst: Reg(7),
            arr: Reg(4),
            type_hint: 5,
        },
        I::GetE {
            dst: Reg(7),
            arr: Reg(4),
            idx: Reg(4),
        },
        I::GetE {
            dst: Reg(7),
            arr: Reg(4),
            idx: Reg(3),
        },
        I::GetE {
            dst: Reg(4),
            arr: Reg(4),
            idx: Reg(1),
        },
    ] {
        assert!(classify(bytes.clone(), I::Nop, rejected).is_none());
    }
    for change in [
        I::Mov {
            dst: Reg(4),
            src: Reg(2),
        },
        I::DropRef { src: Reg(3) },
    ] {
        assert!(classify(bytes.clone(), change.clone(), len.clone()).is_none());
        assert!(classify(bytes.clone(), change, get.clone()).is_none());
    }
}

#[test]
fn fresh_table_results_and_byte_list_loans_do_not_share_authority() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};
    let module = VbcModule::new("mixed_table_and_list".into());
    let table = ArrayResultFact::Packed {
        width: 4,
        float: false,
        count: 7,
    };
    let classify = |body: &[I]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        let mut inputs = flow.packed_projections(body, &Default::default()).unwrap().0;
        let mut storage = ArrayStorage::for_body(body, &[]);
        storage
            .classify_inputs(&flow, body, &[], &mut inputs, None, |id, arity| {
                (id == 42 && arity == 0).then_some(SelectedContainer::FreshPacked(table))
            })
            .unwrap();
        (storage, inputs)
    };
    let mut body = [
        I::Call {
            dst: Reg(1),
            func_id: 42,
            args: RegRange::new(Reg(0), 0),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(0),
            value: 4,
        },
        I::LoadI {
            dst: Reg(8),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: vec![9, 0, 8],
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteList.to_byte(),
            operands: vec![3, 0],
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::RefLocal {
            dst: Reg(5),
            src: Reg(4),
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(5),
        },
        I::Call {
            dst: Reg(7),
            func_id: 8,
            args: RegRange::new(Reg(6), 1),
        },
        I::JmpNot {
            cond: Reg(8),
            offset: 2,
        },
        I::Nop,
        I::Len {
            dst: Reg(7),
            arr: Reg(4),
            type_hint: 1,
        },
        I::RetV,
    ];
    let (mut storage, inputs) = classify(&body);
    assert_eq!(
        inputs.get(&12),
        Some(&(Reg(4), Some(ArrayResultFact::List)))
    );
    assert_eq!(storage.list_argument(9, 0, Reg(6)), Reg(4));
    assert_eq!(storage.list_argument(0, 0, Reg(6)), Reg(6));
    assert!(storage.call_result(Reg(1), Some(table)).is_ok());
    storage.finish_instruction(&body[0]).unwrap();
    assert_eq!(storage.get(Reg(1)), Some(table));
    storage.enter_block(&body[10]);
    assert_eq!(storage.get(Reg(1)), None);
    // Static obligations survive block transitions, never a new function.
    assert_eq!(storage.list_argument(9, 0, Reg(6)), Reg(4));
    for replacement in [
        I::Mov {
            dst: Reg(4),
            src: Reg(2),
        },
        I::GetE {
            dst: Reg(8),
            arr: Reg(2),
            idx: Reg(0),
        },
        I::DerefMut {
            ref_reg: Reg(5),
            value: Reg(2),
        },
    ] {
        body[11] = replacement;
        let (mut rejected, inputs) = classify(&body);
        assert!(inputs.is_empty());
        assert!(rejected.list_uses.is_empty());
        assert_eq!(rejected.list_argument(9, 0, Reg(6)), Reg(6));
        assert!(rejected.call_result(Reg(1), Some(table)).is_err());
    }
}

#[test]
fn signed_float_conversion_preserves_only_disjoint_loop_storage() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{bytecode, instruction::{Instruction as I, RegRange}};

    let module = VbcModule::new("float_loop_storage".into());
    let table = ArrayResultFact::Packed { width: 4, float: false, count: 7 };
    // A separate call clears straight-line facts. The local List must still
    // reach Len through the backedge, even when the conversion is in-place.
    for (dst, src, admitted) in [(10, 7, true), (7, 7, true), (10, 4, false), (4, 7, false)] {
        let body = [
            I::Call { dst: Reg(1), func_id: 42, args: RegRange::new(Reg(0), 0) },
            I::Mov { dst: Reg(2), src: Reg(1) },
            I::LoadI { dst: Reg(0), value: 4 },
            I::LoadI { dst: Reg(8), value: 0 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: vec![9, 0, 8] },
            I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: vec![3, 0] },
            I::Mov { dst: Reg(4), src: Reg(3) },
            I::Call { dst: Reg(6), func_id: 8, args: RegRange::new(Reg(0), 0) },
            I::Len { dst: Reg(7), arr: Reg(4), type_hint: 1 },
            I::CvtIF { dst: Reg(dst), src: Reg(src) },
            I::JmpIf { cond: Reg(6), offset: -2 },
            I::RetV,
        ];
        let mut wire = Default::default();
        bytecode::encode_instructions_with_fixup(&body, &mut wire);
        let decoded = bytecode::decode_relocatable(&wire).unwrap();
        for ops in [body.as_slice(), decoded.as_slice()] {
            let flow = InstructionFlow::build(&module, ops).unwrap();
            let mut storage = ArrayStorage::for_body(ops, &[]);
            let mut inputs = ContainerInputs::new();
            storage.classify_inputs(&flow, ops, &[], &mut inputs, None, |id, arity| {
                (id == 42 && arity == 0).then_some(SelectedContainer::FreshPacked(table))
            }).unwrap();
            assert_eq!(inputs.get(&8).copied(),
                admitted.then_some((Reg(4), Some(ArrayResultFact::List))), "{ops:?}");
            let result = storage.call_result(Reg(1), Some(table));
            if admitted {
                result.unwrap();
            } else {
                assert!(matches!(result, Err(LlvmLoweringError::UnprovenArrayStorage(_))), "{ops:?}");
            }
        }
    }
}

#[test]
fn private_typed_tables_do_not_change_the_carriers_of_loop_inputs() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        instruction::{Instruction as I, RegRange},
        module::ParamDescriptor,
        types::TypeId,
    };

    let module = VbcModule::new("local_tables".into());
    let list = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: vec![TypeRef::Concrete(TypeId::U8)],
    };
    let table = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 1,
    };
    let release = |src| I::DropTyped { src, type_ref: table.clone() };
    let packed = |kind: MemSubOpcode, operands| I::MemExtended {
        sub_op: kind.to_byte(),
        operands,
    };
    let exercise = |input, backedge, edit: Option<(usize, I)>| -> Result<()> {
        let params = [
            ParamDescriptor { type_ref: input, ..Default::default() },
            ParamDescriptor { type_ref: TypeRef::Concrete(TypeId::BOOL), ..Default::default() },
        ];
        // Only the unrelated List parameter and local use generic instructions.
        // Both table owners are initialized before entering the protected scope.
        let mut body = [
            I::LoadI { dst: Reg(2), value: 1 },
            I::LoadI { dst: Reg(3), value: 0 },
            I::NewList { dst: Reg(4), capacity_hint: 1 },
            I::Mov { dst: Reg(5), src: Reg(4) },
            I::ListPush { list: Reg(5), val: Reg(2) },
            I::LoadUnit { dst: Reg(7) },
            I::LoadUnit { dst: Reg(9) },
            I::TryBegin { handler_offset: 21 },
            I::LoadI { dst: Reg(2), value: 1 },
            I::LoadI { dst: Reg(3), value: 0 },
            packed(MemSubOpcode::NewTypedArray, vec![6, 2, 8, 3]),
            packed(MemSubOpcode::TypedArrayStore, vec![6, 3, 2, 8]),
            I::Mov { dst: Reg(7), src: Reg(6) },
            I::LoadI { dst: Reg(2), value: 1 },
            I::LoadI { dst: Reg(3), value: 0 },
            packed(MemSubOpcode::NewTypedArray, vec![8, 2, 8, 3]),
            packed(MemSubOpcode::TypedArrayStore, vec![8, 3, 3, 8]),
            I::Mov { dst: Reg(9), src: Reg(8) },
            I::Len { dst: Reg(10), arr: Reg(0), type_hint: 1 },
            I::GetE { dst: Reg(11), arr: Reg(5), idx: Reg(3) },
            packed(MemSubOpcode::TypedArrayLoad, vec![12, 7, 3, 8]),
            packed(MemSubOpcode::TypedArrayLoad, vec![13, 9, 3, 8]),
            backedge,
            I::JmpIf { cond: Reg(1), offset: -5 },
            release(Reg(9)),
            release(Reg(7)),
            I::TryEnd,
            I::Jmp { offset: 4 },
            release(Reg(9)),
            release(Reg(7)),
            I::RethrowException,
            I::RetV,
        ];
        if let Some((pc, op)) = edit { body[pc] = op; }
        let flow = InstructionFlow::build(&module, &body)?;
        let mut inputs = flow.packed_projections(&body, &Default::default())?.0;
        let mut storage = ArrayStorage::for_body(&body, &params);
        storage.classify_inputs(&flow, &body, &params, &mut inputs, None, |_, _| None)?;
        storage.check_parameters(&params)?;
        for op in &body {
            storage.begin_instruction(op);
            if let I::Call { dst, .. } = op {
                storage.call_result(*dst, None)?;
            }
            storage.finish_instruction(op)?;
        }
        Ok(())
    };

    let check = |input, backedge| exercise(input, backedge, None);
    check(list.clone(), I::Nop).unwrap();
    for (pc, change) in [
        (11, packed(MemSubOpcode::TypedArrayStore, vec![6, 2, 2, 8])),
        (8, I::LoadI { dst: Reg(2), value: i64::MAX }),
        (9, I::LoadI { dst: Reg(3), value: -1 }),
        (25, I::Nop),
        (29, I::RethrowException),
    ] {
        assert!(matches!(
            exercise(list.clone(), I::Nop, Some((pc, change))),
            Err(LlvmLoweringError::UnprovenArrayStorage(_))
        ), "unexpected admission after changing instruction {pc}");
    }
    // Either table can reach an earlier generic operand through the backedge.
    // An unrelated local proof must not certify an array parameter or result.
    for (input, change) in [
        (list.clone(), I::Mov { dst: Reg(5), src: Reg(7) }),
        (list.clone(), I::Mov { dst: Reg(0), src: Reg(9) }),
        (list.clone(), I::Call { dst: Reg(5), func_id: 17, args: RegRange::new(Reg(0), 0) }),
        (list.clone(), I::Len { dst: Reg(14), arr: Reg(7), type_hint: 1 }),
        (list.clone(), I::RefLocal { dst: Reg(14), src: Reg(7) }),
        (list.clone(), I::DropTyped { src: Reg(7), type_ref: table.clone() }),
        (list.clone(), I::Ret { value: Reg(6) }),
        (list.clone(), I::SetE { arr: Reg(7), idx: Reg(3), value: Reg(2) }),
        (list.clone(), I::SetE { arr: Reg(6), idx: Reg(3), value: Reg(2) }),
        (table.clone(), I::Nop),
    ] {
        let result = check(input, change.clone());
        assert!(matches!(result, Err(LlvmLoweringError::UnprovenArrayStorage(_))),
            "unexpected admission for {change:?}: {result:?}");
    }
}

#[test]
fn shared_byte_copy_has_one_borrowed_input_and_one_owned_result() {
    use verum_vbc::{Instruction as I, TypeId};
    let source = r#"
        fn snapshot(raw: &[Byte; 4]) -> [Byte; 4] { *raw }
    "#;
    let module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let descriptor = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some("snapshot"))
        .unwrap();
    let code = descriptor.instructions.as_deref().unwrap();
    let inspect = |body: &[I]| byte_copies::selected(&module, descriptor, body);
    let copy = inspect(code).expect("checked byte copy");
    let mut proof = ArrayStorage::for_body(code, &descriptor.params);
    proof.install_copy(&module, descriptor.id, code, copy);
    assert_eq!(proof.byte_reads.get(&Reg(0)), Some(&4));
    for (pc, instruction) in code.iter().enumerate() {
        proof.begin_instruction(instruction);
        if pc == copy.source_pc {
            proof.stage_copy_source(copy);
        }
        proof.finish_instruction(instruction).unwrap();
        if pc == copy.source_pc {
            assert_eq!(proof.get(copy.raw), Some(copy.fact()));
            assert!(!proof.is_array(copy.raw));
        }
        if pc == copy.source_pc + 1 {
            assert_eq!(proof.get(copy.raw), None);
            assert_eq!(proof.get(copy.output), Some(copy.fact()));
            assert!(proof.is_array(copy.output));
        }
    }
    let clone = |src, ty, length| I::CloneTyped {
        dst: copy.output,
        src,
        type_ref: TypeRef::Array {
            length,
            element: Box::new(TypeRef::Concrete(ty)),
        },
    };
    for (index, changed) in [
        (copy.source_pc - 1, I::Nop),
        (
            copy.source_pc,
            I::Deref {
                dst: copy.raw,
                ref_reg: copy.output,
            },
        ),
        (copy.source_pc + 1, clone(Reg(0), TypeId::U8, 4)),
        (copy.source_pc + 1, clone(copy.raw, TypeId::U8, 5)),
        (copy.source_pc + 1, clone(copy.raw, TypeId::U16, 4)),
        (code.len() - 1, I::Ret { value: copy.raw }),
        (code.len() - 1, I::Ret { value: Reg(0) }),
    ] {
        let mut forged = code.to_vec();
        forged[index] = changed;
        assert!(inspect(&forged).is_none(), "{forged:?}");
        let mut storage = ArrayStorage::for_body(&forged, &descriptor.params);
        storage.install_copy(&module, descriptor.id, &forged, copy);
        assert!(storage.byte_copy.is_none());
    }
}

fn inspect_copied_bytes(
    body: &[verum_vbc::Instruction],
) -> Maybe<crate::llvm::vbc_lowering::instruction_flow::copied_arrays::CopyInputs> {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::FunctionId;
    let module = VbcModule::new("copy_joins".into());
    let flow = InstructionFlow::build(&module, body).unwrap();
    flow.copied_byte_inputs(body, Some(&module), |id, argc| {
        (id < 2 && argc == 1).then_some(SelectedContainer::ByteCopy(byte_copies::ByteCopy {
            target: FunctionId(id),
            count: 4,
            source: byte_copies::CopySource::Shared,
            source_pc: 1,
            guarded: false,
            raw: Reg(1),
            output: Reg(2),
            variant: None,
        }))
    })
    .unwrap()
}

#[test]
fn reused_call_arguments_require_their_own_physical_cell_proofs() {
    use verum_vbc::{Instruction as I, instruction::RegRange};
    let call = |func_id, dst, input| I::Call {
        func_id,
        dst: Reg(dst),
        args: RegRange::new(Reg(input), 1),
    };
    // The direct call reuses its argument as its output. The subsequent
    // copy and alias reuse both input slots across an independent allocation.
    let mut body = [
        call(2, 1, 1),
        call(0, 1, 0),
        I::Mov { dst: Reg(5), src: Reg(1) },
        I::New { dst: Reg(6), type_id: 3, field_count: 1 },
        I::GetE { dst: Reg(3), arr: Reg(5), idx: Reg(4) },
        I::LoadI { dst: Reg(5), value: 1 },
        call(2, 5, 5),
        I::Ret { value: Reg(3) },
    ];
    let proof = inspect_copied_bytes(&body).expect("conditional on both private slots");
    assert_eq!(proof.call_slots.len(), 2);
    assert!(proof.call_slots.contains(&(0, Reg(1))));
    assert!(proof.call_slots.contains(&(6, Reg(5))));
    assert_eq!(proof.inputs[&4].0, Reg(5));
    let mut prefixed = verum_common::List::from_iter([I::Jmp { offset: 2 }, call(2, 1, 1)]);
    prefixed.extend(body.iter().cloned());
    let proof = inspect_copied_bytes(&prefixed).expect("only emitted calls have anchors");
    assert_eq!(proof.call_slots.len(), 2);
    assert!(proof.call_slots.contains(&(2, Reg(1))));
    assert!(proof.call_slots.contains(&(8, Reg(5))));
    // A later method use of the same cell is covered by the all-uses
    // check at the first live site. It cannot supersede that anchor.
    prefixed.push(I::Ret { value: Reg(3) });
    prefixed[9] = I::CallM {
        dst: Reg(6),
        receiver: Reg(1),
        method_id: 0,
        args: RegRange::new(Reg(0), 0),
    };
    let proof = inspect_copied_bytes(&prefixed).expect("reuse of a single cell");
    assert_eq!(proof.call_slots.len(), 2);
    assert!(proof.call_slots.contains(&(2, Reg(1))));
    // A private cell does not authorize passing the live value itself.
    for input in [1, 5] {
        body[3] = call(2, 6, input);
        assert!(inspect_copied_bytes(&body).is_none());
    }
    body[3] = I::New { dst: Reg(6), type_id: 3, field_count: 1 };
    body[0] = I::RefMut { dst: Reg(7), src: Reg(1) };
    assert!(inspect_copied_bytes(&body).is_none(), "a prior explicit address survives overwrite");
}

#[test]
fn copied_byte_inputs_do_not_merge_equal_layouts_from_distinct_owners() {
    use verum_vbc::{Instruction as I, instruction::RegRange};
    let call = |func_id| I::Call {
        func_id,
        dst: Reg(1),
        args: RegRange {
            start: Reg(0),
            count: 1,
        },
    };
    let inspect = inspect_copied_bytes;
    let mut body = [
        call(0),
        I::Mov {
            dst: Reg(5),
            src: Reg(1),
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 2,
        },
        I::Nop,
        I::GetE {
            dst: Reg(3),
            arr: Reg(1),
            idx: Reg(4),
        },
        I::Ret { value: Reg(3) },
    ];
    let accepted = inspect(&body).expect("same owner on both paths");
    assert!(accepted.call_slots.is_empty());
    let (inputs, reads) = (accepted.inputs, accepted.reads);
    assert_eq!(reads.len(), 1);
    assert_eq!(
        inputs[&4],
        (
            Reg(1),
            Some(ArrayResultFact::Packed {
                count: 4,
                width: 1,
                float: false,
            })
        )
    );
    for alternative in [
        call(1), // different producer, same extent
        call(0), // same producer, different allocation
        call(2), // unavailable producer
        I::DropTyped {
            src: Reg(5),
            type_ref: TypeRef::Concrete(verum_vbc::TypeId::INT),
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(3),
        },
    ] {
        body[3] = alternative;
        assert!(inspect(&body).is_none(), "{body:?}");
    }
    let mut looping = [
        call(0),
        body[4].clone(),
        I::Nop,
        I::JmpNot {
            cond: Reg(2),
            offset: -2,
        },
        I::Ret { value: Reg(3) },
    ];
    assert!(inspect(&looping).is_some());
    looping[2] = I::LoadI {
        dst: Reg(1),
        value: 0,
    };
    assert!(inspect(&looping).is_none());
}

#[test]
fn selected_byte_initializer_survives_only_local_bounds_setup() {
    use verum_vbc::instruction::{Instruction as I, RegRange};
    let fact = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: 4,
    };
    for scenario in [
        "whole",
        "short",
        "skipped",
        "unrecorded",
        "changed",
        "move",
        "call",
        "overwrite",
    ] {
        let mut proof = ArrayStorage::default();
        let literal = ByteInitializer {
            instruction: 0, target: verum_vbc::FunctionId(7), destination: Reg(1),
        };
        let original = ByteView { count: 4, initializer: None, storage: ViewStorage::Cell(1) };
        proof.byte_views.insert(Reg(5), original);
        let producer = I::Call {
            dst: Reg(1),
            func_id: 7,
            args: RegRange::new(Reg(0), 0),
        };
        proof.begin_instruction(&producer);
        proof.call_result(Reg(1), Some(fact)).unwrap();
        if scenario != "unrecorded" {
            proof.returned_bytes = Some(literal);
        }
        proof.finish_instruction(&producer).unwrap();
        if scenario == "skipped" {
            proof.enter_block(&I::Jmp { offset: 1 });
        }
        let mut emit = |instruction| {
            proof.begin_instruction(&instruction);
            proof.finish_instruction(&instruction).unwrap();
        };
        match scenario {
            "changed" => emit(I::LoadI {
                dst: Reg(1),
                value: 9,
            }),
            "move" => emit(I::Mov {
                dst: Reg(1),
                src: Reg(0),
            }),
            "call" => emit(producer.clone()),
            "overwrite" => emit(I::LoadI {
                dst: Reg(5),
                value: 0,
            }),
            _ => {}
        }
        emit(I::LoadSmallI {
            dst: Reg(2),
            value: 0,
        });
        emit(I::LoadI {
            dst: Reg(3),
            value: if scenario == "short" { 3 } else { 4 },
        });
        proof.observe_byte_view(Reg(4), Reg(1), Reg(2), Reg(3), 1);
        assert_eq!(
            proof.byte_views.get(&Reg(4)).copied(),
            matches!(scenario, "whole" | "overwrite").then_some(ByteView {
                count: 4, initializer: Some(literal), storage: ViewStorage::Cell(1)
            }),
            "{scenario}"
        );
        assert_eq!(
            proof.byte_views.get(&Reg(5)).copied(),
            matches!(scenario, "whole" | "short" | "changed" | "move").then_some(original),
            "{scenario}"
        );
    }
}

#[test]
fn selected_container_diagnostics_separate_an_unrelated_gap_and_a_local_barrier() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::bytecode::{decode_instruction, encode_instructions_with_fixup};
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("container_gaps".into());
    let inspect = |body: &[I]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_container_inputs(body, |id, count| {
            (id == 170 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
        })
        .unwrap()
    };
    let read = I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(6) };
    let mut body = [
        I::Len { dst: Reg(5), arr: Reg(1), type_hint: 1 },
        I::Call { dst: Reg(2), func_id: 170, args: RegRange::new(Reg(0), 1) },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::LoadI { dst: Reg(6), value: 0 },
        read.clone(),
        I::NewList { dst: Reg(8), capacity_hint: 0 },
        I::LoadI { dst: Reg(6), value: 1 },
        read,
        I::RetV,
    ];
    let mut wire = Default::default();
    encode_instructions_with_fixup(&body, &mut wire);
    let mut byte = 0;
    let offsets = body.each_ref().map(|op| {
        let start = byte;
        assert_eq!(decode_instruction(&wire, &mut byte).unwrap(), *op);
        start
    });
    let result = inspect(&body);
    assert!(result.inputs.is_none() && result.conflict.is_none());
    let explain = |encoded: &[u8]| {
        let error = LlvmLoweringError::UnprovenArrayStorage("GetE r3".into());
        let flow = InstructionFlow::build(&module, &body).unwrap();
        let LlvmLoweringError::UnprovenArrayStorage(reason) =
            SelectionStatus::Incomplete.explain(error, 4, &body, Some(encoded), &flow, |id, count| {
                (id == 170 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
            })
        else { panic!("changed rejection class"); };
        reason
    };
    let report = explain(&wire);
    for expected in [
        format!("GetE r3 at VBC ordinal 4 (wire byte +{})", offsets[4]),
        "first unproved r1: Len at ordinal 0 (wire byte +0)".into(),
        format!("first observed barrier for r3: NewList at ordinal 5 (wire byte +{})", offsets[5]),
        format!("first unproved r3: GetE at ordinal 7 (wire byte +{})", offsets[7]),
    ] {
        assert!(report.contains(expected.as_str()), "{report}");
    }
    wire.pop();
    let stale = explain(&wire);
    assert!(stale.contains("NewList at ordinal 5") && !stale.contains("wire byte"), "{stale}");
    let mut different = body.clone();
    different[1] = I::Call { dst: Reg(2), func_id: 171, args: RegRange::new(Reg(0), 1) };
    let mut unrelated = Default::default();
    encode_instructions_with_fixup(&different, &mut unrelated);
    let stale = explain(&unrelated);
    assert!(stale.contains("NewList at ordinal 5") && !stale.contains("wire byte"), "{stale}");
    assert!(result.checked().unwrap().is_none());
    body[0] = I::Nop;
    for barrier in [
        I::Mov { dst: Reg(3), src: Reg(4) },
        I::Call { dst: Reg(8), func_id: 8, args: RegRange::new(Reg(3), 1) },
        I::RefMut { dst: Reg(4), src: Reg(2) },
    ] {
        body[5] = barrier;
        let result = inspect(&body);
        assert!(result.inputs.is_none());
        let error = LlvmLoweringError::UnprovenArrayStorage("GetE r3".into());
        let flow = InstructionFlow::build(&module, &body).unwrap();
        let LlvmLoweringError::UnprovenArrayStorage(reason) =
            SelectionStatus::Incomplete.explain(error, 4, &body, None, &flow, |id, count| {
                (id == 170 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
            })
        else { panic!("changed rejection class"); };
        assert!(reason.contains("first observed barrier for r3:"), "{reason}");
        assert!(reason.contains("at ordinal 5") && !reason.contains("wire byte"), "{reason}");
        assert!(reason.contains("first unproved r3: GetE at ordinal 7"), "{reason}");
    }
    body[5] = I::Nop;
    assert!(inspect(&body).checked().unwrap().is_some());
}

#[test]
fn selected_container_diagnostics_follow_the_redefined_owner_across_an_early_exit() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("owner_reuse".into());
    let make = I::Call { dst: Reg(3), func_id: 7, args: RegRange::new(Reg(0), 1) };
    let body = [
        make.clone(),
        I::NewList { dst: Reg(8), capacity_hint: 0 },
        make,
        I::JmpIf { cond: Reg(1), offset: 3 },
        I::RefMut { dst: Reg(4), src: Reg(3) },
        I::RetV,
        I::Call { dst: Reg(8), func_id: 8, args: RegRange::new(Reg(3), 1) },
        I::LoadI { dst: Reg(6), value: 0 },
        I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(6) },
        I::RetV,
    ];
    let selected = |id: u32, count: u8| {
        (id == 7 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
    };
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let mut status = SelectionStatus::default();
    assert!(status.check(flow.selected_container_inputs(&body, selected).unwrap()).unwrap().is_none());
    let error = LlvmLoweringError::UnprovenArrayStorage("GetE r3".into());
    let LlvmLoweringError::UnprovenArrayStorage(reason) =
        status.explain(error, 8, &body, None, &flow, selected)
    else { panic!("changed rejection class"); };
    assert!(reason.contains("first observed barrier for r3: Call at ordinal 6"), "{reason}");
    assert!(!reason.contains("NewList") && !reason.contains("RefMut"), "{reason}");
}

#[test]
fn selected_container_diagnostics_budget_and_unrelated_errors_never_retry() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::Instruction as I;

    let module = VbcModule::new("container_budget".into());
    let mut body = verum_common::List::from_elem(I::Nop, SELECTION_LIMIT + 1);
    body[0] = I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(6) };
    body[SELECTION_LIMIT] = I::RetV;
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let never = |_: u32, _: u8| -> Maybe<SelectedContainer> { panic!("no selected calls should be queried") };
    let mut selection = SelectionStatus::default();
    assert!(selection.check(flow.selected_container_inputs(&body, never).unwrap()).unwrap().is_none());
    let error = LlvmLoweringError::UnprovenArrayStorage("GetE r3".into());
    let LlvmLoweringError::UnprovenArrayStorage(reason) =
        selection.explain(error, 0, &body, None, &flow, never)
    else { panic!("changed rejection class"); };
    assert!(reason.contains("GetE r3 at VBC ordinal 0"), "{reason}");
    assert!(reason.contains("4097 instructions exceed 4096"), "{reason}");
    let unrelated = LlvmLoweringError::VerificationFailed("different error".into());
    assert!(matches!(selection.explain(unrelated, 0, &body, None, &flow, never),
        LlvmLoweringError::VerificationFailed(_)));
}

#[test]
fn selected_list_read_sites_are_final_and_require_the_same_reaching_call() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("read_sites".into());
    let inspect = |body: &[I]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_list_read_sites(body, |id, arity| match (id, arity) {
            (7, 1) => Some(SelectedContainer::Array(ArrayResultFact::List)),
            (8, 1) => Some(SelectedContainer::Array(ArrayResultFact::Packed {
                width: 1, float: false, count: 3,
            })),
            _ => None,
        }).unwrap().reads
    };
    let call = |dst, id| I::Call { dst: Reg(dst), func_id: id, args: RegRange::new(Reg(0), 1) };
    let read = I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(6) };
    let index = I::LoadI { dst: Reg(6), value: 1 };
    let prefix = [
        call(2, 7),
        I::Mov { dst: Reg(3), src: Reg(2) },
        index.clone(),
        read.clone(),
        I::JmpNot { cond: Reg(1), offset: 2 },
        I::Nop,
        read.clone(),
        I::RetV,
    ];
    let expected = (Reg(3), 0);
    let valid = inspect(&prefix);
    assert_eq!(valid.get(&3), Some(&expected));
    assert_eq!(valid.get(&6), Some(&expected));
    // A value argument may share a slot with the subsequent result alias
    // only while the native receipt still names exactly that register.
    let mut reuse = prefix.clone();
    reuse[0] = I::Call { dst: Reg(2), func_id: 7, args: RegRange::new(Reg(3), 1) };
    assert_eq!(inspect(&reuse).get(&3), Some(&expected));
    for prior in [
        I::Call { dst: Reg(8), func_id: 7, args: RegRange::new(Reg(u16::MAX), 2) },
        I::TextExtended {
            sub_op: verum_vbc::instruction::TextSubOpcode::IntToText.to_byte(),
            operands: vec![1],
        },
        I::RefMut { dst: Reg(8), src: Reg(3) },
        I::Call { dst: Reg(8), func_id: 7, args: RegRange::new(Reg(3), 1) },
    ] {
        let mut body = verum_common::List::from_iter([prior]);
        body.extend(reuse.iter().cloned());
        assert!(inspect(&body).is_empty(), "{body:?}");
    }
    for barrier in [
        // The destination aliases the owner on just one incoming edge.
        I::Mov { dst: Reg(7), src: Reg(2) },
        I::Mov { dst: Reg(6), src: Reg(4) },
        I::RefMut { dst: Reg(5), src: Reg(2) },
        I::SetE { arr: Reg(2), idx: Reg(6), value: Reg(9) },
        I::CallM { dst: Reg(4), receiver: Reg(2), method_id: 8, args: RegRange::new(Reg(0), 0) },
        call(3, 7),
        call(3, 8),
        call(9, 42),
    ] {
        let mut body = prefix.clone();
        body[5] = barrier;
        let reads = inspect(&body);
        assert_eq!(reads.get(&3), Some(&expected));
        assert_eq!(reads.len(), 1, "{body:?}");
    }
    // A clean first visit is insufficient. The same read executes after
    // the backedge, where even a possible output alias invalidates it.
    let mut looped = prefix.clone();
    looped[4] = I::Nop;
    looped[6] = I::JmpIf { cond: Reg(1), offset: -3 };
    assert_eq!(inspect(&looped).get(&3), Some(&expected));
    for barrier in [
        I::Mov { dst: Reg(7), src: Reg(3) },
        I::Ref { dst: Reg(4), src: Reg(3) },
        I::LoadUnit { dst: Reg(6) },
        call(4, 42),
    ] {
        looped[5] = barrier;
        assert!(inspect(&looped).is_empty(), "{looped:?}");
    }
    let mut exceptional = prefix.clone();
    exceptional[2] = I::TryBegin { handler_offset: 4 };
    exceptional[3] = index;
    exceptional[4] = read;
    exceptional[5] = I::RetV;
    let reads = inspect(&exceptional);
    assert_eq!(reads.get(&4), Some(&expected));
    assert_eq!(reads.len(), 1);
    // Even a syntactically matching producer on a dead arm does not reach a use.
    exceptional[2] = I::Jmp { offset: 5 };
    assert!(inspect(&exceptional).is_empty());

    let mut many = verum_common::List::from_iter(prefix[..3].iter().cloned());
    for dst in 8..70 {
        many.push(I::Mov { dst: Reg(dst), src: Reg(3) });
    }
    many.push(prefix[3].clone());
    many.push(I::RetV);
    assert_eq!(inspect(&many).len(), 1);
    many.insert(3, I::Mov { dst: Reg(70), src: Reg(2) });
    assert!(inspect(&many).is_empty());
}

#[test]
fn selected_list_read_sites_cannot_discharge_a_gap_or_replace_a_conflicting_projection() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("read_coverage".into());
    let selected = |id: u32, count: u8| {
        (id == 7 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
    };
    let mut body = [
        I::Len { arr: Reg(1), dst: Reg(5), type_hint: 1 },
        I::Call { dst: Reg(2), func_id: 7, args: RegRange::new(Reg(0), 1) },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::JmpIf { cond: Reg(1), offset: 2 },
        I::Nop,
        I::LoadI { dst: Reg(6), value: 1 },
        I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(6) },
        I::RetV,
    ];
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let mut storage = ArrayStorage::for_body(&body, &[]);
    let mut inputs = ContainerInputs::new();
    let status = storage.classify_inputs(&flow, &body, &[], &mut inputs, Some(&module), selected).unwrap();
    assert!(matches!(status, SelectionStatus::Incomplete));
    storage.add_selected_list_reads(&flow, &body, 0, &mut inputs, selected).unwrap();
    assert_eq!(inputs.len(), 1);
    assert_eq!(inputs.get(&6), Some(&(Reg(3), Some(ArrayResultFact::List))));
    assert!(storage.selected_read_calls.contains(&1));
    assert!(storage.verify_list_call(1, &body[1], &ArrayReturns::default(), None, None).is_err());
    let report = storage.discharge_proved_generic_accesses(&flow, &body, &[], &inputs);
    assert_eq!(report.blocked, Some(0));
    assert!(storage.has_generic_access);
    for conflict in [
        (Reg(3), None),
        (Reg(2), Some(ArrayResultFact::List)),
        (Reg(3), Some(ArrayResultFact::Packed { width: 1, float: false, count: 4 })),
    ] {
        inputs.insert(6, conflict);
        assert!(storage.add_selected_list_reads(&flow, &body, 0, &mut inputs, selected).is_err());
        assert_eq!(inputs.get(&6), Some(&conflict));
    }
    for place in [2, 3, 6, 7] {
        body[0] = I::RefMut { dst: Reg(8), src: Reg(place) };
        assert!(flow.selected_list_read_sites(&body, selected).unwrap().reads.is_empty());
    }
}

#[test]
fn selected_list_read_sites_require_sealed_arguments_even_on_a_later_backedge() {
    use crate::llvm::{
        native_call::{ArgumentView, NativeArgument, NativeCallReceipt, ResultView},
        vbc_lowering::instruction_flow::InstructionFlow,
    };
    use verum_vbc::instruction::{CompareOp, Instruction as I, RegRange};

    let module = VbcModule::new("reused_word".into());
    let selected = |id: u32, count: u8| {
        (id == 7 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
    };
    let mut body = [
        I::Call { dst: Reg(2), func_id: 7, args: RegRange::new(Reg(0), 1) },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::LoadUnit { dst: Reg(8) },
        I::CmpI { op: CompareOp::Eq, dst: Reg(5), a: Reg(0), b: Reg(1) },
        I::Mov { dst: Reg(4), src: Reg(5) },
        I::LoadI { dst: Reg(4), value: 1 },
        I::GetE { dst: Reg(6), arr: Reg(3), idx: Reg(4) },
        I::Call { dst: Reg(4), func_id: 8, args: RegRange::new(Reg(4), 1) },
        I::JmpIf { cond: Reg(1), offset: -8 },
        I::RetV,
    ];
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let mut storage = ArrayStorage::for_body(&body, &[]);
    let mut inputs = ContainerInputs::new();
    storage.add_selected_list_reads(&flow, &body, 0, &mut inputs, selected).unwrap();
    assert_eq!(inputs.get(&6), Some(&(Reg(3), Some(ArrayResultFact::List))));
    assert!(storage.selected_word_calls.contains(&7));
    assert!(storage.check_selected_list_calls().is_err());

    let context = Context::create();
    let native = context.create_module("checked_words");
    let int = context.i64_type();
    let signature = int.fn_type(&[int.into()], false);
    let producer = native.add_function("producer", signature, None);
    let other = native.add_function("other", signature, None);
    let check = native.add_function("check", int.fn_type(&[], false), None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(check, "entry"));
    let argument = int.const_int(42, false);
    let mut returns = ArrayReturns::default();
    returns.arrays.insert(producer, ArrayResultFact::List);
    for (pc, dst, reg, target) in [(0, 2, 0, producer), (7, 4, 4, other)] {
        let call = builder.build_call(target, &[argument.into()], "word").unwrap();
        let receipt = NativeCallReceipt {
            instruction: pc,
            destination: dst,
            call,
            arguments: verum_common::List::from_iter([NativeArgument {
                view: ArgumentView::Register(reg), value: argument.into(),
            }]),
            result: call.try_as_basic_value().basic(),
            result_view: ResultView::Word,
        };
        for view in [
            ArgumentView::FieldCellOrRegister(reg),
            ArgumentView::Register(reg + 1),
            ArgumentView::Adjusted(reg),
        ] {
            let mut wrong = receipt.clone();
            wrong.arguments[0].view = view;
            assert!(storage.verify_list_call(pc, &body[pc], &returns, Some(&wrong), Some(target)).is_err());
        }
        let mut substituted = receipt.clone();
        substituted.arguments[0].value = int.const_int(43, false).into();
        assert!(storage.verify_list_call(pc, &body[pc], &returns, Some(&substituted), Some(target)).is_err());
        assert!(storage.verify_list_call(pc, &body[pc], &returns, Some(&receipt), None).is_err());
        assert!(storage.check_selected_list_calls().is_err());
        storage.verify_list_call(pc, &body[pc], &returns, Some(&receipt), Some(target)).unwrap();
    }
    storage.check_selected_list_calls().unwrap();
    builder.build_return(Some(&argument)).unwrap();
    native.verify().unwrap();

    for overwritten in [2, 3, 4] {
        let mut replacement = body.clone();
        replacement[5] = I::LoadUnit { dst: Reg(overwritten) };
        assert!(flow.selected_list_read_sites(&replacement, selected).unwrap().reads.is_empty());
    }
    body[7] = I::RefMut { dst: Reg(4), src: Reg(4) };
    assert!(flow.selected_list_read_sites(&body, selected).unwrap().reads.is_empty());
}

#[test]
fn selected_list_reads_preserve_only_an_unchanged_owner_and_known_index() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("selected_reads".into());
    let inspect = |body: &[I]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_container_inputs(body, |id, count| {
            (id == 7 && count == 1).then_some(SelectedContainer::Array(ArrayResultFact::List))
        })
        .unwrap()
        .inputs
    };
    let read = I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(6) };
    let body = [
        I::Call { dst: Reg(2), func_id: 7, args: RegRange::new(Reg(0), 1) },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::LoadI { dst: Reg(6), value: 0 },
        read.clone(),
        I::JmpIf { cond: Reg(1), offset: 2 },
        I::Nop,
        I::LoadSmallI { dst: Reg(6), value: 1 },
        I::Mov { dst: Reg(8), src: Reg(6) },
        I::GetE { dst: Reg(7), arr: Reg(3), idx: Reg(8) },
        I::JmpIf { cond: Reg(1), offset: 3 },
        I::LoadI { dst: Reg(6), value: 2 },
        read,
        I::RetV,
    ];
    let inputs = inspect(&body).expect("three reads after one selected call");
    for pc in [3, 8, 11] {
        assert_eq!(inputs.get(&pc), Some(&(Reg(3), Some(ArrayResultFact::List))));
    }
    for (pc, op) in [
        // Overwrite the original owner or a second name for it.
        (3, I::GetE { dst: Reg(3), arr: Reg(3), idx: Reg(6) }),
        (3, I::GetE { dst: Reg(2), arr: Reg(3), idx: Reg(6) }),
        // The index has no local producer, or the producer was overwritten.
        (2, I::Nop),
        (7, I::LoadUnit { dst: Reg(8) }),
        // Only one arm loses the proof. The join must reject it anyway.
        (5, I::Mov { dst: Reg(3), src: Reg(4) }),
        (5, I::RefMut { dst: Reg(4), src: Reg(2) }),
        (5, I::SetE { arr: Reg(3), idx: Reg(6), value: Reg(7) }),
        (5, I::Call { dst: Reg(4), func_id: 8, args: RegRange::new(Reg(3), 1) }),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert!(inspect(&changed).is_none(), "{changed:?}");
    }
    let mut loop_body = verum_common::List::from_iter(body[..6].iter().cloned());
    loop_body.push(I::JmpIf { cond: Reg(1), offset: -4 });
    loop_body.push(I::RetV);
    assert!(inspect(&loop_body).is_some());
    loop_body[5] = I::Mov { dst: Reg(3), src: Reg(4) };
    assert!(inspect(&loop_body).is_none());
}

#[test]
fn packed_scalar_reads_preserve_the_selected_layout_across_backedges() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{BitwiseOp, Instruction as I, RegRange};

    let module = VbcModule::new("packed_fold".into());
    let bytes = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: 32,
    };
    let selected = Some(SelectedContainer::Array(bytes));
    let inspect = |body: &[I], target| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.selected_container_inputs(
            body,
            |id, count| {
                if id == 7 && count == 2 { target } else { None }
            },
        )
        .unwrap()
        .inputs
    };
    // One call, a local owner, and a shift/read/or fold. The tail edge
    // can execute any number of times without reselecting the producer.
    let call = I::Call {
        dst: Reg(4),
        func_id: 7,
        args: RegRange::new(Reg(2), 2),
    };
    let read = I::GetE {
        dst: Reg(11),
        arr: Reg(5),
        idx: Reg(9),
    };
    let body = [
        call.clone(),
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        I::Bitwise {
            op: BitwiseOp::Shl,
            dst: Reg(10),
            a: Reg(7),
            b: Reg(8),
        },
        read.clone(),
        I::Bitwise {
            op: BitwiseOp::Or,
            dst: Reg(7),
            a: Reg(10),
            b: Reg(11),
        },
        I::JmpIf {
            cond: Reg(0),
            offset: -3,
        },
        I::Ret { value: Reg(7) },
    ];
    assert_eq!(
        inspect(&body, selected).unwrap().get(&3),
        Some(&(Reg(5), Some(bytes)))
    );
    assert!(inspect(&body, None).is_none());
    assert!(inspect(&body, Some(SelectedContainer::Array(ArrayResultFact::List))).is_none());
    for (pc, op) in [
        (
            2,
            I::Bitwise {
                op: BitwiseOp::Or,
                dst: Reg(5),
                a: Reg(7),
                b: Reg(8),
            },
        ),
        (
            3,
            I::GetE {
                dst: Reg(5),
                arr: Reg(5),
                idx: Reg(9),
            },
        ),
        (
            4,
            I::Mov {
                dst: Reg(5),
                src: Reg(10),
            },
        ),
        (
            4,
            I::RefMut {
                dst: Reg(11),
                src: Reg(4),
            },
        ),
        (
            4,
            I::SetE {
                arr: Reg(5),
                idx: Reg(9),
                value: Reg(10),
            },
        ),
        (
            4,
            I::Call {
                dst: Reg(4),
                func_id: 8,
                args: RegRange::new(Reg(5), 1),
            },
        ),
    ] {
        let mut broken = body.clone();
        broken[pc] = op;
        assert!(inspect(&broken, selected).is_none(), "{broken:?}");
    }
    // The branch that skips the call supplies no storage evidence.
    assert!(
        inspect(
            &[
                I::JmpNot {
                    cond: Reg(0),
                    offset: 3
                },
                call,
                I::Mov {
                    dst: Reg(5),
                    src: Reg(4)
                },
                read,
                I::Ret { value: Reg(11) },
            ],
            selected
        )
        .is_none()
    );
}

#[test]
fn list_words_and_typed_table_keep_separate_storage_on_both_incoming_edges() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        instruction::{BinaryIntOp, BitwiseOp, CompareOp, Instruction as I, RegRange},
        module::FunctionId,
        types::TypeId,
    };
    let module = VbcModule::new("table_transition".into());
    let source = scalar_lists::ScalarList {
        target: FunctionId(7),
        length: 4,
        maximum: 255,
    };
    let inspect = |body: &[I]| {
        InstructionFlow::build(&module, body)
            .unwrap()
            .scalar_list_reads(&module, body, |id, arity| {
                (id == 7 && arity == 1).then_some(source)
            })
            .unwrap()
    };
    let packed = |op: MemSubOpcode, operands| I::MemExtended {
        sub_op: op.to_byte(),
        operands,
    };
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let number = |dst, value| I::LoadSmallI {
        dst: Reg(dst),
        value,
    };
    let mut body = [
        I::Call {
            dst: Reg(2),
            func_id: 7,
            args: RegRange::new(Reg(1), 1),
        },
        mov(3, 2),
        number(16, 2),
        number(6, 0),
        mov(5, 16),
        packed(MemSubOpcode::NewTypedArray, vec![4, 5, 2, 6]),
        mov(7, 4),
        mov(8, 6),
        I::JmpIf {
            cond: Reg(0),
            offset: 3,
        },
        mov(15, 3),
        I::Jmp { offset: 2 },
        mov(15, 2),
        // The comparison may outlive the register that held its bound.
        I::CmpI {
            dst: Reg(9),
            a: Reg(8),
            b: Reg(16),
            op: CompareOp::Lt,
        },
        I::Nop,
        I::JmpNot {
            cond: Reg(9),
            offset: 13,
        },
        number(9, 2),
        I::BinaryI {
            dst: Reg(5),
            a: Reg(8),
            b: Reg(9),
            op: BinaryIntOp::Mul,
        },
        I::GetE {
            dst: Reg(10),
            arr: Reg(15),
            idx: Reg(5),
        },
        number(11, 1),
        I::BinaryI {
            dst: Reg(12),
            a: Reg(5),
            b: Reg(11),
            op: BinaryIntOp::Add,
        },
        I::GetE {
            dst: Reg(13),
            arr: Reg(15),
            idx: Reg(12),
        },
        I::Bitwise {
            dst: Reg(14),
            op: BitwiseOp::Or,
            a: Reg(10),
            b: Reg(13),
        },
        packed(MemSubOpcode::TypedArrayStore, vec![7, 8, 14, 2]),
        packed(MemSubOpcode::TypedArrayLoad, vec![17, 7, 8, 2]),
        I::BinaryI {
            dst: Reg(12),
            a: Reg(8),
            b: Reg(11),
            op: BinaryIntOp::Add,
        },
        mov(8, 12),
        I::Jmp { offset: -14 },
        I::RetV,
    ];
    for width in [2, 4, 8] {
        body[5] = packed(MemSubOpcode::NewTypedArray, vec![4, 5, width, 6]);
        body[22] = packed(MemSubOpcode::TypedArrayStore, vec![7, 8, 14, width]);
        body[23] = packed(MemSubOpcode::TypedArrayLoad, vec![17, 7, 8, width]);
        let reads = inspect(&body).expect("both edges select the same List");
        for pc in [17, 20] {
            assert_eq!(reads[&pc], (Reg(15), 0, source));
        }
    }
    for (pc, op) in [
        (
            0,
            I::Call {
                dst: Reg(2),
                func_id: 8,
                args: RegRange::new(Reg(1), 1),
            },
        ),
        (2, number(16, 3)), // insufficient List length
        (4, number(5, 1)),  // insufficient table length
        (
            7,
            I::LoadI {
                dst: Reg(8),
                value: -1,
            },
        ),
        (9, mov(15, 4)),
        (11, mov(15, 7)),
        (12, I::Nop),
        (13, number(8, 2)), // invalidates the comparison
        (13, number(9, 1)),
        (
            13,
            I::RefLocal {
                dst: Reg(18),
                src: Reg(7),
            },
        ),
        (
            14,
            I::JmpNot {
                cond: Reg(9),
                offset: 1,
            },
        ),
        (
            17,
            I::GetE {
                dst: Reg(10),
                arr: Reg(15),
                idx: Reg(7),
            },
        ),
        (22, packed(MemSubOpcode::TypedArrayStore, vec![7, 8, 14, 4])),
        (22, packed(MemSubOpcode::TypedArrayStore, vec![2, 8, 14, 8])),
        (22, packed(MemSubOpcode::TypedArrayStore, vec![7, 8, 15, 8])),
        (23, packed(MemSubOpcode::TypedArrayLoad, vec![17, 7, 8, 2])),
        (23, mov(15, 7)), // clobber on the backedge
        (23, mov(7, 15)),
        (25, mov(8, 18)),             // unknown index on the backedge
        (26, I::Jmp { offset: -11 }), // bypass the comparison
    ] {
        let mut damaged = body.clone();
        damaged[pc] = op;
        assert!(inspect(&damaged).is_none(), "pc {pc}: {:?}", damaged[pc]);
    }
    // An unrelated kill does not discard the table or the List.
    body[13] = I::DropTyped {
        src: Reg(5),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    // r5 is scratch on the latch but always holds an integer here.
    assert!(inspect(&body).is_some());
}

#[test]
fn selected_list_constructor_requires_every_scalar_push_and_the_emitted_call() {
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::instruction::Instruction as I;
    let source = r#"
        type Words is { lanes: (Int, Int) };
        implement Words {
            fn parts(&self) -> [Byte; 4] {
                let (a, b) = self.lanes;
                [((a >> 8) & 255) as Byte, (a & 255) as Byte,
                 ((b >> 8) & 255) as Byte, (b & 255) as Byte]
            }
        }
        fn convert(input: &Words) -> Int {
            let data: [Byte; 4] = input.parts();
            let mut words: [UInt16; 2] = [0_u16; 2];
            let mut i: Int = 0;
            while i < 2 {
                words[i] = ((data[i * 2] as UInt16) << 8_u16) | (data[i * 2 + 1] as UInt16);
                i = i + 1;
            }
            words[0] as Int
        }
        fn main() -> Int {
            let input = Words { lanes: (258, 772) };
            convert(&input)
        }
    "#;
    let module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let f = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.ends_with(".parts"))
        })
        .unwrap();
    let body = f.instructions.as_ref().unwrap();
    let proof = scalar_lists::selected(&module, f, body).expect("closed scalar producer");
    assert_eq!(proof.length, 4);
    assert_eq!(proof.maximum, 255);
    let push = body
        .iter()
        .position(|op| matches!(op, I::ListPush { .. }))
        .unwrap();
    for replacement in [
        I::Nop,
        I::RetV,
        I::ListPush {
            list: Reg(0),
            val: Reg(0),
        },
    ] {
        let mut broken = body.clone();
        broken[push] = replacement;
        assert!(scalar_lists::selected(&module, f, &broken).is_none());
    }
    let mut broken = body.clone();
    broken.push(I::Nop);
    assert!(scalar_lists::selected(&module, f, &broken).is_none());
    let consumer = module
        .get_function(module.find_function_by_name("convert").unwrap())
        .unwrap();
    let ops = consumer.instructions.as_ref().unwrap();
    assert_eq!(
        ops.iter().filter(|i| matches!(i, I::GetE { .. })).count(),
        2
    );
    assert!(ops.iter().any(|i|matches!(i,I::MemExtended{sub_op,..} if *sub_op==MemSubOpcode::TypedArrayStore.to_byte())));
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::debug("fixed_array_fold"));
    lowering.lower_module(&module).unwrap();
    lowering.module().verify().unwrap();
}

#[test]
fn fixed_readers_require_sealed_list_and_packed_arguments() {
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::instruction::Instruction as I;
    let source = r#"
        type Words is { lanes: (Int, Int) };
        implement Words {
            fn parts(&self) -> [Byte; 4] {
                let (a, b) = self.lanes;
                [((a >> 8) & 255) as Byte, (a & 255) as Byte,
                 ((b >> 8) & 255) as Byte, (b & 255) as Byte]
            }
        }
        fn first(words: &[UInt16; 2]) -> Bool { words[0] == 258_u16 }
        fn last(_: &[UInt16; 2], data: &[Byte; 4]) -> Byte { data[3] }
        fn convert(input: &Words) -> Byte {
            let data: [Byte; 4] = input.parts();
            let mut words: [UInt16; 2] = [0_u16; 2];
            let mut i: Int = 0;
            while i < 2 {
                words[i] = ((data[i * 2] as UInt16) << 8_u16) | (data[i * 2 + 1] as UInt16);
                i = i + 1;
            }
            if first(&words) { return last(&words, &data); }
            0_u8
        }
        fn main() -> Int {
            let input = Words { lanes: (258, 772) };
            convert(&input) as Int
        }
    "#;
    let module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let lower = |module: &VbcModule| -> Result<()> {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::debug("fixed_readers"));
        lowering.lower_module(module)?;
        lowering.module().verify().unwrap();
        Ok(())
    };
    lower(&module).unwrap();

    // Only the declared width or extent changes. Every actual caller and
    // every in-bounds index remains identical.
    for (name, param, width, length) in [
        ("first", 0, verum_vbc::TypeId::U8, 2),
        ("first", 0, verum_vbc::TypeId::U16, 3),
        ("last", 1, verum_vbc::TypeId::U16, 4),
        ("last", 1, verum_vbc::TypeId::U8, 5),
    ] {
        let mut changed = module.clone();
        let id = changed.find_function_by_name(name).unwrap();
        changed.functions[id.0 as usize].params[param].type_ref = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(width)),
            length,
        };
        let error = lower(&changed).unwrap_err();
        assert!(
            matches!(error, LlvmLoweringError::UnprovenArrayStorage(_)),
            "{name}: {error:?}"
        );
    }
    let mut changed = module.clone();
    let id = changed.find_function_by_name("convert").unwrap();
    let body = changed.functions[id.0 as usize]
        .instructions
        .as_mut()
        .unwrap();
    let borrow = body
        .iter_mut()
        .rev()
        .find(|op| matches!(op, I::Ref { .. }))
        .unwrap();
    let I::Ref { dst, src } = *borrow else {
        unreachable!()
    };
    *borrow = I::RefLocal { dst, src };
    assert!(matches!(
        lower(&changed),
        Err(LlvmLoweringError::UnprovenArrayStorage(_))
    ));
}

#[test]
fn scalar_list_borrows_require_one_unpublished_owner_on_every_path() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        FunctionId,
        instruction::{Instruction as I, RegRange},
    };
    let module = VbcModule::new("shared_list".into());
    let mut calls = Map::new();
    calls.insert(
        0,
        scalar_lists::ScalarList {
            target: FunctionId(9),
            length: 4,
            maximum: 255,
        },
    );
    let call = |dst, arg| I::Call {
        dst: Reg(dst),
        func_id: 9,
        args: RegRange::new(Reg(arg), 1),
    };
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let inspect = |op, second, start| {
        let body = [
            call(2, 0),
            mov(3, 2),
            I::JmpIf {
                cond: Reg(1),
                offset: 3,
            },
            mov(4, 2),
            I::Jmp { offset: 2 },
            mov(4, 3),
            op,
            I::Ref {
                dst: Reg(5),
                src: Reg(4),
            },
            mov(6, 5),
            mov(7, second),
            I::Call {
                dst: Reg(8),
                func_id: 10,
                args: RegRange::new(Reg(start), 2),
            },
            I::RetV,
        ];
        InstructionFlow::build(&module, &body)
            .unwrap()
            .scalar_list_borrows(&body, &calls)
            .unwrap()
    };
    let (reg, view) = inspect(call(5, 1), 1, 6)[&7];
    assert!(inspect(I::Nop, 1, u16::MAX).is_empty());
    for alias in [2, 3, 4, 5, 6] {
        assert!(
            inspect(I::Nop, alias, 6).is_empty(),
            "duplicate owner via r{alias}"
        );
    }
    assert_eq!(reg, Reg(4));
    assert_eq!(view.storage, ViewStorage::List { arguments: 1 });
    assert_eq!(view.initializer.unwrap().target, FunctionId(9));
    for invalid in [
        mov(4, 1),
        call(4, 1),
        call(5, 2),
        I::RefLocal {
            dst: Reg(5),
            src: Reg(3),
        },
        I::DropRef { src: Reg(2) },
        I::JmpIf {
            cond: Reg(1),
            offset: -6,
        },
    ] {
        let result = inspect(invalid.clone(), 1, 6);
        if matches!(invalid, I::JmpIf { .. }) {
            // A loop header containing a fresh allocation has a live
            // current incarnation, never an older one.
            assert!(result.contains_key(&7));
        } else {
            assert!(result.is_empty(), "{invalid:?}");
        }
    }
}

#[test]
fn closed_read_authority_binds_call_destination_and_evidence_at_one_site() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{FunctionId, instruction::RegRange};
    let body = [
        Instruction::Call {
            dst: Reg(3),
            func_id: 41,
            args: RegRange::new(Reg(0), 1),
        },
        Instruction::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        Instruction::GetE {
            dst: Reg(5),
            arr: Reg(4),
            idx: Reg(1),
        },
        Instruction::JmpIf {
            cond: Reg(5),
            offset: -1,
        },
        Instruction::Ret { value: Reg(5) },
    ];
    let proof = packed_returns::ProjectedReturn {
        target: FunctionId(53),
        fact: ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 32,
        },
        edge: None,
        receiver: None,
    };
    let flow = InstructionFlow::build(&VbcModule::new("closed".into()), &body).unwrap();
    let mut inputs = ContainerInputs::new();
    let mut storage = ArrayStorage::for_body(&body, &[]);
    storage
        .returned_projections(
            &flow,
            &body,
            &mut inputs,
            |id, arity| (id == 41 && arity == 1).then_some(proof),
            |_, _, _| None,
        )
        .unwrap();
    assert_eq!(inputs.len(), 1);
    assert_eq!(inputs.get(&2), Some(&(Reg(4), Some(proof.fact))));
    assert_eq!(storage.projection_calls.get(&0), Some(&(Reg(3), proof.target)));
    let wrong = packed_returns::ProjectedReturn {
        target: FunctionId(54),
        ..proof
    };
    let changed = packed_returns::ProjectedReturn {
        edge: Some((2, Reg(7), FunctionId(77))),
        ..proof
    };
    for (pc, dst, selected) in [
        (0, Reg(3), None),
        (0, Reg(3), Some(&wrong)),
        (0, Reg(3), Some(&changed)),
        (0, Reg(4), Some(&proof)),
        (1, Reg(3), Some(&proof)),
    ] {
        assert!(storage.selected_call_result(pc, dst, None, selected).is_err());
    }
    assert!(
        storage
            .selected_call_result(0, Reg(3), Some(ArrayResultFact::List), Some(&proof))
            .is_err()
    );
    storage
        .selected_call_result(0, Reg(3), None, Some(&proof))
        .unwrap();
    assert!(storage.call_result(Reg(3), Some(proof.fact)).is_err());
    assert_eq!(storage.get(Reg(3)), None);
    storage.set_projection(inputs.get(&2).copied());
    assert_eq!(storage.get(Reg(4)), Some(proof.fact));
    storage.set_projection(None);
    assert_eq!(storage.get(Reg(4)), None);
    let mut missing = ArrayStorage::for_body(&body, &[]);
    let mut none = ContainerInputs::new();
    missing
        .returned_projections(&flow, &body, &mut none, |_, _| None, |_, _, _| None)
        .unwrap();
    assert!(none.is_empty());
    assert!(missing.selected_call_result(0, Reg(3), None, Some(&proof)).is_err());
}

#[test]
fn a_selected_byte_output_keeps_the_generic_barrier_and_guards_its_store() {
    use crate::llvm::{
        context::FunctionContext, instruction::lower_instruction,
        vbc_lowering::instruction_flow::InstructionFlow,
    };
    use verum_vbc::{FunctionId, Instruction as I};
    let body = [
        I::LoadI {
            dst: Reg(4),
            value: 7,
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: vec![3, 4, 5],
        },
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
            offset: 2,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::ByteArrayStore.to_byte(),
            operands: vec![6, 1, 8],
        },
        I::Mov {
            dst: Reg(9),
            src: Reg(6),
        },
        I::Ret { value: Reg(9) },
    ];
    let flow = InstructionFlow::build(&VbcModule::new("output".into()), &body).unwrap();
    let (site, shape, receiver) = flow.returned_word(&body).unwrap().unwrap();
    assert_eq!(site, 2);
    let proof = packed_returns::ProjectedReturn {
        target: FunctionId(1),
        fact: shape.unwrap(),
        receiver,
        edge: None,
    };
    let mut storage = ArrayStorage::for_body(&body, &[]);
    let mut inputs = ContainerInputs::new();
    storage
        .classify_inputs(&flow, &body, &[], &mut inputs, None, |_, _| None)
        .unwrap();
    assert!(storage.preflight_allocations(&flow, &body).is_err());
    for disputed in [
        packed_returns::ProjectedReturn {
            receiver: Some((0, Reg(3))),
            ..proof
        },
        packed_returns::ProjectedReturn {
            edge: Some((0, Reg(3), FunctionId(2))),
            ..proof
        },
    ] {
        storage
            .admit_byte_output(&flow, &body, 3, disputed)
            .unwrap();
        assert!(storage.preflight_allocations(&flow, &body).is_err());
    }
    storage.admit_byte_output(&flow, &body, 3, proof).unwrap();
    storage.preflight_allocations(&flow, &body).unwrap();
    assert!(inputs.is_empty());
    assert!(storage.call_result(Reg(7), None).is_err());
    assert_eq!(storage.table_bounds.get(&6), Some(&(Reg(1), 7)));

    let context = Context::create();
    let module = context.create_module("byte_output");
    let ptr = context.ptr_type(Default::default());
    let word = context.i64_type();
    let signature = context
        .void_type()
        .fn_type(&[ptr.into(), word.into(), word.into()], false);
    let function = module.add_function("write", signature, None);
    let mut ctx = FunctionContext::new(&context, &module, function, "write");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(6, function.get_nth_param(0).unwrap());
    ctx.set_register(1, function.get_nth_param(1).unwrap());
    ctx.set_register(8, function.get_nth_param(2).unwrap());
    ctx.array_storage = storage;
    ctx.set_current_vbc_instr_idx(6);
    lower_instruction(&mut ctx, &body[6]).unwrap();
    ctx.builder().build_return(None).unwrap();
    module.verify().unwrap();
    let ir = module.print_to_string().to_string();
    let compare = ir.find("icmp ult i64 %1, 7").expect("unsigned bound");
    let address = ir
        .find("getelementptr i8, ptr %0, i64 %1")
        .expect("checked byte index");
    assert!(compare < address, "{ir}");
    assert_eq!(ir.matches("call void @verum_panic").count(), 1, "{ir}");
}

#[test]
fn returned_list_word_supports_checked_reads_from_selected_byte_factories() {
    use crate::llvm::{
        LoweringConfig, VbcToLlvmLowering, vbc_lowering::instruction_flow::InstructionFlow,
    };
    use verum_vbc::codegen::CodegenConfig;
    for (factory, source) in [
        (
            "arrayclient.main.zeroed",
            r#"
            fn zeroed(calls: &mut Int) -> [Byte; 2] {
                *calls = *calls + 1;
                [7_u8, 9_u8]
            }
            fn main() -> Int {
                let mut calls = 0;
                let bytes: [Byte; 2] = zeroed(&mut calls);
                assert(calls == 1);
                assert(bytes[0] == 7_u8);
                bytes[1] as Int + 64
            }
        "#,
        ),
        (
            "arrayclient.main.Factory.zeroed",
            r#"
            fn uninit() -> [Byte; 2] {
                let bytes: [Byte; 2] = [33_u8; 2];
                bytes
            }
            type Factory is {};
            implement Factory {
                fn zeroed() -> [Byte; 2] { [40_u8; 2] }
            }
            fn main() -> Int {
                let first: [Byte; 2] = uninit();
                let second: [Byte; 2] = Factory.zeroed();
                first[1] as Int + second[0] as Int
            }
        "#,
        ),
    ] {
        let module = VbcCodegen::with_config(CodegenConfig::new("arrayclient.main"))
            .compile_module(&Parser::new(source).parse_module().unwrap())
            .unwrap();
        let body = |name: &str| {
            module
                .get_function(module.find_function_by_name(name).unwrap())
                .unwrap()
                .instructions
                .as_deref()
                .unwrap()
        };
        let builder = body(factory);
        assert_eq!(straight_line_array_return(builder), None, "{factory}");
        assert!(
            InstructionFlow::build(&module, builder)
                .unwrap()
                .returned_list_word(builder)
                .unwrap()
        );
        let main = body("arrayclient.main.main");
        assert_eq!(
            main.iter()
                .filter(|op| matches!(op, Instruction::GetE { .. }))
                .count(),
            2
        );
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::debug("array_clients"));
        lowering.lower_module(&module).unwrap();
        lowering.module().verify().unwrap();
        let ir = lowering.module().print_to_string().to_string();
        assert!(ir.lines().any(|line| line.contains("call ") && line.contains("@verum_list_storage_read(")), "{factory}");
    }
}

#[test]
fn returned_list_word_requires_live_unpublished_storage_on_every_path() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::Instruction as I;
    let module = VbcModule::new("list_builder".into());
    let inspect = |op: I| {
        let body = [
            I::NewList {
                dst: Reg(1),
                capacity_hint: 0,
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(1),
            },
            I::JmpIf {
                cond: Reg(0),
                offset: 2,
            },
            op,
            I::Ret { value: Reg(2) },
        ];
        InstructionFlow::build(&module, &body)
            .unwrap()
            .returned_list_word(&body)
            .unwrap()
    };
    assert!(inspect(I::ListPush {
        list: Reg(1),
        val: Reg(0)
    }));
    for op in [
        I::ListPush {
            list: Reg(1),
            val: Reg(2),
        },
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(1),
        },
        I::RefLocal {
            dst: Reg(3),
            src: Reg(1),
        },
        I::DerefMut {
            ref_reg: Reg(0),
            value: Reg(1),
        },
        I::DropRef { src: Reg(1) },
        I::Ret { value: Reg(0) },
        I::Jmp { offset: -3 },
    ] {
        assert!(!inspect(op.clone()), "{op:?}");
    }
}

#[test]
fn returned_list_word_is_confined_to_one_selected_read_origin() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        FunctionId,
        instruction::{CbgrSubOpcode, Instruction as I, RegRange},
    };
    let module = VbcModule::new("read_origins".into());
    let list = packed_returns::ProjectedReturn {
        target: FunctionId(40),
        fact: ArrayResultFact::List,
        edge: None,
        receiver: None,
    };
    let packed = packed_returns::ProjectedReturn {
        target: FunctionId(41),
        fact: ArrayResultFact::Packed {
            width: 1,
            count: 2,
            float: false,
        },
        ..list
    };
    let call = |dst, id| I::Call {
        dst: Reg(dst),
        func_id: id,
        args: RegRange::new(Reg(0), 0),
    };
    let get = I::GetE {
        dst: Reg(4),
        arr: Reg(3),
        idx: Reg(0),
    };
    let inspect = |other, projection, after| {
        let body = [
            call(1, 40),
            call(2, 41),
            I::JmpIf {
                cond: Reg(0),
                offset: 3,
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(1),
            },
            I::Jmp { offset: 2 },
            I::Mov {
                dst: Reg(3),
                src: Reg(other),
            },
            projection,
            after,
            I::Ret { value: Reg(4) },
        ];
        let mut storage = ArrayStorage::for_body(&body, &[]);
        let flow = InstructionFlow::build(&module, &body).unwrap();
        let mut inputs = ContainerInputs::new();
        storage
            .returned_projections(
                &flow,
                &body,
                &mut inputs,
                |id, arity| match (id, arity) {
                    (40, 0) => Some(list),
                    (41, 0) => Some(packed),
                    _ => None,
                },
                |_, _, _| None,
            )
            .unwrap();
        (storage, inputs)
    };
    let (mut storage, inputs) = inspect(1, get.clone(), I::Nop);
    assert_eq!(inputs.get(&6), Some(&(Reg(3), Some(ArrayResultFact::List))));
    assert_eq!(
        storage.projection_calls.get(&0),
        Some(&(Reg(1), list.target))
    );
    assert!(
        storage
            .selected_call_result(0, Reg(1), None, Some(&packed))
            .is_err()
    );
    storage
        .selected_call_result(0, Reg(1), None, Some(&list))
        .unwrap();
    assert!(storage.call_result(Reg(2), Some(packed.fact)).is_err());
    assert_eq!(storage.get(Reg(1)), None);

    for (other, after) in [
        (2, I::Nop), // packed and List carriers meet at the same GetE
        (0, I::Nop), // one predecessor lacks a selected allocation
        (
            1,
            I::SetE {
                arr: Reg(1),
                idx: Reg(0),
                value: Reg(4),
            },
        ),
        (
            1,
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::RefSlice.to_byte(),
                operands: vec![5, 1, 0, 0],
            },
        ),
    ] {
        let (mut rejected, inputs) = inspect(other, get.clone(), after);
        assert!(inputs.is_empty());
        assert!(rejected.projection_calls.is_empty());
        assert!(
            rejected
                .selected_call_result(0, Reg(1), None, Some(&list))
                .is_err()
        );
    }

    // A shared slice of a returned List uses receiver layout (stride 0).
    // Require a unique origin at the join, and reject raw-byte stride 1.
    let slice = |stride| I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefSlice.to_byte(),
        operands: vec![4, 3, 0, 0, stride, 1],
    };
    let (accepted, inputs) = inspect(1, slice(0), I::Nop);
    assert_eq!(inputs.get(&6), Some(&(Reg(3), Some(ArrayResultFact::List))));
    assert_eq!(accepted.projection_calls.get(&0), Some(&(Reg(1), list.target)));
    for (other, stride) in [(2, 0), (0, 0), (1, 1)] {
        let (rejected, inputs) = inspect(other, slice(stride), I::Nop);
        assert!(inputs.is_empty());
        assert!(rejected.projection_calls.is_empty());
    }
}

#[test]
fn method_array_reads_bind_the_emitted_count_only_to_the_live_result() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("method_arrays".into());
    let make = I::CallM {
        dst: Reg(1),
        receiver: Reg(0),
        method_id: 17,
        args: RegRange::new(Reg(0), 0),
    };
    let read = I::GetE {
        dst: Reg(3),
        arr: Reg(2),
        idx: Reg(0),
    };
    let alias = I::Mov {
        dst: Reg(2),
        src: Reg(1),
    };
    let body = [
        make.clone(),
        alias.clone(),
        I::JmpIf {
            cond: Reg(0),
            offset: 2,
        },
        I::Nop,
        read.clone(),
        I::JmpIf {
            cond: Reg(3),
            offset: -1,
        },
        make,
        alias,
        read,
        I::Ret { value: Reg(3) },
    ];
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let mut storage = ArrayStorage::for_body(&body, &[]);
    storage.plan_method_reads(&flow, &body).unwrap();
    let shape = |count| {
        Some(ArrayResultFact::Packed {
            width: 1,
            float: false,
            count,
        })
    };
    storage.select_projection(4, &body[4], None).unwrap();
    assert_eq!(storage.get(Reg(2)), None);
    assert!(storage.call_result(Reg(1), shape(4)).is_err());
    assert!(storage.emitted_byte_result(0, Reg(2), 4).is_err());
    assert!(storage.emitted_byte_result(1, Reg(1), 4).is_err());
    storage.emitted_byte_result(0, Reg(1), 4).unwrap();
    assert!(storage.emitted_byte_result(0, Reg(1), 8).is_err());
    assert!(storage.select_projection(4, &body[2], None).is_err());
    assert!(
        storage
            .select_projection(4, &body[4], Some((Reg(2), Some(ArrayResultFact::List))))
            .is_err()
    );
    storage.select_projection(4, &body[4], None).unwrap();
    assert_eq!(storage.get(Reg(1)), None);
    assert_eq!(storage.get(Reg(2)), shape(4));
    storage.select_projection(5, &body[5], None).unwrap();
    assert_eq!(storage.get(Reg(2)), None);

    // Same method, destination and read register. The second invocation
    // must earn its own extent and cannot rewrite the first one.
    storage.select_projection(8, &body[8], None).unwrap();
    assert_eq!(storage.get(Reg(2)), None);
    storage.emitted_byte_result(6, Reg(1), 8).unwrap();
    storage.select_projection(8, &body[8], None).unwrap();
    assert_eq!(storage.get(Reg(2)), shape(8));
    storage.select_projection(4, &body[4], None).unwrap();
    assert_eq!(storage.get(Reg(2)), shape(4));
}

#[test]
fn method_array_reads_reject_mixed_storage_and_stale_aliases() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("method_aliases".into());
    let make = I::CallM {
        dst: Reg(1),
        receiver: Reg(0),
        method_id: 17,
        args: RegRange::new(Reg(0), 0),
    };
    let read = I::GetE {
        dst: Reg(3),
        arr: Reg(2),
        idx: Reg(0),
    };
    let alias = I::Mov {
        dst: Reg(2),
        src: Reg(1),
    };
    let reject = |body: &[I], site| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        let mut storage = ArrayStorage::for_body(body, &[]);
        storage.plan_method_reads(&flow, body).unwrap();
        assert!(
            storage.emitted_byte_result(site, Reg(1), 4).is_err(),
            "{body:?}"
        );
    };
    for op in [
        I::NewList {
            dst: Reg(2),
            capacity_hint: 0,
        },
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        I::Ref {
            dst: Reg(4),
            src: Reg(1),
        },
        I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Array {
                element: Box::new(TypeRef::Concrete(verum_vbc::TypeId::U8)),
                length: 4,
            },
        },
        I::SetE {
            arr: Reg(2),
            idx: Reg(0),
            value: Reg(3),
        },
        I::Len {
            type_hint: 0,
            dst: Reg(4),
            arr: Reg(1),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
    ] {
        // One read looks valid in isolation. The later unsupported use
        // must also prevent admission of the earlier one.
        reject(
            &[
                make.clone(),
                alias.clone(),
                read.clone(),
                I::JmpIf {
                    cond: Reg(0),
                    offset: 2,
                },
                op,
                read.clone(),
                I::Ret { value: Reg(3) },
            ],
            0,
        );
    }
    // CFG dominance alone cannot supply a result before its LLVM emitter runs.
    reject(
        &[
            I::Jmp { offset: 3 },
            read.clone(),
            I::Ret { value: Reg(3) },
            make.clone(),
            alias.clone(),
            read.clone(),
            I::Jmp { offset: -5 },
        ],
        3,
    );
    // A prior loop iteration's alias is not the current allocation.
    reject(
        &[
            make,
            I::JmpIf {
                cond: Reg(0),
                offset: 3,
            },
            alias,
            I::Jmp { offset: -3 },
            read,
            I::Ret { value: Reg(3) },
        ],
        0,
    );
}

#[test]
fn method_array_reads_lower_to_checked_byte_loads_across_branches() {
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_llvm::values::AnyValue;

    // The standalone parser does not import the standard library. Supply
    // the UInt32 declaration, then separately exercise the inline emitter
    // with Int32. The two consumers must use the same checked byte loads.
    let declared = r#"
        implement UInt32 {
            public fn to_be_bytes(self) -> [Byte; 4] {
                let bytes: [Byte; 4] = [17; 4];
                bytes
            }
        }
    "#;
    for (owner, declaration) in [("UInt32", declared), ("Int32", "")] {
        let source = format!(
            r#"
            {declaration}
            fn sample(word: {owner}, index: Int) -> Int {{
                let bytes: [Byte; 4] = word.to_be_bytes();
                if index == 0 {{
                    bytes[0] as Int
                }} else {{
                    bytes[index] as Int
                }}
            }}
        "#
        );
        let module = VbcCodegen::new()
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap();
        let sample = module
            .get_function(module.find_function_by_name("sample").unwrap())
            .unwrap();
        let body = sample.instructions.as_deref().unwrap();
        assert_eq!(
            body.iter()
                .filter(|op| matches!(op, Instruction::CallM { .. }))
                .count(),
            1,
            "{owner}"
        );
        assert_eq!(
            body.iter()
                .filter(|op| matches!(op, Instruction::GetE { .. }))
                .count(),
            2,
            "{owner}"
        );
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("method_arrays").with_debug_info(false),
        );
        lowering.lower_module(&module).unwrap();
        lowering.module().verify().unwrap();
        let ir = lowering
            .module()
            .get_function("sample")
            .unwrap()
            .print_to_string()
            .to_string();
        if declaration.is_empty() {
            assert!(ir.contains("siv_bytes"), "{ir}");
        } else {
            assert!(
                ir.lines()
                    .any(|line| line.contains("call ") && line.contains("@UInt32.to_be_bytes(")),
                "{ir}"
            );
            assert!(!ir.contains("siv_bytes"), "{ir}");
        }
        assert!(
            ir.lines()
                .any(|line| line.contains("icmp ult i64") && line.ends_with(", 4")),
            "{ir}"
        );
        assert_eq!(ir.matches("load i8,").count(), 2, "{ir}");
        assert!(
            !ir.lines()
                .any(|line| line.contains("call ") && line.contains("@verum_list_storage_read(")),
            "{ir}"
        );
    }
}

#[test]
fn runtime_array_copy_iterates_the_allocated_list_even_with_a_named_array_descriptor() {
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_llvm::values::AnyValue;
    use verum_vbc::{Instruction as I, Reg, TypeId, TypeRef};

    let source = r#"
        type NamedArray is { field: Int };
        fn first(items: [Int; _]) -> Int { items.len() }
        fn main() -> Int { first([7, 3]) }
    "#;
    let mut image = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    // The full archive supplies a name for ARRAY. Recreate the lookup in
    // the compact image where a bare TypeId would otherwise hide the bug.
    if image.get_type_name(TypeId::ARRAY).is_none() {
        let owner = image.types.iter().position(|t| {
            image.get_string(t.name) == Some("NamedArray")
        }).unwrap();
        image.types[owner].id = TypeId::ARRAY;
    }
    assert!(image.get_type_name(TypeId::ARRAY).is_some());
    let id = image.find_function_by_name("first").unwrap();
    let body = &mut image.functions[id.0 as usize];
    body.register_count = 6;
    let ty = TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: vec![TypeRef::Concrete(TypeId::INT)],
    };
    body.instructions = Some(vec![
        I::CloneTyped { dst: Reg(1), src: Reg(0), type_ref: ty },
        I::Mov { dst: Reg(2), src: Reg(1) },
        I::IterNew { dst: Reg(3), iterable: Reg(2) },
        I::IterNext { dst: Reg(4), has_next: Reg(5), iter: Reg(3) },
        I::Ret { value: Reg(4) },
    ]);
    let ctx = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &ctx,
        LoweringConfig::debug("array_iteration").with_debug_info(false),
    );
    lower.lower_module(&image).unwrap();
    lower.module().verify().unwrap();
    let ir = lower.module().get_function("first").unwrap().print_to_string().to_string();
    assert!(ir.contains("iterl_has_elem") && ir.contains("iterl_next_idx"), "{ir}");
    assert!(!ir.contains("iter_self"), "{ir}");
}

#[test]
fn sealed_record_fields_survive_unmanaged_alloc_and_time_extended_while_failing_closed_on_unknown_store() {
    use std::collections::HashSet;
    use verum_vbc::{
        Instruction as I, Reg, TypeId,
        encoding::{ForeignScalarField, encode_reg},
        instruction::{CbgrSubOpcode, MemSubOpcode, SystemSubOpcode, TimeSubOpcode},
        module::{CType, FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
        types::TypeRef,
    };

    let build_module = |use_unmanaged_alloc: bool| -> (VbcModule, TypeId) {
        let mut module = VbcCodegen::new()
            .compile_module(
                &Parser::new("type Holder is { name: [Byte; 8], ts: Int }; fn dummy() -> Int { 0 }")
                    .parse_module()
                    .unwrap(),
            )
            .unwrap();
        let holder_id = module
            .types
            .iter()
            .find(|t| module.get_string(t.name) == Some("Holder"))
            .unwrap()
            .id;

        // Function: constructs Holder with NewByteArray(8), TimeExtended(MonotonicNanos), SetF #0, SetF #1.
        let mut new_arr_ops = Vec::new();
        encode_reg(Reg(3), &mut new_arr_ops);
        encode_reg(Reg(1), &mut new_arr_ops);
        encode_reg(Reg(2), &mut new_arr_ops);
        let mut mono_ops = Vec::new();
        encode_reg(Reg(4), &mut mono_ops);
        let f0_id = FunctionId(module.functions.len() as u32);
        let f0_sid = module.intern_string("make_holder");
        let mut f0 = FunctionDescriptor::new(f0_sid);
        f0.id = f0_id;
        f0.register_count = 6;
        f0.return_type = TypeRef::Concrete(holder_id);
        f0.instructions = Some(vec![
            I::New { dst: Reg(0), type_id: holder_id.0, field_count: 2 },
            I::LoadSmallI { dst: Reg(1), value: 8 },
            I::LoadSmallI { dst: Reg(2), value: 0 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: new_arr_ops },
            I::TimeExtended { sub_op: TimeSubOpcode::MonotonicNanos.to_byte(), operands: mono_ops },
            I::SetF { obj: Reg(0), field_idx: 0, value: Reg(3) },
            I::SetF { obj: Reg(0), field_idx: 1, value: Reg(4) },
            I::Ret { value: Reg(0) },
        ]);
        module.functions.push(f0);

        // Function: StructFieldStore at managed slot 0 onto either a fresh AllocateUser (disjoint)
        // or an opaque Ptr parameter (unknown -> must fail closed and disqualify field #0).
        let mut alloc_ops = Vec::new();
        encode_reg(Reg(0), &mut alloc_ops);
        encode_reg(Reg(1), &mut alloc_ops);
        encode_reg(Reg(2), &mut alloc_ops);
        let sfs_ops = ForeignScalarField {
            slot: 0,
            offset: 0,
            kind: CType::U64,
            is_char: false,
        }
        .encode(Reg(1), Reg(0));
        let f1_id = FunctionId(module.functions.len() as u32);
        let f1_sid = module.intern_string("retire_raw");
        let mut f1 = FunctionDescriptor::new(f1_sid);
        f1.id = f1_id;
        f1.register_count = 4;
        if !use_unmanaged_alloc {
            let p_name = module.intern_string("raw");
            f1.params.push(ParamDescriptor {
                name: p_name,
                type_ref: TypeRef::Concrete(TypeId::PTR),
                is_mut: false,
                default: None,
                type_name: verum_vbc::types::StringId::EMPTY,
            });
        }
        let mut f1_body = vec![
            I::LoadSmallI { dst: Reg(1), value: 16 },
            I::LoadSmallI { dst: Reg(2), value: 8 },
        ];
        if use_unmanaged_alloc {
            f1_body.push(I::CbgrExtended {
                sub_op: CbgrSubOpcode::AllocateUser.to_byte(),
                operands: alloc_ops,
            });
        }
        f1_body.push(I::FfiExtended {
            sub_op: SystemSubOpcode::StructFieldStore.to_byte(),
            operands: sfs_ops,
        });
        f1_body.push(I::RetV);
        f1.instructions = Some(f1_body);
        module.functions.push(f1);

        (module, holder_id)
    };

    let returns = ArrayReturns::default();

    let (ok_mod, holder_id) = build_module(true);
    let ok_reach: HashSet<u32> = ok_mod.functions.iter().map(|f| f.id.0).collect();
    let sealed = sealed_fields::analyze(&ok_mod, Some(&ok_reach), &|_| None, &returns);
    assert_eq!(
        sealed.get(holder_id, 0),
        Some(8),
        "Holder#0 must remain sealed across TimeExtended and disjoint AllocateUser StructFieldStore"
    );

    let (neg_mod, neg_holder_id) = build_module(false);
    let neg_reach: HashSet<u32> = neg_mod.functions.iter().map(|f| f.id.0).collect();
    let neg_sealed = sealed_fields::analyze(&neg_mod, Some(&neg_reach), &|_| None, &returns);
    assert_eq!(
        neg_sealed.get(neg_holder_id, 0),
        None,
        "unknown-receiver StructFieldStore at slot 0 must fail closed and disqualify Holder#0"
    );
}

#[test]
fn unresolved_generic_type_layout_terminates_reachability_before_dead_packed_array() {
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_vbc::{
        Instruction as I, Reg, TypeId,
        encoding::encode_reg,
        instruction::{LayoutProperty, MemSubOpcode},
        module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
        types::{StringId, TypeParamId, TypeRef},
    };

    let build = |with_unresolved_layout: bool| -> VbcModule {
        let mut module = VbcModule::new("generic_template_trap".into());
        let sid = module.intern_string("generic_array_clone");
        let p_name = module.intern_string("input");
        let mut func = FunctionDescriptor::new(sid);
        func.id = FunctionId(0);
        func.register_count = 6;
        func.is_generic = true;
        func.params.push(ParamDescriptor {
            name: p_name,
            type_ref: TypeRef::Concrete(TypeId::INT),
            is_mut: false,
            default: None,
            type_name: StringId::EMPTY,
        });
        let mut new_arr_ops = Vec::new();
        encode_reg(Reg(2), &mut new_arr_ops);
        encode_reg(Reg(3), &mut new_arr_ops);
        encode_reg(Reg(4), &mut new_arr_ops);
        let mut body = Vec::new();
        if with_unresolved_layout {
            body.push(I::TypeLayout {
                dst: Reg(1),
                type_ref: TypeRef::Generic(TypeParamId(0)),
                property: LayoutProperty::PackedArrayFormat,
            });
        }
        // Control flow + NewByteArray + generic GetE would normally be refused
        // when reachable, but is dead behind an unresolved generic witness.
        body.extend([
            I::LoadSmallI { dst: Reg(3), value: 4 },
            I::LoadSmallI { dst: Reg(4), value: 0 },
            I::JmpIf { cond: Reg(0), offset: 2 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: new_arr_ops },
            I::GetE { dst: Reg(5), arr: Reg(0), idx: Reg(4) },
            I::Ret { value: Reg(5) },
        ]);
        func.instructions = Some(body);
        module.functions.push(func);
        module
    };

    let ctx = Context::create();
    let mut ok_lower = VbcToLlvmLowering::new(
        &ctx,
        LoweringConfig::debug("generic_trap_ok").with_debug_info(false),
    );
    ok_lower
        .lower_module(&build(true))
        .expect("dead packed array behind unresolved generic TypeLayout must lower to refusal");
    ok_lower.module().verify().unwrap();

    let mut neg_lower = VbcToLlvmLowering::new(
        &ctx,
        LoweringConfig::debug("generic_trap_neg").with_debug_info(false),
    );
    let err = neg_lower
        .lower_module(&build(false))
        .expect_err("reachable NewByteArray with generic GetE across control flow must still be refused");
    assert!(
        err.to_string().contains("no proof of separate storage"),
        "{err}"
    );
}

#[test]
fn acyclic_clone_before_ref_proves_packed_while_prior_or_looped_ref_rejects() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        encoding::encode_reg,
        instruction::{Instruction as I, MemSubOpcode},
        types::{TypeId, TypeRef},
    };

    let module = VbcModule::new("blake3_clone".into());
    let u32_8 = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U32)),
        length: 8,
    };
    let mut new_typed_ops = Vec::new();
    encode_reg(Reg(4), &mut new_typed_ops);
    encode_reg(Reg(1), &mut new_typed_ops);
    new_typed_ops.push(4); // format: width=4 (U32), float=false
    encode_reg(Reg(2), &mut new_typed_ops);
    let new_typed = I::MemExtended {
        sub_op: MemSubOpcode::NewTypedArray.to_byte(),
        operands: new_typed_ops,
    };
    let clone_op = I::CloneTyped {
        dst: Reg(5),
        src: Reg(4),
        type_ref: u32_8,
    };
    let expected = ArrayResultFact::Packed {
        width: 4,
        float: false,
        count: 8,
    };

    // Positive: acyclic `NewTypedArray r4 -> CloneTyped(r5, r4) -> Ref(r6, r4)`
    // matches `Blake3.new` copying `key` before passing `&key` downstream.
    let acyclic = [
        I::LoadSmallI { dst: Reg(1), value: 8 },
        I::LoadSmallI { dst: Reg(2), value: 0 },
        new_typed.clone(),
        clone_op.clone(),
        I::Ref { dst: Reg(6), src: Reg(4) },
        I::Ret { value: Reg(5) },
    ];
    let flow = InstructionFlow::build(&module, &acyclic).unwrap();
    let (inputs, _) = flow.packed_projections(&acyclic, &ContainerInputs::new()).unwrap();
    assert_eq!(inputs.get(&3), Some(&(Reg(4), Some(expected))));

    // Negative 1: taking `&r4` BEFORE `NewTypedArray r4` exposes r4's stack slot.
    let prior_ref = [
        I::Ref { dst: Reg(6), src: Reg(4) },
        I::LoadSmallI { dst: Reg(1), value: 8 },
        I::LoadSmallI { dst: Reg(2), value: 0 },
        new_typed.clone(),
        clone_op.clone(),
        I::Ret { value: Reg(5) },
    ];
    let flow = InstructionFlow::build(&module, &prior_ref).unwrap();
    let (inputs, _) = flow.packed_projections(&prior_ref, &ContainerInputs::new()).unwrap();
    assert_eq!(inputs.get(&4), Some(&(Reg(4), None)));

    // Negative 2: loop backedge from after `Ref(r6, r4)` back to `NewTypedArray r4`
    // propagates `r4` into `exposed_places` on iteration 2 and retracts the proof.
    let looped = [
        I::LoadSmallI { dst: Reg(1), value: 8 },
        I::LoadSmallI { dst: Reg(2), value: 0 },
        new_typed,
        clone_op,
        I::Ref { dst: Reg(6), src: Reg(4) },
        I::JmpIf { cond: Reg(0), offset: -3 },
        I::Ret { value: Reg(5) },
    ];
    let flow = InstructionFlow::build(&module, &looped).unwrap();
    let (inputs, _) = flow.packed_projections(&looped, &ContainerInputs::new()).unwrap();
    assert_eq!(inputs.get(&3), Some(&(Reg(4), None)));

    // Positive (Blake3.new shape): NewList -> Call -> GetE -> ListPush -> Mov
    // -> TryBegin (rethrow-only cleanup) -> New -> CloneTyped([U32; 8]) -> Ref.
    let u32_8 = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U32)),
        length: 8,
    };
    let list_builder = [
        I::NewList { dst: Reg(0), capacity_hint: 8 },
        I::Call {
            dst: Reg(1),
            func_id: 99,
            args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
        },
        I::LoadSmallI { dst: Reg(2), value: 0 },
        I::GetE { dst: Reg(3), arr: Reg(1), idx: Reg(2) },
        I::ListPush { list: Reg(0), val: Reg(3) },
        I::Mov { dst: Reg(4), src: Reg(0) },
        I::TryBegin { handler_offset: 6 },
        I::CloneTyped { dst: Reg(5), src: Reg(4), type_ref: u32_8.clone() },
        I::Ref { dst: Reg(6), src: Reg(4) },
        I::DropTyped { src: Reg(4), type_ref: u32_8.clone() },
        I::TryEnd,
        I::Jmp { offset: 3 },
        I::DropTyped { src: Reg(4), type_ref: u32_8.clone() },
        I::RethrowException,
        I::Ret { value: Reg(5) },
    ];
    let flow = InstructionFlow::build(&module, &list_builder).unwrap();
    let (inputs, _) = flow.packed_projections(&list_builder, &ContainerInputs::new()).unwrap();
    assert_eq!(inputs.get(&7), Some(&(Reg(4), Some(ArrayResultFact::List))));

    // Negative: mixing NewList and NewTypedArray on joined paths into CloneTyped
    // produces unknown geometry (None), refusing any unchecked copy fallback.
    let mut mixed_ops = Vec::new();
    encode_reg(Reg(4), &mut mixed_ops);
    encode_reg(Reg(1), &mut mixed_ops);
    mixed_ops.push(4);
    encode_reg(Reg(2), &mut mixed_ops);
    let mixed = [
        I::LoadSmallI { dst: Reg(1), value: 8 },
        I::LoadSmallI { dst: Reg(2), value: 0 },
        I::JmpIf { cond: Reg(0), offset: 3 },
        I::NewList { dst: Reg(4), capacity_hint: 8 },
        I::Jmp { offset: 2 },
        I::MemExtended { sub_op: MemSubOpcode::NewTypedArray.to_byte(), operands: mixed_ops },
        I::CloneTyped { dst: Reg(5), src: Reg(4), type_ref: u32_8 },
        I::Ret { value: Reg(5) },
    ];
    let flow = InstructionFlow::build(&module, &mixed).unwrap();
    let (inputs, _) = flow.packed_projections(&mixed, &ContainerInputs::new()).unwrap();
    assert_eq!(inputs.get(&6), Some(&(Reg(4), None)));
}

#[test]
fn returned_packed_array_survives_verified_readonly_byte_borrow_and_rejects_unverified_or_mutating_use() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        FunctionId,
        instruction::{Instruction as I, RegRange},
        types::{TypeId, TypeRef},
    };

    let module = VbcModule::new("caching_sha2_borrows".into());
    let u8_32 = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::U8)),
        length: 32,
    };
    let proof = packed_returns::ProjectedReturn {
        target: FunctionId(41),
        fact: ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 32,
        },
        edge: None,
        receiver: None,
    };
    let reader_id = FunctionId(77);
    let make_body = |extra: I| {
        vec![
            // Producer A (pc 0): borrowed read-only by reader (pc 4) AND read by GetE (pc 11).
            I::Call {
                dst: Reg(1),
                func_id: 41,
                args: RegRange::new(Reg(0), 1),
            },
            I::Mov { dst: Reg(2), src: Reg(1) },
            I::Ref { dst: Reg(3), src: Reg(2) },
            I::Mov { dst: Reg(4), src: Reg(3) },
            I::Call {
                dst: Reg(5),
                func_id: 77,
                args: RegRange::new(Reg(4), 1),
            },
            // Producer B (pc 5): borrowed read-only by reader (pc 9) with NO GetE, only DropTyped.
            I::Call {
                dst: Reg(6),
                func_id: 41,
                args: RegRange::new(Reg(0), 1),
            },
            I::Mov { dst: Reg(7), src: Reg(6) },
            I::Ref { dst: Reg(8), src: Reg(7) },
            I::Mov { dst: Reg(9), src: Reg(8) },
            I::Call {
                dst: Reg(10),
                func_id: 77,
                args: RegRange::new(Reg(9), 1),
            },
            I::JmpIf { cond: Reg(0), offset: 2 },
            I::GetE { dst: Reg(11), arr: Reg(2), idx: Reg(0) },
            extra,
            I::DropTyped { src: Reg(7), type_ref: u8_32.clone() },
            I::DropTyped { src: Reg(2), type_ref: u8_32.clone() },
            I::Ret { value: Reg(11) },
        ]
    };

    // Positive: verified read-only `byte_reads` callee admits both producers and the GetE read.
    let body = make_body(I::Nop);
    let flow = InstructionFlow::build(&module, &body).unwrap();
    let mut storage = ArrayStorage::for_body(&body, &[]);
    let mut inputs = ContainerInputs::new();
    storage
        .returned_projections(
            &flow,
            &body,
            &mut inputs,
            |id, arity| (id == 41 && arity == 1).then_some(proof),
            |id, arity, arg| {
                (id == 77 && arity == 1 && arg == 0)
                    .then_some((reader_id, 32, ByteReaderKind::Cell))
            },
        )
        .unwrap();
    assert_eq!(inputs.get(&11), Some(&(Reg(2), Some(proof.fact))));
    assert!(storage.list_borrows.contains_key(&2));
    assert!(storage.list_borrows.contains_key(&7));
    assert_eq!(
        storage.verified_reader_calls.get(&4),
        Some(&(0, reader_id, 32, ByteReaderKind::Cell))
    );
    assert_eq!(
        storage.verified_reader_calls.get(&9),
        Some(&(0, reader_id, 32, ByteReaderKind::Cell))
    );
    storage.selected_call_result(0, Reg(1), None, Some(&proof)).unwrap();
    storage.selected_call_result(5, Reg(6), None, Some(&proof)).unwrap();

    // Positive (slice_readers / Cell(1)): verified RefSlice byte reader records ByteReaderKind::Slice
    // while keeping ViewStorage::Cell(1) FatRef so RefSlice dispatches via cell_bb.
    let mut slice_storage = ArrayStorage::for_body(&body, &[]);
    let mut slice_inputs = ContainerInputs::new();
    slice_storage
        .returned_projections(
            &flow,
            &body,
            &mut slice_inputs,
            |id, arity| (id == 41 && arity == 1).then_some(proof),
            |id, arity, arg| {
                (id == 77 && arity == 1 && arg == 0)
                    .then_some((reader_id, 32, ByteReaderKind::Slice))
            },
        )
        .unwrap();
    assert_eq!(
        slice_storage.list_borrows.get(&2).map(|(_, v)| v.storage),
        Some(ViewStorage::Cell(1))
    );
    assert_eq!(
        slice_storage.verified_reader_calls.get(&4),
        Some(&(0, reader_id, 32, ByteReaderKind::Slice))
    );
    slice_storage.selected_call_result(0, Reg(1), None, Some(&proof)).unwrap();
    slice_storage.selected_call_result(5, Reg(6), None, Some(&proof)).unwrap();

    // Negative 1: unverified callee (byte_reader returns None) rejects GetE and closed_reads.
    let mut unverified = ArrayStorage::for_body(&body, &[]);
    let mut unverified_inputs = ContainerInputs::new();
    unverified
        .returned_projections(
            &flow,
            &body,
            &mut unverified_inputs,
            |id, arity| (id == 41 && arity == 1).then_some(proof),
            |_, _, _| None,
        )
        .unwrap();
    assert!(unverified_inputs.is_empty());
    assert!(unverified.verified_reader_calls.is_empty());
    assert!(unverified.selected_call_result(0, Reg(1), None, Some(&proof)).is_err());
    assert!(unverified.selected_call_result(5, Reg(6), None, Some(&proof)).is_err());

    // Negative 2: mismatched byte count (16 != 32) rejects GetE and closed_reads.
    let mut wrong_count = ArrayStorage::for_body(&body, &[]);
    let mut wrong_inputs = ContainerInputs::new();
    wrong_count
        .returned_projections(
            &flow,
            &body,
            &mut wrong_inputs,
            |id, arity| (id == 41 && arity == 1).then_some(proof),
            |id, arity, arg| {
                (id == 77 && arity == 1 && arg == 0)
                    .then_some((reader_id, 16, ByteReaderKind::Cell))
            },
        )
        .unwrap();
    assert!(wrong_inputs.is_empty());
    assert!(wrong_count.verified_reader_calls.is_empty());
    assert!(wrong_count.selected_call_result(0, Reg(1), None, Some(&proof)).is_err());

    // Negative 3: later mutation or unverified escape withdraws BOTH GetE and closed_reads.
    for bad_op in [
        I::SetE { arr: Reg(2), idx: Reg(0), value: Reg(11) },
        I::RefLocal { dst: Reg(12), src: Reg(2) },
        I::Ret { value: Reg(2) },
    ] {
        let bad_body = make_body(bad_op);
        let bad_flow = InstructionFlow::build(&module, &bad_body).unwrap();
        let mut rejected = ArrayStorage::for_body(&bad_body, &[]);
        let mut bad_inputs = ContainerInputs::new();
        rejected
            .returned_projections(
                &bad_flow,
                &bad_body,
                &mut bad_inputs,
                |id, arity| (id == 41 && arity == 1).then_some(proof),
                |id, arity, arg| {
                    (id == 77 && arity == 1 && arg == 0)
                        .then_some((reader_id, 32, ByteReaderKind::Cell))
                },
            )
            .unwrap();
        assert!(bad_inputs.is_empty());
        assert!(rejected.selected_call_result(0, Reg(1), None, Some(&proof)).is_err());
    }
}

#[test]
fn slice_readers_admits_arr32_to_list_shape_and_rejects_escapes_and_oob() {
    use verum_vbc::encoding::{ProjectionAccess, SliceProjectionLayout, encode_reg};
    use verum_vbc::instruction::{BinaryIntOp, CbgrSubOpcode, Instruction as I, MemSubOpcode, RegRange};
    use verum_vbc::module::ParamDescriptor;
    use verum_vbc::types::{StringId, TypeId, TypeRef};

    let module = VbcModule::new("slice_reader_test".to_string());
    let params = vec![ParamDescriptor {
        name: StringId::EMPTY,
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: 32,
        },
        is_mut: false,
        default: None,
        type_name: StringId::EMPTY,
    }];
    let make_body = |len_val: i64, access: ProjectionAccess, stride: u16, ret_reg: Reg| {
        let mut ops = Vec::new();
        for r in [Reg(5), Reg(0), Reg(1), Reg(4)] {
            encode_reg(r, &mut ops);
        }
        SliceProjectionLayout { access, stride }.encode(&mut ops);
        let mut list_ops = Vec::new();
        encode_reg(Reg(2), &mut list_ops);
        encode_reg(Reg(1), &mut list_ops);
        vec![
            I::LoadI { dst: Reg(1), value: 32 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteList.to_byte(), operands: list_ops },
            I::Mov { dst: Reg(3), src: Reg(2) },
            I::TryBegin { handler_offset: 11 },
            I::LoadSmallI { dst: Reg(1), value: 0 },
            I::LoadI { dst: Reg(5), value: len_val },
            I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(4), a: Reg(5), b: Reg(1) },
            I::CbgrExtended { sub_op: CbgrSubOpcode::RefSlice.to_byte(), operands: ops },
            I::Mov { dst: Reg(6), src: Reg(5) },
            I::RefLocal { dst: Reg(4), src: Reg(3) },
            I::SetCallWitness { type_args: vec![TypeRef::Concrete(TypeId::U8)] },
            I::CallM {
                dst: Reg(5),
                receiver: Reg(4),
                method_id: 0,
                args: RegRange::new(Reg(6), 1),
            },
            I::Mov { dst: Reg(5), src: ret_reg },
            I::TryEnd,
            I::Jmp { offset: 3 },
            I::DropTyped { src: Reg(3), type_ref: TypeRef::Concrete(TypeId::LIST) },
            I::RethrowException,
            I::Ret { value: Reg(5) },
        ]
    };
    let list_ret = TypeRef::Concrete(TypeId::LIST);
    // Positive: exact arr32_to_list shape (NewByteList + TryBegin + 0..32 shared stride-0 RefSlice into extend_from_slice).
    let good = make_body(32, ProjectionAccess::Shared, 0, Reg(3));
    let found = byte_borrows::slice_readers(&module, &good, &params, &list_ret).unwrap();
    assert_eq!(found.get(&Reg(0)), Some(&32));
    // Negative 1: out-of-bounds slice (33 > 32) rejected.
    let oob = make_body(33, ProjectionAccess::Shared, 0, Reg(3));
    assert!(byte_borrows::slice_readers(&module, &oob, &params, &list_ret).is_none());
    // Negative 2: non-shared (Inherit) RefSlice rejected.
    let inherited = make_body(32, ProjectionAccess::Inherit, 0, Reg(3));
    assert!(byte_borrows::slice_readers(&module, &inherited, &params, &list_ret).is_none());
    // Negative 3: static stride != 0 rejected (would bypass FatRef cell_bb unwrapping).
    let raw_stride = make_body(32, ProjectionAccess::Shared, 1, Reg(3));
    assert!(byte_borrows::slice_readers(&module, &raw_stride, &params, &list_ret).is_none());
    // Negative 4: returning derived slice (r6) rejected.
    let leak_ret = make_body(32, ProjectionAccess::Shared, 0, Reg(6));
    assert!(byte_borrows::slice_readers(&module, &leak_ret, &params, &list_ret).is_none());
    // Negative 5: Slice return type rejected.
    assert!(byte_borrows::slice_readers(
        &module,
        &good,
        &params,
        &TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8))),
    )
    .is_none());
}

#[test]
fn sealed_record_fields_survive_typed_tls_asvar_gpu_and_dead_generic_assert_while_failing_closed() {
    use std::collections::HashSet;
    use verum_vbc::{
        Instruction as I, Reg, TypeId,
        encoding::encode_reg,
        instruction::{CbgrSubOpcode, CompareOp, GpuSubOpcode, MemSubOpcode, RegRange},
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
        types::{TypeParamId, TypeRef},
    };

    #[derive(Clone, Copy)]
    enum Mode {
        Positive,
        DynamicTlsSlot,
        MutableTlsStaticSlotRef,
        LiveAssertOnConcreteResource,
    }

    let run = |mode: Mode| -> Option<u64> {
        let mut module = VbcCodegen::new()
            .compile_module(
                &Parser::new(
                    "type Digest is { state: Int, buf: [Byte; 64] }; \
                     type Boxed is { a: Int, b: Int }; \
                     fn stub() -> Int { 0 }",
                )
                .parse_module()
                .unwrap(),
            )
            .unwrap();
        let digest_id = module
            .types
            .iter()
            .find(|t| module.get_string(t.name) == Some("Digest"))
            .unwrap()
            .id;
        let boxed_id = module
            .types
            .iter()
            .find(|t| module.get_string(t.name) == Some("Boxed"))
            .unwrap()
            .id;

        // 1. Digest constructor packing `buf: [Byte; 64]` at field #1.
        let mut new_arr_ops = Vec::new();
        encode_reg(Reg(3), &mut new_arr_ops);
        encode_reg(Reg(1), &mut new_arr_ops);
        encode_reg(Reg(2), &mut new_arr_ops);
        let f_make_id = FunctionId(module.functions.len() as u32);
        let f_make_sid = module.intern_string("make_digest");
        let mut f_make = FunctionDescriptor::new(f_make_sid);
        f_make.id = f_make_id;
        f_make.register_count = 5;
        f_make.return_type = TypeRef::Concrete(digest_id);
        f_make.instructions = Some(vec![
            I::New { dst: Reg(0), type_id: digest_id.0, field_count: 2 },
            I::LoadI { dst: Reg(1), value: 64 },
            I::LoadSmallI { dst: Reg(2), value: 0 },
            I::MemExtended { sub_op: MemSubOpcode::NewByteArray.to_byte(), operands: new_arr_ops },
            I::SetF { obj: Reg(0), field_idx: 0, value: Reg(2) },
            I::SetF { obj: Reg(0), field_idx: 1, value: Reg(3) },
            I::Ret { value: Reg(0) },
        ]);
        module.functions.push(f_make);

        // 2. Unrelated record constructor containing GpuExtended(GraphCreate) before SetF #1.
        let mut gpu_ops = Vec::new();
        encode_reg(Reg(1), &mut gpu_ops);
        let f_gpu_id = FunctionId(module.functions.len() as u32);
        let f_gpu_sid = module.intern_string("make_boxed_gpu");
        let mut f_gpu = FunctionDescriptor::new(f_gpu_sid);
        f_gpu.id = f_gpu_id;
        f_gpu.register_count = 3;
        f_gpu.return_type = TypeRef::Concrete(boxed_id);
        f_gpu.instructions = Some(vec![
            I::New { dst: Reg(0), type_id: boxed_id.0, field_count: 2 },
            I::GpuExtended { sub_op: GpuSubOpcode::GraphCreate.to_byte(), operands: gpu_ops },
            I::SetF { obj: Reg(0), field_idx: 0, value: Reg(1) },
            I::SetF { obj: Reg(0), field_idx: 1, value: Reg(1) },
            I::Ret { value: Reg(0) },
        ]);
        module.functions.push(f_gpu);

        // 3. Result<(Int, Int), Int> extracted via AsVar(tag=0) then tuple SetF #1.
        let f_asvar_id = FunctionId(module.functions.len() as u32);
        let f_asvar_sid = module.intern_string("extract_result_tuple");
        let mut f_asvar = FunctionDescriptor::new(f_asvar_sid);
        f_asvar.id = f_asvar_id;
        f_asvar.register_count = 4;
        let p_res = module.intern_string("res");
        f_asvar.params.push(ParamDescriptor {
            name: p_res,
            type_ref: TypeRef::Instantiated {
                base: TypeId::RESULT,
                args: vec![
                    TypeRef::Tuple(vec![
                        TypeRef::Concrete(TypeId::INT),
                        TypeRef::Concrete(TypeId::INT),
                    ]),
                    TypeRef::Concrete(TypeId::INT),
                ],
            },
            is_mut: false,
            default: None,
            type_name: verum_vbc::types::StringId::EMPTY,
        });
        f_asvar.instructions = Some(vec![
            I::AsVar { dst: Reg(1), value: Reg(0), tag: 0 },
            I::LoadUnit { dst: Reg(2) },
            I::SetF { obj: Reg(1), field_idx: 1, value: Reg(2) },
            I::RetV,
        ]);
        module.functions.push(f_asvar);

        // 4. Closed-world TLS slot #7 holding Maybe<Boxed>, initialized with the
        //    compiler scalar_initializer_mirror suffix, updated with Some(Boxed),
        //    and borrowed via TlsGet -> GetVariantDataRef -> RefField #1.
        let mut sm_addr_ops = Vec::new();
        encode_reg(Reg(1), &mut sm_addr_ops);
        sm_addr_ops.extend_from_slice(&7u16.to_le_bytes());
        let mut ptr_write_ops = Vec::new();
        encode_reg(Reg(1), &mut ptr_write_ops);
        encode_reg(Reg(0), &mut ptr_write_ops);
        ptr_write_ops.push(8);
        let f_init_id = FunctionId(module.functions.len() as u32);
        let f_init_sid = module.intern_string("__tls_init_BOXED_SLOT");
        let mut f_init = FunctionDescriptor::new(f_init_sid);
        f_init.id = f_init_id;
        f_init.register_count = 3;
        f_init.instructions = Some(vec![
            I::MakeVariantTyped { dst: Reg(0), type_id: TypeId::MAYBE.0, tag: 0, field_count: 0 },
            I::LoadI { dst: Reg(1), value: 7 },
            I::TlsSet { slot: Reg(1), val: Reg(0) },
            I::MemExtended { sub_op: MemSubOpcode::StaticMutAddr.to_byte(), operands: sm_addr_ops },
            I::MemExtended { sub_op: MemSubOpcode::PtrWrite.to_byte(), operands: ptr_write_ops },
            I::Ret { value: Reg(0) },
        ]);
        module.functions.push(f_init);

        let f_tls_w_id = FunctionId(module.functions.len() as u32);
        let f_tls_w_sid = module.intern_string("write_boxed_tls");
        let mut f_tls_w = FunctionDescriptor::new(f_tls_w_sid);
        f_tls_w.id = f_tls_w_id;
        f_tls_w.register_count = 5;
        let mut w_body = vec![
            I::New { dst: Reg(2), type_id: boxed_id.0, field_count: 2 },
            I::MakeVariantTyped { dst: Reg(3), type_id: TypeId::MAYBE.0, tag: 1, field_count: 1 },
            I::SetVariantData { variant: Reg(3), field: 0, value: Reg(2) },
        ];
        match mode {
            Mode::DynamicTlsSlot => {
                let p_slot = module.intern_string("slot");
                f_tls_w.params.push(ParamDescriptor {
                    name: p_slot,
                    type_ref: TypeRef::Concrete(TypeId::INT),
                    is_mut: false,
                    default: None,
                    type_name: verum_vbc::types::StringId::EMPTY,
                });
                w_body.push(I::TlsSet { slot: Reg(0), val: Reg(3) });
            }
            Mode::MutableTlsStaticSlotRef => {
                w_body.push(I::LoadI { dst: Reg(1), value: 7 });
                w_body.push(I::TlsSet { slot: Reg(1), val: Reg(3) });
                w_body.push(I::StaticSlotRef {
                    dst: Reg(4),
                    slot: 7,
                    type_ref: TypeRef::Concrete(TypeId::PTR),
                    thread_local: true,
                    mutable: true,
                });
            }
            Mode::Positive | Mode::LiveAssertOnConcreteResource => {
                w_body.push(I::LoadI { dst: Reg(1), value: 7 });
                w_body.push(I::TlsSet { slot: Reg(1), val: Reg(3) });
            }
        }
        w_body.push(I::RetV);
        f_tls_w.instructions = Some(w_body);
        module.functions.push(f_tls_w);

        let mut rf_ops = Vec::new();
        encode_reg(Reg(4), &mut rf_ops);
        encode_reg(Reg(3), &mut rf_ops);
        rf_ops.push(1);
        let f_tls_r_id = FunctionId(module.functions.len() as u32);
        let f_tls_r_sid = module.intern_string("read_boxed_tls");
        let mut f_tls_r = FunctionDescriptor::new(f_tls_r_sid);
        f_tls_r.id = f_tls_r_id;
        f_tls_r.register_count = 6;
        f_tls_r.instructions = Some(vec![
            I::LoadI { dst: Reg(1), value: 7 },
            I::TlsGet { dst: Reg(2), slot: Reg(1) },
            I::GetVariantDataRef { dst: Reg(3), variant: Reg(2), field: 0 },
            I::CbgrExtended { sub_op: CbgrSubOpcode::RefField.to_byte(), operands: rf_ops },
            I::RetV,
        ]);
        module.functions.push(f_tls_r);

        // 5. Unresolved-generic TypeResource assert stops dead fallthrough;
        //    concrete Int TypeResource assert is live and must fail closed on unknown SetF #1.
        let assert_msg = module.intern_string("generic ownership requires resolved type");
        let f_assert_id = FunctionId(module.functions.len() as u32);
        let f_assert_sid = module.intern_string("generic_resource_guard");
        let mut f_assert = FunctionDescriptor::new(f_assert_sid);
        f_assert.id = f_assert_id;
        f_assert.register_count = 5;
        let p_raw = module.intern_string("raw");
        f_assert.params.push(ParamDescriptor {
            name: p_raw,
            type_ref: TypeRef::Concrete(TypeId::PTR),
            is_mut: false,
            default: None,
            type_name: verum_vbc::types::StringId::EMPTY,
        });
        let queried_ty = if matches!(mode, Mode::LiveAssertOnConcreteResource) {
            TypeRef::Concrete(TypeId::INT)
        } else {
            TypeRef::Generic(TypeParamId(0))
        };
        f_assert.instructions = Some(vec![
            I::TypeResource { dst: Reg(1), type_ref: queried_ty },
            I::LoadI { dst: Reg(2), value: 0 },
            I::CmpI { op: CompareOp::Ne, dst: Reg(3), a: Reg(1), b: Reg(2) },
            I::Assert { cond: Reg(3), message_id: assert_msg.0 },
            I::LoadUnit { dst: Reg(4) },
            I::SetF { obj: Reg(0), field_idx: 1, value: Reg(4) },
            I::RetV,
        ]);
        module.functions.push(f_assert);

        let _ = RegRange { start: Reg(0), count: 0 };
        let reach: HashSet<u32> = module.functions.iter().map(|f| f.id.0).collect();
        let returns = ArrayReturns::default();
        let sealed = sealed_fields::analyze(&module, Some(&reach), &|_| None, &returns);
        sealed.get(digest_id, 1)
    };

    assert_eq!(
        run(Mode::Positive),
        Some(64),
        "Digest#1 must stay sealed across GpuExtended, AsVar(Result), closed-world TLS, and dead generic TypeResource assert"
    );
    assert_eq!(
        run(Mode::DynamicTlsSlot),
        None,
        "dynamic-slot TlsSet must fail closed and disqualify Digest#1"
    );
    assert_eq!(
        run(Mode::MutableTlsStaticSlotRef),
        None,
        "mutable StaticSlotRef on TLS slot #7 must poison slot #7 and disqualify Digest#1"
    );
    assert_eq!(
        run(Mode::LiveAssertOnConcreteResource),
        None,
        "live TypeResource assert must NOT skip following unknown SetF #1"
    );
}

#[test]
fn discharge_proved_generic_accesses_accepts_closed_return_and_immutable_slice_and_fails_closed() {
    use verum_vbc::{
        Instruction as I, Reg, TypeId,
        encoding::encode_reg,
        instruction::{MemSubOpcode, RegRange},
        module::ParamDescriptor,
        types::{StringId, TypeRef},
    };

    let params = vec![ParamDescriptor {
        name: StringId(0),
        type_ref: TypeRef::Reference {
            inner: Box::new(TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)))),
            mutability: verum_vbc::types::Mutability::Immutable,
            tier: verum_vbc::types::CbgrTier::Tier0,
        },
        is_mut: false,
        default: None,
        type_name: StringId(0),
    }];
    let new_byte_array = |dst: Reg, len: Reg, fill: Reg| {
        let mut ops = Vec::new();
        encode_reg(dst, &mut ops);
        encode_reg(len, &mut ops);
        encode_reg(fill, &mut ops);
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands: ops,
        }
    };
    let module = verum_vbc::VbcModule::new("discharge_test".into());
    let packed48 = ArrayResultFact::Packed {
        width: 1,
        float: false,
        count: 48,
    };

    // Positive: HmacSha384.new shape — NewByteArray + Len/GetE on immutable
    // slice param r0 (also passed by value via Mov+Call) + GetE on proved call
    // result r4 across control flow.
    let body = vec![
        I::LoadI { dst: Reg(1), value: 128 },
        I::LoadI { dst: Reg(2), value: 0 },
        new_byte_array(Reg(3), Reg(1), Reg(2)),
        I::Len { dst: Reg(4), arr: Reg(0), type_hint: 0 },
        I::JmpIf { cond: Reg(4), offset: 5 },
        I::Mov { dst: Reg(5), src: Reg(0) },
        I::Call {
            dst: Reg(6),
            func_id: 99,
            args: RegRange { start: Reg(5), count: 1 },
        },
        I::GetE { dst: Reg(7), arr: Reg(6), idx: Reg(2) }, // pc 7: proved in inputs
        I::Jmp { offset: 2 },
        I::GetE { dst: Reg(7), arr: Reg(0), idx: Reg(2) }, // pc 9: immutable slice r0
        I::Ret { value: Reg(3) },
    ];
    let flow = crate::llvm::vbc_lowering::instruction_flow::InstructionFlow::build(&module, &body)
        .expect("flow");
    let mut inputs = ContainerInputs::new();
    inputs.insert(7, (Reg(6), Some(packed48)));

    let mut storage = ArrayStorage::for_body_in(Some(&module), &body, &params);
    assert!(storage.has_generic_access, "mixed body starts guarded");
    storage.discharge_proved_generic_accesses(&flow, &body, &params, &inputs);
    assert!(
        !storage.has_generic_access,
        "all reachable generic accesses are proved by inputs + immutable slice param"
    );
    assert!(storage.preflight_allocations(&flow, &body).is_ok());

    // Negative 1: missing input proof on r6 -> must fail closed.
    let mut storage_unproved = ArrayStorage::for_body_in(Some(&module), &body, &params);
    storage_unproved.discharge_proved_generic_accesses(&flow, &body, &params, &ContainerInputs::new());
    assert!(
        storage_unproved.has_generic_access,
        "unproved GetE on call result r6 must fail closed"
    );

    // Negative 2: taking address of slice param r0 via Ref -> must fail closed.
    let mut body_ref = body.clone();
    body_ref[5] = I::Ref { dst: Reg(5), src: Reg(0) };
    let flow_ref =
        crate::llvm::vbc_lowering::instruction_flow::InstructionFlow::build(&module, &body_ref)
            .expect("flow");
    let mut storage_ref = ArrayStorage::for_body_in(Some(&module), &body_ref, &params);
    storage_ref.discharge_proved_generic_accesses(&flow_ref, &body_ref, &params, &inputs);
    assert!(
        storage_ref.has_generic_access,
        "address-taken slice param r0 must fail closed"
    );

    // Negative 3: overwriting slice param r0 -> must fail closed.
    let mut body_overwrite = body.clone();
    body_overwrite[5] = I::Mov { dst: Reg(0), src: Reg(3) };
    let flow_ow =
        crate::llvm::vbc_lowering::instruction_flow::InstructionFlow::build(&module, &body_overwrite)
            .expect("flow");
    let mut storage_ow = ArrayStorage::for_body_in(Some(&module), &body_overwrite, &params);
    storage_ow.discharge_proved_generic_accesses(&flow_ow, &body_overwrite, &params, &inputs);
    assert!(
        storage_ow.has_generic_access,
        "overwritten slice param r0 must fail closed"
    );
}

#[test]
fn sealed_byte_field_requires_a_reaching_store_and_checks_each_guarded_writer() {
    use crate::llvm::vbc_lowering::instruction_flow::{InstructionFlow, ProvenVariantTag};
    use verum_vbc::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef,
        encoding::encode_reg, module::ParamDescriptor, types::StringId,
    };
    let source = "type Parcel is { tag: Int, bytes: [Byte; 8] }; \
                  type Counter is { index: Int, total: Int }; fn dummy() -> Int { 0 }";
    let mut module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let record = |name: &str| {
        module
            .types
            .iter()
            .find(|t| module.get_string(t.name) == Some(name))
            .unwrap()
            .id
    };
    let owner = record("Parcel");
    let other = record("Counter");
    let mut make = FunctionDescriptor::new(module.intern_string("construct"));
    make.id = FunctionId(module.functions.len() as u32);
    make.register_count = 4;
    make.return_type = TypeRef::Concrete(owner);
    let mut operands = vec![];
    for r in [3, 1, 2] {
        encode_reg(Reg(r), &mut operands);
    }
    make.instructions = Some(vec![
        I::New {
            dst: Reg(0),
            type_id: owner.0,
            field_count: 2,
        },
        I::LoadSmallI {
            dst: Reg(1),
            value: 8,
        },
        I::LoadSmallI {
            dst: Reg(2),
            value: 0,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::NewByteArray.to_byte(),
            operands,
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(2),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 1,
            value: Reg(3),
        },
        I::Ret { value: Reg(0) },
    ]);
    let make_id = module.add_function(make);

    // A Result<Maybe<(Int, Int)>, Parcel> and a short-circuit test.
    // On success r6 is the tuple. Failure does not prove Err, since
    // a correct Ok(None) can take the failure branch too.
    let mut writer = FunctionDescriptor::new(module.intern_string("writer"));
    writer.id = FunctionId(module.functions.len() as u32);
    writer.register_count = 64;
    let int = TypeRef::Concrete(TypeId::INT);
    let payload = TypeRef::Instantiated {
        base: TypeId::MAYBE,
        args: vec![TypeRef::Tuple(vec![int.clone(), int])],
    };
    writer.params.push(ParamDescriptor {
        name: StringId::EMPTY,
        is_mut: false,
        default: None,
        type_name: StringId::EMPTY,
        type_ref: TypeRef::Instantiated {
            base: TypeId::RESULT,
            args: vec![payload, TypeRef::Concrete(owner)],
        },
    });
    let body = vec![
        I::IsVar {
            dst: Reg(2),
            value: Reg(0),
            tag: 0,
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 4,
        },
        I::GetVariantData {
            dst: Reg(3),
            variant: Reg(0),
            field: 0,
        },
        I::IsVar {
            dst: Reg(4),
            value: Reg(3),
            tag: 1,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(4),
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 6,
        },
        I::GetVariantData {
            dst: Reg(5),
            variant: Reg(0),
            field: 0,
        },
        I::GetVariantData {
            dst: Reg(6),
            variant: Reg(5),
            field: 0,
        },
        I::LoadUnit { dst: Reg(7) },
        I::SetF {
            obj: Reg(6),
            field_idx: 1,
            value: Reg(7),
        },
        I::RetV,
        I::GetVariantData {
            dst: Reg(8),
            variant: Reg(0),
            field: 0,
        },
        I::RetV,
    ];
    let tags = InstructionFlow::build(&module, &body)
        .unwrap()
        .proven_variant_tags(&body)
        .unwrap();
    assert_eq!(tags.get(&2), Some(&ProvenVariantTag::Is(0)));
    assert_eq!(tags.get(&6), Some(&ProvenVariantTag::Is(0)));
    assert_eq!(tags.get(&11), None);
    writer.instructions = Some(body.clone());
    let writer_id = module.add_function(writer);
    let sealed = |image: &VbcModule| {
        let selected = image.functions.iter().map(|f| f.id.0).collect();
        sealed_fields::analyze(image, Some(&selected), &|_| None, &ArrayReturns::default())
            .get(owner, 1)
    };
    assert_eq!(sealed(&module), Some(8));

    // Remove, detach, resize or erase the real producer. The field's
    // declaration alone never creates a proof of a packed allocation.
    for (pc, replacement) in [
        (5, I::Nop),
        (
            5,
            I::SetF {
                obj: Reg(0),
                field_idx: 1,
                value: Reg(2),
            },
        ),
        (
            1,
            I::LoadSmallI {
                dst: Reg(1),
                value: 7,
            },
        ),
        (3, I::LoadUnit { dst: Reg(3) }),
    ] {
        let mut bad = module.clone();
        bad.get_function_mut(make_id)
            .unwrap()
            .instructions
            .as_mut()
            .unwrap()[pc] = replacement;
        assert_eq!(sealed(&bad), None, "corrupt producer at {pc}");
    }
    for (pc, replacement) in [
        (0, I::LoadTrue { dst: Reg(2) }),
        (
            1,
            I::JmpIf {
                cond: Reg(2),
                offset: 4,
            },
        ),
        (4, I::LoadUnit { dst: Reg(0) }),
        (
            5,
            I::JmpIf {
                cond: Reg(2),
                offset: 6,
            },
        ),
    ] {
        let mut bad = module.clone();
        bad.get_function_mut(writer_id)
            .unwrap()
            .instructions
            .as_mut()
            .unwrap()[pc] = replacement;
        assert_eq!(sealed(&bad), None, "unproved receiver at {pc}");
    }

    // A correct constructor elsewhere must not hide an object which can
    // escape before its field is installed or whose array comes from only
    // one side of a branch.
    for conditional in [false, true] {
        let mut bad = module.clone();
        let mut detached = bad.get_function(make_id).unwrap().clone();
        detached.name = bad.intern_string("detached");
        detached.id = FunctionId(bad.functions.len() as u32);
        if conditional {
            detached.params.push(ParamDescriptor {
                name: StringId::EMPTY,
                is_mut: false,
                default: None,
                type_name: StringId::EMPTY,
                type_ref: TypeRef::Concrete(TypeId::BOOL),
            });
            detached.register_count = 5;
            let instructions = detached.instructions.as_mut().unwrap();
            instructions.insert(0, I::Mov { dst: Reg(4), src: Reg(0) });
            instructions.insert(4, I::JmpNot { cond: Reg(4), offset: 2 });
        } else {
            detached.instructions.as_mut().unwrap()[5] = I::Nop;
        }
        bad.add_function(detached);
        assert_eq!(sealed(&bad), None);
    }

    // Each forward arm changes a distinct register. Revisiting the common
    // tail once per arm would exhaust the work limit for this small DAG.
    let mut arms = vec![I::New {
        dst: Reg(1),
        type_id: other.0,
        field_count: 2,
    }];
    arms.push(I::LoadTrue { dst: Reg(2) });
    for r in 3..35 {
        arms.push(I::LoadSmallI {
            dst: Reg(r),
            value: 0,
        });
    }
    let join = arms.len() + 3 * 32;
    for r in 3..35 {
        arms.push(I::JmpNot {
            cond: Reg(2),
            offset: 3,
        });
        arms.push(I::LoadSmallI {
            dst: Reg(r),
            value: 1,
        });
        arms.push(I::Jmp {
            offset: (join - arms.len()) as i32,
        });
    }
    arms.resize(join + 128, I::Nop);
    arms.push(I::SetF {
        obj: Reg(1),
        field_idx: 1,
        value: Reg(3),
    });
    arms.push(I::RetV);
    module.get_function_mut(writer_id).unwrap().instructions = Some(arms);
    assert_eq!(sealed(&module), Some(8));
}

#[test]
fn private_index_requires_guarded_field_fresh_aliases_and_every_backedge() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::instruction::{Instruction as I, RegRange};

    let module = VbcModule::new("private_index".into());
    let inspect = |body: &[I]| {
        InstructionFlow::build(&module, body)
            .unwrap()
            .private_read_sites(body, |id, n| ((id, n) == (7, 1), (id, n) == (8, 1)))
            .unwrap()
    };
    let call = |dst, func_id, src| I::Call {
        dst: Reg(dst),
        func_id,
        args: RegRange::new(Reg(src), 1),
    };
    let body = [
        call(2, 7, 0),
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        call(8, 7, 0),
        I::Mov {
            dst: Reg(9),
            src: Reg(8),
        },
        I::New {
            dst: Reg(5),
            type_id: 82,
            field_count: 2,
        },
        I::LoadI {
            dst: Reg(6),
            value: -1,
        },
        I::SetF {
            obj: Reg(5),
            field_idx: 0,
            value: Reg(6),
        },
        I::LoadFalse { dst: Reg(6) },
        I::SetF {
            obj: Reg(5),
            field_idx: 1,
            value: Reg(6),
        },
        call(5, 8, 5),
        I::Mov {
            dst: Reg(7),
            src: Reg(5),
        },
        I::Nop,
        I::CallM {
            dst: Reg(5),
            receiver: Reg(7),
            method_id: 9,
            args: RegRange::new(Reg(0), 0),
        },
        I::IsVar {
            dst: Reg(6),
            value: Reg(5),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(6),
            offset: 8,
        },
        I::GetVariantData {
            dst: Reg(10),
            variant: Reg(5),
            field: 0,
        },
        I::Mov {
            dst: Reg(11),
            src: Reg(10),
        },
        I::Nop,
        I::GetE {
            dst: Reg(12),
            arr: Reg(3),
            idx: Reg(11),
        },
        I::GetE {
            dst: Reg(13),
            arr: Reg(9),
            idx: Reg(11),
        },
        I::Nop,
        I::Jmp { offset: -9 },
        I::RetV,
    ];
    let plan = inspect(&body);
    assert_eq!(plan.reads.get(&18), Some(&(Reg(3), 0)));
    assert_eq!(plan.reads.get(&19), Some(&(Reg(9), 2)));
    let index = plan.indices[&18];
    assert_eq!(index, plan.indices[&19]);
    assert_eq!((index.identity, index.method), (9, 12));
    assert_eq!((index.shape.integers, index.shape.flags), (1, 2));
    let mut storage = ArrayStorage::default();
    let mut inputs = ContainerInputs::new();
    storage
        .install_selected_reads(1, &mut inputs, plan)
        .unwrap();
    assert!(storage.table_bounds.is_empty());
    assert!(
        storage
            .verify_index_method(12, &body[12], Some(&module), &ArrayReturns::default(), None)
            .is_err()
    );
    assert!(storage.check_selected_list_calls().is_err());

    // The first guard remains syntactically dominant after this insertion.
    // The call may mutate its condition through an argument slot. Even
    // without the backedge there must be no candidate on the first visit.
    let mut changed = verum_common::List::from_iter(body.iter().cloned());
    changed[21] = I::RetV;
    changed.insert(14, call(14, 9, 6));
    let flow = InstructionFlow::build(&module, &changed).unwrap();
    assert!(flow.proven_variant_tags(&changed).unwrap().contains_key(&16));
    assert!(inspect(&changed).reads.is_empty());

    for (pc, replacement) in [
        (
            5,
            I::Ref {
                dst: Reg(6),
                src: Reg(0),
            },
        ),
        (9, call(5, 9, 5)),
        (
            11,
            I::SetF {
                obj: Reg(5),
                field_idx: 0,
                value: Reg(1),
            },
        ),
        (
            11,
            I::SetF {
                obj: Reg(7),
                field_idx: 0,
                value: Reg(1),
            },
        ),
        (11, I::TryBegin { handler_offset: 6 }),
        (
            13,
            I::IsVar {
                dst: Reg(6),
                value: Reg(5),
                tag: 1,
            },
        ),
        (
            14,
            I::JmpNot {
                cond: Reg(6),
                offset: 8,
            },
        ),
        (
            15,
            I::GetVariantData {
                dst: Reg(10),
                variant: Reg(5),
                field: 1,
            },
        ),
        (
            17,
            I::Ref {
                dst: Reg(11),
                src: Reg(0),
            },
        ),
        (
            17,
            I::Mov {
                dst: Reg(11),
                src: Reg(7),
            },
        ),
        (20, call(14, 9, 7)),
    ] {
        let mut changed = body.clone();
        changed[pc] = replacement;
        assert!(
            inspect(&changed).reads.is_empty(),
            "PC {pc}: {:?}",
            changed[pc]
        );
    }
    for (pc, replacement) in [
        (0, call(2, 9, 0)),
        (2, call(8, 7, 2)),
        (17, call(14, 9, 2)),
        (20, call(14, 9, 3)),
        (
            20,
            I::RefMut {
                dst: Reg(14),
                src: Reg(2),
            },
        ),
        (
            20,
            I::Mov {
                dst: Reg(14),
                src: Reg(3),
            },
        ),
    ] {
        let mut changed = body.clone();
        changed[pc] = replacement;
        assert!(
            !inspect(&changed).reads.contains_key(&18),
            "PC {pc}: {:?}",
            changed[pc]
        );
    }
}

#[test]
fn private_index_method_must_initialize_every_returned_payload_and_preserve_fields() {
    use verum_vbc::{instruction::Instruction as I, types::TypeId};
    let module = VbcModule::new("integer_method".into());
    let shape = private_reads::Shape {
        owner: 82,
        fields: 2,
        integers: 1,
        flags: 2,
    };
    let body = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 1,
        },
        I::JmpIf {
            cond: Reg(1),
            offset: 7,
        },
        I::GetF {
            dst: Reg(2),
            obj: Reg(0),
            field_idx: 0,
        },
        I::CloneTyped {
            dst: Reg(3),
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(3),
        },
        I::MakeVariantTyped {
            dst: Reg(4),
            type_id: TypeId::MAYBE.0,
            tag: 1,
            field_count: 1,
        },
        I::SetVariantData {
            variant: Reg(4),
            field: 0,
            value: Reg(3),
        },
        I::Jmp { offset: 2 },
        I::MakeVariantTyped {
            dst: Reg(4),
            type_id: TypeId::MAYBE.0,
            tag: 0,
            field_count: 0,
        },
        I::Ret { value: Reg(4) },
    ];
    assert!(shape.produces_integer(&module, &body));
    assert!(
        !private_reads::Shape {
            integers: 0,
            ..shape
        }
        .produces_integer(&module, &body)
    );
    for (pc, replacement) in [
        (
            2,
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 1,
            },
        ),
        (
            3,
            I::CloneTyped {
                dst: Reg(3),
                src: Reg(0),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
        ),
        (
            4,
            I::SetF {
                obj: Reg(0),
                field_idx: 1,
                value: Reg(3),
            },
        ),
        (
            5,
            I::MakeVariantTyped {
                dst: Reg(4),
                type_id: TypeId::RESULT.0,
                tag: 1,
                field_count: 1,
            },
        ),
        (
            6,
            I::SetVariantData {
                variant: Reg(4),
                field: 0,
                value: Reg(0),
            },
        ),
        (6, I::Nop),
        (
            8,
            I::Mov {
                dst: Reg(4),
                src: Reg(1),
            },
        ),
    ] {
        let mut changed = body.clone();
        changed[pc] = replacement;
        assert!(
            !shape.produces_integer(&module, &changed),
            "PC {pc}: {:?}",
            changed[pc]
        );
    }
}

#[test]
fn repeated_list_caller_needs_complete_disjoint_reads_and_a_private_reused_slot() {
    use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
    use verum_vbc::{
        FunctionId, TypeId,
        instruction::{Instruction as I, RegRange, TextSubOpcode},
    };
    let module = VbcModule::new("caller".into());
    let proof = private_reads::Repeat {
        target: FunctionId(7),
        element: TypeId::FLOAT,
        length: 3,
    };
    let inspect = |body: &[I]| {
        let flow = InstructionFlow::build(&module, body).unwrap();
        flow.repeated_read_sites(body, |id, n| (((id, n) == (7, 1)).then_some(proof), false))
            .unwrap()
    };
    let format = |operands| I::TextExtended {
        sub_op: TextSubOpcode::FloatToText.to_byte(),
        operands,
    };
    let release = |element, length| I::DropTyped {
        src: Reg(3),
        type_ref: TypeRef::Array {
            element: verum_common::Heap::new(TypeRef::Concrete(element)),
            length,
        },
    };
    let call = |dst, arg| I::Call {
        dst: Reg(dst),
        func_id: 7,
        args: RegRange::new(Reg(arg), 1),
    };
    let body = [
        I::Ref {
            dst: Reg(2),
            src: Reg(0),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(2),
        },
        call(2, 4),
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::CallM {
            dst: Reg(7),
            receiver: Reg(5),
            method_id: 8,
            args: RegRange::new(Reg(0), 0),
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::GetE {
            dst: Reg(8),
            arr: Reg(3),
            idx: Reg(5),
        },
        format(vec![9, 8]),
        I::Concat {
            dst: Reg(10),
            a: Reg(9),
            b: Reg(1),
        },
        I::LoadI {
            dst: Reg(11),
            value: -1,
        },
        I::GetE {
            dst: Reg(8),
            arr: Reg(3),
            idx: Reg(11),
        },
        release(TypeId::FLOAT, 3),
        I::RetV,
    ];
    let plan = inspect(&body);
    assert_eq!(plan.repeated.get(&2), Some(&(Reg(2), proof)));
    assert_eq!(plan.checked_slots, Set::from_iter([(4, Reg(5))]));
    let mut storage = ArrayStorage::default();
    let mut inputs = ContainerInputs::new();
    storage
        .install_selected_reads(1, &mut inputs, plan)
        .unwrap();
    assert!(storage.copy_slots.contains(&(4, Reg(5))));
    assert_eq!(inputs.len(), 2);
    for pc in [6, 10] {
        assert_eq!(inputs[&pc], (Reg(3), Some(ArrayResultFact::List)));
    }
    assert!(
        storage.table_bounds.is_empty(),
        "negative index remains dynamically checked"
    );
    assert!(storage.check_selected_list_calls().is_err());
    assert!(
        storage
            .verify_list_call(2, &body[2], &ArrayReturns::default(), None, None)
            .is_err()
    );
    for (pc, op) in [
        (0, I::Nop),
        (2, call(2, 3)),
        (
            4,
            I::RefMut {
                dst: Reg(7),
                src: Reg(5),
            },
        ),
        (
            5,
            I::Mov {
                dst: Reg(5),
                src: Reg(0),
            },
        ),
        (7, format(vec![9, 3])),
        (7, format(vec![9, 8, 0])),
        (
            8,
            I::SetE {
                arr: Reg(3),
                idx: Reg(5),
                value: Reg(8),
            },
        ),
        (
            8,
            I::Mov {
                dst: Reg(10),
                src: Reg(2),
            },
        ),
        (
            8,
            I::Ref {
                dst: Reg(10),
                src: Reg(3),
            },
        ),
        (
            8,
            I::Concat {
                dst: Reg(10),
                a: Reg(3),
                b: Reg(1),
            },
        ),
        (8, I::TryBegin { handler_offset: 2 }),
        (
            8,
            I::JmpIf {
                cond: Reg(1),
                offset: 2,
            },
        ),
        (8, call(10, 3)),
        (
            9,
            I::Ref {
                dst: Reg(11),
                src: Reg(0),
            },
        ),
        (11, release(TypeId::INT, 3)),
        (11, release(TypeId::FLOAT, 2)),
        (12, I::Ret { value: Reg(3) }),
    ] {
        let mut changed = body.clone();
        changed[pc] = op;
        assert!(
            inspect(&changed).repeated.is_empty(),
            "pc {pc}: {:?}",
            changed[pc]
        );
    }
}
