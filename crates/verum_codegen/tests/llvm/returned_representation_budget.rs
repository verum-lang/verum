use super::*;

#[test]
fn shared_sum_reads_may_observe_the_entry_word_only_before_every_possible_write() {
    use verum_vbc::instruction::RegRange;
    let ast = verum_fast_parser::Parser::new(
        "type Choice is First(Int) | Empty;
         fn inspect(item: &checked Choice, flag: Bool) -> Int { 0 }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let inspect = module.find_function_by_name("inspect").unwrap();
    let calls = Map::from_iter([(inspect.0, List::new())]);
    let write = I::Call {
        dst: Reg(3),
        func_id: 99,
        args: RegRange::new(Reg(0), 0),
    };
    for read in [
        I::IsVar { dst: Reg(2), value: Reg(0), tag: 0 },
        I::GetVariantData { dst: Reg(2), variant: Reg(0), field: 0 },
        I::GetVariantDataRef { dst: Reg(2), variant: Reg(0), field: 0 },
    ] {
        // One branch may replace the caller's shared cell. Even a second
        // identical read can no longer be satisfied from the entry word.
        for (before, early) in [(I::Nop, true), (write.clone(), false)] {
            module.get_function_mut(inspect).unwrap().instructions = Some(vec![
                read.clone(),
                I::JmpIf { cond: Reg(1), offset: 2 },
                before,
                read.clone(),
                write.clone(),
                I::RetV,
            ]);
            for (first, second) in [(0, 0), (1, 0), (0, 1)] {
                let site = |instruction, input| ReferenceSite {
                    instruction,
                    kind: ReferenceSiteKind::ValueInput(input),
                    anchor: None,
                };
                let mut evidence = List::from_iter([site(0, first), site(3, second)]);
                if matches!(read, I::GetVariantDataRef { .. }) {
                    let partial = Map::from_iter([(inspect.0, evidence.clone())]);
                    assert!(!Analysis::new(&module, &calls, &partial).body(inspect).entry_reads[0]);
                    for instruction in [0, 3] {
                        evidence.push(ReferenceSite {
                            instruction,
                            kind: ReferenceSiteKind::SlotOutput(2),
                            anchor: None,
                        });
                    }
                }
                let sites = Map::from_iter([(inspect.0, evidence)]);
                let facts = Analysis::new(&module, &calls, &sites).body(inspect);
                assert!(facts.may_write);
                assert_eq!(facts.parameter_uses[0], 1);
                assert_eq!(
                    facts.entry_reads[0],
                    early && first == 0 && second == 0,
                    "{read:?} {first} {second}"
                );
            }
        }
    }
}

#[test]
fn scalar_read_preserves_the_outer_record_dependency_only_for_an_exact_operand_list() {
    use verum_vbc::intrinsics::registry::{CodegenStrategy, INTRINSIC_REGISTRY};
    let scalar = INTRINSIC_REGISTRY.lookup("TENSOR_GET_SCALAR").unwrap();
    let CodegenStrategy::TensorExtendedOpcode(source_op) = &scalar.strategy else {
        panic!("TENSOR_GET_SCALAR must lower to a tensor instruction");
    };
    assert_eq!(*source_op, TensorSubOpcode::GetElementFromArgs);
    let ast = verum_fast_parser::Parser::new("fn load(owner: Int, index: Int) -> Int { owner }")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("load").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for operation in [*source_op, TensorSubOpcode::GetScalar] {
        for (operands, valid) in [
            (vec![4, 3, 1], true),
            (vec![4, 3], false),
            (vec![4, 3, 1, 2], false),
            (vec![4, 0x80, 3, 1], false),
        ] {
            let f = module.functions.iter_mut().find(|f| f.id == id).unwrap();
            f.register_count = 5;
            f.instructions = Some(vec![
                I::GetF { dst: Reg(2), obj: Reg(0), field_idx: 0 },
                I::GetF { dst: Reg(3), obj: Reg(2), field_idx: 4 },
                I::TensorExtended { sub_op: operation.to_byte(), operands },
                I::Ret { value: Reg(4) },
            ]);
            let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
            if valid {
                assert_eq!(facts.parameter_uses.as_slice(), [1, 8], "{operation:?}");
                assert!(!facts.may_write);
            } else {
                assert!(facts.parameter_uses.is_empty(), "{operation:?}");
            }
        }
    }
}

#[test]
fn tensor_from_slice_observes_only_its_sequence_shape_and_dtype() {
    use verum_vbc::intrinsics::registry::{CodegenStrategy, INTRINSIC_REGISTRY};
    let ast = verum_fast_parser::Parser::new(
        "fn rebuild(owner: Int, values: Int, shape: Int, dtype: Int) -> Int { owner }",
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("rebuild").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for name in ["TENSOR_FROM_SLICE", "TENSOR_FROM_DATA"] {
        let entry = INTRINSIC_REGISTRY.lookup(name).unwrap();
        let CodegenStrategy::TensorExtendedOpcode(op) = &entry.strategy else {
            panic!("{name} must lower to a tensor instruction");
        };
        assert_eq!(*op, TensorSubOpcode::FromSliceArgs);
        for (operands, expected) in [
            (vec![6, 1, 2, 3], Some([1, 8, 8, 8])),
            (vec![0x81, 44, 1, 2, 3], Some([1, 8, 8, 8])),
            (vec![6, 0, 2, 3], Some([9, 0, 8, 8])),
            (vec![6, 1, 0, 3], Some([9, 8, 0, 8])),
            (vec![6, 1, 2, 0], Some([9, 8, 8, 0])),
            (vec![6, 1, 2], None),
            (vec![6, 1, 2, 3, 4], None),
            (vec![6, 0x80, 1, 2, 3], None),
            (vec![0x81, 45, 1, 2, 3], None),
        ] {
            let f = module.functions.iter_mut().find(|f| f.id == id).unwrap();
            f.register_count = 301;
            f.instructions = Some(vec![
                I::GetF { dst: Reg(4), obj: Reg(0), field_idx: 0 },
                I::TensorExtended { sub_op: op.to_byte(), operands },
                I::GetF { dst: Reg(5), obj: Reg(0), field_idx: 1 },
                I::Ret { value: Reg(5) },
            ]);
            let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
            if let Some(uses) = expected {
                assert_eq!(facts.parameter_uses.as_slice(), uses, "{name}");
                assert!(!facts.may_write);
            } else {
                assert!(facts.parameter_uses.is_empty(), "{name}");
            }
        }
    }
}

#[test]
fn iteration_forgets_both_destinations_but_keeps_unrelated_parameter_origins() {
    let ast = verum_fast_parser::Parser::new("fn step(owner: Int, range: Int) -> Int { owner }")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("step").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for (iter, value, flag, remains) in [(2, 3, 4, true), (0, 3, 4, false), (2, 0, 4, false), (2, 3, 0, false)] {
        let f = module.functions.iter_mut().find(|f| f.id == id).unwrap();
        f.register_count = 5;
        f.instructions = Some(vec![
            I::IterNew { dst: Reg(iter), iterable: Reg(1) },
            I::IterNext { dst: Reg(value), has_next: Reg(flag), iter: Reg(iter) },
            I::Ret { value: Reg(0) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
        assert_eq!(facts.parameter_uses.as_slice(), [if remains { 4 } else { 0 }, 8]);
        // The cursor mutation still invalidates heap projections.
        assert!(!matches!(facts.result, R::Parameter(0, _)));
        assert!(facts.may_write);
    }
}

#[test]
fn binary_text_reads_preserve_both_inputs_only_for_exact_operands_and_receipts() {
    use verum_vbc::module::ParamDescriptor;
    let mut module = VbcModule::new("binary_text".into());
    let mut f = FunctionDescriptor::new(module.intern_string("compare"));
    for _ in 0..2 {
        f.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::TEXT),
            ..Default::default()
        });
    }
    // r128 exercises the canonical two-byte encoding. r129 is outside the frame.
    f.register_count = 129;
    let id = module.add_function(f);
    let calls = Map::from_iter([(id.0, List::new())]);
    let site = |instruction, kind| ReferenceSite { instruction, kind, anchor: None };
    for op in [
        TextSubOpcode::HasPrefix, TextSubOpcode::HasSuffix, TextSubOpcode::Split,
        TextSubOpcode::Eq, TextSubOpcode::Cmp,
    ] {
        let operation = |operands| I::TextExtended { sub_op: op as u8, operands };
        let ret = I::Ret { value: Reg(128) };
        let f = module.get_function_mut(id).unwrap();
        f.return_type = match op {
            TextSubOpcode::Split => TypeRef::Instantiated {
                base: TypeId::LIST,
                args: vec![TypeRef::Concrete(TypeId::TEXT)],
            },
            TextSubOpcode::Cmp => TypeRef::Concrete(TypeId::INT),
            _ => TypeRef::Concrete(TypeId::BOOL),
        };
        f.instructions = Some(vec![operation(vec![0x80, 128, 1, 0]), ret.clone()]);
        for (first, second) in [(true, true), (true, false), (false, true), (false, false)] {
            let mut markers = List::new();
            if first { markers.push(site(0, ReferenceSiteKind::ValueInput(0))); }
            if second { markers.push(site(0, ReferenceSiteKind::ValueInput(1))); }
            let sites = Map::from_iter([(id.0, markers)]);
            let facts = Analysis::new(&module, &calls, &sites).body(id);
            assert_eq!(facts.parameter_uses.as_slice(),
                [if first { 1 } else { 8 }, if second { 1 } else { 8 }], "{op:?}");
            assert_eq!(facts.result, R::Value, "{op:?}");
            assert!(!facts.may_write, "{op:?}");
        }

        // A shared local may be loaded as an object only at the marked input.
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::Ref { dst: Reg(2), src: Reg(0) },
            I::Ref { dst: Reg(3), src: Reg(1) },
            operation(vec![0x80, 128, 2, 3]),
            ret.clone(),
        ]);
        for marked in [2, 3] {
            let sites = Map::from_iter([(id.0, List::from_iter([
                site(0, ReferenceSiteKind::SlotOutput(2)),
                site(1, ReferenceSiteKind::SlotOutput(3)),
                site(2, ReferenceSiteKind::ValueInput(marked)),
            ]))]);
            let facts = Analysis::new(&module, &calls, &sites).body(id);
            assert_eq!(facts.value_inputs.get(&2), Some(&Map::from_iter([(marked, false)])), "{op:?}");
        }

        for bad in [
            vec![0x80, 128, 0],              // missing second input
            vec![0x80, 128, 0, 1, 2],        // trailing input
            vec![0x80, 128, 0, 0x80, 1],     // overlong r1
            vec![0x80, 129, 0, 1],           // invalid destination
            vec![0x80, 128, 0x80, 129, 1],   // invalid first input
            vec![0x80, 128, 0, 0x80, 129],   // invalid second input
        ] {
            module.get_function_mut(id).unwrap().instructions =
                Some(vec![operation(bad.clone()), ret.clone()]);
            let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
            assert_eq!(facts.result, R::Unknown, "{op:?} {bad:?}");
            assert!(facts.parameter_uses.is_empty() && facts.value_inputs.is_empty() && facts.may_write);
        }
    }
}

#[test]
fn adopting_text_storage_preserves_the_independent_owner_and_tracks_the_buffer() {
    let source = "fn replace(owner: Int, buffer: Int, len: Int, cap: Int) -> Int { owner }";
    let ast = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("replace").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for (operands, valid) in [
        (vec![4, 1, 2, 3], true),
        (vec![4, 1, 2], false),
        (vec![4, 1, 2, 3, 0], false),
    ] {
        module.functions.iter_mut().find(|function| function.id == id).unwrap().instructions = Some(vec![
            I::TextExtended { sub_op: TextSubOpcode::AdoptOwned as u8, operands },
            I::Ret { value: Reg(0) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
        if valid {
            assert_eq!(facts.parameter_uses.as_slice(), [4, 4, 8, 8]);
            assert!(facts.may_write);
        } else {
            assert!(facts.parameter_uses.is_empty());
        }
    }
}

#[test]
fn unpack_reads_only_the_tuple_and_overwrites_only_its_destination_registers() {
    let ast = verum_fast_parser::Parser::new("fn choose(owner: Int, tuple: Int) -> Int { owner }")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("choose").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for (first, count, retained_owner) in [(2, 2, true), (0, 2, false), (0, 0, true)] {
        module.functions.iter_mut().find(|function| function.id == id).unwrap().instructions = Some(vec![
            I::Unpack { dst_start: Reg(first), tuple: Reg(1), count },
            I::Ret { value: Reg(0) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
        assert_eq!(facts.parameter_uses.as_slice(), [if retained_owner { 4 } else { 0 }, 8]);
        assert_eq!(matches!(facts.result, R::Parameter(0, _)), retained_owner);
        assert!(!facts.may_write);
    }
    module.functions.iter_mut().find(|function| function.id == id).unwrap().instructions = Some(vec![
        I::Unpack { dst_start: Reg(u16::MAX), tuple: Reg(1), count: 2 },
        I::Ret { value: Reg(0) },
    ]);
    assert!(Analysis::new(&module, &calls, &Map::new()).body(id).parameter_uses.is_empty());
}

#[test]
fn a_layout_annotation_invalidates_only_its_operand_as_a_record_handle() {
    let ast = verum_fast_parser::Parser::new(
        "type FlatCell is { first: Int, second: Int }; fn lookup(owner: Int, address: Int) -> Int { owner }"
    )
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("lookup").unwrap();
    let layout = module.types.iter().find(|ty| module.get_type_name(ty.id).as_deref() == Some("FlatCell")).unwrap().id.0;
    let calls = Map::from_iter([(id.0, List::new())]);
    let sites = Map::from_iter([(id.0, List::from_iter([ReferenceSite {
        instruction: 0, kind: ReferenceSiteKind::SlotOutput(2), anchor: None,
    }]))]);
    for (annotated, has_object_view) in [(1, true), (2, false)] {
        module.functions.iter_mut().find(|f| f.id == id).unwrap().instructions = Some(vec![
            I::RefLocal { dst: Reg(2), src: Reg(0) },
            I::Spec { reg: Reg(annotated), expected_type: layout },
            I::GetF { dst: Reg(3), obj: Reg(2), field_idx: 0 },
            I::Ret { value: Reg(3) },
        ]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.value_inputs.get(&2).is_some_and(|regs| regs.contains_key(&2)), has_object_view);
        assert_eq!(facts.parameter_uses[1], if annotated == 1 { 8 } else { 0 });
        assert!(!facts.may_write);
    }
}

#[test]
fn writing_a_flat_record_consumes_its_owner_and_preserves_a_separate_input() {
    let ast = verum_fast_parser::Parser::new(
        "type FlatCell is { first: Int, second: Int }; fn store(owner: Int, place: Int, boxed: FlatCell) -> Int { owner }"
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("store").unwrap();
    let decl = module.types.iter().find(|ty| module.get_type_name(ty.id).as_deref() == Some("FlatCell")).unwrap().id;
    let calls = Map::from_iter([(id.0, List::new())]);
    for (returned, uses) in [(0, [4, 2, 4]), (2, [0, 2, 4])] {
        module.functions.iter_mut().find(|f| f.id == id).unwrap().instructions = Some(vec![
            I::PtrWriteRecord { address: Reg(1), value: Reg(2), type_ref: TypeRef::Concrete(decl), unaligned: false },
            I::Ret { value: Reg(returned) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
        assert_eq!(facts.parameter_uses.as_slice(), uses);
        if returned == 2 { assert_eq!(facts.result, R::Value); }
        assert!(facts.may_write);
    }
}

#[test]
fn flat_reads_and_scalar_stores_observe_only_their_own_operands() {
    use verum_vbc::{encoding::ForeignScalarField, instruction::SystemSubOpcode, module::CType};
    let ast = verum_fast_parser::Parser::new(
        "type Row is { a: Int, b: Int, c: Int, d: Int }; fn inspect(owner: &mut Row, address: Int, value: Int) -> Int { owner.b }",
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("inspect").unwrap();
    let row = module
        .types
        .iter()
        .find(|t| module.get_type_name(t.id).as_deref() == Some("Row"))
        .unwrap()
        .id;
    let calls = Map::from_iter([(id.0, List::new())]);
    let mut observe = |ops: &[I]| {
        let fd = module.get_function_mut(id).unwrap();
        fd.register_count = 9;
        let mut body = vec![I::GetF {
            dst: Reg(3),
            obj: Reg(0),
            field_idx: 1,
        }];
        body.extend_from_slice(ops);
        body.push(I::Ret { value: Reg(3) });
        fd.instructions = Some(body);
        Analysis::new(&module, &calls, &Map::new()).body(id)
    };
    let read = |operands| I::MemExtended {
        sub_op: Mem::PtrRead.to_byte(),
        operands,
    };
    let field = ForeignScalarField {
        slot: 16,
        offset: 16,
        kind: CType::I64,
        is_char: false,
    };
    let store = |operands| I::FfiExtended {
        sub_op: SystemSubOpcode::StructFieldStore.to_byte(),
        operands,
    };
    let write_field = |value, address| store(field.encode(value, address));
    let flat = |width, owner: TypeId| {
        let mut ops = vec![4, 1, width];
        ops.extend_from_slice(&owner.0.to_le_bytes());
        read(ops)
    };
    let fact = observe(&[flat(32, row), write_field(Reg(2), Reg(1))]);
    assert_eq!(fact.parameter_uses.as_slice(), [1, 2, 4]);
    assert!(fact.may_write);
    for width in [1, 2, 4, 8] {
        let fact = observe(&[read(vec![4, 1, width])]);
        assert_eq!(fact.parameter_uses.as_slice(), [1, 2, 0]);
        assert!(!fact.may_write);
    }
    // A real use of the receiver's address or value must block the
    // object-only convention. Replacing another input kills its old origin.
    for (op, uses) in [
        (read(vec![4, 0, 8]), [1 | 2, 0, 0]),
        (write_field(Reg(2), Reg(0)), [1 | 2, 0, 4]),
        (write_field(Reg(0), Reg(1)), [1 | 4, 2, 0]),
    ] {
        assert_eq!(observe(&[op]).parameter_uses.as_slice(), uses);
    }
    assert_eq!(
        observe(&[read(vec![2, 1, 8]), write_field(Reg(2), Reg(1))])
            .parameter_uses
            .as_slice(),
        [1, 2, 0]
    );

    let encoded = field.encode(Reg(2), Reg(1));
    let mut trailing = encoded.clone();
    trailing.push(0);
    let mut unknown_kind = encoded.clone();
    *unknown_kind.last_mut().unwrap() = 0xff;
    for op in [
        read(vec![4, 1]),
        read(vec![4, 1, 0]),
        read(vec![4, 1, 8, 0]),
        read(vec![4, 1, 32]),
        read(vec![4, 1, 32, 0, 0, 0]),
        read(vec![4, 1, 32, 0, 0, 0, 0, 0]),
        read(vec![4, 0x80, 1, 8]),
        read(vec![9, 1, 8]),
        flat(15, row),
        flat(24, row),
        flat(32, TypeId(u32::MAX)),
        store(encoded[..encoded.len() - 1].to_vec()),
        store(trailing),
        store(unknown_kind),
        write_field(Reg(9), Reg(1)),
    ] {
        assert!(observe(&[op.clone()]).parameter_uses.is_empty(), "{op:?}");
    }
    for op in [
        I::MemExtended {
            sub_op: 0xff,
            operands: vec![4, 1, 8],
        },
        I::FfiExtended {
            sub_op: 0xff,
            operands: encoded,
        },
    ] {
        assert_ne!(
            observe(&[op.clone()]).parameter_uses.first(),
            Some(&1),
            "{op:?}"
        );
    }
}

#[test]
fn allocating_a_list_preserves_unrelated_parameters_and_checks_the_packed_extent() {
    let ast = verum_fast_parser::Parser::new("fn collect(owner: Int, capacity: Int) -> Int { owner }")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("collect").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for (operands, valid) in [(vec![3, 1], true), (vec![3], false), (vec![3, 1, 0], false)] {
        module.functions.iter_mut().find(|function| function.id == id).unwrap().instructions = Some(vec![
            I::NewList { dst: Reg(2), capacity_hint: 5 },
            I::MemExtended { sub_op: Mem::NewByteList.to_byte(), operands },
            I::Ret { value: Reg(0) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
        if valid {
            assert_eq!(facts.parameter_uses.as_slice(), [4, 8]);
            assert!(matches!(facts.result, R::Parameter(0, _)));
            assert!(!facts.may_write);
        } else {
            assert!(facts.parameter_uses.is_empty());
            assert_eq!(facts.result, R::Unknown);
        }
    }
}

#[test]
fn retaining_a_wrapper_reads_only_its_selected_object_and_updates_its_counter_place() {
    let ast = verum_fast_parser::Parser::new("fn retain(handle: Int, count: Int, other: Int) {}")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("retain").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for (marker, counter, expected) in [(0, 1, [1, 2, 0]), (1, 1, [8, 2, 0]), (0, 0, [3, 0, 0])] {
        module.functions.iter_mut().find(|f| f.id == id).unwrap().instructions = Some(vec![
            I::RetainCopy { dst: Reg(3), src: Reg(0), counter: Reg(counter), type_ref: TypeRef::Concrete(TypeId(700)) },
            I::RetV,
        ]);
        let sites = Map::from_iter([(id.0, List::from_iter([ReferenceSite {
            instruction: 0, kind: ReferenceSiteKind::ValueInput(marker), anchor: None,
        }]))]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.parameter_uses.as_slice(), expected);
        assert!(facts.may_write);
    }
}

#[test]
fn a_place_convention_requires_all_direct_calls_of_a_private_body() {
    use verum_llvm::{context::Context, module::Linkage, values::AsValueRef};
    let context = Context::create();
    let module = context.create_module("place_arguments");
    let signature = context.void_type().fn_type(&[], false);
    let target = module.add_function("target", signature, Some(Linkage::Internal));
    let caller = module.add_function("caller", signature, None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(caller, "entry"));
    let first = builder.build_call(target, &[], "").unwrap();
    let second = builder.build_call(target, &[], "").unwrap();
    builder.build_return(None).unwrap();
    let mut direct = Set::new();
    direct.insert(first.as_value_ref() as usize);
    assert!(!mixed_inputs::all_uses_are_calls(target, &direct));
    direct.insert(second.as_value_ref() as usize);
    assert!(mixed_inputs::all_uses_are_calls(target, &direct));
    target.set_linkage(Linkage::External);
    assert!(!mixed_inputs::all_uses_are_calls(target, &direct));
    target.set_linkage(Linkage::Internal);
    let address = target.as_global_value().as_pointer_value();
    module.add_global(address.get_type(), None, "published").set_initializer(&address);
    assert!(!mixed_inputs::all_uses_are_calls(target, &direct));
}

#[test]
fn a_shared_aggregate_dag_does_not_expand_exponentially() {
    let mut state = State::default();
    state.objects.insert(0, R::Slot);
    for level in 1..=16 {
        let mut fields = List::new();
        fields.push(R::Allocation(level - 1));
        fields.push(R::Allocation(level - 1));
        let mut variants = List::new();
        variants.push((1, fields));
        state.objects.insert(level, R::Sum(TypeId(600), variants));
    }
    assert_eq!(state.materialize(&R::Allocation(16), 0), R::Unknown);
    assert!(
        matches!(state.materialize(&R::Allocation(3), 0), R::Sum(..)),
        "the bounded positive remains analyzable"
    );
}

#[test]
fn parameter_substitution_has_one_budget_across_all_fields() {
    let mut leaf_fields = List::new();
    for _ in 0..32 {
        leaf_fields.push(R::Slot);
    }
    let mut leaf_variants = List::new();
    leaf_variants.push((1, leaf_fields));
    let argument = R::Sum(TypeId(600), leaf_variants);
    let mut fields = List::new();
    for _ in 0..32 {
        fields.push(R::Parameter(0, Some(TypeId(600))));
    }
    let mut variants = List::new();
    variants.push((1, fields));
    let result = R::Sum(TypeId(601), variants).substitute(&[argument], 0);
    assert_eq!(result, R::Unknown);
}

#[test]
fn mutation_invalidates_future_reads_but_not_the_already_read_word() {
    let mut state = State::default();
    state.put(Reg(0), R::Parameter(0, Some(TypeId(600))));
    state.guards.push((state.raw(Reg(0)), 1));
    let extracted = state.projection(Reg(0), 0);
    state.put(Reg(1), extracted.clone());
    state.invalidate_storage();
    assert_eq!(state.projection(Reg(0), 0), R::Unknown);
    assert_eq!(state.value(Reg(1)), extracted);
    assert_eq!(
        R::Slot.join(&R::Unknown),
        R::Unknown,
        "reachable unknown is not an unreachable exit"
    );
}

#[test]
fn a_returned_discriminant_only_narrows_the_live_tested_word() {
    let variants = [(0, List::new()), (1, List::from_elem(R::ObjectFieldSlot, 1))];
    let returned = R::Sum(TypeId(600), variants.into_iter().collect());
    let mut state = State::default();
    state.put(Reg(0), returned.clone());
    state.put(Reg(1), returned.clone());
    state.put(Reg(2), R::RegisterTest(Reg(0), 1));
    state.put(Reg(3), state.raw(Reg(2)));
    let mut taken = state.clone();
    taken.assume_variant_test(Reg(3));
    assert_eq!(taken.projection(Reg(0), 0), R::ObjectFieldSlot);
    assert_eq!(taken.projection(Reg(1), 0), R::Unknown);
    assert_eq!(state.projection(Reg(0), 0), R::Unknown);

    let mut overwritten = state.clone();
    overwritten.put(Reg(0), returned);
    overwritten.assume_variant_test(Reg(2));
    overwritten.assume_variant_test(Reg(3));
    assert_eq!(overwritten.projection(Reg(0), 0), R::Unknown);

    state.invalidate_storage();
    assert_eq!(state.raw(Reg(2)), R::Unknown);
    assert_eq!(R::RegisterTest(Reg(0), 1).substitute(&[], 0), R::Unknown);
}

#[test]
fn absent_or_adapted_payload_receipt_is_not_a_raw_word_proof() {
    let mut state = State::default();
    state.put(Reg(0), R::Parameter(0, Some(TypeId(600))));
    state.guards.push((state.raw(Reg(0)), 1));
    let mut sites: Map<usize, List<ReferenceSiteKind>> = Map::new();
    assert_eq!(
        payload_projection(&state, &sites, 3, Reg(1), Reg(0), 0),
        R::Unknown
    );
    for raw_word in [false, true] {
        let mut facts = List::new();
        facts.push(ReferenceSiteKind::PayloadOutput {
            register: 1,
            raw_word,
        });
        sites.insert(3, facts);
        let result = payload_projection(&state, &sites, 3, Reg(1), Reg(0), 0);
        assert_eq!(matches!(result, R::Projection(..)), raw_word);
    }
}

#[test]
fn payload_replacement_spends_one_budget_before_copying_multiple_variants() {
    let mut variants = List::new();
    for tag in 0..64 {
        variants.push((tag, List::from_elem(R::Unknown, 1)));
    }
    let object = R::Sum(TypeId(600), variants);
    let mut nested = List::new();
    nested.push((1, List::from_elem(R::Slot, 16)));
    assert_eq!(
        replace_payload(&object, 0, &R::Sum(TypeId(601), nested)),
        R::Unknown
    );
    assert!(matches!(replace_payload(&object, 0, &R::Slot), R::Sum(..)));
}

#[test]
fn reference_opcode_does_not_prove_a_native_passthrough() {
    let ast = verum_fast_parser::Parser::new("fn echo(x: Int) -> Int { x }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some("echo"))
        .unwrap()
        .id;
    let descriptor = module.functions.iter_mut().find(|f| f.id == id).unwrap();
    let mut instructions = List::new();
    instructions.push(I::RefObj {
        dst: Reg(1),
        src: Reg(0),
    });
    instructions.push(I::Ret { value: Reg(1) });
    descriptor.instructions = Some(instructions.into_iter().collect());
    let mut calls = Map::new();
    calls.insert(id.0, List::new());
    let mut sites = Map::new();
    let mut missing = Analysis::new(&module, &calls, &sites);
    assert_eq!(missing.body(id).result, R::Unknown);
    let mut outputs = List::new();
    outputs.push(ReferenceSite {
        instruction: 0,
        kind: ReferenceSiteKind::PassthroughOutput {
            register: 1,
            source: 0,
        },
        anchor: None,
    });
    sites.insert(id.0, outputs);
    let mut proven = Analysis::new(&module, &calls, &sites);
    assert!(matches!(proven.body(id).result, R::Parameter(0, _)));
}

#[test]
fn type_layout_and_an_unrelated_opaque_argument_preserve_the_object_receiver() {
    let ast = verum_fast_parser::Parser::new(r#"
        type Cell is { value: Int };
        fn inspect(input: &Cell) -> Int { input.value }
        fn separate(owner: &Cell, other: &Cell) -> Int {
            let width = Int.stride;
            inspect(other);
            owner.value + width
        }
        fn exposed(owner: &Cell) -> Int { inspect(owner); owner.value }
    "#).parse_module().unwrap();
    let module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let separate = module.find_function_by_name("separate").unwrap();
    let exposed = module.find_function_by_name("exposed").unwrap();
    let mut calls = Map::new();
    calls.insert(separate.0, List::new());
    calls.insert(exposed.0, List::new());
    let sites = Map::new();
    let mut analysis = Analysis::new(&module, &calls, &sites);
    let distinct = analysis.body(separate);
    assert_eq!(distinct.parameter_uses[0], 1);
    assert_ne!(distinct.parameter_uses[1] & 8, 0);
    assert!(distinct.may_write && distinct.call_inputs.is_empty());
    let shared = analysis.body(exposed);
    assert_ne!(shared.parameter_uses[0] & 8, 0);
    assert!(shared.call_inputs.is_empty());
}

#[test]
fn only_a_private_shared_spill_can_cross_other_argument_writes() {
    let shared = I::Ref { dst: Reg(2), src: Reg(1) };
    let mut body = [shared.clone(), I::Mov { dst: Reg(3), src: Reg(0) },
        I::Mov { dst: Reg(4), src: Reg(2) }, I::Nop];
    let receipt = Map::from_iter([(0, List::from_iter([ReferenceSiteKind::FreshSharedSpill(2)]))]);
    let targets = Set::new();
    let arguments = [Some(Reg(3)), Some(Reg(4))];
    let find = |body: &[I], targets, sites, args: [Option<Reg>; 2]| {
        private_spill_argument(body, 3, targets, sites, args.into_iter())
    };
    assert_eq!(find(&body, &targets, &receipt, arguments), Some(1));
    let mut wide = List::from_iter([shared.clone()]);
    wide.extend((8..90).map(|reg| I::Mov { dst: Reg(reg), src: Reg(2) }));
    let many = (100..190).map(|reg| Some(Reg(reg))).chain([Some(Reg(89))]);
    assert_eq!(private_spill_argument(&wide, wide.len(), &targets, &receipt, many), Some(90));
    assert_eq!(find(&body, &targets, &receipt, [None, Some(Reg(4))]), None);
    let incoming = Set::from_iter([2]);
    assert_eq!(find(&body, &incoming, &receipt, arguments), None);
    let old_cell = Map::from_iter([(0, List::from_iter([ReferenceSiteKind::SlotOutput(2)]))]);
    assert_eq!(find(&body, &targets, &old_cell, arguments), None);
    body[1] = I::Mov { dst: Reg(3), src: Reg(2) };
    assert_eq!(find(&body, &targets, &receipt, arguments), None);
    body[1] = I::DerefMut { ref_reg: Reg(0), value: Reg(2) };
    assert_eq!(find(&body, &targets, &receipt, arguments), None);
    body[1] = I::Nop;
    body[0] = I::RefLocal { dst: Reg(2), src: Reg(1) };
    assert_eq!(find(&body, &targets, &receipt, arguments), None);
}

#[test]
fn only_a_single_call_can_supply_a_precise_recovery_edge() {
    let call = I::Call {
        dst: Reg(1), func_id: 2,
        args: verum_vbc::instruction::RegRange { start: Reg(0), count: 1 },
    };
    let movement = I::Mov { dst: Reg(0), src: Reg(1) };
    let mut body = vec![I::TryBegin { handler_offset: 5 }, I::Nop, call.clone(), movement.clone(),
        I::TryEnd, I::RetV];
    let mut targets = Set::new();
    assert_eq!(single_protected_call(&body, 0, 5, &targets), Some(2));
    targets.insert(3);
    assert_eq!(single_protected_call(&body, 0, 5, &targets), None);
    targets.clear();
    body[1] = movement;
    assert_eq!(single_protected_call(&body, 0, 5, &targets), Some(2));
    body[1] = I::Nop;
    body[3] = call;
    assert_eq!(single_protected_call(&body, 0, 5, &targets), None);
    body[3] = I::DerefMut { ref_reg: Reg(0), value: Reg(1) };
    assert_eq!(single_protected_call(&body, 0, 5, &targets), None);
    assert_eq!(single_protected_call(&body, 0, 2, &targets), None);
}

#[test]
fn a_scalar_read_requires_the_shared_load_on_every_incoming_path() {
    use verum_vbc::instruction::CbgrSubOpcode;
    let ast = verum_fast_parser::Parser::new("fn probe(xs: Int, index: Int) -> Int { index }")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("probe").unwrap();
    let mut calls = Map::new();
    calls.insert(id.0, List::new());
    for (access, selected, alternative, expected) in [
        (1, 2, I::Nop, true),
        (1, 3, I::Nop, false),
        (2, 2, I::Nop, false),
        (1, 2, I::LoadI { dst: Reg(3), value: 17 }, false),
        (1, 2, I::DerefMut { ref_reg: Reg(0), value: Reg(1) }, false),
    ] {
        module.functions.iter_mut().find(|f| f.id == id).unwrap().instructions = Some(vec![
            I::CbgrExtended { sub_op: CbgrSubOpcode::RefListElement.to_byte(), operands: vec![2, 0, 1, access] },
            I::Mov { dst: Reg(3), src: Reg(2) },
            I::JmpIf { cond: Reg(1), offset: 2 },
            alternative,
            I::MemExtended { sub_op: Mem::DerefScalarRef.to_byte(), operands: vec![4, 3, TypeId::U8.0 as u8] },
            I::Ret { value: Reg(4) },
        ]);
        let mut sites = Map::new();
        sites.insert(id.0, List::from_iter([ReferenceSite {
            instruction: 0, kind: ReferenceSiteKind::LoadedElement(selected), anchor: None,
        }]));
        assert_eq!(Analysis::new(&module, &calls, &sites).body(id).preloaded_scalars.get(&4), expected.then_some(&3));
    }
}

#[test]
fn formatting_tuple_and_packed_array_operations_observe_their_actual_inputs() {
    let ast = verum_fast_parser::Parser::new(
        "type Cell is { value: Int }; fn probe(input: &mut Cell, count: Int, fill: Byte) -> Int { input.value }"
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("probe").unwrap();
    let mut calls = Map::new();
    calls.insert(id.0, List::new());
    let sites = Map::new();
    let memory = |operation: Mem, operands| I::MemExtended { sub_op: operation.to_byte(), operands };
    let pack = |start| I::Pack { dst: Reg(4), src_start: Reg(start), count: 2 };
    for (operation, sees_receiver) in [
        (I::ToString { dst: Reg(3), src: Reg(1) }, false),
        (I::ToString { dst: Reg(3), src: Reg(0) }, true),
        (I::ToString { dst: Reg(1), src: Reg(1) }, false),
        (memory(Mem::NewByteArray, vec![3, 1, 2]), false),
        (memory(Mem::NewTypedArray, vec![3, 1, 4, 2]), false),
        (memory(Mem::ByteArrayStore, vec![3, 1, 2]), false),
        (memory(Mem::TypedArrayStore, vec![3, 1, 2, 4]), false),
        (memory(Mem::TypedArrayLoad, vec![3, 1, 2, 4]), false),
        (memory(Mem::ByteArrayElementAddr, vec![3, 1, 2]), false),
        (pack(1), false), (pack(0), true),
        (memory(Mem::NewByteArray, vec![3, 1, 0]), true),
        (memory(Mem::TypedArrayStore, vec![0, 1, 2, 4]), true),
        (memory(Mem::TypedArrayLoad, vec![3, 0, 2, 4]), true),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            operation.clone(),
            I::GetF { dst: Reg(5), obj: Reg(0), field_idx: 0 },
            I::Ret { value: Reg(5) },
        ]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.parameter_uses[0], if sees_receiver { 1 | 8 } else { 1 }, "{operation:?}");
    }
}

#[test]
fn exceptional_cleanup_observes_every_possible_occupant_of_its_drop_slot() {
    let ast = verum_fast_parser::Parser::new(
        "type Cell is { value: Int }; fn probe(input: &mut Cell, payload: Text, branch: Bool) -> Int { input.value }"
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("probe").unwrap();
    let mut calls = Map::new();
    calls.insert(id.0, List::new());
    let sites = Map::new();
    for (source, exceptional_owner) in [(Reg(1), false), (Reg(0), true)] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::TryBegin { handler_offset: 7 },
            I::Mov { dst: Reg(4), src: Reg(1) },
            I::JmpNot { cond: Reg(2), offset: 2 },
            I::Mov { dst: Reg(4), src: source },
            I::GetF { dst: Reg(5), obj: Reg(0), field_idx: 0 },
            I::TryEnd,
            I::Ret { value: Reg(5) },
            I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::TEXT) },
            I::RethrowException,
        ]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.parameter_uses[0], if exceptional_owner { 1 | 4 } else { 1 });
        assert_eq!(facts.parameter_uses[1], 4);
    }
}

#[test]
fn raw_place_requires_the_selected_local_borrow_and_conversion() {
    use verum_vbc::instruction::CbgrSubOpcode;

    let ast = verum_fast_parser::Parser::new("fn check(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("check").unwrap();
    let mut calls = Map::new();
    calls.insert(id.0, List::new());

    for (producer, place) in [
        (I::RefLocal { dst: Reg(1), src: Reg(0) }, R::MutableLocalSlot),
        (I::Ref { dst: Reg(1), src: Reg(0) }, R::SharedLocalSlot),
        (I::MemExtended { sub_op: Mem::DerefValue as u8, operands: vec![1, 0] }, R::Unknown),
    ] {
        module.functions.iter_mut().find(|f| f.id == id).unwrap().instructions = Some(vec![
            producer,
            I::Mov { dst: Reg(2), src: Reg(1) },
            I::CbgrExtended { sub_op: CbgrSubOpcode::ToRawPtr.to_byte(), operands: vec![3, 2] },
            I::GetF { dst: Reg(4), obj: Reg(3), field_idx: 0 },
            I::SetF { obj: Reg(3), field_idx: 0, value: Reg(4) },
            I::Ret { value: Reg(3) },
        ]);
        for slot_register in [0, 1] {
            for cast_source in [1, 2] {
                let mut sites = Map::new();
                let mut receipts = List::new();
                receipts.push(ReferenceSite {
                    instruction: 0,
                    kind: ReferenceSiteKind::SlotOutput(slot_register),
                    anchor: None,
                });
                receipts.push(ReferenceSite {
                    instruction: 2,
                    kind: ReferenceSiteKind::PassthroughOutput { register: 3, source: cast_source },
                    anchor: None,
                });
                sites.insert(id.0, receipts);
                let facts = Analysis::new(&module, &calls, &sites).body(id);
                let expected = if slot_register == 1 && cast_source == 2 { &place } else { &R::Unknown };
                assert_eq!(&facts.result, expected);
                let field_view = |pc| facts.value_inputs.get(&pc).and_then(|regs| regs.get(&3)).copied();
                assert_eq!(field_view(3), (*expected != R::Unknown).then_some(false));
                assert_eq!(field_view(4), (*expected == R::MutableLocalSlot).then_some(false));
            }
        }
    }
    assert_eq!(R::MutableLocalSlot.join(&R::Slot), R::Slot);
    assert_eq!(R::MutableLocalSlot.join(&R::SharedLocalSlot), R::Unknown);
    for local in [R::MutableLocalSlot, R::SharedLocalSlot] {
        assert_eq!(local.substitute(&[], 0), R::Unknown);
        assert_eq!(R::Parameter(0, None).substitute(std::slice::from_ref(&local), 0), local);
    }
}

#[test]
fn an_attenuated_variant_payload_cell_only_supplies_its_proven_field_access() {
    use verum_vbc::{instruction::CbgrSubOpcode, value::Capabilities};

    let ast = verum_fast_parser::Parser::new("fn check(value: Int) -> Int { value }")
        .parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("check").unwrap();
    let mut calls = Map::new();
    calls.insert(id.0, List::new());
    for (mask, expected) in [
        (Capabilities::READ_ONLY.0, R::ReadOnlyFieldSlot),
        (Capabilities::MUT_EXCLUSIVE.0, R::ObjectFieldSlot),
        (0, R::Unknown),
    ] {
        let mut attenuation = vec![2, 1];
        attenuation.extend_from_slice(&mask.to_le_bytes());
        module.functions.iter_mut().find(|f| f.id == id).unwrap().instructions = Some(vec![
            I::GetVariantDataRef { dst: Reg(1), variant: Reg(0), field: 0 },
            I::CbgrExtended { sub_op: CbgrSubOpcode::CapAttenuate.to_byte(), operands: attenuation },
            I::CbgrExtended { sub_op: CbgrSubOpcode::ToRawPtr.to_byte(), operands: vec![3, 2] },
            I::GetF { dst: Reg(4), obj: Reg(3), field_idx: 0 },
            I::SetF { obj: Reg(3), field_idx: 0, value: Reg(4) },
            I::Ret { value: Reg(3) },
        ]);
        for source in [0, 1] {
            let mut sites = Map::new();
            sites.insert(id.0, [
                ReferenceSiteKind::SlotOutput(1),
                ReferenceSiteKind::PassthroughOutput { register: 2, source },
                ReferenceSiteKind::PassthroughOutput { register: 3, source: 2 },
            ].into_iter().enumerate().map(|(instruction, kind)|
                ReferenceSite { instruction, kind, anchor: None }
            ).collect());
            let facts = Analysis::new(&module, &calls, &sites).body(id);
            let actual = if source == 1 { &expected } else { &R::Unknown };
            assert_eq!(&facts.result, actual);
            let field_view = |pc| facts.value_inputs.get(&pc).and_then(|regs| regs.get(&3)).copied();
            assert_eq!(field_view(3), (*actual != R::Unknown).then_some(false));
            assert_eq!(field_view(4), (*actual == R::ObjectFieldSlot).then_some(false));
        }
    }
}

#[test]
fn sparse_sidecars_are_bounded_even_after_register_facts_are_lost() {
    let mut cells = State::default();
    let mut origins = State::default();
    for reg in 0..256 {
        cells.cells.insert(reg, false);
        origins.parameter_origins.entry(reg).or_default().insert(0);
    }
    assert!(cells.bounded());
    assert!(origins.bounded());
    cells.cells.insert(256, false);
    origins.parameter_origins.entry(256).or_default().insert(0);
    assert!(!cells.bounded());
    assert!(!origins.bounded());
}

#[test]
fn a_flat_projection_requires_the_selected_annotation_and_an_in_bounds_word() {
    let ast = verum_fast_parser::Parser::new(
        "type Reading is { first: Int, last: Int }; fn observe(address: Int) -> Int { address }",
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("observe").unwrap();
    let owner = module.types.iter().find(|ty| module.get_type_name(ty.id).as_deref() == Some("Reading")).unwrap().id.0;
    let calls = Map::from_iter([(id.0, List::new())]);
    for (register, declaration, fields, access, field, expected) in [
        (0, owner, 2, 1, 0, true), (0, owner, 2, 1, 1, true),
        (1, owner, 2, 1, 1, false), (0, owner + 1, 2, 1, 1, false),
        (0, owner, 1, 1, 0, false), (0, owner, 2, 1, 2, false),
        (0, owner, 2, 0, 0, false),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::Spec { reg: Reg(0), expected_type: owner },
            I::CbgrExtended {
                sub_op: verum_vbc::instruction::CbgrSubOpcode::CapAttenuate.to_byte(),
                operands: vec![1, 0, access, 0],
            },
            I::GetF { dst: Reg(2), obj: Reg(1), field_idx: field },
            I::Ret { value: Reg(2) },
        ]);
        let sites = Map::from_iter([(id.0, List::from_iter([
            ReferenceSite { instruction: 0, kind: ReferenceSiteKind::InlineRecordOutput { register, declaration, fields }, anchor: None },
            ReferenceSite { instruction: 1, kind: ReferenceSiteKind::PassthroughOutput { register: 1, source: 0 }, anchor: None },
            ReferenceSite { instruction: 2, kind: ReferenceSiteKind::BoxedWordField { base: 1, field }, anchor: None },
        ]))]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.headerless_fields.get(&2).copied(), expected.then_some((1, field)));
        assert!(facts.value_inputs.is_empty(), "a layout does not authorize loading a pointer cell");
    }
}

#[test]
fn a_returned_layout_must_agree_on_every_incoming_path() {
    let ast = verum_fast_parser::Parser::new(
        "type Reading is { first: Int, last: Int }; fn choose(address: Int, other: Int) -> Int { address }",
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("choose").unwrap();
    let owner = module.types.iter().find(|ty| module.get_type_name(ty.id).as_deref() == Some("Reading")).unwrap().id.0;
    let calls = Map::from_iter([(id.0, List::new())]);
    let sites = Map::from_iter([(id.0, List::from_iter([
        ReferenceSite {
            instruction: 0, kind: ReferenceSiteKind::InlineRecordOutput { register: 0, declaration: owner, fields: 2 }, anchor: None,
        },
        ReferenceSite { instruction: 4, kind: ReferenceSiteKind::BoxedWordField { base: 2, field: 1 }, anchor: None },
    ]))]);
    for (alternative, eligible) in [
        (I::Nop, true),
        (I::Mov { dst: Reg(2), src: Reg(1) }, false),
        (I::DerefMut { ref_reg: Reg(0), value: Reg(1) }, false),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::Spec { reg: Reg(0), expected_type: owner },
            I::Mov { dst: Reg(2), src: Reg(0) },
            I::JmpIf { cond: Reg(1), offset: 2 },
            alternative,
            I::GetF { dst: Reg(3), obj: Reg(2), field_idx: 1 },
            I::Ret { value: Reg(2) },
        ]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.headerless_fields.contains_key(&4), eligible);
        assert_eq!(matches!(facts.result, R::InlineRecord { .. }), eligible);
    }
}

#[test]
fn mixed_input_proof_excludes_only_closed_unused_call_chains() {
    use verum_llvm::{context::Context, module::Linkage, values::AsValueRef};
    let context = Context::create();
    let module = context.create_module("call_reachability");
    let sig = context.void_type().fn_type(&[], false);
    let root = module.add_function("root", sig, Some(Linkage::Internal));
    let bridge = module.add_function("bridge", sig, Some(Linkage::Private));
    let live = module.add_function("live", sig, None);
    let target = module.add_function("target", sig, Some(Linkage::Internal));
    let builder = context.create_builder();
    let edge = |caller, callee| {
        builder.position_at_end(context.append_basic_block(caller, "entry"));
        let site = builder.build_call(callee, &[], "").unwrap();
        builder.build_return(None).unwrap();
        site
    };
    let through = edge(bridge, target);
    let direct = edge(live, target);
    let outer = edge(root, bridge);
    let all = || mixed_inputs::unreachable_calls([through, direct, outer].into_iter());
    let dead = all();
    assert_eq!(dead.len(), 2);
    assert!(dead.contains(&(outer.as_value_ref() as usize)));
    assert!(dead.contains(&(through.as_value_ref() as usize)));
    assert!(!dead.contains(&(direct.as_value_ref() as usize)));
    // If a call is missing from the sealed receipts, its target stays live.
    assert!(mixed_inputs::unreachable_calls([through, direct].into_iter()).is_empty());
    root.set_linkage(Linkage::External);
    assert!(all().is_empty());
    root.set_linkage(Linkage::Internal);
    let address = root.as_global_value().as_pointer_value();
    module.add_global(address.get_type(), None, "export").set_initializer(&address);
    assert!(all().is_empty());

    // A cycle cannot serve as a root of non-reachability.
    let a = module.add_function("a", sig, Some(Linkage::Private));
    let b = module.add_function("b", sig, Some(Linkage::Internal));
    let cycle = [edge(a, b), edge(b, a)];
    assert!(mixed_inputs::unreachable_calls(cycle.into_iter()).is_empty());
}

#[test]
fn a_loaded_field_can_supply_its_retained_address_only_with_write_permission() {
    use verum_vbc::{instruction::CbgrSubOpcode, value::Capabilities};

    let ast = verum_fast_parser::Parser::new("fn check(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("check").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let sites = Map::from_iter([(
        id.0,
        List::from_iter([
            ReferenceSite {
                instruction: 0,
                kind: ReferenceSiteKind::FieldOutput {
                    register: 1,
                    base: 0,
                    slot: false,
                },
                anchor: None,
            },
            ReferenceSite {
                instruction: 1,
                kind: ReferenceSiteKind::PassthroughOutput {
                    register: 2,
                    source: 1,
                },
                anchor: None,
            },
        ]),
    )]);
    for (mask, expected) in [
        (Capabilities::MUT_EXCLUSIVE.0, R::LoadedField),
        (Capabilities::READ_ONLY.0, R::Unknown),
        (0, R::Unknown),
    ] {
        let mut operands = vec![2, 1];
        operands.extend_from_slice(&mask.to_le_bytes());
        module
            .functions
            .iter_mut()
            .find(|f| f.id == id)
            .unwrap()
            .instructions = Some(vec![
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::RefField.to_byte(),
                operands: vec![1, 0, 0],
            },
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::CapAttenuate.to_byte(),
                operands,
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::Ret { value: Reg(3) },
        ]);
        let result = Analysis::new(&module, &calls, &sites).body(id).result;
        assert_eq!(result, expected);
        assert!(!result.permits_object_view());
        assert_eq!(result.substitute(&[], 0), R::Unknown);
    }
}

#[test]
fn shared_object_reads_must_precede_effects_on_every_edge() {
    use verum_vbc::instruction::RegRange;
    let ast = verum_fast_parser::Parser::new(
        "fn access(items: &List<Int>, index: Int) -> Int { items[index] }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("access").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let sites = Map::from_iter([(
        id.0,
        List::from_iter([ReferenceSite {
            instruction: 4,
            kind: ReferenceSiteKind::ValueInput(2),
            anchor: None,
        }]),
    )]);
    let effect = I::Call {
        dst: Reg(5),
        func_id: 99,
        args: RegRange::new(Reg(0), 0),
    };
    for (before, latch, early) in [
        (I::Nop, I::Nop, true),
        (effect.clone(), I::Nop, false),
        (
            I::Nop,
            I::JmpIf {
                cond: Reg(1),
                offset: -3,
            },
            false,
        ),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::Mov {
                dst: Reg(2),
                src: Reg(0),
            },
            I::JmpIf {
                cond: Reg(1),
                offset: 2,
            },
            before,
            I::GetF {
                dst: Reg(3),
                obj: Reg(2),
                field_idx: 0,
            },
            I::GetE {
                dst: Reg(4),
                arr: Reg(2),
                idx: Reg(1),
            },
            effect.clone(),
            latch,
            I::Ret { value: Reg(4) },
        ]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.parameter_uses[0], 1);
        assert!(facts.may_write);
        assert_eq!(facts.entry_reads[0], early);
        let unmarked = Analysis::new(&module, &calls, &Map::new()).body(id);
        assert_ne!(unmarked.parameter_uses[0], 1);
        assert!(!unmarked.entry_reads[0]);
    }
}

#[test]
fn a_terminal_arm_needs_a_chain_of_selected_nonreturning_bodies() {
    use verum_llvm::context::Context;
    use verum_vbc::instruction::RegRange;
    let ast = verum_fast_parser::Parser::new(
        "fn stop() -> Never { panic(\"stop\") } fn relay() -> Never { stop() }
         fn choose(flag: Bool, x: Int) -> Int { if flag { stop() } else { x } }
         fn read(items: &List<Int>) -> Int { items[0] }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let stop = module.find_function_by_name("stop").unwrap();
    let relay = module.find_function_by_name("relay").unwrap();
    let choose = module.find_function_by_name("choose").unwrap();
    let call = |id: FunctionId, dst| I::Call {
        dst: Reg(dst),
        func_id: id.0,
        args: RegRange::new(Reg(0), 0),
    };
    module.get_function_mut(relay).unwrap().instructions =
        Some(vec![call(stop, 0), I::Ret { value: Reg(0) }]);
    module.get_function_mut(choose).unwrap().instructions = Some(vec![
        I::JmpIf {
            cond: Reg(0),
            offset: 2,
        },
        I::Ret { value: Reg(1) },
        call(relay, 2),
        I::Ret { value: Reg(2) },
    ]);
    let context = Context::create();
    let native = context.create_module("terminal_arm");
    let signature = context.i8_type().fn_type(&[], false);
    let caller = native.add_function("caller", signature, None);
    let bridge = native.add_function("bridge", signature, None);
    let leaf = native.add_function("leaf", signature, None);
    let builder = context.create_builder();
    let receipt = |f, target, instruction, destination| {
        builder.position_at_end(context.append_basic_block(f, "entry"));
        let call = builder.build_call(target, &[], "result").unwrap();
        builder.build_unreachable().unwrap();
        NativeCallReceipt {
            instruction,
            destination,
            call,
            arguments: List::new(),
            result: None,
            result_view: ResultView::Opaque,
        }
    };
    let first = receipt(caller, bridge, 2, 2);
    let second = receipt(bridge, leaf, 0, 0);
    for (terminal, selected, duplicate, preserved) in [
        (I::Panic { message_id: 0 }, true, false, true),
        (I::Panic { message_id: 0 }, false, false, false),
        (I::Panic { message_id: 0 }, true, true, false),
        (I::RetV, true, false, false),
        (I::Nop, true, false, false),
    ] {
        module.get_function_mut(stop).unwrap().instructions = Some(vec![terminal]);
        let mut edge = List::new();
        if selected {
            edge.push((stop.0, second.clone()));
        }
        if duplicate {
            edge.push((stop.0, second.clone()));
        }
        let calls = Map::from_iter([
            (choose.0, List::from_iter([(relay.0, first.clone())])),
            (relay.0, edge),
            (stop.0, List::new()),
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(choose);
        assert_eq!(matches!(facts.result, R::Parameter(1, _)), preserved);
    }

    // The panic still reaches a protected handler. A read-only callee
    // cannot undo an earlier possible mutation on the exceptional edge.
    module.get_function_mut(stop).unwrap().instructions = Some(vec![I::Panic { message_id: 0 }]);
    let read = module.find_function_by_name("read").unwrap();
    let reader = native.add_function("reader", signature, None);
    let calls = Map::from_iter([
        (
            read.0,
            List::from_iter([(relay.0, receipt(reader, bridge, 2, 2))]),
        ),
        (relay.0, List::from_iter([(stop.0, second)])),
        (stop.0, List::new()),
    ]);
    for (before, early) in [(I::Nop, true), (call(FunctionId(99), 3), false)] {
        module.get_function_mut(read).unwrap().instructions = Some(vec![
            before,
            I::TryBegin { handler_offset: 4 },
            call(relay, 2),
            I::TryEnd,
            I::Ret { value: Reg(2) },
            I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(3) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(read);
        assert_eq!(facts.parameter_uses[0], 1);
        assert_eq!(facts.entry_reads[0], early);
    }
}

#[test]
fn tuple_field_reads_require_the_exact_slot_and_a_live_address_on_all_edges() {
    use verum_vbc::instruction::CbgrSubOpcode;
    let ast = verum_fast_parser::Parser::new("fn probe(input: Int, take: Bool) -> Int { input }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("probe").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let address = |tuple, source, index| ReferenceSiteKind::PackedFieldCell {
        tuple,
        source,
        index,
    };
    let expected = address(5, 4, 1);
    let replaced = I::LoadI {
        dst: Reg(4),
        value: 19,
    };
    for (receipt, branch, extracted, read, proven) in [
        (Some(expected), I::Nop, 2, 6, true),
        (None, I::Nop, 2, 6, false),
        (Some(address(5, 4, 0)), I::Nop, 2, 6, false),
        (Some(address(5, 3, 1)), I::Nop, 2, 6, false),
        (Some(address(6, 4, 1)), I::Nop, 2, 6, false),
        (Some(expected), replaced, 2, 6, false),
        (Some(expected), I::Nop, 3, 6, false),
        (Some(expected), I::Nop, 2, 5, false),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::RefField.to_byte(),
                operands: vec![3, 0, 1],
            },
            I::Mov {
                dst: Reg(4),
                src: Reg(3),
            },
            I::JmpIf {
                cond: Reg(1),
                offset: 2,
            },
            branch,
            I::Pack {
                dst: Reg(5),
                src_start: Reg(3),
                count: 2,
            },
            // The first destination overwrites the tuple register.
            I::Unpack {
                dst_start: Reg(5),
                tuple: Reg(5),
                count: extracted,
            },
            I::Deref {
                dst: Reg(8),
                ref_reg: Reg(read),
            },
            I::Ret { value: Reg(8) },
        ]);
        let at = |instruction, kind| ReferenceSite {
            instruction,
            kind,
            anchor: None,
        };
        let mut receipts = List::from_iter([
            at(
                0,
                ReferenceSiteKind::FieldOutput {
                    register: 3,
                    base: 0,
                    slot: false,
                },
            ),
            at(6, ReferenceSiteKind::ValueInput(read)),
        ]);
        if let Some(marker) = receipt {
            receipts.push(at(4, marker));
        }
        let sites = Map::from_iter([(id.0, receipts)]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(
            facts
                .value_inputs
                .get(&6)
                .is_some_and(|regs| regs.contains_key(&read)),
            proven
        );
    }
}

#[test]
fn retiring_an_input_sum_only_preserves_a_separate_repacked_reference() {
    let owner = TypeId(600);
    let received = R::Sum(
        owner,
        List::from_iter([(
            1,
            List::from_elem(R::PackedFields { count: 2, cells: 2 }, 1),
        )]),
    );
    let rewrapped = R::Sum(
        owner,
        List::from_iter([(1, List::from_elem(R::PackedField, 1))]),
    );
    let mut state = State::default();
    state.put(Reg(1), received.clone());
    state.put(Reg(2), rewrapped.clone());
    state.sums.insert(1, SumOrigin::Received);
    state.sums.insert(2, SumOrigin::Fresh);
    let mut success = state.clone();
    success.retire_tuple_sum(Reg(1), owner);
    assert_eq!(success.projection(Reg(2), 0), R::PackedField);
    assert_eq!(success.value(Reg(1)), R::Unknown);

    let mut other = state.clone();
    other.sums.remove(&2);
    let mut joined = state.join(&other);
    joined.retire_tuple_sum(Reg(1), owner);
    assert_eq!(joined.projection(Reg(2), 0), R::Unknown);
    let mut rebound = state.clone();
    rebound.put(Reg(1), received);
    rebound.retire_tuple_sum(Reg(1), owner);
    assert_eq!(rebound.projection(Reg(2), 0), R::Unknown);
    let mut wrong_owner = state.clone();
    wrong_owner.retire_tuple_sum(Reg(1), TypeId(601));
    assert_eq!(wrong_owner.projection(Reg(2), 0), R::Unknown);
    state.invalidate_storage();
    assert_eq!(state.projection(Reg(2), 0), R::Unknown);
    assert!(state.sums.is_empty());
}

#[test]
fn nested_pattern_retests_only_thread_the_same_unchanged_condition() {
    let ast = verum_fast_parser::Parser::new("fn choose(input: Int, take: Bool) -> Int { input }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("choose").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let at = |instruction, kind| ReferenceSite {
        instruction,
        kind,
        anchor: None,
    };
    let sites = Map::from_iter([(
        id.0,
        List::from_iter([
            at(1, ReferenceSiteKind::SlotOutput(2)),
            at(
                10,
                ReferenceSiteKind::PayloadOutput {
                    register: 5,
                    raw_word: true,
                },
            ),
        ]),
    )]);
    let repeat = I::JmpNot {
        cond: Reg(4),
        offset: 3,
    };
    for (next, expected) in [
        (repeat, R::ObjectFieldSlot),
        (
            I::JmpNot {
                cond: Reg(1),
                offset: 3,
            },
            R::Unknown,
        ),
        (
            I::JmpIf {
                cond: Reg(4),
                offset: 3,
            },
            R::Unknown,
        ),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::JmpNot {
                cond: Reg(1),
                offset: 5,
            },
            I::GetVariantDataRef {
                dst: Reg(2),
                variant: Reg(0),
                field: 0,
            },
            I::MakeVariantTyped {
                dst: Reg(3),
                type_id: 600,
                tag: 1,
                field_count: 1,
            },
            I::SetVariantData {
                variant: Reg(3),
                field: 0,
                value: Reg(2),
            },
            I::Jmp { offset: 2 },
            I::MakeVariantTyped {
                dst: Reg(3),
                type_id: 600,
                tag: 0,
                field_count: 0,
            },
            I::IsVar {
                dst: Reg(4),
                value: Reg(3),
                tag: 1,
            },
            // Only the negative path jumps straight to the repeated test.
            I::JmpNot {
                cond: Reg(4),
                offset: 2,
            },
            I::LoadTrue { dst: Reg(4) },
            next,
            I::GetVariantData {
                dst: Reg(5),
                variant: Reg(3),
                field: 0,
            },
            I::Ret { value: Reg(5) },
            I::Panic { message_id: 0 },
        ]);
        assert_eq!(
            Analysis::new(&module, &calls, &sites).body(id).result,
            expected
        );
    }
}

#[test]
fn repeated_condition_is_not_threaded_through_a_write_or_backedge() {
    let jump = |offset| I::JmpIf {
        cond: Reg(0),
        offset,
    };
    let code = [jump(2), I::Nop, jump(1), I::Ret { value: Reg(0) }];
    assert_eq!(repeated_condition_target(&code, 0, 2), 3);
    let write = [
        jump(1),
        I::LoadFalse { dst: Reg(0) },
        jump(1),
        I::Ret { value: Reg(0) },
    ];
    assert_eq!(repeated_condition_target(&write, 0, 1), 1);
    let back = [jump(2), I::Nop, jump(-2)];
    assert_eq!(repeated_condition_target(&back, 0, 2), 2);
    assert_eq!(repeated_condition_target(&back, 2, 0), 0);
}

#[test]
fn forwarding_a_shared_word_requires_the_unmodified_parameter_and_exact_return() {
    let ast = verum_fast_parser::Parser::new(
        "type Item is { n: Int }; fn forward(value: &Item) -> &Item { value }"
    ).parse_module().unwrap();
    let module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("forward").unwrap();
    let mut fd = module.get_function(id).unwrap().clone();
    fd.instructions = Some(vec![I::Mov { dst: Reg(1), src: Reg(0) }, I::Ret { value: Reg(1) }]);
    assert!(shared_identity_body(&fd));
    for op in [
        I::LoadI { dst: Reg(1), value: 0 },
        I::SetF { obj: Reg(0), field_idx: 0, value: Reg(1) },
        I::Mov { dst: Reg(2), src: Reg(0) },
        I::Jmp { offset: 1 },
    ] {
        fd.instructions = Some(vec![op, I::Ret { value: Reg(1) }]);
        assert!(!shared_identity_body(&fd));
    }
    fd.instructions = Some(vec![I::Ret { value: Reg(0) }]);
    assert!(shared_identity_body(&fd));
    fd.semantic_return = None;
    assert!(!shared_identity_body(&fd));
}

#[test]
fn mutable_borrow_projection_excludes_owned_scalar_and_shared_fields() {
    let ast = verum_fast_parser::Parser::new(
        "type UnitRow is { x: Int, y: Int }; type Owner is { child: &mut UnitRow, owned: UnitRow, scalar: &mut Int, other: &UnitRow }; fn observe(it: &mut Owner) -> Int { it.child.x }"
    ).parse_module().unwrap();
    let module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("observe").unwrap();
    let fd = module.get_function(id).unwrap();
    let owner = module.types.iter().find(|ty| module.get_type_name(ty.id).as_deref() == Some("Owner")).unwrap();
    assert_eq!(borrowed_fields::field_owner(&module, fd, Reg(0), 0), Some(owner.id));
    for field in [1, 2, 3, 4] {
        assert_eq!(borrowed_fields::field_owner(&module, fd, Reg(0), field), None);
    }
    assert_eq!(borrowed_fields::field_owner(&module, fd, Reg(1), 0), None);
}

#[test]
fn stored_text_reference_requires_the_declared_field_and_physical_word() {
    let ast = verum_fast_parser::Parser::new(
        "type Writer is { owned: Text, output: &mut Text, shared: &Text, number: &mut Int };
         fn observe(it: &mut Writer) -> Int { it.output.len() }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("observe").unwrap();
    let field_owner = |module: &VbcModule, field| {
        borrowed_fields::field_owner(module, module.get_function(id).unwrap(), Reg(0), field)
    };
    let owner = field_owner(&module, 1).expect("declared &mut Text at offset 8");
    for other in [0, 2, 3, 4] {
        assert_eq!(field_owner(&module, other), None);
    }
    for mutation in 0..3 {
        let field = &mut module.types.iter_mut().find(|ty| ty.id == owner).unwrap().fields[1];
        let original = field.clone();
        match mutation {
            0 => field.declaration_type = None,
            1 => field.type_ref = TypeRef::Concrete(TypeId::INT),
            _ => field.offset = 0,
        }
        assert_eq!(field_owner(&module, 1), None);
        module.types.iter_mut().find(|ty| ty.id == owner).unwrap().fields[1] = original;
    }
}

#[test]
fn stored_text_reference_requires_an_unchanged_owner_at_each_observation() {
    use verum_vbc::instruction::RegRange;
    let owner = Reg(0);
    let read = I::GetF { dst: Reg(2), obj: owner, field_idx: 0 };
    let forward = I::Call { dst: Reg(3), func_id: 7, args: RegRange::new(owner, 1) };
    let stable = |body: &[I], end| borrowed_text::stable_at(body, end, owner, 0);
    // An early return in the forwarding arm cannot change the owner on
    // the path to the read. A join or a loop through that call can.
    let mut body = [
        I::JmpIf { cond: Reg(1), offset: 3 },
        forward.clone(),
        I::RetV,
        read.clone(),
        I::RetV,
    ];
    assert!(stable(&body, 3));
    body[2] = I::Nop;
    assert!(!stable(&body, 3));
    // A forward at instruction zero starts with the formal only on
    // first entry. The next trip may use a different owner.
    let mut entry = [
        forward.clone(),
        I::Mov { dst: owner, src: Reg(4) },
        I::RetV,
    ];
    assert!(stable(&entry, 0));
    entry[2] = I::Jmp { offset: -2 };
    assert!(!stable(&entry, 0));
    assert!(!stable(&[read.clone(), forward, I::Jmp { offset: -2 }], 0));
    for op in [
        I::Mov { dst: Reg(4), src: owner },
        I::Mov { dst: owner, src: Reg(4) },
        I::SetF { obj: owner, field_idx: 0, value: Reg(4) },
        I::SetF { obj: Reg(4), field_idx: 0, value: Reg(5) },
        I::RefLocal { dst: Reg(3), src: owner },
        I::TryBegin { handler_offset: 2 },
    ] {
        assert!(!stable(&[op, I::Nop, read.clone()], 2));
    }
}

#[test]
fn stored_text_reference_requires_a_disjoint_uninterrupted_shared_projection() {
    use verum_vbc::{encoding, instruction::CbgrSubOpcode, value::Capabilities};
    let owner = Reg(0);
    let base = Reg(129);
    let field = Reg(300);
    let read = I::GetF { dst: Reg(2), obj: owner, field_idx: 0 };
    let project = |dst, src| {
        let mut operands = List::<u8>::new().into();
        encoding::encode_reg(dst, &mut operands);
        encoding::encode_reg(src, &mut operands);
        encoding::encode_varint(0, &mut operands);
        I::CbgrExtended { sub_op: CbgrSubOpcode::RefField.to_byte(), operands }
    };
    let grant = |dst, src, mask: u16| {
        let mut operands = List::<u8>::new().into();
        encoding::encode_reg(dst, &mut operands);
        encoding::encode_reg(src, &mut operands);
        operands.extend_from_slice(&mask.to_le_bytes());
        I::CbgrExtended { sub_op: CbgrSubOpcode::CapAttenuate.to_byte(), operands }
    };
    let shared = Capabilities::READ_ONLY.0;
    let select = project(field, base);
    let attenuate = grant(field, field, shared);
    let stable = |body: &[I]| borrowed_text::stable_at(body, body.len() - 1, owner, 0);
    assert!(stable(&[select.clone(), attenuate.clone(), read.clone()]));
    for (first, second) in [
        (project(field, owner), attenuate.clone()),
        (project(owner, base), grant(owner, owner, shared)),
        (project(field, field), attenuate.clone()),
        (select.clone(), grant(field, owner, shared)),
        (select.clone(), grant(owner, field, shared)),
        (select.clone(), grant(base, base, shared)),
        (select.clone(), grant(field, field, Capabilities::MUT_EXCLUSIVE.0)),
        (select.clone(), grant(field, field, 0)),
        (I::Nop, attenuate.clone()),
        (select.clone(), I::Nop),
    ] {
        assert!(!stable(&[first, second, read.clone()]));
    }
    for index in [0, 1] {
        let mut body = [select.clone(), attenuate.clone(), read.clone()];
        let I::CbgrExtended { operands, .. } = &mut body[index] else { unreachable!() };
        operands.push(0);
        assert!(!stable(&body));
    }
    // A join before the pair is allowed. A path entering at the grant or
    // overwriting the writer before the projection invalidates the proof.
    let mut branch = [
        I::JmpIf { cond: Reg(1), offset: 2 }, I::Nop, select, attenuate, read,
    ];
    assert!(stable(&branch));
    branch[1] = I::Mov { dst: owner, src: base };
    assert!(!stable(&branch));
    branch[1] = I::Nop;
    branch[0] = I::JmpIf { cond: Reg(1), offset: 3 };
    assert!(!stable(&branch));
}

#[test]
fn a_cursor_update_must_not_rebind_or_publish_the_borrowed_owner() {
    let retains = |op| borrowed_fields::stable_input(&[op], Reg(0), 0);
    assert!(retains(I::SetF { obj: Reg(0), field_idx: 1, value: Reg(1) }));
    for op in [
        I::SetF { obj: Reg(0), field_idx: 0, value: Reg(1) },
        I::SetF { obj: Reg(1), field_idx: 0, value: Reg(0) },
        I::Mov { dst: Reg(0), src: Reg(1) },
        I::Mov { dst: Reg(1), src: Reg(0) },
        I::DerefMut { ref_reg: Reg(1), value: Reg(0) },
        I::Ret { value: Reg(0) },
        I::RefLocal { dst: Reg(1), src: Reg(0) },
    ] {
        assert!(!retains(op));
    }
}

#[test]
fn a_loop_witness_requires_the_same_cursor_and_exact_entry_and_exit_edges() {
    let none = verum_vbc::instruction::RegRange::new(Reg(0), 0);
    let mut body = [
        I::Nop,
        I::BindMethodReceiver { type_ref: TypeRef::Concrete(TypeId(21)) },
        I::CallM { dst: Reg(1), receiver: Reg(0), method_id: 3, args: none },
        I::IsVar { dst: Reg(2), value: Reg(1), tag: 0 },
        I::JmpIf { cond: Reg(2), offset: 3 },
        I::Mov { dst: Reg(3), src: Reg(1) },
        I::Jmp { offset: -5 },
        I::RetV,
    ];
    let retained = |body: &[I]| borrowed_fields::unmodified_loop(body, 1, Reg(0));
    assert!(retained(&body));
    for (pc, op) in [
        (0, I::Jmp { offset: 1 }),
        (0, I::Jmp { offset: 5 }),
        (5, I::DerefMut { ref_reg: Reg(7), value: Reg(9) }),
        (5, I::Mov { dst: Reg(0), src: Reg(1) }),
        (5, I::Mov { dst: Reg(1), src: Reg(0) }),
        (4, I::JmpIf { cond: Reg(2), offset: 2 }),
        (6, I::Jmp { offset: -4 }),
    ] {
        let original = std::mem::replace(&mut body[pc], op);
        assert!(!retained(&body));
        body[pc] = original;
    }
}

#[test]
fn forwarding_a_stored_borrow_rejects_parent_mutation_and_aliases() {
    let tail = |op| borrowed_fields::projection_tail(&[op], Reg(0), |_, _, _| false);
    assert!(tail(I::Mov { dst: Reg(5), src: Reg(4) }));
    for op in [
        I::DerefMut { ref_reg: Reg(0), value: Reg(2) },
        I::SetF { obj: Reg(0), field_idx: 0, value: Reg(2) },
        I::SetVariantData { variant: Reg(3), field: 0, value: Reg(0) },
        I::Mov { dst: Reg(3), src: Reg(0) },
        I::Jmp { offset: -1 },
        I::Ret { value: Reg(0) },
    ] {
        assert!(!tail(op));
    }
}

#[test]
fn a_write_through_a_second_formal_cannot_prove_disjoint_storage() {
    let read = I::GetF { dst: Reg(3), obj: Reg(0), field_idx: 0 };
    let writes = |obj, field_idx| {
        let store = I::SetF { obj, field_idx, value: Reg(2) };
        borrowed_fields::stable_input(&[store, read.clone()], Reg(0), 0)
    };
    assert!(writes(Reg(0), 1));
    assert!(!writes(Reg(0), 0));
    assert!(!writes(Reg(1), 0));
    assert!(!writes(Reg(1), 1));
}

#[test]
fn a_nontrivial_drop_after_projection_needs_the_exact_structural_receipt() {
    let owner = TypeId(4096);
    let body = [
        I::Nop,
        I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(owner) },
    ];
    let retained = |site| {
        borrowed_fields::projection_tail(&body, Reg(0), |pc, src, ty| site == Some((pc, src, ty)))
    };
    assert!(retained(Some((1, Reg(2), owner))));
    assert!(!retained(None));
    assert!(!retained(Some((0, Reg(2), owner))));
    assert!(!retained(Some((1, Reg(3), owner))));
    assert!(!retained(Some((1, Reg(2), TypeId(4097)))));
    assert!(!borrowed_fields::projection_tail(&body, Reg(2), |_, _, _| true));
    let trivial = I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(TypeId::INT) };
    assert!(borrowed_fields::projection_tail(&[trivial], Reg(0), |_, _, _| false));
}

#[test]
fn recursive_operand_requires_a_complete_unique_register_and_joined_slot_proof() {
    use crate::llvm::native_call::NativeArgument;
    use verum_llvm::context::Context;
    use verum_vbc::instruction::RegRange;

    let ast = verum_fast_parser::Parser::new(
        "type Pair is { first: Int, second: Int }; fn step(pair: &mut Pair) -> Int { pair.first }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("step").unwrap();
    let context = Context::create();
    let native = context.create_module("recursive_operand");
    let word = context.i64_type();
    let step = native.add_function("step", word.fn_type(&[word.into()], false), None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(step, "entry"));
    let value = step.get_nth_param(0).unwrap().into();
    let call = builder.build_call(step, &[value], "next").unwrap();
    builder.build_unreachable().unwrap();
    let direct = ArgumentView::Register(3);
    let slot = ReferenceSiteKind::SlotOutput(3);
    let rewrite = I::LoadI {
        dst: Reg(3),
        value: 4,
    };
    let place = I::Deref {
        dst: Reg(2),
        ref_reg: Reg(0),
    };
    for (read, view, marker, branch, duplicate, work, object, mixed) in [
        (I::Nop, direct, slot, I::Nop, false, 0, true, false),
        (place.clone(), direct, slot, I::Nop, false, 0, false, true),
        (
            I::Nop,
            direct,
            ReferenceSiteKind::SlotOutput(2),
            I::Nop,
            false,
            0,
            false,
            false,
        ),
        (
            I::Nop,
            ArgumentView::Adjusted(3),
            slot,
            I::Nop,
            false,
            0,
            false,
            false,
        ),
        (
            I::Nop,
            direct,
            slot,
            rewrite.clone(),
            false,
            0,
            false,
            false,
        ),
        (place, direct, slot, rewrite, false, 0, false, false),
        (I::Nop, direct, slot, I::Nop, true, 0, false, false),
        (I::Nop, direct, slot, I::Nop, false, 1_999_994, false, false),
    ] {
        module.get_function_mut(id).unwrap().instructions = Some(vec![
            I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx: 0,
            },
            read,
            I::RefLocal {
                dst: Reg(3),
                src: Reg(1),
            },
            I::JmpIf {
                cond: Reg(1),
                offset: 2,
            },
            branch,
            I::Call {
                dst: Reg(4),
                func_id: id.0,
                args: RegRange::new(Reg(3), 1),
            },
            I::Ret { value: Reg(4) },
        ]);
        let edge = NativeCallReceipt {
            instruction: 5,
            destination: 4,
            call,
            arguments: List::from_iter([NativeArgument { view, value }]),
            result: None,
            result_view: ResultView::Opaque,
        };
        let mut edges = List::from_iter([(id.0, edge.clone())]);
        if duplicate {
            edges.push((id.0, edge));
        }
        let calls = Map::from_iter([(id.0, edges)]);
        let sites = Map::from_iter([(
            id.0,
            List::from_iter([ReferenceSite {
                instruction: 2,
                kind: marker,
                anchor: None,
            }]),
        )]);
        let mut analysis = Analysis::new(&module, &calls, &sites);
        analysis.work = work;
        let before = analysis.body(id);
        analysis.finish_recursive_inputs();
        let body = &analysis.cache[&id.0];
        assert_eq!(body.parameter_uses, before.parameter_uses);
        assert!(body.may_write);
        assert_eq!(body.result, R::Unknown);
        assert_eq!(!body.call_inputs.is_empty(), object);
        assert_eq!(!body.receiving_cells.is_empty(), mixed);
        if object {
            assert!(!body.call_inputs[&5][&id.0][&0]);
        }
        if mixed {
            assert!(matches!(
                body.receiving_cells[&5][&id.0][&0],
                mixed_inputs::Incoming::Cell { indexed: false }
            ));
        }
    }
}

#[test]
fn t5428_float_conversions_preserve_only_independent_argument_demands() {
    use verum_vbc::instruction::ArithSubOpcode as Arithmetic;
    let source = "fn read(owner: Int, scalar: Int) -> Int { scalar }";
    let ast = verum_fast_parser::Parser::new(source)
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("read").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let mut observe = |op| {
        let f = &mut module.functions[id.0 as usize];
        f.register_count = 4;
        f.instructions = Some(vec![
            op,
            I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(3) },
        ]);
        Analysis::new(&module, &calls, &Map::new())
            .body(id)
            .parameter_uses
    };
    for (kind, tail) in [
        (Arithmetic::SextI, &[8, 64][..]),
        (Arithmetic::ZextI, &[16, 64]),
        (Arithmetic::IntTrunc, &[8]),
        (Arithmetic::FptruncF, &[]),
        (Arithmetic::FpextF, &[]),
        (Arithmetic::F32ToBits, &[]),
        (Arithmetic::F32FromBits, &[]),
        (Arithmetic::F64ToBits, &[]),
        (Arithmetic::F64FromBits, &[]),
    ] {
        let convert = |prefix: &[u8]| I::ArithExtended {
            sub_op: kind.to_byte(),
            operands: [prefix, tail].concat(),
        };
        for (prefix, expected) in [
            ([2, 1], [1, 8]), ([2, 0], [9, 0]), ([0, 1], [0, 8]),
            ([0, 0], [8, 0]), ([1, 1], [1, 8]),
        ] {
            assert_eq!(observe(convert(&prefix)).as_slice(), expected, "{kind:?} {prefix:?}");
        }
        for invalid in [&[2][..], &[2, 1, 0], &[2, 4], &[4, 1], &[2, 0x80, 1]] {
            assert!(observe(convert(invalid)).is_empty(), "{kind:?} {invalid:?}");
        }
    }
    let typed = |dst, src| [
        I::CvtIF { dst, src },
        I::CvtFI { dst, src, mode: verum_vbc::instruction::FloatToIntMode::Trunc },
        I::CvtIC { dst, src },
        I::CvtCI { dst, src },
        I::CvtBI { dst, src },
        I::CvtToI { dst, src },
        I::CvtToF { dst, src },
    ];
    for (dst, src, expected) in [(2, 1, [1, 8]), (0, 1, [0, 8]), (0, 0, [8, 0])] {
        for op in typed(Reg(dst), Reg(src)) {
            assert_eq!(observe(op.clone()).as_slice(), expected, "{op:?}");
        }
    }
    for op in typed(Reg(4), Reg(0)).into_iter().chain(typed(Reg(2), Reg(4))) {
        assert!(observe(op.clone()).is_empty(), "{op:?}");
    }
    assert_eq!(observe(I::DebugPrint { value: Reg(1) }).as_slice(), [1, 8]);
    assert_eq!(observe(I::DebugPrint { value: Reg(0) }).as_slice(), [9, 0]);
}

#[test]
fn extended_conversion_selected_call_preserves_only_proven_argument_demands() {
    use crate::llvm::native_call::NativeArgument;
    use verum_llvm::context::Context;
    use verum_vbc::instruction::{BinaryIntOp, RegRange};

    let ast = verum_fast_parser::Parser::new(
        "type Packet is { amount: Int };
         fn read(item: Packet, scalar: Int) -> Int { item.amount + scalar }
         fn relay(item: Packet, scalar: Int) -> Int { read(item, scalar) }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let read = module.find_function_by_name("read").unwrap();
    let relay = module.find_function_by_name("relay").unwrap();
    let caller = module.get_function_mut(relay).unwrap();
    caller.register_count = 3;
    caller.instructions = Some(vec![
        I::Call { dst: Reg(2), func_id: read.0, args: RegRange::new(Reg(0), 2) },
        I::Ret { value: Reg(2) },
    ]);

    let context = Context::create();
    let native = context.create_module("conversion_inputs");
    let word = context.i64_type();
    let signature = word.fn_type(&[word.into(), word.into()], false);
    let inner = native.add_function("read", signature, None);
    let outer = native.add_function("relay", signature, None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(outer, "entry"));
    let args = [outer.get_nth_param(0).unwrap().into(), outer.get_nth_param(1).unwrap().into()];
    let call = builder.build_call(inner, &args, "sum").unwrap();
    let result = call.try_as_basic_value().basic().unwrap();
    builder.build_return(Some(&result)).unwrap();
    let edge = NativeCallReceipt {
        instruction: 0,
        destination: 2,
        call,
        arguments: List::from_iter([
            NativeArgument { view: ArgumentView::Register(0), value: args[0] },
            NativeArgument { view: ArgumentView::Register(1), value: args[1] },
        ]),
        result: Some(result),
        result_view: ResultView::Word,
    };
    for (width, selected) in [(64, true), (0, true), (64, false)] {
        // Make the word normalization explicit and reuse the scalar input.
        // Only a complete conversion in the selected body preserves r0.
        let callee = module.get_function_mut(read).unwrap();
        callee.register_count = 3;
        callee.instructions = Some(vec![
            I::ArithExtended {
                sub_op: ArithSubOpcode::IntTrunc.to_byte(),
                operands: vec![1, 1, width],
            },
            I::GetF { dst: Reg(2), obj: Reg(0), field_idx: 0 },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(1) },
            I::Ret { value: Reg(2) },
        ]);
        let mut edges = List::new();
        if selected {
            edges.push((read.0, edge.clone()));
        }
        let calls = Map::from_iter([(relay.0, edges), (read.0, List::new())]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(relay);
        if selected && width == 64 {
            assert_eq!(facts.parameter_uses.as_slice(), [1, 8]);
            assert_eq!(facts.result, R::Value);
            assert!(!facts.may_write);
        } else {
            assert_eq!(facts.parameter_uses.as_slice(), [8, 8]);
            assert_eq!(facts.result, R::Unknown);
            assert!(facts.may_write);
        }
    }
}

#[test]
fn t5515_scalar_system_queries_preserve_other_words_and_replace_their_destination() {
    let ast = verum_fast_parser::Parser::new("fn preserve(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("preserve").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let mut examine = |sub_op, operands: &[u8]| {
        let fd = module.functions.iter_mut().find(|fd| fd.id == id).unwrap();
        fd.register_count = 131;
        fd.instructions = Some(vec![
            I::SysExtended {
                sub_op,
                operands: operands.to_vec(),
            },
            I::Ret { value: Reg(0) },
        ]);
        Analysis::new(&module, &calls, &Map::new()).body(id)
    };

    let mut high = vec![];
    verum_vbc::encoding::encode_reg(Reg(130), &mut high);
    let mut outside = vec![];
    verum_vbc::encoding::encode_reg(Reg(131), &mut outside);
    for op in [
        Sys::GetPid,
        Sys::GetTid,
        Sys::RandomU64,
        Sys::RandomFloat,
        Sys::ExecutionTier,
        Sys::IsInterpreted,
        Sys::ArgumentCount,
    ] {
        let kept = examine(op.to_byte(), &high);
        // The write barrier forgets storage-derived return facts. It
        // must still charge the return use to the original parameter.
        assert_eq!(kept.result, R::Unknown, "{op:?}");
        assert_eq!(kept.parameter_uses.as_slice(), [4], "{op:?}");
        assert!(kept.may_write);
        let replaced = examine(op.to_byte(), &[0]);
        assert_eq!(replaced.result, R::Value, "{op:?}");
        assert_eq!(replaced.parameter_uses.as_slice(), [0], "{op:?}");

        for bad in [&[][..], &[0x80], &[1, 0], &outside] {
            let rejected = examine(op.to_byte(), bad);
            assert!(rejected.parameter_uses.is_empty(), "{op:?} {bad:?}");
            assert_eq!(rejected.result, R::Unknown);
        }
    }
    // Destination-only encoding does not imply a scalar, and an input
    // register must not be mistaken for a second destination.
    for (op, operands) in [
        (Sys::EnvironmentBytes.to_byte(), &[1][..]),
        (Sys::BacktraceFrames.to_byte(), &[1]),
        (Sys::ContextFramePush.to_byte(), &[1]),
        (Sys::ContextFramePop.to_byte(), &[1]),
        (Sys::ArgumentBytes.to_byte(), &[1, 0]),
        (Sys::GetEntropy.to_byte(), &[1, 0, 0]),
        (0xff, &[1]),
    ] {
        let opaque = examine(op, operands);
        assert_eq!(opaque.result, R::Unknown);
        assert_eq!(opaque.parameter_uses.as_slice(), [8]);
    }
}

#[test]
fn t4800_unmodified_heap_slot_survives_recovering_callback_and_nested_cleanup() {
    use verum_vbc::instruction::HeapSlotAction;

    let ast = verum_fast_parser::Parser::new("fn enter(raw: Int, cb: Int, out: Int) {}")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("enter").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    let fd = module.functions.iter_mut().find(|f| f.id == id).unwrap();
    fd.register_count = 8;
    // 0: r3 = HeapSlot(Borrow, raw)  -> R::Slot
    // 1: TryBegin -> handler 6
    // 2: CallClosure r4 = cb()       -> may_write, r3 untouched
    // 3: HeapSlot(Init, out, r4)     -> may_write, r3 untouched
    // 4: TryEnd
    // 5: Jmp -> 7 (merge)
    // 6: DiscardException r5         -> recover path
    // 7: GetF r6 = r3.field0         -> post-merge read on r3 (MUST retain R::Slot!)
    // 8: RetV
    fd.instructions = Some(vec![
        I::HeapSlot {
            dst: Reg(3),
            address: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
            action: HeapSlotAction::Borrow { mutable: false },
        },
        I::TryBegin { handler_offset: 5 },
        I::CallClosure {
            dst: Reg(4),
            closure: Reg(1),
            args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
        },
        I::HeapSlot {
            dst: Reg(4),
            address: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
            action: HeapSlotAction::Init(Reg(4)),
        },
        I::TryEnd,
        I::Jmp { offset: 2 },
        I::DiscardException { dst: Reg(5) },
        I::GetF {
            dst: Reg(6),
            obj: Reg(3),
            field_idx: 0,
        },
        I::RetV,
    ]);
    let sites = Map::from_iter([(
        id.0,
        List::from_iter([
            ReferenceSite {
                instruction: 0,
                kind: ReferenceSiteKind::SlotOutput(3),
                anchor: None,
            },
            ReferenceSite {
                instruction: 7,
                kind: ReferenceSiteKind::ValueInput(3),
                anchor: None,
            },
        ]),
    )]);
    let facts = Analysis::new(&module, &calls, &sites).body(id);
    assert_eq!(
        facts.value_inputs.get(&7).and_then(|m| m.get(&3)),
        Some(&false),
        "unmodified HeapSlot(Borrow) must survive try/recover merge as proven R::Slot (indexed=false)"
    );

    // Negative control 1: reassigning r3 to a conflicting R::Value inside `try`
    // MUST collapse both the recover handler and the post-merge convention to None.
    let mut reassigned = module.clone();
    reassigned
        .functions
        .iter_mut()
        .find(|f| f.id == id)
        .unwrap()
        .instructions = Some(vec![
        I::HeapSlot {
            dst: Reg(3),
            address: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
            action: HeapSlotAction::Borrow { mutable: false },
        },
        I::TryBegin { handler_offset: 5 },
        I::LoadI { dst: Reg(3), value: 99 },
        I::CallClosure {
            dst: Reg(4),
            closure: Reg(1),
            args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
        },
        I::TryEnd,
        I::Jmp { offset: 2 },
        I::DiscardException { dst: Reg(5) },
        I::GetF {
            dst: Reg(6),
            obj: Reg(3),
            field_idx: 0,
        },
        I::RetV,
    ]);
    let bad_facts = Analysis::new(&reassigned, &calls, &sites).body(id);
    assert_eq!(
        bad_facts.value_inputs.get(&7).and_then(|m| m.get(&3)),
        None,
        "conflicting reassignment of r3 inside try must not preserve R::Slot"
    );

    // Negative control 2: taking a mutable address of r3 (`RefLocal` -> r7 = &mut r3)
    // MUST invalidate r3 across `may_write` and recovery boundaries.
    let mut addr_taken = module.clone();
    addr_taken
        .functions
        .iter_mut()
        .find(|f| f.id == id)
        .unwrap()
        .instructions = Some(vec![
        I::HeapSlot {
            dst: Reg(3),
            address: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
            action: HeapSlotAction::Borrow { mutable: false },
        },
        I::RefLocal {
            dst: Reg(7),
            src: Reg(3),
        },
        I::TryBegin { handler_offset: 4 },
        I::CallClosure {
            dst: Reg(4),
            closure: Reg(1),
            args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
        },
        I::TryEnd,
        I::Jmp { offset: 2 },
        I::DiscardException { dst: Reg(5) },
        I::GetF {
            dst: Reg(6),
            obj: Reg(3),
            field_idx: 0,
        },
        I::RetV,
    ]);
    let addr_facts = Analysis::new(&addr_taken, &calls, &sites).body(id);
    assert_eq!(
        addr_facts.value_inputs.get(&7).and_then(|m| m.get(&3)),
        None,
        "address-taken mutable local r3 must not retain R::Slot across recovery"
    );

    // Negative control 3: an opaque instruction inside `try` must fail closed
    // on the recovery handler edge and collapse the post-merge read.
    let mut opaque_try = module.clone();
    opaque_try
        .functions
        .iter_mut()
        .find(|f| f.id == id)
        .unwrap()
        .instructions = Some(vec![
        I::HeapSlot {
            dst: Reg(3),
            address: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
            action: HeapSlotAction::Borrow { mutable: false },
        },
        I::TryBegin { handler_offset: 5 },
        I::CallClosure {
            dst: Reg(4),
            closure: Reg(1),
            args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
        },
        I::Nop,
        I::TryEnd,
        I::Jmp { offset: 2 },
        I::DiscardException { dst: Reg(5) },
        I::GetF {
            dst: Reg(6),
            obj: Reg(3),
            field_idx: 0,
        },
        I::RetV,
    ]);
    // Replace PC 3 with an unhandled opaque opcode (CtxGet).
    opaque_try
        .functions
        .iter_mut()
        .find(|f| f.id == id)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap()[3] = I::CtxGet {
        dst: Reg(4),
        ctx_type: 1,
    };
    let opaque_facts = Analysis::new(&opaque_try, &calls, &sites).body(id);
    assert_eq!(
        opaque_facts.value_inputs.get(&7).and_then(|m| m.get(&3)),
        None,
        "opaque opcode inside try must fail closed and drop R::Slot across recovery"
    );

    // Positive control 2: nested inner unwind cleanup (TryBegin -> RethrowException)
    // inside an outer try/recover preserves unmodified r3 on both cleanup and merge.
    // Layout:
    // 0: HeapSlot(Borrow) -> r3
    // 1: TryBegin(+9 -> 10)  outer recover
    // 2: TryBegin(+5 -> 7)   inner cleanup
    // 3: CallClosure -> r4
    // 4: TryEnd (inner)
    // 5: TryEnd (outer)
    // 6: Jmp(+5 -> 11)       normal merge
    // 7: GetF r6 = r3.field0 (inside inner cleanup)
    // 8: RethrowException    (unwinds to outer recover 10)
    // 9: Nop
    // 10: DiscardException r5
    // 11: GetF r6 = r3.field0 (post-merge)
    // 12: RetV
    let mut nested = module.clone();
    nested
        .functions
        .iter_mut()
        .find(|f| f.id == id)
        .unwrap()
        .instructions = Some(vec![
        I::HeapSlot {
            dst: Reg(3),
            address: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
            action: HeapSlotAction::Borrow { mutable: false },
        },
        I::TryBegin { handler_offset: 9 },
        I::TryBegin { handler_offset: 5 },
        I::CallClosure {
            dst: Reg(4),
            closure: Reg(1),
            args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
        },
        I::TryEnd,
        I::TryEnd,
        I::Jmp { offset: 5 },
        I::GetF {
            dst: Reg(6),
            obj: Reg(3),
            field_idx: 0,
        },
        I::RethrowException,
        I::Nop,
        I::DiscardException { dst: Reg(5) },
        I::GetF {
            dst: Reg(6),
            obj: Reg(3),
            field_idx: 0,
        },
        I::RetV,
    ]);
    let nested_sites = Map::from_iter([(
        id.0,
        List::from_iter([
            ReferenceSite {
                instruction: 0,
                kind: ReferenceSiteKind::SlotOutput(3),
                anchor: None,
            },
            ReferenceSite {
                instruction: 7,
                kind: ReferenceSiteKind::ValueInput(3),
                anchor: None,
            },
            ReferenceSite {
                instruction: 11,
                kind: ReferenceSiteKind::ValueInput(3),
                anchor: None,
            },
        ]),
    )]);
    let nested_facts = Analysis::new(&nested, &calls, &nested_sites).body(id);
    assert_eq!(
        nested_facts.value_inputs.get(&7).and_then(|m| m.get(&3)),
        Some(&false),
        "nested cleanup handler must preserve unmodified HeapSlot(Borrow) as R::Slot"
    );
    assert_eq!(
        nested_facts.value_inputs.get(&11).and_then(|m| m.get(&3)),
        Some(&false),
        "post-merge read after nested cleanup + outer try/recover must preserve R::Slot"
    );
}

#[test]
fn shared_ref_passthrough_attenuates_writable_slots_to_read_only() {
    let ast = verum_fast_parser::Parser::new("fn relay(owner: Int) -> Int { owner }")
        .parse_module()
        .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("relay").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    // Case 1: RefField (ObjectFieldSlot) -> Ref (PassthroughOutput) -> ReadOnlyFieldSlot
    {
        let fd = module.get_function_mut(id).unwrap();
        fd.register_count = 6;
        fd.instructions = Some(vec![
            I::CbgrExtended {
                sub_op: verum_vbc::instruction::CbgrSubOpcode::RefField.to_byte(),
                operands: vec![1, 0, 1],
            },
            I::Ref {
                dst: Reg(2),
                src: Reg(1),
            },
            I::Ret { value: Reg(2) },
        ]);
        let sites = Map::from_iter([(
            id.0,
            List::from_iter([
                ReferenceSite {
                    instruction: 0,
                    kind: ReferenceSiteKind::FieldOutput {
                        register: 1,
                        base: 0,
                        slot: true,
                    },
                    anchor: None,
                },
                ReferenceSite {
                    instruction: 1,
                    kind: ReferenceSiteKind::PassthroughOutput {
                        register: 2,
                        source: 1,
                    },
                    anchor: None,
                },
            ]),
        )]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.result, R::ReadOnlyFieldSlot);
        assert!(!facts.result.permits_object_view());
    }
    // Case 2: RefMut (SlotOutput -> MutableLocalSlot) -> Ref (PassthroughOutput) -> SharedLocalSlot
    {
        let fd = module.get_function_mut(id).unwrap();
        fd.register_count = 6;
        fd.instructions = Some(vec![
            I::RefMut {
                dst: Reg(1),
                src: Reg(0),
            },
            I::Ref {
                dst: Reg(2),
                src: Reg(1),
            },
            I::Ret { value: Reg(2) },
        ]);
        let sites = Map::from_iter([(
            id.0,
            List::from_iter([
                ReferenceSite {
                    instruction: 0,
                    kind: ReferenceSiteKind::SlotOutput(1),
                    anchor: None,
                },
                ReferenceSite {
                    instruction: 1,
                    kind: ReferenceSiteKind::PassthroughOutput {
                        register: 2,
                        source: 1,
                    },
                    anchor: None,
                },
            ]),
        )]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        assert_eq!(facts.result, R::SharedLocalSlot);
        assert!(!facts.result.permits_object_view());
    }
}

#[test]
fn a_flat_copy_needs_both_exact_receipts_and_never_forwards_the_container_address() {
    let ast = verum_fast_parser::Parser::new(
        "type Packet is Empty | Present(&Int); fn inspect(p: &Packet) -> Packet { *p }",
    ).parse_module().unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("inspect").unwrap();
    let owner = module.types.iter().find(|ty| module.get_type_name(ty.id).as_deref() == Some("Packet")).unwrap().id;
    let calls = Map::from_iter([(id.0, List::new())]);
    let f = module.get_function_mut(id).unwrap();
    f.register_count = 3;
    f.instructions = Some(vec![
        I::Deref { dst: Reg(1), ref_reg: Reg(0) },
        I::CloneTyped { dst: Reg(2), src: Reg(1), type_ref: TypeRef::Concrete(owner) },
        I::Ret { value: Reg(2) },
    ]);
    let packet = R::Sum(owner, List::from_iter([(1, List::from_iter([R::ObjectFieldSlot]))]));
    for (deref, source, register, copy_owner, valid) in [
        (owner, 1, 2, owner, true),
        (TypeId::I64, 1, 2, owner, false),
        (owner, 0, 2, owner, false),
        (owner, 1, 0, owner, false),
        (owner, 1, 2, TypeId::I64, false),
    ] {
        let sites = Map::from_iter([(id.0, List::from_iter([
            ReferenceSite {
                instruction: 0, anchor: None,
                kind: ReferenceSiteKind::CheckedObjectDeref { source: 0, register: 1, owner: deref },
            },
            ReferenceSite {
                instruction: 1, anchor: None,
                kind: ReferenceSiteKind::FlatAggregateCopy { source, register, owner: copy_owner },
            },
        ]))]);
        let facts = Analysis::new(&module, &calls, &sites).body(id);
        let result = facts.result.substitute(std::slice::from_ref(&packet), 0);
        assert_eq!(result.project(owner, 1, 0), if valid { R::ObjectFieldSlot } else { R::Unknown });
        assert!(!facts.result.substitute(&[R::Slot], 0).permits_object_view());
        assert_eq!(facts.may_write, source != 1 || register != 2 || copy_owner != owner);
    }
    let unknown = Analysis::new(&module, &calls, &Map::new()).body(id);
    assert_eq!(unknown.result, R::Unknown);
    assert!(unknown.may_write);
}

#[test]
fn scalar_update_only_consumes_the_storage_index_and_converted_number() {
    use verum_vbc::intrinsics::registry::{CodegenStrategy, INTRINSIC_REGISTRY};
    let entry = INTRINSIC_REGISTRY.lookup("TENSOR_SET_SCALAR").unwrap();
    let CodegenStrategy::TensorExtendedOpcode(op) = &entry.strategy else {
        panic!("expected the clone-and-set tensor instruction");
    };
    assert_eq!(*op, TensorSubOpcode::SetElementFromArgs);
    let ast = verum_fast_parser::Parser::new(
        "fn change(owner: Int, index: Int, number: Float) -> Int { owner }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = module.find_function_by_name("change").unwrap();
    let calls = Map::from_iter([(id.0, List::new())]);
    for (operands, expected) in [
        (vec![6, 4, 1, 5], Some([1, 8, 8])),
        (vec![6, 0, 1, 5], Some([9, 8, 8])),
        (vec![6, 4, 0, 5], Some([9, 0, 8])),
        (vec![6, 4, 1, 0], Some([9, 8, 8])),
        (vec![6, 4, 1], None),
        (vec![6, 4, 1, 5, 0], None),
        (vec![6, 0x80, 4, 1, 5], None),
        (vec![6, 4, 1, 7], None),
    ] {
        let f = module.get_function_mut(id).unwrap();
        f.register_count = 7;
        f.instructions = Some(vec![
            I::CvtToF {
                dst: Reg(5),
                src: Reg(2),
            },
            I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 0,
            },
            I::GetF {
                dst: Reg(4),
                obj: Reg(3),
                field_idx: 4,
            },
            I::TensorExtended {
                sub_op: op.to_byte(),
                operands,
            },
            I::Ret { value: Reg(6) },
        ]);
        let facts = Analysis::new(&module, &calls, &Map::new()).body(id);
        if let Some(uses) = expected {
            assert_eq!(facts.parameter_uses.as_slice(), uses);
            assert!(!facts.may_write);
        } else {
            assert!(facts.parameter_uses.is_empty());
        }
    }
}

#[test]
fn a_function_provider_preserves_selected_local_borrows_without_exposing_the_provider() {
    use crate::llvm::native_call::NativeArgument;
    use verum_llvm::context::Context;
    use verum_vbc::instruction::RegRange;

    let ast = verum_fast_parser::Parser::new(
        "fn observe(record: Int) -> Int { record } fn caller(provider: Int) -> Int { provider }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let observer = module.find_function_by_name("observe").unwrap();
    let caller = module.find_function_by_name("caller").unwrap();
    let f = module.get_function_mut(observer).unwrap();
    f.register_count = 2;
    f.instructions = Some(vec![
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::Ret { value: Reg(1) },
    ]);
    let context = Context::create();
    let native = context.create_module("context_receipts");
    let word = context.i64_type();
    let signature = word.fn_type(&[word.into()], false);
    let read = native.add_function("observe", signature, None);
    let outer = native.add_function("caller", signature, None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(outer, "entry"));
    let value = outer.get_nth_param(0).unwrap().into();
    let call = builder.build_call(read, &[value], "result").unwrap();
    builder.build_unreachable().unwrap();

    for (offset, marker, overwrite, adapted, expected) in [
        (0, 2, false, false, true),
        (1, 2, false, false, false),
        (0, 1, false, false, false),
        (0, 2, true, false, false),
        (0, 2, false, true, false),
    ] {
        let f = module.get_function_mut(caller).unwrap();
        f.register_count = 5;
        f.instructions = Some(vec![
            I::CtxProvide {
                ctx_type: 0,
                value: Reg(0),
                body_offset: offset,
            },
            I::LoadI {
                dst: Reg(1),
                value: 1,
            },
            I::RefLocal {
                dst: Reg(2),
                src: Reg(1),
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            if overwrite {
                I::LoadUnit { dst: Reg(3) }
            } else {
                I::Nop
            },
            I::Call {
                dst: Reg(4),
                func_id: observer.0,
                args: RegRange::new(Reg(3), 1),
            },
            I::CtxEnd,
            I::Ret { value: Reg(4) },
        ]);
        let view = if adapted {
            ArgumentView::Adjusted(3)
        } else {
            ArgumentView::Register(3)
        };
        let edge = NativeCallReceipt {
            instruction: 5,
            destination: 4,
            call,
            arguments: List::from_iter([NativeArgument { view, value }]),
            result: None,
            result_view: ResultView::Opaque,
        };
        let calls = Map::from_iter([
            (caller.0, List::from_iter([(observer.0, edge)])),
            (observer.0, List::new()),
        ]);
        let sites = Map::from_iter([(
            caller.0,
            List::from_iter([ReferenceSite {
                instruction: 2,
                kind: ReferenceSiteKind::SlotOutput(marker),
                anchor: None,
            }]),
        )]);
        let facts = Analysis::new(&module, &calls, &sites).body(caller);
        assert_eq!(!facts.call_inputs.is_empty(), expected);
        if offset == 0 {
            assert_eq!(facts.parameter_uses.as_slice(), [4]);
            assert!(facts.may_write);
        }
    }
}

#[test]
fn to_string_distinguishes_the_selected_call_spill_from_the_borrowed_payload() {
    use crate::llvm::native_call::NativeArgument;
    use verum_llvm::context::Context;
    use verum_vbc::instruction::RegRange;

    let ast = verum_fast_parser::Parser::new(
        "type Packet is Data { amount: Int } | Empty;
         fn render(item: &Packet) -> Text { \"\" }
         fn forward(item: Packet) -> Text { \"\" }",
    )
    .parse_module()
    .unwrap();
    let mut module = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let render = module.find_function_by_name("render").unwrap();
    let forward = module.find_function_by_name("forward").unwrap();
    let parent = module.get_function_mut(forward).unwrap();
    parent.register_count = 4;
    parent.instructions = Some(vec![
        I::Ref {
            dst: Reg(1),
            src: Reg(0),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::Call {
            dst: Reg(3),
            func_id: render.0,
            args: RegRange::new(Reg(2), 1),
        },
        I::Ret { value: Reg(3) },
    ]);

    // Check the plan for the actual argument of a native call. The separate
    // address projected inside render must never acquire a load from this.
    let context = Context::create();
    let native = context.create_module("format_receipts");
    let word = context.i64_type();
    let signature = word.fn_type(&[word.into()], false);
    let read = native.add_function("render", signature, None);
    let outer = native.add_function("forward", signature, None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(outer, "entry"));
    let cell = builder.build_alloca(word, "private").unwrap();
    builder
        .build_store(cell, outer.get_nth_param(0).unwrap())
        .unwrap();
    let value = builder
        .build_ptr_to_int(cell, word, "cell_word")
        .unwrap()
        .into();
    let call = builder.build_call(read, &[value], "result").unwrap();
    builder.build_unreachable().unwrap();
    native.verify().unwrap();

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Case {
        Exact,
        OldSpill,
        Adapted,
        RawParameter,
        RawAlias,
        MutableParameter,
        InPlace,
        MissingField,
        MissingSharedType,
    }
    use Case::*;
    let original = module.get_function(render).unwrap().semantic_params.clone();
    for (case, want_object) in [
        (Exact, true),
        (OldSpill, false),
        (Adapted, false),
        (RawParameter, false),
        (RawAlias, false),
        (MutableParameter, false),
        (InPlace, true),
        (MissingField, true),
        (MissingSharedType, false),
    ] {
        let child = module.get_function_mut(render).unwrap();
        child.semantic_params = if case == MissingSharedType {
            None
        } else {
            original.clone()
        };
        if case == MutableParameter {
            let formal = child.semantic_params.as_mut().unwrap()[0].as_mut().unwrap();
            let TypeRef::Reference { mutability, .. } = formal else {
                panic!("expected a reference parameter");
            };
            *mutability = verum_vbc::types::Mutability::Mutable;
        }
        let formatted = if matches!(case, InPlace | RawAlias) { Reg(2) } else { Reg(3) };
        child.register_count = 5;
        child.instructions = Some(vec![
            I::IsVar {
                dst: Reg(1),
                value: Reg(0),
                tag: 0,
            },
            I::JmpNot {
                cond: Reg(1),
                offset: 7,
            },
            I::GetVariantDataRef {
                dst: Reg(1),
                variant: Reg(0),
                field: 0,
            },
            I::Mov {
                dst: Reg(2),
                src: if case == RawAlias { Reg(0) } else { Reg(1) },
            },
            I::ToString {
                dst: formatted,
                src: if case == RawParameter { Reg(0) } else { Reg(2) },
            },
            I::Concat {
                dst: Reg(4),
                a: formatted,
                b: formatted,
            },
            I::DropTyped {
                src: formatted,
                type_ref: TypeRef::Concrete(TypeId::TEXT),
            },
            I::Ret { value: Reg(4) },
            I::Panic { message_id: 0 },
        ]);
        let view = if case == Adapted {
            ArgumentView::Adjusted(2)
        } else {
            ArgumentView::Register(2)
        };
        let edge = NativeCallReceipt {
            instruction: 2,
            destination: 3,
            call,
            arguments: List::from_iter([NativeArgument { view, value }]),
            result: None,
            result_view: ResultView::Opaque,
        };
        let calls = Map::from_iter([
            (forward.0, List::from_iter([(render.0, edge)])),
            (render.0, List::new()),
        ]);
        let site = |instruction, kind| ReferenceSite {
            instruction,
            kind,
            anchor: None,
        };
        let spill = if case == OldSpill {
            ReferenceSiteKind::SlotOutput(1)
        } else {
            ReferenceSiteKind::FreshSharedSpill(1)
        };
        let mut field = List::new();
        if case != MissingField {
            field.push(site(2, ReferenceSiteKind::SlotOutput(1)));
        }
        field.push(site(4, ReferenceSiteKind::ValueInput(2)));
        let sites = Map::from_iter([
            (forward.0, List::from_iter([site(0, spill)])),
            (render.0, field),
        ]);
        let mut analysis = Analysis::new(&module, &calls, &sites);
        let caller = analysis.body(forward);
        let callee = analysis.body(render);
        assert!(
            callee.may_write,
            "nontrivial cleanup must demand a private spill"
        );
        let demand = if matches!(case, RawParameter | RawAlias) { 9 } else { 1 };
        assert_eq!(callee.parameter_uses.as_slice(), [demand], "{case:?}");
        let object = caller
            .call_inputs
            .get(&2)
            .and_then(|targets| targets.get(&render.0))
            .and_then(|arguments| arguments.get(&0))
            .copied();
        assert_eq!(
            object,
            want_object.then_some(false),
            "call operand {case:?}"
        );
        assert!(!callee.value_inputs.contains_key(&4), "formatter operand {case:?}");
    }
}
