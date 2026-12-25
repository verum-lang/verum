//! Generic layout queries preserve their declared parameter through execution.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::VbcCodegen;
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::VbcModule;

fn compile(source: &str) -> VbcModule {
    let module = Parser::new(source).parse_module().expect("source grammar");
    VbcCodegen::new()
        .compile_module(&module)
        .expect("source VBC")
}

fn run(module: VbcModule, name: &str) -> i64 {
    let id = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some(name))
        .unwrap_or_else(|| {
            panic!(
                "missing {name}: {:?}",
                module
                    .functions
                    .iter()
                    .map(|f| module.get_string(f.name))
                    .collect::<Vec<_>>()
            )
        })
        .id;
    Interpreter::new(Arc::new(module))
        .execute_function(id)
        .expect("execute layout query")
        .as_i64()
}

#[test]
fn layout_intrinsics_and_properties_share_exact_generic_witnesses() {
    let source = r#"
        meta fn size_of<T>() -> USize { @intrinsic("size_of", T) }
        meta fn align_of<T>() -> USize { @intrinsic("align_of", T) }
        meta fn stride_of<T>() -> USize { @intrinsic("stride_of", T) }
        meta fn bits_of<T>() -> USize { @intrinsic("bits_of", T) }
        type Word is UInt16;
        fn layout<T>() -> USize { size_of<T>() + align_of<T>() + stride_of<T>() + bits_of<T>() }
        fn intrinsic_probe() -> Int { layout<Word>() as Int }
        fn bits<T>() -> Int { T.bits }
        fn property_probe() -> Int { bits<Word>() }
        fn direct_probe() -> Int { Word.bits }
        fn vbc_probe() -> Int { @vbc(BITS_OF, Word) }
    "#;
    // This VBC fixture bypasses source checking. The parser alone must
    // not be able to publish meta functions as checked declarations.
    let mut ast = Parser::new(source).parse_module().expect("layout declarations");
    let unchecked = VbcCodegen::new().compile_module(&ast).unwrap();
    let error = verum_vbc::serialize::serialize_module(&unchecked).unwrap_err();
    assert!(error.to_string().contains("pure write evidence"), "{error}");

    // The four fixture bodies are parameterless queries of a type. Supply
    // the same receipt as the declaration checker for those bodies only.
    use verum_ast::source_signature::{PureWriteEvidence, set_pure_write_evidence};
    for (item, expected) in ast.items.iter_mut().take(4).zip(["size_of", "align_of", "stride_of", "bits_of"]) {
        let verum_ast::ItemKind::Function(function) = &mut item.kind else { panic!("query") };
        assert_eq!(function.name.as_str(), expected);
        assert!(function.is_meta && function.params.is_empty());
        set_pure_write_evidence(function, PureWriteEvidence::Body);
    }
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    for module in [module.clone(), roundtrip(&module)] {
        assert_eq!(run(module.clone(), "intrinsic_probe"), 22);
        assert_eq!(run(module.clone(), "property_probe"), 16);
        assert_eq!(run(module.clone(), "direct_probe"), 16);
        assert_eq!(run(module, "vbc_probe"), 16);
    }
}

#[test]
fn generic_byte_size_matches_direct_declaration() {
    let source = "fn size<T>() -> Int { T.size } fn probe() -> Int { size<Byte>() }";
    assert_eq!(run(compile(source), "probe"), 1);
}

#[test]
fn generic_int_size_preserves_value() {
    let source = "fn size<T>() -> Int { T.size } fn probe() -> Int { size<Int>() }";
    assert_eq!(run(compile(source), "probe"), 8);
}

#[test]
fn nested_call_passes_caller_layout_witness() {
    let source = "fn size<T>() -> Int { T.size } fn outer<U>() -> Int { size<U>() } fn probe() -> Int { outer<Byte>() }";
    assert_eq!(run(compile(source), "probe"), 1);
}

#[test]
fn alignment_and_stride_preserve_narrow_instantiation() {
    let source = "fn stride<T>() -> Int { T.stride } fn alignment<T>() -> Int { T.alignment } fn probe() -> Int { stride<Byte>() + alignment<Byte>() }";
    assert_eq!(run(compile(source), "probe"), 2);
}

#[test]
fn ordinary_record_queries_agree_with_direct_properties() {
    let source = "type Triple is { x: Int, y: Int, z: Int }; fn size<T>() -> Int { T.size } fn direct() -> Int { Triple.size } fn probe() -> Int { size<Triple>() }";
    let module = compile(source);
    assert_eq!(run(module.clone(), "probe"), run(module, "direct"));
}

#[test]
fn repr_c_queries_agree_with_direct_properties() {
    let source = "@repr(C) type Pair is { x: Byte, y: Int32 }; fn size<T>() -> Int { T.size } fn direct() -> Int { Pair.size } fn probe() -> Int { size<Pair>() }";
    let module = compile(source);
    assert_eq!(run(module.clone(), "probe"), run(module, "direct"));
}

#[test]
fn generic_parameter_shadows_same_spelled_nominal() {
    let source = "type T is { x: Int, y: Int, z: Int }; fn size<T>() -> Int { T.size } fn probe() -> Int { size<Byte>() }";
    assert_eq!(run(compile(source), "probe"), 1);
}

#[test]
fn method_parameter_shadows_owner_parameter() {
    let source = "type Owner<T> is { value: T }; implement<T> Owner<T> { fn measure<T>(self) -> Int { T.size } } fn probe() -> Int { let owner = Owner { value: 7 }; owner.measure<Byte>() }";
    assert_eq!(run(compile(source), "probe"), 1);
}

fn roundtrip(module: &VbcModule) -> VbcModule {
    verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(module).unwrap(),
    )
    .unwrap()
}

#[test]
fn ordinary_sums_reserve_the_tag_and_the_largest_payload() {
    let source = "
        type Mark is First | Second;
        type Row<T> is Missing | Pair(x: T, y: T) | Triple { a: Int, b: T, c: Bool };
        fn size<T>() -> Int { T.size }
        fn alignment<T>() -> Int { T.alignment }
        fn stride<T>() -> Int { T.stride }
        fn unit_size() -> Int { Mark.size }
        fn row_size() -> Int { size<Row<Byte>>() }
        fn row_alignment() -> Int { alignment<Row<Byte>>() }
        fn row_stride() -> Int { stride<Row<Byte>>() }";
    let module = compile(source);
    for tested in [roundtrip(&module), module] {
        assert_eq!(run(tested.clone(), "unit_size"), 8);
        assert_eq!(run(tested.clone(), "row_size"), 32);
        assert_eq!(run(tested.clone(), "row_alignment"), 8);
        assert_eq!(run(tested, "row_stride"), 32);
    }
}

#[test]
fn nominal_unit_layout_is_known_for_every_marker_argument() {
    let module = compile("
        type Marker is ();
        type Kind<T> is ();
        fn layout<T>() -> Int { T.size + T.alignment + T.stride + T.bits }
        fn marker() -> Int { layout<Marker>() }
        fn generic_marker() -> Int { layout<Kind<Int>>() }
    ");
    for image in [roundtrip(&module), module] {
        for name in ["Marker", "Kind"] {
            let descriptor = image.types.iter()
                .find(|ty| image.get_string(ty.name) == Some(name)).unwrap();
            let layout = descriptor.declared_layout.unwrap();
            assert_eq!((layout.size, layout.alignment), (0, 1));
        }
        assert_eq!(run(image.clone(), "marker"), 1);
        assert_eq!(run(image, "generic_marker"), 1);
    }
}

#[test]
fn layout_intrinsics_respect_the_real_cfg_predicate_declaration() {
    use verum_vbc::{instruction::LayoutProperty, type_layout::query, types::TypeRef};

    let mut ast = Parser::new(include_str!("../../../core/meta/attribute.vr"))
        .parse_module()
        .unwrap();
    ast.items.retain(|item| matches!(&item.kind, verum_ast::ItemKind::Module(m) if m.items.is_none())
        || matches!(&item.kind, verum_ast::ItemKind::Type(decl) if decl.name.as_str() == "CfgPredicate"));
    // Standalone VBC codegen has no implicit prelude. Select the real
    // allocation type, including its qualified identity and parameters.
    let mut memory = Parser::new(include_str!("../../../core/base/memory.vr"))
        .parse_module()
        .unwrap();
    memory.items.retain(|item| match &item.kind {
        verum_ast::ItemKind::Module(m) => m.items.is_none(),
        verum_ast::ItemKind::Type(decl) => decl.name.as_str() == "Heap",
        _ => false,
    });
    let import = Parser::new("mount core.base.memory.{Heap};")
        .parse_module()
        .unwrap();
    drop(ast.items.splice(1..1, import.items));
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&[&memory, &ast]).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_module_items(&ast).unwrap();
    let module = codegen.finalize_module().unwrap();
    for image in [roundtrip(&module), module] {
        let descriptor = image
            .types
            .iter()
            .find(|ty| image.get_string(ty.name) == Some("CfgPredicate"))
            .unwrap();
        assert_eq!(descriptor.variants.len(), 5);
        let ty = TypeRef::Concrete(descriptor.id);
        assert_eq!(query(&image, &ty, LayoutProperty::Size), Some(24));
        assert_eq!(query(&image, &ty, LayoutProperty::Alignment), Some(8));
    }
}

#[test]
fn layout_intrinsics_keep_tagged_payloads_in_declared_slots() {
    let source = "
        type Nested is { a: Int, b: Int, c: Int, d: Int };
        @repr(UInt8) type Choice is Atom(Text) | Pair { left: Nested, right: Int };
        fn layout<T>() -> Int { T.size + T.alignment + T.stride }
        fn probe() -> Int { layout<Choice>() }
        fn direct() -> Int { Choice.size }";
    let module = compile(source);
    for image in [roundtrip(&module), module] {
        assert_eq!(run(image.clone(), "direct"), 24);
        assert_eq!(run(image, "probe"), 24 + 8 + 24);
    }
}

#[test]
fn layout_intrinsics_bound_the_unsigned_tag_before_publication() {
    let declaration = |repr: &str, count: usize| {
        let variants = (0..count)
            .map(|i| format!("Case{i}(Int)"))
            .collect::<verum_common::List<_>>()
            .join(" | ");
        format!("@repr({repr}) type Choice is {variants};")
    };
    for (repr, count) in [("UInt8", 256), ("u16", 257), ("UInt32", 2)] {
        let image = roundtrip(&compile(&declaration(repr, count)));
        let ty = image
            .types
            .iter()
            .find(|t| image.get_string(t.name) == Some("Choice"))
            .unwrap();
        assert_eq!(ty.variants.last().unwrap().tag as usize, count - 1);
        assert_eq!(ty.declared_layout.unwrap().size, 16);
    }
    let source = declaration("UInt8", 257);
    let ast = Parser::new(&source).parse_module().unwrap();
    let error = VbcCodegen::new()
        .compile_module(&ast)
        .expect_err("257 distinct byte tags");
    assert!(
        error
            .to_string()
            .contains("variant tag 256 exceeds the declared 8-bit discriminant"),
        "{error}"
    );
    assert!(error.span.is_some());
}

#[test]
fn layout_intrinsics_require_one_supported_repr_and_an_exact_owner() {
    use verum_vbc::{instruction::LayoutProperty, type_layout::query, types::TypeRef};

    for repr in [
        "@repr(C)",
        "@repr(UInt64)",
        "@repr(Int8)",
        "@repr(UInt8) @align(32)",
        "@repr(UInt8) @repr(UInt8)",
        "@repr(UInt8, packed)",
        "@repr(other.UInt8)",
    ] {
        let module = roundtrip(&compile(&format!(
            "{repr} type Choice is Left(Int) | Right(Int);"
        )));
        let ty = module
            .types
            .iter()
            .find(|t| module.get_string(t.name) == Some("Choice"))
            .unwrap();
        assert!(ty.declared_layout.is_none(), "{repr}");
    }

    let mut module = roundtrip(&compile(
        "
        @repr(UInt8) type Choice is Left(Int) | Right(Int);
        @repr(C) type Other is EmptySlot(Int) | DataSlot(Int);",
    ));
    let first = module
        .types
        .iter()
        .find(|t| module.get_string(t.name) == Some("Choice"))
        .unwrap();
    let (name, id) = (first.name, first.id);
    let other_slot = module
        .types
        .iter()
        .position(|t| module.get_string(t.name) == Some("Other"))
        .unwrap();
    let other_owner = module.strings.intern("foreign");
    let other = &mut module.types[other_slot];
    assert!(other.declared_layout.is_none());
    other.name = name;
    other.origin_module = Some(other_owner);
    let absent = other.id;
    assert_ne!(absent, id);
    assert_eq!(
        query(&module, &TypeRef::Concrete(id), LayoutProperty::Size),
        Some(16)
    );
    assert_eq!(
        query(&module, &TypeRef::Concrete(absent), LayoutProperty::Size),
        None
    );
}

#[test]
fn explicitly_aligned_unit_requires_its_own_layout_proof() {
    let module = compile("@align(32) type Aligned is (); fn probe() -> Int { Aligned.alignment }");
    for image in [roundtrip(&module), module] {
        let marker = image.types.iter()
            .find(|ty| image.get_string(ty.name) == Some("Aligned")).unwrap();
        assert!(marker.declared_layout.is_none());
        let probe = image.find_function_by_name("probe").unwrap();
        let error = Interpreter::new(Arc::new(image)).execute_function(probe).unwrap_err();
        assert!(error.to_string().contains("unresolved declared type layout"), "{error}");
    }
}

#[test]
fn explicit_sum_representations_do_not_inherit_the_default_layout() {
    for attribute in ["@repr(C)", "@repr(UInt8)", "@align(32)"] {
        let source = format!(
            "{attribute} type Choice is First | Second(Int);
             fn size<T>() -> Int {{ T.size }} fn probe() -> Int {{ size<Choice>() }}"
        );
        let module = roundtrip(&compile(&source));
        let descriptor = module.types.iter()
            .find(|ty| module.get_string(ty.name) == Some("Choice")).unwrap();
        assert!(descriptor.declared_layout.is_none(), "{attribute}");
        let probe = module.find_function_by_name("probe").unwrap();
        let error = Interpreter::new(Arc::new(module))
            .execute_function(probe).expect_err("no layout for this representation");
        assert!(error.to_string().contains("unresolved declared type layout"), "{attribute}: {error}");
    }
}

#[test]
fn tuple_variant_arity_must_fit_its_wire_descriptor() {
    let fields = std::iter::repeat_n("Int", 256).collect::<verum_common::List<_>>().join(",");
    let source = format!("type Choice is Empty | Wide({fields});");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    let error = VbcCodegen::new().compile_module(&ast).expect_err("unrepresentable arity");
    assert!(error.to_string().contains("exceeds 255 payload slots"), "{error}");
}

#[test]
fn nominal_byte_does_not_acquire_primitive_layout_by_spelling() {
    let module = compile(
        "type Byte is { first: Int, second: Int }; fn size<T>() -> Int { T.size } fn direct() -> Int { Byte.size } fn probe() -> Int { size<Byte>() }",
    );
    assert_eq!(run(module.clone(), "direct"), 16);
    assert_eq!(run(roundtrip(&module), "probe"), 16);
}

#[test]
fn record_and_c_layout_facts_survive_wire_without_changing_slot_extent() {
    let module = roundtrip(&compile(
        "type Triple is { x: Int, y: Int, z: Int }; @repr(C) type Pair is { x: Byte, y: Int32 };",
    ));
    for (name, declared, slots) in [("Triple", 24, 24), ("Pair", 8, 16)] {
        let descriptor = module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some(name))
            .unwrap();
        assert_eq!(descriptor.declared_layout.unwrap().size, declared);
        assert_eq!(descriptor.size, slots);
    }
}

#[test]
fn missing_nominal_layout_is_unknown_even_when_object_extent_is_known() {
    let mut module = compile(
        "type Cell is { value: Int }; fn size<T>() -> Int { T.size } fn probe() -> Int { size<Cell>() }",
    );
    let descriptor = module
        .types
        .iter_mut()
        .find(|ty| ty.declared_layout.is_some())
        .unwrap();
    let id = descriptor.id;
    descriptor.declared_layout = None;
    assert_eq!(
        verum_vbc::type_layout::query(
            &module,
            &verum_vbc::types::TypeRef::Concrete(id),
            verum_vbc::instruction::LayoutProperty::Size
        ),
        None
    );
    let id = module.find_function_by_name("probe").unwrap();
    assert!(
        Interpreter::new(Arc::new(module))
            .execute_function(id)
            .is_err()
    );
}

#[test]
fn concrete_array_and_reference_witnesses_use_shared_layout_constants() {
    for (ty, expected) in [
        ("[Byte; 5]", 5),
        ("&Byte", 16),
        ("&checked Byte", 16),
        ("&unsafe Byte", 8),
        ("&[Byte]", 32),
    ] {
        let source = format!(
            "type Shape is {ty}; fn size<T>() -> Int {{ T.size }} fn probe() -> Int {{ size<Shape>() }}"
        );
        assert_eq!(run(roundtrip(&compile(&source)), "probe"), expected, "{ty}");
    }
}

#[test]
fn imported_calls_keep_each_declaring_nominal_layout_in_both_orders() {
    use verum_common::Map;
    use verum_vbc::module::FunctionId;
    let alpha = roundtrip(&compile(
        "module alpha; type Payload is { a: Int, b: Int, c: Int }; fn alpha_size<T>() -> Int { T.size } fn alpha_probe() -> Int { alpha_size<Payload>() }",
    ));
    let beta = roundtrip(&compile(
        "module beta; type Payload is { a: Int }; fn beta_size<T>() -> Int { T.size } fn beta_probe() -> Int { beta_size<Payload>() }",
    ));
    for modules in [[&alpha, &beta], [&beta, &alpha]] {
        let mut codegen = VbcCodegen::new();
        for module in modules {
            codegen.import_archive_module_types(module);
        }
        for (index, module) in modules.into_iter().enumerate() {
            let mapping: Map<_, _> = module
                .functions
                .iter()
                .enumerate()
                .map(|(i, function)| {
                    (
                        function.id.0,
                        FunctionId(7000 + 100 * index as u32 + i as u32),
                    )
                })
                .collect();
            assert!(codegen.merge_archive_function_bodies(module, &mapping.into()) > 0);
        }
        let module = roundtrip(&codegen.finalize_module_from_state().unwrap());
        assert_eq!(run(module.clone(), "alpha.alpha_probe"), 24);
        assert_eq!(run(module, "beta.beta_probe"), 8);
    }
}

#[test]
fn typed_query_roundtrip_keeps_nested_identity_and_following_instructions() {
    use verum_vbc::{
        bytecode::{decode_instructions, encode_instruction},
        instruction::{Instruction, LayoutProperty, Reg},
        types::{TypeId, TypeParamId, TypeRef},
    };
    let query = Instruction::TypeLayout {
        dst: Reg(301),
        property: LayoutProperty::Stride,
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Instantiated {
                base: TypeId(7001),
                args: vec![TypeRef::Generic(TypeParamId(0x8000))],
            }),
            length: 17,
        },
    };
    let mut bytes = Vec::new();
    encode_instruction(&query, &mut bytes);
    encode_instruction(&Instruction::Ret { value: Reg(301) }, &mut bytes);
    assert_eq!(
        decode_instructions(&bytes).unwrap(),
        [query, Instruction::Ret { value: Reg(301) }]
    );
    bytes[4] = 7; // wide destination follows two-byte extended header.
    assert!(decode_instructions(&bytes).is_err());
}

#[test]
fn queries_do_not_hide_later_calls_from_mono_or_reachability() {
    use verum_vbc::mono::{InstantiationGraph, discover_call_instantiations, monomorphize_minimal};
    let mut module = roundtrip(&compile(
        "fn inner<T>() -> Int { T.size } fn outer<T>() -> Int { let n = T.size; n + inner<Byte>() } fn probe() -> Int { outer<Int>() } fn unreachable() -> Int { 99 }",
    ));
    let probe = module.find_function_by_name("probe").unwrap();
    // Reachability consumes the decoded cache supplied by the compilation pipeline.
    for function in &mut module.functions {
        function.instructions = Some(
            verum_vbc::bytecode::decode_instructions(
                &module.bytecode[function.bytecode_offset as usize
                    ..(function.bytecode_offset + function.bytecode_length) as usize],
            )
            .unwrap(),
        );
    }
    let roots = verum_vbc::reachability::analyze_with_roots(&module, &[probe.0]).unwrap();
    for name in ["inner", "outer", "probe"] {
        assert!(
            roots
                .reachable_ids
                .contains(&module.find_function_by_name(name).unwrap().0),
            "{name}"
        );
    }
    assert!(
        !roots
            .reachable_ids
            .contains(&module.find_function_by_name("unreachable").unwrap().0)
    );
    let mut graph = InstantiationGraph::new();
    for function in &mut module.functions {
        function.is_generic = !function.type_params.is_empty();
    }
    for function in &module.functions {
        let instructions = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[function.bytecode_offset as usize
                ..(function.bytecode_offset + function.bytecode_length) as usize],
        )
        .unwrap();
        discover_call_instantiations(&module, &instructions, function.func_id_base, &mut graph)
            .unwrap();
    }
    let mono = monomorphize_minimal(module, &graph).unwrap().module;
    assert_eq!(run(mono, "probe"), 9);
}

#[test]
fn parenthesized_reference_queries_share_the_declaration_authority() {
    for (source, expected) in [
        ("fn probe() -> Int { (&checked Byte).size }", 16),
        ("fn probe() -> Int { (&[Byte]).size }", 32),
        (
            "fn size<T>() -> Int { (&T).size } fn probe() -> Int { size<Byte>() }",
            16,
        ),
        (
            "fn size<T>() -> Int { (&T).size } type Shape is [Byte]; fn probe() -> Int { size<Shape>() }",
            32,
        ),
    ] {
        assert_eq!(run(compile(source), "probe"), expected, "{source}");
    }
}

#[test]
fn ordinary_value_field_named_size_is_not_a_layout_query() {
    assert_eq!(
        run(
            compile(
                "type Cell is { size: Int }; fn probe() -> Int { let cell = Cell { size: 37 }; cell.size }"
            ),
            "probe"
        ),
        37
    );
}

#[test]
fn reference_alias_arguments_retain_their_layout_in_nested_frames() {
    for (ty, expected) in [
        ("&Byte", 16),
        ("&checked Byte", 16),
        ("&unsafe Byte", 8),
        ("&[Byte]", 32),
    ] {
        let source = format!(
            "type Shape is {ty}; fn size<T>() -> Int {{ T.size }} fn outer<U>() -> Int {{ size<U>() }} fn probe() -> Int {{ outer<Shape>() }}"
        );
        assert_eq!(run(roundtrip(&compile(&source)), "probe"), expected, "{ty}");
    }
}

#[test]
fn layout_queries_refuse_extent_overflow_and_invalid_alignment() {
    use verum_vbc::{
        instruction::LayoutProperty,
        types::{TypeId, TypeRef},
    };
    let mut module = compile("type Cell is { value: Int };");
    let array = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::BYTE)),
        length: u64::MAX,
    };
    assert_eq!(
        verum_vbc::type_layout::query(&module, &array, LayoutProperty::Size),
        None
    );
    let descriptor = module
        .types
        .iter_mut()
        .find(|ty| ty.declared_layout.is_some())
        .unwrap();
    descriptor.declared_layout.as_mut().unwrap().alignment = 3;
    let ty = TypeRef::Concrete(descriptor.id);
    assert_eq!(
        verum_vbc::type_layout::query(&module, &ty, LayoutProperty::Stride),
        None
    );
}

#[test]
fn lexical_value_bindings_shadow_type_properties_independent_of_case() {
    for source in [
        "type Cell is { size: Int }; fn probe() -> Int { let Cell = Cell { size: 37 }; Cell.size }",
        "type Cell is { size: Int }; fn get(Cell: Cell) -> Int { Cell.size } fn probe() -> Int { get(Cell { size: 37 }) }",
        "type Cell is { size: Int }; fn get(Cell: &Cell) -> Int { Cell.size } fn probe() -> Int { let item = Cell { size: 37 }; get(&item) }",
        "type Cell is { size: Int }; fn probe() -> Int { let Cell = Cell { size: 37 }; (Cell).size }",
        "type Cell is { size: Int }; fn probe() -> Int { let Cell = Cell { size: 37 }; (&Cell).size }",
        "type Cell is { size: Int }; fn probe() -> Int { let Cell = Cell { size: 37 }; let result = { let Cell = Cell { size: 11 }; Cell.size }; Cell.size + result - 11 }",
    ] {
        let module = compile(source);
        assert_eq!(run(roundtrip(&module), "probe"), 37, "{source}");
    }
}

#[test]
fn declaration_properties_remain_available_to_constant_layouts() {
    for (source, expected) in [
        ("type Cell is { first: Int, second: Int }; type Shape is [Byte; Cell.size]; fn probe() -> Int { Shape.size }", 16),
        ("type Cell is { first: Int, second: Int }; const CAP: Int = Cell.size; type Shape is [Byte; CAP]; fn probe() -> Int { Shape.size }", 16),
        ("type Shape is [Byte; Int.size]; fn probe() -> Int { Shape.size }", 8),
        ("const CAP: Int = UInt32.BITS; type Shape is [Byte; CAP]; fn probe() -> Int { Shape.size }", 32),
        ("const CAP: Int = Float64.BITS; type Shape is [Byte; CAP]; fn probe() -> Int { Shape.size }", 64),
    ] {
        assert_eq!(run(roundtrip(&compile(source)), "probe"), expected, "{source}");
    }
}

#[test]
fn primitive_spelling_value_binding_keeps_its_fields() {
    for property in ["size", "name", "bits", "id", "is_signed", "MIN", "MAX", "BITS"] {
        let source = format!(
            "type Cell is {{ {property}: Int }}; fn probe()->Int {{ let Int=Cell{{{property}:37}}; Int.{property} }}"
        );
        assert_eq!(run(roundtrip(&compile(&source)), "probe"), 37, "{property}");
    }
}

#[test]
fn fixed_numeric_fields_outrank_unrelated_bare_variants() {
    let source = "type Tag is MIN | MAX; fn probe() -> Int { Int.MIN }";
    assert_eq!(run(roundtrip(&compile(source)), "probe"), i64::MIN);
}

#[test]
fn declaration_properties_share_the_existing_nonlayout_route() {
    for (source, expected) in [
        ("fn probe()->Int { (Int).bits }", 64),
        ("fn probe()->Int { if Int.id==Int64.id {1} else {0} }", 1),
        ("fn probe()->Int { if (Int).name==\"Int\" {1} else {0} }", 1),
        ("fn probe()->Int { if (Int).is_signed {1} else {0} }", 1),
    ] {
        assert_eq!(
            run(roundtrip(&compile(source)), "probe"),
            expected,
            "{source}"
        );
    }
}

#[test]
fn qualified_property_receivers_preserve_declarations_and_value_roots() {
    for source in [
        "module alpha { type Cell is {a:Int,b:Int}; } module beta { type Cell is {a:Int}; } fn probe()->Int {alpha.Cell.size+beta.Cell.size}",
        "module beta { type Cell is {a:Int}; } module alpha { type Cell is {a:Int,b:Int}; } fn probe()->Int {alpha.Cell.size+beta.Cell.size}",
    ] {
        // A qualified layout query does not bypass the declaration's visibility.
        let ast = Parser::new(source).parse_module().expect("private source grammar");
        let error = VbcCodegen::new().compile_module(&ast)
            .expect_err("a parent cannot query a private child type");
        assert!(error.to_string().contains("alpha.Cell")
            && error.to_string().contains("inaccessible"), "{error}");
        let exported = source.replace("type Cell", "public type Cell");
        assert_eq!(run(roundtrip(&compile(&exported)), "probe"), 24, "{exported}");
    }
    assert_eq!(
        run(
            compile(
                "type Cell is {size:Int}; type Holder is {Cell:Cell}; fn probe()->Int {let alpha=Holder{Cell:Cell{size:37}}; alpha.Cell.size}"
            ),
            "probe"
        ),
        37
    );
}

#[test]
fn array_property_count_cycles_keep_the_constant_dependency_guard() {
    for source in ["const N: Int = ([Byte; N]).size; fn probe() { let bytes: [Byte; N] = [0; N]; }"]
    {
        let ast = Parser::new(source).parse_module().expect("source grammar");
        let error = VbcCodegen::new()
            .compile_module(&ast)
            .expect_err("cyclic count must be rejected");
        assert!(error.to_string().contains("cyclic constant"), "{error}");
    }
}

#[test]
fn reference_name_uses_the_existing_explicit_property_semantics() {
    use verum_ast::decl::FunctionBody;
    use verum_ast::expr::ExprKind;
    use verum_ast::ty::{Type, TypeKind};
    use verum_ast::{ItemKind, TypeProperty};
    use verum_common::{Heap, Maybe};
    let mut ast = Parser::new("fn probe()->Text {(&Int).name}")
        .parse_module()
        .expect("source grammar");
    let actual = VbcCodegen::new()
        .compile_module(&ast)
        .expect("field property");
    let ItemKind::Function(function) = &mut ast.items[0].kind else {
        panic!("function")
    };
    let Maybe::Some(FunctionBody::Block(block)) = &mut function.body else {
        panic!("block")
    };
    let Maybe::Some(expression) = &mut block.expr else {
        panic!("tail")
    };
    let ExprKind::Field { expr: base, .. } = &expression.kind else {
        panic!("field")
    };
    let ExprKind::Paren(reference) = &base.kind else {
        panic!("paren")
    };
    let ExprKind::Unary { expr: inner, .. } = &reference.kind else {
        panic!("reference")
    };
    let ExprKind::Path(path) = &inner.kind else {
        panic!("type path")
    };
    let ty = Type::new(
        TypeKind::Reference {
            inner: Heap::new(Type::new(TypeKind::Path(path.clone()), inner.span)),
            mutable: false,
        },
        reference.span,
    );
    expression.kind = ExprKind::TypeProperty {
        ty,
        property: TypeProperty::Name,
    };
    let explicit = VbcCodegen::new()
        .compile_module(&ast)
        .expect("explicit property");
    assert_eq!(actual.bytecode, explicit.bytecode);
    assert!(actual.strings.iter().eq(explicit.strings.iter()));
    for module in [&actual, &explicit] {
        let code = verum_vbc::bytecode::decode_instructions(&module.bytecode).unwrap();
        assert!(code.iter().any(|op| matches!(op, verum_vbc::Instruction::TypeInspect { .. })));
        assert!(!code.iter().any(|op| matches!(op, verum_vbc::Instruction::CloneTyped { .. })));
    }
}

#[test]
fn a_value_field_named_like_a_query_keeps_its_copy_boundary() {
    let source = r#"type Entry is {name:Text}; fn label(entry:Entry)->Text {entry.name}
        fn probe()->Int { let entry=Entry{name:"item"}; if label(entry)=="item" {37} else {0} }"#;
    let module = compile(source);
    let code = verum_vbc::bytecode::decode_instructions(&module.bytecode).unwrap();
    assert!(code.iter().any(|op| matches!(op, verum_vbc::Instruction::CloneTyped { .. })));
    assert!(!code.iter().any(|op| matches!(op, verum_vbc::Instruction::TypeInspect { .. })));
    assert_eq!(run(roundtrip(&module), "probe"), 37);
}

#[test]
fn imported_layout_constant_keeps_its_declaring_type_and_ignores_caller_values() {
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy};
    for reverse in [false, true] {
        for local_shadow in [false, true] {
            for caller_first in [false, true] {
                let alpha = Parser::new("module alpha; public type Cell is {a:Int,b:Int}; public const SIZE:Int=Cell.size;")
                .parse_module().expect("alpha");
                let beta = Parser::new("module beta; public type Cell is {a:Int};")
                    .parse_module()
                    .expect("beta");
                let source = format!(
                    "module caller; fn probe()->Int {{ {} let bytes:[Byte;alpha.SIZE]=[0;alpha.SIZE]; bytes.len() }}",
                    if local_shadow { "let Cell=7;" } else { "" }
                );
                let caller = Parser::new(&source).parse_module().expect("caller");
                let modules = if reverse {
                    vec![&beta, &alpha, &caller]
                } else {
                    vec![&alpha, &beta, &caller]
                };
                let mut codegen = VbcCodegen::with_config(CodegenConfig::new("main"));
                codegen
                    .collect_unit_declarations(&modules)
                    .expect("collect declarations");
                let mut body_order = modules.clone();
                if caller_first {
                    body_order.rotate_right(1);
                }
                codegen
                    .compile_unit_items(&body_order, ItemFailurePolicy::Strict)
                    .expect("compile source");
                let module = roundtrip(&codegen.finalize_module().expect("finalize"));
                let size = module
                    .functions
                    .iter()
                    .find(|function| module.get_string(function.name) == Some("alpha.SIZE"))
                    .expect("exact alpha constant");
                assert_eq!(
                    size.intrinsic_name.and_then(|id| module.get_string(id)),
                    Some("__const_val_16"),
                    "reverse={reverse}, local_shadow={local_shadow}, caller_first={caller_first}"
                );
                let entry = module
                    .find_function_by_name("caller.probe")
                    .expect("caller probe");
                let value = Interpreter::new(Arc::new(module))
                    .execute_function(entry)
                    .expect("execute array count");
                assert_eq!(
                    value.as_i64(),
                    16,
                    "reverse={reverse}, local_shadow={local_shadow}, caller_first={caller_first}"
                );
            }
        }
    }
}

#[test]
fn generic_associated_property_keeps_its_projection_through_wire() {
    use verum_vbc::instruction::{Instruction, LayoutProperty};
    use verum_vbc::types::{CbgrTier, Mutability, TypeParamId, TypeRef};
    for (operand, wrapped) in [("T.Item", false), ("(&unsafe T.Item)", true)] {
        let source = format!(
            "type Source is protocol {{type Item;}}; fn measure<T:Source>()->Int {{{operand}.size}}"
        );
        let module = roundtrip(&compile(&source));
        let function = module
            .functions
            .iter()
            .find(|f| module.get_string(f.name) == Some("measure"))
            .expect("measure");
        let projection = TypeRef::AssociatedProjection {
            qualifier: None, args: Vec::new(),
            base: Box::new(TypeRef::Generic(TypeParamId(0))),
            assoc: "Item".into(),
        };
        let expected = if wrapped {
            TypeRef::Reference {
                inner: Box::new(projection),
                tier: CbgrTier::Tier2,
                mutability: Mutability::Immutable,
            }
        } else {
            projection
        };
        let start = function.bytecode_offset as usize;
        let instructions = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + function.bytecode_length as usize],
        )
        .expect("decode");
        assert!(instructions.iter().any(|instruction|matches!(instruction,Instruction::TypeLayout{type_ref,property:LayoutProperty::Size,..} if type_ref==&expected)),"{operand}: {instructions:?}");
    }
}

#[test]
fn concrete_self_associated_property_uses_its_declared_binding() {
    for operand in ["Self.Item", "(&unsafe Self.Item)"] {
        let source = format!(
            "type Source is protocol {{type Item;}}; type Cell is {{value:Int}}; implement Source for Cell {{type Item=Int; fn measure(&self)->Int {{{operand}.size}} }} fn probe()->Int {{Cell{{value:7}}.measure()}}"
        );
        assert_eq!(run(roundtrip(&compile(&source)), "probe"), 8, "{operand}");
    }
}

#[test]
fn value_root_does_not_become_a_generic_projection() {
    for source in [
        "type Payload is {size:Int}; type Cell is {Item:Payload}; fn measure<T>()->Int {let T=Cell{Item:Payload{size:37}}; T.Item.size} fn probe()->Int {measure<Byte>()}",
        "type Payload is {size:Int}; type Cell is {Item:Payload}; fn measure<T>(T:Cell)->Int {T.Item.size} fn probe()->Int {measure<Byte>(Cell{Item:Payload{size:37}})}",
    ] {
        assert_eq!(run(roundtrip(&compile(source)), "probe"), 37, "{source}");
    }
}

#[test]
fn module_alias_layout_property_preserves_exact_declared_owner() {
    for source in [
        "module alpha {public type Cell is {size:Bool};} mount alpha as short; fn probe()->Int {short.Cell.size}",
        "mount alpha as short; module alpha {public type Cell is {size:Bool};} fn probe()->Int {short.Cell.size}",
    ] {
        assert_eq!(run(roundtrip(&compile(source)), "probe"), 8, "{source}");
    }
}

#[test]
fn module_alias_layout_property_preserves_value_root() {
    let source = "module alpha {public type Cell is {size:Bool};} mount alpha as short; type Value is {size:Int}; type Holder is {Cell:Value}; fn probe()->Int {let short=Holder{Cell:Value{size:37}}; short.Cell.size}";
    assert_eq!(run(roundtrip(&compile(source)), "probe"), 37);
}

#[test]
fn module_alias_publication_does_not_export_nested_leaves() {
    for source in [
        "module alpha {module child {public type Cell is {a:Int};}} module beta {module child {public type Cell is {a:Int,b:Int};}} mount child as short;",
        "module beta {module child {public type Cell is {a:Int,b:Int};}} module alpha {module child {public type Cell is {a:Int};}} mount child as short;",
    ] {
        let ast = Parser::new(source).parse_module().expect("source grammar");
        let mut codegen = VbcCodegen::new();
        codegen.compile_module(&ast).expect("compile declarations");
        let probe = Parser::new("short.Cell.size").parse_expr().expect("property grammar");
        let error = codegen.compile_expr(&probe).expect_err("a nested child has no bare namespace binding");
        let message = error.to_string();
        assert!(message.contains("mount `child`") && message.contains("mounted as `short`"), "{source}: {message}");
    }
}

#[test]
fn a_file_owned_alias_resolves_its_own_child_without_exporting_to_other_owners() {
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy};
    let alpha = Parser::new("module alpha; module child {public type Cell is {a:Int};} mount child as short; fn probe()->Int {short.Cell.size}")
        .parse_module().expect("file source grammar");
    let mut codegen = VbcCodegen::new();
    let module = codegen.compile_module(&alpha).expect("owner-local child alias");
    assert_eq!(codegen.source_mount_binding("alpha", "short").flatten().map(|path| path.as_str()),
        Some("alpha.child"));
    assert_eq!(run(roundtrip(&module), "alpha.probe"), 8);

    let beta = Parser::new("module beta; fn probe()->Int {short.Cell.size}")
        .parse_module().expect("foreign source grammar");
    for modules in [[&alpha, &beta], [&beta, &alpha]] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        codegen.collect_unit_declarations(&modules).expect("source declarations");
        codegen.resolve_pending_imports();
        let error = codegen.compile_unit_items(&modules, ItemFailurePolicy::Strict)
            .expect_err("a private file alias cannot become a foreign binding");
        assert!(error.to_string().contains("short"), "{error}");
    }
}

#[test]
fn value_self_fields_never_become_associated_type_properties() {
    for property in ["size", "name", "bits", "id", "is_signed"] {
        for operand in [format!("self.{property}"), format!("(self).{property}"), format!("self.inner.{property}")] {
            let source = format!("type Payload is {{ {property}: Int }}; type Cell is {{ {property}: Int, inner: Payload }}; implement Cell {{ fn read(&self)->Int {{ {operand} }} }} fn probe()->Int {{ Cell{{ {property}:37, inner:Payload{{{property}:37}} }}.read() }}");
            assert_eq!(run(roundtrip(&compile(&source)), "probe"), 37, "{operand}");
        }
    }
    let source = r#"type Config is {name:Text}; type Inner is {config:Config}; type Cell is {inner:Inner}; implement Cell {fn name(&self)->Text {self.inner.config.name}} fn probe()->Int {let cell=Cell{inner:Inner{config:Config{name:"root"}}}; assert_eq(cell.name(),"root");37}"#;
    assert_eq!(run(roundtrip(&compile(source)), "probe"), 37);
}

#[test]
fn signedness_uses_the_active_callers_type_and_returns_a_boolean() {
    use verum_vbc::{instruction::LayoutProperty, types::{TypeParamId, TypeRef}};
    let module = compile(r#"
        type Positive is UInt64;
        type Change is Int8;
        type Record is { value: Int };
        fn signed<T>() -> Bool { T.is_signed }
        fn forward<U>() -> Bool { signed<U>() }
        fn probe() -> Int {
            if !forward<Int>() || !forward<Change>() || !forward<Float>() || !forward<ISize>() { return 0; }
            if forward<Positive>() || forward<Byte>() || forward<Record>() || forward<USize>() { return 0; }
            1
        }
    "#);
    assert_eq!(run(roundtrip(&module), "probe"), 1);
    assert_eq!(verum_vbc::type_layout::query(&module, &TypeRef::Generic(TypeParamId(77)),
        LayoutProperty::IsSigned), None);
}
