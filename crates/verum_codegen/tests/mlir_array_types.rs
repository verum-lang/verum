//! Preserve source sequence types through the MLIR dialect boundary.
use verum_ast::{FileId, Type, TypeKind};
use verum_codegen::mlir::{
    GpuTarget, MlirCodegen, MlirConfig, MlirContext, VerumType, dialect::TypeTranslator,
};
use verum_common::{Heap, List};
use verum_fast_parser::{Parser, VerumParser};
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    serialize::serialize_module,
    types::{
        MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES, TypeDescriptor, TypeId, TypeKind as VbcTypeKind,
        TypeRef,
    },
};

fn parse(source: &str) -> Type {
    VerumParser::new()
        .parse_type_str(source, FileId::new(0))
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"))
}

#[test]
fn fixed_arrays_slices_and_lists_round_trip_as_distinct_mlir_types() {
    let owner = MlirContext::new().unwrap();
    let translator = TypeTranslator::new(owner.context());
    for (source, expected) in [
        ("[Float; 49]", "!llvm.array<49 x f64>"),
        ("[Float; 7]", "!llvm.array<7 x f64>"),
        ("[Float; 0]", "!llvm.array<0 x f64>"),
        ("[Float; 5 * (3 + 2)]", "!llvm.array<25 x f64>"),
        ("[Byte; 4294967296]", "!llvm.array<4294967296 x ui8>"),
        ("[[Float; 7]; 3]", "!llvm.array<3 x array<7 x f64>>"),
        ("[Float]", "memref<?xf64>"),
        ("[[Float; 7]]", "memref<?x7xf64>"),
        ("List<Float>", "!llvm.ptr"),
    ] {
        let translated = translator.translate(&parse(source)).unwrap();
        let mlir = translator.to_mlir_type(&translated).unwrap();
        assert_eq!(mlir.to_string(), expected, "{source}");
        assert_eq!(owner.parse_type(&mlir.to_string()).unwrap(), mlir);
    }

    // Brackets in a type argument initially parse as a const expression.
    // A List has a pointer ABI but retains its actual element declaration.
    for (source, expected) in [
        ("List<[Float; 7]>", "!llvm.array<7 x f64>"),
        ("List<[Float]>", "memref<?xf64>"),
    ] {
        let VerumType::List(list) = translator.translate(&parse(source)).unwrap() else {
            panic!("lost List in {source}");
        };
        assert_eq!(
            translator.to_mlir_type(&list.element).unwrap().to_string(),
            expected
        );
    }
}

#[test]
fn unknown_or_invalid_extents_cannot_become_empty_or_dynamic_arrays() {
    let owner = MlirContext::new().unwrap();
    let translator = TypeTranslator::new(owner.context());
    for source in [
        "[Float; _]",
        "[Float; n]",
        "[Float; true]",
        "[Float; -1]",
        "[Float; 9223372036854775807 + 1]",
        "[Float; 1 / 0]",
        "List<[Float; n]>",
        "[[Int; 0 - 1]; 2]",
    ] {
        let error = translator.translate(&parse(source)).unwrap_err();
        assert!(
            error.to_string().contains("array extent"),
            "{source}: {error}"
        );
    }
    let mut missing = parse("[Int; 1]");
    let TypeKind::Array { size, .. } = &mut missing.kind else {
        unreachable!()
    };
    *size = None;
    let error = translator.translate(&missing).unwrap_err();
    assert!(
        error.to_string().contains("missing array extent"),
        "{error}"
    );
}

#[test]
fn sequence_types_share_vbc_depth_and_component_limits() {
    let owner = MlirContext::new().unwrap();
    let translator = TypeTranslator::new(owner.context());
    let nested = |n| format!("{}Float{}", "List<".repeat(n), ">".repeat(n));
    translator
        .translate(&parse(&nested(MAX_TYPE_REF_DEPTH - 1)))
        .unwrap();
    let error = translator
        .translate(&parse(&nested(MAX_TYPE_REF_DEPTH)))
        .unwrap_err();
    assert!(error.to_string().contains("depth limit"), "{error}");

    let mut wide = parse("(Int, Float)");
    let TypeKind::Tuple(items) = &mut wide.kind else {
        unreachable!()
    };
    items.resize(MAX_TYPE_REF_NODES - 1, Type::int(wide.span));
    translator.translate(&wide).unwrap();
    let row = Type::new(TypeKind::Slice(Heap::new(wide)), Default::default());
    let error = translator.translate(&row).unwrap_err();
    assert!(error.to_string().contains("component limit"), "{error}");
}

#[test]
fn gpu_scalar_entry_checks_both_sequence_declarations_and_abi_slots() {
    let ast = Parser::new("@device(gpu) fn echo(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let mut wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    let index = wire
        .functions
        .iter()
        .position(|function| function.is_gpu_only)
        .unwrap();
    let owner = MlirContext::new().unwrap();
    let mut codegen = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    codegen.lower_vbc_module(&wire, GpuTarget::Cuda).unwrap();
    codegen.verify().unwrap();

    let int = TypeRef::Concrete(TypeId::INT);
    let alias = TypeId(TypeId::FIRST_USER);
    wire.types.push(TypeDescriptor {
        id: alias,
        kind: VbcTypeKind::Alias,
        alias_target: Some(int.clone()),
        ..Default::default()
    });
    wire.functions[index].semantic_params = Some(List::from_single(Some(TypeRef::Concrete(alias))));
    wire.functions[index].semantic_return = Some(TypeRef::Concrete(alias));
    codegen.lower_vbc_module(&wire, GpuTarget::Cuda).unwrap();

    for aggregate in [
        TypeRef::Array {
            element: Heap::new(int.clone()),
            length: 7,
        },
        TypeRef::Slice(Heap::new(int.clone())),
        TypeRef::Instantiated {
            base: TypeId::LIST,
            args: [int.clone()].into(),
        },
    ] {
        for (parameter, semantic) in [(true, false), (true, true), (false, false), (false, true)] {
            let mut changed = wire.clone();
            let function = &mut changed.functions[index];
            match (parameter, semantic) {
                (true, false) => function.params[0].type_ref = aggregate.clone(),
                (true, true) => {
                    function.semantic_params = Some(List::from_single(Some(aggregate.clone())))
                }
                (false, false) => function.return_type = aggregate.clone(),
                (false, true) => function.semantic_return = Some(aggregate.clone()),
            }
            let error = codegen
                .lower_vbc_module(&changed, GpuTarget::Cuda)
                .unwrap_err()
                .to_string();
            let slot = if parameter {
                "parameter type at r0"
            } else {
                "return type"
            };
            assert!(error.contains("echo") && error.contains(slot), "{error}");
            assert!(codegen.module().is_err());
        }
    }
}
