use verum_fast_parser::Parser;
use verum_types::TypeChecker;
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module, interpreter::Interpreter,
    serialize::serialize_module,
};

fn checked(source: &str) -> Result<verum_ast::Module, verum_common::Text> {
    let mut ast = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    let mut errors = checker.prepare_module_declarations(&ast);
    errors.extend(
        ast.items
            .iter()
            .filter_map(|item| checker.check_item(item).err()),
    );
    errors.extend(checker.take_deferred_errors());
    if !errors.is_empty() || !checker.diagnostic_sources().is_empty() {
        return Err(format!("{errors:?} {:?}", checker.diagnostic_sources()).into());
    }
    checker.commit_resolved_call_targets(&mut ast);
    Ok(ast)
}

#[test]
fn checked_intrinsics_keep_exact_generic_layouts_on_the_wire() {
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

    let ast = checked(source).unwrap();
    let original = VbcCodegen::new().compile_module(&ast).unwrap();
    let module = deserialize_module(&serialize_module(&original).unwrap()).unwrap();
    for image in [original, module] {
        let probes = [
            ("intrinsic_probe", 22),
            ("property_probe", 16),
            ("direct_probe", 16),
            ("vbc_probe", 16),
        ];
        let ids =
            probes.map(|(name, expected)| (image.find_function_by_name(name).unwrap(), expected));
        let mut interpreter = Interpreter::try_new_validated(image.into()).unwrap();
        for (id, expected) in ids {
            assert_eq!(
                interpreter
                    .execute_function(id)
                    .unwrap()
                    .try_as_i64()
                    .unwrap(),
                expected
            );
        }
    }
}

#[test]
fn bits_checks_the_alias_target_and_rejects_non_numeric_declarations() {
    for scalar in [
        "Int", "UInt8", "Int8", "UInt16", "Int16", "Int32", "UInt32", "Int64", "UInt64", "UInt128",
        "Int128", "USize", "ISize", "Byte", "Bool", "Char", "Float", "Float32", "Float64", "i32",
        "f32", "u64",
    ] {
        let source = format!("type Alias is {scalar}; fn bits()->Int {{ Alias.bits }}");
        checked(&source).unwrap_or_else(|e| panic!("{scalar}: {e}"));
    }
    checked("type A is UInt16; type B is A; fn bits()->Int { B.bits }").unwrap();
    checked("type A is Float32; fn bits()->Int { A.bits }").unwrap();
    for source in [
        "type Note is Text; fn bits()->Int { Note.bits }",
        "type A is { size:Int }; type B is A; fn bits()->Int { B.bits }",
    ] {
        let diagnostic = checked(source).unwrap_err();
        assert!(diagnostic.as_str().contains("E428"), "{diagnostic}");
    }
}

#[test]
fn generic_queries_rebind_to_the_execution_target_after_archive_roundtrip() {
    use std::sync::Arc;
    use verum_vbc::target::TargetCapabilities;

    let source = include_str!("../../verum_vbc/tests/fixtures/target_capabilities.vr");
    let ast = checked(source).unwrap();
    let original = VbcCodegen::new().compile_module(&ast).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&original).unwrap(),
    )
    .unwrap();
    for module in [original, restored] {
        let module = Arc::new(module);
        for max_atomic_bits in [0, 32, 64, 128] {
            let mut facts = TargetCapabilities {
                triple: "test-unknown-none".into(),
                max_atomic_bits,
                layout: verum_vbc::target_layout::TargetLayout::new(
                    (4, 4), (4, 4), [1, 2, 4, 8, 16], [4, 8], 1,
                ).unwrap(),
                features: Default::default(),
            };
            facts.features.insert("test-enabled".into(), true);
            facts.features.insert("test-disabled".into(), false);
            let target = Arc::new(facts);
            for (name, expected) in [
                ("narrow", max_atomic_bits >= 8),
                ("word", max_atomic_bits >= 32),
                ("wide", max_atomic_bits >= 64),
                ("too_wide", false),
                ("record", false),
                ("enabled", true),
                ("disabled", false),
                ("unknown", false),
            ] {
                let id = module.find_function_by_name(name).unwrap();
                let mut vm = Interpreter::new(module.clone());
                vm.state.config.target_capabilities = Some(target.clone());
                let value = vm
                    .execute_function(id)
                    .unwrap_or_else(|error| panic!("{name}: {error}"));
                assert_eq!(
                    value.try_as_bool(),
                    Some(expected),
                    "{name} with atomic limit {max_atomic_bits}"
                );
            }
        }
    }
}

#[test]
fn missing_machine_is_not_a_portable_execution_request() {
    use verum_compiler::{CompilerOptions, Session};
    let bad = Session::new(CompilerOptions::default().with_target("mystery64-unknown-none"));
    assert!(bad.execution_target().is_err());

    let session = Session::new(CompilerOptions::default());
    let implicit = session.declaration_layout().unwrap().unwrap();
    let mut options = CompilerOptions::default().with_target("thumbv7em-none-eabihf");
    options.target_cpu = Some("cortex-m4".into());
    let explicit = Session::new(options);
    #[cfg(not(feature = "aot"))]
    {
        assert_eq!(implicit, verum_vbc::target_layout::TargetLayout::VBC);
        assert!(session.execution_target().unwrap().is_none());
        assert!(explicit.declaration_layout().unwrap().is_none());
        assert!(explicit.execution_target().is_err());
    }
    #[cfg(feature = "aot")]
    {
        assert_eq!(implicit, session.execution_target().unwrap().unwrap().layout);
        let selected = explicit.declaration_layout().unwrap().unwrap();
        assert_eq!(selected.pointer_bits(), 32);
        assert_eq!(selected, explicit.execution_target().unwrap().unwrap().layout);
    }
}
