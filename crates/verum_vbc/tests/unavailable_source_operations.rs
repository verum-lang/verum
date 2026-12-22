//! A successful archive write may include unavailable calls. Distinguish the
//! lexical source module from the archive group and reject invented results.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    ArchiveBuilder,
    bytecode::decode_instructions,
    codegen::{
        CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen, context::UnavailableOperation,
    },
    instruction::Instruction,
    interpreter::{Interpreter, InterpreterError},
    module::VbcModule,
};

fn lower(
    source: &str,
    strict: bool,
) -> Result<(VbcModule, List<UnavailableOperation>), CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut config = CodegenConfig::new("application");
    if strict {
        config = config.with_strict_codegen();
    }
    let mut codegen = VbcCodegen::with_config(config);
    codegen.register_stdlib_intrinsics();
    codegen.collect_unit_declarations(&[&ast])?;
    codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
    let module = codegen.finalize_module_from_state()?;
    Ok((
        module,
        std::mem::take(&mut codegen.ctx_mut().unavailable_operations),
    ))
}

const PROBE: &str = r#"
module application.sample;
fn first(value: Int) -> Int { @builtin_unglue(value) }
fn second(value: Int) -> Int { @builtin_unglue(value) }
fn missing() -> Int { @intrinsic("unavailable.test.operation") }
fn ordinary() -> Int { 42 }
"#;

#[test]
fn every_site_survives_warning_deduplication_and_missing_meta_cannot_return_nil() {
    // Deliberately lower an unchecked AST. There is no evidence for Glue in
    // this input. No tier may recover a value of the annotated return type.
    let (module, sites) = lower(PROBE, false).unwrap();
    assert_eq!(sites.len(), 3, "{sites:?}");
    let mut offsets: List<_> = sites.iter().map(|site| site.offset as usize).collect();
    offsets.sort_unstable();
    assert_eq!(
        offsets,
        PROBE
            .match_indices('@')
            .map(|(i, _)| i)
            .collect::<List<_>>()
    );
    assert!(
        sites
            .iter()
            .all(|site| site.module.as_str() == "application.sample")
    );
    assert_eq!(
        sites
            .iter()
            .filter(|site| site.operation.as_str() == "@builtin_unglue")
            .count(),
        2
    );
    assert!(
        sites
            .iter()
            .any(|site| site.operation.as_str() == r#"@intrinsic("unavailable.test.operation")"#)
    );
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module("application", &module, &[]).unwrap();
    let stored = builder.finish().load_module_by_index(0).unwrap();
    for module in [module, stored] {
        let module = Arc::new(module);
        let id = |name: &str| {
            module
                .find_function_by_name(&format!("application.sample.{name}"))
                .unwrap()
        };
        let value = Interpreter::new(module.clone())
            .execute_function(id("ordinary"))
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(42));
        for name in ["first", "second"] {
            let function = module.functions.iter().find(|f| f.id == id(name)).unwrap();
            let start = function.bytecode_offset as usize;
            let body = decode_instructions(
                &module.bytecode[start..start + function.bytecode_length as usize],
            )
            .unwrap();
            assert!(
                body.iter()
                    .any(|op| matches!(op, Instruction::Panic { .. })),
                "{body:?}"
            );
            let err = Interpreter::new(module.clone())
                .call(id(name), &[verum_vbc::value::Value::from_i64(42)])
                .unwrap_err();
            assert!(
                matches!(&err,InterpreterError::Panic{message} if message.contains("@builtin_unglue")),
                "{err:?}"
            );
        }
    }
}

#[test]
fn foreign_glue_is_an_ordinary_value_and_cannot_authorize_builtin_elimination() {
    let source = r#"
        module application.foreign;
        type Glue is { inner: Int };
        fn unglue(value: Glue) -> Int { value.inner }
        fn run() -> Int { unglue(Glue { inner: 37 }) }
    "#;
    let forged = source.replace("unglue(Glue {", "@builtin_unglue(Glue {");
    let error = lower(&forged, true).unwrap_err();
    assert!(
        matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::UndefinedFunction(message)
            if message == "@builtin_unglue requires a checked Glue graph"),
        "{error:?}"
    );
    let (ordinary, sites) = lower(source, true).unwrap();
    assert!(sites.is_empty(), "{sites:?}");
    let (unsupported, sites) = lower(&forged, false).unwrap();
    assert_eq!(sites.len(), 1, "{sites:?}");
    assert_eq!(sites[0].module.as_str(), "application.foreign");
    assert_eq!(sites[0].operation.as_str(), "@builtin_unglue");
    for (module, expected) in [(ordinary, Some(37)), (unsupported, None)] {
        let mut builder = ArchiveBuilder::new().with_compression();
        builder.add_module("application", &module, &[]).unwrap();
        let stored = builder.finish().load_module_by_index(0).unwrap();
        for image in [module, stored] {
            let run = image
                .find_function_by_name("application.foreign.run")
                .unwrap();
            let result = Interpreter::new(image.into()).execute_function(run);
            if let Some(value) = expected {
                assert_eq!(result.unwrap().try_as_i64(), Some(value));
            } else {
                assert!(matches!(result, Err(InterpreterError::Panic { message })
                    if message.contains("@builtin_unglue")));
            }
        }
    }
}

#[test]
fn strict_compilation_rejects_an_open_namespace_without_a_lowering() {
    let err = lower("fn probe() -> Int { @builtin_missing_lowering(42) }", true).unwrap_err();
    assert!(
        err.to_string().contains("@builtin_missing_lowering"),
        "{err:?}"
    );
}

#[test]
fn ordinary_bodies_have_no_unavailable_operations() {
    let (_, sites) = lower("fn sample() -> Int { 42 }", true).unwrap();
    assert!(sites.is_empty());
}

#[test]
fn numeric_transfers_retain_both_witnesses_after_archive_round_trip() {
    let source = r#"module application.sample;
        fn encode(x:Float) -> UInt64 { @intrinsic("transmute", x) }
        fn decode(x:UInt64) -> Float { @intrinsic("transmute", x) }
        fn bits() -> UInt64 { encode(1.0) }
        fn number() -> Float { decode(4607182418800017408u64) }
        fn transmute(x:Int) -> Int { x + 7 }
        fn ordinary() -> Int { transmute(35) }
    "#;
    let (module, sites) = lower(source, true).unwrap();
    assert!(sites.is_empty());
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module("application", &module, &[]).unwrap();
    let stored = builder.finish().load_module_by_index(0).unwrap();
    for module in [module, stored] {
        let module = Arc::new(module);
        let execute = |name: &str| {
            let id = module
                .find_function_by_name(&format!("application.sample.{name}"))
                .unwrap();
            Interpreter::new(module.clone())
                .execute_function(id)
                .unwrap()
        };
        assert_eq!(execute("bits").try_as_i64(), Some(1.0_f64.to_bits() as i64));
        assert_eq!(execute("number").try_as_f64(), Some(1.0));
        assert_eq!(execute("ordinary").try_as_i64(), Some(42));
    }
}

#[test]
fn numeric_transfers_refuse_width_and_carrier_mismatches_in_both_modes() {
    for (input, output) in [("Float32", "UInt64"), ("Int", "Bool"), ("&Int", "UInt64")] {
        let source =
            format!(r#"fn convert(x:{input}) -> {output} {{ @intrinsic("transmute", x) }}"#);
        for strict in [false, true] {
            let err = lower(&source, strict).unwrap_err();
            assert!(
                err.to_string().contains("bitcast requires"),
                "{source}: {err:?}"
            );
        }
    }
}

#[test]
fn malformed_intrinsic_operands_are_rejected_even_in_permissive_lowering() {
    for operand in ["", "42", "key"] {
        let source = format!("fn probe(key: Text) -> Int {{ @intrinsic({operand}) }}");
        for strict in [false, true] {
            let err = lower(&source, strict)
                .err()
                .expect("an invalid operation cannot produce Nil");
            assert!(err.to_string().contains("@intrinsic"), "{err:?}");
            let span = err.span.expect("invalid operation location");
            let located = &source[span.start as usize..span.end as usize];
            assert_eq!(
                located,
                if operand.is_empty() {
                    "@intrinsic()"
                } else {
                    operand
                }
            );
        }
    }
}

#[test]
fn strict_lowering_requires_a_registered_intrinsic_at_the_call() {
    let source = r#"fn probe() -> Int { @intrinsic("unavailable.test.operation") }"#;
    let err = lower(source, true)
        .err()
        .expect("strict codegen must refuse an unregistered key");
    let message = err.to_string();
    assert!(
        message.contains("unavailable.test.operation") && message.contains("registry"),
        "{err:?}"
    );
    let span = err.span.expect("unknown operation location");
    assert_eq!(
        &source[span.start as usize..span.end as usize],
        r#"@intrinsic("unavailable.test.operation")"#
    );
    let (_, sites) = lower(source, false).unwrap();
    assert_eq!(sites.len(), 1);
    assert_eq!(
        sites[0].operation.as_str(),
        r#"@intrinsic("unavailable.test.operation")"#
    );
    for strict in [false, true] {
        let (module, sites) = lower(
            r#"module application.sample; fn probe() -> Float { @intrinsic("sqrt_f64", 9.0) }"#,
            strict,
        )
        .unwrap();
        assert!(sites.is_empty());
        let id = module
            .find_function_by_name("application.sample.probe")
            .unwrap();
        let value = Interpreter::new(Arc::new(module))
            .execute_function(id)
            .unwrap();
        assert_eq!(value.try_as_f64(), Some(3.0));
    }
}

#[test]
fn unchecked_scalars_cannot_become_an_empty_glue_family() {
    for face in ["@builtin_i0", "@builtin_i1", "0"] {
        let source = format!(
            "fn forge(v: Int) -> Int {{ let g = @builtin_glue_empty({face}, v, v, v); @builtin_unglue(g) }}"
        );
        let error = lower(&source, true).unwrap_err();
        assert!(error.to_string().contains("builtin_glue_empty"), "{error}");
    }
}

#[test]
fn empty_glue_checks_the_actual_result_of_a_base_call() {
    let valid = r#"
        module application.graph;
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        fn project(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>,make:fn()->Int)->Int {
            let g = @builtin_glue_empty(@builtin_i0,t,e,make());
            @builtin_unglue(g)
        }
    "#;
    let (_, sites) = lower(valid, true).unwrap();
    assert!(sites.is_empty(), "{sites:?}");
    let wrong = valid.replace("make:fn()->Int", "make:fn()->Bool");
    let error = lower(&wrong, true).unwrap_err();
    assert!(error.to_string().contains("builtin_glue_empty"), "{error}");
}

#[test]
fn declared_runtime_limits_survive_strict_lowering_without_matching_panic_text() {
    let source = r#"
module application.sample;
@stub_runtime(SOURCE_OPERATION)
fn limited() -> Int { panic("use another runtime") }
@stub_runtime
fn advisory() -> Int { 73 }
fn ordinary() -> Int { panic("OTHER is not implemented in this runtime") }
"#;
    for strict in [true, false] {
        let (_, sites) = lower(source, strict).unwrap();
        assert_eq!(sites.len(), 1, "{sites:?}");
        let site = &sites[0];
        assert_eq!(site.operation.as_str(), "SOURCE_OPERATION");
        assert!(site.function.ends_with("limited"), "{site:?}");
        assert_eq!(site.offset as usize, source.find("limited").unwrap());
    }
}
