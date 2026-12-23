//! T5399: diagnose only contradictions proved by the selected operation.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

const DECL: &str = r#"unsafe fn transfer<S, D>(value: S) -> D { @intrinsic("bitcast", value) }"#;

fn errors(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("source grammar");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("example");
    let mut errors = List::new();
    let setup = checker.with_prepared_module(&module, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&module));
    });
    errors.extend(setup);
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|e| format!("{} {e}", e.to_diagnostic().code().unwrap_or("unclassified")).into())
        .collect()
}

#[test]
fn explicit_and_contextually_inferred_widths_must_agree() {
    for value in ["transfer<Int32,UInt64>(x)", "transfer(x)"] {
        let got = errors(&format!(
            "{DECL} fn convert(x:Int32)->UInt64 {{ unsafe {{ {value} }} }}"
        ));
        assert!(
            got.iter().any(|e| e.starts_with("E0444 ")
                && e.contains("equal scalar widths")
                && e.contains("Int32")
                && e.contains("UInt64")),
            "{value}: {got:?}"
        );
    }
}

#[test]
fn equal_widths_unresolved_witnesses_and_homonyms_are_preserved() {
    for program in [
        "fn convert(x:Float32)->UInt32 { unsafe { transfer<Float32,UInt32>(x) } }",
        "fn convert(x:Int64)->UInt64 { unsafe { transfer(x) } }",
        "unsafe fn relay<S,D>(x:S)->D { transfer<S,D>(x) }",
        "fn bitcast(x:Int32)->UInt64 {8u64} fn convert(x:Int32)->UInt64 {bitcast(x)}",
    ] {
        let got = errors(&format!("{DECL} {program}"));
        assert!(got.is_empty(), "{program}: {got:?}");
    }
}

#[test]
fn argument_and_unsafe_errors_take_priority() {
    for (program, code) in [
        (
            "fn convert(x:Int32)->UInt64 { unsafe { transfer<Int32,UInt64>(true) } }",
            "E400 ",
        ),
        (
            "fn convert(x:Int32)->UInt64 { transfer<Int32,UInt64>(x) }",
            "E707 ",
        ),
    ] {
        let got = errors(&format!("{DECL} {program}"));
        assert!(
            got.iter().any(|e| e.starts_with(code)) && !got.iter().any(|e| e.starts_with("E0444 ")),
            "{program}: {got:?}"
        );
    }
}

#[test]
fn representation_evidence_cannot_be_inferred_from_storage_size() {
    let transfer = r#"fn move_bits<S, D>(x:S) -> D { @intrinsic("transmute", x) }"#;
    for (source, target) in [
        ("Int", "Bool"),
        ("Char", "UInt32"),
        ("Float64", "UInt32"),
        ("&Int", "Int"),
        ("Int", "*const Int"),
        ("(Int,Int)", "Int128"),
        ("Text", "Int"),
    ] {
        let got = errors(&format!(
            "{transfer} fn convert(x:{source}) -> {target} {{ move_bits(x) }}"
        ));
        assert!(
            got.iter().any(|e| e.starts_with("E0444 ")),
            "{source} to {target}: {got:?}"
        );
    }
    for body in [
        "fn numeric(x:Float32) -> UInt32 { move_bits(x) }",
        "fn forward<S,D>(x:S) -> D { move_bits<S,D>(x) }",
        "fn transmute(x:Text) -> Int { 42 } fn convert(x:Text) -> Int { transmute(x) }",
    ] {
        let got = errors(&format!("{transfer} {body}"));
        assert!(got.is_empty(), "{body}: {got:?}");
    }
}

#[test]
fn fixed_ieee_results_do_not_need_context() {
    let got = errors(
        r#"
        fn narrow(bits: UInt32) -> UInt32 {
            let f = @intrinsic("f32_from_bits", bits);
            let u = @vbc(f32_to_bits, f);
            u
        }
        fn wide(bits: UInt64) -> UInt64 {
            let f = @vbc(f64_from_bits, bits);
            let u = @intrinsic("f64_to_bits", f);
            u
        }
        fn literal() -> Float { @intrinsic("f64_from_bits", 17) }
        fn explicit_narrow(x: Float) -> UInt32 { @intrinsic("f64_to_bits", x) as UInt32 }
        fn shadow() -> Int { f64_to_bits(2) }
        fn f64_to_bits(x: Int) -> Int { x + 3 }
        "#,
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn fixed_ieee_widths_reject_wrong_operands_results_and_arity() {
    let mut accepted = List::new();
    for source in [
        r#"fn bad(x: UInt32) -> Float { @intrinsic("f64_from_bits", x) }"#,
        r#"fn bad(x: UInt64) -> Float32 { @vbc(f32_from_bits, x) }"#,
        r#"fn bad(x: Int64) -> Float { @intrinsic("f64_from_bits", x) }"#,
        r#"fn bad(x: Float32) -> UInt64 { @intrinsic("f64_to_bits", x) }"#,
        r#"fn bad(x: Float) -> UInt32 { @vbc(f32_to_bits, x) }"#,
        r#"fn bad(x: Float) -> UInt32 { @intrinsic("f64_to_bits", x) }"#,
        r#"fn bad(x: Float) { let y: UInt32 = @intrinsic("f64_to_bits", x); }"#,
        r#"fn bad() -> Float { @intrinsic("f64_from_bits", 1u32) }"#,
        r#"fn bad(x: UInt32) -> Bool { @intrinsic("f32_from_bits", x) }"#,
        r#"fn bad(x: UInt64) -> Float { @intrinsic("f64_from_bits", x, x) }"#,
        r#"fn bad() -> UInt32 { @vbc(f32_to_bits) }"#,
        r#"fn bad() -> Float { @intrinsic("f64_from_bits", missing) }"#,
    ] {
        let got = errors(source);
        if got.is_empty() {
            accepted.push(source);
        }
    }
    assert!(accepted.is_empty(), "accepted {accepted:?}");
}

#[test]
fn fixed_scalar_prototypes_are_checked_before_body_analysis() {
    for (op, declaration) in [
        ("f64_to_bits", "float_to_bits_double(x: Float64) -> Int64"),
        ("f32_to_bits", "float_to_bits_single(x: Float) -> Int"),
        ("f64_to_bits", "encode(x: Float32) -> UInt64"),
        ("f32_to_bits", "encode(x: Float32) -> UInt64"),
        ("f32_to_bits", "encode(x: Float32) -> Int32"),
        ("f64_from_bits", "decode(x: UInt32) -> Float64"),
        ("f64_from_bits", "decode(x: Int64) -> Float64"),
        ("f32_from_bits", "decode(x: Int32) -> Float32"),
        ("f32_from_bits", "decode(x: UInt32) -> Float64"),
        ("f32_from_bits", "decode(x: UInt64) -> Float32"),
        ("f64_from_bits", "decode(x: UInt64) -> Float32"),
        ("f64_to_bits", "encode() -> UInt64"),
        ("f32_from_bits", "decode(x: UInt32, y: UInt32) -> Float32"),
        ("f64_to_bits", "encode(x: Float64)"),
        ("f32_to_bits", "encode<T>(x: T) -> UInt32"),
    ] {
        let source = format!(r#"@intrinsic("{op}") fn {declaration};"#);
        let module = Parser::new(&source).parse_module().expect("declaration");
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path("example");
        let got = checker.prepare_module_declarations(&module);
        assert!(
            matches!(got.as_slice(), [error]
            if error.to_diagnostic().code() == Some("E0444")
            && error.to_string().contains(op)),
            "{source}: {got:?}"
        );
        let verum_ast::ItemKind::Function(function) = &module.items[0].kind else {
            unreachable!()
        };
        let issue = checker
            .register_intrinsic_function(function, op)
            .expect_err("invalid opcode alias");
        assert_eq!(issue.to_diagnostic().code(), Some("E0444"), "{issue}");
    }
}

#[test]
fn fixed_scalar_aliases_accept_declared_widths_and_explicit_conversion() {
    let got = errors(
        r#"
        @intrinsic("f32_from_bits") fn decode32(x: UInt32) -> Float32;
        @intrinsic("f32_to_bits") fn encode32(x: Float32) -> UInt32;
        @intrinsic("f64_from_bits") fn decode64(x: UInt64) -> Float64;
        @intrinsic("f64_to_bits") fn encode64(x: Float) -> UInt64;
        @intrinsic("f32_from_bits") fn short32(x: U32) -> F32;
        @intrinsic("f64_to_bits") fn short64(x: Float) -> U64;
        fn round32(x: UInt32) -> UInt32 { encode32(decode32(x)) }
        fn round64(x: UInt64) -> UInt64 { encode64(decode64(x)) }
        fn signed(x: Float) -> Int64 { encode64(x) as Int64 }
        fn f64_to_bits(x: Float) -> Int { 42 }
    "#,
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn fixed_scalar_operations_require_a_value_from_a_borrowed_variant() {
    for (operation, field, output) in [
        ("f64_to_bits", "Float64", "UInt64"),
        ("f32_to_bits", "Float32", "UInt32"),
        ("f64_from_bits", "UInt64", "Float64"),
        ("f32_from_bits", "UInt32", "Float32"),
    ] {
        let source = |operand: &str| {
            format!(
                r#"
            type Parameter is Empty | Payload({field});
            fn convert(p: &Parameter, fallback: {output}) -> {output} {{
                match p {{
                    Payload(x) => {{
                        let result: {output} = @intrinsic("{operation}", {operand});
                        result
                    }}
                    Empty => fallback,
                }}
            }}
        "#
            )
        };
        let bad = errors(&source("x"));
        assert!(
            matches!(bad.as_slice(), [issue] if issue.starts_with("E0444 ")
            && issue.contains("found `&")),
            "{operation}: {bad:?}"
        );
        let good = errors(&source("*x"));
        assert!(good.is_empty(), "{operation}: {good:?}");
    }
}

#[test]
fn disassembly_requires_a_module_slot_and_produces_text() {
    for source in [
        "type FunctionId is U32; fn inspect(id: FunctionId) -> Text { @vbc(DEBUG_DISASSEMBLE, id) }",
        "type FunctionId is UInt32; fn inspect(id: FunctionId) -> Text { @vbc(DEBUG_DISASSEMBLE, id) }",
        r#"@intrinsic("DEBUG_DISASSEMBLE") fn inspect(id: U32) -> Text;"#,
    ] {
        let got = errors(source);
        assert!(got.is_empty(), "{source}: {got:?}");
    }
    for source in [
        "fn inspect(id: Int) -> Text { @vbc(DEBUG_DISASSEMBLE, id) }",
        "fn inspect(id: I32) -> Text { @vbc(DEBUG_DISASSEMBLE, id) }",
        "type NotASlot is { id: U32 }; fn inspect(id: NotASlot) -> Text { @vbc(DEBUG_DISASSEMBLE, id) }",
        "fn inspect(id: U32) -> U32 { @vbc(DEBUG_DISASSEMBLE, id) }",
        r#"@intrinsic("DEBUG_DISASSEMBLE") fn inspect(id: U64) -> Text;"#,
        r#"@intrinsic("DEBUG_DISASSEMBLE") fn inspect(id: U32) -> Bool;"#,
    ] {
        let got = errors(source);
        assert!(
            got.iter().any(|issue| issue.starts_with("E0444 ")),
            "{source}: {got:?}"
        );
    }
}
