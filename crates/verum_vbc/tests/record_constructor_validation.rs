//! Regression tests for `T2191`: reject unknown or non-record named record
//! constructors (in static initializers and local expressions) with a spanned
//! diagnostic instead of emitting an anonymous `New { type_id: 0 }` object,
//! while keeping declared records, generic aliases, record-shaped variants,
//! and record updates valid through wire round-trip and Tier-0 execution.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile_source(source: &str, bootstrap: bool) -> Result<VbcModule, String> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("grammar-valid Verum source");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("t2191").with_validation());
    let res = if bootstrap {
        codegen.collect_unit_declarations(&[&ast]).and_then(|_| {
            codegen
                .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .and_then(|_| codegen.finalize_module_from_state())
        })
    } else {
        codegen.compile_module(&ast)
    };
    res.map_err(|e| format!("{e:?}"))
}

fn roundtrip_and_run(source: &str, entry: &str) -> i64 {
    let module = compile_source(source, false).expect("valid source must compile");
    let bytes = serialize_module(&module).expect("serialize");
    let wire = deserialize_module_validated(&bytes).expect("validated wire deserialize");
    let id = wire
        .find_function_by_name(entry)
        .or_else(|| wire.find_function_by_name(&format!("t2191.{entry}")))
        .expect("entry function");
    let mut interp = Interpreter::new(Arc::new(wire));
    interp.run_global_ctors().expect("global ctors");
    interp.execute_function(id).expect("execute").as_i64()
}

#[test]
fn rejects_unknown_named_record_constructor_in_statics_and_locals() {
    let cases = [
        // Exact T2191 static forms: immutable, mutable, explicit @thread_local.
        r#"
type Cell is { value: Int };
static BROKEN: Cell = Missing { value: 7 };
fn probe() -> Int { 31 }
"#,
        r#"
type Cell is { value: Int };
static mut BROKEN: Cell = Missing { value: 7 };
fn probe() -> Int { 31 }
"#,
        r#"
type Cell is { value: Int };
@thread_local
static BROKEN: Cell = Missing { value: 7 };
fn probe() -> Int { 31 }
"#,
        // Local expression.
        r#"
fn probe() -> Int {
    let x = Missing { value: 7 };
    x.value
}
"#,
    ];

    for (idx, src) in cases.iter().enumerate() {
        let ordinary = compile_source(src, false);
        assert!(
            ordinary.is_err(),
            "case {idx} (ordinary): unknown constructor `Missing` must be rejected, got Ok"
        );
        let err_msg = ordinary.unwrap_err();
        assert!(
            err_msg.contains("span: Some("),
            "case {idx} (ordinary): expected spanned diagnostic, got: {err_msg}"
        );

        let bootstrap = compile_source(src, true);
        assert!(
            bootstrap.is_err(),
            "case {idx} (bootstrap): unknown constructor `Missing` must be rejected, got Ok"
        );
    }
}

#[test]
fn rejects_non_record_nominals_and_non_record_variants_with_record_syntax() {
    let cases = [
        // Protocol constructed with record syntax.
        r#"
type Proto is protocol {};
fn probe() -> Int {
    let _ = Proto {};
    1
}
"#,
        // Sum type constructed with record syntax.
        r#"
type Sum is A | B;
fn probe() -> Int {
    let _ = Sum {};
    1
}
"#,
        // Unit type constructed with record syntax.
        r#"
type Marker is ();
fn probe() -> Int {
    let _ = Marker {};
    1
}
"#,
        // Tuple variant constructed with record syntax.
        r#"
type Choice is Wrap(Int) | Empty;
fn probe() -> Int {
    let _ = Choice.Wrap { _0: 7 };
    1
}
"#,
        // Unit variant constructed with record syntax.
        r#"
type Choice is Wrap(Int) | Empty;
fn probe() -> Int {
    let _ = Choice.Empty {};
    1
}
"#,
    ];

    for (idx, src) in cases.iter().enumerate() {
        assert!(
            compile_source(src, false).is_err(),
            "case {idx}: non-record nominal/variant constructor must be rejected"
        );
    }
}

#[test]
fn preserves_declared_records_generic_aliases_record_variants_and_updates_through_wire() {
    let source = r#"
type Cell is { value: Int };
type Pair<T> is { first: T, second: T };
type IntPair is Pair<Int>;
type Shape is
    | Unit
    | Rect { w: Int, h: Int };

static BASE: Cell = Cell { value: 10 };

fn probe() -> Int {
    let updated = Cell { value: BASE.value + 5, ..BASE };
    let pair = IntPair { first: 2, second: 3 };
    let s1 = Shape.Rect { h: 4, w: 7 };
    let s2 = Rect { w: 2, h: 6 };
    let a1 = match s1 {
        Shape.Rect { w, h } => w * h,
        Shape.Unit => 0,
    };
    let a2 = match s2 {
        Shape.Rect { w, h } => w * h,
        Shape.Unit => 0,
    };
    updated.value + pair.first * pair.second + a1 + a2
}
"#;
    // 15 + 6 + 28 + 12 = 61
    assert_eq!(roundtrip_and_run(source, "probe"), 61);
}
