//! T1602: direct affine return transfers its slot before lexical exit cleanup.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use std::sync::Arc;
use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
mount core.base.result.Result;
type Count is { value: Int };
type affine Watch is { counter: &mut Count, digit: Int };
implement Drop for Watch {
    fn drop(&mut self) { self.counter.value = self.counter.value * 10 + self.digit; }
}
"#;
fn compile(body: &str, bootstrap: bool) -> Result<VbcModule, Text> {
    let source = format!("{DECLARATIONS}\n{body}");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("return_transfer"));
    canonical_drop::initialize(&mut codegen);
    static RESULT: std::sync::OnceLock<VbcModule> = std::sync::OnceLock::new();
    let result = RESULT.get_or_init(|| {
        let unit = selected_stdlib::nominal_declaration("base/result.vr", "Result", 1);
        VbcCodegen::with_config(CodegenConfig::new("core.base.result"))
            .compile_module(&unit).expect("canonical Result declaration")
    });
    codegen.import_archive_module_types(result);
    if bootstrap {
        codegen
            .collect_unit_declarations(&[&ast])
            .map_err(|e| Text::from(e.to_string()))?;
        codegen
            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .map_err(|e| Text::from(e.to_string()))?;
        codegen
            .finalize_module_from_state()
            .map_err(|e| Text::from(e.to_string()))
    } else {
        codegen
            .compile_additional_module(&ast)
            .map_err(|e| Text::from(e.to_string()))
    }
}
fn run(body: &str, bootstrap: bool) -> i64 {
    let module = compile(body, bootstrap).expect("source lowering");
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    let mut answer = None;
    for module in [module, wire] {
        let probe = module.find_function_by_name("return_transfer.probe").unwrap();
        let result = Interpreter::new(Arc::new(module))
            .execute_function(probe).expect("execution").as_i64();
        if let Some(answer) = answer { assert_eq!(result, answer, "wire result"); }
        answer = Some(result);
    }
    answer.unwrap()
}

#[test]
fn direct_return_cleans_other_locals_before_the_caller_receives_ownership() {
    let source = r#"
fn make(counter: &mut Count) -> Watch {
    let first: Watch = Watch { counter, digit: 1 };
    let returned: Watch = Watch { counter, digit: 3 };
    let last: Watch = Watch { counter, digit: 2 };
    return returned;
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let received: Watch = make(&mut counter); if counter.value != 21 { return counter.value; } }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 213, "bootstrap={bootstrap}");
    }
}

#[test]
fn early_return_preserves_the_untaken_branch_and_cleans_nested_shadowed_bindings() {
    for flag in ["true", "false"] {
        let source = format!(
            r#"
fn make(counter: &mut Count, flag: Bool) -> Watch {{
    let held: Watch = Watch {{ counter, digit: 1 }};
    {{
        let held: Watch = Watch {{ counter, digit: 2 }};
        if flag {{
            let returned: Watch = Watch {{ counter, digit: 3 }};
            return returned;
        }}
    }}
    let returned: Watch = Watch {{ counter, digit: 3 }};
    return returned;
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{ let received: Watch = make(&mut counter, {flag}); if counter.value != 21 {{ return counter.value; }} }}
    counter.value
}}
"#
        );
        assert_eq!(run(&source, false), 213, "flag={flag}");
    }
}

#[test]
fn scalar_and_unit_returns_release_live_affine_locals_in_reverse_order() {
    let source = r#"
fn release(counter: &mut Count, early: Bool) -> Bool {
    let held: Watch = Watch { counter, digit: 1 };
    {
        let held: Watch = Watch { counter, digit: 2 };
        if early { return true; }
    }
    false
}
fn release_unit(counter: &mut Count) {
    let held: Watch = Watch { counter, digit: 3 };
    return;
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    release(&mut counter, true);
    release(&mut counter, false);
    release_unit(&mut counter);
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 21213, "bootstrap={bootstrap}");
    }
}

#[test]
fn residual_return_releases_owners_on_the_propagating_edge() {
    let source = r#"
fn source(fail: Bool) -> Result<Int, Int> {
    if fail { Result.Err(7) } else { Result.Ok(8) }
}
fn guarded(counter: &mut Count, fail: Bool) -> Result<Int, Int> {
    let held: Watch = Watch { counter, digit: 4 };
    let value = source(fail)?;
    if counter.value != 4 { return Result.Err(99); }
    Result.Ok(value)
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    let first = match guarded(&mut counter, true) { Result.Err(e) => e, _ => 0 };
    let second = match guarded(&mut counter, false) { Result.Ok(v) => v, _ => 0 };
    counter.value * 100 + first * 10 + second
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 4478, "bootstrap={bootstrap}");
    }
}

#[test]
fn residual_defers_precede_cleanup_in_each_exited_scope() {
    let source = r#"
fn missing() -> Result<Int, Int> { Result.Err(9) }
fn guarded(counter: &mut Count) -> Result<Int, Int> {
    let outer: Watch = Watch { counter, digit: 1 };
    defer { counter.value = counter.value * 10 + 2; }
    {
        let inner: Watch = Watch { counter, digit: 3 };
        errdefer { counter.value = counter.value * 10 + 4; }
        let value = missing()?;
    }
    Result.Ok(0)
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    let result = guarded(&mut counter);
    counter.value
}
"#;
    assert_eq!(run(source, true), 4321);
}

#[test]
fn returned_moved_local_and_explicit_drop_keep_one_obligation() {
    let source = r#"
fn make(counter: &mut Count) -> Watch {
    let original: Watch = Watch { counter, digit: 4 };
    let returned = original;
    return returned;
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let received: Watch = make(&mut counter); if counter.value != 0 { return 99; } drop(received); }
    counter.value
}
"#;
    assert_eq!(run(source, false), 4);
}

#[test]
fn unsupported_affine_result_origins_refuse_in_both_source_routes() {
    for body in [
        "fn make(counter: &mut Count) -> Watch { let value: Watch = Watch { counter, digit: 1 }; defer { counter.value = 99; } return value; }",
        "fn make(a: Watch, b: Watch, flag: Bool) -> Watch { return if flag { a } else { b }; }",
        "fn make(value: Watch) -> Watch { let ref borrowed = value; return borrowed; }",
        "fn make(value: Watch) -> Watch { let whole @ Watch { counter, digit } = value; return whole; }",
    ] {
        for bootstrap in [false, true] {
            let error = compile(body, bootstrap)
                .err()
                .expect("unproven affine result must not gain cleanup authority");
            assert!(
                error.contains("affine return") && error.contains("direct local"),
                "{body}: {error}"
            );
        }
    }
}

#[test]
fn an_owned_parameter_is_transferred_to_the_returned_slot_exactly_once() {
    let source = r#"
fn forward(value: Watch) -> Watch { return value; }
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let original = Watch { counter: &mut counter, digit: 7 };
        let received = forward(original);
        if counter.value != 0 { return 99; }
        drop(received);
    }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 7);
    }
}

#[test]
fn borrowed_pattern_aliases_do_not_own_the_return_edges_cleanup() {
    for (shape, make, pattern) in [
        ("(T)", "(Watch { counter, digit: 1 })", "($REF first)"),
        ("{ value: T }", "{ value: Watch { counter, digit: 1 } }", "{ value: $REF first }"),
    ] {
        for permission in ["ref", "ref mut"] {
            let source = r#"
type Slot<T> is None | Some$SHAPE;
fn make(counter: &mut Count) -> Watch {
    let mut slot = Slot.Some$MAKE;
    if let Slot.Some$PATTERN = slot {
        if first.digit != 1 { panic("wrong borrowed payload"); }
        let returned = Watch { counter, digit: 2 };
        return returned;
    }
    panic("missing payload")
}

fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let received = make(&mut counter);
        if counter.value != 1 { return 99; }
        drop(received);
    }
    counter.value
}
"#
                .replace("$SHAPE", shape).replace("$MAKE", make)
                .replace("$PATTERN", pattern).replace("$REF", permission);
            for bootstrap in [false, true] {
                assert_eq!(run(&source, bootstrap), 12, "{shape}, {permission}, {bootstrap}");
            }
        }
    }
}

#[test]
fn unrestricted_owned_values_are_cleaned_on_early_and_normal_returns() {
    let source = r#"
type Payload is { counter: &mut Count };
implement Drop for Payload {
    fn drop(&mut self) { self.counter.value = self.counter.value * 10 + 3; }
}
fn release(counter: &mut Count, early: Bool) -> Bool {
    let payload = Payload { counter };
    if early { return true; }
    false
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    release(&mut counter, true);
    release(&mut counter, false);
    counter.value
}
"#;
    for bootstrap in [false, true] { assert_eq!(run(source, bootstrap), 33); }
}

#[test]
fn mixed_explicit_and_implicit_parameter_handoffs_retire_only_the_other_owner() {
    for body in [
        "if early { return first; }; second",
        "if early {} else { return second; }; first",
        "if early { return first; } else { return second; };",
    ] {
        let source = format!(
            r#"
fn choose(first: Watch, second: Watch, early: Bool) -> Watch {{ {body} }}
fn trace(early: Bool) -> Int {{
    let mut counter = Count {{ value: 0 }};
    let mut before = 0;
    {{
        let received: Watch = choose(
            Watch {{ counter: &mut counter, digit: 1 }},
            Watch {{ counter: &mut counter, digit: 2 }},
            early
        );
        before = counter.value;
    }}
    before * 100 + counter.value
}}
fn probe() -> Int {{ trace(true) * 1000 + trace(false) }}
"#
        );
        for bootstrap in [false, true] {
            // Selecting first retires second before the caller sees first
            // (2, 21). Selecting second gives the reverse pair (1, 12).
            assert_eq!(run(&source, bootstrap), 221112, "{body} bootstrap={bootstrap}");
        }
    }
}

#[test]
fn explicit_return_in_each_branch_transfers_only_the_selected_local() {
    for (flag, expected) in [("true", 21), ("false", 12)] {
        let source = format!(
            r#"
fn make(counter: &mut Count, flag: Bool) -> Watch {{
    let first: Watch = Watch {{ counter, digit: 1 }};
    let second: Watch = Watch {{ counter, digit: 2 }};
    if flag {{ return first; }} else {{ return second; }}
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{ let received: Watch = make(&mut counter, {flag}); }}
    counter.value
}}
"#
        );
        for bootstrap in [false, true] {
            assert_eq!(run(&source, bootstrap), expected);
        }
    }
}

#[test]
fn borrowed_and_raw_locals_do_not_destroy_the_returned_referent() {
    let source = r#"
fn make(counter: &mut Count) -> Watch {
    let returned: Watch = Watch { counter, digit: 6 };
    let borrowed: &Watch = &returned;
    let raw: *const Watch = &returned as *const Watch;
    return returned;
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let received: Watch = make(&mut counter); if counter.value != 0 { return 99; } }
    counter.value
}
"#;
    assert_eq!(run(source, false), 6);
    let aliased = source
        .replace("fn make", "type Borrow is &Watch; fn make")
        .replace("let borrowed: &Watch", "let borrowed: Borrow");
    assert_eq!(run(&aliased, false), 6, "reference alias");
    let generic_alias = source
        .replace("fn make", "type Borrow<T> is &T; fn make")
        .replace("let borrowed: &Watch", "let borrowed: Borrow<Watch>");
    assert_eq!(run(&generic_alias, false), 6, "generic reference alias");
    // A borrowed function result does not select the affine return path.
    compile(
        "fn borrow(value: &Watch) -> &Watch { return value; }",
        false,
    )
    .unwrap();
    compile("fn opaque<T>(value: T) -> T { return value; }", false).unwrap();
}

#[test]
fn direct_handoff_survives_wire_without_observation_receipts() {
    use verum_vbc::{deserialize::deserialize_module, serialize::serialize_module};
    let source = r#"
fn make(counter: &mut Count) -> Watch {
    let dropped: Watch = Watch { counter, digit: 1 };
    let returned: Watch = Watch { counter, digit: 2 };
    return returned;
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let received: Watch = make(&mut counter); }
    counter.value
}
"#;
    let mut module = compile(source, true).unwrap();
    for function in &mut module.functions {
        function.value_uses = None;
    }
    let bytes = serialize_module(&module).unwrap();
    let loaded = deserialize_module(&bytes).unwrap();
    let probe = loaded
        .find_function_by_name("return_transfer.probe")
        .unwrap();
    assert_eq!(
        Interpreter::new(Arc::new(loaded))
            .execute_function(probe)
            .unwrap()
            .as_i64(),
        12
    );
}

#[test]
fn fresh_affine_sums_keep_the_existing_constructor_route_without_new_permission() {
    // Mirrors the fresh Result.Ok(Guard { ... }) / Err(e) return shapes in
    // the actual MySQL/Postgres pool APIs. This checks compilation only:
    // aggregate destruction is a separate, still-unimplemented contract.
    let source = r#"
type Outcome is Ready(Watch) | Failed(Int);
fn make(counter: &mut Count, flag: Bool) -> Outcome {
    if flag { return Outcome.Ready(Watch { counter, digit: 7 }); }
    return Outcome.Failed(17);
}
"#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap).unwrap();
        let outcome = module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some("Outcome"))
            .unwrap();
        assert_eq!(
            module.resource_discipline(&verum_vbc::TypeRef::Concrete(outcome.id)),
            verum_common::ResourceDiscipline::Affine
        );
    }
}

#[test]
fn selected_result_and_call_uses_of_named_affine_locals_cannot_bypass_the_guard() {
    for source in [
        r#"
fn make(counter: &mut Count, flag: Bool) -> Watch {
    let held: Watch = Watch { counter, digit: 1 };
    return if flag { held } else { Watch { counter, digit: 2 } };
}
"#,
        r#"
fn forward(value: Watch) -> Watch { value }
fn make(counter: &mut Count) -> Watch {
    let held: Watch = Watch { counter, digit: 1 };
    return forward(held);
}
"#,
        r#"
type Outcome is Ready(Watch) | Failed(Int);
fn forward(value: Watch) -> Watch { value }
fn make(counter: &mut Count) -> Outcome {
    let held: Watch = Watch { counter, digit: 1 };
    return Outcome.Ready(forward(held));
}
"#,
        r#"
type Forwarder is ();
implement Forwarder {
    fn forward(&self, value: Watch) -> Watch { value }
}
fn make(counter: &mut Count) -> Watch {
    let forwarder = Forwarder;
    let held: Watch = Watch { counter, digit: 1 };
    return forwarder.forward(held);
}
"#,
    ] {
        for bootstrap in [false, true] {
            let error = compile(source, bootstrap)
                .err()
                .expect("named affine handoff needs its producer");
            assert!(
                error.contains("affine return") && error.contains("direct local"),
                "{error}"
            );
        }
    }
}

#[test]
fn typed_callback_returns_its_own_affine_value_after_consuming_a_pattern_payload() {
    for (shape, make, pattern) in [
        ("(Watch, Watch)", "(extra, selected)", "(_, held)"),
        (
            "{ extra: Watch, payload: Watch }",
            "{ extra, payload: selected }",
            "{ payload: held, .. }",
        ),
        (
            "{ extra: Watch, held: Watch }",
            "{ extra, held: selected }",
            "{ held, extra: _ }",
        ),
    ] {
        let source = r#"
type Slot is Empty | Full$SHAPE;
fn supply(counter: &mut Count) -> Slot {
    let extra = Watch { counter, digit: 4 };
    let selected = Watch { counter, digit: 2 };
    Slot.Full$MAKE
}
fn replace(held: Watch, counter: &mut Count) -> Watch {
    Watch { counter, digit: 3 }
}
fn make(counter: &mut Count, apply: fn(Watch, &mut Count) -> Watch) -> Watch {
    let retained = Watch { counter, digit: 1 };
    if let Slot.Full$PATTERN = supply(counter) {
        return (apply(held, counter));
    }
    panic("missing payload")
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let received = make(&mut counter, replace);
        if counter.value != 241 { return -1; }
        if received.digit != 3 { return -2; }
    }
    counter.value
}
"#
        .replace("$SHAPE", shape)
        .replace("$MAKE", make)
        .replace("$PATTERN", pattern);
        for bootstrap in [false, true] {
            assert_eq!(run(&source, bootstrap), 2413, "{pattern}, bootstrap={bootstrap}");
        }
    }
}

#[test]
fn a_typed_callback_cannot_consume_a_named_field_still_owned_by_its_scrutinee() {
    for (drop_impl, subject) in [
        ("", "existing"),
        ("", "supply(counter) && observed(&held)"),
        ("implement Drop for Slot { fn drop(&mut self) {} }", "supply(counter)"),
    ] {
        let source = format!(r#"
type Slot is Empty | Full {{ value: Watch }};
{drop_impl}
fn supply(counter: &mut Count) -> Slot {{
    Slot.Full {{ value: Watch {{ counter, digit: 2 }} }}
}}
fn observed(held: &Watch) -> Bool {{ held.digit == 2 }}
fn make(existing: Slot, counter: &mut Count, apply: fn(Watch) -> Watch) -> Watch {{
    if let Slot.Full {{ value: held }} = {subject} {{ return apply(held); }}
    panic("empty")
}}
"#);
        for bootstrap in [false, true] {
            let error = compile(&source, bootstrap)
                .err()
                .expect("the scrutinee retains the field");
            assert!(error.contains("still owned by the scrutinee"), "{source}: {error}");
        }
    }
}

#[test]
fn a_typed_callback_cannot_certify_another_return_producer() {
    for source in [
        r#"
fn make(held: Watch, apply: fn(Int) -> Watch) -> Watch { return apply(held); }
"#,
        r#"
fn make<T, U>(held: T, apply: fn(T) -> T) -> U { return apply(held); }
"#,
        r#"
type Outcome is Ready(Watch) | Failed(Int);
fn make(held: Watch, apply: fn(Watch) -> Watch) -> Outcome {
    return Outcome.Ready(apply(held));
}
"#,
        r#"
fn make(held: Watch, other: Watch, apply: fn(Watch) -> Watch, flag: Bool) -> Watch {
    return if flag { apply(held) } else { apply(other) };
}
"#,
    ] {
        for bootstrap in [false, true] {
            let error = compile(source, bootstrap)
                .err()
                .expect("only the exact typed result slot can leave the function");
            assert!(error.contains("affine return"), "{source}: {error}");
        }
    }
}

#[test]
fn returned_nested_scope_does_not_resolve_departed_names_as_outer_affine_bindings() {
    let source = r#"
type Outcome is Ready(Watch) | Failed(Int);
fn make(counter: &mut Count) -> Outcome {
    let held: Watch = Watch { counter, digit: 1 };
    return { let held: Int = 7; Outcome.Failed(held) };
}
"#;
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap).expect("inner Int is not the outer affine binding");
        let outcome = module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some("Outcome"))
            .unwrap();
        assert_eq!(
            module.resource_discipline(&verum_vbc::TypeRef::Concrete(outcome.id)),
            verum_common::ResourceDiscipline::Affine
        );
    }
}

fn compile_with_copy_protocols(body: &str, bootstrap: bool) -> Result<VbcModule, Text> {
    let source = format!("{DECLARATIONS}\n{body}");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("return_transfer"));
    codegen.initialize();
    static PROTOCOLS: std::sync::OnceLock<VbcModule> = std::sync::OnceLock::new();
    let protocols = PROTOCOLS.get_or_init(|| {
        let mut unit = Parser::new(include_str!("../../../core/base/protocols.vr"))
            .parse_module()
            .expect("actual standard protocol grammar");
        unit.items.retain(|item| {
            matches!(&item.kind, verum_ast::ItemKind::Module(decl) if decl.items.is_none())
                || item.kind.type_or_protocol_name().is_some_and(|name| {
                    matches!(
                        name.as_str(),
                        "Drop" | "Clone" | "Copy" | "Sized" | "Numeric" | "Integer"
                    )
                })
        });
        assert_eq!(unit.items.len(), 7, "header plus canonical Drop/Clone/Copy/Sized/Numeric/Integer");
        let module = VbcCodegen::with_config(CodegenConfig::new("core.base.protocols"))
            .compile_module(&unit)
            .expect("compile canonical Copy/Integer protocols");
        verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&module).expect("serialize protocols"),
        )
        .expect("decode protocols")
    });
    codegen.import_archive_module_types(protocols);
    if bootstrap {
        codegen
            .collect_unit_declarations(&[&ast])
            .map_err(|e| Text::from(e.to_string()))?;
        codegen
            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .map_err(|e| Text::from(e.to_string()))?;
        codegen
            .finalize_module_from_state()
            .map_err(|e| Text::from(e.to_string()))
    } else {
        codegen
            .compile_additional_module(&ast)
            .map_err(|e| Text::from(e.to_string()))
    }
}

fn run_with_copy_protocols(body: &str, bootstrap: bool) -> i64 {
    let module = compile_with_copy_protocols(body, bootstrap).expect("source lowering");
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    let mut answer = None;
    for module in [module, wire] {
        let probe = module.find_function_by_name("return_transfer.probe").unwrap();
        let result = Interpreter::new(Arc::new(module))
            .execute_function(probe)
            .expect("execution")
            .as_i64();
        if let Some(answer) = answer {
            assert_eq!(result, answer, "wire result");
        }
        answer = Some(result);
    }
    answer.unwrap()
}

#[test]
fn canonical_copy_and_integer_bounded_generic_returns_accept_call_results_and_clean_locals() {
    // Mirrors core/intrinsics/arithmetic.vr::saturating_div (T: Integer returning
    // non-intrinsic wrapping_sub(min, 1 as T)) plus an affine local cleanup check.
    let saturating_shape = r#"
mount core.base.protocols.Integer;
fn helper<T: Integer>(a: T, b: T) -> T {
    let word: T = a - b;
    word
}
fn saturating_like<T: Integer>(a: T, b: T, flag: Bool) -> T {
    let min: T = a;
    if flag {
        return helper<T>(min, b);
    }
    a + b
}
fn probe() -> Int {
    saturating_like<Int>(10, 3, true) * 100 + saturating_like<Int>(10, 3, false)
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run_with_copy_protocols(saturating_shape, bootstrap), 713, "bootstrap={bootstrap}");
    }

    // T: Copy return after transferring an affine Watch argument cleans retained Watch locals.
    let copy_with_affine_cleanup = r#"
mount core.base.protocols.Copy;
fn finish<T: Copy>(watch: Watch, value: T) -> (T, Bool) {
    drop(watch);
    (value, true)
}
fn make<T: Copy>(counter: &mut Count, value: T) -> (T, Bool) {
    let retained = Watch { counter, digit: 1 };
    let passed = Watch { counter, digit: 2 };
    return finish<T>(passed, value);
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    let (v, ok) = make<Int>(&mut counter, 7);
    if !ok { return 99; }
    counter.value * 10 + v
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(
            run_with_copy_protocols(copy_with_affine_cleanup, bootstrap),
            217,
            "bootstrap={bootstrap}"
        );
    }
}

#[test]
fn non_copy_generic_and_spoofed_copy_returns_still_refuse_unproven_call_results() {
    for (label, source) in [
        (
            "unbounded generic T",
            r#"
fn forward<T>(value: T) -> T { value }
fn make<T>(x: T) -> T {
    let held: T = x;
    return forward<T>(held);
}
"#,
        ),
        (
            "Clone-only generic T (not Copy)",
            r#"
mount core.base.protocols.Clone;
fn forward<T: Clone>(value: T) -> T { value }
fn make<T: Clone>(x: T) -> T {
    let held: T = x;
    return forward<T>(held);
}
"#,
        ),
        (
            "user-defined spoofed Copy protocol",
            r#"
type Copy is protocol {};
fn forward<T: Copy>(value: T) -> T { value }
fn make<T: Copy>(x: T) -> T {
    let held: T = x;
    return forward<T>(held);
}
"#,
        ),
        (
            "mixed tuple containing Copy T and affine Watch",
            r#"
mount core.base.protocols.Copy;
fn forward<T: Copy>(watch: Watch, x: T) -> (T, Watch) { (x, watch) }
fn make<T: Copy>(counter: &mut Count, x: T) -> (T, Watch) {
    let held: Watch = Watch { counter, digit: 1 };
    return forward<T>(held, x);
}
"#,
        ),
    ] {
        for bootstrap in [false, true] {
            let error = compile_with_copy_protocols(source, bootstrap)
                .err()
                .unwrap_or_else(|| panic!("{label} (bootstrap={bootstrap}) must remain refused"));
            assert!(
                error.contains("affine return") && error.contains("direct local"),
                "{label} (bootstrap={bootstrap}): {error}"
            );
        }
    }
}

fn run_with_maybe(body: &str, bootstrap: bool) -> i64 {
    let source = format!("{DECLARATIONS}\nmount core.base.maybe.Maybe;\n{body}");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("return_transfer"));
    canonical_drop::initialize(&mut codegen);
    static RESULT: std::sync::OnceLock<VbcModule> = std::sync::OnceLock::new();
    let result = RESULT.get_or_init(|| {
        let unit = selected_stdlib::nominal_declaration("base/result.vr", "Result", 1);
        VbcCodegen::with_config(CodegenConfig::new("core.base.result"))
            .compile_module(&unit)
            .expect("canonical Result declaration")
    });
    static MAYBE: std::sync::OnceLock<VbcModule> = std::sync::OnceLock::new();
    let maybe = MAYBE.get_or_init(|| {
        let unit = selected_stdlib::nominal_declaration("base/maybe.vr", "Maybe", 2);
        VbcCodegen::with_config(CodegenConfig::new("core.base.maybe"))
            .compile_module(&unit)
            .expect("canonical Maybe declaration")
    });
    codegen.import_archive_module_types(result);
    codegen.import_archive_module_types(maybe);
    let module = if bootstrap {
        codegen.collect_unit_declarations(&[&ast]).expect("collect");
        codegen
            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .expect("compile");
        codegen.finalize_module_from_state().expect("finalize")
    } else {
        codegen.compile_additional_module(&ast).expect("compile")
    };
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    let mut answer = None;
    for img in [module, wire] {
        let probe = img.find_function_by_name("return_transfer.probe").unwrap();
        let value = Interpreter::try_new_validated(Arc::new(img))
            .expect("validated interpreter")
            .execute_function(probe)
            .expect("execution")
            .as_i64();
        if let Some(prev) = answer {
            assert_eq!(value, prev, "wire result");
        }
        answer = Some(value);
    }
    answer.unwrap()
}

#[test]
fn let_else_retires_nested_variant_field_once_for_affine_generic_and_temporary_records() {
    // 1. Exact T4646 shape: generic PendingSlot<F>.into_future using `let ... else`.
    let pending_slot = r#"
type affine PendingSlot<F> is { child: Maybe<F> };
implement<F> PendingSlot<F> {
    fn into_future(self) -> F {
        let PendingSlot { child: Maybe.Some(value) } = self else {
            unreachable()
        };
        value
    }
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let slot = PendingSlot { child: Maybe.Some(Watch { counter: &mut counter, digit: 7 }) };
        let extracted = slot.into_future();
        if counter.value != 0 { return -1; }
        let _keep = extracted.digit;
    }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run_with_maybe(pending_slot, bootstrap), 7, "bootstrap={bootstrap}");
    }

    // 2. Multi-field PairSlot<A, B>: sibling drops inside into_second, extracted B drops in caller;
    //    on unmatched `else`, both sibling and unmatched payload drop once.
    let pair_slot = r#"
type affine PairSlot<A, B> is { sibling: A, child: Result<B, Watch> };
implement<A, B> PairSlot<A, B> {
    fn into_ok_or_zero(self) -> Int {
        let PairSlot { sibling: _, child: Result.Ok(value) } = self else {
            return 0;
        };
        let _unused = value;
        1
    }
    fn extract_ok(self) -> B {
        let PairSlot { sibling: _, child: Result.Ok(value) } = self else {
            unreachable()
        };
        value
    }
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let p: PairSlot<Watch, Watch> = PairSlot {
            sibling: Watch { counter: &mut counter, digit: 1 },
            child: Result.Ok(Watch { counter: &mut counter, digit: 2 }),
        };
        let got = p.extract_ok();
        // Sibling (1) dropped at extract_ok exit; extracted (2) still live!
        if counter.value != 1 { return -10 - counter.value; }
        let _ = got.digit;
    }
    // Extracted (2) dropped on inner scope exit -> 12.
    if counter.value != 12 { return -20 - counter.value; }
    // Unmatched `else` path drops both sibling (3) and Err payload (4) once.
    let p_err: PairSlot<Watch, Watch> = PairSlot {
        sibling: Watch { counter: &mut counter, digit: 3 },
        child: Result.Err(Watch { counter: &mut counter, digit: 4 }),
    };
    if p_err.into_ok_or_zero() != 0 { return -30; }
    // Both 3 and 4 ran once -> 1243 or 1234 (reverse field order: child(4) then sibling(3) or vice versa).
    if counter.value != 1243 && counter.value != 1234 { return -40 - counter.value; }
    // Discarded bound value inside function drops once too.
    let mut disc = Count { value: 0 };
    let p_disc: PairSlot<Watch, Watch> = PairSlot {
        sibling: Watch { counter: &mut disc, digit: 5 },
        child: Result.Ok(Watch { counter: &mut disc, digit: 6 }),
    };
    if p_disc.into_ok_or_zero() != 1 { return -50; }
    // Bound value (6) dropped on lexical exit before parameter self's sibling (5) -> 65.
    disc.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run_with_maybe(pair_slot, bootstrap), 65, "bootstrap={bootstrap}");
    }

    // 3. Temporary scrutinee + 3-level nested destructuring + panic-unwind inside else.
    let temp_and_nested = r#"
type affine Inner<T> is { leaf: Maybe<T> };
type affine Outer<T> is { sib: Watch, mid: Result<Inner<T>, Watch> };
fn make_outer(c: &mut Count, ok: Bool) -> Outer<Watch> {
    if ok {
        Outer {
            sib: Watch { counter: c, digit: 1 },
            mid: Result.Ok(Inner { leaf: Maybe.Some(Watch { counter: c, digit: 2 }) }),
        }
    } else {
        Outer {
            sib: Watch { counter: c, digit: 3 },
            mid: Result.Err(Watch { counter: c, digit: 4 }),
        }
    }
}
fn extract_temp(c: &mut Count) -> Watch {
    let Outer { sib: _, mid: Result.Ok(Inner { leaf: Maybe.Some(w) }) } = make_outer(c, true) else {
        unreachable()
    };
    w
}
fn fail_temp(c: &mut Count) -> Int {
    let Outer { sib: _, mid: Result.Ok(Inner { leaf: Maybe.Some(w) }) } = make_outer(c, false) else {
        throw 99;
    };
    w.digit
}
fn probe() -> Int {
    let mut c1 = Count { value: 0 };
    {
        let w = extract_temp(&mut c1);
        if c1.value != 1 { return -1 - c1.value; }
        let _ = w.digit;
    }
    if c1.value != 12 { return -100 - c1.value; }

    let mut c2 = Count { value: 0 };
    let caught: Int = try { fail_temp(&mut c2) } recover |code: Int| { code };
    if caught != 99 { return -200; }
    if c2.value != 43 && c2.value != 34 { return -300 - c2.value; }
    73
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(
            run_with_maybe(temp_and_nested, bootstrap),
            73,
            "bootstrap={bootstrap}"
        );
    }

    // 4. Negative control: ordinary non-affine named record is NOT mutated/cleared by `let ... else`.
    let non_affine_observed = r#"
type Plain is { tag: Int, item: Maybe<Int> };
fn probe() -> Int {
    let p = Plain { tag: 10, item: Maybe.Some(63) };
    let Plain { tag: _, item: Maybe.Some(v) } = p else {
        return -1;
    };
    let check = match p.item {
        Maybe.Some(orig) => orig,
        Maybe.None => -999,
    };
    if check != 63 { return -2; }
    p.tag + v
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(
            run_with_maybe(non_affine_observed, bootstrap),
            73,
            "bootstrap={bootstrap}"
        );
    }
}
