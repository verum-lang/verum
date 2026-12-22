//! Callable properties belong only to the selected target's executable body.
use verum_ast::cfg::TargetConfig;
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(source: &str, target: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_cfg_target(TargetConfig::for_target(target));
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module)
        .into_iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| d.message().into()),
    );
    errors
}

#[test]
fn a_static_call_retains_its_contract_through_an_applied_type_or_alias() {
    let declarations = r#"
        type Boxed<T> is { public value:T };
        implement<T> Boxed<T> {
            public fn make(value:T)->Boxed<T> {Boxed {value:value}}
            public async fn later(value:T)->Boxed<T> {Boxed {value:value}}
        }
        type Numbers is Boxed<Int>;
    "#;
    for receiver in ["Numbers", "Boxed<Int>"] {
        for (member, accepts) in [("make", true), ("later", false)] {
            let source = format!("{declarations}
                fn mapped() {{
                    let callback:fn(Int)->Boxed<Int> = |n| {receiver}.{member}(n);
                }}");
            let diagnostics = errors(&source, "aarch64-apple-darwin");
            if accepts {
                assert!(diagnostics.is_empty(), "{source}\n{diagnostics:?}");
            } else {
                assert!(diagnostics.iter().any(|error|
                    error.contains("excludes {Async}") && error.contains("observed: {Async}")),
                    "{source}\n{diagnostics:?}");
            }
        }
    }
}

#[test]
fn a_payload_constructor_through_an_applied_type_or_alias_checks_its_operands() {
    for receiver in ["Numbers", "Entry<Int>"] {
        let declarations = "type Entry<T> is Present(T) | Empty; type Numbers is Entry<Int>;";
        let source = format!("{declarations}
            fn build() {{ let make:fn(Int)->Entry<Int> = |n| {receiver}.Present(n); }}");
        let accepted = errors(&source, "aarch64-apple-darwin");
        assert!(accepted.is_empty(), "{source}\n{accepted:?}");
        let source = format!("{declarations}
            async fn pending(n:Int)->Int {{ n }}
            fn build() {{ let make:fn(Int)->Entry<Int> = |n| {receiver}.Present(pending(n)); }}");
        let rejected = errors(&source, "aarch64-apple-darwin");
        assert!(rejected.iter().any(|error| error.contains("excludes {Async}")),
            "{source}\n{rejected:?}");
    }
}

#[test]
fn excluded_calls_and_local_operations_do_not_contribute_properties() {
    for body in [
        "pending();",
        "let value = async { 7 };",
        "undeclared_platform_call();",
    ] {
        let source = format!(
            "async fn pending() {{}}
            fn handler() {{ @cfg(target_os = \"windows\") {{ {body} }} }}
            static mut HANDLER: fn() = handler;"
        );
        let accepted = errors(&source, "aarch64-apple-darwin");
        assert!(accepted.is_empty(), "{source}: {accepted:?}");
        assert!(
            !errors(&source, "x86_64-pc-windows-msvc").is_empty(),
            "active call ignored: {source}"
        );
    }
}

#[test]
fn target_selection_also_applies_to_purity() {
    let source = "extern \"C\" { fn touch(); }
        pure fn probe() { @cfg(target_os = \"linux\") { unsafe { touch(); } } }";
    let accepted = errors(source, "x86_64-pc-windows-msvc");
    assert!(accepted.is_empty(), "{accepted:?}");
    let rejected = errors(source, "x86_64-unknown-linux-gnu");
    assert!(
        rejected
            .iter()
            .any(|error| error.contains("ImpurePureFunction")),
        "active FFI ignored: {rejected:?}"
    );
}

#[test]
fn structural_sequence_operations_supply_synchronous_call_evidence() {
    for (argument, body) in [
        ("&[Byte]", "data.len()"),
        ("&[Byte]", "let ptr = data.as_ptr(); data.len()"),
        ("&[Byte]", "let ptr = data.offset(1); data.len()"),
        ("&mut [Byte]", "let ptr = data.as_mut_ptr(); data.len()"),
        ("[Byte; 3]", "data.len()"),
    ] {
        let source = format!(
            "fn probe(data: {argument}) -> Int {{ {body} }}
            static mut PROBE: fn({argument}) -> Int = probe;"
        );
        let accepted = errors(&source, "aarch64-apple-darwin");
        assert!(accepted.is_empty(), "{source}: {accepted:?}");
    }
    let rejected = errors(
        "async fn pending() -> Int { 7 }
        fn probe(data: &[Byte]) -> Int { data.len() + pending() }
        static mut PROBE: fn(&[Byte]) -> Int = probe;",
        "aarch64-apple-darwin",
    );
    assert!(
        !rejected.is_empty(),
        "structural operation erased an async sibling"
    );
    assert!(
        !errors(
            "fn invalid(data: &[Byte]) { data.offset(true); }",
            "aarch64-apple-darwin"
        )
        .is_empty(),
        "structural pointer offset accepted a non-integer operand"
    );
}

#[test]
fn an_async_static_body_requires_both_known_operations_and_concrete_input_cleanup() {
    let declarations = r#"
        type Batch<T> is { item: T };
        implement<T> Batch<T> {
            public async fn later(item: T) -> Int { 17 }
            public async fn opaque(item: T) -> Int { @intrinsic("GPU_SET_DEVICE", 1); 17 }
        }
        type Counts is Batch<Int>;
        type Jobs is Batch<fn(Int) -> Int>;
    "#;
    for (owner, member, input, contract) in [
        (
            "Counts",
            "later",
            "Int",
            "bound: at most {Async}; observed: {Async}",
        ),
        (
            "Batch<Int>",
            "later",
            "Int",
            "bound: at most {Async}; observed: {Async}",
        ),
        (
            "Counts",
            "opaque",
            "Int",
            "bound: unrestricted; observed: unknown",
        ),
        (
            "Jobs",
            "later",
            "fn(Int) -> Int",
            "bound: unrestricted; observed: unknown",
        ),
    ] {
        for (permitted, allowed) in [("async fn", true), ("fn", false)] {
            let source = format!("{declarations}
                fn mapped() {{ let callback: {permitted}({input}) -> Int = |n| {owner}.{member}(n); }}");
            let diagnostics = errors(&source, "aarch64-apple-darwin");
            if allowed {
                assert!(diagnostics.is_empty(), "{source}\n{diagnostics:?}");
            } else {
                assert!(
                    diagnostics
                        .iter()
                        .any(|error| error.contains("excludes {Async}")
                            && error.ends_with(&format!("[{contract}]'"))),
                    "{source}\n{diagnostics:?}"
                );
            }
        }
    }
}
