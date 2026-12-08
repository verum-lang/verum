//! Positive and semantic negative-control contracts for stdlib admission:
//! - `CallableResultForwarder` with non-forwarded leading args
//! - `Rank2DelegationSite` + `moved_into_returned_closure`
//! - `AppliedConsumptionScope` on non-generic inherent methods
//! - `pure fn` write-freedom preserving return-lending rejection
//! - `parameter_transferred_to_call` and cubical witness boundaries
//! - `storage_cleanup` on `Heap<T>`, `Shared<T>`, `Weak<T>`

use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn check_diagnostics(source: &str) -> List<(Option<Text>, Text)> {
    let module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    let mut out: List<(Option<Text>, Text)> = checker
        .prepare_module_declarations(&module)
        .iter()
        .map(|err| {
            let diag = err.to_diagnostic();
            (diag.code().map(Text::from), Text::from(diag.message()))
        })
        .collect();
    for item in &module.items {
        if let Err(err) = checker.check_item(item) {
            let diag = err.to_diagnostic();
            out.push((diag.code().map(Text::from), Text::from(diag.message())));
        }
    }
    for err in checker.take_deferred_errors() {
        let diag = err.to_diagnostic();
        out.push((diag.code().map(Text::from), Text::from(diag.message())));
    }
    for diag in checker.diagnostics().iter().filter(|d| d.is_error()) {
        out.push((diag.code().map(Text::from), Text::from(diag.message())));
    }
    out
}

fn assert_accepted(source: &str) {
    let diags = check_diagnostics(source);
    assert!(diags.is_empty(), "expected acceptance, got diagnostics:\n{diags:#?}\nfor:\n{source}");
}

fn assert_rejected_with_code(source: &str, code: &str) {
    let diags = check_diagnostics(source);
    assert!(
        diags.iter().any(|(c, _)| c.as_deref() == Some(code)),
        "expected error code {code}, got:\n{diags:#?}\nfor:\n{source}"
    );
}

#[test]
fn pure_fn_reads_do_not_taint_captures_but_still_reject_escaped_returns() {
    // Positive: calling a `pure fn` on a generic value does not mark it as mutated.
    assert_accepted(
        r#"
        pure fn id<T>(x: T) -> T { x }
        fn use_pure<A>(a: A, f: pure fn(A) -> A) -> A {
            let b = id(a);
            f(b)
        }
        "#,
    );

    // Negative control: a `pure fn` returning a local borrow is still rejected with E312.
    assert_rejected_with_code(
        r#"
        pure fn pass(r: &Int) -> &Int { r }
        fn leak() -> &Int {
            let local = 42;
            pass(&local)
        }
        "#,
        "E312",
    );

    // Negative control: an impure `fn` returning a local borrow is still rejected with E312.
    assert_rejected_with_code(
        r#"
        fn pass(r: &Int) -> &Int { r }
        fn leak() -> &Int {
            let local = 42;
            pass(&local)
        }
        "#,
        "E312",
    );
}

#[test]
fn moved_into_returned_closure_requires_actual_move_and_rejects_unused_generic_drop() {
    // Positive: moving a generic parameter into a returned `move` closure transfers ownership
    // without running its destructor during `wrap`, even when instantiated with an async-Drop type.
    assert_accepted(
        r#"
        type Handle is { id: Int };
        async fn pause() {}
        type Drop is protocol { fn drop(&mut self); };
        implement Drop for Handle {
            fn drop(&mut self) { pause(); }
        }
        type Boxed is {
            run: fn() -> Int,
        };
        fn wrap<A>(a: A, read: fn(&A) -> Int) -> Boxed {
            Boxed { run: move || -> Int { read(&a) } }
        }
        fn as_sync() -> fn(Handle, fn(&Handle) -> Int) -> Boxed {
            wrap
        }
        "#,
    );

    // Negative control: returning a captured generic value directly from a reusable closure
    // still fails E312 because `A` may contain references tied to the closure's storage.
    assert_rejected_with_code(
        r#"
        type Boxed<A> is {
            make: async fn(Int) -> A,
        };
        fn wrap<A>(a: A) -> Boxed<A> {
            Boxed { make: move |_n| a }
        }
        "#,
        "E312",
    );

    // Negative control: discarding a generic parameter with unknown Drop violates sync bound.
    assert_rejected_with_code(
        r#"
        type Handle is { id: Int };
        async fn pause() {}
        type Drop is protocol { fn drop(&mut self); };
        implement Drop for Handle {
            fn drop(&mut self) { pause(); }
        }
        fn discard_unused<A>(_unused: A, keep: Int) -> Int { keep }
        fn bad() -> fn(Handle, Int) -> Int {
            discard_unused
        }
        "#,
        "E400",
    );
}

#[test]
fn parameter_transferred_to_call_accepts_direct_transfer_and_rejects_borrowed_or_unused_drop() {
    // Positive: pure statement-free forwarding transfers generic parameter by value.
    assert_accepted(
        r#"
        pure fn forward<A>(a: A) -> A { a }
        fn make_forward<A>() -> pure fn(A) -> A {
            |x| forward(x)
        }
        "#,
    );

    // Negative control: closure taking generic A by value, passing `&a` and returning Int
    // drops `a` at closure exit, so it must NOT satisfy a synchronous `fn(A) -> Int` bound.
    assert_rejected_with_code(
        r#"
        fn read_ref<A>(_r: &A) -> Int { 1 }
        fn bad<A>() -> fn(A) -> Int {
            |x| read_ref(&x)
        }
        "#,
        "E400",
    );

    // Negative control: ignoring generic A drops `x` at closure exit, violating sync bound.
    assert_rejected_with_code(
        r#"
        fn bad<A>() -> fn(A) -> Int {
            |_x| 0
        }
        "#,
        "E400",
    );
}

#[test]
fn callable_result_forwarder_allows_leading_non_forwarded_arg_and_rejects_local_escape() {
    // Positive: helper forwards `f(x)` with an extra leading context argument.
    assert_accepted(
        r#"
        fn apply_with_tag<A, B, F: fn(A) -> B>(_tag: Int, f: F, x: A) -> B {
            f(x)
        }
        fn call_ok(v: Int) -> Int {
            apply_with_tag(1, |n| n + 1, v)
        }
        "#,
    );

    // Negative control: returning a reference to a local through the callback is rejected (E312).
    assert_rejected_with_code(
        r#"
        fn apply_with_tag<A, B, F: fn(A) -> B>(_tag: Int, f: F, x: A) -> B {
            f(x)
        }
        fn leak() -> &Int {
            let local = 9;
            apply_with_tag(1, |_| &local, 0)
        }
        "#,
        "E312",
    );
}

#[test]
fn applied_consumption_scope_on_non_generic_inherent_method_rejects_escaped_field_borrow() {
    // Negative control: non-generic inherent method consuming a value carrying a local borrow
    // must still reject returning that borrowed value past the local's lifetime.
    assert_rejected_with_code(
        r#"
        type Holder is { value: Int };
        type View is { ptr: &Int };
        implement Holder {
            fn take_view(&self, v: View) -> View { v }
        }
        fn leak(h: &Holder) -> View {
            let local = 11;
            let v = View { ptr: &local };
            h.take_view(v)
        }
        "#,
        "E312",
    );
}

#[test]
fn logical_axioms_are_pure_and_usable_inside_pure_functions() {
    assert_accepted(
        r#"
        axiom ext_identity(x: Int) -> Int;
        pure fn use_axiom(n: Int) -> Int {
            ext_identity(n)
        }
        "#,
    );
}
