//! A type applied to arguments selects an implementation even without a call.
#[allow(dead_code)]
#[path = "support/callable_diagnostics.rs"]
mod callable_diagnostics;
use callable_diagnostics::errors;

const DECLARATIONS: &str = r#"
    type Pair<A,B> is { public left:A, public right:B };
    implement<X,Y> Pair<Y,X> {
        public fn second(x:X, y:Y)->X { let _=y; x }
        public fn make(y:Y, x:X)->Pair<Y,X> { Pair { left:y, right:x } }
    }
    type Numbers is Pair<Int,Bool>;
"#;

#[test]
fn a_static_value_binds_the_impl_head_even_when_unused() {
    for owner in ["Pair<Int,Bool>", "Numbers"] {
        for (name, signature, valid) in [
            ("second", "fn(Bool,Int)->Bool", true),
            ("second", "fn(Int,Bool)->Int", false),
            ("second", "fn(Bool,Int)->Int", false),
            ("second", "fn(Bool)->Bool", false),
            ("make", "fn(Int,Bool)->Pair<Int,Bool>", true),
            ("make", "fn(Bool,Int)->Pair<Bool,Int>", false),
            ("make", "fn(Int,Bool)->Bool", false),
        ] {
            let source =
                format!("{DECLARATIONS} fn bind() {{ let f:{signature} = {owner}.{name}; }}");
            let diagnostics = errors(&source);
            assert_eq!(diagnostics.is_empty(), valid, "{source}: {diagnostics:?}");
        }
    }
}

#[test]
fn a_static_value_cannot_conceal_an_unavailable_operation() {
    let source = r#"
        type Cell<T> is { public inner:T };
        implement<T> Cell<T> {
            @stub_runtime(OFFLINE)
            public fn read(n:T)->T { n }
        }
        fn bind() { let f:fn(Int)->Int = Cell<Int>.read; }
    "#;
    let diagnostics = errors(source);
    assert!(
        diagnostics.iter().any(|d| d.contains("OFFLINE")),
        "{diagnostics:?}"
    );
}

#[test]
fn a_static_value_retains_its_context_before_the_first_call() {
    let declarations = r#"
        context Source { fn read() -> Int; }
        context Other { fn read() -> Int; }
        type Cell<T> is { public inner:T };
        implement<T> Cell<T> {
            public fn make(n:T)->Cell<T> using [Source] {
                let _ = Source.read();
                Cell { inner:n }
            }
        }
    "#;
    for (kind, context, valid) in [
        ("async fn", " using [Source]", true),
        ("async fn", "", false),
        ("async fn", " using [Other]", false),
        // An unconstrained provider does not establish synchronous execution.
        ("fn", " using [Source]", false),
    ] {
        let source = format!(
            "{declarations}
            fn bind() {{ let f:{kind}(Int)->Cell<Int>{context} = Cell<Int>.make; }}"
        );
        let diagnostics = errors(&source);
        assert_eq!(diagnostics.is_empty(), valid, "{source}: {diagnostics:?}");
    }
}

#[test]
fn a_lexical_value_shadows_an_applied_type_alias() {
    let source = format!(
        "{DECLARATIONS}
        type Row is {{ public second:Int }};
        fn read(Numbers:Row)->Int {{ Numbers.second }}"
    );
    let diagnostics = errors(&source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}
