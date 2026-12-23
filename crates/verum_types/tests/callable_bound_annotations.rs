use verum_ast::{
    Expr, ExprKind, FileId, Span,
    visitor::{Visitor, walk_expr},
};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::{TypeChecker, ty::Type, type_registry::TypeRegistry};

#[derive(Default)]
struct Closures(List<Span>);

impl Visitor for Closures {
    fn visit_expr(&mut self, expr: &Expr) {
        if matches!(expr.kind, ExprKind::Closure { .. }) {
            self.0.push(expr.span);
        }
        walk_expr(self, expr);
    }
}

fn check(source: &str) -> (List<Text>, TypeRegistry, List<Span>) {
    let ast = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .expect("valid source grammar");
    let mut closures = Closures::default();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_universe_poly_enabled(true);
    let mut errors: List<_> = checker
        .prepare_module_declarations(&ast)
        .into_iter()
        .map(|error| Text::from(format!("{error}")))
        .collect();
    for item in &ast.items {
        closures.visit_item(item);
        if let Err(error) = checker.check_item(item) {
            errors.push(Text::from(format!("{error}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .iter()
            .map(|error| Text::from(format!("{error}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.is_error())
            .map(|diagnostic| Text::from(format!("{diagnostic:?}"))),
    );
    (errors, checker.take_type_registry(), closures.0)
}

#[test]
fn explicit_return_annotation_cannot_replace_a_direct_or_generic_contract() {
    for source in [
        "fn accept(f: fn() -> Bool) -> Bool { f() } fn bad() -> Bool { accept(|| -> Int { 1 }) }",
        "fn accept<F: fn() -> Bool>(f: F) -> Bool { f() } fn bad() -> Bool { accept(|| -> Int { 1 }) }",
        "fn accept(f: fn<T>(T) -> Bool) -> Bool { true } fn bad() -> Bool { accept(|value| -> Int { 1 }) }",
    ] {
        let (errors, _, _) = check(source);
        assert!(
            !errors.is_empty(),
            "accepted incompatible annotation: {source}"
        );
    }
}

#[test]
fn matching_annotations_remain_valid_for_both_contract_forms() {
    for source in [
        "fn accept(f: fn() -> Int) -> Int { f() } fn good() -> Int { accept(|| -> Int { 1 }) }",
        "fn accept<F: fn() -> Int>(f: F) -> Int { f() } fn good() -> Int { accept(|| -> Int { 1 }) }",
        "fn accept(f: fn<T>(&T) -> Bool) -> Bool { true } fn good() -> Bool { accept(|value| -> Bool { true }) }",
    ] {
        let (errors, _, _) = check(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn a_contextual_parameter_keeps_its_own_input_contract() {
    for source in [
        "fn accept(f: fn(Int) -> Int) -> Int { f(7) } fn bad() -> Int { accept(|v: Bool| v) }",
        "fn accept<F: fn(Int) -> Int>(f: F) -> Int { f(7) } fn bad() -> Int { accept(|v: Bool| 7) }",
        "fn bad() { let f: fn(Int) -> Int = |v: Bool| 7; }",
    ] {
        let (errors, _, _) = check(source);
        assert!(errors.iter().any(|e| e.contains("expected 'Int', found 'Bool'")), "{source}: {errors:?}");
    }
    let (errors, registry, spans) = check(
        "fn good() -> Int { let f: fn(Int) -> Int = |v: Int| v; f(7) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
    let Some(Type::Function { params, .. }) = registry.lookup_expr(spans[0]) else {
        panic!("missing checked closure signature")
    };
    assert_eq!(params.as_slice(), [Type::Int]);
}

#[test]
fn callable_annotations_share_primitive_identity_with_declared_signatures() {
    // A variant stored in a record exercises the same inward checking path
    // as an exported callback, without depending on an installed archive.
    for source in [
        "type Entry is Unary(fn(UInt64) -> UInt64) | Missing;
         type Export is { public entry: Entry };
         fn pack() -> Export { Export { entry: Entry.Unary(move |n: USize| n) } }",
        "fn direct() -> fn(UInt64) -> UInt64 { |n: USize| n }",
        "fn output() -> fn(UInt64) -> UInt64 { |n: UInt64| -> USize { n } }",
        "fn inverse() -> fn(USize) -> USize { |n: UInt64| -> UInt64 { n } }",
        "fn borrowed() -> fn(&UInt64) -> Bool { |n: &USize| true }",
        "fn apply<F: fn(UInt64) -> UInt64>(f: F, n: UInt64) -> UInt64 { f(n) }
         fn pass(n: UInt64) -> UInt64 { apply(|x: USize| x, n) }",
    ] {
        let (errors, _, _) = check(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn callable_identity_rejects_numeric_coercions_and_shadowed_builtins() {
    for source in [
        "fn narrow() -> fn(UInt64) -> Bool { |n: UInt32| true }",
        "fn signed() -> fn(UInt64) -> Bool { |n: Int64| true }",
        "fn borrowed() -> fn(&UInt64) -> Bool { |n: &UInt32| true }",
        "fn writable() -> fn(&UInt64) -> Bool { |n: &mut USize| true }",
        "fn output() -> fn(UInt32) -> UInt64 { |n: UInt32| -> UInt32 { n } }",
        "type USize is { raw: UInt64 };
         fn nominal() -> fn(UInt64) -> Bool { |n: USize| true }",
    ] {
        let (errors, _, _) = check(source);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("expected") && error.contains("UInt64")),
            "missing callback mismatch for {source}: {errors:?}"
        );
    }
}

#[test]
fn a_universal_callback_cannot_choose_a_concrete_input_or_result() {
    let accept = "fn apply(f: fn<A>(A) -> A) -> Int { f(7) }";
    for callback in ["|v: Int| v", "|v| 7", "|v| -> Int { 7 }"] {
        let (errors, _, _) = check(&format!("{accept} fn bad() -> Int {{ apply({callback}) }}"));
        assert!(!errors.is_empty(), "accepted {callback}");
        assert!(errors.iter().all(|e| !e.contains("?forall-bound#")), "{errors:?}");
    }
    let (errors, _, _) = check(&format!("{accept} fn good() -> Int {{ apply(|v| v) }}"));
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_local_universal_binder_cannot_infer_the_callers_result() {
    let choose = "fn choose<T>(f: fn<R>(R) -> T) -> T { f(7) }";
    let (errors, _, _) = check(&format!("{choose} fn bad() {{ let out = choose(|v| v); }}"));
    assert!(errors.iter().any(|e| e.contains("outer type")), "{errors:?}");
    let (errors, _, _) = check(&format!("{choose} fn discards_owner() -> Bool {{ choose(|v| true) }}"));
    assert!(errors.iter().any(|e| e.contains("bound: unrestricted")), "{errors:?}");
    let (errors, _, _) = check(
        "fn choose<T>(n: &Int, f: fn<R>(&R) -> T) -> T { f(n) }
         fn good(n: &Int) -> Bool { choose(n, |v| true) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn annotated_bindings_accept_stronger_callable_guarantees() {
    for source in [
        "fn good() -> Int {let base = 10; let f: fn(Int) -> Int = |x| x + base; f(5)}",
        "fn good() -> Int {let f: fn(Int) -> Int = |x| x else {return 0;}; f(5)}",
    ] {
        let (errors, _, _) = check(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn annotated_bindings_preserve_parameter_and_result_contracts() {
    for source in [
        "fn bad() {let f: fn(Int) -> Bool = |x| -> Int {x};}",
        "fn bad() {let f: fn(Int) -> Bool = |x| -> Int {x} else {return;};}",
        "fn bad() {let f: fn() = || -> Int {1};}",
        "fn text(value: Bool) -> Bool {value} fn bad() {let f: fn(Int) -> Bool = text;}",
    ] {
        let (errors, _, _) = check(source);
        assert!(
            !errors.is_empty(),
            "accepted incompatible binding: {source}"
        );
    }
}

#[test]
fn annotation_still_checks_its_body() {
    let (errors, _, _) = check(
        "fn accept(f: fn() -> Bool) -> Bool { f() } fn bad() -> Bool { accept(|| -> Bool { 1 }) }",
    );
    assert!(!errors.is_empty());
}

#[test]
fn universe_annotations_cannot_narrow_the_required_result() {
    let (errors, _, _) = check(
        "fn accept(f: fn() -> Type(1)) -> Type(1) { f() } fn bad(value: Type(2)) -> Type(1) { accept(|| -> Type(2) { value }) }",
    );
    assert!(!errors.is_empty());
    let (errors, _, _) = check(
        "fn accept(f: fn() -> Type(2)) -> Type(2) { f() } fn good(value: Type(1)) -> Type(2) { accept(|| -> Type(1) { value }) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn unit_discard_keeps_the_actual_annotated_callable_result() {
    for source in [
        "fn consume(f: fn()) { f(); } fn good() { consume(|| -> Int { 7 }); }",
        "fn keep<F: fn()>(f: F) -> F { f } fn good() -> Int { let saved = keep(|| -> Int { 7 }); saved() }",
    ] {
        let (errors, registry, closures) = check(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
        assert_eq!(closures.len(), 1);
        let Type::Function { return_type, .. } = registry
            .lookup_expr(closures[0])
            .expect("closure has a codegen type")
        else {
            panic!("closure must remain callable")
        };
        assert_eq!(**return_type, Type::Int);
    }
}

#[test]
fn purity_tracks_the_selected_storage_of_projected_assignments() {
    let values = "type Counter is {value:Int}; type Nested is {counter:Counter};
        type Borrowed is {counter:&mut Counter}; type Alias is &mut Counter;";
    for (body, accepted) in [
        ("pure fn change(c:&mut Counter,n:Int)->Int{c.value=n;n}", false),
        ("pure fn change(c:Alias,n:Int)->Int{(c).value+=n;n}", false),
        ("pure fn change(c:&mut Nested,n:Int)->Int{c.counter.value=n;n}", false),
        ("pure fn change(mut c:Borrowed,n:Int)->Int{c.counter.value=n;n}", false),
        ("pure fn change(c:&mut (Int,Int),n:Int)->Int{c.1=n;n}", false),
        ("pure fn change(c:&mut [Int;2],n:Int)->Int{c[0]=n;n}", false),
        ("fn change(c:&mut Counter,n:Int)->Int{c.value=n;n}
          fn select()->pure fn(&mut Counter,Int)->Int{change}", false),
        ("fn select()->pure fn(&mut Counter,Int)->Int{|c:&mut Counter,n:Int|{c.value=n;n}}", false),
        ("implement Counter {public pure fn change(&mut self,n:Int)->Int{self.value=n;n}}", false),
        ("pure fn read(c:&mut Counter,n:Int)->Int{c.value+n}", true),
        ("pure fn local(mut c:Nested,n:Int)->Int{c.counter.value=n;c.counter.value}", true),
        ("pure fn local(n:Int)->Int{let mut c=Counter{value:11};c.value=n;c.value}", true),
        ("fn change(c:&mut Counter,n:Int)->Int{c.value=n;n}
          fn select()->fn(&mut Counter,Int)->Int{change}", true),
        ("pure fn local()->Int{let deferred=|c:&mut Counter|{c.value=19;1};17}", true),
    ] {
        let (errors, _, _) = check(&format!("{values} {body}"));
        assert_eq!(errors.is_empty(), accepted, "{body}: {errors:?}");
    }
}

#[test]
fn a_selected_mutable_deref_keeps_projected_writes_observable() {
    let declarations = r#"
        type Counter is { value:Int };
        type Proxy is { target:&mut Counter };
        type Deref is protocol { type Target; fn deref(&self)->&Self.Target; };
        type DerefMut is protocol { type Target; fn deref_mut(&mut self)->&mut Self.Target; };
        implement Deref for Proxy { type Target=Counter; fn deref(&self)->&Counter{&*self.target} }
        implement DerefMut for Proxy { type Target=Counter; fn deref_mut(&mut self)->&mut Counter{&mut *self.target} }
    "#;
    for (function, accepted) in [
        ("fn change(mut p:Proxy,n:Int)->Int{p.value=n;n}", true),
        ("pure fn change(mut p:Proxy,n:Int)->Int{p.value=n;n}", false),
        ("fn change(mut p:Proxy,n:Int)->Int{p.value=n;n}
          fn select()->pure fn(Proxy,Int)->Int{change}", false),
        ("pure fn read(p:&Proxy)->Int{p.value}", true),
    ] {
        let (errors, _, _) = check(&format!("{declarations} {function}"));
        assert_eq!(errors.is_empty(), accepted, "{function}: {errors:?}");
    }
}
