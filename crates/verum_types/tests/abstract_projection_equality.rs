//! An unresolved associated projection is a type expression, not a wildcard.
use verum_ast::Span;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{Type, TypeChecker, ty::TypeVar, unify::Unifier};
fn projection(name: &str, receiver: Type) -> Type {
    Type::Generic {
        name: format!("::{name}").into(),
        args: [receiver].into_iter().collect::<List<_>>(),
    }
}
fn errors(source: &str) -> Vec<String> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_module_path("example");
    let mut errors = checker.prepare_module_declarations(&ast);
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(ToString::to_string)
        .collect()
}
const RULE: &str = "type Rule is protocol { type Item; type Other; };";

#[test]
fn bounded_method_signatures_use_the_selected_receivers_item() {
    let prelude = "type Reply<T> is Found(T) | Missing;
        type Reader is protocol {
            type Item;
            fn read(&self) -> Reply<Self.Item>;
            fn put(&self, item: Self.Item);
        };";
    let good = "fn read<A: Reader<Item=Reply<Int>>, B: Reader<Item=Bool>>(a: A, b: B) -> Int {
        b.put(true); match a.read() { Found(Found(n)) => n, _ => 0 }
    }";
    let failures = errors(&format!("{prelude} {good}"));
    assert!(failures.is_empty(), "{failures:#?}");
    for bad in [
        good.replace("a.read()", "b.read()"),
        good.replace("b.put(true)", "a.put(true)"),
        good.replace("A: Reader<Item=Reply<Int>>", "A: Reader"),
    ] {
        assert!(!errors(&format!("{prelude} {bad}")).is_empty(), "{bad}");
    }
}

#[test]
fn method_local_projection_remains_bound_to_the_method_argument() {
    let declarations = "type Port is protocol { type Error; };
        type Dispatch is protocol { fn send<P: Port>(&self, port: &mut P) -> P.Error; };
        type Parse<T> is protocol { type Error; };
        type Token is {}; implement Parse<Int> for Token { type Error = Bool; }
        implement Parse<Bool> for Token { type Error = Int; }";
    let caller = "fn send<D: Dispatch, P: Port>(d: &D, port: &mut P) -> P.Error { d.send(port) }";
    let findings = errors(&format!("{declarations} {caller}"));
    assert!(findings.is_empty(), "{findings:#?}");
    let wrong = caller.replace("-> P.Error", "-> Bool");
    assert!(!errors(&format!("{declarations} {wrong}")).is_empty());
}

#[test]
fn abstract_projection_is_not_any_concrete_type() {
    let item = projection("Item", Type::Var(TypeVar::fresh()));
    for other in [Type::Bool, Type::Int, Type::Text, Type::Unit] {
        for (left, right) in [(&item, &other), (&other, &item)] {
            assert!(Unifier::new().unify(left, right, Span::dummy()).is_err());
        }
    }
}
#[test]
fn different_members_are_not_equal_even_with_the_same_receiver() {
    let receiver = Type::Var(TypeVar::fresh());
    let item = projection("Item", receiver.clone());
    let other = projection("Other", receiver);
    assert!(Unifier::new().unify(&item, &other, Span::dummy()).is_err());
}
#[test]
fn inference_variables_retain_the_entire_projection() {
    let item = projection("Item", Type::Var(TypeVar::fresh()));
    let variable = Type::Var(TypeVar::fresh());
    let mut unifier = Unifier::new();
    unifier.unify(&variable, &item, Span::dummy()).unwrap();
    assert_eq!(unifier.apply(&variable), item);
    assert!(
        unifier
            .unify(&variable, &Type::Bool, Span::dummy())
            .is_err()
    );
}
#[test]
fn equal_projections_remain_equal() {
    let item = projection("Item", Type::Var(TypeVar::fresh()));
    Unifier::new().unify(&item, &item, Span::dummy()).unwrap();
}
#[test]
fn generic_bodies_cannot_invent_associated_equalities() {
    for body in [
        "fn wrong<T:Rule>(value:T.Item)->Bool{value}",
        "fn wrong<T:Rule>(value:Bool)->T.Item{value}",
        "fn wrong<T:Rule>(value:(T.Item,Int))->(Bool,Int){value}",
        "fn wrong<T:Rule>(value:T.Item)->T.Other{value}",
    ] {
        let source = format!("{RULE} {body}");
        assert!(!errors(&source).is_empty(), "invented equality: {source}");
    }
}
#[test]
fn declared_equalities_and_identical_projections_remain_usable() {
    for body in [
        "fn same<T:Rule>(value:T.Item)->T.Item{value}",
        "fn declared<T:Rule<Item=Bool>>(value:T.Item)->Bool{value}",
        "fn reverse<T:Rule<Item=Bool>>(value:Bool)->T.Item{value}",
    ] {
        let source = format!("{RULE} {body}");
        let errors = errors(&source);
        assert!(errors.is_empty(), "{source}\n{errors:#?}");
    }
}
#[test]
fn concrete_projection_uses_its_actual_implementation() {
    let prefix = format!(
        "{RULE} type Concrete is {{}}; implement Rule for Concrete {{type Item=Bool; type Other=Int;}}"
    );
    let valid = format!("{prefix} fn yes(value:Concrete.Item)->Bool{{value}}");
    assert!(errors(&valid).is_empty(), "{:?}", errors(&valid));
    assert!(
        !errors(&format!(
            "{prefix} fn no(value:Concrete.Item)->Int{{value}}"
        ))
        .is_empty()
    );
}

#[test]
fn overridable_associated_default_is_not_a_universal_equality() {
    let prefix = "type Rule is protocol {type Item=Int;};";
    assert!(
        !errors(&format!(
            "{prefix} fn wrong<T:Rule>(value:T.Item)->Int{{value}}"
        ))
        .is_empty()
    );
    let valid = format!("{prefix} fn declared<T:Rule<Item=Int>>(value:T.Item)->Int{{value}}");
    assert!(errors(&valid).is_empty(), "{:?}", errors(&valid));
    let override_source = format!(
        "{prefix} type Concrete is {{}}; implement Rule for Concrete {{type Item=Text;}} fn actual(value:Concrete.Item)->Text{{value}}"
    );
    assert!(
        errors(&override_source).is_empty(),
        "{:?}",
        errors(&override_source)
    );
}

#[test]
fn repeated_bounds_keep_the_stronger_consistent_equality() {
    for bounds in ["Rule + Rule<Item=Bool>", "Rule<Item=Bool> + Rule"] {
        let source = format!("{RULE} fn same<T:{bounds}>(value:T.Item)->Bool{{value}}");
        assert!(
            errors(&source).is_empty(),
            "{source}\n{:?}",
            errors(&source)
        );
    }
    assert!(
        !errors(&format!(
            "{RULE} fn wrong<T:Rule<Item=Bool> + Rule<Item=Int>>(value:T.Item)->Bool{{value}}"
        ))
        .is_empty()
    );
}

#[test]
fn inherited_member_equalities_keep_the_declaring_protocol() {
    let source = format!(
        "{RULE} type Child is protocol extends Rule {{}}; fn inherited<T:Child<Item=Bool>>(value:T.Item)->Bool{{value}}"
    );
    assert!(errors(&source).is_empty(), "{:?}", errors(&source));
}

#[test]
fn destructuring_uses_the_subjects_declared_associated_equality() {
    let source = r#"
        type Choice<T> is Value(T) | Empty;
        type Feed is protocol {
            type Piece;
            fn read(&mut self) -> Self.Piece;
            fn pair(&mut self) -> Int where Self.Piece = (Int, Int) {
                let (left, right) = self.read();
                left + right
            }
            fn value(&mut self) -> Int where Self.Piece = Choice<Int> {
                match self.read() { Choice.Value(value) => value, Choice.Empty => 0 }
            }
        };
        type Other is protocol { type Piece; };
        type Pair is { left: Int, right: Int };
        implement Feed for Pair {
            type Piece = (Int, Int);
            fn read(&mut self) -> (Int, Int) { (self.left, self.right) }
        }
        implement Other for Pair { type Piece = Choice<Int>; }
        type Scalar is { value: Int };
        implement Feed for Scalar {
            type Piece = Choice<Int>;
            fn read(&mut self) -> Choice<Int> { Choice.Value(self.value) }
        }
        implement Other for Scalar { type Piece = (Int, Int); }
    "#;
    let valid = format!("{source} fn total(mut a: Pair, mut b: Scalar) -> Int {{ a.pair() + b.value() }}");
    let failures = errors(&valid);
    assert!(failures.is_empty(), "{failures:#?}");
    for invalid in [
        "fn wrong(mut a: Pair) -> Int { a.value() }",
        "fn wrong(mut b: Scalar) -> Int { b.pair() }",
    ] {
        let failures = errors(&format!("{source} {invalid}"));
        assert!(failures.iter().any(|message| message.contains("Type mismatch")), "{failures:#?}");
    }
}
