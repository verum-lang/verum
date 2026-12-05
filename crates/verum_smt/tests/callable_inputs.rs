use verum_ast::{ContextList, Expr, Ident, Path, Span, Type, TypeKind};
use verum_common::{Heap, List};
use verum_smt::dependent::{Constructor, DependentTypeBackend, InductiveType, PiType};
use verum_smt::pattern_quantifiers::type_to_sort;
use verum_smt::program_extraction::{CodeGenerator, ExtractedProgram, ExtractionTarget, Parameter};

fn ty(kind: TypeKind) -> Type {
    Type::new(kind, Span::dummy())
}

fn ident(name: &str) -> Ident {
    Ident::new(name, Span::dummy())
}

fn named(name: &str) -> Type {
    ty(TypeKind::Path(Path::single(ident(name))))
}

fn input(name: &str, domain: Type) -> Type {
    ty(TypeKind::CallableInput {
        name: ident(name),
        domain: Heap::new(domain),
    })
}

fn function(params: List<Type>, result: Type) -> Type {
    ty(TypeKind::Function {
        is_async: false,
        params,
        return_type: Heap::new(result),
        calling_convention: None,
        contexts: ContextList::empty(),
    })
}

fn pure(signature: Type) -> Type {
    ty(TypeKind::PureCallable(Heap::new(signature)))
}

fn path(left: &str, right: &str) -> Type {
    ty(TypeKind::PathType {
        carrier: Heap::new(ty(TypeKind::Int)),
        lhs: Heap::new(Expr::ident(ident(left))),
        rhs: Heap::new(Expr::ident(ident(right))),
    })
}

fn depends_on(name: &str, result: Type) -> bool {
    PiType::new(name.into(), ty(TypeKind::Int), result).is_dependent()
}

#[test]
fn input_binds_in_later_domains_and_result() {
    let callback = pure(function(
        List::from_iter([
            input("x", ty(TypeKind::Int)),
            input("proof", path("x", "external")),
        ]),
        path("x", "external"),
    ));
    assert!(!depends_on("x", callback.clone()));
    assert!(depends_on("external", callback));
}

#[test]
fn earlier_domains_and_the_binders_own_domain_see_the_outer_name() {
    for domains in [
        List::from_iter([path("x", "external"), input("x", ty(TypeKind::Int))]),
        List::from_single(input("x", path("external", "x"))),
    ] {
        assert!(depends_on("x", pure(function(domains, ty(TypeKind::Unit)))));
    }
}

#[test]
fn named_domains_keep_their_solver_sort() {
    let callback = function(
        List::from_single(input("flag", ty(TypeKind::Bool))),
        ty(TypeKind::Float),
    );
    let expected = z3::Sort::array(&z3::Sort::bool(), &z3::Sort::real());
    assert_eq!(type_to_sort(&callback), expected);
    assert_eq!(type_to_sort(&pure(callback)), expected);
}

#[test]
fn a_pure_callable_requires_a_synchronous_verum_signature() {
    let context = verum_smt::Context::new();
    let translator = verum_smt::Translator::new(&context);
    let backend = DependentTypeBackend::new();
    let verify = |signature| {
        let pi = PiType::new("n".into(), ty(TypeKind::Int), pure(signature));
        backend.verify_pi_type(&pi, &translator)
    };
    let mut signature = function(List::new(), ty(TypeKind::Bool));
    assert!(verify(signature.clone()).is_ok());
    if let TypeKind::Function { is_async, .. } = &mut signature.kind {
        *is_async = true;
    }
    assert!(verify(signature).is_err());
    assert!(verify(ty(TypeKind::Int)).is_err());
}

#[test]
fn solver_checks_a_later_refinement_under_the_prior_input_sort() {
    let context = verum_smt::Context::new();
    let translator = verum_smt::Translator::new(&context);
    let backend = DependentTypeBackend::new();
    let condition = ty(TypeKind::Refined {
        base: Heap::new(ty(TypeKind::Int)),
        predicate: Heap::new(verum_ast::RefinementPredicate::new(
            Expr::ident(ident("flag")),
            Span::dummy(),
        )),
    });
    let verify = |domains| {
        let signature = pure(function(domains, ty(TypeKind::Unit)));
        let pi = PiType::new("outer".into(), ty(TypeKind::Int), signature);
        backend.verify_pi_type(&pi, &translator)
    };
    assert!(
        verify(List::from_iter([
            input("flag", ty(TypeKind::Bool)),
            condition.clone()
        ]))
        .is_ok()
    );
    assert!(
        verify(List::from_iter([
            input("flag", ty(TypeKind::Int)),
            condition.clone()
        ]))
        .is_err()
    );
    assert!(
        verify(List::from_iter([
            condition,
            input("flag", ty(TypeKind::Bool))
        ]))
        .is_err()
    );
}

#[test]
fn purity_and_named_inputs_preserve_recursive_variance() {
    let tree = |signature| {
        InductiveType::new("Tree".into())
            .with_constructor(Constructor::simple("Branch".into(), signature))
    };
    let negative = pure(function(
        List::from_single(input("child", named("Tree"))),
        ty(TypeKind::Int),
    ));
    let positive = pure(function(
        List::from_single(input("count", ty(TypeKind::Int))),
        named("Tree"),
    ));
    assert!(
        tree(negative)
            .check_strict_positivity()
            .unwrap_err()
            .contains("negative")
    );
    assert!(tree(positive).check_strict_positivity().is_ok());
}

#[test]
fn extraction_keeps_purity_and_named_endpoints() {
    let callback = pure(function(
        List::from_single(input("x", ty(TypeKind::Int))),
        path("x", "outer"),
    ));
    let program = ExtractedProgram::new(
        "use_callback".into(),
        List::from_single(Parameter::new("f".into(), callback)),
        ty(TypeKind::Unit),
        Expr::ident(ident("answer")),
    );
    let generated = CodeGenerator::new(ExtractionTarget::Verum).generate(&program);
    assert!(
        generated.contains("f: pure fn(x: Int) -> Path<Int>(x, outer)"),
        "{generated}"
    );
}
