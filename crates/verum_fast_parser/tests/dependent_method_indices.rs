use verum_ast::{ExprKind, ItemKind, Type, TypeKind, decl::FunctionParamKind, ty::PathSegment};
use verum_fast_parser::Parser;

fn annotation(source: &str) -> Type {
    let input = format!("fn accept(value: {source}) {{}}");
    let module = Parser::new(&input).parse_module().unwrap();
    let ItemKind::Function(declaration) = &module.items[0].kind else {
        panic!("function")
    };
    let FunctionParamKind::Regular { ty, .. } = &declaration.params[0].kind else {
        panic!("parameter")
    };
    ty.clone()
}

#[test]
fn type_position_retains_both_receivers_of_a_nested_value_call() {
    let TypeKind::DependentApp {
        carrier,
        value_args,
    } = annotation("self.sections(C.target(f))").kind
    else {
        panic!("value application")
    };
    assert!(matches!(&carrier.kind, TypeKind::Path(path)
        if matches!(path.segments.as_slice(), [PathSegment::SelfValue, PathSegment::Name(name)] if name.as_str() == "sections")));
    let [argument] = value_args.as_slice() else {
        panic!("one argument")
    };
    let ExprKind::MethodCall {
        receiver,
        method,
        args,
        ..
    } = &argument.kind
    else {
        panic!("{argument:?}")
    };
    assert_eq!(method.as_str(), "target");
    assert!(matches!(&receiver.kind, ExprKind::Path(path) if path.last_segment_name() == "C"));
    assert!(
        matches!(args.as_slice(), [arg] if matches!(&arg.kind, ExprKind::Path(path) if path.last_segment_name() == "f"))
    );
    assert!(matches!(annotation("Self.sections(C.target(f))").kind,
        TypeKind::DependentApp { carrier, .. } if matches!(&carrier.kind, TypeKind::Qualified { .. })));
    assert!(matches!(annotation("left.sections()").kind,
        TypeKind::DependentApp { carrier, value_args } if matches!(&carrier.kind, TypeKind::Path(_)) && value_args.is_empty()));
}

#[test]
fn parenthesized_callable_types_keep_their_type_arguments() {
    assert!(
        matches!(annotation("Fn(Int) -> Bool").kind, TypeKind::Generic { args, .. } if args.len() == 2)
    );
}

#[test]
fn callable_names_and_refinement_names_have_distinct_roundtripping_roles() {
    for source in [
        "fn(x:Int,y:Int where y>0)->Int",
        "fn(Int where |x| true, Int where |y| y>0)->Int",
        "fn<T>(x:T,y:Int)->T",
    ] {
        let ty = annotation(source);
        let formatted = verum_ast::pretty::format_type(&ty);
        let parsed = annotation(formatted.as_str());
        for candidate in [&ty,&parsed] {
            let params = match &candidate.kind {
                TypeKind::Function {params,..} | TypeKind::Rank2Function {params,..} => params,
                other => panic!("expected a callable, got {other:?}"),
            };
            if source.starts_with("fn(Int") {
                assert!(matches!(&params[0].kind, TypeKind::Refined {predicate,..}
                    if predicate.binding.as_ref().is_some_and(|binding| binding.as_str()=="x")));
            } else {
                assert!(matches!(&params[0].kind, TypeKind::CallableInput{name,..} if name.as_str()=="x"));
                assert!(matches!(&params[1].kind, TypeKind::CallableInput{name,..} if name.as_str()=="y"));
            }
        }
    }
}

#[test]
fn pure_callable_types_preserve_their_input_binders_and_pretty_print() {
    for text in ["pure fn(x: Int) -> Int", "pure fn<A>(x: A) -> A"] {
        let ty = annotation(text);
        for roundtrip in [ty.clone(), annotation(&verum_ast::pretty::format_type(&ty))] {
            let TypeKind::PureCallable(inner) = &roundtrip.kind else {
                panic!("pure contract");
            };
            let params = match &inner.kind {
                TypeKind::Function { params, .. } | TypeKind::Rank2Function { params, .. } => {
                    params
                }
                other => panic!("unexpected callable {other:?}"),
            };
            assert!(
                matches!(&params[0].kind,TypeKind::CallableInput {name,..} if name.as_str()=="x")
            );
        }
    }
    let bounded=Parser::new("fn run<F:pure fn(Int)->Int>(f:F)->Int{f(27)}").parse_module().unwrap();
    let ItemKind::Function(run)=&bounded.items[0].kind else {panic!("function")};
    let verum_ast::ty::GenericParamKind::Type {bounds,..}=&run.generics[0].kind else {panic!("type parameter")};
    assert!(matches!(&bounds[0].kind,verum_ast::ty::TypeBoundKind::Callable(ty) if matches!(ty.kind,TypeKind::PureCallable(_))));
    let alias=Parser::new("type Action is pure fn(Int)->Int;").parse_module().unwrap();
    assert!(matches!(&alias.items[0].kind,ItemKind::Type(decl)
        if matches!(&decl.body,verum_ast::decl::TypeDeclBody::Alias(ty) if matches!(ty.kind,TypeKind::PureCallable(_)))));
    for invalid in [
        "pure async fn(Int) -> Int",
        "async pure fn(Int) -> Int",
        "pure Int",
        "pure pure fn(Int) -> Int",
    ] {
        let source = format!("fn take(f: {invalid}) {{}}");
        assert!(Parser::new(&source).parse_module().is_err(), "{source}");
    }
}

#[test]
fn tuple_input_names_survive_formatting_and_refinement_binders_stay_local() {
    for (syntax, named) in [
        ("(key:Int, Bool)", true),
        ("(key:Int where key>0, Bool)", true),
        ("(key:Int,)", true),
        ("(Int where |key| true, Bool)", false),
        ("((key:Int), Bool)", false),
    ] {
        let ty = annotation(syntax);
        let emitted = verum_ast::pretty::format_type(&ty);
        for ty in [&ty, &annotation(&emitted)] {
            let TypeKind::Tuple(parts) = &ty.kind else { panic!("{syntax}: expected tuple") };
            if named {
                assert!(matches!(&parts[0].kind, TypeKind::CallableInput { name, .. } if name.as_str()=="key"), "{syntax} -> {emitted}");
            } else {
                assert!(matches!(&parts[0].kind, TypeKind::Refined { predicate, .. } if predicate.binding.as_ref().is_some_and(|name|name.as_str()=="key")), "{syntax} -> {emitted}");
            }
        }
    }
}
