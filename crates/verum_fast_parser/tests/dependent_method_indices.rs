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
    for source in [
        "Fn(L(x))",
        "Fn(L(x), fn(Int) -> Bool)",
        "Fn(L(R(x), x)) -> Bool",
        "Fn(Type(u)) -> X",
        "Fn(A, B) -> C",
    ] {
        assert!(
            matches!(annotation(source).kind, TypeKind::Generic { .. }),
            "{source}"
        );
    }
    for source in [
        "L<R(x), x>",
        "Wrapper(Inner(T))",
        "Wrapper(List<T>)",
        "Wrapper(Type(u))",
    ] {
        assert!(
            matches!(annotation(source).kind, TypeKind::Generic { .. }),
            "{source}"
        );
    }
}

#[test]
fn a_family_parameter_only_disambiguates_subsequent_inputs_of_its_own_list() {
    let parsed = Parser::new(
        "fn first(a: L(R(Y)), L: fn(X) -> Type, b: L(R(Y))) -> L(R(Y)) { b }
         fn second(c: L(R(Y))) {}",
    )
    .parse_module()
    .unwrap();
    let input = |item: usize, slot: usize| {
        let ItemKind::Function(decl) = &parsed.items[item].kind else {
            panic!("function")
        };
        let FunctionParamKind::Regular { ty, .. } = &decl.params[slot].kind else {
            panic!("input")
        };
        &ty.kind
    };
    assert!(matches!(input(0, 0), TypeKind::Generic { .. }));
    assert!(matches!(input(0, 2), TypeKind::DependentApp { .. }));
    let ItemKind::Function(first) = &parsed.items[0].kind else {
        panic!("function")
    };
    assert!(matches!(
        first.return_type.as_ref().unwrap().kind,
        TypeKind::DependentApp { .. }
    ));
    assert!(matches!(input(1, 0), TypeKind::Generic { .. }));
}

fn family_input(source: &str) -> Type {
    let input = format!("fn accept(X: Type, L: fn(X, X) -> Type, value: {source}) {{}}");
    let module = Parser::new(&input).parse_module().unwrap();
    let ItemKind::Function(decl) = &module.items[0].kind else {
        panic!("function")
    };
    let FunctionParamKind::Regular { ty, .. } = &decl.params[2].kind else {
        panic!("input")
    };
    ty.clone()
}

#[test]
fn nested_indices_keep_their_call_structure_in_every_position() {
    for source in [
        "L(R(x), x)",
        "L(x, R(x))",
        "L(R(x), R(x))",
        "L(R(S(x)), T(y))",
        "L(X, R(x), Z)",
        "L((R(x)), x)",
    ] {
        let ty = family_input(source);
        let TypeKind::DependentApp { value_args, .. } = &ty.kind else {
            panic!("expected indices for {source}");
        };
        assert!(
            value_args
                .iter()
                .any(|arg| matches!(arg.kind, ExprKind::Call { .. } | ExprKind::Paren(_)))
        );
        let formatted = verum_ast::pretty::format_type(&ty);
        assert_eq!(formatted.as_str(), source);
        assert!(matches!(
            family_input(&formatted).kind,
            TypeKind::DependentApp { .. }
        ));
    }
}

#[test]
fn dependent_lists_respect_their_delimiters_even_with_many_indices() {
    let wide = format!("L({}R(x))", "Y, ".repeat(64));
    assert!(matches!(family_input(&wide).kind,
        TypeKind::DependentApp { value_args, .. } if value_args.len() == 65));
    let callable = format!("Fn({wide}) -> Bool");
    assert!(matches!(family_input(&callable).kind,
        TypeKind::Generic { args, .. } if args.len() == 2));
    for invalid in ["L(R(x),,y)", "L(R(x),y", "L(R(x),x))"] {
        let source = format!("fn bad(L: fn(X, X) -> Type, a: {invalid}) {{}}");
        assert!(Parser::new(&source).parse_module().is_err(), "{invalid}");
    }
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

#[test]
fn rank_two_family_scope_reaches_later_domains_and_stops_at_the_callable_boundary() {
    let outer = annotation(
        "fn(fn<M:meta fn(X)->Type,z:meta M(L(i,j))>(
            M(L(i,j)),fn<M>(M(L(i,j)))->M(L(i,j)),M(L(i,j))
        )->M(L(i,j)),M(L(i,j)))->M(L(i,j))",
    );
    let TypeKind::Function { params, return_type, .. } = &outer.kind else {
        panic!("outer callable")
    };
    assert!(matches!(params[1].kind, TypeKind::Generic { .. }));
    assert!(matches!(return_type.kind, TypeKind::Generic { .. }));

    let TypeKind::Rank2Function { type_params, params, return_type, .. } = &params[0].kind else {
        panic!("rank-2 family")
    };
    let verum_ast::ty::GenericParamKind::Meta { ty, .. } = &type_params[1].kind else {
        panic!("dependent domain")
    };
    for input in [ty, &params[0], &params[2], return_type.as_ref()] {
        assert!(matches!(&input.kind, TypeKind::DependentApp { value_args, .. }
            if value_args.len() == 1 && matches!(value_args[0].kind, ExprKind::Call { .. })));
    }
    let TypeKind::Rank2Function { params, return_type, .. } = &params[1].kind else {
        panic!("shadowing type parameter")
    };
    assert!(matches!(params[0].kind, TypeKind::Generic { .. }));
    assert!(matches!(return_type.kind, TypeKind::Generic { .. }));
}
