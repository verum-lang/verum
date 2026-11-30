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
