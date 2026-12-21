//! A name in expression position can refer to a lexical binding even when
//! spelled like a primitive type. Preserve its identity until name resolution.
//! Explicit type operands still use the dedicated property expression.
use verum_ast::{
    BinOp, Expr, ExprKind, FileId, FunctionBody, ItemKind, StmtKind, TypeKind, expr::TypeProperty,
};
use verum_parser::{LosslessParser, VerumParser};

fn parse_expr(source: &str) -> Expr {
    VerumParser::new()
        .parse_expr_str(source, FileId::new(7))
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"))
}

fn assert_named_member(access: &Expr, receiver: &str, member: &str) {
    let ExprKind::Field { expr, field } = &access.kind else {
        panic!("expected a deferred member: {access:?}");
    };
    let ExprKind::Path(path) = &expr.kind else {
        panic!("expected the original binding: {expr:?}");
    };
    let name = path.as_ident().expect("single receiver name");
    assert_eq!(name.name.as_str(), receiver);
    assert_eq!(field.name.as_str(), member);
    assert_eq!(access.span.file_id, FileId::new(7));
    assert_eq!(name.span.start, access.span.start);
    assert_eq!(name.span.end - name.span.start, receiver.len() as u32);
    assert_eq!(field.span.start, name.span.end + 1);
    assert_eq!(field.span.end, access.span.end);
    assert_eq!(field.span.end - field.span.start, member.len() as u32);
}

fn assert_primitive_member(source: &str, expected_type: TypeKind, property: TypeProperty) {
    let (name, member) = source.split_once('.').unwrap();
    let access = parse_expr(source);
    assert_named_member(&access, name, member);
    assert_eq!(TypeProperty::from_str(member), Some(property));

    // The same spelling has a definite meaning in type position.
    let ty = VerumParser::new()
        .parse_type_str(name, FileId::new(7))
        .unwrap();
    assert_eq!(ty.kind, expected_type);
}

#[test]
fn test_parse_int_size() {
    assert_primitive_member("Int.size", TypeKind::Int, TypeProperty::Size);
}

#[test]
fn test_parse_float_alignment() {
    assert_primitive_member("Float.alignment", TypeKind::Float, TypeProperty::Alignment);
}

#[test]
fn test_parse_bool_stride() {
    assert_primitive_member("Bool.stride", TypeKind::Bool, TypeProperty::Stride);
}

#[test]
fn test_parse_int_min() {
    assert_primitive_member("Int.min", TypeKind::Int, TypeProperty::Min);
}

#[test]
fn test_parse_int_max() {
    assert_primitive_member("Int.max", TypeKind::Int, TypeProperty::Max);
}

#[test]
fn test_parse_int_bits() {
    assert_primitive_member("Int.bits", TypeKind::Int, TypeProperty::Bits);
}

#[test]
fn test_parse_text_name() {
    assert_primitive_member("Text.name", TypeKind::Text, TypeProperty::Name);
}

#[test]
fn test_parse_char_size() {
    assert_primitive_member("Char.size", TypeKind::Char, TypeProperty::Size);
}

#[test]
fn test_parse_custom_type_size() {
    assert_named_member(&parse_expr("MyType.size"), "MyType", "size");
    let ty = VerumParser::new()
        .parse_type_str("MyType", FileId::new(7))
        .unwrap();
    let TypeKind::Path(path) = ty.kind else {
        panic!("expected custom type")
    };
    assert_eq!(path.as_ident().unwrap().name.as_str(), "MyType");
}

#[test]
fn test_parse_qualified_type_alignment() {
    let access = parse_expr("std.collections.List.alignment");
    let ExprKind::Field {
        expr: list,
        field: alignment,
    } = &access.kind
    else {
        panic!("alignment")
    };
    assert_eq!(alignment.name.as_str(), "alignment");
    let ExprKind::Field { expr, field } = &list.kind else {
        panic!("List")
    };
    assert_eq!(field.name.as_str(), "List");
    assert_named_member(expr, "std", "collections");
}

#[test]
fn test_parse_regular_field_access() {
    assert_named_member(&parse_expr("x.length"), "x", "length");
    assert_eq!(TypeProperty::from_str("length"), None);
}

#[test]
fn test_parse_value_size_field() {
    for name in ["value", "Value", "Int", "T"] {
        assert_named_member(&parse_expr(&format!("{name}.size")), name, "size");
    }
}

#[test]
fn test_type_property_in_let() {
    // The parameter shadows the primitive only in the second declaration.
    // Both initializers must reach the type checker with the same syntax.
    let source = "type Cell is { size: Bool };
        fn reflected() -> Int { let n = Int.size; n }
        fn shadowed(Int: Cell) -> Bool { let n = Int.size; n }";
    let file = FileId::new(7);
    let canonical = VerumParser::new().parse_module_str(source, file).unwrap();
    let lossless = LosslessParser::new().parse(source, file);
    assert!(lossless.ok(), "{:?}", lossless.errors);
    assert_eq!(lossless.text(), source);
    for module in [&canonical, &lossless.module] {
        assert_eq!(module.items.len(), 3);
        for item in module.items.iter().skip(1) {
            let ItemKind::Function(function) = &item.kind else {
                panic!("function")
            };
            let Some(FunctionBody::Block(block)) = &function.body else {
                panic!("block")
            };
            let StmtKind::Let {
                value: Some(value), ..
            } = &block.stmts[0].kind
            else {
                panic!("initializer")
            };
            assert_named_member(value, "Int", "size");
            assert_eq!(
                &source[value.span.start as usize..value.span.end as usize],
                "Int.size"
            );
        }
    }
}

#[test]
fn test_type_property_in_comparison() {
    let expr = parse_expr("Int.size == 8");
    let ExprKind::Binary { op, left, right } = &expr.kind else {
        panic!("comparison")
    };
    assert_eq!(*op, BinOp::Eq);
    assert_named_member(left, "Int", "size");
    assert!(matches!(right.kind, ExprKind::Literal(_)));
}

#[test]
fn test_type_property_as_function_arg() {
    let expr = parse_expr("allocate(MyStruct.size)");
    let ExprKind::Call { args, .. } = &expr.kind else {
        panic!("call")
    };
    assert_eq!(args.len(), 1);
    assert_named_member(&args[0], "MyStruct", "size");
}

#[test]
fn explicit_type_operands_are_distinct_from_deferred_members() {
    let ExprKind::TypeProperty { ty, property } = parse_expr("().size").kind else {
        panic!("expected explicit unit property");
    };
    assert_eq!(ty.kind, TypeKind::Unit);
    assert_eq!(property, TypeProperty::Size);
    let ExprKind::TypeProperty { ty, property } = parse_expr("List<Int>.alignment").kind else {
        panic!("expected explicit generic type property");
    };
    assert!(matches!(ty.kind, TypeKind::Generic { .. }));
    assert_eq!(property, TypeProperty::Alignment);
}

fn initializer(module: &verum_ast::Module) -> &Expr {
    let ItemKind::Function(function) = &module.items[0].kind else {
        panic!("function")
    };
    let Some(FunctionBody::Block(block)) = &function.body else {
        panic!("body")
    };
    assert_eq!(
        block.stmts.len(),
        1,
        "member must remain inside the initializer"
    );
    let StmtKind::Let {
        value: Some(expr), ..
    } = &block.stmts[0].kind
    else {
        panic!("initializer")
    };
    expr
}

#[test]
fn lossless_access_matches_the_compiler_including_method_arguments() {
    use verum_syntax::SyntaxKind;
    for (rhs, methods) in [
        ("row.caption", 0),
        ("row.field", 0),
        ("row.group.owner.display", 0),
        ("row.left == other.right", 0),
        ("().size", 0),
        ("row.size(1, other.height)", 1),
        ("row.m(foo(x))", 1),
        ("foo(x).size", 0),
        ("foo().lookup(row.field, bar(x, 2)).size", 1),
        ("row.group.fetch(1, other.id).entry.label", 1),
        ("row.first(1).second(other.fetch(2), 3).count", 3),
    ] {
        let source = format!("fn probe() {{ let n = {rhs}; n }}");
        let file = FileId::new(7);
        let canonical = VerumParser::new().parse_module_str(&source, file).unwrap();
        let parsed = LosslessParser::new().parse(&source, file);
        assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source);
        assert_eq!(
            initializer(&parsed.module),
            initializer(&canonical),
            "{rhs}"
        );
        assert_eq!(
            parsed
                .syntax()
                .descendant_nodes()
                .filter(|n| n.kind() == SyntaxKind::METHOD_CALL_EXPR)
                .count(),
            methods,
            "{rhs}"
        );
    }
}

#[test]
fn method_call_nesting_is_bounded_and_incomplete_input_stays_lossless() {
    let file = FileId::new(7);
    for (depth, accepted) in [(64, true), (65, false), (4096, false)] {
        let source = format!(
            "fn probe() {{ let n = {}x{}; n }}\nfn after() {{}}",
            "row.m(".repeat(depth),
            ")".repeat(depth)
        );
        let parsed = LosslessParser::new().parse(&source, file);
        assert_eq!(parsed.ok(), accepted, "{depth}: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source);
        assert_eq!(parsed.module.items.len(), 2);
        if accepted {
            let mut value = initializer(&parsed.module);
            for _ in 0..depth {
                let ExprKind::MethodCall { method, args, .. } = &value.kind else {
                    panic!("nested call")
                };
                assert_eq!(method.name.as_str(), "m");
                assert_eq!(args.len(), 1);
                value = &args[0];
            }
            assert!(matches!(value.kind, ExprKind::Path(_)));
        }
    }
    for source in [
        "fn probe() { let n = row.m(",
        "fn probe() { let n = row.m(row.m(1); }\nfn after() {}",
    ] {
        let parsed = LosslessParser::new().parse(source, file);
        assert_eq!(parsed.text(), source);
        assert!(!parsed.ok());
        if source.contains("after") {
            assert_eq!(parsed.module.items.len(), 2);
        }
    }
}

#[test]
fn argument_recovery_distinguishes_unhandled_starters_from_unclosed_calls() {
    for rhs in ["f(&x)", "f([1, 2])", "row.m(&x)", "row.m([1, 2])"] {
        let source = format!("fn probe() {{ let n = {rhs}; n }}");
        VerumParser::new()
            .parse_module_str(&source, FileId::new(7))
            .unwrap();
        let parsed = verum_parser::EventBasedParser::parse_source(&source);
        assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source);
    }
}

#[test]
fn parentheses_and_mixed_calls_share_the_nesting_budget() {
    for prefix in ["(", "row.m((", "f(row.m(("] {
        let n = 2048;
        let source = format!(
            "fn probe() {{ let n = {}x{}; n }}\nfn after() {{}}",
            prefix.repeat(n),
            ")".repeat(n * prefix.matches('(').count())
        );
        let parsed = LosslessParser::new().parse(&source, FileId::new(7));
        assert_eq!(parsed.text(), source);
        assert_eq!(parsed.module.items.len(), 2);
        assert!(
            parsed
                .errors
                .iter()
                .any(|err| err.to_string().contains("expression nesting"))
        );
    }
}
