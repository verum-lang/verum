use verum_ast::{FileId, ItemKind};
use verum_parser::{EventBasedParser, LosslessParser, Parser};
use verum_syntax::SyntaxKind;

#[test]
fn contextual_name_and_generator_marker_match_the_compiler() {
    for source in [
        "fn* gen() { }",
        "async fn* gen() -> Int { }",
        "public async fn /* note */ * gen<T>(x: T) -> T { }",
        "fn gen() { }",
        "fn* set() { }",
        "fn* numbers() -> Int { }",
    ] {
        let module = Parser::new(source).parse_module().unwrap();
        let parsed = LosslessParser::new().parse(source, FileId::new(73));
        let item = EventBasedParser::parse_item(source);
        assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
        assert!(item.ok(), "{source}: {:?}", item.errors);
        assert_eq!(item.text(), source);
        assert_eq!(parsed.text(), source);
        assert_eq!(parsed.module.items.len(), 1);
        let ItemKind::Function(expected) = &module.items[0].kind else {
            panic!("compiler function")
        };
        let ItemKind::Function(actual) = &parsed.module.items[0].kind else {
            panic!("editor function")
        };
        assert_eq!(actual.name.name, expected.name.name);
        assert_eq!(actual.is_generator, expected.is_generator);
        assert_eq!(actual.is_async, expected.is_async);
        assert_eq!(actual.name.span.file_id, FileId::new(73));
        assert_eq!(
            &source[actual.name.span.start as usize..actual.name.span.end as usize],
            actual.name.name.as_str()
        );
    }
}

#[test]
fn misplaced_and_missing_markers_cannot_capture_the_next_declaration() {
    for (bad, offender) in [
        ("fn** broken() {}", "**"),
        ("fn* *broken() {}", "*broken"),
        ("fn* () {}", "() {}"),
        ("fn* if() {}", "if"),
        ("fn broken*() {}", "*"),
        ("fn* ", "async"),
    ] {
        let source = format!("fn before() {{ }}\n// γ\n{bad} async fn after() {{ }}");
        assert!(Parser::new(&source).parse_module().is_err(), "{source}");
        let parsed = LosslessParser::new().parse(&source, FileId::new(22));
        assert_eq!(parsed.text(), source);
        assert!(!parsed.ok(), "{source}");
        let error = &parsed.errors[0];
        assert_eq!(
            error.span.start as usize,
            source.rfind(offender).unwrap(),
            "{source}"
        );
        assert_eq!(error.span.file_id, FileId::new(22));
        assert_eq!(parsed.module.items.len(), 2, "{source}");
        let ItemKind::Function(next) = &parsed.module.items[1].kind else {
            panic!("next function")
        };
        assert!(next.is_async && !next.is_generator);
        assert_eq!(next.name.name.as_str(), "after");
    }
}

#[test]
fn multiplication_does_not_mark_neighbouring_functions_as_generators() {
    let source = "fn mul(x: Int) -> Int { x * 2 } fn* gen() {} fn scale(x: Int) -> Int { x * 3 }";
    let parsed = LosslessParser::new().parse(source, FileId::new(9));
    assert!(parsed.ok(), "{:?}", parsed.errors);
    assert_eq!(parsed.text(), source);
    let functions = parsed.syntax();
    let mut defs = functions
        .child_nodes()
        .filter(|node| node.kind() == SyntaxKind::FN_DEF);
    for (index, expected) in [false, true, false].into_iter().enumerate() {
        let ItemKind::Function(f) = &parsed.module.items[index].kind else {
            panic!("function")
        };
        assert_eq!(f.is_generator, expected);
        let def = defs.next().unwrap();
        assert_eq!(
            def.child_tokens()
                .filter(|token| token.kind() == SyntaxKind::STAR)
                .count(),
            usize::from(expected)
        );
        let body = def
            .child_nodes()
            .find(|node| node.kind() == SyntaxKind::BLOCK)
            .unwrap();
        assert_eq!(
            body.child_nodes()
                .any(|node| node.kind() == SyntaxKind::BINARY_EXPR),
            !expected
        );
    }
    assert!(defs.next().is_none());
}

#[test]
fn yield_keeps_its_complete_operand_and_file_offsets() {
    use verum_ast::{BinOp, ExprKind, FunctionBody, StmtKind};
    for prefix in ["fn*", "async fn*"] {
        let source = format!("// π\n{prefix} gen(x: Int) -> Int {{ yield x * 3; yield x; }}");
        let parsed = LosslessParser::new().parse(&source, FileId::new(75));
        assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source);
        assert!(Parser::new(&source).parse_module().is_ok());
        let ItemKind::Function(f) = &parsed.module.items[0].kind else {
            panic!("function")
        };
        let Some(FunctionBody::Block(body)) = &f.body else {
            panic!("body")
        };
        assert_eq!(body.stmts.len(), 2);
        assert!(body.expr.is_none());
        for (i, stmt) in body.stmts.iter().enumerate() {
            let StmtKind::Expr {
                expr,
                has_semi: true,
            } = &stmt.kind
            else {
                panic!("statement {stmt:?}")
            };
            let ExprKind::Yield(value) = &expr.kind else {
                panic!("yield")
            };
            assert_eq!(value.span.file_id, FileId::new(75));
            assert_eq!(
                &source[value.span.start as usize..value.span.end as usize],
                ["x * 3", "x"][i]
            );
            assert_eq!(
                matches!(value.kind, ExprKind::Binary { op: BinOp::Mul, .. }),
                i == 0
            );
        }
    }
}

#[test]
fn missing_yield_value_keeps_the_next_function() {
    let source = "fn* gen() -> Int { yield; } fn valid() {}";
    let parsed = LosslessParser::new().parse(source, FileId::new(71));
    assert!(Parser::new(source).parse_module().is_err());
    assert_eq!(parsed.text(), source);
    assert!(!parsed.ok());
    assert_eq!(
        parsed.errors[0].span.start as usize,
        source.find(';').unwrap()
    );
    assert_eq!(parsed.module.items.len(), 2);
    let ItemKind::Function(f) = &parsed.module.items[1].kind else {
        panic!("function")
    };
    assert_eq!(f.name.name.as_str(), "valid");
}

#[test]
fn context_clauses_preserve_the_following_body_in_all_function_kinds() {
    use verum_ast::{BinOp, ExprKind, FunctionBody, StmtKind};
    for head in ["fn", "async fn", "fn*", "async fn*"] {
        for (contexts, count) in [("using Clock", 1), ("using [Clock, Logger as log]", 2)] {
            let generator = head.ends_with('*');
            let body = if generator { "yield x * 3;" } else { "x * 3" };
            let source =
                format!("{head} gen(x: Int) -> Int {contexts} {{ {body} }} fn after() {{ }}");
            let expected = Parser::new(&source).parse_module().unwrap();
            let parsed = LosslessParser::new().parse(&source, FileId::new(12));
            assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
            assert_eq!(parsed.text(), source);
            assert_eq!(parsed.module.items.len(), 2);
            let ItemKind::Function(compiler) = &expected.items[0].kind else {
                panic!("compiler")
            };
            let ItemKind::Function(f) = &parsed.module.items[0].kind else {
                panic!("editor")
            };
            assert_eq!(f.is_generator, compiler.is_generator);
            assert_eq!(f.contexts.len(), count);
            for (actual, reference) in f.contexts.iter().zip(compiler.contexts.iter()) {
                assert_eq!(actual.span.file_id, FileId::new(12));
                assert_eq!(actual.span.start, reference.span.start);
                assert_eq!(actual.span.end, reference.span.end);
                assert_eq!(actual.alias.is_some(), reference.alias.is_some());
            }
            let Some(FunctionBody::Block(block)) = &f.body else {
                panic!("body")
            };
            let product = if generator {
                let StmtKind::Expr { expr, .. } = &block.stmts[0].kind else {
                    panic!("yield")
                };
                let ExprKind::Yield(value) = &expr.kind else {
                    panic!("yield operand")
                };
                value
            } else {
                block.expr.as_ref().unwrap()
            };
            assert!(matches!(
                product.kind,
                ExprKind::Binary { op: BinOp::Mul, .. }
            ));
        }
    }
}

#[test]
fn invalid_context_clauses_do_not_consume_an_adjacent_function() {
    for clause in ["using []", "using [123]", "using Clock using [Clock]"] {
        let source = format!("async fn* gen() -> Int {clause} {{ yield 2; }} fn valid() {{}}");
        let parsed = LosslessParser::new().parse(&source, FileId::new(19));
        assert!(!parsed.ok(), "{source}");
        assert!(Parser::new(&source).parse_module().is_err());
        assert_eq!(parsed.text(), source);
        assert_eq!(parsed.module.items.len(), 2);
        let ItemKind::Function(f) = &parsed.module.items[1].kind else {
            panic!("function")
        };
        assert_eq!(f.name.name.as_str(), "valid");
    }
}
