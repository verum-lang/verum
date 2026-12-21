//! A contextual name has the same lexical role as any other local. Keep
//! contract and proof tokens in their own syntactic contexts.
use verum_ast::{Block, FileId, FunctionBody, ItemKind, Module, StmtKind};
use verum_parser::{EventBasedParser, LosslessParser, VerumParser};
use verum_syntax::SyntaxKind;

fn body(module: &Module) -> &Block {
    let ItemKind::Function(f) = &module.items[0].kind else {
        panic!("function")
    };
    let Some(FunctionBody::Block(block)) = &f.body else {
        panic!("block")
    };
    block
}

#[test]
fn ordinary_bindings_and_references_agree_with_the_compiler() {
    for (name, value) in [
        ("result", "42"),
        ("result", "row.caption"),
        ("protocol", "input"),
        ("stream", "1 + 2"),
        ("proof", "input"),
        ("requires", "input"),
    ] {
        let source = format!("fn probe() {{ let {name} = {value}; {name} }}");
        let file = FileId::new(5);
        let canonical = VerumParser::new().parse_module_str(&source, file).unwrap();
        let parsed = LosslessParser::new().parse(&source, file);
        assert_eq!(parsed.text(), source);
        assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
        let (actual, expected) = (body(&parsed.module), body(&canonical));
        assert_eq!(actual.stmts.len(), 1, "{source}");
        assert!(
            matches!(actual.stmts[0].kind, StmtKind::Let { .. }),
            "{source}"
        );
        assert_eq!(actual.stmts[0].kind, expected.stmts[0].kind, "{source}");
        assert_eq!(actual.expr, expected.expr, "{source}");
        assert_eq!(
            parsed
                .syntax()
                .descendant_tokens()
                .filter(|t| t.text() == name && t.kind() == SyntaxKind::IDENT)
                .count(),
            2,
            "{source}"
        );
    }
}

#[test]
fn keywords_in_contracts_proofs_and_invalid_patterns_keep_their_roles() {
    for (source, word, kind) in [
        (
            "fn same(x: Int) -> Int ensures result == x { x }",
            "result",
            SyntaxKind::RESULT_KW,
        ),
        (
            "theorem same(x: Int): x == x proof by reflexivity;",
            "proof",
            SyntaxKind::PROOF_KW,
        ),
        ("fn f() { let if = 42; }", "if", SyntaxKind::IF_KW),
        ("fn f() { let mut fn = 42; }", "fn", SyntaxKind::FN_KW),
    ] {
        let parsed = EventBasedParser::parse_source(source);
        assert_eq!(parsed.text(), source);
        let tokens = parsed
            .syntax()
            .descendant_tokens()
            .filter(|t| t.text() == word)
            .map(|t| t.kind())
            .collect::<verum_common::List<_>>();
        assert!(
            !tokens.is_empty() && tokens.iter().all(|&k| k == kind),
            "{source}: {tokens:?}"
        );
    }
}
