//! Regression tests for IDE lossless parser visibility, `<->`/`implies`
//! operators, and single-source-of-truth `token_kind_to_syntax_kind` parity.

use verum_ast::decl::{ItemKind, TypeDeclBody, Visibility};
use verum_ast::expr::{BinOp, ExprKind};
use verum_ast::stmt::StmtKind;
use verum_ast::ty::PathSegment;
use verum_ast::FileId;
use verum_common::{List, Maybe, Text};
use verum_lexer::token::{FloatLiteral, IntegerLiteral, InterpolatedStringLiteral, TaggedLiteralData, TaggedLiteralDelimiter};
use verum_lexer::TokenKind;
use verum_parser::recovery::recovery_sets;
use verum_parser::{
    syntax_to_ast, token_kind_to_syntax_kind, EventBasedParser, LosslessParser,
    RecoveringEventParser,
};
use verum_syntax::{SyntaxElement, SyntaxKind, SyntaxNode};

fn collect_token_kinds(node: &SyntaxNode) -> List<SyntaxKind> {
    let mut kinds = List::new();
    for elem in node.children() {
        match elem {
            SyntaxElement::Token(tok) if !tok.kind().is_trivia() => kinds.push(tok.kind()),
            SyntaxElement::Node(child) => {
                for k in collect_token_kinds(&child) {
                    kinds.push(k);
                }
            }
            _ => {}
        }
    }
    kinds
}

#[test]
fn lossless_parser_handles_public_fn_and_modifiers() {
    for (source, expected_name, expected_vis) in [
        ("public fn greet() -> Int { 1 }", "greet", Visibility::Public),
        ("pub fn legacy() -> Int { 1 }", "legacy", Visibility::Public),
        ("public async fn fetch() -> Int { 1 }", "fetch", Visibility::Public),
        ("public pure fn square(x: Int) -> Int { x }", "square", Visibility::Public),
        ("public(cog) fn internal_helper() { }", "internal_helper", Visibility::PublicCrate),
        ("public(crate) fn crate_helper() { }", "crate_helper", Visibility::PublicCrate),
        ("public(super) fn parent_helper() { }", "parent_helper", Visibility::PublicSuper),
        ("internal fn pkg_only() { }", "pkg_only", Visibility::Internal),
        ("protected fn sub_only() { }", "sub_only", Visibility::Protected),
        ("private fn local_only() { }", "local_only", Visibility::Private),
    ] {
        let parsed = LosslessParser::new().parse(source, FileId::new(1));
        assert!(parsed.ok(), "parse errors on `{source}`: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source, "lossless round-trip failed for `{source}`");
        assert_eq!(parsed.module.items.len(), 1, "expected 1 item for `{source}`");

        let ItemKind::Function(func) = &parsed.module.items[0].kind else {
            panic!("expected Function item for `{source}`");
        };
        assert_eq!(func.name.name.as_str(), expected_name, "wrong fn name for `{source}`");
        assert_eq!(func.visibility, expected_vis, "wrong visibility for `{source}`");
    }
}

#[test]
fn lossless_parser_handles_public_in_path_visibility() {
    let source = "public(in cog.net.http) fn dispatch(req: Int) -> Int { req }";
    let parsed = LosslessParser::new().parse(source, FileId::new(2));
    assert!(parsed.ok(), "parse errors: {:?}", parsed.errors);
    assert_eq!(parsed.text(), source);
    assert_eq!(parsed.module.items.len(), 1);

    let ItemKind::Function(func) = &parsed.module.items[0].kind else {
        panic!("expected Function item");
    };
    assert_eq!(func.name.name.as_str(), "dispatch");
    let Visibility::PublicIn(path) = &func.visibility else {
        panic!("expected Visibility::PublicIn, got {:?}", func.visibility);
    };
    assert_eq!(path.segments.len(), 3);
    assert!(matches!(path.segments[0], PathSegment::Cog));
    assert!(matches!(&path.segments[1], PathSegment::Name(id) if id.name.as_str() == "net"));
    assert!(matches!(&path.segments[2], PathSegment::Name(id) if id.name.as_str() == "http"));
}

#[test]
fn lossless_parser_handles_public_types_and_restricted_fields() {
    let source = "public(crate) type Record is { public a: Int, public(super) b: Int, internal c: Int, internal: Bool };";
    let parsed = LosslessParser::new().parse(source, FileId::new(3));
    assert!(parsed.ok(), "parse errors: {:?}", parsed.errors);
    assert_eq!(parsed.text(), source);
    assert_eq!(parsed.module.items.len(), 1);

    let ItemKind::Type(ty) = &parsed.module.items[0].kind else {
        panic!("expected Type item");
    };
    assert_eq!(ty.name.name.as_str(), "Record");
    assert_eq!(ty.visibility, Visibility::PublicCrate);

    let TypeDeclBody::Record(fields) = &ty.body else {
        panic!("expected record body");
    };
    assert_eq!(fields.len(), 4);
    assert_eq!(fields[0].name.name.as_str(), "a");
    assert_eq!(fields[0].visibility, Visibility::Public);
    assert_eq!(fields[1].name.name.as_str(), "b");
    assert_eq!(fields[1].visibility, Visibility::PublicSuper);
    assert_eq!(fields[2].name.name.as_str(), "c");
    assert_eq!(fields[2].visibility, Visibility::Internal);
    assert_eq!(fields[3].name.name.as_str(), "internal");
    assert_eq!(fields[3].visibility, Visibility::Private);
}

#[test]
fn lossless_parser_handles_public_type_variants_and_in_path() {
    let source = "public(in super.api) type Result<T> is Ok(T) | Err(Int);";
    let parsed = LosslessParser::new().parse(source, FileId::new(4));
    assert!(parsed.ok(), "parse errors: {:?}", parsed.errors);
    assert_eq!(parsed.text(), source);
    assert_eq!(parsed.module.items.len(), 1);

    let ItemKind::Type(ty) = &parsed.module.items[0].kind else {
        panic!("expected Type item");
    };
    assert_eq!(ty.name.name.as_str(), "Result");
    let Visibility::PublicIn(path) = &ty.visibility else {
        panic!("expected Visibility::PublicIn, got {:?}", ty.visibility);
    };
    assert_eq!(path.segments.len(), 2);
    assert!(matches!(path.segments[0], PathSegment::Super));
    assert!(matches!(&path.segments[1], PathSegment::Name(id) if id.name.as_str() == "api"));
}

#[test]
fn iff_maps_to_distinct_syntax_kind_and_binop_not_lt_eq() {
    assert_eq!(token_kind_to_syntax_kind(&TokenKind::Iff), SyntaxKind::IFF);
    assert_eq!(token_kind_to_syntax_kind(&TokenKind::LtEq), SyntaxKind::LT_EQ);
    assert_ne!(
        token_kind_to_syntax_kind(&TokenKind::Iff),
        token_kind_to_syntax_kind(&TokenKind::LtEq),
        "`<->` must never collapse into `<=`"
    );
    assert_eq!(token_kind_to_syntax_kind(&TokenKind::Implies), SyntaxKind::IMPLIES_KW);

    // Full lossless parse -> CST -> AST for `<->`, `implies`, and `<=`
    for (op_src, expected_syntax, expected_binop) in [
        ("<->", SyntaxKind::IFF, BinOp::Iff),
        ("implies", SyntaxKind::IMPLIES_KW, BinOp::Imply),
        ("<=", SyntaxKind::LT_EQ, BinOp::Le),
    ] {
        let source = format!("public fn check(p: Bool, q: Bool) -> Bool {{ let r = p {op_src} q; }}");
        let parsed = EventBasedParser::new().parse(&source, FileId::new(5));
        assert!(parsed.ok(), "event parse errors on `{source}`: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source);

        let token_kinds = collect_token_kinds(&parsed.syntax());
        assert!(
            token_kinds.contains(&expected_syntax),
            "expected token kind {:?} in CST for `{source}`, got {:?}",
            expected_syntax,
            token_kinds
        );

        let ast = syntax_to_ast(&source, &parsed.syntax(), FileId::new(5));
        assert!(ast.errors.is_empty(), "AST errors on `{source}`: {:?}", ast.errors);
        let ItemKind::Function(func) = &ast.module.items[0].kind else {
            panic!("expected Function item");
        };
        assert_eq!(func.visibility, Visibility::Public);
        let Maybe::Some(verum_ast::decl::FunctionBody::Block(block)) = &func.body else {
            panic!("expected block body");
        };
        let StmtKind::Let { value: Maybe::Some(expr), .. } = &block.stmts[0].kind else {
            panic!("expected let statement with initializer");
        };
        let ExprKind::Binary { op, .. } = &expr.kind else {
            panic!("expected Binary expression for `{op_src}`, got {:?}", expr.kind);
        };
        assert_eq!(*op, expected_binop, "wrong BinOp for `{op_src}`");
    }
}

#[test]
fn token_kind_to_syntax_kind_is_unified_across_recovery_and_parsers() {
    // Recovery sets previously failed on `public`, `internal`, `protected`, `private`,
    // `is`, `implies`, `<->`, proof keywords, etc. because recovery.rs had a separate
    // incomplete table with `_ => SyntaxKind::ERROR`.
    assert!(recovery_sets::ITEM_RECOVERY.contains_token(&TokenKind::Public));
    assert!(recovery_sets::ITEM_RECOVERY.contains_token(&TokenKind::Pub));
    assert!(recovery_sets::ITEM_RECOVERY.contains_token(&TokenKind::Internal));
    assert!(recovery_sets::ITEM_RECOVERY.contains_token(&TokenKind::Protected));
    assert!(recovery_sets::ITEM_RECOVERY.contains_token(&TokenKind::Private));
    assert!(recovery_sets::FIELD_RECOVERY.contains_token(&TokenKind::Public));
    assert!(recovery_sets::FIELD_RECOVERY.contains_token(&TokenKind::Internal));

    // Verify no valid non-Error token collapses to SyntaxKind::ERROR
    let valid_tokens = [
        TokenKind::Let,
        TokenKind::Fn,
        TokenKind::Is,
        TokenKind::Type,
        TokenKind::Public,
        TokenKind::Pub,
        TokenKind::Internal,
        TokenKind::Protected,
        TokenKind::Private,
        TokenKind::Cog,
        TokenKind::Super,
        TokenKind::In,
        TokenKind::Link,
        TokenKind::Mount,
        TokenKind::Implies,
        TokenKind::Iff,
        TokenKind::Theorem,
        TokenKind::Lemma,
        TokenKind::Axiom,
        TokenKind::Corollary,
        TokenKind::Proof,
        TokenKind::Forall,
        TokenKind::Exists,
        TokenKind::Requires,
        TokenKind::Ensures,
        TokenKind::Invariant,
        TokenKind::Decreases,
        TokenKind::Affine,
        TokenKind::Linear,
        TokenKind::Pure,
        TokenKind::Unsafe,
        TokenKind::Meta,
        TokenKind::QuoteKeyword,
        TokenKind::Stage,
        TokenKind::Lift,
        TokenKind::Dollar,
        TokenKind::ColonColon,
        TokenKind::DotDotDot,
        TokenKind::LtLtEq,
        TokenKind::GtGtEq,
        TokenKind::Integer(IntegerLiteral {
            raw_value: Text::from("1"),
            base: 10,
            suffix: Maybe::None,
        }),
        TokenKind::Float(FloatLiteral {
            value: 1.5,
            suffix: Maybe::None,
            raw: Text::from("1.5"),
        }),
        TokenKind::InterpolatedString(InterpolatedStringLiteral {
            prefix: Text::from("f"),
            content: Text::from("hi"),
            raw: false,
        }),
        TokenKind::TaggedLiteral(TaggedLiteralData {
            tag: Text::from("rx"),
            content: Text::from("a+"),
            delimiter: TaggedLiteralDelimiter::Quote,
        }),
        TokenKind::ByteString(vec![1, 2]),
        TokenKind::ContractLiteral(Text::from("requires x > 0")),
        TokenKind::HexColor(Text::from("#FF00AA")),
        TokenKind::Lifetime(Text::from("a")),
        TokenKind::Ident(Text::from("x")),
        TokenKind::Eof,
    ];

    for tok in &valid_tokens {
        assert_ne!(
            token_kind_to_syntax_kind(tok),
            SyntaxKind::ERROR,
            "valid token {tok:?} must not map to SyntaxKind::ERROR"
        );
    }
    assert_eq!(token_kind_to_syntax_kind(&TokenKind::Error), SyntaxKind::ERROR);

    // RecoveringEventParser uses the exact same table and parses `public fn` without errors
    let mut rec = RecoveringEventParser::new();
    let res = rec.parse("public(cog) fn recovered() { let x = a <-> b; }", FileId::new(6));
    assert!(res.ok(), "RecoveringEventParser errors: {:?}", res.errors);
    assert_eq!(res.text(), "public(cog) fn recovered() { let x = a <-> b; }");
    assert!(collect_token_kinds(&res.syntax()).contains(&SyntaxKind::IFF));
}
