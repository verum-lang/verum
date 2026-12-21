//! The green sink consumes the next source token for every token event. Checking
//! the reconstructed text alone misses events that assign the wrong token kind.
use verum_ast::{FileId, ItemKind};
use verum_lexer::lossless::LosslessLexer;
use verum_parser::{EventBasedParser, LosslessParser, token_kind_to_syntax_kind};
use verum_syntax::{SyntaxKind, SyntaxNode};

fn assert_aligned(source: &str, root: &SyntaxNode) {
    assert_eq!(root.text(), source);
    let tokens = LosslessLexer::new(source, FileId::new(3)).tokenize();
    let mut actual = root.descendant_tokens().filter(|t| !t.kind().is_trivia());
    for rich in &tokens {
        let expected = &rich.token;
        let span = expected.span;
        let token = actual.next().expect("missing source token");
        assert_eq!(token.text_range().start(), span.start);
        assert_eq!(token.text_range().end(), span.end);
        assert_eq!(
            token.kind(),
            token_kind_to_syntax_kind(&expected.kind),
            "token {:?} at byte {}",
            token.text(),
            span.start
        );
    }
    assert!(actual.next().is_none());
}

#[test]
fn pattern_modifiers_and_recovery_never_replay_their_prefixes() {
    let source = "fn values(mut x: Int) { let mut count = x; let ref mut other = count; }";
    let root = EventBasedParser::parse_source(source).syntax();
    assert_aligned(source, &root);
    let mut bindings = root
        .descendant_nodes()
        .filter(|n| n.kind() == SyntaxKind::IDENT_PAT);
    for pattern in ["mut x", "mut count", "ref mut other"] {
        assert_eq!(bindings.next().unwrap().text().trim(), pattern);
    }
    assert!(bindings.next().is_none());

    for prefix in [
        "fn f() { let mut values = [0.0; 49]; let (left, right) = pair; }",
        "fn f() { let mut }",
        "fn f(a: &mut ) {}",
        "fn f(&mut ) {}",
        "fn f<const >() {}",
    ] {
        let text = format!(
            "{prefix}\n@verify(certified) public theorem same(x: Int): x == x proof by reflexivity;"
        );
        let root = EventBasedParser::parse_source(&text).syntax();
        assert_aligned(&text, &root);
        assert!(
            root.child_nodes()
                .any(|node| node.kind() == SyntaxKind::THEOREM_DEF)
        );
    }
}

#[test]
fn nested_binary_operands_keep_their_parents_and_the_following_proof() {
    for expression in ["(x+y)+z", "f(x+y)+z", "(x+y)+z+w", "f(x+y)+g(y+z)+w"] {
        let source = format!(
            "fn sum(x: Int, y: Int, z: Int, w: Int) -> Int {{ {expression} }}\n\
             @verify(certified)\npublic theorem same(x: Int): x == x {{ proof by reflexivity }}\n"
        );
        let parsed = EventBasedParser::parse_source(&source);
        let root = parsed.syntax();
        assert_aligned(&source, &root);
        let function = root
            .child_nodes()
            .find(|n| n.kind() == SyntaxKind::FN_DEF)
            .unwrap();
        let block = function
            .child_nodes()
            .find(|n| n.kind() == SyntaxKind::BLOCK)
            .unwrap();
        let outer = block.child_nodes().next().unwrap();
        assert_eq!(outer.kind(), SyntaxKind::BINARY_EXPR, "{expression}");
        assert_eq!(outer.text().trim(), expression);
        let inner = outer
            .descendant_nodes()
            .find(|node| node.kind() == SyntaxKind::BINARY_EXPR && node.text().trim() == "x+y");
        assert!(inner.is_some(), "{expression}");
        assert!(
            root.child_nodes()
                .any(|n| n.kind() == SyntaxKind::THEOREM_DEF)
        );
    }
}

#[test]
fn attributed_proofs_keep_every_token_and_the_following_function_aligned() {
    let source = "// λ and 🧭\r\n@verify(certified)
public theorem identity(): Carrier == Carrier { proof by reflexivity }
@verify(certified)
public theorem bounds(
    a: Int,
    b: Int,
):
    // A multiline proposition with calls and a trailing proof
    ((a >= 0 && b >= 0) -> check(a, b))
{
    proof {
        have h_ok: check(1, 2) by smt;
        smt
    }
}
public pure fn check(a: Int, b: Int) -> Bool { a + b >= 0 }
";
    let parsed = EventBasedParser::parse_source(source);
    assert_aligned(source, &parsed.syntax());
    assert!(parsed.ok(), "{:?}", parsed.errors);
    let root = parsed.syntax();
    let mut proofs = root
        .child_nodes()
        .filter(|n| n.kind() == SyntaxKind::THEOREM_DEF);
    let first = proofs.next().unwrap();
    assert_eq!(
        first.child_token_by_kind(SyntaxKind::IDENT).unwrap().text(),
        "identity"
    );
    let second = proofs.next().unwrap();
    assert_eq!(
        second
            .child_token_by_kind(SyntaxKind::IDENT)
            .unwrap()
            .text(),
        "bounds"
    );
    assert!(proofs.next().is_none());
    for kind in [
        SyntaxKind::PARAM,
        SyntaxKind::IDENT_PAT,
        SyntaxKind::PATH_TYPE,
    ] {
        assert_eq!(
            second
                .descendant_nodes()
                .filter(|node| node.kind() == kind)
                .count(),
            2,
            "{kind:?}"
        );
    }
    let semantic = LosslessParser::new().parse(source, FileId::new(3));
    assert!(semantic.ok(), "{:?}", semantic.errors);
    assert_eq!(semantic.module.items.len(), 3);
    let ItemKind::Theorem(decl) = &semantic.module.items[1].kind else {
        panic!("missing theorem")
    };
    assert_eq!(decl.span.start as usize, source.rfind("@verify").unwrap());
    assert_eq!(decl.span.file_id, FileId::new(3));
    assert!(
        matches!(&semantic.module.items[2].kind, ItemKind::Function(f) if f.name.name.as_str() == "check")
    );
}

#[test]
fn theorem_binders_keep_all_reference_tiers_and_function_types() {
    let source = "theorem typed(f: fn(Int) -> Int, a: &Int, b: &checked Int, c: &unsafe Int):
        true { proof by trivial }";
    let parsed = EventBasedParser::parse_source(source);
    assert!(parsed.ok(), "{:?}", parsed.errors);
    let root = parsed.syntax();
    assert_aligned(source, &root);
    let mut types = root.descendant_nodes().filter_map(|node| {
        matches!(
            node.kind(),
            SyntaxKind::FUNCTION_TYPE | SyntaxKind::REFERENCE_TYPE
        )
        .then(|| node.kind())
    });
    assert_eq!(types.next(), Some(SyntaxKind::FUNCTION_TYPE));
    for _ in 0..3 {
        assert_eq!(types.next(), Some(SyntaxKind::REFERENCE_TYPE));
    }
    assert!(types.next().is_none());
}

#[test]
fn recovery_consumes_attributes_even_when_the_next_item_is_unknown_or_absent() {
    for source in [
        "@verify(certified) public unrecognized item; public fn next() {}",
        "@one @two(nested(x)) unknown; @three public fn next() {}",
        "@verify(certified\npublic fn next() {}",
        "@verify(certified) public theorem broken(x: Int): ; public fn next() {}",
        "@verify(certified)\n// nothing yet\n",
        "@",
    ] {
        let parsed = EventBasedParser::parse_source(source);
        let root = parsed.syntax();
        assert_aligned(source, &root);
        if source.contains("fn next") {
            assert!(
                root.child_nodes().any(|n| n.kind() == SyntaxKind::FN_DEF
                    && n.child_token_by_kind(SyntaxKind::IDENT).unwrap().text() == "next"),
                "{source}"
            );
        }
    }
}

#[test]
fn an_attribute_chain_does_not_recurse_or_replay_prefixes() {
    let source = format!("{}unknown; fn after() {{}}", "@flag ".repeat(4096));
    let parsed = EventBasedParser::parse_source(&source);
    assert_aligned(&source, &parsed.syntax());
    assert_eq!(
        parsed
            .syntax()
            .child_nodes()
            .filter(|n| n.kind() == SyntaxKind::ATTRIBUTE)
            .count(),
        4096
    );
}

#[test]
fn proof_declarations_use_the_compiler_boundaries_and_distinct_item_kinds() {
    for (source, kind) in [
        (
            "theorem same(x: Int): x == x proof by reflexivity;",
            SyntaxKind::THEOREM_DEF,
        ),
        (
            "public(cog) lemma same(x: Int): x == x { proof by reflexivity }",
            SyntaxKind::LEMMA_DEF,
        ),
        (
            "corollary same(x: Int): x == x proof by reflexivity;",
            SyntaxKind::COROLLARY_DEF,
        ),
        ("axiom same(x: Int) ensures x == x;", SyntaxKind::AXIOM_DEF),
    ] {
        let parsed = EventBasedParser::parse_item(source);
        assert!(parsed.ok(), "{source}: {:?}", parsed.errors);
        assert_eq!(parsed.text(), source);
        assert_eq!(parsed.syntax().child_nodes().next().unwrap().kind(), kind);
        let combined = format!("{source}\nfn after() {{}}");
        let full = LosslessParser::new().parse(&combined, FileId::new(7));
        assert!(full.ok(), "{source}: {:?}", full.errors);
        assert_eq!(full.module.items.len(), 2);
        assert!(full.module.items[0].kind.is_proof_item());
        assert!(
            matches!(&full.module.items[1].kind, ItemKind::Function(f) if f.name.name.as_str() == "after")
        );
    }
}
