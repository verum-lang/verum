//! Definition tests assert both ends of the LSP range, independently of the
//! server's byte/UTF-16 conversion. Brackets label the destination, ↓ is the use.
use tower_lsp::lsp_types::{GotoDefinitionResponse, Position, Range, Url};
use verum_ast::FileId;
use verum_lsp::{
    document::DocumentState,
    goto_definition::{SyntaxTreeDefinitionProvider, goto_definition},
};

fn position(source: &str, byte: usize) -> Position {
    let before = &source[..byte];
    Position::new(
        before.matches('\n').count() as u32,
        before.rsplit('\n').next().unwrap().encode_utf16().count() as u32,
    )
}

fn expect(marked: &str) {
    let target = marked.replace('↓', "");
    let expected = target.find('«').map(|start| {
        let end = target.find('»').unwrap() - '«'.len_utf8();
        (start, end)
    });
    let use_site = marked.replace(['«', '»'], "");
    let offset = use_site.find('↓').unwrap();
    let source = use_site.replace('↓', "");
    let cursor = position(&source, offset);
    let uri = Url::parse("file:///source.vr").unwrap();
    let file = FileId::new(1);
    let doc = DocumentState::new(source.clone(), 1, file);
    assert!(doc.module.is_some(), "invalid fixture {source}");
    let expected = expected.map(|(a, b)| Range::new(position(&source, a), position(&source, b)));
    for result in [
        goto_definition(&doc, cursor, &uri),
        SyntaxTreeDefinitionProvider::new().find_definition(&source, file, cursor, &uri),
    ] {
        let actual = result.map(|response| {
            let GotoDefinitionResponse::Scalar(location) = response else {
                panic!("ambiguous destination in {source}")
            };
            assert_eq!(location.uri, uri);
            location.range
        });
        assert_eq!(actual, expected, "{marked}");
    }
}

#[test]
fn declaration_token_instead_of_item_or_an_unrelated_parameter() {
    expect(
        "fn «double»(x: Int) -> Int { x + x }\nfn f() -> Int { dou↓ble(1) }\nfn g(double: Int) -> Int { double }",
    );
    expect("const «LIMIT»: Int = 10;\nfn f() -> Int { LI↓MIT }");
    expect("type «Point» is { x: Int };\nfn f(p: ↓Point) -> Int { p.x }");
    expect("fn inc(«n»: Int) -> Int requires ↓n > 0 { n + 1 }");
    expect("#!/usr/bin/env verum\nlet «base» = 42;\n↓base\n");
    expect("fn identity<«T»>(x: T) -> ↓T { x }");
    expect("fn f(«value»: Int) -> Int { val↓ue }\nfn g(value: Int) -> Int { value }");
}

#[test]
fn bindings_enter_at_their_lexical_boundary() {
    expect("fn f(«x»: Int) -> Int { let x = ↓x + 1; x }");
    expect("fn f(x: Int) -> Int { let «x» = x + 1; ↓x }");
    expect("fn f(«x»: Int) -> Int { if true { let x = 0; x } else { ↓x } }");
    expect("fn f(x: Int) -> Int { if true { let «x» = 0; ↓x } else { x } }");
    expect("fn f(n: Int) -> Int { let inc = |«n»: Int| ↓n + 1; inc(n) }");
    expect("fn f(«n»: Int) -> Int { let inc = |n: Int| n + 1; inc(↓n) }");
    expect(
        "type Choice is Pick(Int) | Empty;\nfn f(x: Choice) -> Int { match x { Pick(«n») => ↓n, Empty => 0 } }",
    );
    expect("fn f(xs: List<Int>) { for «n» in xs { print(↓n); } }");
}

#[test]
fn names_on_records_and_variants_use_the_selected_owner() {
    expect("type A is { x: Int }; type B is { «x»: Int }; fn read(b: &B) -> Int { b.↓x }");
    expect("type A is { x: Int }; type B is { «x»: Int }; fn make() -> B { B { ↓x: 1 } }");
    expect(
        "type A is { x: Int }; type B is { «x»: Int }; type Alias = B; fn read(b: Alias) -> Int { b.↓x }",
    );
    expect(
        "type A is { x: Int }; type B is { «x»: Int }; implement B { fn read(&self) -> Int { self.↓x } }",
    );
    expect("type Pair is { «x»: Int }; fn f() -> Int { let p = Pair { x: 1 }; p.↓x }");
    expect("type Pair is { x: Int }; fn f(«x»: Int) -> Pair { Pair { ↓x } }");
    expect("type Color is Red | «Blue»; fn shade() -> Color { Color.B↓lue }");
}

#[test]
fn instance_and_associated_functions_are_not_free_functions() {
    expect(
        "type A is { x: Int }; type B is { x: Int }; implement A { fn read(&self) -> Int { self.x } } implement B { fn «read»(&self) -> Int { self.x } } fn f(b: B) -> Int { b.re↓ad() }",
    );
    expect(
        "type A is { x: Int }; implement A { fn «zero»() -> A { A { x: 0 } } } fn f() -> A { A.↓zero() }",
    );
    expect(
        "type Reader is protocol { fn «read»(&self) -> Int; }; fn f(r: Reader) -> Int { r.↓read() }",
    );
    expect("type A is { x: Int }; fn read() -> Int { 1 } fn f(a: A) -> Int { a.↓read() }");
}

#[test]
fn utf16_at_both_ends_and_noncode_are_handled_exactly() {
    expect("fn f() -> Int {\r\n    let msg = \"🚀\"; let «n» = 1; ↓n\r\n}");
    expect("fn f(x: Int) -> Int { // ↓x\n x }");
    expect("fn f(x: Int) -> Text { \"↓x\" }");
    let source = "fn f(x: Int) -> Text { \"🚀x\" }";
    let doc = DocumentState::new(source.to_owned(), 1, FileId::new(1));
    let mut cursor = position(source, source.find('🚀').unwrap());
    cursor.character += 1;
    assert!(goto_definition(&doc, cursor, &Url::parse("file:///source.vr").unwrap()).is_none());
}

#[test]
fn no_guesses_after_a_scope_ends_or_when_owners_are_ambiguous() {
    expect("fn g(hidden: Int) -> Int { hidden } fn f() -> Int { ↓hidden }");
    expect("fn f() -> Int { if true { let hidden = 1; hidden } else { ↓hidden } }");
    expect("fn f() -> Int { let n = ↓n; n }");
    expect(
        "fn square(n: Int) -> Int { n * n } fn square(x: Int) -> Int { x * x } fn f() -> Int { ↓square(2) }",
    );
    expect("type A is { x: Int }; fn f<T>(arg: T) -> Int { arg.↓x }");
    expect("type A is { x: Int }; fn f(a: foo.A) -> Int { a.↓x }");
    expect("fn g() -> Int { 0 } fn f() -> Int { core.foo.↓g() }");
    expect("type A is { x: Int }; type Alias = Alias; fn f(a: Alias) -> Int { a.↓x }");
}

#[test]
fn variant_tokens_select_the_declared_scrutinee_not_an_unrelated_type() {
    expect(
        "type «Mode» is A | B; fn f(m: Mode) -> Bool { match m { M↓ode.A => true, _ => false } }",
    );
    expect(
        "type Mode is «A» | B; fn f(m: Mode) -> Bool { match m { Mode.↓A => true, _ => false } }",
    );
    expect(
        "type Other is A | C; type Mode is «A» | B; fn f(m: Mode) -> Bool { match m { ↓A => true, _ => false } }",
    );
    expect("type Other is A | C; type Mode is «A» | B; fn f(m: Mode) -> Bool { m is ↓A }");
    expect(
        "type Other is A | C; type Mode is «A» | B; fn f(m: &Mode) -> Bool { match m { B | ↓A => true } }",
    );
    expect(
        "type Other is A | C; type Mode is B | D; fn f(m: Mode) -> Bool { match m { ↓A => true, _ => false } }",
    );
    expect(
        "type Other is A | C; fn f(m: library.Mode) -> Bool { match m { ↓A => true, _ => false } }",
    );
    expect("type Other is A | C; type Mode is A | B; fn f() -> Mode { ↓A }");
    expect("type Mode is A | B; fn f() -> Mode { foreign.Mode.↓A }");
    expect(
        "type Mode is A | B; fn f(m: Mode) -> Bool { match m { foreign.Mode.↓A => true, _ => false } }",
    );
}

#[test]
fn sdk_rounding_types_resolve_exact_origins_and_constructor_spans() {
    let decimal = include_str!("../../../core/text/numeric/decimal.vr");
    let floating = include_str!("../../../core/math/advanced.vr");
    let resolve = |source: &str, path: &str, usage: &str, token: &str| {
        let uri = Url::parse(&format!("verum-stdlib://{}/core/{path}.vr", "0".repeat(64))).unwrap();
        let provider = SyntaxTreeDefinitionProvider::new();
        let at = source.find(usage).unwrap() + usage.find(token).unwrap();
        let declaration = source.find("public type RoundingMode is").unwrap();
        let start = declaration + source[declaration..].find(token).unwrap();
        let range = Range::new(
            position(source, start),
            position(source, start + token.len()),
        );
        let got = provider.find_definition(source, FileId::new(1), position(source, at), &uri);
        let Some(GotoDefinitionResponse::Scalar(target)) = got else {
            panic!("missing definition of {token} in {path} at {usage}")
        };
        assert_eq!(target.uri, uri);
        assert_eq!(target.range, range, "{token} in {path} at {usage}");
    };
    for (usage, token) in [
        ("mode: RoundingMode,", "RoundingMode"),
        ("RoundingMode.Truncate =>", "RoundingMode"),
        ("RoundingMode.Truncate =>", "Truncate"),
        ("HalfEven =>", "HalfEven"),
        ("precision, HalfEven)", "HalfEven"),
        ("RoundingMode.Truncate)", "Truncate"),
    ] {
        resolve(decimal, "text/numeric/decimal", usage, token);
    }
    for token in ["RoundingMode", "RoundNearest"] {
        resolve(
            floating,
            "math/advanced",
            "rounding is RoundingMode.RoundNearest",
            token,
        );
        resolve(
            floating,
            "math/advanced",
            "{ RoundingMode.RoundNearest }",
            token,
        );
    }
}
