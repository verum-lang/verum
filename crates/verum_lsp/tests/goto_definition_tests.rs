//! Ordinary document navigation. Columns in these ASCII fixtures locate
//! identifier tokens, never the entire containing item.
use tower_lsp::lsp_types::{GotoDefinitionResponse, Location, Position, Range, Url};
use verum_ast::FileId;
use verum_lsp::document::DocumentState;
use verum_lsp::goto_definition::goto_definition;

fn resolve(source: &str, line: u32, column: u32) -> Option<GotoDefinitionResponse> {
    let doc = DocumentState::new(source.to_owned(), 1, FileId::new(1));
    assert!(doc.module.is_some(), "invalid fixture {source}");
    goto_definition(&doc, Position::new(line, column), &test_uri())
}
fn test_uri() -> Url {
    Url::parse("file:///test.vr").unwrap()
}

fn expect(source: &str, cursor: (u32, u32), target: (u32, u32, u32)) {
    let (line, start, end) = target;
    assert_eq!(
        resolve(source, cursor.0, cursor.1),
        Some(GotoDefinitionResponse::Scalar(Location::new(
            test_uri(),
            Range::new(Position::new(line, start), Position::new(line, end))
        ))),
        "{source}"
    );
}

#[test]
fn test_goto_function_definition() {
    let source = r#"fn calculate(x: Int) -> Int {
    x * 2
}

fn main() {
    let result = calculate(21);
}
"#;
    expect(source, (5, 17), (0, 3, 12));
}

#[test]
fn test_goto_type_definition() {
    let source = r#"type Point is {
    x: Int,
    y: Int,
};

fn origin() -> Point {
    Point { x: 0, y: 0 }
}
"#;
    expect(source, (5, 15), (0, 5, 10));
}

#[test]
fn test_goto_protocol_definition() {
    let source = r#"type Comparable is protocol {
    fn compare(self, other: Self) -> Int;
};

fn sort<T: Comparable>(items: List<T>) -> List<T> {
    items
}
"#;
    expect(source, (4, 11), (0, 5, 15));
}

#[test]
fn test_goto_const_definition() {
    let source = r#"const MAX_SIZE: Int = 100;

fn validate(size: Int) -> Bool {
    size <= MAX_SIZE
}
"#;
    expect(source, (3, 12), (0, 6, 14));
}

#[test]
fn test_goto_local_variable_definition() {
    let source = r#"fn example() {
    let counter = 0;
    let result = counter + 1;
}
"#;
    expect(source, (2, 17), (1, 8, 15));
}

#[test]
fn test_goto_parameter_definition() {
    let source = r#"fn process(value: Int, name: Text) -> Int {
    let doubled = value * 2;
    doubled
}
"#;
    expect(source, (1, 18), (0, 11, 16));
}

#[test]
fn test_goto_match_pattern_binding() {
    let source = r#"type Choice<T> is Pick(T) | Empty;

fn unwrap(opt: Choice<Int>) -> Int {
    match opt {
        Pick(value) => value,
        Empty => 0,
    }
}
"#;
    expect(source, (4, 23), (4, 13, 18));
}

#[test]
fn test_goto_for_loop_pattern_binding() {
    let source = r#"fn sum(items: List<Int>) -> Int {
    let mut total = 0;
    for item in items {
        total = total + item;
    }
    total
}
"#;
    expect(source, (3, 24), (2, 8, 12));
}

#[test]
fn test_goto_closure_parameter() {
    let source = r#"fn apply(f: fn(Int) -> Int, x: Int) -> Int {
    f(x)
}

fn main() {
    let doubled = apply(|n| n * 2, 5);
}
"#;
    expect(source, (5, 28), (5, 25, 26));
}

#[test]
fn test_goto_tuple_pattern_binding() {
    let source = r#"fn unpack(pair: (Int, Text)) -> Int {
    let (x, y) = pair;
    x
}
"#;
    expect(source, (2, 4), (1, 9, 10));
}

#[test]
fn test_goto_struct_field_definition() {
    let source = r#"type Person is {
    name: Text,
    age: Int,
};

fn get_name(p: Person) -> Text {
    p.name
}
"#;
    expect(source, (6, 6), (1, 4, 8));
}

#[test]
fn test_goto_enum_variant_definition() {
    let source = r#"type Color is Red | Green | Blue;

fn is_red(c: Color) -> Bool {
    match c {
        Red => true,
        _ => false,
    }
}
"#;
    expect(source, (4, 8), (0, 14, 17));
}

#[test]
fn test_goto_definition_on_keyword() {
    let source = r#"fn test() {
    let x = 5;
}
"#;
    assert!(resolve(source, 0, 0).is_none());
}

#[test]
fn test_goto_definition_on_literal() {
    let source = r#"fn test() {
    let x = 42;
}
"#;
    assert!(resolve(source, 1, 12).is_none());
}

#[test]
fn test_goto_definition_on_operator() {
    let source = r#"fn test() {
    let x = 1 + 2;
}
"#;
    assert!(resolve(source, 1, 14).is_none());
}

#[test]
fn test_goto_definition_empty_document() {
    let source = "";
    assert!(resolve(source, 0, 0).is_none());
}

#[test]
fn test_goto_definition_out_of_bounds() {
    let source = "fn test() {}";
    assert!(resolve(source, 100, 0).is_none());
}

#[test]
fn test_goto_definition_nested_blocks() {
    let source = r#"fn test() {
    let outer = 1;
    {
        let inner = 2;
        let sum = outer + inner;
    }
}
"#;
    expect(source, (4, 18), (1, 8, 13));
}

#[test]
fn test_goto_definition_shadowed_variable() {
    let source = r#"fn test() {
    let x = 1;
    {
        let x = 2;
        let y = x;
    }
}
"#;
    expect(source, (4, 16), (3, 12, 13));
}

#[test]
fn test_goto_definition_if_else_branches() {
    let source = r#"fn test(cond: Bool) {
    if cond {
        let a = 1;
        let b = a + 1;
    } else {
        let c = 2;
        let d = c + 2;
    }
}
"#;
    expect(source, (3, 16), (2, 12, 13));
}

#[test]
fn test_goto_definition_returns_correct_uri() {
    let source = r#"fn foo() -> Int { 42 }

fn main() -> Int {
    foo()
}
"#;
    expect(source, (3, 4), (0, 3, 6));
}
