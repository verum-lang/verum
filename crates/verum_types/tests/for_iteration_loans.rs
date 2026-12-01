use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    scoped_errors(source, false)
}

fn scoped_errors(source: &str, list_interface: bool) -> List<Text> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    if list_interface {
        checker.set_current_module_path("core.collections.list");
        let source = include_str!("../../../core/collections/list.vr");
        let core = Parser::new(source).parse_module().expect("standard List source");
        let list = core.items.iter().find_map(|item| match &item.kind {
            verum_ast::ItemKind::Type(declaration) if declaration.name.name == "List" => Some(declaration),
            _ => None,
        }).expect("List declaration");
        checker.register_type_declaration(list).unwrap();
        checker.set_current_module_path("consumer");
    }
    let mut errors = checker.prepare_module_declarations(&ast);
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) { errors.push(error); }
    }
    errors.extend(checker.take_deferred_errors());
    let mut messages: List<Text> = errors.iter().map(|e| e.to_string().into()).collect();
    messages.extend(checker.diagnostics().iter().filter(|d| d.is_error()).map(|d| d.message().into()));
    messages
}

#[test]
fn iteration_releases_its_temporary_borrow_after_the_loop() {
    let source = "fn run() -> Int {
        let mut values = [1, 2];
        for item in &values { let _read = *item; }
        values[0] = 7;
        values[0]
    }";
    let errors = errors(source);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn mutable_iteration_releases_its_temporary_loan() {
    let errors = errors("fn run() -> Int { let mut values = [1, 2]; for item in &mut values { *item = 3; } values[0] = 7; values[0] }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn an_escaped_reference_can_still_read_its_live_source() {
    let errors = errors("fn run() -> Int { let values = [1, 2]; let spare = 0; let mut held = &spare; for item in &values { held = item; } *held }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn an_escaped_mutable_reference_preserves_exclusive_access() {
    let errors = errors("fn run() -> Int { let mut values = [1, 2]; let mut spare = 0; let mut held = &mut spare; for item in &mut values { held = item; } *held = 7; *held }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn iteration_cannot_release_an_outer_or_escaped_loan() {
    for source in [
        "fn bad() { let mut values = [1, 2]; for item in &values { values[0] = 7; let _n = *item; } }",
        "fn bad() { let mut values = [1, 2]; let held = &values; for item in &values {} values[0] = 7; let _n = held[0]; }",
        "fn bad() { let mut values = [1, 2]; for outer in &values { for inner in &values {} values[0] = 7; let _n = *outer; } }",
        "fn bad() -> Int { let mut values = [1, 2]; let spare = 0; let mut held = &spare; for item in &values { held = item; } values[0] = 7; *held }",
        "fn identity(x: &Int) -> &Int { x } fn bad() -> Int { let mut values = [1, 2]; let spare = 0; let mut held = &spare; for item in &values { held = identity(item); } values[0] = 7; *held }",
        "fn bad() -> Int { let mut values = [1, 2]; let spare = 0; let mut held = (&spare,); for item in &values { held = (item,); } values[0] = 7; *held.0 }",
        "type Holder is { value: &Int }; fn bad() -> Int { let mut values = [1, 2]; let spare = 0; let mut held = Holder { value: &spare }; for item in &values { held.value = item; } values[0] = 7; *held.value }",
        "fn bad(flag: Bool) -> Int { let mut values = [1, 2]; let spare = 0; let mut held = &spare; for item in &values { if flag { held = item; } } values[0] = 7; *held }",
        "fn bad() -> Int { let values = [1, 2]; let spare = 0; let mut held = &spare; for item in &values { let local = 3; held = &local; } *held }",
        "fn bad() -> Int { let spare = 0; let mut held = &spare; for item in &[1, 2] { held = item; } *held }",
        "fn bad() -> Int { let mut values = [1, 2]; let mut spare = 0; let mut held = &mut spare; for item in &mut values { held = item; } values[0] = 7; *held }",
        "fn bad() -> Int { let mut values = [1, 2]; let spare = 0; let mut held = &spare; { held = &values[0]; } values[0] = 7; *held }",
    ] {
        let errors = errors(source);
        assert!(!errors.is_empty(), "released a live borrow: {source}");
        assert!(errors.iter().any(|e| e.contains("borrow") || e.contains("lifetime") || e.contains("outlive") || e.contains("reference")), "unrelated refusal: {source}: {errors:?}");
    }
}

#[test]
fn eager_collections_remember_the_referents_they_store() {
    let valid = [
        "fn collect(value:&Int, input:[Int;3])->List<&Int>{[value for n in input]}",
        "fn collect(value:&Int)->[&Int;2]{[value for n in 0..2]}",
        "fn read()->Int{let short=73;let result=[&short for n in 0..2];*result[0]}",
        "fn collect(xs:[&Int;3])->List<&Int>{[r for r in xs]}",
        "fn collect(value:&Int, xs:[Int;3])->List<&Int>{[alias for n in xs let alias=value]}",
        "fn collect(xs:[Int;3])->List<Int>{[row for row in xs]}",
    ];
    for source in valid {
        let found = scoped_errors(source, true);
        assert!(found.is_empty(), "{source}: {found:?}");
    }

    let invalid = [
        "fn leak(xs:[Int;3])->List<&Int>{let short=73;[&short for n in xs]}",
        "fn leak(xs:[Int;3])->List<&Int>{[&n for n in xs]}",
        "fn leak(xs:[Int;3])->List<&Int>{let short=73;[alias for n in xs let alias=&short]}",
        "fn leak(xs:[Int;3])->List<(&Int, Int)>{let short=73;[(&short,n) for n in xs]}",
        "fn leak()->[&Int;2]{let short=73;[&short for n in 0..2]}",
    ];
    for source in invalid {
        let found = scoped_errors(source, true);
        assert!(found.iter().any(|e| e.contains("long enough") || e.contains("outlives")), "{source}: {found:?}");
    }
}
