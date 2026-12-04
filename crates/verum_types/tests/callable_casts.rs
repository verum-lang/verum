use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    let ast = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mut errors = checker.prepare_module_declarations(&ast);
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    let mut messages: List<Text> = errors
        .iter()
        .map(|error| error.to_string().into())
        .collect();
    messages.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| d.message().into()),
    );
    messages
}

#[test]
fn a_machine_word_cannot_supply_a_managed_function() {
    for source in [
        "fn convert(n: Int) -> fn() { n as fn() }",
        "type Hook is fn(); fn convert(n: Int) -> Hook { n as Hook }",
        "fn convert(n: USize) -> fn(Int) -> Int { unsafe { n as fn(Int) -> Int } }",
        "fn consume(hook: fn()) {} fn register(n: Int) { consume(n as fn()); }",
        "fn convert(p: *const Byte) -> fn() { unsafe { p as fn() } }",
        "fn convert(x: fn(Int) -> Int) -> fn() { unsafe { x as fn() } }",
        "fn convert(x: async fn()) -> fn() { unsafe { x as fn() } }",
        "type Identity is fn<T>(T) -> T; fn convert(n: Int) -> Identity { unsafe { n as Identity } }",
    ] {
        let messages = errors(source);
        assert!(
            messages.iter().any(|m| {
                m.contains("invalid cast: cannot cast")
                    || m.contains("a function cast requires a compatible typed callable")
            }),
            "{source}: {messages:?}"
        );
    }
}

#[test]
fn typed_functions_and_ffi_pointer_words_keep_their_ordinary_conversions() {
    let messages = errors(
        "fn square(x: Int) -> Int { x * x }
         fn typed() -> fn(Int) -> Int { square as fn(Int) -> Int }
         fn captured(x: Int) -> fn() -> Int { move || x + 1 }
         fn word(p: *const Byte) -> Int { p as Int }
         fn sentinel() -> *const Byte { 1 as *const Byte }
         fn width(n: Int) -> UInt32 { n as UInt32 }",
    );
    assert!(messages.is_empty(), "{messages:?}");
}
