#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn scalar_method_owners_preserve_integer_equality() {
    let source = r#"
        implement UInt64 { fn identity(self) -> UInt64 { self } }
        type Choice is First(Int) | Second(Int);
        fn same_word(left: UInt64, right: UInt64) -> Bool { left == right }
        fn same_text(left: Text, right: Text) -> Bool { left == right }
        fn same_choice(left: Choice, right: Choice) -> Bool { left == right }
        fn main() -> Int {
            let word = 0x1000_0000_0000_u64;
            if !same_word(word.identity(), word) || same_word(word, word + 8_u64) { return 1; }
            if !same_text("one", "one") || same_text("one", "two") { return 2; }
            if !same_choice(Choice.First(3), Choice.First(3))
                || same_choice(Choice.First(3), Choice.Second(3)) { return 3; }
            73
        }
    "#;
    let wire = source_image::module(source);
    source_image::run_module(wire, |module| {
        use verum_llvm::values::AnyValue;
        let function = module
            .get_functions()
            .find(|f| f.get_name().to_bytes().ends_with(b"same_word"))
            .expect("integer comparison function");
        let ir = function.print_to_string();
        let body = ir.to_str().unwrap();
        assert!(body.contains("icmp eq i64"), "{body}");
        assert!(!body.contains("@verum_generic_eq"), "{body}");
    });
}
