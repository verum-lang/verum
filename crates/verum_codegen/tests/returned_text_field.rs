//! A borrowed Text may arrive as an existing handle or as the address of a field.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn dereferencing_the_selected_text_field_loads_its_value_once() {
    source_image::run(r#"
        type Entry is { label: Text };
        implement Entry { fn label(&self) -> &Text { &self.label } }
        fn same(value: &Text) -> &Text { value }
        fn main() -> Int {
            let entry = Entry { label: "открыто" };
            if *entry.label() != "открыто" { return 1; }
            if *same(&"готово") != "готово" { return 2; }
            73
        }
    "#);
}

#[test]
fn copying_a_returned_text_field_preserves_the_source_and_owned_result() {
    use verum_codegen::llvm::verum_llvm::values::AnyValue;
    source_image::run_with(r#"
        type Entry is { label: Text };
        implement Entry { fn label(&self) -> &Text { &self.label } }
        fn forward(value: &Text) -> &Text { value }
        fn copy(value: &Text) -> Text { @intrinsic("text_copy", value) }
        fn byte_count(value: &Text) -> Int {
            let bytes: &[Byte] = @intrinsic("text_as_bytes", value);
            bytes.len()
        }
        fn choose(entry: &Entry, direct: &Text, field: Bool) -> &Text {
            if field { entry.label() } else { direct }
        }
        fn mixed_copy(entry: &Entry, direct: &Text, field: Bool) -> Text {
            copy(choose(entry, direct, field))
        }
        fn main() -> Int {
            let mut entry = Entry { label: copy(&"до") };
            let saved = copy(forward(entry.label()));
            entry.label = copy(&"после");
            if saved != "до" { return 31; }
            if *entry.label() != "после" { return 32; }
            if byte_count(forward(entry.label())) != 10 { return 33; }
            if copy(forward(&"прямое")) != "прямое" { return 2; }
            if mixed_copy(&entry, &"прямое", false) != "прямое" { return 3; }
            73
        }
    "#, |module| {
        let ir = module.get_function("mixed_copy").unwrap().print_to_string().to_string();
        assert!(ir.contains("@choose(") && ir.contains("@copy("), "{ir}");
        assert!(!ir.contains("reference_value_load"), "{ir}");
    });
}
