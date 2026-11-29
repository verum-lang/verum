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
