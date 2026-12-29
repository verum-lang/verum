//! A borrowed Text may arrive as an existing handle or as the address of a field.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn a_mutable_text_slot_crosses_a_constructor_with_an_owned_sibling() {
    use verum_vbc::interpreter::Interpreter;
    let image = source_image::module(r#"
        type Style is { width: Int, marker: Text };
        type Writer is { output: &mut Text, style: Style };
        fn with_style(output: &mut Text, style: Style) -> Writer {
            Writer { output: output, style: style }
        }
        fn extent(output: &mut Text) -> Int { output.len() }
        fn padded(target: &mut Writer, count: Int) -> Int {
            let mut n = 0;
            let mut total = 0;
            while n < count {
                total = total + extent(target.output);
                n = n + 1;
            }
            total
        }
        fn emit(target: &mut Writer, sample: &Text) -> Int {
            let width = target.style.width;
            if sample.len() < width {
                return padded(target, width - sample.len());
            }
            extent(target.output)
        }
        fn main() -> Int {
            let mut buf: Text = "ab";
            let input: Text = "cd";
            let style = Style { width: 5, marker: "*" };
            let mut target = with_style(&mut buf, style);
            if emit(&mut target, &input) != 6 { return 11; }
            73
        }
    "#);
    let entry = image.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    source_image::run_module(image, |_| {});
}

#[test]
fn emit_and_a_projected_display_argument_share_a_mutable_text_consumer() {
    use verum_vbc::{
        Instruction as I, bytecode::decode_instructions, instruction::CbgrSubOpcode,
        interpreter::Interpreter,
    };

    // Both callers reach the same body. Losing the slot proof in display
    // also miscompiles the earlier, direct call in emit.
    let image = source_image::module(r#"
        type Label is { body: Text };
        type Style is { width: Int, marker: Text };
        type Writer is { output: &mut Text, style: Style };
        fn with_style(output: &mut Text, style: Style) -> Writer {
            Writer { output, style }
        }
        fn defaults() -> Style { Style { width: 1, marker: "." } }
        fn plain(output: &mut Text) -> Writer {
            Writer { output, style: defaults() }
        }
        fn extent(slot: &mut Text) -> Int { slot.len() }
        fn measure(target: &mut Writer, source: &Text) -> Int {
            extent(target.output) + source.len() + target.style.width
        }
        fn emit(source: &Text, style: Style) -> Int {
            let mut buf: Text = "[";
            let mut target = with_style(&mut buf, style);
            measure(&mut target, source)
        }
        fn display(label: &Label, target: &mut Writer) -> Int {
            measure(target, &label.body)
        }
        fn render(label: &Label) -> Int {
            let mut buf: Text = "ab";
            let mut target = plain(&mut buf);
            display(label, &mut target)
        }
        fn main() -> Int {
            if emit(&"", Style { width: 5, marker: "*" }) != 6 { return 11; }
            let label = Label { body: "via-display" };
            if render(&label) != 14 { return 12; }
            73
        }
    "#);
    let display = image
        .get_function(image.find_function_by_name("display").unwrap())
        .unwrap();
    let start = display.bytecode_offset as usize;
    let body = decode_instructions(&image.bytecode[start..start + display.bytecode_length as usize])
        .unwrap();
    assert!(body.windows(2).any(|pair| matches!(pair, [
        I::CbgrExtended { sub_op: field, .. }, I::CbgrExtended { sub_op: grant, .. }
    ] if *field == CbgrSubOpcode::RefField.to_byte() && *grant == CbgrSubOpcode::CapAttenuate.to_byte())),
        "{body:?}"
    );
    let entry = image.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    source_image::run_module(image, |_| {});
}

#[test]
fn an_owned_sibling_cannot_authorize_an_unknown_text_address() {
    use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_llvm::{context::Context, values::AnyValue};

    // Only inspect these modules. An escaping local dies with the constructor.
    // An additional caller with an open input may pass a descriptor directly.
    for (constructor, extra, proved) in [
        ("Writer { output, style }", "", true),
        (
            "Writer { output, style }",
            "fn outside(source: &mut Text, style: Style) -> Writer { with_style(source, style) }",
            false,
        ),
        (
            r#"let mut retired = "short"; Writer { output: &mut retired, style: style }"#,
            "",
            false,
        ),
    ] {
        let wire = source_image::module(&format!(
            r#"
            type Style is {{ width: Int, marker: Text }};
            type Writer is {{ output: &mut Text, style: Style }};
            fn with_style(output: &mut Text, style: Style) -> Writer {{ {constructor} }}
            fn exchange(slot: &mut Text, next: Text) {{ *slot = next; }}
            fn update(target: &mut Writer, next: Text) {{ exchange(target.output, next); }}
            fn probe() -> Int {{
                let mut local = "start";
                let style = Style {{ width: 3, marker: "*" }};
                let mut target = with_style(&mut local, style);
                update(&mut target, "end");
                local.len()
            }}
            {extra}
        "#
        ));
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("borrowed_output").with_debug_info(false),
        );
        lowering.lower_module(&wire).unwrap();
        let native = lowering.module();
        native.verify().unwrap();
        let ir = native.get_function("exchange").unwrap().print_to_string().to_string();
        assert!(ir.contains("call void @verum_text_exchange("), "{ir}");
        assert_eq!(ir.contains("reference_value_load"), proved, "{ir}");
    }
}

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
fn erasing_a_text_loads_the_descriptor_from_the_issuing_place() {
    source_image::run(r#"
        @intrinsic("text_try_zero_owned") fn erase(value: &mut Text) -> Bool;
        type Entry is { label: Text };
        fn copy(value: &Text) -> Text { @intrinsic("text_copy", value) }
        fn inspect(value: &Text) -> &[Byte] { @intrinsic("text_as_bytes", value) }
        fn apply(operation: fn(&mut Text) -> Bool, value: &mut Text) -> Bool { operation(value) }
        fn main() -> Int {
            let mut local = copy(&"separate bytes");
            let mut entry = Entry { label: copy(&local) };
            if !erase(&mut local) || inspect(&local)[0] != 0u8 { return 11; }
            if inspect(&entry.label)[0] != 115u8 { return 12; }
            if !apply(erase, &mut entry.label) || inspect(&entry.label)[1] != 0u8 { return 13; }
            let mut literal = "separate bytes";
            let erased = erase(&mut literal);
            let expected = if erased { 0u8 } else { 115u8 };
            if inspect(&literal)[0] != expected { return 14; }
            if inspect(&"separate bytes")[0] != 115u8 { return 15; }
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

#[test]
fn a_shared_text_descriptor_reaches_a_value_argument_without_an_extra_load() {
    use verum_vbc::{Instruction as I, TypeId, TypeRef, bytecode::decode_instructions};

    let wire = source_image::module(
        r#"
        fn make_label() -> Text { "small" }
        fn consume(label: Text) -> Int { label.len() }
        fn probe() -> Int {
            let label = make_label();
            let size = consume(&label);
            if size != 5 { return 11; }
            if label != "small" { return 12; }
            73
        }
        fn main() -> Int { probe() }
    "#,
    );
    // Check the actual borrow and value handoff, not just a constant result.
    let caller = wire
        .get_function(wire.find_function_by_name("probe").unwrap())
        .unwrap();
    let start = caller.bytecode_offset as usize;
    let code = decode_instructions(&wire.bytecode[start..start + caller.bytecode_length as usize])
        .unwrap();
    assert!(
        code.windows(4).any(|ops| matches!(ops, [
        I::Ref { dst, .. },
        I::ChkRef { ref_reg: checked },
        I::Deref { dst: loaded, ref_reg },
        I::CloneTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT), .. }
    ] if dst == checked && checked == ref_reg && loaded == src)),
        "{code:?}"
    );
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_shared_scalar_slot_still_loads_the_word_and_a_text_field_loads_its_descriptor() {
    source_image::run(
        r#"
        type Entry is { label: Text };
        implement Entry { fn label(&self) -> &Text { &self.label } }
        fn consume(label: Text) -> Int { label.len() }
        fn main() -> Int {
            let entry = Entry { label: "field" };
            if consume(*entry.label()) != 5 { return 13; }
            let code = 73;
            let slot = &code;
            *slot
        }
    "#,
    );
}
