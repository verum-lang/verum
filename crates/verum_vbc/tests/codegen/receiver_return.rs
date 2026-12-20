use super::{CodegenConfig, VbcCodegen};
use verum_fast_parser::Parser;

fn fixture() -> VbcCodegen {
    let ast = Parser::new(
        r#"type ID is { n: Int };
        type Pair<Key, Payload> is { key: Key, value: Payload };
        implement<Key, Payload> Pair<Key, Payload> {
            fn second(&self) -> Payload { self.value }
            fn tag(&self) -> ID { ID { n: 0 } }
        }"#,
    )
    .parse_module()
    .expect("parse receiver declaration");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("receiver_return"));
    codegen.compile_module(&ast).expect("compile receiver");
    codegen
}

#[test]
fn receiver_slots_follow_declarations_and_preserve_nested_arguments() {
    let cg = fixture();
    let receiver = "Pair<List<Int>, Map<Text, List<Int>>>";
    let resolve = |name| cg.resolve_generic_return_type(receiver, "Pair", name);
    assert_eq!(resolve("Payload").as_deref(), Some("Map<Text, List<Int>>"));
    assert_eq!(resolve("Key").as_deref(), Some("List<Int>"));
    assert_eq!(resolve("ID"), None);
    assert_eq!(resolve("V"), None);
    for owner in ["Pair<Int>", "Pair<Int, Text, Bool>", "Other<Int, Text>"] {
        assert_eq!(cg.resolve_generic_return_type(owner, "Pair", "Key"), None);
    }
    assert_eq!(
        cg.resolve_generic_return_type("Map<Int, Text>", "Map", "V").as_deref(),
        Some("Text")
    );
}

#[test]
fn method_result_uses_long_binder_and_keeps_short_nominal_type() {
    let mut cg = fixture();
    cg.ctx.define_var("pair", false);
    cg.ctx.variable_type_names.insert("pair".into(), "Pair<Int, Bool>".into());
    for (source, expected) in [
        ("pair.second()", "Bool"),
        ("(pair).second()", "Bool"),
        ("pair.tag()", "receiver_return.ID"),
    ] {
        let call = Parser::new(source).parse_expr().expect("parse method call");
        assert_eq!(cg.infer_expr_type_name(&call).as_deref(), Some(expected), "{source}");
        assert_eq!(cg.extract_expr_type_name(&call).as_deref(), Some(expected), "{source}");
    }
}
