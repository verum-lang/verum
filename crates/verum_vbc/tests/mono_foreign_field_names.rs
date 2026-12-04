#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    mono::{module_instantiations, monomorphize_minimal},
    serialize::serialize_module,
};

fn check_fields(module: &VbcModule) {
    let layout = module
        .ffi_layouts
        .iter()
        .find(|layout| module.get_string(layout.name) == Some("Event"))
        .expect("record used by a foreign declaration");
    let expected = [("descriptor", 0), ("filter", 8), ("cookie", 16)];
    assert_eq!(layout.fields.len(), expected.len());
    for (field, (name, offset)) in layout.fields.iter().zip(expected) {
        assert_eq!(
            module
                .field_id_to_name
                .get(field.name.0 as usize)
                .map(|name| name.as_str()),
            Some(name)
        );
        assert_eq!(field.offset, offset);
    }
}

#[test]
fn source_and_wire_keep_the_foreign_field_table_when_specializing_a_call() {
    for (definition, call, count) in [
        (
            "fn identity<T>(value: T) -> T { value }",
            "identity<Int>(4)",
            1,
        ),
        ("fn identity(value: Int) -> Int { value }", "identity(4)", 0),
    ] {
        let text = format!(
            r#"
            @repr(C) type Event is {{ descriptor: Int, filter: Int16, cookie: USize }};
            extern "C" {{ fn inspect_event(event: &unsafe Event) -> Int32; }}
            {definition}
            fn main() -> Int {{
                let e = Event {{ descriptor: {call}, filter: -7, cookie: 73 }};
                if e.descriptor == 4 {{ e.cookie as Int }} else {{ 0 }}
            }}
        "#
        );
        let source = VbcCodegen::new()
            .compile_module(&Parser::new(&text).parse_module().unwrap())
            .unwrap();
        let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
        for module in [source, wire] {
            check_fields(&module);
            let instances = module_instantiations(&module).unwrap();
            assert_eq!(instances.len(), count);
            let result = monomorphize_minimal(module, &instances).unwrap();
            check_fields(&result.module);
        }
    }
}
