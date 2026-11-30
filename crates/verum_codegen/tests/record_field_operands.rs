//! The field selector follows both independently encoded register numbers.
#![cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

use verum_common::Text;
use verum_vbc::{
    bytecode::decode_instructions,
    encoding::decode_record_field_projection,
    instruction::{CbgrSubOpcode, Instruction},
    interpreter::Interpreter,
};

fn bindings(count: u16) -> Text {
    let mut source = Text::new();
    for value in 0..count {
        source.push_str(&format!("let live{value} = {value}; "));
    }
    source
}

#[test]
fn wide_record_projections_write_only_the_declared_field() {
    let source = format!(
        r#"
        type Fields is {{ neighbor: Int, selected: Int }};
        fn owned(mut fields: Fields) -> Int {{
            {wide}
            let address = &mut fields.selected;
            *address = 73;
            if fields.neighbor == 11 && live129 == 129 {{ fields.selected }} else {{ 0 }}
        }}
        fn local() -> Int {{
            {wide}
            let mut fields = Fields {{ neighbor: 19, selected: 3 }};
            let address = &mut fields.selected;
            *address = 47;
            if fields.neighbor == 19 && live129 == 129 {{ fields.selected }} else {{ 0 }}
        }}
        fn borrowed(fields: &mut Fields) {{
            {short}
            let address = &mut fields.selected;
            *address = live64;
        }}
        fn main() -> Int {{
            let mut fields = Fields {{ neighbor: 11, selected: 2 }};
            borrowed(&mut fields);
            if fields.selected != 64 || fields.neighbor != 11 || local() != 47 {{ return 0; }}
            owned(fields)
        }}
    "#,
        wide = bindings(130),
        short = bindings(65)
    );
    let ast = verum_fast_parser::Parser::new(&source)
        .parse_module()
        .unwrap();
    let original = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&original).unwrap();
    let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (name, wide_base) in [("owned", false), ("local", true), ("borrowed", false)] {
        let writer = module
            .get_function(module.find_function_by_name(name).unwrap())
            .unwrap();
        let start = writer.bytecode_offset as usize;
        let body =
            decode_instructions(&module.bytecode[start..start + writer.bytecode_length as usize])
                .unwrap();
        assert!(
            body.iter().any(
                |op| matches!(op, Instruction::CbgrExtended { sub_op, operands }
            if *sub_op == CbgrSubOpcode::RefField.to_byte()
                && decode_record_field_projection(operands, &mut 0).is_ok_and(|([dst, base], field)|
                    dst.0 >= 128 && (base.0 >= 128) == wide_base && field == 1))
            ),
            "{name}"
        );
    }
    for input in [original, module.clone()] {
        let main = input.find_function_by_name("main").unwrap();
        let result = Interpreter::new(input.into())
            .execute_function(main)
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
    source_image::run_module(module, |_| {});
}
