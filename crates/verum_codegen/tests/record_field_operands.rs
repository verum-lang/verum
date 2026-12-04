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

#[test]
fn shared_and_writable_indexed_records_preserve_their_fields() {
    source_image::run(include_str!("fixtures/indexed_record_fields.vr"));
}

#[test]
fn addresses_in_a_mapped_c_record_use_the_darwin_layout() {
    source_image::run(r#"module mapped_record;
        @repr(C) type Fields is { tag: Byte, left: Int32, right: UInt64 };
        @repr(C) type Scalars is { enabled: Bool, weight: Float32, count: Float64, target: *mut Byte, letter: Char };
        extern "C" {
            fn mmap(address: *mut Byte, size: USize, prot: Int32, flags: Int32,
                    descriptor: Int32, offset: Int64) -> *mut Byte;
            fn munmap(address: *mut Byte, size: USize) -> Int32;
        }
        fn left(record: *mut Fields) -> *mut Int32 {
            unsafe { &mut (*record).left as *mut Int32 }
        }
        fn right(record: *mut Fields) -> *const UInt64 {
            unsafe { &(*record).right as *const UInt64 }
        }
        fn tag(record: *mut Fields) -> *const Byte {
            unsafe { &(*record).tag as *const Byte }
        }
        fn change(record: *mut Fields) -> Int {
            let fields = unsafe { &mut *record };
            fields.left += 36;
            fields.right = 31_u64;
            if fields.left == -87 && fields.right == 31_u64 { fields.tag as Int } else { 16 }
        }
        fn main() -> Int {
            let region = unsafe { mmap(0 as *mut Byte, 4096, 3, 0x1002, -1, 0) };
            let base = region as Int;
            if base == -1 { return 11; }
            let record = region as *mut Fields;
            let a = left(record) as Int;
            let b = right(record) as Int;
            let first = tag(record) as Int;
            unsafe {
                (*record).tag = 73;
                (*record).left = -123;
                (*record).right = 0x7ff9000000000029_u64;
            };
            if unsafe { (*record).right } != 0x7ff9000000000029_u64 { return 17; }
            if change(record) != 73 { return 18; }
            let left_bits = unsafe { *((base + 4) as *mut Int32) };
            let right_bits = unsafe { *((base + 8) as *mut UInt64) };
            let neighbor = unsafe { *((base + 1) as *mut Byte) };
            let scalars = (base + 64) as *mut Scalars;
            unsafe {
                (*scalars).enabled = true;
                (*scalars).weight = 0.5 as Float32;
                (*scalars).count = -3.25;
                (*scalars).target = region;
                (*scalars).letter = 'Ж';
                if !(*scalars).enabled || (*scalars).weight != 0.5 as Float32 { return 20; }
                if (*scalars).count != -3.25 || (*scalars).target as Int != base { return 21; }
                if (*scalars).letter != 'Ж' { return 22; }
            }
            let closed = unsafe { munmap(region, 4096) };
            if closed != 0 { return 12; }
            if a - base != 4 { return 13; }
            if b - base != 8 { return 14; }
            if first != base { return 15; }
            if left_bits != -87 || right_bits != 31_u64 || neighbor != 0 { return 19; }
            73
        }
    "#);
}
