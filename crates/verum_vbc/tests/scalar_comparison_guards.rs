//! A guard compares the declared scalar value of a binding with an imported constant.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn scalar_guards_and_declared_object_equality_survive_serialization() {
    let codes = Parser::new(
        r#"
        module codes;
        public const PRINTABLE: UInt32 = 19_u32;
        public const UTF8: UInt32 = 12_u32;
    "#,
    )
    .parse_module()
    .unwrap();
    let client = Parser::new(
        r#"
        module consumer;
        mount codes.{PRINTABLE, UTF8};
        type PartialEq is protocol { fn eq(&self, other: &Self) -> Bool; };
        implement PartialEq for UInt32 {
            fn eq(&self, other: &UInt32) -> Bool { (*self as Int) == (*other as Int) }
        }
        type Tag is { number: UInt32 };
        fn classify(tag: Tag) -> Int {
            match tag.number {
                n if n == PRINTABLE => 19,
                n if n == UTF8 => 12,
                _ => 0,
            }
        }
        fn other_tag(tag: Tag) -> Bool {
            match tag.number { n if n != PRINTABLE => true, _ => false }
        }
        type Entry is { group: Int, serial: Int };
        implement PartialEq for Entry {
            fn eq(&self, other: &Entry) -> Bool { self.group == other.group }
        }
        fn scalar() -> Bool {
            classify(Tag { number: 12_u32 }) == 12 &&
            classify(Tag { number: 19_u32 }) == 19 &&
            classify(Tag { number: 3_u32 }) == 0 &&
            other_tag(Tag { number: 12_u32 }) && !other_tag(Tag { number: 19_u32 })
        }
        fn objects() -> Bool {
            let a = Entry { group: 2, serial: 1 };
            let b = Entry { group: 2, serial: 8 };
            let c = Entry { group: 3, serial: 1 };
            a == b && !(a == c)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let units = [("codes", &codes), ("consumer", &client)];
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(""));
    generator.initialize();
    generator.collect_owned_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_owned_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let mut source = generator.finalize_module().unwrap();
    source.resolve_protocol_dispatch();
    assert!(source.resolve_external_bands().is_empty());
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for module in [source, wire] {
        let scalar = module.find_function_by_name("consumer.scalar").unwrap();
        let objects = module.find_function_by_name("consumer.objects").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        assert!(vm.execute_function(scalar).unwrap().as_bool());
        assert!(vm.execute_function(objects).unwrap().as_bool());
    }
}
