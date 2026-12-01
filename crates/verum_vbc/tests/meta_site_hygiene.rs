//! Source/wire coverage for the runtime hygiene identities and source site names.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    bytecode::decode_instructions,
    Instruction,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::VbcModule,
    serialize::serialize_module,
};

fn images(source: &str) -> [VbcModule; 2] {
    let source = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("site_test"))
        .compile_module(&source)
        .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    [module, wire]
}

#[test]
fn runtime_sites_have_distinct_registry_marks_and_foreign_source_keeps_its_body() {
    let source = r#"
        type MetaSpan is { hygiene: Int };
        implement MetaSpan {
            fn call_site() -> Self { Self { hygiene: 9 } }
        }
        fn probe() -> Int {
            let call: Int = @intrinsic("meta_call_site_hygiene");
            let definition: Int = @intrinsic("meta_definition_site_hygiene");
            let mixed: Int = @intrinsic("meta_mixed_site_hygiene");
            call + definition * 10 + mixed * 100 + MetaSpan.call_site().hygiene * 1000
        }
    "#;
    for module in images(source) {
        let entry = module.find_function_by_name("site_test.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(9210));
    }
}

#[test]
fn a_foreign_forward_constructor_cannot_acquire_a_runtime_meta_span_body() {
    let source = r#"
        type SpanFlags is { is_expansion: Bool, is_synthetic: Bool, is_hidden: Bool };
        type MetaSpan is { id: Int, hygiene: Int, flags: SpanFlags };
        implement MetaSpan { @compiler_intrinsic fn call_site() -> Self; }
        fn probe() -> Int { MetaSpan.call_site().hygiene }
    "#;
    for module in images(source) {
        let forward = module.find_function_by_name("site_test.MetaSpan.call_site").unwrap();
        let descriptor = module.get_function(forward).unwrap();
        assert!(!descriptor.has_source_body);
        let start = descriptor.bytecode_offset as usize;
        let end = start + descriptor.bytecode_length as usize;
        let body = decode_instructions(&module.bytecode[start..end]).unwrap();
        assert!(!body.iter().any(|op| matches!(op, Instruction::New { .. })));
        let entry = module.find_function_by_name("site_test.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert!(vm.execute_function(entry).is_err());
    }
}

#[test]
fn a_foreign_forward_range_query_cannot_return_its_receiver_as_an_owned_value() {
    let source = r#"
        type MetaSpan is { hygiene: Int };
        type Optional<T> is Absent | Present(T);
        implement MetaSpan {
            @compiler_intrinsic fn join(&self, other: Self) -> Self;
            @compiler_intrinsic fn subspan(&self, start: Int, end: Int) -> Optional<Self>;
        }
    "#;
    for module in images(source) {
        for query in ["site_test.MetaSpan.join", "site_test.MetaSpan.subspan"] {
            let id = module.find_function_by_name(query).unwrap();
            let descriptor = module.get_function(id).unwrap();
            assert!(!descriptor.has_source_body);
            let start = descriptor.bytecode_offset as usize;
            let end = start + descriptor.bytecode_length as usize;
            let code = decode_instructions(&module.bytecode[start..end]).unwrap();
            assert!(!code.iter().any(|op| matches!(op, Instruction::Ret { value } if value.0 == 0)));
        }
    }
}
