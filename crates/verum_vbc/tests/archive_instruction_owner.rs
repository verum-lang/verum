//! Repeated publication preserves decoded operands and their executable bytes.
#![cfg(feature = "codegen")]

use verum_common::{List, Map};
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, VbcModule,
    bytecode::encode_instructions_with_fixup,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn provider() -> VbcModule {
    let source = r#"
        module calls;
        fn adjust(x: Int) -> Int { if x > 7 { x - 4 } else { x + 2 } }
        fn relay(x: Int) -> Int {
            let a = adjust(x);
            let b = adjust(a);
            b + a
        }
        fn run() -> Int { relay(10) * 100 + relay(5) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("calls").with_strict_codegen())
        .compile_module(&ast)
        .unwrap()
}

fn import(module: &VbcModule) -> VbcCodegen {
    let mut client = VbcCodegen::with_config(CodegenConfig::new("client"));
    client.import_archive_module_types(module);
    let ids: Map<_, _> = module
        .functions
        .iter()
        .map(|f| (f.id.0, FunctionId(7000 + f.id.0)))
        .collect();
    let ids = ids.into();
    assert_eq!(client.merge_archive_function_bodies(module, &ids), 3);
    assert_eq!(client.merge_archive_function_bodies(module, &ids), 0);
    client
}

fn wire(module: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(module).unwrap()).unwrap()
}

#[test]
fn repeated_publication_keeps_the_same_relocated_bodies() {
    let original = provider();
    let mut decoded_only = original.clone();
    decoded_only.bytecode.clear();
    for function in &mut decoded_only.functions {
        function.bytecode_offset = 0;
        function.bytecode_length = 0;
    }
    for module in [wire(&original), original, decoded_only] {
        let mut client = import(&module);
        let first = client.finalize_module_from_state().unwrap();
        let second = client.finalize_module_from_state().unwrap();
        assert_eq!(first.bytecode, second.bytecode);
        for name in ["calls.adjust", "calls.relay", "calls.run"] {
            let id = first.find_function_by_name(name).unwrap();
            assert_eq!(second.find_function_by_name(name), Some(id));
            let body = first.get_function(id).unwrap();
            let instructions = body.instructions.as_ref().unwrap();
            assert_eq!(first.value_use_receipts(id), second.value_use_receipts(id));
            assert_eq!(
                second.get_function(id).unwrap().instructions,
                body.instructions
            );
            let mut encoded = List::new().into();
            encode_instructions_with_fixup(instructions, &mut encoded);
            let start = body.bytecode_offset as usize;
            let end = start + body.bytecode_length as usize;
            assert_eq!(encoded, first.bytecode[start..end]);
        }
        for (caller, callee) in [
            ("calls.run", "calls.relay"),
            ("calls.relay", "calls.adjust"),
        ] {
            let id = first.find_function_by_name(caller).unwrap();
            let target = first.find_function_by_name(callee).unwrap();
            let body = first
                .get_function(id)
                .unwrap()
                .instructions
                .as_ref()
                .unwrap();
            let edges: List<_> = body
                .iter()
                .flat_map(|op| op.direct_callable_operands().copied())
                .collect();
            assert_eq!(edges.as_slice(), &[target.0, target.0]);
        }
        for image in [first, wire(&second)] {
            let id = image.find_function_by_name("calls.run").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(1416));
        }
    }
}

#[test]
fn a_stale_decoded_body_cannot_mask_a_bad_archive_range() {
    let mut module = provider();
    let id = module.find_function_by_name("calls.relay").unwrap();
    let body = module.get_function_mut(id).unwrap();
    assert!(body.instructions.is_some());
    body.bytecode_offset = u32::MAX;
    let ids: Map<_, _> = module.functions.iter().map(|f| (f.id.0, f.id)).collect();
    let mut client = VbcCodegen::new();
    assert_eq!(
        client.merge_archive_function_bodies(&module, &ids.into()),
        0
    );
    let error = client.finalize_module_from_state().unwrap_err().to_string();
    assert!(
        error.contains(&format!(
            "archive function {} has an invalid code range",
            id.0
        )),
        "{error}"
    );
}
