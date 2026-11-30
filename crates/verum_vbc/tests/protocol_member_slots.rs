#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(implementation_first: bool) -> VbcModule {
    let protocol = Parser::new(
        r#"
        module sample.protocols;
        public type Stream is protocol {
            type Item;
            fn hint(&self) -> Int { 7 }
            fn step(self) -> Self.Item;
        };
    "#,
    )
    .parse_module()
    .unwrap();
    let client = Parser::new(
        r#"
        module sample.client;
        mount sample.protocols.Stream;
        type Cursor is { value: Int };
        implement Stream for Cursor {
            type Item = Int;
            fn step(self) -> Int { self.value }
        }
        type Custom is { value: Int };
        implement Stream for Custom {
            type Item = Int;
            fn step(self) -> Int { self.value }
            fn hint(&self) -> Int { 11 }
        }
        fn read<C: Stream<Item = Int>>(cursor: C) -> Int {
            let hint = cursor.hint();
            hint + cursor.step()
        }
        fn main() -> Int {
            read(Cursor { value: 2 }) * 100 + read(Custom { value: 4 })
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let files = if implementation_first {
        [&client, &protocol]
    } else {
        [&protocol, &client]
    };
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new(""));
    codegen.initialize();
    codegen.collect_unit_declarations(&files).unwrap();
    codegen
        .compile_unit_items(&files, ItemFailurePolicy::Strict)
        .unwrap();
    codegen.finalize_module().unwrap()
}

fn images(module: VbcModule) -> [VbcModule; 2] {
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    [module, wire]
}

#[test]
fn inherited_and_explicit_methods_keep_the_protocol_order() {
    for implementation_first in [true, false] {
        for module in images(compile(implementation_first)) {
            for receiver in ["Cursor", "Custom"] {
                let ty = module
                    .types
                    .iter()
                    .find(|ty| module.get_string(ty.name) == Some(receiver))
                    .unwrap();
                let row = &ty.protocols[0];
                let names: verum_common::List<_> = row
                    .methods
                    .iter()
                    .map(|id| {
                        let method = &module.functions[*id as usize];
                        module
                            .get_string(method.declaration_identity.as_ref().unwrap().source_name)
                            .unwrap()
                    })
                    .collect();
                assert_eq!(
                    names.as_slice(),
                    ["hint", "step"],
                    "{receiver}, implementation first: {implementation_first}"
                );
            }
            let entry = module.find_function_by_name("sample.client.main").unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(915));
        }
    }
}

#[test]
fn a_stale_row_cannot_invoke_another_members_body() {
    let mut module = compile(false);
    let cursor = module
        .types
        .iter()
        .position(|ty| module.get_string(ty.name) == Some("Cursor"))
        .unwrap();
    module.types[cursor].protocols[0].methods.swap(0, 1);
    for module in images(module) {
        let entry = module.find_function_by_name("sample.client.main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let error = vm.execute_function(entry).unwrap_err().to_string();
        assert!(
            error.contains("protocol member `hint` selects a different declared method"),
            "{error}"
        );
    }
}
