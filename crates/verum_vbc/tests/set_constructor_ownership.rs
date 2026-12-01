//! A source type named Set owns both static factory bodies; a declared factory
//! must receive its argument exactly once on the direct and serialized paths.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn same_leaf_set_uses_its_declared_constructors() {
    let source = r#"
        type Set is { reported: Int };
        implement Set {
            fn new() -> Set { Set { reported: 47 } }
            fn with_capacity(size: Int) -> Set { Set { reported: size + 8 } }
            fn len(&self) -> Int { self.reported }
            fn is_empty(&self) -> Bool { self.reported == 47 }
        }
        fn next(calls: &mut Int) -> Int {
            *calls = *calls + 1;
            13
        }
        fn probe() -> Int {
            let mut calls = 0;
            let empty = Set.new();
            let reserved = Set.with_capacity(next(&mut calls));
            let fixed: [Int; 2] = [3, 5];
            if !empty.is_empty() || reserved.is_empty() { return 0; }
            if fixed.len() != 2 || len(fixed) != 2 { return 0; }
            empty.len() + len(reserved) + calls
        }
    "#;
    let ast = Parser::new(source).parse_module().expect("local Set source");
    let source = VbcCodegen::with_config(CodegenConfig::new("local_set"))
        .compile_module(&ast)
        .expect("local Set constructors");
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let probe = module.find_function_by_name("local_set.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(69));
    }
}
