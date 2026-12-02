//! An unimplemented assumption remains visible by name without supplying data.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn evaluating_an_axiom_refuses_every_result_shape() {
    let ast = Parser::new(
        r#"
        public axiom undecided() -> Bool;
        public axiom chosen_number() -> Int;
        public axiom proposition() ensures 1 == 1;
        public fn compute() -> Int { 40 + 2 }
        "#,
    )
    .parse_module()
    .unwrap();
    let source = VbcCodegen::with_config(CodegenConfig::new("laws"))
        .compile_module(&ast)
        .unwrap();
    let restored = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();

    for module in [source, restored] {
        let compute = module.find_function_by_name("laws.compute").unwrap();
        let module = std::sync::Arc::new(module);
        for name in ["laws.undecided", "laws.chosen_number", "laws.proposition"] {
            let assumption = module.find_function_by_name(name).unwrap();
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            vm.run_global_ctors().unwrap();
            assert_eq!(vm.execute_function(compute).unwrap().try_as_i64(), Some(42));
            let error = vm.execute_function(assumption).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains(&format!("axiom `{name}` has no runtime witness")),
                "{error}"
            );
        }
    }
}
