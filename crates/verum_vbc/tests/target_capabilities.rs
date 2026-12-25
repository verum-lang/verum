#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter, target::TargetCapabilities};

fn module() -> verum_vbc::module::VbcModule {
    let source = include_str!("fixtures/target_capabilities.vr");
    VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap()
}

#[test]
fn unchecked_meta_queries_cannot_claim_purity_in_an_archive() {
    let error = verum_vbc::serialize::serialize_module(&module()).unwrap_err();
    assert!(error.to_string().contains("lacks checked pure write evidence"), "{error}");
}

#[test]
fn absent_target_and_unbound_generic_refuse_instead_of_answering_false() {
    let module = Arc::new(module());
    let id = module.find_function_by_name("word").unwrap();
    let error = Interpreter::new(module.clone())
        .execute_function(id)
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("target capabilities were not supplied"),
        "{error}"
    );
    let mut vm = Interpreter::new(module.clone());
    vm.state.config.target_capabilities = Some(Arc::new(TargetCapabilities {
        triple: "test-unknown-none".into(),
        max_atomic_bits: 64,
        layout: verum_vbc::target_layout::TargetLayout::VBC,
        features: Default::default(),
    }));
    let id = module.find_function_by_name("target_has_atomic").unwrap();
    assert!(vm.execute_function(id).is_err());
}
