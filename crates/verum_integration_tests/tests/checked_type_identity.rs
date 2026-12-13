use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter};

#[test]
fn complete_generic_identity_agrees_with_properties_and_survives_archive() {
    let source = include_str!("../../verum_vbc/tests/fixtures/generic_type_identity.vr");
    let mut ast = Parser::new(source).parse_module().unwrap();
    let mut checker = verum_types::TypeChecker::new();
    checker.register_primitives();
    let mut errors = verum_common::List::new();
    let issues = checker.with_prepared_module(&ast, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&ast));
    });
    errors.extend(issues);
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    assert!(checker.diagnostic_sources().is_empty(), "{:?}", checker.diagnostic_sources());
    for diagnostic in checker.diagnostics() {
        assert!(!diagnostic.is_error(), "{diagnostic:?}");
    }
    checker.commit_resolved_call_targets(&mut ast);
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    for module in [module, restored] {
        let probe = module.find_function_by_name("probe").unwrap();
        let listing = verum_vbc::disassemble::disassemble_module(&module);
        let mut vm = Interpreter::new(Arc::new(module));
        let result = vm.execute_function(probe).unwrap_or_else(|error| panic!("{error:?}\n{listing}"));
        assert_eq!(result.try_as_i64(), Some(73));
    }
}
