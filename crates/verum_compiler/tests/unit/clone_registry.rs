use verum_vbc::interpreter::Interpreter;

pub(crate) fn run_payloads(expand_directly: bool) {
    let source = include_str!("../fixtures/derive_clone_values.vr");
    let mut session = crate::Session::new(crate::CompilerOptions::default());
    let project = tempfile::tempdir().unwrap();
    let file = session
        .load_source_string(source, project.path().join("protocols.vr"))
        .unwrap();
    let mut pipeline = crate::pipeline::CompilationPipeline::new_interpreter(&mut session);
    let ast = if expand_directly {
        let mut ast = verum_fast_parser::FastParser::new()
            .parse_module_str(source, file)
            .unwrap();
        let registry = crate::derives::DeriveRegistry::new();
        let mut generated = verum_common::List::new();
        for item in &mut ast.items {
            if let verum_ast::ItemKind::Type(decl) = &mut item.kind
                && let Some(index) = decl
                    .attributes
                    .iter()
                    .position(|a| a.name.as_str() == "derive")
            {
                let attribute = decl.attributes.remove(index);
                generated.push(registry.expand("Clone", decl, attribute.span).unwrap());
            }
        }
        assert_eq!(generated.len(), 3);
        ast.items.extend(generated);
        ast
    } else {
        pipeline.phase_parse(file).unwrap()
    };
    let compiled = pipeline
        .compile_test_unit_to_vbc(ast)
        .expect("checked source");
    let wire = verum_vbc::serialize::serialize_module(&compiled).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    for module in [compiled, restored.into()] {
        verum_vbc::validate::validate_module(&module).unwrap();
        let entry = module
            .find_function_by_name("core.base.protocols.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 111033);
    }
}

#[test]
fn registered_clone_reconstructs_tags_and_calls_both_payload_witnesses() {
    run_payloads(true);
}
