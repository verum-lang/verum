//! T5399: a mounted declaration needs the selected VBC operation as evidence.
use std::sync::Arc;
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::CoreMetadata, module_projection::project_modules};

#[test]
fn scalar_transfer_requires_matching_archive_evidence() {
    let mut metadata =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    check(&mut metadata);
}

fn check(metadata: &mut Arc<CoreMetadata>) {
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in project_modules(metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(module);
    }
    let errors = |metadata: &Arc<CoreMetadata>, source: &str| {
        let mut program = Parser::new(source).parse_module().unwrap();
        let mut checker = TypeChecker::new_with_core(metadata.clone());
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_module_path("consumer");
        checker.register_primitives();
        checker.register_builtins();
        checker.register_stdlib_types_for_module(&program);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut program);
        let mut errors = List::new();
        let setup = checker.with_prepared_module(&program, |checker| {
            errors.extend(checker.check_prepared_module_bodies(&program));
        });
        errors.extend(setup);
        errors.extend(checker.take_deferred_errors());
        errors
            .iter()
            .chain(checker.diagnostic_sources())
            .map(|e| format!("{} {e}", e.to_diagnostic().code().unwrap_or("unclassified")).into())
            .collect::<List<Text>>()
    };
    let mount = "mount core.intrinsics.conversion.bitcast as cast_bits;";
    let valid = format!("{mount} fn convert(x:Float32)->UInt32 {{ unsafe {{ cast_bits(x) }} }}");
    let got = errors(metadata, &valid);
    assert!(got.is_empty(), "{got:?}");
    let inferred = format!("{mount} fn convert(x:Int32)->UInt64 {{ unsafe {{ cast_bits(x) }} }}");
    let explicit = "fn convert(x:UInt64)->Float32 { unsafe { core.intrinsics.conversion.bitcast<UInt64,Float32>(x) } }";
    for source in [inferred.as_str(), explicit] {
        let got = errors(metadata, source);
        assert!(
            got.iter()
                .any(|e| e.starts_with("E0444 ") && e.contains("equal scalar widths")),
            "{source}: {got:?}"
        );
    }
    // Retaining the exact same declaration and loader cannot compensate for
    // a different member inventory. The sidecar alone proves no operation.
    let inventory = &mut Arc::make_mut(metadata).receiver_projection_members;
    inventory[0].1 ^= 1;
    let got = errors(metadata, &inferred);
    assert!(got.is_empty(), "{got:?}");
}
