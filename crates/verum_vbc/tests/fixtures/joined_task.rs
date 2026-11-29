#[path = "../support/selected_stdlib.rs"]
mod selected_stdlib;

pub fn module() -> verum_vbc::VbcModule {
    module_with_probe(include_str!("joined_task.vr"))
}

pub fn module_with_probe(probe: &str) -> verum_vbc::VbcModule {
    module_with_probe_in("async/executor.vr", probe)
}

pub fn module_with_probe_in(path_to_probe: &str, probe: &str) -> verum_vbc::VbcModule {
    module_with_units(path_to_probe, probe, &[])
}

pub fn module_with_units(path_to_probe: &str, probe: &str, extra: &[(&str, &str)]) -> verum_vbc::VbcModule {
    use verum_ast::{FileId, cfg::TargetConfig};
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

    let mut units = verum_common::List::new();
    let base = include_str!("joined_task.symbols").lines()
        .map(|line| line.split_once(' ').unwrap_or((line, "")));
    for (index, (path, symbols)) in base.chain(extra.iter().copied()).enumerate() {
        let mut unit = selected_stdlib::source_unit(path, symbols, index);
        if path == path_to_probe {
            let child = FastParser::new()
                .parse_module_str(probe, FileId::new(100))
                .unwrap();
            unit.items.extend(child.items);
        }
        units.push(unit);
    }
    let inputs: verum_common::List<_> = units.iter().collect();
    let config = CodegenConfig::new("").with_target(TargetConfig::macos_aarch64());
    let mut compiler = VbcCodegen::with_config(config);
    compiler.initialize();
    compiler.collect_unit_declarations(&inputs).unwrap();
    compiler.resolve_pending_imports();
    compiler.compile_unit_items(&inputs, ItemFailurePolicy::Strict).unwrap();
    let mut module = compiler.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}

pub fn probe_source(name: &str) -> String {
    std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name)).unwrap()
}

pub fn check_both_images(module: verum_vbc::VbcModule, probe: &str, expected: i64) {
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, module) in [("source", module), ("wire", wire)] {
        let entry = module.find_function_by_name(probe).unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let result = vm.execute_function(entry).unwrap_or_else(|err| panic!("{layer}: {err}"));
        assert_eq!(result.try_as_i64(), Some(expected), "{layer}");
    }
}
