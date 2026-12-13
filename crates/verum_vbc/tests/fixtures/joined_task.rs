#[path = "../support/checked_stdlib.rs"]
mod checked_stdlib;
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
    module_from_units(include_str!("joined_task.symbols"), path_to_probe, probe, extra)
}

pub fn module_from_units(manifest: &str, path_to_probe: &str, probe: &str, extra: &[(&str, &str)]) -> verum_vbc::VbcModule {
    module_with_source_probes(manifest, &[(path_to_probe, probe)], extra)
}

pub fn module_with_source_probes(manifest: &str, probes: &[(&str, &str)], extra: &[(&str, &str)]) -> verum_vbc::VbcModule {
    module_with_source_clients(manifest, probes, extra, &[])
}

pub fn module_with_source_clients(manifest: &str, probes: &[(&str, &str)], extra: &[(&str, &str)], clients: &[&str]) -> verum_vbc::VbcModule {
    use verum_ast::{FileId, cfg::TargetConfig};
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

    let mut units = verum_common::List::new();
    let mut inputs: verum_common::List<(&str, String)> = verum_common::List::new();
    for (path, more) in roster_entries(manifest).chain(extra.iter().copied()) {
        if let Some((_, symbols)) = inputs.iter_mut().find(|(existing, _)| *existing == path) {
            symbols.push(' ');
            symbols.push_str(more);
        } else {
            inputs.push((path, more.to_owned()));
        }
    }
    for (index, (path, symbols)) in inputs.into_iter().enumerate() {
        let mut unit = selected_stdlib::source_unit(path, &symbols, index);
        for (probe_index, (_, source)) in probes.iter().enumerate().filter(|(_, (module, _))| *module == path) {
            let child = FastParser::new()
                .parse_module_str(source, FileId::new(10_000 + probe_index as u32))
                .unwrap();
            unit.items.extend(child.items);
        }
        units.push(unit);
    }
    for (index, client) in clients.iter().enumerate() {
        let client_id = FileId::new(10_000 + (probes.len() + index) as u32);
        units.push(FastParser::new().parse_module_str(client, client_id).unwrap());
    }
    checked_stdlib::check_pure_declarations(&mut units);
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

pub fn module_with_rosters(path: &str, probe: &str, rosters: &[&str]) -> verum_vbc::VbcModule {
    let contents: verum_common::List<_> = rosters.iter().map(|name| probe_source(name)).collect();
    let roots: verum_common::List<_> = contents.iter().flat_map(|roster| roster_entries(roster)).collect();
    module_with_units(path, probe, roots.as_slice())
}

fn roster_entries(manifest: &str) -> impl Iterator<Item = (&str, &str)> {
    manifest.lines().filter(|line| !line.is_empty())
        .map(|line| line.split_once(' ').unwrap_or((line, "")))
}

pub fn probe_source(name: &str) -> String {
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../verum_vbc/tests/fixtures");
    std::fs::read_to_string(fixtures.join(name)).unwrap()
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
