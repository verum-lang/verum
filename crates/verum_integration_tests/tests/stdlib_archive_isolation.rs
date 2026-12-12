//! The embedded archive must match the host target and its own sidecars.
//! Neither its projected registry nor its dependency graph describes a
//! different stdlib supplied by a caller.

use std::{borrow::Cow, fs, path::Path, process::Command, sync::Arc};
use verum_ast::FileId;
use verum_compiler::{
    CompilationPipeline, CompilerOptions, Session,
    core_compiler::StdlibModuleResolver,
    embedded_stdlib::get_embedded_stdlib,
    embedded_stdlib_metadata::{decode_metadata, get_runtime_metadata},
    embedded_stdlib_vbc::get_runtime_archive,
    embedded_symbol_graph,
    pipeline::get_cached_stdlib_registry,
    precompile::{PrecompileConfig, precompile_stdlib},
    symbol_graph_baked::BakedSymbolGraph,
};

#[test]
fn embedded_archive_covers_target_sources_and_has_a_matching_symbol_index() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../core")
        .canonicalize()
        .unwrap();
    let session = Session::new(CompilerOptions::default());
    let mut resolver = StdlibModuleResolver::with_target(&root, session.target_config().clone());
    resolver.discover().expect("discover target stdlib");
    let sources = get_embedded_stdlib().expect("embedded sources");
    let archive = get_runtime_archive().expect("embedded bytecode");
    assert!(archive.is_stdlib() && archive.is_compressed());
    let graph = BakedSymbolGraph::from_bytes(Cow::Borrowed(
        embedded_symbol_graph::embedded_bytes().expect("embedded symbols"),
    ))
    .expect("symbol graph format");
    assert!(resolver.module_count() > 0);
    assert_eq!(graph.entry_count(), archive.index.len());
    assert!(graph.function_count() > 0);

    // A target can select a different roster from the development host.
    // Check names and actual contents, not a fixed count of modules.
    let mut files = 0;
    for module in resolver.modules_in_order() {
        let index = graph
            .entry_index(&module.name)
            .unwrap_or_else(|| panic!("missing {}", module.name));
        assert_eq!(archive.index[index as usize].name, module.name);
        for path in &module.source_files {
            let relative = path
                .strip_prefix(&root)
                .unwrap()
                .to_str()
                .unwrap()
                .replace('\\', "/");
            let source = sources
                .get_file(&relative)
                .unwrap_or_else(|| panic!("missing {relative}"));
            assert!(
                source.as_bytes() == fs::read(path).unwrap(),
                "stale {relative}"
            );
            files += 1;
        }
    }

    // Validate file-mounted units as well. A member can carry imports that
    // will only receive concrete function slots when the program is linked.
    for (index, entry) in archive.index.iter().enumerate() {
        assert_eq!(graph.entry_index(&entry.name), Some(index as u32));
        archive
            .load_module_by_index(index)
            .unwrap_or_else(|error| panic!("{}: {error}", entry.name));
    }
    for index in 0..graph.function_count() as u32 {
        assert!((graph.module_of_index(index) as usize) < archive.index.len());
        assert_eq!(
            graph.function_index(graph.function_name(index)),
            Some(index)
        );
    }
    let metadata = get_runtime_metadata().expect("embedded type information");
    assert!(!metadata.types.is_empty() && !metadata.functions.is_empty());
    eprintln!(
        "Verified {files} selected sources, {} bytecode modules and {} indexed functions",
        archive.index.len(),
        graph.function_count()
    );
}

#[test]
fn consecutive_checks_respect_the_selected_archive() {
    // The full-registry mode exercises publication. Normal mode exercises the
    // embedded reachability filter. Keep process-wide state local to each run.
    const CHILD: &str = "VERUM_TEST_ARCHIVE_ISOLATION";
    if std::env::var_os(CHILD).is_none() {
        for full in [false, true] {
            let mut command = Command::new(std::env::current_exe().unwrap());
            command
                .args(["--exact", "consecutive_checks_respect_the_selected_archive"])
                .env(CHILD, "1")
                .env_remove("VERUM_STDLIB_PATH")
                .env_remove("VERUM_NO_STDLIB_SCOPE")
                .env_remove("VERUM_FULL_STDLIB");
            if full {
                command.env("VERUM_FULL_STDLIB", "1");
            }
            assert!(
                command.status().unwrap().success(),
                "full registry = {full}"
            );
        }
        return;
    }

    for (selected, other) in [("alpha", "beta"), ("beta", "alpha")] {
        let sdk = tempfile::tempdir().unwrap();
        let config = PrecompileConfig {
            stdlib_path: sdk.path().join("core"),
            output_path: sdk.path().join("runtime.vbca"),
            target_triple: None,
            threads: None,
            verbose: false,
        };
        fs::create_dir_all(config.stdlib_path.join(selected)).unwrap();
        fs::write(
            config.stdlib_path.join("mod.vr"),
            format!("module core; public module prelude; public module {selected};"),
        )
        .unwrap();
        fs::write(
            config.stdlib_path.join("prelude.vr"),
            "module core.prelude; public type Amount is { public n: Int };",
        )
        .unwrap();
        fs::write(
            config.stdlib_path.join(selected).join("mod.vr"),
            format!("module core.{selected}; public type Entry is {{ public value: Int }};"),
        )
        .unwrap();
        let result = precompile_stdlib(&config).unwrap();
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let sidecar = fs::read(config.output_path.with_extension("core_metadata")).unwrap();
        let metadata = decode_metadata(&sidecar).unwrap();

        let project = tempfile::tempdir().unwrap();
        let input = project.path().join("main.vr");
        let source = format!(
            "mount core.{selected}.{{Entry}};\n\
             fn main() -> Int {{ let x = Amount {{ n: 42 }}; let item = Entry {{ value: x.n }}; item.value }}\n"
        );
        fs::write(&input, &source).unwrap();
        let mut session = Session::new(CompilerOptions {
            input,
            ..Default::default()
        });
        let mut pipeline = CompilationPipeline::new(&mut session);
        pipeline.set_stdlib_metadata(Arc::new(metadata));
        pipeline.run_check_only().unwrap();
        let checked = pipeline.session();
        assert!(!checked.has_errors(), "{:?}", checked.diagnostics());
        assert_eq!(
            checked.source_content(FileId::new(0)).unwrap().as_str(),
            source
        );
        let registry = checked.module_registry();
        let registry = registry.read();
        let owner = registry.get_by_path(&format!("core.{selected}")).unwrap();
        assert!(owner.file_id.is_dummy() && owner.ast.file_id.is_dummy());
        assert!(registry.get_by_path(&format!("core.{other}")).is_none());
        assert!(get_cached_stdlib_registry().is_none());
    }
}
