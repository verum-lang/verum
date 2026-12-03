use verum_compiler::{CompilationPipeline, CompilerOptions, CoreConfig, Session};

fn admission_trace(path: &std::path::Path, num_threads: usize) -> tracing::Dispatch {
    let level = if num_threads == 1 { tracing::Level::INFO } else { tracing::Level::DEBUG };
    tracing::Dispatch::new(tracing_subscriber::fmt()
        .without_time()
        .with_ansi(false)
        .with_max_level(level)
        .with_writer(std::sync::Mutex::new(std::fs::File::create(path).unwrap()))
        .finish())
}

#[test]
fn a_failed_method_preserves_independent_sibling_diagnostics() {
    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module inherent; public module conforming;").unwrap();
    std::fs::write(core.join("inherent.vr"), r#"module core.inherent;
public type Counter<T> is { value: T };
implement<T> Counter<T> {
    fn first(&self, only_first: T) -> Int { self.missing_first() }
    fn valid(&self) -> &T { &self.value }
    @cfg(any()) fn omitted(&self) -> Int { self.missing_inactive() }
    fn last(&self) -> Int { self.missing_last() }
    fn leaked(&self) -> Int { only_first }
}"#).unwrap();
    std::fs::write(core.join("conforming.vr"), r#"module core.conforming;
public type Inspect is protocol { fn first(&self) -> Int; fn last(&self) -> Int; };
public type Counter is { value: Int };
implement Inspect for Counter {
    fn first(&self) -> Int { self.missing_first() }
    fn last(&self) -> Int { self.missing_last() }
}"#).unwrap();

    let output = root.path().join("runtime.vbca");
    let mut serial = None;
    for threads in [1, 2] {
        let mut session = Session::new(CompilerOptions {
            input: core.join("mod.vr"), num_threads: threads, ..Default::default()
        });
        CompilationPipeline::new_core(&mut session, CoreConfig::new(&core).with_output(&output))
            .compile_core().expect_err("invalid methods admitted");
        let diagnostics = session.format_diagnostics();
        assert_eq!(session.error_count(), 5, "{diagnostics}");
        for location in ["inherent.vr:4:", "inherent.vr:7:", "inherent.vr:8:", "conforming.vr:5:", "conforming.vr:6:"] {
            assert!(diagnostics.contains(location), "{location}: {diagnostics}");
        }
        let reported = session.diagnostics();
        assert!(reported.iter().all(|d| !d.message().contains("missing_inactive")));
        assert!(reported.iter().any(|d| d.code() == Some("E100") && d.message().contains("only_first")));
        assert!(!output.exists());
        if let Some(first) = &serial { assert_eq!(&diagnostics, first); }
        serial = Some(diagnostics);
    }
}

#[test]
fn independent_source_failures_are_reported_together_without_an_archive() {
    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module first; public module second; public module valid;").unwrap();
    std::fs::write(core.join("first.vr"), r#"module core.first;
public fn first_failure<T>(only_first: T) -> Int { true }
public fn valid<T>(value: T) -> T { value }
@cfg(any()) fn omitted() -> Int { missing_inactive }
public fn independent() -> Bool { 41 }
public fn leaked() -> Int { only_first }
"#).unwrap();
    std::fs::write(core.join("second.vr"), "module core.second; public fn second_failure() -> Bool { 7 }").unwrap();
    std::fs::write(core.join("valid.vr"), "module core.valid; public fn valid() -> Int { 73 }").unwrap();
    let output = root.path().join("runtime.vbca");
    let mut serial = None;
    for num_threads in [1, 2, 4] {
        let trace_path = root.path().join("admission.log");
        let trace_dispatch = admission_trace(&trace_path, num_threads);
        let mut session = Session::new(CompilerOptions { input: core.join("mod.vr"), num_threads, ..Default::default() });
        let error = tracing::dispatcher::with_default(&trace_dispatch, || {
            CompilationPipeline::new_core(&mut session, CoreConfig::new(&core).with_output(&output))
                .compile_core().expect_err("invalid source was admitted").to_string()
        });
        let trace = std::fs::read_to_string(trace_path).unwrap();
        let completions: verum_common::List<_> = trace.lines()
            .filter(|line| line.contains("completed source admission")).collect();
        if num_threads > 1 {
            assert_eq!(completions.len(), 4, "{trace}");
            for (owner, errors) in [("core", 0), ("core.valid", 0), ("core.first", 3), ("core.second", 1)] {
                let event = completions.iter().find(|line| line.contains(&format!("module=\"{owner}\"")))
                    .unwrap_or_else(|| panic!("missing completed admission of {owner}: {trace}"));
                let fields = |name| event.split_whitespace().find_map(|field| field.strip_prefix(name));
                assert!(fields("elapsed_us=").unwrap().parse::<u128>().is_ok(), "{event}");
                assert_eq!(fields("errors=").unwrap().parse::<usize>().unwrap(), errors, "{event}");
            }
        } else {
            assert!(completions.is_empty(), "{trace}");
        }
        assert!(!output.exists(), "failed admission published bytecode");
        assert!(error.contains("core.first") && error.contains("core.second"), "{error}");
        let rendered = session.format_diagnostics();
        assert!(rendered.contains("first.vr") && rendered.contains("second.vr"), "{rendered}");
        assert_eq!(session.error_count(), 4, "{rendered}");
        for location in ["first.vr:2:", "first.vr:5:", "first.vr:6:"] {
            assert!(rendered.contains(location), "{location}: {rendered}");
        }
        let reported = session.diagnostics();
        assert!(reported.iter().any(|d| d.code() == Some("E100") && d.message().contains("only_first")));
        assert!(reported.iter().all(|d| !d.message().contains("missing_inactive")));
        let result = (error, rendered);
        if let Some(serial) = &serial {
            assert_eq!(&result, serial, "worker count changed diagnostics");
        } else {
            serial = Some(result);
        }
    }
}

#[test]
fn parallel_admission_preserves_lexical_owners_and_cross_module_calls() {
    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module first; public module second; public module consumer;").unwrap();
    std::fs::write(core.join("first.vr"), r#"
        module core.first;
        public type Cell is { public value: Int };
        public type Reply is Data { value: Int, @cfg(any()) absent: Unavailable }
            | @cfg(all()) @cfg(any()) Hidden(Unavailable) | Empty;
        public fn make() -> Cell {
            let reply = Reply.Data { value: 73 };
            let value = match reply { Reply.Data { value } => value, Reply.Empty => 0 };
            Cell { value }
        }
    "#).unwrap();
    std::fs::write(core.join("second.vr"), "module core.second; public type Cell is { public value: Bool }; public fn make() -> Cell { Cell { value: true } }").unwrap();
    std::fs::write(core.join("consumer.vr"), "module core.consumer; mount core.first.make; public fn answer() -> Int { make().value }").unwrap();
    let mut serial_archive = None;
    for num_threads in [1, 2, 4] {
        let output = root.path().join(format!("runtime-{num_threads}.vbca"));
        let mut session = Session::new(CompilerOptions { input: core.join("mod.vr"), num_threads, ..Default::default() });
        let trace_dispatch = admission_trace(&root.path().join("admission.log"), num_threads);
        let result = tracing::dispatcher::with_default(&trace_dispatch, || {
            CompilationPipeline::new_core(&mut session, CoreConfig::new(&core).with_output(&output)).compile_core()
        }).unwrap_or_else(|error| panic!("{error}\n{}", session.format_diagnostics()));
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        assert_eq!(session.error_count(), 0);
        assert!(output.exists());
        let bytes = std::fs::read(&output).unwrap();
        if let Some(serial) = &serial_archive {
            assert_eq!(&bytes, serial, "worker count changed the archive");
        } else {
            serial_archive = Some(bytes);
        }
        let archive = verum_vbc::archive::read_archive_from_file(&output).unwrap();
        let app = verum_fast_parser::Parser::new(
            "module app; mount core.consumer.answer; fn main() -> Int { answer() }",
        ).parse_module().unwrap();
        let mut codegen = verum_vbc::codegen::VbcCodegen::with_config(
            verum_vbc::codegen::CodegenConfig::new("app"),
        );
        verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&archive)
            .apply_lazy_with_types(&mut codegen, &app, &[]).unwrap();
        codegen.collect_unit_declarations(&[&app]).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_unit_items(&[&app], verum_vbc::codegen::ItemFailurePolicy::Strict).unwrap();
        let module = codegen.finalize_module_from_state().unwrap();
        let entry = module.find_function_by_name("app.main").unwrap();
        let result = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
            .execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
}

#[test]
fn failed_stdlib_bake_links_to_editable_sources_after_snapshot_cleanup() {
    use verum_compiler::precompile::{PrecompileConfig, precompile_stdlib};
    let project = tempfile::tempdir().unwrap();
    let root = project.path().join("library");
    for (group, function) in [("left", "one"), ("right", "two")] {
        let directory = root.join(group);
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(directory.join("mod.vr"), format!("module core.{group}; public module leaf;")).unwrap();
        std::fs::write(directory.join("leaf.vr"),
            format!("module core.{group}.leaf;\npublic fn {function}() -> Int {{ true }}")).unwrap();
    }
    std::fs::write(root.join("mod.vr"), "module core; public module left; public module right;").unwrap();

    let config = PrecompileConfig::for_source(root.clone(), project.path());
    let message = format!("{:#}", precompile_stdlib(&config).expect_err("invalid source compiled"));
    for group in ["left", "right"] {
        let file = root.join(group).join("leaf.vr");
        assert!(message.contains(&format!("{}:2:", file.display())), "{message}");
        assert!(file.is_file());
    }
    assert!(!message.contains(&config.output_path.parent().unwrap().display().to_string()), "{message}");
    assert!(!config.output_path.exists());

    let file = root.join("left/leaf.vr");
    std::fs::write(&file, "module core.left.leaf; public fn (").unwrap();
    let syntax = format!("{:#}", precompile_stdlib(&config).expect_err("invalid syntax compiled"));
    assert!(syntax.contains(&file.display().to_string()), "{syntax}");
    assert!(!syntax.contains(&config.output_path.parent().unwrap().display().to_string()), "{syntax}");
}
