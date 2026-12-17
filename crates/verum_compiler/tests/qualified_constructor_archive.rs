//! Qualified data construction retains its owner through source and archives.
use verum_common::{List, Shared, Text};
use verum_compiler::{
    CompilationPipeline, CompilerOptions, CoreConfig, Session, archive_ctx_loader::ArchiveCtxCache,
};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;
use verum_vbc::{
    archive::VbcArchive,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

const PROVIDER: &str = "module core.provider; public type Wrapped is (Int); public type Marker is (); public type Pair is (Int, Bool); public type Carrier<T> is (T); type Hidden is (Int);";
const CONSUMER: &str = r#"
mount core.provider as api;
mount core.provider.{Wrapped, Marker, Pair, Carrier};
public pure fn probe() -> Int {
    let unit = api.Marker();
    let pair = api.Pair(73, true);
    let wrapped = api.Wrapped(pair.0);
    let typed: Carrier<Int> = api.Carrier<Int>(wrapped.0);
    typed.0
}
"#;

fn compile(consumer: &str) -> Result<VbcArchive, Text> {
    compile_provider(PROVIDER, consumer)
}

fn compile_provider(provider: &str, consumer: &str) -> Result<VbcArchive, Text> {
    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    for (file, source) in [
        (
            "mod.vr",
            "module core; public module provider; public module consumer;".to_owned(),
        ),
        ("provider.vr", provider.to_owned()),
        ("consumer.vr", format!("module core.consumer; {consumer}")),
    ] {
        std::fs::write(core.join(file), source).unwrap();
    }
    let output = root.path().join("stdlib.vbca");
    let mut session = Session::new(CompilerOptions {
        input: core.join("mod.vr"),
        ..Default::default()
    });
    CompilationPipeline::new_core(&mut session, CoreConfig::new(&core).with_output(&output))
        .compile_core()
        .map_err(|error| Text::from(format!("{error}\n{}", session.format_diagnostics())))?;
    Ok(verum_vbc::archive::read_archive_from_file(&output).unwrap())
}

fn provider_registry(source: &str) -> verum_modules::ModuleRegistry {
    let mut registry = verum_modules::ModuleRegistry::new();
    registry.register(verum_modules::ModuleInfo::new(
        verum_modules::ModuleId::new(0),
        verum_modules::ModulePath::from_str("core.provider"),
        Parser::new(source).parse_module().unwrap(),
        verum_ast::FileId::new(0),
        source.into(),
    ));
    registry
}

fn archive_checker(archive: &VbcArchive, eager: bool) -> TypeChecker {
    let metadata = verum_compiler::archive_metadata::archive_to_core_metadata(archive).unwrap();
    let encoded = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
    let metadata =
        Shared::new(verum_types::core_metadata::decode_metadata(&encoded).unwrap()).into_arc();
    let registry = provider_registry("");
    let mut checker = if eager {
        let mut checker = TypeChecker::with_minimal_context();
        checker.set_module_registry_direct(registry);
        checker.load_core_eager(metadata);
        checker
    } else {
        let mut checker = TypeChecker::new_with_core(metadata);
        checker.set_module_registry_direct(registry);
        checker.register_primitives();
        checker
    };
    checker.set_current_module_path("app");
    checker
}

fn archive_errors(checker: &mut TypeChecker, source: &str) -> List<Text> {
    let ast = Parser::new(source).parse_module().unwrap();
    checker.register_stdlib_types_for_module(&ast);
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&ast)
        .iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|error| error.is_error())
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors
}

#[test]
fn a_private_sum_crosses_modules_through_its_public_operations() {
    let provider = "module core.provider;
        type Receipt is Issued(Int) | Blank;
        public fn issue(n:Int)->Receipt { Issued(n) }
        public fn number(x:Receipt)->Int { match x { Issued(n)=>n, Blank=>0 } }";
    let consumer = "mount core.provider.{issue, number};
        public fn probe()->Int { number(issue(73)) }";
    let archive = compile_provider(provider, consumer).unwrap();
    execute(
        &archive,
        "module app; mount core.consumer.probe; fn main()->Int {probe()}",
    );

    let forged = "mount core.provider.number; public fn probe()->Int { number(Issued(73)) }";
    let error = compile_provider(provider, forged)
        .err()
        .expect("a foreign module cannot supply the private case");
    assert!(error.contains("Issued"), "{error}");
}

#[test]
fn qualified_constructors_execute_after_source_archive_and_wire() {
    for consumer in [
        CONSUMER.to_owned(),
        CONSUMER
            .replace("mount core.provider as api;", "mount core.provider;")
            .replace("api.", "core.provider."),
        r#"mount core.provider as api;
            type Wrapped is (Bool);
            type Carrier<Other> is (Bool);
            public pure fn probe()->Int {
                let local = Wrapped(true);
                let value: api.Carrier<Int> = api.Carrier<Int>(api.Wrapped(73).0);
                value.0
            }"#
        .to_owned(),
    ] {
        let archive = compile(&consumer).unwrap();
        execute(
            &archive,
            "module app; mount core.consumer.probe; fn main()->Int {probe()}",
        );
    }
}

fn execute(archive: &VbcArchive, source: &str) {
    execute_in(VbcCodegen::with_config(CodegenConfig::new("app")), archive, source);
}

fn execute_in(mut codegen: VbcCodegen, archive: &VbcArchive, source: &str) {
    let app = Parser::new(source).parse_module().unwrap();
    ArchiveCtxCache::new(&archive)
        .apply_lazy_with_types(&mut codegen, &app, &[])
        .unwrap();
    codegen.collect_unit_declarations(&[&app]).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&[&app], ItemFailurePolicy::Strict)
        .unwrap();
    let module = codegen.finalize_module_from_state().unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    for module in [module, wire] {
        let entry = module.find_function_by_name("app.main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(73)
        );
    }
}

#[test]
fn borrowed_method_replaces_a_qualified_archived_static() {
    let provider = r#"
        module core.provider;
        public type Counter is { value: Int };
        implement Counter {
            public fn install(&mut self, value: Int) -> Int {
                let old = self.value;
                *self = Counter { value: value };
                old
            }
        }
        public static mut COUNT: Counter = Counter { value: 17 };
        public fn current() -> Int { COUNT.value }
    "#;
    let archive = compile_provider(provider, "").unwrap();
    execute(&archive, r#"
        module app;
        mount core.provider.current;
        fn main() -> Int {
            if core.provider.COUNT.install(71) != 17 || current() != 71 { return -1; }
            if core.provider.COUNT.install(73) != 71 { return -2; }
            current()
        }
    "#);
}

#[test]
fn archive_loaded_constructors_execute_without_source_definitions() {
    let archive = compile("public fn probe()->Int {73}").unwrap();
    let source = format!(
        "module app; {}",
        CONSUMER.replace("public pure fn probe", "fn main")
    );
    execute(&archive, &source);
}

#[test]
fn fresh_archive_constructor_schemes_preserve_domains_and_owners() {
    let archive = compile("public fn probe()->Int {73}").unwrap();
    for eager in [false, true] {
        let errors = archive_errors(&mut archive_checker(&archive, eager), CONSUMER);
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
        for (source, expected) in [
            (
                "mount core.provider as api; fn wrong()->Int {let value=api.Carrier<Bool>(73); value.0}",
                "mismatch",
            ),
            (
                "mount core.provider as api; type Hidden is (Int); fn wrong()->Int {let value=api.Hidden(73); value.0}",
                "Hidden",
            ),
            (
                "mount core.provider as api; type Wrapped is (Int); fn wrong()->Wrapped {api.Wrapped(73)}",
                "mismatch",
            ),
        ] {
            let errors = archive_errors(&mut archive_checker(&archive, eager), source);
            assert!(
                errors
                    .iter()
                    .any(|error| error.to_lowercase().contains(&expected.to_lowercase())),
                "eager={eager}, {source}: {errors:?}"
            );
        }
    }
}

#[test]
fn an_eager_constructor_rejects_a_changed_source_registry() {
    let archive = compile("public fn probe()->Int {73}").unwrap();
    let mut checker = archive_checker(&archive, true);
    checker.set_module_registry_direct(provider_registry("public type Wrapped is (Bool);"));
    let source = "mount core.provider.Wrapped; fn invalid()->Int { core.provider.Wrapped(73).0 }";
    let errors = archive_errors(&mut checker, source);
    assert!(
        errors.iter().any(|error| error
            .contains("source dependencies changed while loading core.provider.Wrapped")),
        "{errors:?}"
    );
}

#[test]
fn constructor_payloads_survive_source_archive_and_wire() {
    let provider = "module core.provider; public type Choice<T> is Empty | Hold(T);";
    let consumer = "mount core.provider.Choice;
        fn wrap(callback:fn()->Int)->Choice<fn()->Int> {
            let value=Choice.Hold(callback);value
        }
        fn answer()->Int {73}
        public fn probe()->Int {
            match wrap(answer) {Choice.Hold(callback)=>callback(), Choice.Empty=>0}
        }";
    let archive = compile_provider(provider, consumer).unwrap();
    execute(&archive, "module app; mount core.consumer.probe; fn main()->Int {probe()}");
}

#[test]
fn a_mounted_case_does_not_expose_private_inherent_methods() {
    let provider = r#"module core.provider;
        public type Scope is Singleton | Request;
        implement Scope {
            fn private_rank(&self) -> Int { 73 }
            public fn rank(&self) -> Int { self.private_rank() }
        }"#;
    let archive = compile_provider(provider, "public fn probe()->Int {73}").unwrap();
    for eager in [false, true] {
        let direct = "mount core.provider.Scope;";
        let renamed = "mount core.provider.Scope as Lifetime;
            type Scope is Request | Singleton;
            implement Scope { public fn private_rank(&self) -> Int { 0 } }";
        for (imports, expression) in [
            (direct, "Scope.Singleton.rank()"),
            (direct, "{ let s: Scope = Scope.Request; s.rank() }"),
            (direct, "core.provider.Scope.Singleton.rank()"),
            (renamed, "Lifetime.Singleton.rank()"),
            (renamed, "{ let s: Lifetime = Lifetime.Request; s.rank() }"),
        ] {
            let client = format!("{imports} fn read() -> Int {{ {expression} }}");
            let found = archive_errors(&mut archive_checker(&archive, eager), &client);
            assert!(found.is_empty(), "eager={eager}, {client}: {found:?}");
            let denied = client.replace(".rank()", ".private_rank()");
            let found = archive_errors(&mut archive_checker(&archive, eager), &denied);
            assert!(
                found.iter().any(|error| error.contains("private_rank")
                    && (error.contains("VisibilityError") || error.contains("MethodNotFound"))),
                "eager={eager}, {denied}: {found:?}"
            );
        }
    }
}

#[test]
fn archive_constructor_selection_preserves_payload_loan_rules() {
    let provider = "module core.provider; public type Choice<T> is Empty | Hold(T);";
    let archive = compile_provider(provider, "public fn probe()->Int {73}").unwrap();
    for eager in [false, true] {
        for source in [
            "mount core.provider.Choice; fn wrap(callback:fn()->Int)->Choice<fn()->Int> {let value=Choice.Hold(callback);value}",
            "mount core.provider.Choice; fn invoke(callback:fn()->Int)->Choice<fn()->Int>; fn forward(callback:fn()->Int)->Choice<fn()->Int> {let value=invoke(callback);value}",
            "mount core.provider.Choice; type Cell is {public pointer:&Int}; fn read(cell:&mut Cell, callback:fn()->Int)->&Int {let value=Choice.Hold(callback);cell.pointer}",
        ] {
            let found = archive_errors(&mut archive_checker(&archive, eager), source);
            assert!(found.is_empty(), "eager={eager}, {source}: {found:?}");
        }
        for (source, expected) in [
            ("mount core.provider.Choice; type Cell is {public pointer:&Int}; fn invoke(callback:fn()->Int)->Choice<fn()->Int>; fn invalid(cell:&mut Cell, callback:fn()->Int)->&Int {let value=invoke(callback);cell.pointer}", "cannot establish the lifetime"),
            ("mount core.provider.Choice; fn invoke(callback:fn()->Int)->Choice<fn()->Int>; fn invalid()->Choice<fn()->Int> {let local=73;let loan=&local;let read:fn()->Int=|| *loan;invoke(read)}", "DanglingReference"),
            ("mount core.provider.Choice; fn invalid()->Choice<&Int> {let local=73;let value=Choice.Hold(&local);value}", "DanglingReference"),
        ] {
            let found = archive_errors(&mut archive_checker(&archive, eager), source);
            assert!(found.iter().any(|e| e.contains(expected)), "eager={eager}, {source}: {found:?}");
        }
    }
}

// The archive registry carries data and genuine callbacks side by side.
// Read a scalar and a named unit without invoking either as a function.
const MOUNTED_VALUES: &str = r#"
    module core.provider;
    public const LIMIT: Int = 61;
    public type Marker is ();
    implement Marker { public fn extra(&self) -> Int { 12 } }
    public fn offset() -> Int { 73 }
"#;

#[test]
fn a_shifted_constructor_uses_the_consumer_type_table() {
    let archive = compile_provider(MOUNTED_VALUES, "").unwrap();
    let sibling = Parser::new(
        "module other; public type Marker is (Bool); public type Pad is (Int);",
    )
    .parse_module()
    .unwrap();
    let other = VbcCodegen::with_config(CodegenConfig::new("other"))
        .compile_module(&sibling)
        .unwrap();
    for selected in ["Marker", "Marker as Chosen"] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        codegen.initialize();
        codegen.import_archive_module_types(&other);
        let name = selected.split_whitespace().last().unwrap();
        let source = format!(
            "module app; mount core.provider.{{{selected}, LIMIT}};
             fn main() -> Int {{ let item = {name}; LIMIT + item.extra() }}"
        );
        execute_in(codegen, &archive, &source);
    }
}

#[test]
fn archived_data_reads_keep_their_declarations_and_callable_neighbors() {
    let archive = compile_provider(MOUNTED_VALUES, "").unwrap();
    execute(
        &archive,
        r#"
        module app;
        mount core.provider.{LIMIT, Marker};
        fn main() -> Int {
            let item = Marker;
            LIMIT + item.extra()
        }
    "#,
    );
    execute(
        &archive,
        r#"
        module app;
        mount core.provider.{Marker as Selected, LIMIT as size, offset};
        fn main() -> Int {
            let item = Selected;
            let callback: fn() -> Int = offset;
            if callback() != 73 { return -1; }
            size + item.extra()
        }
    "#,
    );
}

#[test]
fn damaged_archive_value_selections_cannot_use_an_ambient_alias() {
    use verum_vbc::{
        module::FunctionId,
        types::{TypeId, TypeRef},
    };

    let archive = compile_provider(MOUNTED_VALUES, "").unwrap();
    for (name, mutation, reason) in [
        (
            "Marker",
            "owner",
            "does not belong to `core.provider.Marker`",
        ),
        (
            "Marker",
            "signature",
            "invalid mounted value declaration for `core.provider.Marker`",
        ),
        (
            "LIMIT",
            "arity",
            "invalid mounted value declaration for `core.provider.LIMIT`",
        ),
        (
            "offset",
            "contract",
            "selected function value has no declaration-owned forward contract",
        ),
        (
            "offset",
            "missing",
            "no callable declaration for mount `core.provider.offset`",
        ),
    ] {
        let source =
            format!("module app; mount core.provider.{name}; fn main() {{ let value = {name}; }}");
        let app = Parser::new(&source).parse_module().unwrap();
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        ArchiveCtxCache::new(&archive)
            .apply_lazy_with_types(&mut codegen, &app, &[])
            .unwrap();
        codegen.collect_unit_declarations(&[&app]).unwrap();
        codegen.resolve_pending_imports();
        let key = format!("core.provider.{name}");
        let functions = &mut codegen.ctx_mut().functions;
        let selected = functions.get(&key).unwrap().clone();
        functions.insert(name.to_owned(), selected);
        if mutation == "missing" {
            functions.remove(&key).unwrap();
        } else {
            let damaged = functions.get_mut(&key).unwrap();
            match mutation {
                "owner" => damaged.return_type = Some(TypeRef::Concrete(TypeId::BOOL)),
                "signature" => damaged.callable_signature = None,
                "arity" => damaged.param_count = 1,
                "contract" => damaged.id = FunctionId(900_000),
                _ => unreachable!(),
            }
        }
        let error = codegen
            .compile_unit_items(&[&app], ItemFailurePolicy::Strict)
            .unwrap_err();
        assert!(
            error.to_string().contains(reason),
            "{name} {mutation}: {error}"
        );
    }
}
