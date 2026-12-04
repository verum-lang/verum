use super::*;

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Job is Idle | Run(fn() -> Int);
    public type Produce is protocol { fn command(&self) -> Job; };
    public type Owned is { public n: Int };
    public type External is { public n: &Int };
    public type Inline is { public n: Int };
    public type Named is { public n: Int };
    fn selected() -> Int { 73 }
    implement Produce for Owned {
        fn command(&self) -> Job { let n = self.n; Job.Run(move || n) }
    }
    implement Produce for External {
        fn command(&self) -> Job { let n = self.n; Job.Run(move || *n) }
    }
    implement Produce for Inline {
        fn command(&self) -> Job { let n = &self.n; Job.Run(move || *n) }
    }
    implement Produce for Named {
        fn command(&self) -> Job { Job.Run(selected) }
    }
"#;

const PREFIX: &str = "module archive.client; mount archive.equalities.{Job, Produce, Owned, External, Inline, Named};";
const CALLER: &str = r#"
    fn keep_owned(n: Int) -> Job { let model = Owned { n }; model.command() }
    fn keep_external(n: &Int) -> Job { let model = External { n }; model.command() }
    fn execute(job: Job) -> Int { match job { Job.Run(work) => work(), Job.Idle => 0 } }
    fn from_function() -> Job { let model = Named { n: 0 }; model.command() }
    fn main() -> Int {
        if execute(from_function()) != 73 { return -1; }
        let n = 32;
        execute(keep_owned(41)) + execute(keep_external(&n))
    }
"#;

#[test]
fn a_shared_methods_checked_result_survives_an_independent_import() {
    use verum_ast::source_signature::{
        checked_shared_receiver_origin, set_checked_shared_receiver_origin,
        validate_source_signature,
    };
    let mut previous = verum_vbc::serialize::serialize_module(&produce(PROVIDER, true)).unwrap();
    let previous_minor = verum_vbc::format::SHARED_RECEIVER_ORIGIN_VERSION - 1;
    previous[6..8].copy_from_slice(&previous_minor.to_le_bytes());
    let legacy =
        publish(&verum_vbc::deserialize::deserialize_module_validated(&previous).unwrap()).unwrap();
    let old_caller =
        format!("{PREFIX} fn keep() -> Job {{ let model=Owned {{ n: 73 }}; model.command() }}");
    for eager in [false, true] {
        assert!(
            consumer_errors(&legacy, &old_caller, eager)
                .iter()
                .any(|e| e.starts_with("E312"))
        );
    }
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path(OWNER);
    checker.register_primitives();
    let mut failed = List::new();
    let prepared = checker.with_prepared_module(&ast, |checker| {
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                failed.push(error);
            }
        }
    });
    failed.extend(prepared);
    failed.extend(checker.take_deferred_errors());
    assert!(
        failed.is_empty()
            && checker.diagnostic_sources().is_empty()
            && checker.diagnostics().iter().all(|d| !d.is_error()),
        "{failed:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let mut methods = 0;
    for item in &ast.items {
        let verum_ast::ItemKind::Impl(block) = &item.kind else {
            continue;
        };
        let verum_ast::decl::ImplKind::Protocol { for_type, .. } = &block.kind else {
            continue;
        };
        let verum_ast::TypeKind::Path(path) = &for_type.kind else {
            panic!("expected a nominal model")
        };
        let model = path.as_ident().unwrap().as_str();
        let verum_ast::decl::ImplItemKind::Function(function) = &block.items[0].kind else {
            unreachable!()
        };
        let origin = checked_shared_receiver_origin(function).expect("checked concrete receiver");
        assert_eq!(origin.borrows_receiver, model == "Inline");
        assert_eq!(origin.shared_fields.len(), usize::from(model == "External"));
        if model == "External" {
            assert_eq!(origin.shared_fields[0].as_str(), "n");
            let mut malformed =
                verum_ast::source_signature::capture_source_signature(function, true).unwrap();
            for names in [
                List::from_iter(["n".into(), "n".into()]),
                List::from_single("left.right".into()),
                (0..4097).map(|i| Text::from(format!("f{i:05}"))).collect(),
            ] {
                let mut invalid = origin.clone();
                invalid.shared_fields = names;
                set_checked_shared_receiver_origin(&mut malformed, invalid);
                assert!(validate_source_signature(&malformed, true).is_err());
            }
        }
        methods += 1;
    }
    assert_eq!(methods, 4);
    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let image = if interface {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }
        .unwrap();
        let wire = verum_vbc::serialize::serialize_module(&image).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&decoded).unwrap();
        for mut bytes in [
            wire,
            verum_vbc::serialize::serialize_archive_member(&image).unwrap(),
        ] {
            let previous = verum_vbc::format::SHARED_RECEIVER_ORIGIN_VERSION - 1;
            bytes[6..8].copy_from_slice(&previous.to_le_bytes());
            let error = verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err();
            assert!(error.to_string().contains("2.115"), "{error}");
        }
        for eager in [false, true] {
            for (name, client, expected) in [
                ("call", CALLER, None),
                (
                    "named",
                    "fn keep() -> Job { let model = Named { n: 1 }; model.command() }",
                    None,
                ),
                (
                    "live",
                    "fn keep(model: &Inline) -> Job { model.command() }",
                    None,
                ),
                (
                    "local owner",
                    "fn escape() -> Job { let model = Inline { n: 41 }; model.command() }",
                    Some("E312"),
                ),
                (
                    "local referent",
                    "fn escape() -> Job { let n=41; let model=External { n:&n }; model.command() }",
                    Some("E312"),
                ),
                (
                    "write",
                    "fn conflict() -> Int { let mut model=Inline {n:4}; let saved=model.command(); model.n=7; match saved { Job.Run(work) => work(), Job.Idle => 0 } }",
                    Some("E310"),
                ),
            ] {
                let failures = consumer_errors(&metadata, &format!("{PREFIX} {client}"), eager);
                match expected {
                    None => assert!(
                        failures.is_empty(),
                        "{name} interface={interface} eager={eager}: {failures:?}"
                    ),
                    Some(code) => assert!(
                        failures.iter().any(|e| e.starts_with(code)),
                        "{name} interface={interface} eager={eager}: {failures:?}"
                    ),
                }
            }
        }
        if !interface {
            execute_import(&metadata, &decoded, &generator);
        }
    }
}

fn execute_import(metadata: &CoreMetadata, decoded: &VbcModule, generator: &VbcCodegen) {
    let source = format!("{PREFIX} {CALLER}");
    let mut consumer = parse(&source);
    let mut checker = TypeChecker::new_with_core(Shared::new(metadata.clone()).into_arc());
    checker.register_primitives();
    let mut registry = verum_modules::ModuleRegistry::new();
    registry.register(verum_modules::ModuleInfo::new(
        verum_modules::ModuleId::new(0),
        verum_modules::ModulePath::from_str(OWNER),
        parse(""),
        verum_ast::FileId::new(0),
        Text::new(),
    ));
    checker.set_module_registry_direct(registry);
    checker.set_current_module_path("archive.client");
    checker.register_stdlib_types_for_module(&consumer);
    let failed = errors(&mut checker, &source);
    assert!(
        failed.is_empty() && checker.diagnostics().iter().all(|d| !d.is_error()),
        "{failed:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut consumer);
    let mut output = VbcCodegen::with_config(CodegenConfig::new("archive.client"));
    output.import_functions(&generator.export_functions());
    output
        .import_bootstrap_nominal_dependencies(&[&consumer], &[decoded])
        .unwrap();
    output.import_archive_module_types(decoded);
    let relocation = decoded.functions.iter().map(|f| (f.id.0, f.id)).collect();
    output.merge_archive_function_bodies(decoded, &relocation);
    output.collect_unit_declarations(&[&consumer]).unwrap();
    output
        .compile_unit_items(&[&consumer], verum_vbc::codegen::ItemFailurePolicy::Strict)
        .unwrap();
    let linked = output.finalize_module_from_state().unwrap();
    let program = verum_vbc::serialize::serialize_module(&linked).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(&program).unwrap();
    for image in [linked, restored] {
        let entry = image.find_function_by_name("archive.client.main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
