//! Release signatures preserve declaration owners through renamed imports.
use verum_common::{List, Shared, Text};
use verum_compiler::archive_metadata::archive_to_core_metadata;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::CoreMetadata};
use verum_vbc::{
    archive::ArchiveBuilder,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
};

#[test]
fn anonymous_root_type_retains_its_scope_in_published_metadata() {
    let source = Parser::new("mount hidden.Token as Local; public type Carrier is { value: Type };")
        .parse_module().unwrap();
    let module = VbcCodegen::new().collect_declaration_interface(&[&source]).unwrap();
    let mut builder = ArchiveBuilder::new();
    builder.add_module(&module.name, &module, &[]).unwrap();
    let metadata = archive_to_core_metadata(&builder.finish()).unwrap();
    let metadata = verum_types::core_metadata::decode_metadata(
        &verum_types::core_metadata::encode_metadata(&metadata).unwrap(),
    ).unwrap();
    assert_eq!(metadata.declaration_type_bindings.get(&Text::new()).unwrap()
        .get(&Text::from("Local")), Some(&Some("hidden.Token".into())));
}

#[test]
fn generic_names_are_local_to_the_module_and_declaration() {
    let mut builder = ArchiveBuilder::new();
    for (owner, item) in [("core.left", "LeftItem"), ("core.right", "RightItem")] {
        // Independent producers allocate the same numeric slots for different names.
        let source = format!(
            "module {owner};
             public type {item}<T> is {{ value: T }};
             public type Pair<A, B = {item}<A>> is {{ first: A, second: B }};
             public fn keep<X, F: fn(X) -> {item}<X>>(callback: F) -> F {{ callback }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let module = VbcCodegen::with_config(CodegenConfig::new(owner))
            .compile_module(&ast)
            .unwrap();
        builder.add_module(owner, &module, &[]).unwrap();
    }
    let metadata = archive_to_core_metadata(&builder.finish()).unwrap();
    let bytes = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
    let metadata = verum_types::core_metadata::decode_metadata(&bytes).unwrap();
    for (owner, item) in [("core.left", "LeftItem"), ("core.right", "RightItem")] {
        let pair = metadata
            .types
            .get(&Text::from(format!("{owner}.Pair")))
            .unwrap();
        let params = &pair.generic_params;
        assert_eq!(
            params[1].default.as_ref().unwrap().as_str(),
            format!("{item}<A>")
        );
        let keep = metadata
            .functions
            .get(&Text::from(format!("{owner}.keep")))
            .unwrap();
        let callback = &keep.generic_params[1];
        assert_eq!(callback.pid, Some(1));
        assert_eq!(callback.type_bounds.len(), 1);
        assert_eq!(
            callback.type_bounds[0].as_str(),
            format!("fn(X) -> {item}<X>")
        );
    }
}

#[test]
fn nominal_universe_declarations_survive_archive_and_sidecar() {
    for declaration_only in [false, true] {
        let mut archive = ArchiveBuilder::new();
        for (owner, level) in [("core.alpha", 1), ("core.beta", 2)] {
            let ast = Parser::new(&format!("module {owner}; public type Token<A> is {{ public value: Type({level}), public extra: A }};"))
                .parse_module().unwrap();
            let mut producer = VbcCodegen::with_config(CodegenConfig::new(owner));
            let module = if declaration_only {
                producer.collect_declaration_interface(&[&ast]).unwrap()
            } else { producer.compile_module(&ast).unwrap() };
            archive.add_module(owner, &module, &[]).unwrap();
        }
        let mut bytes = List::new();
        verum_vbc::archive::write_archive(&archive.finish(), &mut bytes).unwrap();
        let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
        let metadata = archive_to_core_metadata(&archive).unwrap();
        let bytes = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let metadata = verum_types::core_metadata::decode_metadata(&bytes).unwrap();
        for eager in [false, true] {
            let result = errors(&metadata, "mount core.alpha.{Token as A}; mount core.beta.{Token as B}; fn a(x: A<Int>) -> Type(1) { x.value } fn b(x: B<Bool>) -> Type(2) { x.value } fn extra(x: A<Int>) -> Int { x.extra }", eager);
            assert!(result.is_empty(), "interface={declaration_only}, eager={eager}: {result:?}");
            let result = errors(&metadata, "mount core.beta.{Token}; fn bad(x: Token<Int>) -> Type(1) { x.value }", eager);
            assert!(!result.is_empty(), "archive permitted a downward universe cast");
        }
    }
}

#[test]
fn nominal_private_type_mounts_keep_their_owner_across_archive_and_sidecar() {
    for declaration_only in [false, true] {
        let mut dependencies = List::new();
        for (owner, level) in [("core.alpha", 1), ("core.beta", 2)] {
            let ast = Parser::new(&format!("module {owner}; public type Token is {{ public value: Type({level}) }};"))
                .parse_module().unwrap();
            dependencies.push(VbcCodegen::with_config(CodegenConfig::new(owner)).compile_module(&ast).unwrap());
        }
        let ast = Parser::new("module core.api; mount core.alpha.{Token as Renamed}; public type Carrier<A> is { public level: Type, public payload: Renamed, public extra: A };")
            .parse_module().unwrap();
        let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.api"));
        producer.import_bootstrap_nominal_dependencies(&[&ast], &dependencies.iter().collect::<List<_>>()).unwrap();
        let module = if declaration_only { producer.collect_declaration_interface(&[&ast]).unwrap() }
            else {
                producer.collect_unit_declarations(&[&ast]).unwrap();
                producer.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
                producer.finalize_module_from_state().unwrap()
            };
        let mut builder = ArchiveBuilder::new();
        for module in dependencies.iter().chain(std::iter::once(&module)) {
            builder.add_module(&module.name, module, &[]).unwrap();
        }
        let mut bytes = List::new();
        verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
        let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
        let metadata = archive_to_core_metadata(&archive).unwrap();
        let bytes = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let metadata = verum_types::core_metadata::decode_metadata(&bytes).unwrap();
        assert_eq!(metadata.declaration_type_bindings.get(&Text::from("core.api")).unwrap()
            .get(&Text::from("Renamed")), Some(&Some("core.alpha.Token".into())));
        for eager in [false, true] {
            let result = errors(&metadata, "fn read(x: core.api.Carrier<Int>) -> core.alpha.Token { x.payload }", eager);
            assert!(result.is_empty(), "interface={declaration_only}, eager={eager}: {result:?}");
            let result = errors(&metadata, "fn wrong(x: core.api.Carrier<Int>) -> core.beta.Token { x.payload }", eager);
            assert!(!result.is_empty(), "private mount changed nominal owner");
        }

        // A different dependency snapshot must still invalidate an admitted
        // declaration, even for the same otherwise-valid consumer body.
        let mut changed = archive_checker(&metadata, "consumer", true);
        changed.set_module_registry_direct(verum_modules::ModuleRegistry::new());
        let probe =
            Parser::new("fn read(x: core.api.Carrier<Int>) -> core.alpha.Token { x.payload }")
                .parse_module()
                .unwrap();
        let failures = check_module(&mut changed, &probe);
        assert!(
            failures
                .iter()
                .any(|e| e.contains("source dependencies changed while loading core.")),
            "changed registry, interface={declaration_only}: {failures:?}"
        );
    }
}

#[test]
fn actual_ntype_construction_and_projection_specialize_the_same_receiver() {
    let mut ast = Parser::new(include_str!("../../../core/math/hott.vr")).parse_module().unwrap();
    ast.items.retain(|item| matches!(&item.kind, verum_ast::ItemKind::Module(_))
        || matches!(&item.kind, verum_ast::ItemKind::Type(decl) if ["IsTrunc", "NType"].contains(&decl.name.name.as_str())));
    let module = VbcCodegen::with_config(CodegenConfig::new("core.math"))
        .collect_declaration_interface(&[&ast]).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let owner = module.types.iter().find(|descriptor|
        module.strings.get(descriptor.name).is_some_and(|name| name.ends_with("NType"))).unwrap();
    assert!(matches!(&owner.fields[1].declaration_type,
        Some(verum_vbc::TypeRef::Instantiated { args, .. })
        if matches!(args.first(), Some(verum_vbc::TypeRef::RecordFieldProjection { owner: id, ordinal: 0 }) if *id == owner.id)));
    let mut builder = ArchiveBuilder::new();
    builder.add_module("core.math", &module, &[]).unwrap();
    let metadata = archive_to_core_metadata(&builder.finish()).unwrap();
    for eager in [false, true] {
        for (body, accepted) in [
            ("fn carrier(x: &core.math.hott.NType<0>) -> Type { x.carrier }", true),
            ("fn copy(x: &core.math.hott.NType<0>) -> core.math.hott.NType<0> { core.math.hott.NType { carrier: x.carrier, truncation: x.truncation } }", true),
            ("fn mixed(x: &core.math.hott.NType<0>, y: &core.math.hott.NType<0>) -> core.math.hott.NType<0> { core.math.hott.NType { carrier: x.carrier, truncation: y.truncation } }", false),
            ("fn wrong_index(x: &core.math.hott.NType<1>) -> core.math.hott.NType<0> { core.math.hott.NType { carrier: x.carrier, truncation: x.truncation } }", false),
        ] {
            let mut checker = if eager { TypeChecker::new_with_core_eager(std::sync::Arc::new(metadata.clone())) }
                else { TypeChecker::new_with_core(std::sync::Arc::new(metadata.clone())) };
            checker.register_primitives();
            checker.set_current_module_path("core.math.hott");
            let usage = Parser::new(body).parse_module().unwrap();
            let mut failures = checker.prepare_module_declarations(&usage);
            for item in &usage.items { if let Err(error) = checker.check_item(item) { failures.push(error); } }
            failures.extend(checker.take_deferred_errors());
            let mut messages: Vec<_> = failures.iter().map(|e| e.to_string()).collect();
            messages.extend(checker.diagnostics().iter().filter(|d| d.is_error()).map(|d| format!("{d:?}")));
            if accepted {
                assert!(messages.is_empty(), "eager={eager}, {body}: {messages:?}");
            } else {
                assert!(messages.iter().any(|e| e.to_lowercase().contains("mismatch")), "eager={eager}, {body}: {messages:?}");
            }
        }
    }
}

fn metadata(declaration_only: bool, reverse: bool) -> CoreMetadata {
    let mut owners = List::new();
    for owner in ["core.alpha", "core.beta"] {
        let source = format!("module {owner}; public type Token is {{ value: Int }};");
        let ast = Parser::new(&source).parse_module().unwrap();
        owners.push(
            VbcCodegen::with_config(CodegenConfig::new(owner))
                .compile_module(&ast)
                .unwrap(),
        );
    }
    if reverse {
        owners.reverse();
    }
    let mut ast = Parser::new(
        r#"
        module core.api;
        mount core.alpha.{Token as Instant};
        mount core.beta.{Token as Other};
        public type Envelope<T> is { value: T };
        public fn boxed<T>(value: Envelope<(&Instant, &T)>) -> Envelope<(&Instant, &T)> { value }
        public fn echo(value: &Instant) -> &Instant { value }
        public fn nested<T>(value: (&Instant, &T)) -> (&Instant, &T) { value }
        public fn other(value: &Other) -> &Other { value }
        public fn checked_echo(value: &checked mut Instant) -> &checked mut Instant { value }
        public fn callable<F: fn(Int) -> Int>(value: F) -> F { value }
    "#,
    )
    .parse_module()
    .unwrap();
    // Publication requires the declaring body's evidence even when the
    // resulting interface omits executable code. Resolve the actual mounted
    // owners in a separate archive, never from core.api's own output.
    let mut dependencies = ArchiveBuilder::new();
    for owner in &owners {
        dependencies.add_module(&owner.name, owner, &[]).unwrap();
    }
    let inputs = archive_to_core_metadata(&dependencies.finish()).unwrap();
    let mut checker = archive_checker(&inputs, "core.api", false);
    let failures = check_module(&mut checker, &ast);
    assert!(
        failures.is_empty(),
        "provider, reverse={reverse}: {failures:?}"
    );
    checker.commit_resolved_call_targets(&mut ast);

    let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.api"));
    producer
        .import_bootstrap_nominal_dependencies_with_resolver(
            &[&ast],
            &owners.iter().collect::<List<_>>(),
            |name| Some(name.into()),
        )
        .unwrap();
    let module = if declaration_only {
        producer.collect_declaration_interface(&[&ast]).unwrap()
    } else {
        // The bootstrap compilation path retains imported declarations;
        // compile_module starts a new independent module and resets them.
        producer.collect_unit_declarations(&[&ast]).unwrap();
        producer
            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .unwrap();
        producer.finalize_module_from_state().unwrap()
    };
    let mut archive = ArchiveBuilder::new();
    for module in owners.iter().chain(std::iter::once(&module)) {
        archive.add_module(&module.name, module, &[]).unwrap();
    }
    // Exercise both archive serialization and the release metadata format.
    let mut bytes = List::new();
    verum_vbc::archive::write_archive(&archive.finish(), &mut bytes).unwrap();
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    let metadata = archive_to_core_metadata(&archive).expect("valid archive metadata");
    bincode::deserialize(&bincode::serialize(&metadata).unwrap()).unwrap()
}

fn archive_checker(metadata: &CoreMetadata, owner: &str, eager: bool) -> TypeChecker {
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in
        verum_types::module_projection::project_modules(metadata, None, |_| registry.allocate_id())
            .expect("declaration-owned exports")
    {
        registry.register(module);
    }
    // Source dependency observations must refer to the final registry in
    // both modes. Replacing it after eager admission invalidates the proof.
    let metadata = Shared::new(metadata.clone()).into_arc();
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_module_registry_direct(registry);
    if eager {
        checker.load_core_eager(metadata);
    } else {
        checker.set_core_metadata(metadata);
        checker.register_primitives();
    }
    checker.set_current_module_path(owner);
    checker
}

fn check_module(checker: &mut TypeChecker, ast: &verum_ast::Module) -> List<Text> {
    checker.register_stdlib_types_for_module(ast);
    let mut failures = List::new();
    let setup = checker.with_prepared_module(ast, |checker| {
        failures.extend(checker.check_prepared_module_bodies(ast));
    });
    failures.extend(setup);
    failures.extend(checker.take_deferred_errors());
    let mut errors: List<Text> = failures.iter().map(|e| format!("{e:?}").into()).collect();
    // Retain the original error variant for typed negative controls and
    // include direct diagnostics exactly once, in their emission order.
    errors.extend(
        checker
            .render_diagnostics(|e| {
                verum_diagnostics::DiagnosticBuilder::error()
                    .message(format!("{e:?}"))
                    .build()
            })
            .filter(|d| d.is_error())
            .map(|d| Text::from(d.message())),
    );
    errors
}

fn errors(metadata: &CoreMetadata, source: &str, eager: bool) -> List<Text> {
    let mut checker = archive_checker(metadata, "consumer", eager);
    check_module(&mut checker, &Parser::new(source).parse_module().unwrap())
}

#[test]
fn source_signatures_keep_owners_reference_tiers_and_generic_slots() {
    for declaration_only in [false, true] {
        for reverse in [false, true] {
            let metadata = metadata(declaration_only, reverse);
            for (name, expected) in [
                ("echo", "&core.alpha.Token"),
                ("other", "&core.beta.Token"),
                ("nested", "(&core.alpha.Token, &__generic_0)"),
                (
                    "boxed",
                    "core.api.Envelope<(&core.alpha.Token, &__generic_0)>",
                ),
                ("checked_echo", "&checked mut core.alpha.Token"),
            ] {
                let function = metadata
                    .functions
                    .get(&Text::from(format!("core.api.{name}")))
                    .unwrap();
                assert_eq!(
                    function.params[0].ty.as_str(),
                    expected,
                    "{name}, interface={declaration_only}"
                );
                assert_eq!(
                    function.return_type.as_str(),
                    expected,
                    "{name}, interface={declaration_only}"
                );
            }
            assert_eq!(
                metadata
                    .functions
                    .get(&Text::from("core.api.callable"))
                    .unwrap()
                    .params[0]
                    .declared_ty
                    .as_str(),
                "F"
            );
        }
    }
}

#[test]
fn release_consumers_accept_only_the_declared_owner_and_callable_bound() {
    for declaration_only in [false, true] {
        for reverse in [false, true] {
            let metadata = metadata(declaration_only, reverse);
            for eager in [false, true] {
                for source in [
                    "fn probe(value: &core.alpha.Token) { let result: &core.alpha.Token = core.api.echo(value); }",
                    "fn probe(value: &core.beta.Token) { let result: &core.beta.Token = core.api.other(value); }",
                    "fn probe(value: (&core.alpha.Token, &Bool)) { let result: (&core.alpha.Token, &Bool) = core.api.nested(value); }",
                    "fn probe(value: core.api.Envelope<(&core.alpha.Token, &Bool)>) { let result: core.api.Envelope<(&core.alpha.Token, &Bool)> = core.api.boxed(value); }",
                    "fn probe(value: fn(Int) -> Int) -> fn(Int) -> Int { core.api.callable(value) }",
                ] {
                    assert!(
                        errors(&metadata, source, eager).is_empty(),
                        "{source}: {:?}",
                        errors(&metadata, source, eager)
                    );
                }
                for source in [
                    "fn probe(value: &core.beta.Token) { let result: &core.alpha.Token = core.api.echo(value); }",
                    "fn probe(value: &core.alpha.Token) { let result: &core.beta.Token = core.api.echo(value); }",
                    "fn probe(value: (&core.beta.Token, &Bool)) { let result: (&core.alpha.Token, &Bool) = core.api.nested(value); }",
                    "fn probe(value: core.api.Envelope<(&core.beta.Token, &Bool)>) { let result: core.api.Envelope<(&core.alpha.Token, &Bool)> = core.api.boxed(value); }",
                    "fn probe(value: fn(Bool) -> Bool) -> fn(Bool) -> Bool { core.api.callable(value) }",
                ] {
                    let errors = errors(&metadata, source, eager);
                    assert!(
                        !errors.is_empty() && errors.iter().all(|e| e.contains("Mismatch")),
                        "{source}: expected type mismatches, got {errors:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn actual_stdlib_datetime_signature_retains_the_imported_declaration() {
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive()
        .expect("release stdlib archive required");
    let metadata = archive_to_core_metadata(archive).expect("valid archive metadata");
    let function = metadata
        .functions
        .get(&Text::from(
            "core.database.sqlite.native.datetime.iso.render",
        ))
        .expect("public datetime renderer");
    assert_eq!(
        function.params[0].ty.as_str(),
        "&core.database.sqlite.native.datetime.instant.DatetimeInstant"
    );
    assert_eq!(function.return_type.as_str(), "Text");
}

#[test]
fn actual_stdlib_nominal_universes_reach_the_compiler_pipeline() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, OutputFormat, Session, VerifyMode};
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().expect("fresh stdlib");
    let metadata = archive_to_core_metadata(archive).unwrap();
    let descriptor = metadata.types.get(&Text::from("core.math.hott.NType")).expect("declared NType");
    let declaration = descriptor.source_declaration.as_ref().expect("fresh nominal declaration carrier");
    // The standalone Parser assigns file zero. Replay the source in its
    // recorded file scope so every span and dependent field must agree.
    let source = verum_fast_parser::FastParser::new()
        .parse_module_str(include_str!("../../../core/math/hott.vr"), declaration.span.file_id)
        .unwrap();
    let original = source.items.iter().find_map(|item| match &item.kind {
        verum_ast::ItemKind::Type(decl) if decl.name.name.as_str() == "NType" => Some(decl),
        _ => None,
    }).unwrap();
    assert_eq!(declaration, original, "retain the entire source declaration, including dependent fields");
    let directory = tempfile::tempdir().unwrap();
    let input = directory.path().join("nominal.vr");
    std::fs::write(&input, "mount core.math.hott.{NType}; fn keep(x: &NType<0>) -> &NType<0> { x } fn main() {} ").unwrap();
    let mut session = Session::new(CompilerOptions {
        input, verify_mode: VerifyMode::Runtime, output_format: OutputFormat::Human,
        check_only: true, ..Default::default()
    });
    let result = CompilationPipeline::new(&mut session).run_check_only();
    assert!(result.is_ok(), "{result:?}\n{}", session.format_diagnostics());
}

#[test]
fn actual_stdlib_ntype_refuses_index_substitution_and_private_field_access() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, OutputFormat, Session, VerifyMode};
    let directory = tempfile::tempdir().unwrap();
    let input = directory.path().join("dependent.vr");
    for (body, expected) in [
        ("fn read(x: &NType<0>) -> Type { x.carrier }", &["E202", "carrier"][..]),
        ("fn change(x: &NType<0>) -> &NType<1> { x }", &["mismatch"][..]),
    ] {
        std::fs::write(&input, format!("mount core.math.hott.{{NType}}; {body} fn main() {{}}")).unwrap();
        let mut session = Session::new(CompilerOptions {
            input: input.clone(), verify_mode: VerifyMode::Runtime, output_format: OutputFormat::Human,
            check_only: true, ..Default::default()
        });
        let result = CompilationPipeline::new(&mut session).run_check_only();
        assert!(result.is_err(), "accepted invalid stdlib consumer: {body}");
        let diagnostics = session.format_diagnostics();
        assert!(expected.iter().all(|word| diagnostics.contains(word)) && !diagnostics.contains("E101"),
            "wrong refusal for {body}: {result:?}\n{diagnostics}");
    }
}

#[test]
fn archived_protocol_object_safety_uses_declared_receivers_and_binders() {
    let declarations = Parser::new("module core.api;
        public type Reader is protocol { fn read(&self) -> Int; };
        public type Writer is protocol { fn write(&mut self, value: Int); };
        public type Static is protocol { fn read(value: &Int) -> Int; };
        public type Consuming is protocol { fn read(self, value: &Int) -> Int; };
        public type Generic is protocol { fn read<T>(&self) -> Int; };
        public type Factory is protocol { fn make(&self) -> Self; };")
        .parse_module().unwrap();
    for declaration_only in [false, true] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.api"));
        let module = if declaration_only {
            producer.collect_declaration_interface(&[&declarations]).unwrap()
        } else {
            producer.compile_module(&declarations).unwrap()
        };
        let mut erased = module.clone();
        for ty in &mut erased.types {
            for slot in &mut ty.variants {
                slot.method_dispatch = None;
            }
        }
        let mut incomplete = ArchiveBuilder::new();
        incomplete.add_module("core.api", &erased, &[]).unwrap();
        assert!(archive_to_core_metadata(&incomplete.finish()).unwrap_err()
            .contains("lacks a protocol method declaration"));

        let mut builder = ArchiveBuilder::new();
        builder.add_module("core.api", &module, &[]).unwrap();
        let homonym = Parser::new("module core.beta;
            public type Reader is protocol { fn read(value: &Int) -> Int; };")
            .parse_module().unwrap();
        let other = VbcCodegen::with_config(CodegenConfig::new("core.beta"))
            .compile_module(&homonym).unwrap();
        builder.add_module("core.beta", &other, &[]).unwrap();
        let mut bytes = List::new();
        verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
        let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
        let metadata = archive_to_core_metadata(&archive).unwrap();
        let bytes = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let metadata = verum_types::core_metadata::decode_metadata(&bytes).unwrap();
        for eager in [false, true] {
            let collision = errors(&metadata, "mount core.api.{Reader as Safe};
                mount core.beta.{Reader as StaticReader};
                fn good(x: &dyn Safe) {} fn bad(x: &dyn StaticReader) {}", eager);
            assert_eq!(collision.len(), 1, "eager={eager}: {collision:?}");
            assert!(collision[0].contains("self parameter"), "{collision:?}");
            for (protocol, expected) in [("Reader", None), ("Writer", None),
                ("Static", Some("self parameter")), ("Consuming", Some("by value")),
                ("Generic", Some("generic")), ("Factory", Some("returns self"))] {
                let source = format!("mount core.api.{{{protocol} as Bound}}; fn accept(x: &dyn Bound) {{}}");
                let result = errors(&metadata, &source, eager);
                let messages = format!("{result:?}").to_lowercase();
                if let Some(expected) = expected {
                    assert!(messages.contains(expected), "{protocol}, eager={eager}: {result:?}");
                } else {
                    assert!(result.is_empty(), "{protocol}, eager={eager}: {result:?}");
                }
            }
        }
    }
}

#[test]
fn nested_dyn_arguments_keep_the_function_declaration_owner() {
    let mut builder = ArchiveBuilder::new();
    let mut memory = Parser::new(include_str!("../../../core/base/memory.vr")).parse_module().unwrap();
    memory.items.retain(|item| matches!(&item.kind, verum_ast::ItemKind::Module(_))
        || matches!(&item.kind, verum_ast::ItemKind::Type(decl) if ["Shared", "SharedInner"].contains(&decl.name.name.as_str())));
    let shared = VbcCodegen::with_config(CodegenConfig::new("core.base.memory"))
        .collect_declaration_interface(&[&memory]).unwrap();
    builder.add_module("core.base.memory", &shared, &[]).unwrap();
    let mut libraries = Vec::new();
    for owner in ["core.alpha", "core.beta"] {
        let source = format!("module {owner}; mount core.base.memory.Shared;
            public type Store is protocol {{ fn load(&self) -> Int; }};
            public fn consume(store: &Shared<dyn Store>) {{}}");
        let ast = Parser::new(&source).parse_module().unwrap();
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(owner));
        producer.import_bootstrap_nominal_dependencies(&[&ast], &[&shared]).unwrap();
        let module = producer.collect_declaration_interface(&[&ast]).unwrap();
        builder.add_module(owner, &module, &[]).unwrap();
        libraries.push(module);
    }
    let mounted = Parser::new("module core.api; mount core.beta.{Store as Backend}; mount core.base.memory.Shared;
        public fn read_backend(store: &Shared<dyn Backend>) {}").parse_module().unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.api"));
    producer.import_bootstrap_nominal_dependencies(&[&mounted], &libraries.iter().collect::<List<_>>()).unwrap();
    let module = producer.collect_declaration_interface(&[&mounted]).unwrap();
    builder.add_module("core.api", &module, &[]).unwrap();
    let metadata = archive_to_core_metadata(&builder.finish()).unwrap();
    let sidecar = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
    let decoded = verum_types::core_metadata::decode_metadata(&sidecar).unwrap();
    for eager in [false, true] {
        let imports = "mount core.base.memory.Shared; mount core.api.{read_backend}; mount core.alpha.{Store as A, consume as take_a};
            mount core.beta.{Store as B, consume as take_b};";
        let accepted = errors(&decoded, &format!("{imports}
            fn accepted(a: &Shared<dyn A>, b: &Shared<dyn B>) {{ take_a(a); take_b(b); read_backend(b); }}"), eager);
        assert!(accepted.is_empty(), "eager={eager}: {accepted:?}");
        let rejected = errors(&decoded, &format!("{imports}
            fn rejected(a: &Shared<dyn A>) {{ take_b(a); }}"), eager);
        assert!(rejected.iter().any(|error| error.contains("Mismatch")
            && error.contains("core.alpha.Store") && error.contains("core.beta.Store")),
            "eager={eager}: {rejected:?}");
    }
}

#[test]
fn an_archived_value_receiver_copies_scalars_without_authorizing_writes() {
    let ast = Parser::new(
        r#"
        module core.alpha;
        public type Parcel is { public count: Int };
        public type affine Ticket is { public count: Int };
        implement Ticket {
            public fn consume(self) -> Int { self.count }
        }
        implement Int {
            public fn snapshot(self) -> Int { self }
            public fn exclusive(&mut self) -> Int { *self }
        }
        implement Parcel {
            public fn consume(self) -> Int { self.count }
        }
    "#,
    )
    .parse_module()
    .unwrap();
    for declaration_only in [false, true] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.alpha"));
        let module = if declaration_only {
            producer.collect_declaration_interface(&[&ast]).unwrap()
        } else {
            producer.collect_unit_declarations(&[&ast]).unwrap();
            producer
                .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .unwrap();
            producer.finalize_module().unwrap()
        };
        let mut builder = ArchiveBuilder::new();
        builder.add_module(&module.name, &module, &[]).unwrap();
        let mut bytes = List::new();
        verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
        let archive =
            verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
        let metadata = archive_to_core_metadata(&archive).unwrap();
        let wire = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let metadata = verum_types::core_metadata::decode_metadata(&wire).unwrap();
        for (owner, discipline) in [
            ("core.alpha.Parcel", verum_common::ResourceDiscipline::Unrestricted),
            ("core.alpha.Ticket", verum_common::ResourceDiscipline::Affine),
        ] {
            let ty = metadata.types.get(&Text::from(owner)).expect("archived owner");
            assert_eq!(ty.resource_discipline, discipline, "{owner}");
        }
        for (name, spelling) in [("snapshot", "Self"), ("exclusive", "&mut Self")] {
            assert!(
                metadata
                    .functions
                    .values()
                    .any(|f| f.name.as_str().rsplit('.').next() == Some(name)
                        && f.params
                            .first()
                            .is_some_and(|p| p.name == "self" && p.declared_ty == spelling)),
                "missing {name}: {spelling}"
            );
        }
        for eager in [false, true] {
            let test = |source: &str| {
                errors(
                    &metadata,
                    &format!("mount core.alpha.{{Parcel, Ticket}}; {source}"),
                    eager,
                )
            };
            let read = test("fn probe(value: &Parcel) -> Int { value.count.snapshot() }");
            assert!(
                read.is_empty(),
                "interface={declaration_only} eager={eager}: {read:?}"
            );
            // A by-value call reads an unrestricted place by copy. Reusing
            // the same receiver must leave its count available to the caller.
            for source in [
                "fn probe(value: &Parcel) -> Int { value.consume() + value.consume() + value.count }",
                "fn probe(value: Ticket) -> Int { value.consume() }",
            ] {
                let result = test(source);
                assert!(result.is_empty(), "{source}, eager={eager}: {result:?}");
            }
            let moved = test("fn probe(value: &Ticket) -> Int { value.consume() }");
            assert!(
                moved.iter().any(
                    |error| error.contains("E310") && error.contains("out of borrowed storage")
                ),
                "borrowed affine receiver, eager={eager}: {moved:?}"
            );
            let write = test("fn probe(value: &Parcel) -> Int { value.count.exclusive() }");
            assert!(
                write
                    .iter()
                    .any(|error| error.contains("SharedReferenceWrite")
                        || error.contains("shared reference")),
                "exclusive receiver, eager={eager}: {write:?}"
            );
        }
        // The checked source declaration is authoritative. Losing only
        // the fallback spelling must not change the selected receiver.
        let mut erased = metadata;
        let read =
            "mount core.alpha.Parcel; fn probe(value: &Parcel) -> Int { value.count.snapshot() }";
        for function in erased.functions.values_mut().filter(|f| {
            f.name.as_str().rsplit('.').next() == Some("snapshot")
        }) {
            assert!(function.source_signature.is_some());
            function.params[0].declared_ty = Text::new();
        }
        for eager in [false, true] {
            let accepted = errors(&erased, read, eager);
            assert!(
                accepted.is_empty(),
                "source receiver, eager={eager}: {accepted:?}"
            );
        }
        // A source signature without its implementation header must be
        // refused before publication, independently of the fallback ABI.
        assert!(
            erased
                .inherent_implementations
                .remove(&Text::from("Int"))
                .is_some()
        );
        let error = verum_types::core_metadata::encode_metadata(&erased).unwrap_err();
        assert!(
            error.contains("source method Int.")
                && error.contains("lacks its declaration-owned implementation header"),
            "detached signature: {error}"
        );
        // If only lowered slots are available there is no source
        // declaration to authorize a read. The conservative rule applies.
        for function in erased.functions.values_mut().filter(|f| {
            matches!(
                f.name.as_str().rsplit('.').next(),
                Some("snapshot" | "exclusive")
            )
        }) {
            function.source_signature = None;
        }
        for eager in [false, true] {
            let denied = errors(&erased, read, eager);
            assert!(
                denied
                    .iter()
                    .any(|error| error.contains("SharedReferenceWrite")
                        || error.contains("shared reference")),
                "erased receiver, eager={eager}: {denied:?}"
            );
        }
    }
}

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/support/selected_stdlib.rs"]
mod selected_stdlib;

#[test]
fn actual_integer_formatting_copies_a_shared_record_field() {
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    use verum_vbc::{Value, interpreter::Interpreter};

    // Complete source closure of this method. Unlike Int.from_str_radix,
    // Int.to_text requires only the imported int_to_text intrinsic. Retain
    // the physical mount and both original declarations, including the body.
    let mut units = [
        selected_stdlib::source_unit("intrinsics/runtime/text.vr", "int_to_text", 0),
        selected_stdlib::source_unit("base/primitives.vr", "Int.to_text mount:int_to_text", 1),
    ];
    let owners = ["core.intrinsics.runtime.text", "core.base.primitives"];
    let mut registry = ModuleRegistry::new();
    for (unit, owner) in units.iter().zip(owners) {
        let header = unit.file_header_index().expect("physical source owner");
        assert!(matches!(&unit.items[header].kind,
            verum_ast::ItemKind::Module(decl) if decl.name.as_str() == owner));
        let id = registry.allocate_id();
        let path = ModulePath::from_str(owner);
        let mut info = ModuleInfo::new(id, path.clone(), unit.clone(), unit.file_id, Text::new());
        info.exports = extract_exports_from_module(unit, id, &path).unwrap();
        registry.register(info);
    }
    for (unit, owner) in units.iter_mut().zip(owners) {
        let mut checker = TypeChecker::with_minimal_context();
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_cog("core");
        checker.set_current_module_path(owner);
        checker.register_primitives();
        let failures = check_module(&mut checker, unit);
        assert!(failures.is_empty(), "{owner}: {failures:?}");
        checker.commit_resolved_call_targets(unit);
    }
    let sources = [&units[0], &units[1]];
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    generator.initialize();
    generator.collect_unit_declarations(&sources).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_unit_items(&sources, ItemFailurePolicy::Strict)
        .unwrap();
    let base = generator.finalize_module().unwrap();

    let parcel =
        Parser::new("module core.alpha; public type Stamp is { public published_at: Int };")
            .parse_module()
            .unwrap();
    let stamp = VbcCodegen::with_config(CodegenConfig::new("core.alpha"))
        .collect_declaration_interface(&[&parcel])
        .unwrap();
    let mut builder = ArchiveBuilder::new();
    builder.add_module("core.base", &base, &[]).unwrap();
    builder.add_module("core.alpha", &stamp, &[]).unwrap();
    let archive = builder.finish();
    let metadata = archive_to_core_metadata(&archive).unwrap();
    let method = metadata
        .functions
        .get(&Text::from("Int.to_text"))
        .expect("published method");
    assert_eq!(method.params[0].declared_ty.as_str(), "Self");

    // Exercise the actual archived body independently of method lookup in
    // the consumer. Include both inline and allocated Text results.
    let base = archive.load_module("core.base").unwrap();
    let entry = base
        .functions
        .iter()
        .find(|f| {
            f.source_signature
                .as_ref()
                .is_some_and(|s| s.name.as_str() == "to_text")
        })
        .expect("declaring method");
    assert!(entry.bytecode_length > 0);
    let id = entry.id;
    let mut vm = Interpreter::try_new_validated(base.into()).unwrap();
    vm.run_global_ctors().unwrap();
    for n in [-42, 123456789] {
        let value = vm
            .execute_function_with_args(id, &[Value::from_i64(n)])
            .unwrap();
        assert_eq!(vm.read_text(value), Some(n.to_string()));
    }
    for eager in [false, true] {
        let result = errors(
            &metadata,
            "mount core.alpha.Stamp; fn format_stamp(record: &Stamp) -> Text { record.published_at.to_text() }",
            eager,
        );
        assert!(result.is_empty(), "eager={eager}: {result:?}");
    }
}

fn namespace_archive_declarations() -> verum_vbc::VbcModule {
    let namespaces = Parser::new(
        "module core.parent; public module core; public module api; public module decoy;",
    )
    .parse_module()
    .unwrap();
    let payload =
        Parser::new("module core.parent.core; public type Envelope<T> is { public value: T };")
            .parse_module()
            .unwrap();
    let decoy =
        Parser::new("module core.parent.decoy; public type Envelope<T> is { public value: T };")
            .parse_module()
            .unwrap();
    let api = Parser::new("module core.parent.api; mount super.core as selected; public type Carrier<T> is { public cell: selected.Envelope<T>, public witness: Type };")
        .parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("core.parent"))
        .collect_declaration_interface(&[&namespaces, &payload, &decoy, &api])
        .unwrap();
    assert!(module.bytecode.is_empty());
    verum_vbc::deserialize::deserialize_module(&verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap()
}


#[test]
fn archive_and_sidecar_replay_the_generic_record_in_its_selected_namespace() {
    // Only decoded archive data reaches the metadata loader and fresh checkers.
    let module = namespace_archive_declarations();
    let mut builder = ArchiveBuilder::new();
    builder.add_module("core.parent", &module, &[]).unwrap();
    let mut bytes = List::new();
    verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap();
    let metadata = verum_types::core_metadata::decode_metadata(
        &verum_types::core_metadata::encode_metadata(&metadata).unwrap()).unwrap();
    assert_eq!(
        metadata
            .declaration_type_bindings
            .get(&Text::from("core.parent.api"))
            .unwrap()
            .get(&Text::from("selected"))
            .unwrap()
            .as_deref(),
        Some("core.parent.core")
    );
    let source = "fn inspect<T>(x: core.parent.api.Carrier<T>) -> core.parent.core.Envelope<T> { x.cell } fn value(x: core.parent.api.Carrier<Int>) -> Int { x.cell.value }";
    for eager in [false, true] {
        let good = errors(&metadata, source, eager);
        assert!(good.is_empty(), "eager={eager}: {good:?}");
        let wrong = errors(
            &metadata,
            "fn wrong(x: core.parent.api.Carrier<Int>) -> core.parent.decoy.Envelope<Int> { x.cell }",
            eager,
        );
        assert!(
            wrong
                .iter()
                .any(|message| message.to_lowercase().contains("mismatch")),
            "eager={eager}: {wrong:?}"
        );
        let mut missing = metadata.clone();
        missing
            .declaration_type_bindings
            .get_mut(&Text::from("core.parent.api"))
            .unwrap()
            .remove(&Text::from("selected"));
        let refused = errors(&missing, source, eager);
        assert!(
            refused.iter().any(|message| message.contains("selected")),
            "missing binding, eager={eager}: {refused:?}"
        );
    }
}

#[test]
fn fresh_vbc_consumer_executes_the_same_imported_generic_record() {
    let archive = namespace_archive_declarations();
    let consumer = Parser::new(
        r#"
        module core.parent.consumer;
        mount core.parent.api.Carrier;
        mount core.parent.core.Envelope as Expected;
        type Envelope<T> is { wrong: T };
        fn inspect<T>(value: &Carrier<T>) -> T { value.cell.value }
        fn main() -> Int {
            let carrier: Carrier<Int> = Carrier { cell: Expected { value: 41 }, witness: Int };
            inspect<Int>(&carrier)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut importer = VbcCodegen::with_config(CodegenConfig::new("core.parent.consumer"));
    importer.import_archive_module_types(&archive);
    importer.collect_unit_declarations(&[&consumer]).unwrap();
    importer.resolve_pending_imports();
    importer
        .compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .unwrap();
    importer
        .compile_unit_items(&[&consumer], ItemFailurePolicy::Strict)
        .unwrap();
    let module = importer.finalize_module_from_state().unwrap();
    let replay = verum_vbc::deserialize::deserialize_module(&verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for module in [module, replay] {
        let entry = module
            .find_function_by_name("core.parent.consumer.main")
            .unwrap();
        assert_eq!(
            verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
                .execute_function(entry)
                .unwrap()
                .try_as_i64(),
            Some(41)
        );
    }
}
