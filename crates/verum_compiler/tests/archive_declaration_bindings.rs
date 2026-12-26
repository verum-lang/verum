//! Archived declaration ASTs replay their selected lexical type environment.
use verum_common::{List, Shared, Text};
use verum_compiler::archive_metadata::archive_to_core_metadata;
use verum_fast_parser::Parser;
use verum_types::{core_metadata::CoreMetadata, TypeChecker};
use verum_vbc::{
    archive::ArchiveBuilder,
    codegen::{CodegenConfig, VbcCodegen},
};

fn metadata(generic: bool, imported: &str) -> CoreMetadata {
    metadata_with_alias(generic, imported, false)
}

fn metadata_with_alias(generic: bool, imported: &str, alias: bool) -> CoreMetadata {
    let root = Parser::new("module core; public module provider; public module decoy; public module prelude { public mount core.provider.Carrier; }").parse_module().unwrap();
    let args = if generic { "<T>" } else { "" };
    let value = if generic { "T" } else { "Int" };
    let provider_source = if alias {
        assert!(generic);
        "module core.provider; public type Cell<T> is { public value: T }; public type Carrier<T> is Cell<(&T, T)>;".to_owned()
    } else {
        format!("module core.provider; public type Carrier{args} is {{ public value: {value} }};")
    };
    let provider = Parser::new(&provider_source).parse_module().unwrap();
    let decoy = Parser::new(&format!(
        "module core.decoy; public type Carrier{args} is {{ public value: {value} }};"
    ))
    .parse_module()
    .unwrap();
    let consumer = Parser::new(&format!("module core.consumer; {imported} public type Holder{args} is {{ public value: Carrier{args}, public witness: Type }};")).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("core"))
        .collect_owned_declaration_interface(&[
            ("core", &root),
            ("core", &provider),
            ("core", &decoy),
            ("core", &consumer),
        ])
        .unwrap();
    round_trip_metadata(&module)
}

fn round_trip_metadata(module: &verum_vbc::VbcModule) -> CoreMetadata {
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(module).unwrap(),
    )
    .unwrap();
    let mut builder = ArchiveBuilder::new();
    builder.add_module("core", &module, &[]).unwrap();
    let mut bytes = List::new();
    verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    let metadata = archive_to_core_metadata(&archive).unwrap();
    verum_types::core_metadata::decode_metadata(
        &verum_types::core_metadata::encode_metadata(&metadata).unwrap(),
    )
    .unwrap()
}

#[test]
fn archived_raw_owners_keep_explicit_managed_loans_and_unmarked_closure_captures() {
    let protocols = Parser::new("module core.base.protocols; public(in core) type OwnedRawStorage is protocol {};").parse_module().unwrap();
    let future = Parser::new(r#"module core.async.future;
        public type Context is ();
        public type Poll<T> is Ready(T) | Pending;
        public type Future is protocol { type Output; fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>; };
    "#).parse_module().unwrap();
    let provider = Parser::new(r#"module core.provider;
        mount core.base.protocols.OwnedRawStorage as OwnsRaw;
        public type affine Handle is { call: fn(Int) -> Int };
        unsafe implement core.base.protocols.OwnedRawStorage for Handle {}
        public type affine Aliased is { call: fn(Int) -> Int };
        unsafe implement OwnsRaw for Aliased {}
        public type affine Ordinary is { call: fn(Int) -> Int };
        public type affine Impostor is { call: fn(Int) -> Int };
        unsafe implement core.other.OwnedRawStorage for Impostor {}
        public type affine Foreign is { call: fn(Int) -> Int };
        public type affine Exposed is { public call: fn(Int) -> Int };
        unsafe implement core.base.protocols.OwnedRawStorage for Exposed {}
        public type affine WithLoan is { call: fn(Int) -> Int, value: &Int };
        unsafe implement core.base.protocols.OwnedRawStorage for WithLoan {}
        public type Plain is { raw: Handle, extra: fn(Int) -> Int };
    "#).parse_module().unwrap();
    let other = Parser::new(r#"module core.other;
        public type OwnedRawStorage is protocol {};
        unsafe implement core.base.protocols.OwnedRawStorage for core.provider.Foreign {}
    "#).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("core")).collect_owned_declaration_interface(&[
        ("core", &protocols), ("core", &future), ("core", &provider), ("core", &other),
    ]).unwrap();
    let metadata = round_trip_metadata(&module);
    for eager in [false, true] {
        for (name, accepted) in [("Handle", true), ("Aliased", true), ("Ordinary", false),
            ("Exposed", false), ("WithLoan", false), ("Plain", false),
            ("Impostor", false), ("Foreign", false)] {
            let mut registry = verum_modules::ModuleRegistry::new();
            for module in verum_types::module_projection::project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
                registry.register(module);
            }
            let source = format!("mount core.async.future.Future; mount core.provider.{name};
                async fn receive<F: Future<Output={name}>>(job: F) -> {name} {{
                    let erased: dyn Future<Output={name}> = job;
                    erased.await
                }}");
            let diagnostics = errors_in_registry(&metadata, &source, eager, registry);
            if accepted {
                assert!(diagnostics.is_empty(), "{name} eager={eager}: {diagnostics:?}");
            } else {
                assert!(!diagnostics.is_empty() && diagnostics.iter().all(|e| e.contains("E312")),
                    "{name} eager={eager}: {diagnostics:?}");
            }
        }
    }
}

#[test]
fn a_safe_implementation_cannot_certify_raw_callback_lifetimes() {
    let protocols = Parser::new("module core.base.protocols; public(in core) type OwnedRawStorage is protocol {};")
        .parse_module().unwrap();
    let provider = Parser::new(r#"module core.claim;
        public type affine Handle is { call: fn(Int) -> Int };
        implement core.base.protocols.OwnedRawStorage for Handle {}
    "#).parse_module().unwrap();
    let interface = VbcCodegen::with_config(CodegenConfig::new("core"))
        .collect_owned_declaration_interface(&[("core", &protocols), ("core", &provider)]).unwrap();
    let mut builder = ArchiveBuilder::new();
    builder.add_module("core", &interface, &[]).unwrap();
    let archive = builder.finish();
    let refused = archive_to_core_metadata(&archive).err().expect("unchecked raw owner in published interface");
    assert!(refused.contains("requires `unsafe implement`"), "{refused}");
}

#[test]
fn archived_runtime_refusals_are_selected_by_declaration_not_by_name_or_message() {
    let provider = Parser::new(
        r#"module core.provider;
        @stub_runtime(SAMPLE)
        public fn render(n: Int) -> Int { let _ = n; panic("offline") }
        public type Handle is { public n: Int };
        implement Handle {
            @stub_runtime(CREATE)
            public fn create(n: Int) -> Handle { let _ = n; panic("offline") }
            @stub_runtime(READ)
            public fn read(&self) -> Int { let _ = self; panic("offline") }
        }
        public fn checked_value(n: Int) -> Int {
            if n < 0 { panic("SAMPLE is not implemented in this runtime") }
            n
        }
        public fn fatal(n: Int) -> Int { let _ = n; panic("offline") }
        "#,
    )
    .parse_module()
    .unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("core.provider"))
        .collect_owned_declaration_interface(&[("core.provider", &provider)])
        .unwrap();
    let metadata = round_trip_metadata(&module);
    let mut malformed = metadata.clone();
    let descriptor = malformed
        .functions
        .values_mut()
        .find(|f| f.name == "render")
        .unwrap();
    let signature = std::sync::Arc::make_mut(descriptor.source_signature.as_mut().unwrap());
    assert_eq!(
        verum_ast::source_signature::runtime_stub_operation(signature)
            .unwrap()
            .map(|label| label.as_str()),
        Some("SAMPLE")
    );
    let marker = signature
        .attributes
        .iter()
        .find(|a| a.is_named("stub_runtime"))
        .unwrap()
        .clone();
    signature.attributes.push(marker);
    assert!(verum_types::core_metadata::encode_metadata(&malformed).is_err());
    for eager in [false, true] {
        for (use_site, operation) in [
            ("render(73)", "SAMPLE"),
            ("let f = render; f(73)", "SAMPLE"),
            ("unsafe { render(73) }", "SAMPLE"),
            ("Handle.create(73).n", "CREATE"),
            ("h.read()", "READ"),
            ("let f = h.read; f()", "READ"),
        ] {
            let source = format!(
                "mount core.provider.{{render, Handle}}; fn test(h: &Handle) -> Int {{ {use_site} }}"
            );
            let got = errors(&metadata, &source, eager);
            assert!(
                got.iter().any(|e| {
                    e.contains("UnavailableRuntimeOperation") && e.contains(operation)
                }),
                "{eager} {source}: {got:?}"
            );
        }
        for source in [
            "fn probe() -> Int { core.provider.render(73) }",
            "mount core.provider.render as call_it; fn probe() -> Int { call_it(73) }",
            "mount core.provider.render as call_it; fn probe() -> Int { let f = call_it; f(73) }",
        ] {
            let got = errors(&metadata, source, eager);
            assert!(
                got.iter()
                    .any(|e| { e.contains("UnavailableRuntimeOperation") && e.contains("SAMPLE") }),
                "{eager} {source}: {got:?}"
            );
        }
        for source in [
            "mount core.provider.{render, checked_value}; fn probe() -> Int { checked_value(73) }",
            "mount core.provider.fatal; fn probe() -> Int { fatal(73) }",
            "mount core.provider.render; fn probe() -> Int { let render = |n: Int| n; render(73) }",
        ] {
            let got = errors(&metadata, source, eager);
            assert!(got.is_empty(), "{eager} {source}: {got:?}");
        }
    }
}

#[test]
fn archived_unsafe_calls_and_function_values_keep_their_declaration_scope() {
    let provider = Parser::new(r#"module core.provider;
        public unsafe fn raw(value: Int) -> Int { value }
        public type Handle is { public value: Int };
        implement Handle { public unsafe fn build(value: Int) -> Handle { Handle { value } } }
    "#).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("core.provider"))
        .collect_owned_declaration_interface(&[("core.provider", &provider)]).unwrap();
    let metadata = round_trip_metadata(&module);
    let descriptor = metadata.functions.values().find(|fd| fd.name == "raw").unwrap();
    assert!(descriptor.is_unsafe);
    let mut conflicting = metadata.clone();
    let function = conflicting.functions.values_mut().find(|fd| fd.name == "raw").unwrap();
    std::sync::Arc::make_mut(function.source_signature.as_mut().unwrap()).is_unsafe = false;
    assert!(verum_types::core_metadata::encode_metadata(&conflicting).is_err());
    for eager in [false, true] {
        for expression in ["raw(73)", "let f = raw; f(73)", "Handle.build(73).value"] {
            let imports = "mount core.provider.{raw, Handle};";
            let refused = errors(&metadata, &format!("{imports} fn probe() -> Int {{ {expression} }}"), eager);
            assert!(refused.iter().any(|e| e.contains("requires an unsafe block")), "{expression}: {refused:?}");
            let allowed = errors(&metadata, &format!("{imports} fn probe() -> Int {{ unsafe {{ {expression} }} }}"), eager);
            assert!(allowed.is_empty(), "{expression}: {allowed:?}");
        }
    }
}

fn errors(metadata: &CoreMetadata, source: &str, eager: bool) -> List<Text> {
    let mut registry = verum_modules::ModuleRegistry::new();
    for (index, owner) in ["core.provider", "core.consumer", "core.decoy"]
        .iter()
        .enumerate()
    {
        registry.register(verum_modules::ModuleInfo::new(
            verum_modules::ModuleId::new(index as u32),
            verum_modules::ModulePath::from_str(owner),
            Parser::new("").parse_module().unwrap(),
            verum_ast::FileId::new(index as u32),
            Text::new(),
        ));
    }
    errors_in_registry(metadata, source, eager, registry)
}

fn errors_in_registry(
    metadata: &CoreMetadata, source: &str, eager: bool, registry: verum_modules::ModuleRegistry,
) -> List<Text> {
    errors_in_module(metadata, source, eager, registry, "reader")
}

fn errors_in_module(
    metadata: &CoreMetadata, source: &str, eager: bool, registry: verum_modules::ModuleRegistry, owner: &str,
) -> List<Text> {
    let metadata = Shared::new(metadata.clone()).into_arc();
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_module_registry_direct(registry);
    checker.set_current_module_path(owner);
    if eager {
        checker.load_core_eager(metadata);
    } else {
        checker.register_primitives();
        checker.set_core_metadata(metadata);
    }
    let ast = Parser::new(source).parse_module().unwrap();
    checker.register_stdlib_types_for_module(&ast);
    let mut errors: List<Text> = ast
        .items
        .iter()
        .filter_map(|item| {
            checker
                .check_item(item)
                .err()
                .map(|e| format!("{e:?}").into())
        })
        .collect();
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| format!("{e:?}").into()),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| format!("{e:?}").into()),
    );
    errors
}

#[test]
fn archived_nominal_access_uses_the_declared_module_scope() {
    let provider = Parser::new(r#"module core.provider;
        public(in core) type Inside is { public value: Int };
        type Private is { public value: Int };
        public(in core) type Count is Int;
    "#).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("core.provider"))
        .collect_owned_declaration_interface(&[("core.provider", &provider)]).unwrap();
    let metadata = round_trip_metadata(&module);
    for eager in [false, true] {
        for (owner, name, accept) in [("core.sibling", "Inside", true), ("outside", "Inside", false),
                                      ("core.sibling", "Private", false), ("core.sibling", "Count", true),
                                      ("outside", "Count", false)] {
            for source in [format!("fn read(value: core.provider.{name}) {{ }}"),
                           format!("mount core.provider.{name} as Local; fn read(value: Local) {{ }}")] {
                let mut registry = verum_modules::ModuleRegistry::new();
                for module in verum_types::module_projection::project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
                    registry.register(module);
                }
                let diagnostics = errors_in_module(&metadata, &source, eager, registry, owner);
                if accept {
                    assert!(diagnostics.is_empty(), "{owner}, {source}, eager={eager}: {diagnostics:?}");
                } else {
                    assert!(diagnostics.iter().any(|e| e.contains("VisibilityError") || e.contains("ImportItemNotFound")),
                        "{owner}, {source}, eager={eager}: {diagnostics:?}");
                }
            }
        }
    }
}

#[test]
fn imported_contexts_retain_unsafe_methods_in_the_metadata_sidecar() {
    let mut sidecar = metadata(false, "mount core.provider.Carrier;");
    let provider = Parser::new(
        "module core.provider; public context Device { unsafe fn take(slot: Int) -> Int; fn size() -> Int; }",
    ).parse_module().unwrap();
    let device = provider.items.iter().find_map(|item| match &item.kind {
        verum_ast::ItemKind::Context(decl) => Some(decl.clone()),
        _ => None,
    }).unwrap();
    let name = device.name.name.clone();
    sidecar.context_declarations.push(name.clone());
    sidecar.context_declaring_modules.insert(name.clone(), "core.provider".into());
    sidecar.context_decl_nodes.insert(name, device);
    let sidecar = verum_types::core_metadata::decode_metadata(
        &verum_types::core_metadata::encode_metadata(&sidecar).unwrap(),
    ).unwrap();
    for eager in [false, true] {
        for (body, permitted) in [
            ("Device.take(73)", false),
            ("let read = Device.take; read(73)", false),
            ("unsafe { Device.take(73) }", true),
            ("Device.size()", true),
        ] {
            let mut registry = verum_modules::ModuleRegistry::new();
            for module in verum_types::module_projection::project_modules(&sidecar, None, |_| registry.allocate_id()).unwrap() {
                registry.register(module);
            }
            let source = format!("mount core.provider.Device; fn probe() -> Int using [Device] {{ {body} }}");
            let diagnostics = errors_in_registry(&sidecar, &source, eager, registry);
            if permitted {
                assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
            } else {
                assert!(diagnostics.iter().any(|e| e.contains("requires an unsafe block")), "{body}: {diagnostics:?}");
            }
        }
    }
}

fn replay(generic: bool, imported: &str, eager: bool) {
    let metadata = metadata(generic, imported);
    let args = if generic { "<Int>" } else { "" };
    {
        let good = errors(&metadata, &format!("fn read(x: core.consumer.Holder{args}) -> core.provider.Carrier{args} {{ x.value }}"), eager);
        assert!(
            good.is_empty(),
            "generic={generic} imported={imported} eager={eager}: {good:?}"
        );
        let bad = errors(
            &metadata,
            &format!(
                "fn wrong(x: core.consumer.Holder{args}) -> core.decoy.Carrier{args} {{ x.value }}"
            ),
            eager,
        );
        assert!(
            bad.iter()
                .any(|message| message.to_lowercase().contains("mismatch")),
            "wrong owner, generic={generic} imported={imported} eager={eager}: {bad:?}"
        );
    }
}

#[test]
fn implicit_record_lazy() {
    replay(false, "", false);
}

#[test]
fn implicit_record_eager() {
    replay(false, "", true);
}

#[test]
fn implicit_generic_lazy() {
    replay(true, "", false);
}

#[test]
fn implicit_generic_eager() {
    replay(true, "", true);
}

#[test]
fn glob_record_lazy() {
    replay(false, "mount core.prelude.*;", false);
}

#[test]
fn glob_record_eager() {
    replay(false, "mount core.prelude.*;", true);
}

#[test]
fn glob_generic_lazy() {
    replay(true, "mount core.prelude.*;", false);
}

#[test]
fn glob_generic_eager() {
    replay(true, "mount core.prelude.*;", true);
}

#[test]
fn named_record_lazy() {
    replay(false, "mount core.prelude.Carrier;", false);
}

#[test]
fn named_record_eager() {
    replay(false, "mount core.prelude.Carrier;", true);
}

#[test]
fn named_generic_lazy() {
    replay(true, "mount core.prelude.Carrier;", false);
}

#[test]
fn named_generic_eager() {
    replay(true, "mount core.prelude.Carrier;", true);
}
#[test]
fn direct_record_lazy() {
    replay(false, "mount core.provider.Carrier;", false);
}
#[test]
fn direct_record_eager() {
    replay(false, "mount core.provider.Carrier;", true);
}
#[test]
fn direct_generic_lazy() {
    replay(true, "mount core.provider.Carrier;", false);
}
#[test]
fn direct_generic_eager() {
    replay(true, "mount core.provider.Carrier;", true);
}

#[test]
fn named_type_wins_over_conflicting_glob_candidates() {
    replay(
        true,
        "mount core.provider.Carrier; mount core.decoy.*;",
        false,
    );
    replay(
        true,
        "mount core.provider.Carrier; mount core.decoy.*;",
        true,
    );
}

#[test]
fn a_missing_archived_binding_does_not_select_a_foreign_same_leaf_type() {
    let mut metadata = metadata(true, "");
    metadata
        .declaration_type_bindings
        .get_mut(&Text::from("core.consumer"))
        .expect("source declaration scope")
        .remove(&Text::from("Carrier"));
    for eager in [false, true] {
        let rejected = errors(
            &metadata,
            "fn read(x: core.consumer.Holder<Int>) -> core.provider.Carrier<Int> { x.value }",
            eager,
        );
        assert!(
            rejected
                .iter()
                .any(|message| message.contains("Carrier") && message.contains("TypeNotFound")),
            "eager={eager}: {rejected:?}"
        );
    }
}

fn assert_invalid_source(provider: &str, consumer: &str, extra: &[&str]) {
    let mut modules = vec![
        Parser::new("module core; public module provider; public module decoy; public module prelude { public mount core.provider.Carrier; }").parse_module().unwrap(),
        Parser::new(provider).parse_module().unwrap(),
        Parser::new("module core.decoy; public type Carrier is { public value: Int };").parse_module().unwrap(),
        Parser::new(consumer).parse_module().unwrap(),
    ];
    modules.extend(
        extra
            .iter()
            .map(|source| Parser::new(source).parse_module().unwrap()),
    );
    let owned: Vec<_> = modules.iter().map(|module| ("core", module)).collect();
    let error = VbcCodegen::with_config(CodegenConfig::new("core"))
        .collect_owned_declaration_interface(&owned)
        .err()
        .expect("invalid source binding must refuse before archiving");
    assert!(
        matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(message)
        if message.contains("Carrier")),
        "{error:?}"
    );
}

#[test]
fn ambiguous_lexical_globs_cannot_publish_a_selected_owner() {
    assert_invalid_source(
        "module core.provider; public type Carrier is { public value: Int };",
        "module core.consumer; mount core.decoy.*; public type Holder is { public value: Carrier, public witness: Type };",
        &[],
    );
}

#[test]
fn public_reexport_cannot_expose_a_private_type() {
    assert_invalid_source(
        "module core.provider; type Carrier is { public value: Int };",
        "module core.consumer; public type Holder is { public value: Carrier, public witness: Type };",
        &[],
    );
}

#[test]
fn unresolved_named_type_cannot_fall_back_to_the_prelude() {
    assert_invalid_source(
        "module core.provider; public type Carrier is { public value: Int };",
        "module core.consumer; mount core.absent.Carrier; public type Holder is { public value: Carrier, public witness: Type };",
        &[],
    );
}

#[test]
fn local_type_keeps_precedence_over_the_implicit_prelude() {
    let metadata = metadata(true, "public type Carrier<T> is { public local: T };");
    for eager in [false, true] {
        let accepted = errors(
            &metadata,
            "fn local(x: core.consumer.Holder<Int>) -> core.consumer.Carrier<Int> { x.value }",
            eager,
        );
        assert!(accepted.is_empty(), "eager={eager}: {accepted:?}");
        let rejected = errors(
            &metadata,
            "fn foreign(x: core.consumer.Holder<Int>) -> core.provider.Carrier<Int> { x.value }",
            eager,
        );
        assert!(
            rejected
                .iter()
                .any(|message| message.to_lowercase().contains("mismatch")),
            "eager={eager}: {rejected:?}"
        );
    }
}

#[test]
fn glob_alias_retains_its_selected_declaration_and_generic_target() {
    let metadata = metadata_with_alias(true, "", true);
    assert_eq!(
        metadata
            .declaration_type_bindings
            .get(&Text::from("core.consumer"))
            .unwrap()
            .get(&Text::from("Carrier")),
        Some(&Some("core.provider.Carrier".into()))
    );
    for eager in [false, true] {
        let accepted = errors(
            &metadata,
            "fn alias(x: core.consumer.Holder<Int>) -> core.provider.Cell<(&Int, Int)> { x.value }",
            eager,
        );
        assert!(accepted.is_empty(), "eager={eager}: {accepted:?}");
        let rejected = errors(
            &metadata,
            "fn foreign(x: core.consumer.Holder<Int>) -> core.decoy.Carrier<Int> { x.value }",
            eager,
        );
        assert!(
            rejected
                .iter()
                .any(|message| message.to_lowercase().contains("mismatch")),
            "eager={eager}: {rejected:?}"
        );
    }
}

#[test]
fn unresolved_glob_reexport_cannot_select_another_globs_valid_type() {
    assert_invalid_source(
        "module core.provider; public type Carrier is { public value: Int };",
        "module core.consumer; mount core.broken.*; public type Holder is { public value: Carrier, public witness: Type };",
        &["module core.broken; public mount core.absent.Carrier;"],
    );
}

#[test]
fn unrelated_glob_without_the_type_does_not_block_a_valid_import() {
    let imports = "public module other { public type Unrelated is { value: Int }; } mount core.consumer.other.*;";
    replay(true, imports, false);
    replay(true, imports, true);
}

#[test]
fn full_core_stdlib_declaration_graph_resolves_cleanly() {
    let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core");
    let mut stack = vec![core_root.clone()];
    let mut paths = Vec::new();
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("vr") {
                let rel = path.strip_prefix(&core_root).unwrap().to_string_lossy().replace('\\', "/");
                if rel == "sys/embedded.vr"
                    || rel.starts_with("sys/embedded/")
                    || rel == "sys/no_runtime.vr"
                    || rel.starts_with("sys/no_runtime/")
                {
                    continue;
                }
                paths.push((rel, path));
            }
        }
    }
    paths.sort_by(|a, b| a.0.cmp(&b.0));
    let mut parsed = Vec::with_capacity(paths.len());
    for (rel, path) in &paths {
        let stem = rel.strip_suffix(".vr").unwrap();
        let owner = if stem == "mod" {
            "core".to_string()
        } else if let Some(prefix) = stem.strip_suffix("/mod") {
            format!("core.{}", prefix.replace('/', "."))
        } else {
            format!("core.{}", stem.replace('/', "."))
        };
        let src = std::fs::read_to_string(path).unwrap();
        let ast = Parser::new(&src)
            .parse_module()
            .unwrap_or_else(|e| panic!("failed to parse {rel}: {e:?}"));
        parsed.push((owner, ast));
    }
    let sources: Vec<(&str, &verum_ast::Module)> =
        parsed.iter().map(|(owner, ast)| (owner.as_str(), ast)).collect();
    let config = CodegenConfig::new("core").with_target(verum_ast::cfg::TargetConfig::host());
    VbcCodegen::with_config(config)
        .collect_owned_declaration_interface(&sources)
        .expect("full core/ declaration graph must resolve with zero unresolved types");
}
