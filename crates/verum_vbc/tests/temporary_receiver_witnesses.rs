//! Chained calls carry witnesses from the temporary receiver's declaration.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_common::{List, Map};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    value::Value,
};

#[test]
fn imported_callable_signatures_preserve_references_without_inventing_evidence() {
    let source = Parser::new(
        r#"
module producer;
type Payload is { value: Int };
type Factory is {};
implement Factory { fn borrow(value: &Payload) -> &Payload { value } }
"#,
    )
    .parse_module()
    .unwrap();
    let mut provider = VbcCodegen::with_config(CodegenConfig::new("producer"));
    let dependency = provider.compile_module(&source).unwrap();
    let source_payload = dependency
        .types
        .iter()
        .find(|ty| dependency.strings.get(ty.name) == Some("Payload"))
        .unwrap()
        .id;
    let source = Parser::new("module consumer; mount producer.{Factory, Payload};")
        .parse_module()
        .unwrap();
    for has_signature in [true, false] {
        let mut dependency = dependency.clone();
        let mut exports = provider.export_functions();
        if !has_signature {
            for info in exports.values_mut() {
                info.callable_signature = None;
            }
            for function in &mut dependency.functions { function.semantic_return = None; }
        }
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        codegen.import_functions(&exports);
        codegen
            .import_bootstrap_nominal_dependencies(&[&source], &[&dependency])
            .unwrap();
        codegen.collect_unit_declarations(&[&source]).unwrap();
        let module = codegen.compile_function_bodies(&source).unwrap();
        let payload = module
            .types
            .iter()
            .find(|ty| module.strings.get(ty.name) == Some("Payload"))
            .unwrap()
            .id;
        assert_ne!(
            source_payload, payload,
            "fixture must change the nominal pool"
        );
        let exports = codegen.export_functions();
        let signature = &exports["producer.Factory.borrow"].callable_signature;
        if has_signature {
            use verum_vbc::types::{CbgrTier, Mutability};
            let borrowed = TypeRef::Reference {
                inner: Box::new(TypeRef::Concrete(payload)),
                tier: CbgrTier::Tier0,
                mutability: Mutability::Immutable,
            };
            assert_eq!(
                *signature,
                Some(TypeRef::Function {
                    is_async: false,
                    params: vec![borrowed.clone()],
                    return_type: Box::new(borrowed),
                    contexts: Default::default(),
                })
            );
        } else {
            assert!(
                signature.is_none(),
                "ABI types cannot establish source evidence"
            );
        }
    }
}

#[test]
fn imported_temporary_receiver_and_callback_supply_all_declared_witnesses() {
    for owner in ["Factory", "Text"] {
        for (payload, value, payload_id) in [
            ("Int", "7", TypeId::INT),
            ("Text", "\"payload\"", TypeId::TEXT),
        ] {
            for return_names in [true, false] {
                for callable_export in [true, false] {
                    imported_temporary_case(owner, payload, value, payload_id, return_names, callable_export);
                }
            }
        }
    }
}

/// Supply the nominal signatures a cold source bundle can read before the
/// other bundles' callables have been published. Preserve file/inline module
/// ownership, mounts, generic binders, protocol methods, and actual layouts.
fn cold_text_nominal_sources() -> List<verum_ast::Module> {
    fn retain_nominal_declarations(items: &mut verum_common::List<verum_ast::Item>) {
        items.retain_mut(|item| match &mut item.kind {
            verum_ast::ItemKind::Module(module) => {
                if let Some(children) = &mut module.items {
                    retain_nominal_declarations(children);
                }
                true
            }
            verum_ast::ItemKind::Type(_)
            | verum_ast::ItemKind::Protocol(_)
            | verum_ast::ItemKind::Mount(_) => true,
            _ => false,
        });
    }
    [
        include_str!("../../../core/mod.vr"),
        include_str!("../../../core/base/ops.vr"),
        include_str!("../../../core/base/error.vr"),
        include_str!("../../../core/base/protocols.vr"),
        include_str!("../../../core/base/ordering.vr"),
        include_str!("../../../core/base/maybe.vr"),
        include_str!("../../../core/base/iterator.vr"),
        include_str!("../../../core/base/coercion.vr"),
        include_str!("../../../core/base/memory.vr"),
        include_str!("../../../core/base/primitives.vr"),
        include_str!("../../../core/collections/list.vr"),
        include_str!("../../../core/mem/allocator.vr"),
        include_str!("../../../core/mem/header.vr"),
        include_str!("../../../core/sync/atomic.vr"),
    ].iter().map(|source| {
        let mut module = Parser::new(source).parse_module().expect("physical signature owner");
        retain_nominal_declarations(&mut module.items);
        module
    }).collect()
}

// Check the real bodies which supply purity to Text's serialized interface.
// Their implementation depends on the declared text intrinsics, even when
// the containing compilation exports only signatures.
fn check_text_suppliers(text: &mut verum_ast::Module) {
    use verum_ast::{
        ItemKind,
        decl::{ImplItemKind, MountTreeKind},
        source_signature::needs_pure_write_evidence,
    };
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    let runtime = verum_fast_parser::FastParser::new()
        .parse_module_str(
            include_str!("../../../core/intrinsics/runtime/text.vr"),
            verum_ast::FileId::new(1),
        )
        .unwrap();
    let mut registry = ModuleRegistry::new();
    let path = ModulePath::from_str("core.intrinsics.runtime.text");
    let id = registry.allocate_id();
    let exports = extract_exports_from_module(&runtime, id, &path).unwrap();
    let file = runtime.file_id;
    let mut info = ModuleInfo::new(id, path, runtime, file, verum_common::Text::new());
    info.exports = exports;
    registry.register(info);

    let mut suppliers = text.clone();
    suppliers.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Type(decl) => decl.name.as_str() == "Text",
        ItemKind::Function(f) => needs_pure_write_evidence(f),
        ItemKind::Impl(decl) => {
            decl.items.retain(|entry| {
                matches!(&entry.kind,
                ImplItemKind::Function(f) if needs_pure_write_evidence(f))
            });
            !decl.items.is_empty()
        }
        ItemKind::Mount(m) => {
            let MountTreeKind::Nested { prefix, trees } = &mut m.tree.kind else {
                return false;
            };
            if prefix.last_segment_name() != "text" {
                return false;
            }
            trees.retain(|leaf| {
                matches!(&leaf.kind,
                MountTreeKind::Path(path) if path.last_segment_name() == "text_copy")
            });
            !trees.is_empty()
        }
        _ => false,
    });
    let mut checker = verum_types::TypeChecker::new();
    checker.set_current_cog("core");
    checker.register_primitives();
    checker.register_builtins();
    let mut protocols = verum_fast_parser::FastParser::new()
        .parse_module_str(
            include_str!("../../../core/base/protocols.vr"),
            verum_ast::FileId::new(2),
        )
        .unwrap();
    protocols.items.retain(|item| {
        matches!(&item.kind,
        ItemKind::Type(ty) if ty.name.as_str() == "Clone")
    });
    checker.set_current_module_path("core.base.protocols");
    let mut errors = checker.prepare_module_declarations(&protocols);
    checker.set_current_module_path("core.text.text");
    checker.set_module_registry_direct(registry);
    let preparation = checker.with_prepared_module(&suppliers, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&suppliers));
    });
    errors.extend(preparation);
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    let diagnostics = checker.diagnostic_sources();
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    checker.commit_resolved_call_targets(text);
}

#[test]
fn cold_constructor_signature_imports_its_reserved_result_declaration() {
    let result = Parser::new(r#"
module core.base.result;
public type Result<T, E> is Ok(T) | Err(E);
implement<T, E> Result<T, E> {
    public fn map_err<F, O: fn(E) -> F>(self, f: O) -> Result<T, F> {
        match self { Ok(value) => Ok(value), Err(error) => Err(f(error)) }
    }
}
"#).parse_module().unwrap();
    let mut text = Parser::new(include_str!("../../../core/text/text.vr"))
        .parse_module().unwrap();
    check_text_suppliers(&mut text);
    let mut results = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    let result_interface = results.collect_declaration_interface(&[&result]).unwrap();
    let mut texts = VbcCodegen::with_config(CodegenConfig::new("core.text"));
    let nominal_sources = cold_text_nominal_sources();
    let text_sources: List<_> = std::iter::once(("core.text", &text))
        .chain(nominal_sources.iter().map(|module| ("core", module)))
        .collect();
    // The allocator cannot declare its counters without core.sync.atomic.
    let incomplete: List<_> = text_sources.iter().copied().filter(|(_, unit)| {
        !unit.items.iter().any(|item| matches!(&item.kind,
            verum_ast::ItemKind::Module(m) if m.name.as_str() == "core.sync.atomic"))
    }).collect();
    assert_eq!(incomplete.len() + 1, text_sources.len());
    let error = VbcCodegen::with_config(CodegenConfig::new("core.text"))
        .collect_owned_declaration_interface(&incomplete)
        .expect_err("an incomplete allocator signature must be refused");
    assert!(matches!(&error.kind,
        verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(message)
            if message.contains("AtomicInt") && message.contains("core.mem.allocator")),
        "{error:?}");
    let text_interface = texts.collect_owned_declaration_interface(&text_sources).unwrap();
    assert!(!text_interface.types.iter().any(|ty| ty.id == TypeId::RESULT),
        "a cold producer references Result before importing its descriptor");

    let consumer = Parser::new(r#"
module consumer;
mount base.Text;
type Data is Text(Text) | Empty;
fn probe(bytes: &[Byte]) -> Int {
    let decoded = Text.from_utf8(bytes).map_err(|_| 11);
    11
}
fn shadow(Text: Result<Text, Int>) -> Int {
    let decoded = Text.map_err(|_| false);
    12
}
"#).parse_module().unwrap();
    let mut exports = std::collections::HashMap::new();
    for (ordinal, (provider, owner, name)) in [
        (&texts, "core.text.text", "Text.from_utf8"),
        (&results, "core.base.result", "Result.map_err"),
    ].into_iter().enumerate() {
        let mut info = provider.export_functions()[name].clone();
        info.id = verum_vbc::module::FunctionId(verum_vbc::stub_ranges::STAGE1_BASE - ordinal as u32);
        info.callable_signature = None;
        info.return_type = None;
        info.return_type_name = None;
        info.return_type_inner = None;
        // Forward registration has dispatch IDs before source parameter
        // names exist. The declaration interface must restore receiver roles.
        info.param_names = (0..info.param_count).map(|i| format!("_arg{i}")).collect();
        exports.insert(name.to_string(), info.clone());
        exports.insert(format!("{owner}.{name}"), info);
    }
    let text_interface = deserialize_module(&serialize_module(&text_interface).unwrap()).unwrap();
    let result_interface = deserialize_module(&serialize_module(&result_interface).unwrap()).unwrap();
    let owned_type = |owner: &str, name: &str| text_interface.types.iter().find(|ty|
        text_interface.strings.get(ty.name) == Some(name)
            && ty.origin_module.and_then(|origin| text_interface.strings.get(origin)) == Some(owner)
    ).unwrap_or_else(|| panic!("missing {owner}.{name} on the wire"));
    let atomic = owned_type("core.sync.atomic", "AtomicInt");
    let allocator = owned_type("core.mem.allocator", "SimpleAllocator");
    let counter = allocator.fields.iter().find(|field|
        text_interface.strings.get(field.name) == Some("active_allocs")
    ).expect("allocator counter declaration");
    assert_eq!(counter.declaration_type, Some(TypeRef::Concrete(atomic.id)));
    let allocator_error = owned_type("core.mem.allocator", "AllocError");
    let capacity = text_interface.functions.iter().find(|function|
        text_interface.strings.get(function.name).is_some_and(|name| name.ends_with("Text.try_with_capacity"))
    ).unwrap();
    assert_eq!(capacity.semantic_return, Some(TypeRef::Instantiated {
        base: TypeId::RESULT,
        args: vec![TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(allocator_error.id)],
    }));
    let impostor = Parser::new("module unrelated; type Result<T, E> is Ok(T) | Err(E);")
        .parse_module().unwrap();
    let impostor = VbcCodegen::with_config(CodegenConfig::new("unrelated"))
        .collect_declaration_interface(&[&impostor]).unwrap();
    for (available, canonical_present) in [
        (vec![&text_interface], false),
        (vec![&text_interface, &impostor], false),
        (vec![&text_interface, &impostor, &result_interface], true),
        (vec![&result_interface, &impostor, &text_interface], true),
    ] {
        let mut consumer_codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        consumer_codegen.import_functions(&exports);
        consumer_codegen.register_stdlib_intrinsics();
        consumer_codegen.register_runtime_io_functions();
        consumer_codegen.import_bootstrap_nominal_dependencies_with_resolver(
            &[&consumer], &available, |name| {
                Some(if name == "base.Text" { "core.text.text.Text" } else { name }.into())
            },
        ).unwrap();
        let functions = consumer_codegen.export_functions();
        assert_eq!(functions["Text.from_utf8"].callable_signature.is_some(), canonical_present,
            "only the canonical Result declaration can complete the constructor signature");
        if !canonical_present { continue; }
        assert_eq!(functions["Result.map_err"].param_names[0], "self");
        consumer_codegen.collect_unit_declarations(&[&consumer]).unwrap();
        let module = consumer_codegen.compile_function_bodies(&consumer).unwrap();
        let mut pc = 0;
        let mut witnesses = Vec::new();
        while pc < module.bytecode.len() {
            if let verum_vbc::Instruction::SetCallWitness { type_args } =
                verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc).unwrap() {
                witnesses.push(type_args);
            }
        }
        assert_eq!(witnesses.len(), 2, "both temporary and local receivers");
        for arguments in witnesses {
            assert_eq!(arguments.len(), 4);
            assert_eq!(arguments[0], TypeRef::Concrete(TypeId::TEXT));
            assert!(arguments.iter().all(|ty| !ty.is_generic()), "{arguments:?}");
        }
    }
}

fn imported_temporary_case(
    owner: &str,
    payload: &str,
    value: &str,
    payload_id: TypeId,
    return_names: bool,
    callable_export: bool,
) {
    let provider_source = r#"
module producer;
type Outcome<T, E> is Good(T) | Bad(E);
implement<T, E> Outcome<T, E> {
    fn map_error<F, O: fn(E) -> F>(self, f: O) -> Outcome<T, F> {
        match self { Good(value) => Good(value), Bad(error) => Bad(f(error)) }
    }
}
type Factory is {};
implement Factory {
    fn decode(fail: Bool) -> Outcome<Int, Bool> {
        if fail { Outcome.Bad(false) } else { Outcome.Good(7) }
    }
}
"#;
    let provider_source = provider_source
        .replace(
            "type Factory is {};",
            if owner == "Factory" {
                "type Factory is {};"
            } else {
                ""
            },
        )
        .replace("Factory", owner)
        .replace("Outcome<Int, Bool>", &format!("Outcome<{payload}, Bool>"))
        .replace("Outcome.Good(7)", &format!("Outcome.Good({value})"));
    let provider_name = if owner == "Text" {
        "core.text.text"
    } else {
        "producer"
    };
    let provider_source =
        provider_source.replace("module producer;", &format!("module {provider_name};"));
    let mut source = Parser::new(&provider_source).parse_module().unwrap();
    if owner == "Text" {
        let text = Parser::new(include_str!("../../../core/text/text.vr"))
            .parse_module()
            .unwrap();
        source.items.extend(text.items.into_iter().filter(|item| {
            matches!(&item.kind,
            verum_ast::ItemKind::Type(declaration) if declaration.name.name.as_str() == "Text")
        }));
    }
    let mut provider = VbcCodegen::with_config(CodegenConfig::new(provider_name));
    let module = provider.compile_module(&source).unwrap();
    let dependency = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    let mut declarations = VbcCodegen::with_config(CodegenConfig::new(provider_name));
    let interface = declarations.collect_declaration_interface(&[&source]).unwrap();
    let interface = deserialize_module(&serialize_module(&interface).unwrap()).unwrap();
    let consumer_source = r#"
module consumer;
mount producer.{Factory, Outcome};
type Other is Factory(Int) | Empty;
fn probe(fail: Bool) -> Int {
    let value = Factory.decode(fail).map_error(|_| 11);
    match value { Good(_) => 7, Bad(error) => error }
}
"#;
    let consumer_source = consumer_source
        .replace("Factory", owner)
        .replace("producer", provider_name);
    let consumer_source = if owner == "Text" {
        consumer_source.replace(
            "mount core.text.text.{Text, Outcome};",
            "mount base.Text; mount core.text.text.Outcome;",
        )
    } else {
        consumer_source
    };
    let source = Parser::new(&consumer_source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    let mut exports = provider.export_functions();
    if !callable_export {
        // Forward bootstrap registration has names and dispatch IDs before the
        // provider is compiled. Source evidence must travel with its interface.
        for info in exports.values_mut() { info.callable_signature = None; }
    }
    if !return_names {
        for (name, info) in &mut exports {
            if name.ends_with(".decode") {
                info.return_type_name = None;
                info.return_type_inner = None;
            }
        }
    }
    codegen.import_functions(&exports);
    codegen.import_type_layouts(&provider.export_type_layouts());
    codegen.import_type_field_names(&provider.export_type_field_names());
    codegen
        .import_bootstrap_nominal_dependencies_with_resolver(&[&source],
            &[if callable_export { &dependency } else { &interface }], |name| {
            Some(
                if name == "base.Text" {
                    "core.text.text.Text"
                } else {
                    name
                }
                .into(),
            )
        })
        .unwrap();
    codegen.collect_unit_declarations(&[&source]).unwrap();
    let module = codegen.compile_function_bodies(&source).unwrap();

    let mut pc = 0;
    let mut calls = 0;
    let mut pending = None;
    while pc < module.bytecode.len() {
        let type_args =
            match verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc).unwrap() {
                verum_vbc::Instruction::SetCallWitness { type_args } => {
                    pending = Some(type_args);
                    None
                }
                verum_vbc::Instruction::CallM { method_id, .. }
                    if module
                        .get_string(verum_vbc::types::StringId(method_id))
                        .is_some_and(|name| name.ends_with("map_error")) =>
                {
                    Some(pending.take().expect("method witnesses"))
                }
                verum_vbc::Instruction::CallG {
                    func_id, type_args, ..
                } if module
                    .band_reference_name(func_id)
                    .is_some_and(|name| name.ends_with("Outcome.map_error")) =>
                {
                    Some(type_args)
                }
                _ => None,
            };
        if let Some(type_args) = type_args {
            calls += 1;
            assert!(
                !type_args.iter().any(|ty| ty.is_generic()),
                "owner={owner}, payload={payload}: {type_args:?}"
            );
            assert_eq!(type_args.len(), 4, "{type_args:?}");
            assert_eq!(
                &type_args[..3],
                &[
                    TypeRef::Concrete(payload_id),
                    TypeRef::Concrete(TypeId::BOOL),
                    TypeRef::Concrete(TypeId::INT)
                ]
            );
            assert_eq!(
                type_args[3],
                TypeRef::Function {
                    is_async: false,
                    params: vec![TypeRef::Concrete(TypeId::BOOL)],
                    return_type: Box::new(TypeRef::Concrete(TypeId::INT)),
                    contexts: Default::default(),
                }
            );
        }
    }
    assert_eq!(calls, 1, "selected imported generic call");

    let functions = codegen.export_functions();
    let remap: Map<_, _> = dependency
        .functions
        .iter()
        .map(|function| {
            let name = dependency.strings.get(function.name).unwrap();
            (function.id.0, functions[name].id)
        })
        .collect();
    assert!(codegen.merge_archive_function_bodies(&dependency, &remap.into()) > 0);
    let mut module = codegen.finalize_module_from_state().unwrap();
    for function in &mut module.functions {
        function.value_uses = None;
    }
    let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    let entry = module.find_function_by_name("consumer.probe").unwrap();
    for (fail, expected) in [(false, 7), (true, 11)] {
        assert_eq!(
            Interpreter::new(Arc::new(module.clone()))
                .execute_function_with_args(entry, &[Value::from_bool(fail)])
                .unwrap()
                .as_i64(),
            expected
        );
    }
}

#[test]
fn transformation_of_a_temporary_result_retains_payload_types() {
    for producer in ["Outcome.Good(7)", "Outcome.Bad(false)"] {
        let source = format!(
            r#"
type Outcome<T, E> is Good(T) | Bad(E);
implement<T, E> Outcome<T, E> {{
    fn map_error<F, O: fn(E) -> F>(self, f: O) -> Outcome<T, F> {{
        match self {{ Good(value) => Good(value), Bad(error) => Bad(f(error)) }}
    }}
}}
fn make() -> Outcome<Int, Bool> {{ {producer} }}
fn probe() -> Int {{
    let mapped = make().map_error(|_| 7);
    match mapped {{ Good(value) => value, Bad(error) => error }}
}}
"#
        );
        for source in [
            source.clone(),
            source
                .replace(
                    "fn make() -> Outcome<Int, Bool>",
                    "type Factory is {}; implement Factory { fn make() -> Outcome<Int, Bool>",
                )
                .replace("fn probe()", "} fn probe()")
                .replace("make().", "Factory.make()."),
        ] {
            for source in [
                source.clone(),
                source
                    .replace("Outcome", "Result")
                    .replace("Good", "Ok")
                    .replace("Bad", "Err")
                    .replace("map_error", "map_err"),
            ] {
                let ast = Parser::new(&source).parse_module().unwrap();
                for bootstrap in [false, true] {
                    let mut codegen =
                        VbcCodegen::with_config(CodegenConfig::new("temporary_receiver"));
                    let mut module = if bootstrap {
                        codegen.collect_unit_declarations(&[&ast]).unwrap();
                        codegen
                            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                            .unwrap();
                        codegen.finalize_module_from_state().unwrap()
                    } else {
                        codegen.compile_module(&ast).unwrap()
                    };
                    for function in &mut module.functions {
                        function.value_uses = None;
                    }
                    let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
                    let entry = module
                        .find_function_by_name("temporary_receiver.probe")
                        .unwrap();
                    let result = Interpreter::new(Arc::new(module)).execute_function(entry);
                    assert_eq!(
                        result.unwrap().as_i64(),
                        7,
                        "{producer}, bootstrap={bootstrap}"
                    );
                }
            }
        }
    }
}

#[test]
fn named_and_shadowed_callable_values_bind_their_own_method_witnesses() {
    let source = Parser::new(r#"
module carrier;
type Cell<T> is { value: T };
implement<T> Cell<T> {
    fn adapt<U, F: fn(T) -> U>(self, f: F) -> U { f(self.value) }
}
fn select_value(x: Int32) -> Int { (x as Int) + 5 }
fn from_flag(x: Bool) -> Int { if x { 17 } else { 3 } }
fn probe() -> Int {
    let cell: Cell<Int32> = Cell { value: 4 as Int32 };
    let first = cell.adapt(select_value);
    let select_value: fn(Bool) -> Int = from_flag;
    let cell: Cell<Bool> = Cell { value: true };
    let second = cell.adapt(select_value);
    first * 100 + second
}
"#).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("carrier"));
    let module = codegen.compile_module(&source).unwrap();
    let mut module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    assert!(module.resolve_external_bands().is_empty());
    verum_vbc::validate::validate_module(&module).unwrap();
    let entry = module.find_function_by_name("carrier.probe").unwrap();
    let desc = module.get_function(entry).unwrap();
    let mut offset = desc.bytecode_offset as usize;
    let end = offset + desc.bytecode_length as usize;
    let mut witnesses = Vec::new();
    while offset < end {
        let op = verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut offset).unwrap();
        match op {
            verum_vbc::Instruction::CallG { type_args, .. }
            | verum_vbc::Instruction::SetCallWitness { type_args } => witnesses.push(type_args),
            _ => {}
        }
    }
    let expected: Vec<_> = [TypeId::I32, TypeId::BOOL].into_iter().map(|input| {
        let input = TypeRef::Concrete(input);
        let output = TypeRef::Concrete(TypeId::INT);
        vec![input.clone(), output.clone(), TypeRef::Function {
            is_async: false, params: vec![input], return_type: Box::new(output), contexts: Default::default(),
        }]
    }).collect();
    assert_eq!(witnesses, expected);
    assert_eq!(Interpreter::new(Arc::new(module)).execute_function(entry).unwrap().as_i64(), 917);
}

#[test]
fn free_function_callable_bound_supplies_result_and_function_witnesses() {
    let source = Parser::new(r#"
module functions;
fn apply<I, O, F: fn(I) -> O>(value: I, transform: F) -> O { transform(value) }
fn truth(value: Int) -> Bool { value == 7 }
fn number(value: Bool) -> Int { if value { 87 } else { 2 } }
fn probe() -> Int { apply(apply(7, truth), number) }
"#).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("functions"));
    let module = codegen.compile_module(&source).unwrap();
    let mut module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    assert!(module.resolve_external_bands().is_empty());
    verum_vbc::validate::validate_module(&module).unwrap();
    let entry = module.find_function_by_name("functions.probe").unwrap();
    assert_eq!(Interpreter::new(Arc::new(module)).execute_function(entry).unwrap().as_i64(), 87);
}
