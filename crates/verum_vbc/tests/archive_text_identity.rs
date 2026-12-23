//! T1745: the declaration of the runtime Text record keeps its reserved carrier.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_ast::ItemKind;
use verum_common::{List, Maybe, Text};
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::{TypeDescriptor, TypeId, TypeKind};

const TEXT_SOURCE: &str = include_str!("../../../core/text/text.vr");
const OWNER: &str = "core.text.text";

#[test]
fn source_claim_and_method_parent_share_the_runtime_record_identity() {
    for owner in [OWNER, "foreign.text"] {
        let ast = declaration_ast(owner, "");
        let mut gen_ = VbcCodegen::with_config(CodegenConfig::new(owner));
        gen_.collect_unit_declarations(&[&ast]).unwrap();
        gen_.compile_unit_items(&[&ast], verum_vbc::codegen::ItemFailurePolicy::Strict).unwrap();
        let module = wire(&gen_.finalize_module_from_state().unwrap());
        let record = text(&module, Some(owner));
        assert_eq!(record.id == TypeId::TEXT, owner == OWNER);
        method(&module, record.id, owner, "Text.archive_marker");
    }
}

#[test]
fn bare_primitive_extension_does_not_claim_the_local_namesake() {
    let owner = "foreign.text";
    let ast = declaration_ast(owner, "implement Text { public fn scalar_marker(&self) -> Int { 13 } }");
    let source = wire(&VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .expect("compile distinct nominal and primitive receivers"));
    let record = text(&source, Some(owner));
    assert_ne!(record.id, TypeId::TEXT);
    method(&source, record.id, owner, "Text.archive_marker");
    method(&source, TypeId::TEXT, owner, "Text.scalar_marker");
}

fn wire(module: &VbcModule) -> VbcModule {
    verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(module).expect("serialize archive module"),
    )
    .expect("decode archive module")
}

#[test]
fn declared_smart_pointer_carriers_survive_source_and_archive_shadowing() {
    const MEMORY: &str = "core.base.memory";
    let source = include_str!("../../../core/base/memory.vr");
    let declarations = |owner: &str| {
        let source = source.replace("module core.base.memory;", &format!("module {owner};"));
        let mut ast = Parser::new(&source).parse_module().unwrap();
        ast.items.retain(|item| match &item.kind {
            ItemKind::Module(_) => true,
            ItemKind::Type(decl) => matches!(decl.name.name.as_str(), "Heap" | "Shared" | "SharedInner"),
            _ => false,
        });
        wire(&VbcCodegen::with_config(CodegenConfig::new(owner)).compile_module(&ast).unwrap())
    };
    let canonical = declarations(MEMORY);
    let foreign = declarations("other.memory");
    let check = |module: &VbcModule, owner: &str| {
        for &(name, id) in TypeId::SMART_POINTER_TYPE_IDS {
            let record = module.types.iter().find(|ty| {
                module.get_string(ty.name).and_then(|n| n.rsplit('.').next()) == Some(name)
                    && ty.origin_module.and_then(|origin| module.get_string(origin)) == Some(owner)
            }).expect("source owner must survive admission");
            assert_eq!(record.id == id, owner == MEMORY, "{owner}.{name}");
        }
    };
    check(&canonical, MEMORY);
    check(&foreign, "other.memory");
    for order in [[&foreign, &canonical], [&canonical, &foreign]] {
        let imported = wire(&import(&order));
        check(&imported, MEMORY);
        check(&imported, "other.memory");
    }
}

#[test]
fn the_declared_deque_uses_the_runtime_ring_identity_across_archive_order() {
    const RING: &str = "core.collections.deque";
    let declaration = |owner: &str| {
        let source = include_str!("../../../core/collections/deque.vr")
            .replace("module core.collections.deque;", &format!("module {owner};"));
        let mut ast = Parser::new(&source).parse_module().expect("production Deque grammar");
        ast.items.retain(|item| match &item.kind {
            ItemKind::Module(_) => true,
            ItemKind::Type(decl) => decl.name.as_str() == "Deque",
            _ => false,
        });
        wire(&VbcCodegen::with_config(CodegenConfig::new(owner)).compile_module(&ast).unwrap())
    };
    let canonical = declaration(RING);
    let foreign = declaration("foreign.collections");
    let check = |module: &VbcModule, owner: &str| {
        let record = module.types.iter().find(|ty|
            ty.origin_module.and_then(|origin| module.get_string(origin)) == Some(owner)
                && module.get_string(ty.name).and_then(|name| name.rsplit('.').next()) == Some("Deque")
        ).expect("declaring owner survives the wire");
        assert_eq!(record.id == TypeId::DEQUE, owner == RING, "{owner}");
    };
    check(&canonical, RING);
    check(&foreign, "foreign.collections");
    for order in [[&canonical, &foreign], [&foreign, &canonical]] {
        let reloaded = wire(&import(&order));
        check(&reloaded, RING);
        check(&reloaded, "foreign.collections");
    }
}

fn declaration(owner: &str) -> VbcModule {
    declaration_with_protocol(owner, "")
}

fn declaration_ast(owner: &str, protocol: &str) -> verum_ast::Module {
    // Keep the exact production record and module declaration. Only the
    // negative twins change the declaring module; the test methods are local.
    let source = TEXT_SOURCE.replace("module core.text.text;", &format!("module {owner};"));
    let mut ast = Parser::new(&source)
        .parse_module()
        .expect("parse production Text");
    ast.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Type(declaration) => declaration.name.name.as_str() == "Text",
        _ => false,
    });
    // Bare Text is primitive syntax. Select foreign nominal twins by their
    // declaration path, keeping the ordinary implementation on the real Text.
    let target = if owner == OWNER { "Text".to_owned() } else { format!("{owner}.Text") };
    let methods = Parser::new(&format!(
        "implement {target} {{ public fn archive_marker(&self) -> Int {{ 37 }} \
         public fn archive_empty(&self) -> Unit {{}} }}",
    ))
    .parse_module()
    .expect("parse declared method controls");
    ast.items.extend(methods.items);
    ast.items.extend(
        Parser::new(protocol)
            .parse_module()
            .expect("parse record protocol")
            .items,
    );
    ast
}

fn declaration_with_protocol(owner: &str, protocol: &str) -> VbcModule {
    let module = VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&declaration_ast(owner, protocol))
        .expect("compile production Text declaration");
    let record = text(&module, Some(owner));
    assert_eq!(record.kind, TypeKind::Record);
    let fields: List<_> = record
        .fields
        .iter()
        .map(|field| module.get_string(field.name).unwrap())
        .collect();
    assert_eq!(fields.as_slice(), &["ptr", "len", "cap"]);
    module
}

fn text<'a>(module: &'a VbcModule, owner: Maybe<&str>) -> &'a TypeDescriptor {
    module
        .types
        .iter()
        .find(|ty| {
            module.get_string(ty.name) == Some("Text")
                && ty.origin_module.and_then(|id| module.get_string(id)) == owner
        })
        .expect("exact declaring Text descriptor")
}

fn method<'a>(
    module: &'a VbcModule, parent: TypeId, owner: &str, member: &str,
) -> &'a FunctionDescriptor {
    let name = format!("{owner}.{member}");
    let function = module.functions.iter()
        .find(|function| module.get_string(function.name) == Some(name.as_str()))
        .unwrap_or_else(|| panic!("missing owned method {name}"));
    assert_eq!(function.parent_type, Some(parent), "{name}");
    assert_eq!(function.source_receiver, Some(verum_vbc::types::TypeRef::Concrete(parent)), "{name}");
    function
}

fn import_codegen(sources: &[&VbcModule]) -> VbcCodegen {
    let mut config = CodegenConfig::new("consumer");
    config.strict_codegen = true;
    let mut codegen = VbcCodegen::with_config(config);
    for source in sources {
        codegen.import_archive_module_types(source);
    }
    for (index, source) in sources.iter().enumerate() {
        let remap = source
            .functions
            .iter()
            .enumerate()
            .map(|(offset, function)| {
                (
                    function.id.0,
                    FunctionId(4000 + index as u32 * 1000 + offset as u32),
                )
            })
            .collect();
        codegen.merge_archive_function_bodies(source, &remap);
    }
    codegen
}

fn import(sources: &[&VbcModule]) -> VbcModule {
    import_codegen(sources)
        .finalize_module_from_state()
        .expect("finalize imported bodies")
}

fn assert_canonical(module: &VbcModule) {
    let record = text(module, Some(OWNER));
    assert_eq!(
        record.id,
        TypeId::TEXT,
        "canonical Text must agree with the runtime carrier"
    );
    let body = method(module, TypeId::TEXT, OWNER, "Text.archive_marker");
    assert!(body.has_source_body && body.bytecode_length > 0);
    let empty = method(module, TypeId::TEXT, OWNER, "Text.archive_empty");
    assert!(
        empty.has_source_body && empty.bytecode_length > 0,
        "a real empty method retains source-body authority"
    );
}

#[test]
fn parsed_canonical_text_record_and_methods_keep_runtime_identity_after_import() {
    let source = declaration(OWNER);
    // Source-local IDs are free to differ from the consumer runtime ABI.
    for source in [&source, &wire(&source)] {
        let imported = import(&[source]);
        assert_canonical(&imported);
        assert_canonical(&wire(&imported));
    }
}

#[test]
fn repeated_canonical_import_is_idempotent() {
    let source = wire(&declaration(OWNER));
    let imported = import(&[&source, &source]);
    assert_canonical(&imported);
    assert_eq!(
        imported
            .types
            .iter()
            .filter(|ty| {
                ty.origin_module.and_then(|id| imported.get_string(id)) == Some(OWNER)
                    && imported.get_string(ty.name) == Some("Text")
            })
            .count(),
        1
    );
}

fn paired(reverse: bool) {
    let canonical = wire(&declaration(OWNER));
    let foreign = wire(&declaration("foreign.text"));
    let sources = if reverse {
        [&foreign, &canonical]
    } else {
        [&canonical, &foreign]
    };
    let imported = wire(&import(&sources));
    assert_canonical(&imported);
    let foreign_id = text(&imported, Some("foreign.text")).id;
    assert_ne!(
        foreign_id,
        TypeId::TEXT,
        "same spelling does not establish the runtime declaration"
    );
    assert!(method(&imported, foreign_id, "foreign.text", "Text.archive_marker").has_source_body);
}

#[test]
fn canonical_then_foreign_same_leaf_keeps_both_owners() {
    paired(false);
}

#[test]
fn foreign_then_canonical_same_leaf_keeps_both_owners() {
    paired(true);
}

#[test]
fn foreign_record_alone_cannot_claim_reserved_text_identity() {
    let source = wire(&declaration("foreign.text"));
    let imported = wire(&import(&[&source]));
    assert_ne!(text(&imported, Some("foreign.text")).id, TypeId::TEXT);
}

#[test]
fn bundle_name_without_declaring_owner_cannot_authorize_text_identity() {
    let mut source = wire(&declaration(OWNER));
    source.name = "core.text".into();
    source
        .types
        .iter_mut()
        .for_each(|ty| ty.origin_module = None);
    let imported = wire(&import(&[&source]));
    // Missing origins inherit the named bundle for lexical lookup only.
    // That fallback cannot claim the reserved identity of core.text.text.
    assert_ne!(text(&imported, Some("core.text")).id, TypeId::TEXT);
}

#[test]
fn archive_bundle_spelling_is_not_the_text_declaring_owner() {
    let source = wire(&declaration("core.text"));
    let imported = wire(&import(&[&source]));
    assert_ne!(text(&imported, Some("core.text")).id, TypeId::TEXT);
}

#[test]
fn bootstrap_dependency_keeps_canonical_text_identity() {
    let source = wire(&declaration(OWNER));
    let ast = Parser::new(
        "module consumer; mount core.text.text.Text; public fn relay(value: Text) -> Text { value }",
    )
    .parse_module()
    .expect("parse exact-owner bootstrap consumer");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    assert_eq!(
        codegen
            .import_bootstrap_nominal_dependencies(&[&ast], &[&source])
            .expect("import declared bootstrap dependency"),
        1
    );
    codegen
        .collect_unit_declarations(&[&ast])
        .expect("collect bootstrap consumer");
    let imported = codegen
        .compile_function_bodies(&ast)
        .expect("compile bootstrap consumer");
    let record = text(&imported, Some(OWNER));
    assert_eq!(record.id, TypeId::TEXT);
    let relay = imported
        .functions
        .iter()
        .find(|function| {
            matches!(
                imported.get_string(function.name),
                Some("relay" | "consumer.relay")
            )
        })
        .expect("exact consumer function");
    assert_eq!(
        relay.return_type,
        verum_vbc::types::TypeRef::Concrete(TypeId::TEXT)
    );
    assert_eq!(
        relay.params[0].type_ref,
        verum_vbc::types::TypeRef::Concrete(TypeId::TEXT)
    );
    assert_eq!(text(&wire(&imported), Some(OWNER)).id, TypeId::TEXT);
}

fn strict_codegen(name: &str) -> VbcCodegen {
    let mut config = CodegenConfig::new(name);
    config.strict_codegen = true;
    VbcCodegen::with_config(config)
}

const LOCAL_PROTOCOL: &str = "type DeclaredOnly is protocol { type Output; }; \
    implement DeclaredOnly for Text { type Output = Int; }";
const EXTENSION_SOURCE: &str = "module text_extension; type ExtensionOnly is protocol { type Output; }; \
    implement ExtensionOnly for Text { type Output = Byte; }";

fn extension() -> VbcModule {
    let ast = Parser::new(EXTENSION_SOURCE)
        .parse_module()
        .expect("parse Text extension");
    let module = VbcCodegen::with_config(CodegenConfig::new("text_extension"))
        .compile_module(&ast)
        .expect("compile scalar implementation carrier");
    let carrier = text(&module, Some("text_extension"));
    assert_eq!(carrier.kind, TypeKind::Primitive);
    assert_eq!(carrier.id, TypeId::TEXT);
    assert_eq!(carrier.protocols.len(), 1);
    module
}

fn assert_record_and_extensions(module: &VbcModule) {
    let record = text(module, Some(OWNER));
    assert_eq!(record.id, TypeId::TEXT);
    assert_eq!(record.kind, TypeKind::Record);
    let source = declaration_with_protocol(OWNER, LOCAL_PROTOCOL);
    let original = text(&source, Some(OWNER));
    assert_eq!(record.declared_layout, original.declared_layout);
    assert_eq!(record.resource_discipline, original.resource_discipline);
    assert_eq!(record.visibility, original.visibility);
    assert_eq!(
        (record.size, record.alignment),
        (original.size, original.alignment)
    );
    for (field, source_field) in record.fields.iter().zip(&original.fields) {
        assert_eq!(field.type_ref, source_field.type_ref);
        assert_eq!(field.visibility, source_field.visibility);
        assert_eq!(field.declared_visibility, source_field.declared_visibility);
    }
    let fields: List<_> = record
        .fields
        .iter()
        .map(|field| module.get_string(field.name).unwrap())
        .collect();
    assert_eq!(fields.as_slice(), &["ptr", "len", "cap"]);
    assert_eq!(
        module
            .types
            .iter()
            .filter(|ty| ty.id == TypeId::TEXT)
            .count(),
        1,
        "one authoritative runtime Text descriptor before and after the wire boundary"
    );
    let mut protocols: List<Text> = record
        .protocols
        .iter()
        .map(|implementation| {
            let protocol = module
                .get_type(TypeId(implementation.protocol.0))
                .expect("remapped protocol descriptor");
            let name = module.get_string(protocol.name).expect("protocol name");
            assert_eq!(implementation.associated_types.len(), 1);
            let (binding, value) = &implementation.associated_types[0];
            assert_eq!(module.get_string(*binding), Some("Output"));
            let expected = if name == "DeclaredOnly" {
                TypeId::INT
            } else {
                TypeId::BYTE
            };
            assert_eq!(*value, verum_vbc::types::TypeRef::Concrete(expected));
            name.into()
        })
        .collect();
    protocols.sort();
    assert_eq!(
        protocols.as_slice(),
        &[Text::from("DeclaredOnly"), Text::from("ExtensionOnly")]
    );
}

fn record_and_carrier(reverse: bool) {
    let declaration = declaration_with_protocol(OWNER, LOCAL_PROTOCOL);
    let carrier = extension();
    for (record, carrier) in [
        (&declaration, &carrier),
        (&wire(&declaration), &wire(&carrier)),
    ] {
        let mut codegen = if reverse {
            import_codegen(&[carrier, record])
        } else {
            import_codegen(&[record, carrier])
        };
        let imported = codegen
            .finalize_module()
            .expect("strict runtime finalization");
        assert!(codegen.verify_global_type_table_consistency().is_clean());
        assert_canonical(&imported);
        assert_record_and_extensions(&imported);
        assert_record_and_extensions(&wire(&imported));
    }
}

#[test]
fn canonical_record_then_primitive_extension_preserves_one_record_and_all_protocols() {
    record_and_carrier(false);
}

#[test]
fn primitive_extension_then_canonical_record_preserves_all_protocols() {
    record_and_carrier(true);
}

#[test]
fn source_extension_attaches_to_an_imported_canonical_record() {
    let source = wire(&declaration_with_protocol(OWNER, LOCAL_PROTOCOL));
    let ast = Parser::new(EXTENSION_SOURCE)
        .parse_module()
        .expect("parse source attachment");
    let mut codegen = strict_codegen("text_extension");
    codegen.import_archive_module_types(&source);
    codegen
        .collect_unit_declarations(&[&ast])
        .expect("collect Text implementation");
    let before = codegen
        .compile_function_bodies(&ast)
        .expect("compile source attachment");
    assert_record_and_extensions(&before);
    let module = codegen
        .finalize_module()
        .expect("strict source attachment finalization");
    assert_record_and_extensions(&module);
    assert_record_and_extensions(&wire(&module));
}

fn bootstrap_and_carrier(carrier_first: bool) {
    let source = wire(&declaration_with_protocol(OWNER, LOCAL_PROTOCOL));
    let carrier = wire(&extension());
    let ast = Parser::new(
        "module consumer; mount core.text.text.Text; public fn relay(value: Text) -> Text { value }"
    ).parse_module().expect("parse bootstrap declaration consumer");
    let mut codegen = strict_codegen("consumer");
    if carrier_first {
        codegen.import_archive_module_types(&carrier);
    }
    codegen
        .import_bootstrap_nominal_dependencies(&[&ast], &[&source])
        .expect("import canonical bootstrap dependency");
    if !carrier_first {
        codegen.import_archive_module_types(&carrier);
    }
    codegen
        .collect_unit_declarations(&[&ast])
        .expect("collect bootstrap consumer");
    let before = codegen
        .compile_function_bodies(&ast)
        .expect("compile bootstrap coexistence");
    assert_record_and_extensions(&before);
    let module = codegen
        .finalize_module()
        .expect("strict bootstrap coexistence finalization");
    assert_record_and_extensions(&module);
    assert_record_and_extensions(&wire(&module));
}

#[test]
fn bootstrap_record_then_primitive_extension_preserves_one_descriptor() {
    bootstrap_and_carrier(false);
}

#[test]
fn primitive_extension_then_bootstrap_record_preserves_all_protocols() {
    bootstrap_and_carrier(true);
}

#[test]
fn later_bootstrap_carrier_preserves_record_authority_and_resolved_drop_glue() {
    let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    canonical_drop::initialize(&mut producer);
    let source = wire(&producer.compile_additional_module(&declaration_ast(OWNER,
        "mount core.base.protocols.Drop; implement Drop for Text { fn drop(&mut self) {} }"
    )).expect("compile declared Drop body"));
    assert!(
        text(&source, Some(OWNER)).drop_fn.is_some(),
        "source has declared Drop glue"
    );
    let carrier = wire(&extension());
    let record_ast = Parser::new("module consumer; mount core.text.text.Text;")
        .parse_module()
        .expect("parse record bootstrap mount");
    let carrier_ast = Parser::new("module consumer; mount text_extension.Text;")
        .parse_module()
        .expect("parse carrier bootstrap mount");
    let mut codegen = strict_codegen("consumer");
    // Bootstrap resolves source glue through the real declaration registry.
    codegen.import_functions(&producer.export_functions());
    codegen
        .import_bootstrap_nominal_dependencies(&[&record_ast], &[&source])
        .expect("import declared record with drop glue");
    let remap = source
        .functions
        .iter()
        .map(|function| {
            let qualified = source
                .get_string(function.name)
                .expect("source function name");
            assert!(qualified.starts_with("core.text.text.Text."), "{qualified}");
            let info = codegen
                .ctx_mut()
                .lookup_function(qualified)
                .expect("declared source registry identity");
            (function.id.0, info.id)
        })
        .collect();
    codegen.merge_archive_function_bodies(&source, &remap);
    let before = codegen
        .finalize_module_from_state()
        .expect("record snapshot");
    let before_record = text(&before, Some(OWNER));
    assert!(
        before_record.drop_fn.is_some(),
        "fixture has resolved declared drop glue"
    );
    codegen
        .import_bootstrap_nominal_dependencies(&[&carrier_ast], &[&carrier])
        .expect("import later scalar carrier");
    let after = wire(
        &codegen
            .finalize_module()
            .expect("finalize late bootstrap import"),
    );
    let record = text(&after, Some(OWNER));
    assert_eq!(record.kind, TypeKind::Record);
    assert_eq!(record.drop_fn, before_record.drop_fn);
    assert_eq!(record.clone_fn, before_record.clone_fn);
    assert_eq!(record.fields.len(), 3);
    assert_eq!(record.declared_layout, before_record.declared_layout);
    let mut names: List<Text> = record
        .protocols
        .iter()
        .map(|implementation| {
            let protocol = after
                .get_type(TypeId(implementation.protocol.0))
                .expect("carried protocol");
            let name = after.get_string(protocol.name).expect("protocol name");
            if name == "ExtensionOnly" {
                assert_eq!(implementation.associated_types.len(), 1);
                assert_eq!(
                    after.get_string(implementation.associated_types[0].0),
                    Some("Output")
                );
                assert_eq!(
                    implementation.associated_types[0].1,
                    verum_vbc::types::TypeRef::Concrete(TypeId::BYTE)
                );
            }
            name.into()
        })
        .collect();
    names.sort();
    assert_eq!(
        names.as_slice(),
        &[Text::from("Drop"), Text::from("ExtensionOnly")]
    );
    assert_eq!(
        after
            .types
            .iter()
            .filter(|ty| ty.id == TypeId::TEXT)
            .count(),
        1
    );
}

fn glue_carrier() -> VbcModule {
    let source = format!(
        "{EXTENSION_SOURCE} mount core.base.protocols.Drop; \
        implement Drop for Text {{ fn drop(&mut self) {{}} }}"
    );
    let ast = Parser::new(&source)
        .parse_module()
        .expect("parse real carrier Drop");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("text_extension"));
    canonical_drop::initialize(&mut codegen);
    let module = wire(&codegen.compile_additional_module(&ast).expect("compile glue-bearing carrier"));
    assert!(
        text(&module, Some("text_extension")).drop_fn.is_some(),
        "raw carrier claims real source glue"
    );
    module
}

fn conflicting_glue(reverse: bool, bootstrap: bool) {
    let record = wire(&declaration(OWNER));
    let carrier = glue_carrier();
    let mut codegen = strict_codegen("consumer");
    if bootstrap {
        // Deliberately do not import the producer function registry. An
        // unresolved original glue ID must not become proof of its absence.
        let record_ast = Parser::new("module consumer; mount core.text.text.Text;")
            .parse_module()
            .unwrap();
        let carrier_ast = Parser::new("module consumer; mount text_extension.Text;")
            .parse_module()
            .unwrap();
        let sequence = if reverse {
            [(&carrier_ast, &carrier), (&record_ast, &record)]
        } else {
            [(&record_ast, &record), (&carrier_ast, &carrier)]
        };
        for (ast, source) in sequence {
            codegen
                .import_bootstrap_nominal_dependencies(&[ast], &[source])
                .expect("bootstrap raw claim");
        }
    } else {
        let sequence = if reverse {
            [&carrier, &record]
        } else {
            [&record, &carrier]
        };
        for source in sequence {
            codegen.import_archive_module_types(source);
        }
    }
    let error = codegen
        .finalize_module()
        .expect_err("independent raw glue is not implementation-only");
    assert!(error.to_string().contains("duplicate TypeId(4)"), "{error}");
}

#[test]
fn raw_glue_carrier_then_canonical_record_remains_a_conflict() {
    conflicting_glue(true, false);
}
#[test]
fn canonical_record_then_raw_glue_carrier_remains_a_conflict() {
    conflicting_glue(false, false);
}
#[test]
fn unresolved_bootstrap_glue_then_canonical_record_remains_a_conflict() {
    conflicting_glue(true, true);
}
#[test]
fn canonical_record_then_unresolved_bootstrap_glue_remains_a_conflict() {
    conflicting_glue(false, true);
}

#[test]
fn carrier_eligibility_survives_finalize_and_clears_on_codegen_reset() {
    let record = wire(&declaration_with_protocol(OWNER, LOCAL_PROTOCOL));
    let bad_carrier = glue_carrier();
    let carrier = wire(&extension());
    let mut codegen = strict_codegen("consumer");
    codegen.import_archive_module_types(&bad_carrier);
    // The take/rebuild at finalization must retain the original denial.
    codegen
        .finalize_module()
        .expect("one carrier alone has no collision");
    codegen.import_archive_module_types(&record);
    assert!(
        codegen.finalize_module().is_err(),
        "finalization lost raw eligibility"
    );
    let empty = Parser::new("module consumer; public fn noop() {}")
        .parse_module()
        .unwrap();
    codegen
        .compile_module(&empty)
        .expect("new compilation resets descriptor state");
    for source in [&carrier, &record] {
        codegen.import_archive_module_types(source);
    }
    let output = codegen
        .finalize_module()
        .expect("old slot denial must not poison a new compilation");
    assert_record_and_extensions(&output);
    let again = codegen
        .finalize_module()
        .expect("repeated runtime finalization");
    assert_record_and_extensions(&again);
}

#[test]
fn bootstrap_reimport_preserves_qualified_text_carrier_references() {
    let source = wire(&declaration(OWNER));
    let relay = Parser::new(
        "module relay; mount core.text.text.Text as RuntimeText; \
         type Text is { tag: Int }; public type Message is { body: RuntimeText };",
    ).parse_module().unwrap();
    let mut first = VbcCodegen::with_config(CodegenConfig::new("relay"));
    first.import_bootstrap_nominal_dependencies(&[&relay], &[&source]).unwrap();
    first.collect_unit_declarations(&[&relay]).unwrap();
    let relay = wire(&first.compile_function_bodies(&relay).unwrap());
    assert!(relay.types.iter().any(|ty| ty.id == TypeId::TEXT
        && relay.strings.get(ty.name) == Some("core.text.text.Text")));

    let consumer = Parser::new(
        "module consumer; mount relay.Message; fn accept(value: Message) -> Int { 1 }",
    ).parse_module().unwrap();
    let mut second = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    second.import_bootstrap_nominal_dependencies(&[&consumer], &[&relay]).unwrap();
    second.collect_unit_declarations(&[&consumer]).unwrap();
    let imported = wire(&second.compile_function_bodies(&consumer).unwrap());
    let message = imported.types.iter().find(|ty|
        imported.strings.get(ty.name) == Some("Message")).unwrap();
    assert_eq!(message.fields[0].type_ref,
        verum_vbc::types::TypeRef::Concrete(TypeId::TEXT));
    assert!(imported.get_type(TypeId::TEXT).is_some());

    let mut third = VbcCodegen::with_config(CodegenConfig::new("third"));
    third.import_bootstrap_nominal_dependencies(&[&consumer], &[&imported])
        .expect("reimport must not encounter a dangling carrier reference");
}
