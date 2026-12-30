use super::{ImportedSignature, apply_function_signatures_indexed};
use crate::codegen::{CodegenConfig, FunctionInfo, FunctionRegistry, VbcCodegen};
use std::sync::Arc;
use verum_common::{List, Map, Text};
use verum_fast_parser::Parser;

#[test]
fn signature_batch_matches_ordered_replay_on_a_shared_registry() {
    let source = Parser::new(
        "module replay; fn first()->Int { 7 } fn second()->Bool { true } fn untouched()->Text { \"x\" }",
    ).parse_module().expect("source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("replay"));
    cg.compile_module(&source).expect("source signatures");
    let exports = cg.export_functions();
    let declarations = [
        exports["replay.first"].clone(),
        exports["replay.second"].clone(),
        exports["replay.untouched"].clone(),
    ];
    let mut original = Map::new();
    for index in 0..4096 {
        original.insert(
            Text::from(format!("alias_{index}")),
            declarations[index % 3].clone(),
        );
    }
    let mut updates = List::new();
    for index in 0..512 {
        let declaration = &declarations[index % 2];
        let result = declaration.return_type.clone().expect("declared return");
        // Optional archive yield facts exercise both setting and clearing the
        // carrier, independently of source generator inference.
        let yielded = (index % 4 < 2).then(|| result.clone());
        let callable = (index % 4 < 2)
            .then(|| declaration.callable_signature.clone())
            .flatten();
        let name = callable
            .as_ref()
            .and_then(|_| declaration.return_type_name.clone());
        updates.push((declaration.id, (result, yielded, callable, name)));
    }
    let mut expected = original.clone();
    let mut old_visits = 0;
    // The previous production algorithm is the reference, including repeated
    // IDs and a later None replacing an earlier Some yield fact.
    for (id, (result, yielded, callable, name)) in &updates {
        for info in expected.values_mut() {
            old_visits += 1;
            if info.id == *id {
                info.return_type = Some(result.clone());
                info.yield_type = yielded.clone();
                info.callable_signature = callable.clone();
                if let Some(name) = name {
                    info.return_type_name = Some(name.clone());
                    info.return_type_inner = None;
                }
            }
        }
    }
    let mut signatures = Map::new();
    for (id, (result, yielded, callable, name)) in updates.iter() {
        signatures.insert(
            *id,
            ImportedSignature {
                result: result.clone(),
                yielded: yielded.clone(),
                callable: callable.clone(),
                result_name: name.clone(),
                intrinsic_name: None,
                parameter_names: List::new(),
            },
        );
    }
    // Run the actual production update against a frozen base. Aliases of
    // the third declaration must stay borrowed, including on an empty batch.
    let mut base: FunctionRegistry = original
        .into_iter()
        .map(|(name, info)| (name.to_string(), info))
        .collect();
    base.prepare_shared_base();
    let shared = Arc::new(base);
    let mut live = FunctionRegistry::with_base(Arc::clone(&shared));
    apply_function_signatures_indexed(&mut live, Map::new());
    assert!(
        shared
            .iter()
            .all(|(key, info)| std::ptr::eq(info, &live[key]))
    );
    apply_function_signatures_indexed(&mut live, signatures);
    assert_eq!(old_visits, live.len() * updates.len());
    for (alias, before) in &expected {
        let after = &live[alias.as_str()];
        assert_eq!(after.id, before.id, "{alias}");
        assert_eq!(after.return_type, before.return_type, "{alias}");
        assert_eq!(after.yield_type, before.yield_type, "{alias}");
        assert_eq!(
            after.callable_signature, before.callable_signature,
            "{alias}"
        );
        assert_eq!(after.return_type_name, before.return_type_name, "{alias}");
        assert_eq!(after.return_type_inner, before.return_type_inner, "{alias}");
        if after.id == declarations[2].id {
            assert!(std::ptr::eq(after, &shared[alias.as_str()]));
        }
    }
}

#[test]
fn an_import_transfers_its_storage_once_and_keeps_aliases_independent() {
    use crate::module::FunctionId;
    use crate::types::{TypeId, TypeRef};

    for count in [1, 3] {
        let id = FunctionId(29);
        let mut registry = FunctionRegistry::default();
        for i in 0..count {
            registry.insert(
                format!("alias_{i}"),
                FunctionInfo {
                    id,
                    ..Default::default()
                },
            );
        }
        let mut parameters = List::new();
        parameters.push("argument".to_owned());
        let buffer = parameters.as_slice().as_ptr();
        let mut signatures = Map::new();
        signatures.insert(
            id,
            ImportedSignature {
                result: TypeRef::Concrete(TypeId::I64),
                yielded: None,
                callable: None,
                result_name: None,
                intrinsic_name: None,
                parameter_names: parameters,
            },
        );
        apply_function_signatures_indexed(&mut registry, signatures);
        let aliases = registry.entries_for_id(id);
        assert_eq!(aliases.len(), count);
        assert_eq!(
            aliases
                .iter()
                .filter(|(_, info)| info.param_names.as_ptr() == buffer)
                .count(),
            1
        );
        for (_, info) in aliases {
            assert_eq!(info.param_names, ["argument"]);
            assert_eq!(info.param_count, 1);
        }
        registry.get_mut("alias_0").unwrap().param_names[0].clear();
        if count > 1 {
            assert_eq!(registry["alias_1"].param_names, ["argument"]);
        }
    }
}

#[test]
fn signature_transfer_follows_live_aliases_and_keeps_existing_intrinsics() {
    use crate::module::FunctionId;
    use crate::types::{TypeId, TypeRef};

    let id = FunctionId(17);
    let other = FunctionId(18);
    let declaration = |id| FunctionInfo {
        id,
        return_type_name: Some("List".into()),
        return_type_inner: Some(["Bool".to_owned()].into()),
        yield_type: Some(TypeRef::Concrete(TypeId::BOOL)),
        ..Default::default()
    };
    let mut base = FunctionRegistry::default();
    for key in ["visible", "removed", "shadow", "leaving"] {
        base.insert(key.into(), declaration(id));
    }
    base.insert("joining".into(), declaration(other));
    base.prepare_shared_base();
    let shared = Arc::new(base);
    let mut live = FunctionRegistry::with_base(Arc::clone(&shared));
    live.remove("removed").unwrap();
    live.insert("shadow".into(), declaration(other));
    live.get_mut("leaving").unwrap().id = other;
    live.get_mut("joining").unwrap().id = id;
    let mut local = declaration(id);
    local.intrinsic_name = Some("local".into());
    live.insert("local".into(), local);

    let mut signatures = Map::new();
    signatures.insert(
        id,
        ImportedSignature {
            result: TypeRef::Concrete(TypeId::I64),
            yielded: None,
            callable: None,
            result_name: Some("Int".into()),
            intrinsic_name: Some("imported".into()),
            parameter_names: List::from_iter(["argument".into()]),
        },
    );
    apply_function_signatures_indexed(&mut live, signatures);

    assert!(live.get("removed").is_none());
    assert_eq!(live.entries_for_id(id).len(), 3);
    for key in ["visible", "joining", "local"] {
        let info = &live[key];
        assert_eq!(info.id, id);
        assert_eq!(info.param_names, ["argument"]);
        assert_eq!(info.return_type_name.as_deref(), Some("Int"));
        assert!(info.return_type_inner.is_none());
        assert!(info.yield_type.is_none());
        let intrinsic = if key == "local" { "local" } else { "imported" };
        assert_eq!(info.intrinsic_name.as_deref(), Some(intrinsic));
    }
    for key in ["leaving", "shadow"] {
        let info = &live[key];
        assert_eq!(info.id, other);
        assert_eq!(info.return_type_name.as_deref(), Some("List"));
        assert!(info.return_type_inner.is_some());
        assert!(info.intrinsic_name.is_none());
    }
    assert!(shared.values().all(|info| info.param_names.is_empty()));
    assert_eq!(shared["joining"].id, other);
    assert_eq!(shared["leaving"].id, id);
}

#[test]
fn imported_protocol_slots_require_the_explicit_source_member() {
    let source = Parser::new(
        r#"
        module measure;
        type Measure<T> is protocol { fn measure(value: T) -> Int; };
        type Score is { n: Int };
        implement Measure<Int> for Score { fn measure(value: Int) -> Int { value } }
        implement Measure<Bool> for Score { fn measure(value: Bool) -> Int { 81 } }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("measure"));
    let module = producer.collect_declaration_interface(&[&source]).unwrap();
    let score = module
        .types
        .iter()
        .find(|d| module.strings.get(d.name) == Some("Score"))
        .unwrap();
    assert_eq!(score.protocols.len(), 2);
    let mut registry = producer.export_functions();
    for info in registry.values_mut() {
        info.id = crate::module::FunctionId(info.id.0 + 10000);
    }
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    consumer.import_functions(&registry);
    for (index, row) in score.protocols.iter().enumerate() {
        let slots = consumer.import_protocol_slots(&module, score, row).unwrap();
        assert_eq!(slots, [row.methods[0] + 10000]);
        let mut swapped = row.clone();
        swapped.methods = score.protocols[1 - index].methods.clone();
        assert!(
            consumer
                .import_protocol_slots(&module, score, &swapped)
                .unwrap()
                .is_empty()
        );
    }
}
