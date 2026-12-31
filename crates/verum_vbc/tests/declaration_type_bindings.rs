//! Lexical imports are part of an archived declaration's meaning.
use verum_common::{OrderedMap, Text};
use verum_vbc::{
    deserialize::deserialize_module,
    module::VbcModule,
    serialize::{serialize_archive_member, serialize_module},
};

#[test]
fn scopes_roundtrip_without_other_extension_records() {
    let mut module = VbcModule::new("api".into());
    module.declaration_type_bindings.insert(
        "api".into(),
        OrderedMap::from_iter([
            ("Renamed".into(), Some("hidden.owner.Token".into())),
            ("ns".into(), Some("hidden.namespace".into())),
            ("Ambiguous".into(), None),
        ]),
    );
    module
        .declaration_type_bindings
        .insert("empty.scope".into(), OrderedMap::new());
    for bytes in [
        serialize_module(&module).unwrap(),
        serialize_archive_member(&module).unwrap(),
    ] {
        let decoded = deserialize_module(&bytes).unwrap();
        assert!(decoded.header.version_minor >= 32);
        assert_eq!(
            decoded.declaration_type_bindings,
            module.declaration_type_bindings
        );
        assert!(decoded.mount_aliases.is_empty());
        assert!(decoded.cfg_keys.is_empty());
    }
}

#[test]
fn duplicate_lexical_bindings_are_rejected_without_last_writer_wins() {
    let mut module = VbcModule::new("api".into());
    module.declaration_type_bindings.insert(
        "api".into(),
        OrderedMap::from_iter([
            ("first".into(), Some("left.Token".into())),
            ("other".into(), Some("right.Token".into())),
        ]),
    );
    let mut bytes = serialize_module(&module).unwrap();
    let position = bytes
        .windows(b"\"other\"".len())
        .position(|window| window == b"\"other\"")
        .unwrap();
    bytes[position..position + 7].copy_from_slice(b"\"first\"");
    let error = deserialize_module(&bytes).unwrap_err().to_string();
    assert!(error.contains("duplicate lexical binding"), "{error}");
}

#[test]
fn oversized_and_empty_scope_names_cannot_be_published() {
    let mut module = VbcModule::new("api".into());
    module
        .declaration_type_bindings
        .insert(Text::new(), OrderedMap::new());
    assert!(serialize_module(&module).is_err());
    module.declaration_type_bindings.clear();
    module.declaration_type_bindings.insert(
        "api".into(),
        OrderedMap::from_iter([("Token".into(), Some("a".repeat(4 * 1024 * 1024).into()))]),
    );
    assert!(serialize_module(&module).is_err());
}

#[test]
fn wire_refuses_an_unclaimed_root_and_repeated_owners() {
    let mut module = VbcModule::new("api".into());
    module
        .declaration_type_bindings
        .insert("a".into(), OrderedMap::new());
    module
        .declaration_type_bindings
        .insert("b".into(), OrderedMap::new());
    let bytes = serialize_module(&module).unwrap();
    let tag = br#""b","#;
    let start = bytes
        .windows(tag.len())
        .position(|chunk| chunk == tag)
        .unwrap();
    for (replacement, expected) in [
        (br#""", "#, "empty declaration owner"),
        (br#""a","#, "duplicate declaration owner"),
        (br#"".","#, "malformed declaration owner"),
    ] {
        let mut altered = bytes.clone();
        altered[start..start + tag.len()].copy_from_slice(replacement);
        let error = deserialize_module(&altered).unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }
}

#[cfg(feature = "codegen")]
mod codegen {
    use super::*;
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

    fn interface(source: &str) -> VbcModule {
        let ast = Parser::new(source).parse_module().unwrap();
        VbcCodegen::with_config(CodegenConfig::new("api"))
            .collect_declaration_interface(&[&ast])
            .unwrap()
    }

    #[test]
    fn anonymous_root_scope_requires_a_retained_owner_and_replays_without_rebinding() {
        let ast = Parser::new("mount left.Token as Local; public type Carrier is { value: Type };")
            .parse_module()
            .unwrap();
        let original = VbcCodegen::new()
            .collect_declaration_interface(&[&ast])
            .unwrap();
        let root = Text::new();
        let scope = original.declaration_type_bindings.get(&root).unwrap();
        assert_eq!(
            scope.get(&Text::from("Local")),
            Some(&Some("left.Token".into()))
        );
        for bytes in [
            serialize_module(&original).unwrap(),
            serialize_archive_member(&original).unwrap(),
        ] {
            let decoded = deserialize_module(&bytes).unwrap();
            assert_eq!(decoded.declaration_type_bindings.get(&root), Some(scope));
            let mut absent = decoded.clone();
            absent.declaration_type_bindings.remove(&root);
            let mut changed = decoded.clone();
            changed
                .declaration_type_bindings
                .get_mut(&root)
                .unwrap()
                .insert("Local".into(), Some("right.Token".into()));
            for other in [&changed, &absent] {
                for (first, second) in [(&decoded, other), (other, &decoded)] {
                    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("consumer"));
                    consumer.import_archive_module_types(first);
                    consumer.import_archive_module_types(second);
                    let error = consumer
                        .finalize_module_from_state()
                        .unwrap_err()
                        .to_string();
                    assert!(
                        error.contains("conflicting lexical type bindings"),
                        "{error}"
                    );
                }
            }
        }
        let mut altered = original.clone();
        let malformed = altered.strings.intern("outer..inner");
        for origin in [None, Some(verum_vbc::types::StringId(u32::MAX)), Some(malformed)] {
            for ty in &mut altered.types {
                ty.origin_module = origin;
            }
            for function in &mut altered.functions {
                function.origin_module = origin;
            }
            assert!(serialize_module(&altered).is_err());
            let mut consumer = VbcCodegen::new();
            consumer.import_archive_module_types(&altered);
            assert!(consumer.finalize_module_from_state().is_err());
        }
    }

    #[test]
    fn private_renames_and_namespace_prefixes_belong_to_the_source_owner() {
        let module = interface(
            "module api; mount hidden.owner.Token as Renamed; mount hidden.space as ns; public type Carrier is { value: Type }; ",
        );
        let scope = module
            .declaration_type_bindings
            .get(&Text::from("api"))
            .unwrap();
        assert_eq!(
            scope.get(&Text::from("Renamed")).unwrap().as_deref(),
            Some("hidden.owner.Token")
        );
        assert_eq!(
            scope.get(&Text::from("ns")).unwrap().as_deref(),
            Some("hidden.space")
        );
        let bytes = serialize_module(&module).unwrap();
        assert_eq!(
            deserialize_module(&bytes)
                .unwrap()
                .declaration_type_bindings,
            module.declaration_type_bindings
        );
    }

    #[test]
    fn imported_and_completed_scopes_cannot_be_reinterpreted() {
        let source =
            "module api; mount left.Token as Local; public type Carrier is { value: Type };";
        let first = interface(source);
        let mut conflicting = first.clone();
        conflicting
            .declaration_type_bindings
            .get_mut(&Text::from("api"))
            .unwrap()
            .insert("Local".into(), Some("right.Token".into()));
        for (left, right) in [(&first, &conflicting), (&conflicting, &first)] {
            let mut consumer = VbcCodegen::with_config(CodegenConfig::new("consumer"));
            consumer.import_archive_module_types(left);
            consumer.import_archive_module_types(right);
            let error = consumer
                .finalize_module_from_state()
                .unwrap_err()
                .to_string();
            assert!(
                error.contains("conflicting lexical type bindings"),
                "{error}"
            );
        }
        let mut completion = VbcCodegen::with_config(CodegenConfig::new("api"));
        completion.import_archive_module_types(&first);
        let ast = Parser::new(source).parse_module().unwrap();
        assert_eq!(
            completion
                .collect_declaration_interface(&[&ast])
                .unwrap()
                .declaration_type_bindings,
            first.declaration_type_bindings
        );

        let mut changed = VbcCodegen::with_config(CodegenConfig::new("api"));
        changed.import_archive_module_types(&first);
        // Keep the declaration's spans identical, so the scope receipt itself
        // must reject this change rather than AST span inequality doing so.
        let ast = Parser::new(&source.replace("left.Token", "evil.Token"))
            .parse_module()
            .unwrap();
        let error = changed
            .collect_declaration_interface(&[&ast])
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("source completion changed lexical type bindings"),
            "{error}"
        );
    }
}

#[test]
fn large_shared_preludes_keep_distinct_source_environments() {
    // Merging dependencies repeats the same imports in many lexical scopes.
    // The target bytes alone exceed the entire extension record budget.
    let mut module = VbcModule::new("client".into());
    let mut prelude = OrderedMap::new();
    for index in 0..128 {
        prelude.insert(
            Text::from(format!("Name{index}")),
            Some(Text::from(format!(
                "library.public.declarations.Type{index:04}"
            ))),
        );
    }
    for owner in 0..1024 {
        let mut scope = prelude.clone();
        let target = match owner % 4 {
            0 => Some("left.Token".into()),
            1 => Some("right.Token".into()),
            2 => None,
            _ => {
                scope.remove(&Text::from("Name0"));
                None
            }
        };
        scope.insert("Local".into(), target);
        module
            .declaration_type_bindings
            .insert(format!("client.n{owner}").into(), scope);
    }
    module
        .declaration_type_bindings
        .insert("client.empty".into(), OrderedMap::new());
    let expected = &module.declaration_type_bindings;
    for bytes in [
        serialize_module(&module).unwrap(),
        serialize_archive_member(&module).unwrap(),
    ] {
        assert!(bytes.len() < 4 * 1024 * 1024);
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        assert_eq!(&decoded.declaration_type_bindings, expected);
        assert_eq!(serialize_module(&decoded).unwrap(), bytes);
        let mut earlier = bytes;
        earlier[6..8].copy_from_slice(&143_u16.to_le_bytes());
        wire_version::assert_retired(&earlier);
    }
}

#[test]
fn executable_dictionary_moves_last_uses_without_aliasing_earlier_scopes() {
    use verum_vbc::{interpreter::InterpreterImage, serialize::serialize_interpreter_cache};
    let mut module = VbcModule::new("app".into());
    let target = Text::from(format!("lib.{}", "Unit".repeat(6_000)));
    for (owner, visible) in [("a", true), ("b", false), ("c", true), ("d", false)] {
        let mut scope = OrderedMap::from_iter([
            ("Alias".into(), Some(target.clone())),
            ("Same".into(), visible.then(|| "lib.Token".into())),
        ]);
        if owner == "c" {
            scope.insert("OnlyHere".into(), Some("lib.Other".into()));
        }
        module.declaration_type_bindings.insert(owner.into(), scope);
    }
    let wire = serialize_interpreter_cache(&mut module).unwrap();
    // The repeated target alone exceeds the plain record threshold.
    assert!(wire.len() < 2 * target.len());
    let image = InterpreterImage::decode_cache(&wire).unwrap();
    let mut decoded = image.module().as_ref().clone();
    assert_eq!(
        decoded.declaration_type_bindings,
        module.declaration_type_bindings
    );
    assert_eq!(serialize_interpreter_cache(&mut decoded).unwrap(), wire);
    let scopes = &mut decoded.declaration_type_bindings;
    scopes.get_mut(&"d".into()).unwrap().clear();
    assert_eq!(
        scopes.get(&"a".into()).unwrap().get(&"Alias".into()),
        Some(&Some(target))
    );
    assert_eq!(
        scopes.get(&"b".into()).unwrap().get(&"Same".into()),
        Some(&None)
    );
    assert_eq!(
        scopes.get(&"b".into()).unwrap().get(&"OnlyHere".into()),
        None
    );
}

#[test]
fn small_and_unshared_tables_preserve_the_original_wire() {
    for size in [4, 80_000] {
        let value = "a".repeat(size);
        let mut module = VbcModule::new("api".into());
        module.declaration_type_bindings.insert(
            "api".into(),
            OrderedMap::from_iter([("Name".into(), Some(value.clone().into()))]),
        );
        let mut bytes = serialize_module(&module).unwrap();
        assert!(bytes.ends_with(format!(r#"[["api",[["Name","{value}"]]]]"#).as_bytes()));
        assert_eq!(
            deserialize_module(&bytes)
                .unwrap()
                .declaration_type_bindings,
            module.declaration_type_bindings
        );
        bytes[6..8].copy_from_slice(&143_u16.to_le_bytes());
        wire_version::assert_retired(&bytes);
    }
}

// Replace only the trailing binding record with another payload of exactly
// the same size, leaving header offsets and the record length intact.
fn forged_binding_error(payload: &str) -> Text {
    const EMPTY: &str = r#"[["a",[["x",""]]]]"#;
    let padding = "p".repeat(payload.len() - EMPTY.len());
    let mut module = VbcModule::new("api".into());
    module.declaration_type_bindings.insert(
        "a".into(),
        OrderedMap::from_iter([("x".into(), Some(padding.clone().into()))]),
    );
    let mut bytes = serialize_module(&module).unwrap();
    let original = format!(r#"[["a",[["x","{padding}"]]]]"#);
    assert!(bytes.ends_with(original.as_bytes()));
    let start = bytes.len() - payload.len();
    bytes[start..].copy_from_slice(payload.as_bytes());
    deserialize_module(&bytes)
        .expect_err("forged binding record")
        .to_string()
        .into()
}

#[test]
fn indexed_dictionary_never_takes_replay_counts_from_the_wire() {
    for record in [
        r#"{"entries":[["x","v",2]],"scopes":[["a",[0]],["b",[0]]]}"#,
        r#"{"entries":[{"spelling":["x",null],"remaining":1}],"scopes":[["a",[0]]]}"#,
    ] {
        let error = forged_binding_error(record);
        assert!(
            error.contains("declaration type bindings:"),
            "{record}: {error}"
        );
    }
}

#[test]
fn indexed_records_reject_unowned_or_ambiguous_evidence() {
    for (record, expected) in [
        // Repeated rows do not advance the first-use frontier.
        (
            r#"{"entries":[["a",null],["b",null],["c",null]],"scopes":[["s",[0]],["t",[0,2,1]]]}"#,
            "out-of-order dictionary reference",
        ),
        // Even an unseen dictionary suffix is checked before returning
        // an invalid index or unused entry. Escapes do not change identity.
        (
            r#"{"entries":[["n","x"],["\u006e","x"]],"scopes":[["s",[0,42]]]}"#,
            "duplicate dictionary entry",
        ),
        (
            r#"{"entries":[["n",null],["n",null]],"scopes":[]}"#,
            "duplicate dictionary entry",
        ),
        // Complete reference admission precedes any lexical expansion.
        (
            r#"{"entries":[["n",null]],"scopes":[["s",[0,0]],["t",[2147483648]]]}"#,
            "invalid dictionary reference",
        ),
        (
            r#"{"entries":[],"scopes":[["a",[0]]]}"#,
            "invalid dictionary reference",
        ),
        (
            r#"{"entries":[["n",null]],"scopes":[["a",[4294967295]]]}"#,
            "invalid dictionary reference",
        ),
        (
            r#"{"entries":[["n",null]],"scopes":[["a",[]]]}"#,
            "unreferenced dictionary entry",
        ),
        (
            r#"{"entries":[["a",null],["b",null]],"scopes":[["s",[1,0]]]}"#,
            "out-of-order dictionary reference",
        ),
        (
            r#"{"entries":[["x",null],["x",null]],"scopes":[["a",[0]],["b",[1]]]}"#,
            "duplicate dictionary entry",
        ),
        (
            r#"{"entries":[["n",null]],"scopes":[["a",[0,0]]]}"#,
            "duplicate lexical binding",
        ),
        (
            r#"{"entries":[["n","t"],["other",null]],"scopes":[["a",[0]],["b",[0,1,0]]]}"#,
            "duplicate lexical binding",
        ),
        (
            r#"{"entries":[["n",null],["n","t"]],"scopes":[["a",[0,1]]]}"#,
            "duplicate lexical binding",
        ),
        (
            r#"{"entries":[],"scopes":[["a",[]],["a",[]]]}"#,
            "duplicate declaration owner",
        ),
        (
            r#"{"entries":[],"scopes":[["",[]]]}"#,
            "empty declaration owner",
        ),
        (
            r#"{"entries":[["x",""]],"scopes":[["a",[0]]]}"#,
            "empty binding name or target",
        ),
        (r#"{"entries":[],"scopes":[],"extra":[]}"#, "unknown field"),
    ] {
        let error = forged_binding_error(record);
        assert!(error.contains(expected), "{record}: {error}");
    }
}

#[test]
fn small_indexed_records_cannot_expand_past_the_replay_budget() {
    use verum_common::List;
    let target = "x".repeat(256 * 1024);
    let scopes: List<_> = (0..64).map(|id| (format!("client.n{id}"), [0])).collect();
    let payload = serde_json::json!({"entries": [["x",target]], "scopes": scopes}).to_string();
    assert!(payload.len() < 512 * 1024);
    assert!(forged_binding_error(&payload).contains("expansion budget exceeded"));

    let mut source = VbcModule::new("client".into());
    for (owner, _) in scopes {
        source.declaration_type_bindings.insert(
            owner.into(),
            OrderedMap::from_iter([("x".into(), Some(target.clone().into()))]),
        );
    }
    let error =
        serialize_module(&source).expect_err("writer must respect the same expansion budget");
    assert!(
        error.to_string().contains("expansion budget exceeded"),
        "{error}"
    );

    let entries: List<_> = (0..512)
        .map(|id| (format!("n{id}"), None::<Text>))
        .collect();
    let refs: List<_> = (0..512).collect();
    let scopes: List<_> = (0..1024).map(|id| (format!("s{id}"), &refs)).collect();
    let many = serde_json::json!({"entries": entries, "scopes": scopes}).to_string();
    assert!(many.len() < 4 * 1024 * 1024);
    assert!(forged_binding_error(&many).contains("expansion budget exceeded"));
}

#[path = "support/wire_version.rs"]
mod wire_version;
