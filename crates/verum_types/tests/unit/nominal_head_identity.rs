//! T1676: metadata and source applications retain the same declared owner.
use super::*;
use crate::core_metadata::{
    CoreMetadata, FieldDescriptor, FunctionDescriptor, GenericParam, ParamDescriptor, TypeDescriptor,
    TypeDescriptorKind, VariantCase, VariantPayload,
};
use crate::infer::parse_descriptor_type_string as parse_type;
use verum_common::ResourceDiscipline;
use verum_fast_parser::Parser;

fn descriptor(name: &str, owner: &str, params: &[&str]) -> TypeDescriptor {
    TypeDescriptor {
        source_declaration: None,
        name: name.into(),
        module_path: "bundle".into(),
        origin_module_path: Some(owner.into()),
        generic_params: params
            .iter()
            .enumerate()
            .map(|(pid, name)| GenericParam {
                name: (*name).into(),
                bounds: List::new(),
                default: None,
                type_bounds: List::new(),
                pid: Some(pid as u16),
            })
            .collect(),
        kind: TypeDescriptorKind::Record {
            fields: List::new(),
        },
        size: None,
        alignment: None,
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: true,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    }
}

fn metadata(owner: &str, reverse: bool) -> CoreMetadata {
    let mut metadata = CoreMetadata::default();
    let chosen = descriptor("Table", owner, &["Key", "Value"]);
    let foreign = descriptor("Table", "foreign", &["Key", "Value"]);
    let entries = [
        (format!("{owner}.Table"), chosen.clone()),
        ("foreign.Table".into(), foreign),
    ];
    for index in if reverse { [1, 0] } else { [0, 1] } {
        let (key, desc) = &entries[index];
        metadata.types.insert(key.as_str().into(), desc.clone());
        metadata.type_declaration_order.push(key.as_str().into());
    }
    metadata.types.insert("Table".into(), chosen.clone());
    metadata.types.insert("exports.Renamed".into(), chosen);
    serde_json::from_slice(&serde_json::to_vec(&metadata).unwrap()).unwrap()
}

fn checker(metadata: CoreMetadata, eager: bool) -> TypeChecker {
    let metadata = std::sync::Arc::new(metadata);
    if eager {
        TypeChecker::new_with_core_eager(metadata)
    } else {
        TypeChecker::new_with_core(metadata)
    }
}

fn generic(name: &str, value: Type) -> Type {
    Type::Generic {
        name: name.into(),
        args: List::from_iter([Type::Text, value]),
    }
}

fn compatible(checker: &mut TypeChecker, left: Type, right: Type) -> bool {
    checker.unifier.unify(&left, &right, Span::dummy()).is_ok()
}

#[test]
fn metadata_generic_and_bare_named_have_one_declared_owner() {
    for eager in [false, true] {
        for reverse in [false, true] {
            for swap in [false, true] {
                let mut checker = checker(metadata("alpha", reverse), eager);
                let left = generic("alpha.Table", Type::Int);
                let right = parse_type("Table<Text, Int>").unwrap();
                let (left, right) = if swap { (right, left) } else { (left, right) };
                assert!(
                    compatible(&mut checker, left, right),
                    "eager={eager} reverse={reverse} swap={swap}"
                );
            }
        }
    }
}

#[test]
fn fully_qualified_generic_and_named_heads_are_identical() {
    let mut checker = checker(metadata("alpha", false), false);
    assert!(compatible(
        &mut checker,
        generic("alpha.Table", Type::Int),
        parse_type("alpha.Table<Text, Int>").unwrap()
    ));
}

#[test]
fn registered_export_alias_uses_its_declared_owner() {
    for eager in [false, true] {
        let mut checker = checker(metadata("alpha", false), eager);
        assert!(compatible(
            &mut checker,
            generic("alpha.Table", Type::Int),
            parse_type("exports.Renamed<Text, Int>").unwrap()
        ));
    }
}

#[test]
fn qualified_foreign_owner_never_borrows_the_bare_binding() {
    for eager in [false, true] {
        for reverse in [false, true] {
            let mut checker = checker(metadata("alpha", reverse), eager);
            assert!(!compatible(
                &mut checker,
                generic("Table", Type::Int),
                parse_type("foreign.Table<Text, Int>").unwrap()
            ));
            assert!(!compatible(
                &mut checker,
                generic("alpha.Table", Type::Int),
                parse_type("foreign.Table<Text, Int>").unwrap()
            ));
        }
    }
}

#[test]
fn unknown_qualified_owner_never_borrows_the_bare_binding() {
    let mut checker = checker(metadata("alpha", false), false);
    assert!(!compatible(
        &mut checker,
        generic("Table", Type::Int),
        parse_type("missing.Table<Text, Int>").unwrap()
    ));
    assert!(!compatible(
        &mut checker,
        generic("missing.Table", Type::Int),
        parse_type("Table<Text, Int>").unwrap()
    ));
}

#[test]
fn matching_leaf_without_declaration_is_not_identity() {
    let mut checker = TypeChecker::new();
    assert!(!compatible(
        &mut checker,
        generic("Table", Type::Int),
        parse_type("missing.Table<Text, Int>").unwrap()
    ));
}

#[test]
fn value_arguments_still_constrain_declared_heads() {
    let mut checker = checker(metadata("alpha", false), false);
    assert!(!compatible(
        &mut checker,
        generic("alpha.Table", Type::Int),
        parse_type("Table<Text, Bool>").unwrap()
    ));
}

#[test]
fn key_arguments_and_arity_still_constrain_declared_heads() {
    let mut checker = checker(metadata("alpha", false), false);
    assert!(!compatible(
        &mut checker,
        generic("alpha.Table", Type::Int),
        parse_type("Table<Bool, Int>").unwrap()
    ));
    assert!(!compatible(
        &mut checker,
        generic("alpha.Table", Type::Int),
        parse_type("Table<Text>").unwrap()
    ));
}

#[test]
fn replacing_metadata_replaces_the_head_authority() {
    let mut checker = checker(metadata("alpha", false), false);
    checker.set_core_metadata(std::sync::Arc::new(metadata("beta", false)));
    assert!(compatible(
        &mut checker,
        generic("beta.Table", Type::Int),
        parse_type("Table<Text, Int>").unwrap()
    ));
    assert!(!compatible(
        &mut checker,
        generic("alpha.Table", Type::Int),
        parse_type("Table<Text, Int>").unwrap()
    ));
}

fn json_metadata() -> CoreMetadata {
    let mut metadata = CoreMetadata::default();
    let map = descriptor("Map", "core.collections.map", &["Key", "Value"]);
    let mut json = descriptor("JsonValue", "core.encoding.json", &[]);
    json.kind = TypeDescriptorKind::Variant {
        cases: List::from_iter([
            VariantCase {
                name: "JsonNull".into(),
                payload: None,
            },
            VariantCase {
                name: "JsonObject".into(),
                payload: Some(VariantPayload::Tuple(List::from_iter([
                    "Map<Text, JsonValue>".into(),
                ]))),
            },
        ]),
    };
    json.methods.push("as_object".into());
    let mut maybe = descriptor("Maybe", "core.base.maybe", &["T"]);
    maybe.kind = TypeDescriptorKind::Variant {
        cases: List::from_iter([
            VariantCase {
                name: "None".into(),
                payload: None,
            },
            VariantCase {
                name: "Some".into(),
                payload: Some(VariantPayload::Tuple(List::from_iter(["T".into()]))),
            },
        ]),
    };
    for desc in [map, json, maybe] {
        let owner = TypeChecker::metadata_declaring_key(&desc);
        metadata.types.insert(desc.name.clone(), desc.clone());
        metadata.type_declaration_order.push(desc.name.clone());
        metadata.types.insert(owner, desc);
    }
    let accessor = FunctionDescriptor {
        source_signature: None,
        name: "as_object".into(),
        module_path: "core.encoding.json".into(),
        origin_module_path: None,
        generic_params: List::new(),
        params: List::from_iter([ParamDescriptor {
            name: "self".into(),
            ty: "&JsonValue".into(),
            declared_ty: "&JsonValue".into(),
            has_default: false,
            default_literal: None,
        }]),
        return_type: "Maybe<&Map<Text, JsonValue>>".into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: Some("JsonValue".into()),
        impl_generic_names: List::new(),
        is_const: false,
        decl_span: None,
        is_public: true,
        explicit_type_param_ids: Some(List::new()),
    };
    metadata
        .functions
        .insert("JsonValue.as_object".into(), accessor.clone());
    metadata
        .functions
        .insert("core.encoding.json.JsonValue.as_object".into(), accessor);
    serde_json::from_slice(&serde_json::to_vec(&metadata).unwrap()).unwrap()
}

#[test]
fn sum_storage_uses_its_declaring_owner_and_actual_payload_positions() {
    let mut metadata = CoreMetadata::default();
    for (owner, payload) in [("alpha", "Right"), ("beta", "&Int")] {
        let mut nested = descriptor("Nested", owner, &[]);
        nested.kind = TypeDescriptorKind::Record {
            fields: List::from_single(FieldDescriptor {
                name: "value".into(),
                ty: if owner == "alpha" { "Int" } else { "&Int" }.into(),
                is_public: true,
                declared_visibility: None,
            }),
        };
        let mut sum = descriptor("Envelope", owner, &["Left", "Right"]);
        sum.kind = TypeDescriptorKind::Variant {
            cases: List::from_iter([
                VariantCase { name: "Empty".into(), payload: None },
                VariantCase {
                    name: "Filled".into(),
                    payload: Some(VariantPayload::Tuple(List::from_iter([payload.into()]))),
                },
            ]),
        };
        let mut outer = descriptor("WithNested", owner, &[]);
        outer.kind = TypeDescriptorKind::Variant {
            cases: List::from_single(VariantCase {
                name: "Payload".into(),
                payload: Some(VariantPayload::Tuple(List::from_single("Nested".into()))),
            }),
        };
        for declaration in [sum, nested, outer] {
            let key = TypeChecker::metadata_declaring_key(&declaration);
            metadata.types.insert(key.clone(), declaration.clone());
            metadata.type_declaration_order.push(key);
            if owner == "alpha" {
                metadata.types.insert(declaration.name.clone(), declaration);
            }
        }
    }
    for (owner, target) in [
        ("public_copy", Some("alpha.Nested")),
        ("public_loan", Some("beta.Nested")),
        ("ambiguous", None),
    ] {
        let mut alias_user = descriptor("Envelope", owner, &[]);
        alias_user.kind = TypeDescriptorKind::Variant {
            cases: List::from_single(VariantCase {
                name: "Value".into(),
                payload: Some(VariantPayload::Tuple(List::from_single("Chosen".into()))),
            }),
        };
        let key = TypeChecker::metadata_declaring_key(&alias_user);
        metadata.types.insert(key.clone(), alias_user);
        metadata.type_declaration_order.push(key);
        metadata.declaration_type_bindings.entry(owner.into()).or_default()
            .insert("Chosen".into(), target.map(Text::from));
    }

    let borrow = Type::reference(false, Type::Int);
    for eager in [false, true] {
        for owners in [["alpha", "beta"], ["beta", "alpha"]] {
            let mut checker = checker(metadata.clone(), eager);
            for owner in owners {
                for name in ["Envelope", "Nested", "WithNested"] {
                    assert!(checker.ensure_mounted_type_loaded_with_parameter_key(name, owner).is_some());
                }
            }
            for (owner, borrowed) in [("alpha", false), ("beta", true)] {
                let ty = Type::Generic { name: format!("{owner}.WithNested").into(), args: List::new() };
                assert_eq!(checker.carries_stored_loan(&ty), borrowed, "eager={eager}, mounts={owners:?}, {ty}");
            }
            for (owner, borrowed) in [("public_copy", false), ("public_loan", true), ("ambiguous", true)] {
                assert!(checker.ensure_mounted_type_loaded_with_parameter_key("Envelope", owner).is_some());
                let ty = Type::Generic { name: format!("{owner}.Envelope").into(), args: List::new() };
                assert_eq!(checker.carries_stored_loan(&ty), borrowed, "eager={eager}, {ty}");
            }
            for (owner, args, expected) in [
                ("alpha", List::from_iter([borrow.clone(), Type::Int]), false),
                ("alpha", List::from_iter([Type::Int, borrow.clone()]), true),
                ("beta", List::from_iter([Type::Int, Type::Int]), true),
                ("alpha", List::from_iter([Type::Int]), true),
                ("absent", List::from_iter([Type::Int, Type::Int]), true),
            ] {
                let ty = Type::Generic { name: format!("{owner}.Envelope").into(), args };
                assert_eq!(checker.carries_stored_loan(&ty), expected,
                    "eager={eager}, mounts={owners:?}, {ty}");
            }
        }
    }
}

fn source_errors(value: &str, eager: bool) -> List<TypeError> {
    let source = format!(
        r#"
        fn consume(fields: &Map<Text, {value}>) -> Bool {{ true }}
        fn probe(document: &JsonValue) -> Bool {{
            match document.as_object() {{
                Maybe.Some(fields) => consume(fields),
                Maybe.None => false,
            }}
        }}
    "#
    );
    source_errors_with_metadata(json_metadata(), &source, eager)
}

fn source_errors_with_metadata(metadata: CoreMetadata, source: &str, eager: bool) -> List<TypeError> {
    let mut checker = checker(metadata, eager);
    checker.set_current_module_path("consumer");
    let ast = Parser::new(source).parse_module().expect("source grammar");
    checker.register_stdlib_types_for_module(&ast);
    for item in &ast.items {
        if let verum_ast::ItemKind::Function(decl) = &item.kind {
            checker
                .register_function_signature(decl)
                .expect("source signature");
        }
    }
    let mut errors: List<_> = ast.items.iter().filter_map(|item| checker.check_item(item).err()).collect();
    errors.extend(checker.take_deferred_errors());
    // The driver retains the source errors for every rendered diagnostic.
    assert_eq!(checker.diagnostic_sources().len(), checker.diagnostics().len());
    errors.extend(checker.diagnostic_sources.into_errors());
    errors
}

#[test]
fn borrowed_json_object_crosses_a_source_helper_signature() {
    for eager in [false, true] {
        let errors = source_errors("JsonValue", eager);
        assert!(errors.is_empty(), "eager={eager}: {errors:#?}");
    }
}

#[test]
fn borrowed_json_object_cannot_be_forwarded_as_integer_values() {
    for eager in [false, true] {
        let errors = source_errors("Int", eager);
        assert!(
            errors
                .iter()
                .any(|error| matches!(error, TypeError::Mismatch { .. })),
            "eager={eager}: {errors:#?}"
        );
    }
}

#[test]
fn metadata_sum_identity_requires_its_actual_declaring_key() {
    for eager in [false, true] {
        let mut metadata = json_metadata();
        let descriptor = metadata
            .types
            .get(&Text::from("JsonValue"))
            .unwrap()
            .clone();
        metadata
            .types
            .insert("foreign.JsonValue".into(), descriptor);
        let checker = checker(metadata, eager);
        let owner = Text::from("core.encoding.json.JsonValue");
        assert_eq!(
            checker.declared_sum_key(&"JsonValue".into()),
            Some(owner.clone())
        );
        assert_eq!(checker.declared_sum_key(&owner), Some(owner));
        assert_eq!(checker.declared_sum_key(&"foreign.JsonValue".into()), None);
        assert_eq!(
            checker.declared_sum_key(&"core.collections.map.Map".into()),
            None
        );
    }
}

#[test]
fn source_declaration_outranks_legacy_variant_shape() {
    let ast = Parser::new("public type JsonValue is { public value: Int };")
        .parse_module()
        .unwrap();
    let verum_ast::ItemKind::Type(declaration) = &ast.items[0].kind else {
        panic!("record declaration");
    };
    for eager in [false, true] {
        let mut metadata = json_metadata();
        for descriptor in metadata.types.values_mut() {
            if TypeChecker::metadata_declaring_key(descriptor).as_str()
                == "core.encoding.json.JsonValue"
            {
                descriptor.source_declaration = Some(declaration.clone());
            }
        }
        let checker = checker(metadata, eager);
        assert_eq!(checker.declared_sum_key(&"JsonValue".into()), None);
        assert_eq!(
            checker.declared_sum_key(&"core.encoding.json.JsonValue".into()),
            None
        );
    }
}

#[test]
fn same_named_sums_with_the_same_cases_keep_their_method_owners() {
    for eager in [false, true] {
        for reverse in [false, true] {
            let mut metadata = json_metadata();
            let mut foreign = metadata
                .types
                .get(&Text::from("JsonValue"))
                .unwrap()
                .clone();
            foreign.origin_module_path = Some("foreign.json".into());
            let owner = TypeChecker::metadata_declaring_key(&foreign);
            metadata.types.insert(owner.clone(), foreign);
            metadata.type_declaration_order.push(owner.clone());
            if reverse {
                metadata.type_declaration_order.reverse();
            }
            let source =
                "fn probe(document: &foreign.json.JsonValue) -> Int { document.as_object() }";

            // A matching case roster and an available bare-name method do not
            // declare that method on the foreign receiver.
            let missing = source_errors_with_metadata(metadata.clone(), source, eager);
            assert!(
                matches!(missing.as_slice(), [TypeError::MethodNotFound { ty, method, .. }]
                    if ty == "foreign.json.JsonValue" && method == "as_object"),
                "eager={eager} reverse={reverse}: foreign method was invented: {missing:?}"
            );

            let mut method = metadata
                .functions
                .get(&Text::from("JsonValue.as_object"))
                .unwrap()
                .clone();
            method.module_path = "foreign.json".into();
            method.return_type = "Int".into();
            metadata
                .functions
                .insert(format!("{owner}.as_object").into(), method);
            let accepted = source_errors_with_metadata(metadata.clone(), source, eager);
            assert!(
                accepted.is_empty(),
                "eager={eager} reverse={reverse}: {accepted:?}"
            );

            let wrong_result = source_errors_with_metadata(
                metadata,
                "fn probe(document: &foreign.json.JsonValue) -> Bool { document.as_object() }",
                eager,
            );
            assert!(
                wrong_result
                    .iter()
                    .any(|error| matches!(error, TypeError::Mismatch { .. })),
                "eager={eager} reverse={reverse}: wrong owner result accepted: {wrong_result:?}"
            );
        }
    }
}
