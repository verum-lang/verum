//! Metadata reuse is justified by full declaration identity, never impl keys.
use std::sync::Arc;
use verum_common::{List, Maybe, OrderedMap, ResourceDiscipline, Set, Text};
use verum_types::{
    Type, TypeChecker, core_metadata::*, infer::parse_descriptor_type_string,
    protocol::CoherenceMode,
};

fn parameter() -> GenericParam {
    GenericParam {
        name: "T".into(),
        bounds: List::new(),
        default: Maybe::None,
        type_bounds: List::new(),
        pid: Maybe::Some(0),
    }
}

fn implementation_source(
    file: u32,
    source: &str,
) -> verum_ast::source_implementation::AssociatedImplementationSource {
    let ast = verum_fast_parser::FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(file))
        .unwrap();
    let verum_ast::ItemKind::Impl(declaration) = &ast.items[0].kind else {
        panic!("implementation")
    };
    verum_ast::source_implementation::AssociatedImplementationSource::new(
        "owner".into(),
        declaration,
    )
    .unwrap()
}

fn protocol_source(metadata: &mut CoreMetadata, name: &str, member: &str) {
    let source = format!("public type {name} is protocol {{ type {member}; }};");
    let ast = verum_fast_parser::Parser::new(&source)
        .parse_module()
        .unwrap();
    let verum_ast::ItemKind::Type(declaration) = &ast.items[0].kind else {
        panic!("protocol")
    };
    let mut descriptor = metadata
        .types
        .get(&Text::from("owner.Container"))
        .unwrap()
        .clone();
    descriptor.name = name.into();
    descriptor.generic_params = List::new();
    descriptor.source_declaration = Some(declaration.clone());
    descriptor.kind = TypeDescriptorKind::Protocol {
        super_protocols: List::new(),
        associated_types: metadata
            .protocols
            .get(&Text::from(name))
            .unwrap()
            .associated_types
            .clone(),
        required_methods: List::new(),
        default_methods: List::new(),
    };
    metadata
        .types
        .insert(format!("owner.{name}").into(), descriptor);
}

fn descriptor() -> ImplementationDescriptor {
    ImplementationDescriptor {
        source_implementation: Some(implementation_source(
            1,
            "implement<T> owner.Inspect for owner.Container<T> { type Item = T; }",
        )),
        protocol: "Inspect".into(),
        target_type: "Container".into(),
        generic_params: List::from_iter([parameter()]),
        where_clause: List::new(),
        associated_types: OrderedMap::from_iter([("Item".into(), "__generic_0".into())]),
        methods: List::new(),
        protocol_args: List::new(),
    }
}

fn metadata(implementations: List<ImplementationDescriptor>) -> CoreMetadata {
    let descriptor = TypeDescriptor {
        source_declaration: None,
        name: "Container".into(),
        module_path: "owner".into(),
        origin_module_path: Maybe::None,
        generic_params: List::from_iter([parameter()]),
        kind: TypeDescriptorKind::Record {
            fields: List::new(),
        },
        size: Maybe::None,
        alignment: Maybe::None,
        methods: List::new(),
        implements: List::new(),
        decl_span: Maybe::None,
        is_public: true,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    let mut metadata = CoreMetadata::default();
    for key in [
        "Container",
        "owner.Container",
        "exports.First",
        "exports.Second",
    ] {
        metadata.types.insert(key.into(), descriptor.clone());
    }
    metadata.protocols.insert(
        "Inspect".into(),
        ProtocolDescriptor {
            name: "Inspect".into(),
            module_path: "owner".into(),
            origin_module_path: Maybe::None,
            generic_params: List::new(),
            super_protocols: List::new(),
            associated_types: List::from_iter([AssociatedTypeDescriptor {
                name: "Item".into(),
                bounds: List::new(),
                default: Maybe::None,
            }]),
            required_methods: List::new(),
            default_methods: List::new(),
            decl_span: Maybe::None,
        },
    );
    protocol_source(&mut metadata, "Inspect", "Item");
    metadata.implementations = implementations;
    metadata
}

fn load(checker: &mut TypeChecker, name: &str) {
    checker.ensure_stdlib_type_loaded(&name.into(), &mut Default::default());
}

fn item(checker: &mut TypeChecker, owner: &str) -> Option<Type> {
    let source = format!("{owner}<Int>");
    let annotation = verum_fast_parser::Parser::new(&source)
        .parse_type()
        .unwrap();
    let receiver = checker.ast_to_type(&annotation).ok()?;
    checker
        .protocol_checker
        .read()
        .try_find_associated_type(&receiver, &"Item".into())
}

#[test]
fn exact_duplicate_generic_descriptors_are_registered_once() {
    let descriptors = (0..4096).map(|_| descriptor()).collect();
    let mut checker = TypeChecker::new_with_core(Arc::new(metadata(descriptors)));
    load(&mut checker, "Container");
    assert_eq!(checker.metrics().metadata_impl_index_entries, 4096);
    assert_eq!(checker.metrics().metadata_impl_candidates, 1);
    assert_eq!(item(&mut checker, "Container"), Some(Type::Int));
    assert_eq!(item(&mut checker, "owner.Container"), Some(Type::Int));
    assert_eq!(item(&mut checker, "foreign.Container"), None);
}

#[test]
fn admitted_descriptor_reuses_successful_aliases_without_rechecking_overlap() {
    let mut checker =
        TypeChecker::new_with_core(Arc::new(metadata(List::from_iter([descriptor()]))));
    checker
        .protocol_checker
        .write()
        .set_coherence_mode(CoherenceMode::Lenient);
    load(&mut checker, "Container");
    checker.protocol_checker.write().drain_coherence_warnings();
    load(&mut checker, "exports.First");
    load(&mut checker, "exports.Second");
    assert!(
        checker
            .protocol_checker
            .write()
            .drain_coherence_warnings()
            .is_empty()
    );
    assert_eq!(item(&mut checker, "owner.Container"), Some(Type::Int));
}

#[test]
fn rejected_alias_is_retried_without_readmitting_successful_aliases() {
    let mut checker =
        TypeChecker::new_with_core(Arc::new(metadata(List::from_iter([descriptor()]))));
    load(&mut checker, "owner.Inspect");
    let Type::Named { path: protocol, .. } = parse_descriptor_type_string("owner.Inspect").unwrap()
    else {
        panic!("nominal protocol path");
    };
    // This concrete implementation conflicts with the archived generic owner.
    // Strict coherence refuses that alias; refusal must not create a receipt.
    checker
        .protocol_checker
        .write()
        .register_impl(verum_types::protocol::ProtocolImpl {
            parameters: List::new(),
            protocol,
            protocol_args: List::new(),
            for_type: parse_descriptor_type_string("owner.Container<Int>").unwrap(),
            where_clauses: List::new(),
            methods: Default::default(),
            associated_types: [(
                "Item".into(),
                verum_types::protocol::AssociatedTypeAssignment::ordinary(Type::Bool),
            )]
            .into_iter()
            .collect(),
            associated_consts: Default::default(),
            specialization: Maybe::None,
            impl_crate: Maybe::None,
            span: Default::default(),
            type_param_fn_bounds: Default::default(),
        })
        .unwrap();
    load(&mut checker, "Container");
    checker
        .protocol_checker
        .write()
        .set_coherence_mode(CoherenceMode::Lenient);
    load(&mut checker, "exports.First");
    assert!(
        !checker
            .protocol_checker
            .write()
            .drain_coherence_warnings()
            .is_empty(),
        "failed alias was incorrectly cached as admitted"
    );
    load(&mut checker, "exports.Second");
    assert!(
        checker
            .protocol_checker
            .write()
            .drain_coherence_warnings()
            .is_empty(),
        "successfully retried descriptor must reuse both alias receipts"
    );
}

#[test]
fn different_associated_assignments_reach_coherence_in_source_order() {
    let mut first = descriptor();
    first.associated_types.insert("Item".into(), "Text".into());
    first.source_implementation = Some(implementation_source(
        2,
        "implement<T> owner.Inspect for owner.Container<T> { type Item = Text; }",
    ));
    let mut second = first.clone();
    second.associated_types.insert("Item".into(), "Bool".into());
    second.source_implementation = Some(implementation_source(
        3,
        "implement<T> owner.Inspect for owner.Container<T> { type Item = Bool; }",
    ));
    let mut checker = TypeChecker::new_with_core(Arc::new(metadata(List::from_iter([
        first.clone(),
        first,
        second,
    ]))));
    checker
        .protocol_checker
        .write()
        .set_coherence_mode(CoherenceMode::Lenient);
    load(&mut checker, "Container");
    assert_eq!(checker.metrics().metadata_impl_candidates, 2);
    assert!(
        !checker
            .protocol_checker
            .write()
            .drain_coherence_warnings()
            .is_empty()
    );
    assert_eq!(item(&mut checker, "owner.Container"), Some(Type::Text));
}

#[test]
fn every_carried_field_participates_in_exact_descriptor_identity() {
    let original = descriptor();
    let mut variants = List::from_iter([original.clone()]);
    macro_rules! changed {
        ($value:ident, $change:expr) => {{
            let mut $value = original.clone();
            $change;
            variants.push($value);
        }};
    }
    changed!(d, d.protocol = "Other".into());
    changed!(d, d.target_type = "foreign.Container".into());
    changed!(d, d.protocol_args.push("Int".into()));
    changed!(d, d.methods.push("inspect".into()));
    changed!(d, d.where_clause.push("T: Inspect".into()));
    changed!(d, d.associated_types.insert("Item".into(), "Text".into()));
    changed!(d, d.generic_params[0].name = "U".into());
    changed!(d, d.generic_params[0].bounds.push("Inspect".into()));
    changed!(d, d.generic_params[0].default = Maybe::Some("Int".into()));
    changed!(
        d,
        d.generic_params[0]
            .type_bounds
            .push("fn(Int) -> Text".into())
    );
    changed!(d, d.generic_params[0].pid = Maybe::Some(32768));
    changed!(d, d.generic_params.push(parameter()));
    let mut declarations = Set::new();
    for value in &variants {
        assert!(
            declarations.insert(value),
            "distinct carried data was collapsed: {value:?}"
        );
    }
    assert_eq!(declarations.len(), variants.len());
    assert!(!declarations.insert(&original));

    // The actual owner index must retain same-target changes even where the
    // current archive loader does not yet enforce a carried bound.
    let same_target: List<_> = variants
        .into_iter()
        .filter(|d| d.target_type == original.target_type)
        .collect();
    let expected = same_target.len();
    let mut checker = TypeChecker::new_with_core(Arc::new(metadata(same_target)));
    load(&mut checker, "Container");
    assert_eq!(checker.metrics().metadata_impl_candidates, expected);
}

#[test]
fn installing_new_metadata_invalidates_position_receipts() {
    let initial = metadata(List::from_iter([descriptor()]));
    let mut checker = TypeChecker::new_with_core(Arc::new(initial.clone()));
    load(&mut checker, "Container");
    let mut replacement = initial;
    let mut protocol = replacement
        .protocols
        .get(&Text::from("Inspect"))
        .unwrap()
        .clone();
    protocol.name = "Measure".into();
    protocol.associated_types[0].name = "Measured".into();
    replacement.protocols.insert("Measure".into(), protocol);
    protocol_source(&mut replacement, "Measure", "Measured");
    replacement.implementations[0].protocol = "Measure".into();
    replacement.implementations[0].source_implementation = Some(implementation_source(
        4,
        "implement<T> owner.Measure for owner.Container<T> { type Measured = Text; }",
    ));
    replacement.implementations[0].associated_types =
        OrderedMap::from_iter([("Measured".into(), "Text".into())]);
    checker.set_core_metadata(Arc::new(replacement));
    load(&mut checker, "Container");
    assert_eq!(
        checker.protocol_checker.read().try_find_associated_type(
            &parse_descriptor_type_string("owner.Container<Int>").unwrap(),
            &"Measured".into(),
        ),
        Some(Type::Text)
    );
}

#[test]
fn prepared_snapshot_reuses_index_without_sharing_checker_admissions() {
    use verum_types::{AnalysisControl, CoreMetadataSnapshot};
    let data = Arc::new(metadata((0..4096).map(|_| descriptor()).collect()));
    let snapshot =
        Arc::new(CoreMetadataSnapshot::prepare(data, &AnalysisControl::default()).unwrap());
    let mut first = TypeChecker::new_with_core_snapshot(snapshot.clone());
    let mut second = TypeChecker::new_with_core_snapshot(snapshot.clone());
    load(&mut first, "Container");
    assert_eq!(
        second.protocol_checker.read().try_find_associated_type(
            &parse_descriptor_type_string("owner.Container<Int>").unwrap(),
            &"Item".into()
        ),
        None
    );
    load(&mut second, "Container");
    assert_eq!(item(&mut second, "Container"), Some(Type::Int));
    assert_eq!(first.metrics().metadata_impl_index_entries, 0);
    assert_eq!(second.metrics().metadata_impl_index_entries, 0);
    assert_eq!(first.metrics().metadata_impl_candidates, 1);
    assert_eq!(second.metrics().metadata_impl_candidates, 1);
    let mut changed = descriptor();
    changed
        .associated_types
        .insert("Item".into(), "Bool".into());
    second.set_core_metadata(Arc::new(metadata(List::from_iter([changed]))));
    // Installing another artifact must discard the paired old position index.
    load(&mut second, "exports.First");
    assert_eq!(second.metrics().metadata_impl_index_entries, 1);
    let cancelled = AnalysisControl::default();
    cancelled.cancel();
    assert!(CoreMetadataSnapshot::prepare(snapshot.metadata().clone(), &cancelled).is_err());
}

#[test]
fn borrowing_checked_impl_declarations_keeps_checker_admission_local() {
    use verum_types::{CoreMetadataIndex, core_metadata_index::encode_metadata_v2};
    let mut metadata = metadata(List::from_single(descriptor()));
    metadata.version = CORE_METADATA_VERSION;
    let index = Arc::new(
        CoreMetadataIndex::open_owned(encode_metadata_v2(&metadata).unwrap().into()).unwrap(),
    );
    let entries = index.implementations_for_owner("owner.Container").unwrap();
    assert_eq!(entries.len(), 1);
    let source = entries[0].1.source_implementation.as_ref().unwrap();
    let tree = source.declaration_arc().unwrap();
    let before = Arc::strong_count(&tree);
    for first in ["Container", "exports.First"] {
        let mut checker = TypeChecker::new_with_core_index(index.clone());
        load(&mut checker, first);
        load(&mut checker, "owner.Container");
        assert_eq!(item(&mut checker, "owner.Container"), Some(Type::Int));
        assert_eq!(item(&mut checker, "foreign.Container"), None);
        assert!(checker.take_deferred_errors().is_empty());
        // One exact tree is shared with this checker's registry. Reaching it
        // under a second spelling must not admit another implementation.
        assert_eq!(Arc::strong_count(&tree), before + 1);
        assert!(std::ptr::eq(
            tree.as_ref(),
            source.declaration_ref().unwrap()
        ));
    }
    assert_eq!(Arc::strong_count(&tree), before);
}

#[test]
fn cfg_filtered_implementation_publishes_only_the_admitted_members() {
    let mut implementation = descriptor();
    implementation.source_implementation = Some(implementation_source(
        1,
        r#"implement<T> owner.Inspect for owner.Container<T> {
            @cfg(feature = "inactive_for_test") type NotDeclaredByProtocol = Text;
            type Item = T;
        }"#,
    ));
    let data = Arc::new(metadata(List::from_iter([implementation])));
    let original = data.implementations[0]
        .source_implementation
        .as_ref()
        .unwrap()
        .declaration_arc()
        .unwrap();
    assert_eq!(original.items.len(), 2);
    let mut checker = TypeChecker::new_with_core(data);
    let before = Arc::strong_count(&original);
    load(&mut checker, "Container");
    assert!(checker.take_deferred_errors().is_empty());
    assert_eq!(item(&mut checker, "owner.Container"), Some(Type::Int));
    assert_eq!(Arc::strong_count(&original), before);
}

fn reroute_owner(
    edit: impl FnOnce(&mut List<u16>),
    damage_fallback: bool,
) -> Arc<verum_types::CoreMetadataIndex> {
    use verum_types::core_metadata_index::{
        CORE_METADATA_V2_HEADER_LEN, CoreMetadataIndex, MetadataDirectory, encode_metadata_v2,
    };
    let mut data = metadata(List::from_single(descriptor()));
    data.version = CORE_METADATA_VERSION;
    let mut wire = encode_metadata_v2(&data).unwrap();
    let header = CORE_METADATA_V2_HEADER_LEN;
    let start = header + u32::from_le_bytes(wire[56..60].try_into().unwrap()) as usize;
    let raw = zstd::stream::decode_all(&wire[header..start]).unwrap();
    let mut directory: MetadataDirectory = bincode::deserialize(&raw).unwrap();
    assert_eq!(directory.shards[0].module_path.as_str(), "");
    let routes = directory
        .impl_owner_shards
        .get_mut(&"owner.Container".into())
        .unwrap();
    assert_eq!(routes.as_slice(), &[1]);
    edit(routes);
    if damage_fallback {
        wire[start] ^= 1;
    }
    let raw = bincode::serialize(&directory).unwrap();
    let payload = zstd::stream::encode_all(raw.as_slice(), 1).unwrap();
    wire[56..60].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    wire[60..64].copy_from_slice(&(raw.len() as u32).to_le_bytes());
    wire.splice(header..start, payload);
    Arc::new(CoreMetadataIndex::open_owned(wire.into()).unwrap())
}

#[test]
fn corrupt_second_route_rejects_the_whole_bucket_before_admission() {
    let index = reroute_owner(|routes| routes.push(0), true);
    assert!(
        index
            .implementations_for_owner("other.Type")
            .unwrap()
            .is_empty()
    );
    assert_eq!(index.loaded_shard_count(), 0);
    let mut checker = TypeChecker::new_with_core_index(index.clone());
    for name in ["Container", "exports.First"] {
        load(&mut checker, name);
        let errors = checker.take_deferred_errors();
        assert!(
            errors.iter().any(|err| matches!(
                err,
                verum_types::TypeError::OtherWithCode { code, msg }
                    if code == "E405" && msg.contains("owner.Container") && msg.contains("BLAKE3")
            )),
            "{errors:?}"
        );
        assert_eq!(checker.metrics().metadata_impl_candidates, 0);
        assert_eq!(
            checker.protocol_checker.read().try_find_associated_type(
                &parse_descriptor_type_string("owner.Container<Int>").unwrap(),
                &"Item".into(),
            ),
            None
        );
    }
    let error = index
        .implementations_for_owner("owner.Container")
        .unwrap_err();
    assert!(error.contains("BLAKE3"), "{error}");
    assert_eq!(index.loaded_shard_count(), 2);
}

#[test]
fn inconsistent_implementation_routes_are_not_empty_buckets() {
    for extra in [0, 1, u16::MAX] {
        let index = reroute_owner(|routes| routes.push(extra), false);
        assert!(index.implementations_for_owner("owner.Container").is_err());
    }
    let index = reroute_owner(|routes| routes.clear(), false);
    assert!(index.implementations_for_owner("owner.Container").is_err());
}

#[test]
fn corruption_outside_the_requested_routes_is_still_lazy() {
    let index = reroute_owner(|_| {}, true);
    assert_eq!(
        index
            .implementations_for_owner("owner.Container")
            .unwrap()
            .len(),
        1
    );
    assert_eq!(index.loaded_shard_count(), 1);
    let mut checker = TypeChecker::new_with_core_index(index);
    load(&mut checker, "exports.First");
    assert!(checker.take_deferred_errors().is_empty());
    assert_eq!(item(&mut checker, "owner.Container"), Some(Type::Int));
}
