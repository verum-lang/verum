//! VRMETA2 type and function aliases share checked descriptors while owned maps remain editable.
use std::ptr;
use verum_common::{List, OrderedMap, ResourceDiscipline, Text};
use verum_types::{
    CoreMetadataIndex,
    core_metadata::{
        CORE_METADATA_VERSION, CoreMetadata, FieldDescriptor, FunctionDescriptor, ParamDescriptor,
        TypeDescriptor, TypeDescriptorKind,
    },
    core_metadata_index::{
        CORE_METADATA_V2_HEADER_LEN, MetadataDirectory, ModuleMetadataShard, encode_metadata_v2,
    },
};

fn function(owner: &str, output: &str) -> FunctionDescriptor {
    FunctionDescriptor {
        source_signature: None,
        name: "act".into(),
        module_path: owner.into(),
        origin_module_path: None,
        generic_params: List::new(),
        params: List::from_iter([ParamDescriptor {
            name: "value".into(),
            ty: "Int".into(),
            declared_ty: "Int".into(),
            has_default: false,
            default_literal: None,
        }]),
        return_type: output.into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: None,
        impl_generic_names: List::new(),
        is_const: false,
        decl_span: None,
        is_public: true,
        explicit_type_param_ids: None,
    }
}

fn record(name: &str) -> TypeDescriptor {
    let source = format!("public type {name} is {{ public count: Int }};");
    let module = verum_fast_parser::Parser::new(&source)
        .parse_module()
        .unwrap();
    let verum_ast::ItemKind::Type(declaration) = &module.items[0].kind else {
        panic!("expected a record")
    };
    TypeDescriptor {
        name: name.into(),
        module_path: "core".into(),
        origin_module_path: Some("core.worker".into()),
        source_declaration: Some(declaration.clone()),
        generic_params: List::new(),
        kind: TypeDescriptorKind::Record {
            fields: List::from_single(FieldDescriptor {
                name: "count".into(),
                ty: "Int".into(),
                is_public: true,
                declared_visibility: Some(verum_ast::Visibility::Public),
            }),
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

fn fixture() -> CoreMetadata {
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    let packet = record("Packet");
    for key in ["Packet", "core.worker.Packet", "core.facade.Packet"] {
        metadata.types.insert(key.into(), packet.clone());
    }
    metadata
        .types
        .insert("core.worker.Socket".into(), record("Socket"));
    for key in ["act", "core.worker.act", "core.facade.act"] {
        metadata
            .functions
            .insert(key.into(), function("core.worker", "Int"));
    }
    // Same dedup bucket, different descriptor. Never conflate by name and owner.
    metadata.functions.insert(
        "core.worker.alt".into(),
        function("core.worker", "[Byte; 4]"),
    );
    metadata
        .functions
        .insert("core.other.act".into(), function("core.other", "Bool"));
    metadata
}

#[test]
fn cold_aliases_share_storage_and_only_decode_their_owner() {
    let metadata = fixture();
    let wire = encode_metadata_v2(&metadata).unwrap();
    let index = CoreMetadataIndex::open_owned(wire.into()).unwrap();
    assert_eq!(index.loaded_shard_count(), 0);
    assert!(index.get_function("missing").is_none());
    assert_eq!(index.loaded_shard_count(), 0);
    let first = index.get_function("core.facade.act").unwrap();
    for key in ["act", "core.worker.act", "core.facade.act"] {
        let alias = index.get_function(key).unwrap();
        assert!(ptr::eq(first, alias));
        assert!(ptr::eq(&first.params[0], &alias.params[0]));
        assert_eq!(alias, metadata.functions.get(&Text::from(key)).unwrap());
    }
    assert!(index.get_function("core.worker.missing").is_none());
    let other = index.get_function("core.worker.alt").unwrap();
    assert!(!ptr::eq(first, other));
    assert_eq!(other.return_type.as_str(), "[Byte; 4]");
    assert_eq!(index.loaded_shard_count(), 1);
    assert_eq!(
        index
            .get_function("core.other.act")
            .unwrap()
            .return_type
            .as_str(),
        "Bool"
    );
    assert_eq!(index.loaded_shard_count(), 2);
}

#[test]
fn public_map_roundtrips_without_changing_live_aliases() {
    let metadata = fixture();
    let wire = encode_metadata_v2(&metadata).unwrap();
    let index = CoreMetadataIndex::open_owned(wire.clone().into()).unwrap();
    let first = index.get_function("act").unwrap();
    let functions: &OrderedMap<Text, FunctionDescriptor> =
        index.module_functions("core.worker").unwrap();
    let shard: &ModuleMetadataShard = index.load_shard(2).unwrap();
    assert!(ptr::eq(functions, &shard.functions));
    assert!(ptr::eq(shard, index.load_shard(2).unwrap()));
    assert_eq!(functions.len(), 4);
    assert_eq!(index.loaded_shard_count(), 1);
    let encoded = bincode::serialize(shard).unwrap();
    let mut edited: ModuleMetadataShard = bincode::deserialize(&encoded).unwrap();
    assert_eq!(bincode::serialize(&edited).unwrap(), encoded);
    let json = serde_json::to_string(shard).unwrap();
    let from_json: ModuleMetadataShard = serde_json::from_str(&json).unwrap();
    assert_eq!(&from_json.functions, functions);
    edited
        .functions
        .get_mut(&Text::from("act"))
        .unwrap()
        .return_type = "Text".into();
    assert_eq!(
        edited
            .functions
            .get(&Text::from("core.worker.act"))
            .unwrap(),
        first
    );
    let full = index.materialize_full().unwrap();
    assert_eq!(full.functions, metadata.functions);
    assert_eq!(encode_metadata_v2(&full).unwrap(), wire);
    assert!(ptr::eq(first, index.get_function("act").unwrap()));
    assert!(ptr::eq(
        first,
        index.get_function("core.worker.act").unwrap()
    ));
}

// Rebuild the last compressed frame and its checksum so malformed data reaches
// the actual descriptor decoder and cannot pass due only to an integrity error.
fn rewrite_last(metadata: &CoreMetadata, edit: impl FnOnce(&mut List<u8>)) -> std::sync::Arc<[u8]> {
    let mut wire = encode_metadata_v2(metadata).unwrap();
    let header = CORE_METADATA_V2_HEADER_LEN;
    let start = header + u32::from_le_bytes(wire[56..60].try_into().unwrap()) as usize;
    let directory = zstd::stream::decode_all(&wire[header..start]).unwrap();
    let mut directory: MetadataDirectory = bincode::deserialize(&directory).unwrap();
    let last = directory.shards.last_mut().unwrap();
    assert_eq!(last.module_path.as_str(), "core.worker");
    let offset = start + last.offset as usize;
    let mut raw = List::from(zstd::stream::decode_all(&wire[offset..]).unwrap());
    edit(&mut raw);
    let frame = zstd::stream::encode_all(raw.as_slice(), 1).unwrap();
    last.uncompressed_len = raw.len() as u32;
    last.compressed_len = frame.len() as u32;
    last.blake3 = *blake3::hash(&frame).as_bytes();
    let directory = bincode::serialize(&directory).unwrap();
    let compressed = zstd::stream::encode_all(directory.as_slice(), 1).unwrap();
    wire[56..60].copy_from_slice(&(compressed.len() as u32).to_le_bytes());
    wire[60..64].copy_from_slice(&(directory.len() as u32).to_le_bytes());
    wire.truncate(offset);
    wire.splice(header..start, compressed);
    wire.extend_from_slice(&frame);
    wire.into()
}

fn corrupt_last(edit: impl FnOnce(&mut [u8])) -> CoreMetadataIndex {
    let wire = rewrite_last(&fixture(), |raw| edit(raw.as_mut_slice()));
    CoreMetadataIndex::open_owned(wire).unwrap()
}

fn location(bytes: &[u8], needle: &[u8]) -> usize {
    let mut hits = bytes
        .windows(needle.len())
        .enumerate()
        .filter(|(_, w)| *w == needle);
    let (pos, _) = hits.next().unwrap();
    assert!(hits.next().is_none());
    pos
}

fn rejected(edit: impl FnOnce(&mut [u8]), expected: &str) {
    let index = corrupt_last(edit);
    assert_eq!(index.loaded_shard_count(), 0);
    assert!(index.get_function("act").is_none());
    assert!(index.get_type("Packet").is_none());
    let err = index.load_shard(2).unwrap_err();
    assert!(err.contains(expected), "{err}");
    assert!(index.module_functions("core.worker").is_none());
    assert_eq!(index.load_shard(2).unwrap_err(), err);
    assert_eq!(index.loaded_shard_count(), 1);
    assert!(index.get_function("core.other.act").is_some());
    assert!(index.materialize_full().is_err());
}

#[test]
fn malformed_slots_and_missing_directory_aliases_fail_closed() {
    rejected(
        |raw| {
            let slot = location(raw, b"core.facade.act") + b"core.facade.act".len();
            raw[slot..slot + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        },
        "metadata descriptor index out of bounds",
    );
    rejected(
        |raw| {
            let slot = location(raw, b"core.worker.alt") + b"core.worker.alt".len();
            raw[slot..slot + 4].copy_from_slice(&0u32.to_le_bytes());
        },
        "unreferenced function descriptor",
    );
    rejected(
        |raw| {
            let pos = location(raw, b"core.facade.act");
            raw[pos..pos + 15].copy_from_slice(b"core.worker.act");
        },
        "duplicate or unordered function alias",
    );
    rejected(
        |raw| {
            let pos = location(raw, b"core.facade.act");
            raw[pos..pos + 15].copy_from_slice(b"core.worker.aaa");
        },
        "missing function alias",
    );
}

#[test]
fn unrelated_invalid_descriptor_blocks_all_aliases_in_its_shard() {
    rejected(
        |raw| {
            let pos = location(raw, b"[Byte; 4]");
            raw[pos + 7] = b'q';
        },
        "archive array extent",
    );
}

#[test]
fn checked_type_aliases_share_a_source_tree_within_one_index_only() {
    let metadata = fixture();
    let wire: std::sync::Arc<[u8]> = encode_metadata_v2(&metadata).unwrap().into();
    let index = CoreMetadataIndex::open_owned(wire.clone()).unwrap();
    let other = CoreMetadataIndex::open_owned(wire.clone()).unwrap();
    assert!(index.get_type("core.worker.Unknown").is_none());
    assert_eq!(index.loaded_shard_count(), 0);
    let first = index.get_type("core.facade.Packet").unwrap();
    assert!(first.source_declaration.is_some());
    for key in ["Packet", "core.worker.Packet", "core.facade.Packet"] {
        let alias = index.get_type(key).unwrap();
        assert!(ptr::eq(first, alias));
        assert_eq!(alias, metadata.types.get(&Text::from(key)).unwrap());
        assert_eq!(
            index.type_dir_entry(key).unwrap().declaring_key.as_str(),
            "core.worker.Packet"
        );
    }
    assert!(!ptr::eq(
        first,
        index.get_type("core.worker.Socket").unwrap()
    ));
    assert_eq!(index.loaded_shard_count(), 1);
    assert_eq!(other.loaded_shard_count(), 0);
    assert!(!ptr::eq(first, other.get_type("Packet").unwrap()));
    let mut copy = index.load_shard(2).unwrap().clone();
    copy.types
        .get_mut(&Text::from("Packet"))
        .unwrap()
        .source_declaration = None;
    assert_eq!(
        copy.types.get(&Text::from("core.worker.Packet")).unwrap(),
        first
    );
    assert!(
        index
            .get_type("Packet")
            .unwrap()
            .source_declaration
            .is_some()
    );
    let full = index.materialize_full().unwrap();
    assert_eq!(full.types, metadata.types);
    assert_eq!(encode_metadata_v2(&full).unwrap().as_slice(), wire.as_ref());
}

#[test]
fn invalid_type_alias_never_publishes_a_partial_shard() {
    let key = b"core.facade.Packet";
    rejected(
        |raw| {
            let slot = location(raw, key) + key.len();
            raw[slot..slot + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        },
        "metadata descriptor index out of bounds",
    );
    rejected(
        |raw| {
            let slot = location(raw, key) + key.len();
            // In bounds, still referenced, but now points to Socket.
            raw[slot..slot + 4].copy_from_slice(&1u32.to_le_bytes());
        },
        "disagrees with its directory entry",
    );
    rejected(
        |raw| {
            let start = location(raw, key);
            raw[start..start + key.len()].copy_from_slice(b"core.worker.Packet");
        },
        "duplicate or unordered type alias",
    );
    rejected(
        |raw| {
            let start = location(raw, key);
            raw[start..start + key.len()].copy_from_slice(b"core.facade.Absent");
        },
        "unlisted type alias",
    );
    rejected(
        |raw| {
            let slot = location(raw, b"core.worker.Socket") + b"core.worker.Socket".len();
            raw[slot..slot + 4].copy_from_slice(&0u32.to_le_bytes());
        },
        "unreferenced type descriptor",
    );
}

#[test]
fn owner_lookup_skips_foreign_aliases_and_recovers_the_exact_origin() {
    for key in [
        "core.worker.deep.Packet",
        "worker.deep.Packet",
        "core.worker.Packet",
        "worker.Packet",
        "core.Packet",
        "Packet",
    ] {
        let mut metadata = fixture();
        // The exact key and every fallback except the selected alias can
        // refer to a homonym. A facade alone grants no owner authority.
        let mut local = record("Packet");
        local.origin_module_path = Some("core.worker.deep".into());
        local.resource_discipline = ResourceDiscipline::Linear;
        metadata.types.insert(key.into(), local);
        let owner = "core.worker.deep.Packet";
        let index = std::sync::Arc::new(
            CoreMetadataIndex::open_owned(encode_metadata_v2(&metadata).unwrap().into()).unwrap(),
        );
        let live = verum_types::TypeChecker::new_with_core_index(std::sync::Arc::new(
            CoreMetadataIndex::from_metadata(std::sync::Arc::new(metadata)),
        ));
        let cold = verum_types::TypeChecker::new_with_core_index(index.clone());
        for checker in [&live, &cold] {
            assert_eq!(
                checker.declared_resource_discipline("core.facade.Packet"),
                ResourceDiscipline::Unknown,
                "{key}"
            );
        }
        assert_eq!(index.loaded_shard_count(), 0, "{key}");
        assert_eq!(index.nominal_generic_arity(owner), Some(0), "{key}");
        assert_eq!(index.loaded_shard_count(), 0, "{key}");
        for checker in [&live, &cold] {
            assert_eq!(
                checker.declared_resource_discipline(owner),
                ResourceDiscipline::Linear,
                "{key}"
            );
        }
        assert_eq!(index.loaded_shard_count(), 1, "{key}");
        assert!(index.get_type("core.facade.Packet").is_some());
        assert_eq!(index.loaded_shard_count(), 2, "{key}");
    }
}

#[test]
fn matching_directory_owner_cannot_admit_a_damaged_descriptor() {
    let index = std::sync::Arc::new(corrupt_last(|raw| {
        let key = b"core.worker.Packet";
        let slot = location(raw, key) + key.len();
        raw[slot..slot + 4].copy_from_slice(&1u32.to_le_bytes());
    }));
    let checker = verum_types::TypeChecker::new_with_core_index(index.clone());
    assert_eq!(index.nominal_generic_arity("core.worker.Packet"), Some(0));
    assert_eq!(index.loaded_shard_count(), 0);
    assert_eq!(
        checker.declared_resource_discipline("core.worker.Packet"),
        ResourceDiscipline::Unknown
    );
    assert_eq!(index.loaded_shard_count(), 1);
    assert!(index.materialize_full().is_err());
}

fn signed_fixture() -> CoreMetadata {
    let mut metadata = fixture();
    let ast = verum_fast_parser::Parser::new("public fn act(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let verum_ast::ItemKind::Function(function) = &ast.items[0].kind else {
        panic!("expected a function")
    };
    let signature = std::sync::Arc::new(
        verum_ast::source_signature::capture_source_signature(function, false).unwrap(),
    );
    for key in ["act", "core.worker.act", "core.facade.act"] {
        metadata.functions.get_mut(&Text::from(key)).unwrap().source_signature =
            Some(signature.clone());
    }
    metadata
}

#[test]
fn signed_aliases_share_one_validated_declaration_without_loading_other_shards() {
    let metadata = signed_fixture();
    let wire = encode_metadata_v2(&metadata).unwrap();
    let index = CoreMetadataIndex::open_owned(wire.clone().into()).unwrap();
    assert_eq!(index.loaded_shard_count(), 0);
    let first = index.get_function("core.facade.act").unwrap();
    let signature = first.source_signature.as_ref().unwrap();
    assert_eq!(signature.name.name.as_str(), "act");
    assert_eq!(signature.params.len(), 1);
    for key in ["act", "core.worker.act"] {
        assert!(ptr::eq(first, index.get_function(key).unwrap()));
    }
    let shard = index.load_shard(2).unwrap();
    let owned = shard.functions.get(&Text::from("act")).unwrap();
    assert!(std::sync::Arc::ptr_eq(signature, owned.source_signature.as_ref().unwrap()));
    assert_eq!(index.loaded_shard_count(), 1);
    assert_eq!(encode_metadata_v2(&index.materialize_full().unwrap()).unwrap(), wire);
}

#[test]
fn a_mismatched_source_blocks_the_entire_shard_before_alias_publication() {
    const MISMATCH: &str = "source signature does not belong to its metadata function descriptor";
    type Edit = fn(&mut FunctionDescriptor);
    let edits: [(Edit, &str); 3] = [
        (|fd| fd.name = "other".into(), MISMATCH),
        (|fd| fd.params.clear(), MISMATCH),
        (|fd| fd.is_unsafe = true, "unsafe function descriptor has a safe source signature"),
    ];
    let metadata = signed_fixture();
    let key = Text::from("core.worker.act");
    for (edit, reason) in edits {
        let mut invalid = metadata.clone();
        edit(invalid.functions.get_mut(&key).unwrap());
        assert_eq!(encode_metadata_v2(&invalid).unwrap_err().as_str(), reason);

        // Keep the other aliases intact. Re-encode only the damaged shard,
        // including a valid length and checksum, without running the publisher.
        let wire = rewrite_last(&metadata, |raw| {
            let mut shard: ModuleMetadataShard = bincode::deserialize(raw.as_slice()).unwrap();
            edit(shard.functions.get_mut(&key).unwrap());
            *raw = bincode::serialize(&shard).unwrap().into();
        });
        let index = CoreMetadataIndex::open_owned(wire.clone()).unwrap();
        assert_eq!(index.loaded_shard_count(), 0);
        assert!(index.get_function("core.facade.act").is_none());
        assert!(index.get_type("Packet").is_none());
        assert_eq!(index.load_shard(2).unwrap_err().as_str(), reason);
        assert_eq!(index.load_shard(2).unwrap_err().as_str(), reason);
        assert_eq!(index.loaded_shard_count(), 1);
        assert!(index.get_function("core.other.act").is_some());
        assert_eq!(index.materialize_full().unwrap_err().as_str(), reason);
        assert_eq!(
            verum_types::core_metadata::decode_metadata(&wire).unwrap_err().as_str(),
            reason
        );
    }
}
