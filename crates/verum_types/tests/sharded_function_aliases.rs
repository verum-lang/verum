//! VRMETA2 aliases share one checked function while the owned map remains editable.
use std::ptr;
use verum_common::{List, OrderedMap, Text};
use verum_types::{
    CoreMetadataIndex,
    core_metadata::{CORE_METADATA_VERSION, CoreMetadata, FunctionDescriptor, ParamDescriptor},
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

fn fixture() -> CoreMetadata {
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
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
fn corrupt_last(edit: impl FnOnce(&mut [u8])) -> CoreMetadataIndex {
    let mut wire = encode_metadata_v2(&fixture()).unwrap();
    let header = CORE_METADATA_V2_HEADER_LEN;
    let start = header + u32::from_le_bytes(wire[56..60].try_into().unwrap()) as usize;
    let directory = zstd::stream::decode_all(&wire[header..start]).unwrap();
    let mut directory: MetadataDirectory = bincode::deserialize(&directory).unwrap();
    let last = directory.shards.last_mut().unwrap();
    assert_eq!(last.module_path.as_str(), "core.worker");
    let offset = start + last.offset as usize;
    let mut raw = zstd::stream::decode_all(&wire[offset..]).unwrap();
    edit(&mut raw);
    let frame = zstd::stream::encode_all(raw.as_slice(), 1).unwrap();
    last.compressed_len = frame.len() as u32;
    last.blake3 = *blake3::hash(&frame).as_bytes();
    let directory = bincode::serialize(&directory).unwrap();
    let compressed = zstd::stream::encode_all(directory.as_slice(), 1).unwrap();
    wire[56..60].copy_from_slice(&(compressed.len() as u32).to_le_bytes());
    wire[60..64].copy_from_slice(&(directory.len() as u32).to_le_bytes());
    wire.truncate(offset);
    wire.splice(header..start, compressed);
    wire.extend_from_slice(&frame);
    CoreMetadataIndex::open_owned(wire.into()).unwrap()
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
