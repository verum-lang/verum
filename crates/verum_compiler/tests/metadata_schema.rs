use verum_compiler::embedded_stdlib_metadata::{decode_metadata, encode_metadata};
use verum_types::core_metadata::{CORE_METADATA_VERSION, CoreMetadata};

#[test]
fn sidecar_schema_is_checked_before_payload_decoding() {
    let metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    let current = encode_metadata(&metadata).unwrap();
    assert_eq!(
        decode_metadata(&current).unwrap().version,
        CORE_METADATA_VERSION
    );
    for version in [0, 1, CORE_METADATA_VERSION - 1, CORE_METADATA_VERSION + 1] {
        let mut wrong_header = current[..12].to_vec();
        wrong_header[8..12].copy_from_slice(&version.to_le_bytes());
        // Deliberately corrupt payload: version refusal must happen first.
        wrong_header.extend_from_slice(b"not a bincode payload");
        let error = decode_metadata(&wrong_header).unwrap_err();
        assert!(error.contains("unsupported metadata schema"), "{error}");
    }
    assert!(decode_metadata(&bincode::serialize(&metadata).unwrap()).is_err());
    assert!(encode_metadata(&CoreMetadata::default()).is_err());
}

#[test]
fn sidecar_rejects_trailing_and_mismatched_payloads() {
    let metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    let mut bytes = encode_metadata(&metadata).unwrap();
    bytes.push(0);
    assert!(decode_metadata(&bytes).is_err());
    let mut mismatched = encode_metadata(&metadata).unwrap()[..12].to_vec();
    mismatched.extend(bincode::serialize(&CoreMetadata::default()).unwrap());
    assert!(
        decode_metadata(&mismatched)
            .unwrap_err()
            .contains("header/payload schema mismatch")
    );
}

fn universe_metadata() -> (CoreMetadata, verum_ast::FunctionDecl) {
    use verum_types::core_metadata::{FunctionDescriptor, ParamDescriptor};
    let ast = verum_fast_parser::Parser::new(
        "fn retain<universe u>(value: Type(u)) -> Type(u) { value }",
    )
    .parse_module()
    .unwrap();
    let verum_ast::ItemKind::Function(function) = &ast.items[0].kind else {
        panic!("function")
    };
    let signature = verum_ast::source_signature::source_signature(function, false)
        .unwrap()
        .unwrap();
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    metadata.functions.insert(
        "test.retain".into(),
        FunctionDescriptor {
            source_signature: Some(signature.clone().into()),
            name: "retain".into(),
            module_path: "test".into(),
            origin_module_path: None,
            generic_params: Default::default(),
            params: [ParamDescriptor {
                name: "value".into(),
                ty: "Type(u)".into(),
                has_default: false,
                default_literal: None,
                declared_ty: "Type(u)".into(),
            }]
            .into_iter()
            .collect(),
            return_type: "Type(u)".into(),
            contexts: Default::default(),
            is_async: false,
            is_unsafe: false,
            intrinsic_id: None,
            parent_type: None,
            impl_generic_names: Default::default(),
            is_const: false,
            decl_span: None,
            is_public: true,
            explicit_type_param_ids: None,
        },
    );
    (metadata, signature)
}

fn replace_carrier(
    bytes: &mut Vec<u8>,
    original: &verum_ast::FunctionDecl,
    changed: &verum_ast::FunctionDecl,
) {
    use bincode::Options;
    let opts = bincode::DefaultOptions::new().with_fixint_encoding();
    let old = opts.serialize(original).unwrap();
    let new = opts.serialize(changed).unwrap();
    let start = bytes
        .windows(old.len())
        .position(|part| part == old)
        .expect("binary signature carrier");
    assert_eq!(&bytes[start - 8..start], &(old.len() as u64).to_le_bytes());
    let replacement = (new.len() as u64).to_le_bytes().into_iter().chain(new);
    bytes.splice(start - 8..start + old.len(), replacement);
}

#[test]
fn sidecar_replays_binding_checks_on_tampered_carrier() {
    use verum_ast::ty::{TypeKind, UniverseLevelExpr};
    let (metadata, signature) = universe_metadata();
    let mut bytes = encode_metadata(&metadata).unwrap();
    assert!(
        decode_metadata(&bytes)
            .unwrap()
            .functions
            .values()
            .next()
            .unwrap()
            .source_signature
            .is_some()
    );
    let mut changed = signature.clone();
    let TypeKind::Universe {
        level: Some(UniverseLevelExpr::Variable(name)),
    } = &mut changed.return_type.as_mut().unwrap().kind
    else {
        panic!("universe")
    };
    name.name = "v".into();
    replace_carrier(&mut bytes, &signature, &changed);
    assert!(decode_metadata(&bytes).is_err());
}

#[test]
fn sidecar_refuses_excessive_json_depth_before_constructing_the_ast() {
    use verum_ast::ty::{TypeKind, UniverseLevelExpr};
    let (metadata, signature) = universe_metadata();
    let mut bytes = encode_metadata(&metadata).unwrap();
    let mut changed = signature.clone();
    let mut level = UniverseLevelExpr::Concrete(0);
    for _ in 0..180 {
        level = UniverseLevelExpr::Succ(Box::new(level));
    }
    changed.return_type.as_mut().unwrap().kind = TypeKind::Universe { level: Some(level) };
    replace_carrier(&mut bytes, &signature, &changed);
    let error = decode_metadata(&bytes).unwrap_err();
    assert!(error.contains("recursion limit"), "{error}");
}

#[test]
fn archived_implementation_preserves_adjacent_float_values() {
    use verum_ast::source_implementation::AssociatedImplementationSource;

    // These are adjacent binary64 numbers. A decimal reader that rescales an
    // already-rounded significand can silently exchange the two declarations.
    let mut encodings = verum_common::List::new();
    for token in ["3.4028234700000000e+38", "3.4028234700000002e+38"] {
        let source = format!("implement Magnitude {{ const limit: Float = {token}; }}");
        let module = verum_fast_parser::Parser::new(&source)
            .parse_module()
            .unwrap();
        let verum_ast::ItemKind::Impl(declaration) = &module.items[0].kind else {
            panic!("expected implementation")
        };
        let original =
            AssociatedImplementationSource::new("test.units".into(), declaration).unwrap();
        let encoded = bincode::serialize(&original).unwrap();
        let restored: AssociatedImplementationSource = bincode::deserialize(&encoded).unwrap();
        assert_eq!(restored.declaration().unwrap().items, declaration.items);
        assert_eq!(bincode::serialize(&restored).unwrap(), encoded);
        encodings.push(encoded);
    }
    assert_ne!(encodings[0], encodings[1]);
}

#[test]
fn sidecar_deduplicates_repeated_function_descriptors_and_rejects_bad_indices() {
    let (mut metadata, _) = universe_metadata();
    let single_encoded = encode_metadata(&metadata).unwrap();
    let desc = metadata.functions.values().next().unwrap().clone();
    metadata.functions.insert("retain".into(), desc.clone());
    metadata.functions.insert("alias.retain".into(), desc.clone());
    metadata.functions.insert("pkg.alias.retain".into(), desc);
    let multi_encoded = encode_metadata(&metadata).unwrap();
    // Adding 3 duplicate keys must only add key+index overhead, NOT 3 copies of the AST.
    assert!(
        multi_encoded.len() < single_encoded.len() + 256,
        "expected deduplicated encoding: single={} multi={}",
        single_encoded.len(),
        multi_encoded.len()
    );
    let mut decoded = decode_metadata(&multi_encoded).unwrap();
    assert_eq!(decoded.functions.len(), 4);
    assert_eq!(
        decoded.functions.get(&verum_common::Text::from("test.retain")),
        decoded.functions.get(&verum_common::Text::from("retain"))
    );
    assert_eq!(
        decoded.functions.get(&verum_common::Text::from("test.retain")),
        decoded.functions.get(&verum_common::Text::from("pkg.alias.retain"))
    );

    // Every index projects the same immutable header. Editing one alias
    // must detach its header without affecting the declaration or siblings.
    let original = decoded.functions.get(&"test.retain".into()).unwrap()
        .source_signature.clone().unwrap();
    let alias = decoded.functions.get_mut(&"alias.retain".into()).unwrap()
        .source_signature.as_mut().unwrap();
    assert!(std::sync::Arc::ptr_eq(alias, &original));
    std::sync::Arc::make_mut(alias).name.name = "other".into();
    assert!(!std::sync::Arc::ptr_eq(alias, &original));
    assert_eq!(original.name.name.as_str(), "retain");
    assert!(std::sync::Arc::ptr_eq(
        decoded.functions.get(&"retain".into()).unwrap().source_signature.as_ref().unwrap(),
        &original,
    ));

    // Negative control: corrupting a deduplicated descriptor index out of bounds fails closed.
    let needle = b"pkg.alias.retain";
    let pos = multi_encoded
        .windows(needle.len())
        .position(|w| w == needle)
        .expect("entry key");
    let idx_offset = pos + needle.len();
    assert_eq!(&multi_encoded[idx_offset..idx_offset + 4], &0u32.to_le_bytes());
    let mut forged = multi_encoded.clone();
    forged[idx_offset..idx_offset + 4].copy_from_slice(&99u32.to_le_bytes());
    let err = decode_metadata(&forged).unwrap_err();
    assert!(err.contains("index out of bounds"), "{err}");
}

#[test]
fn vrmeta2_roundtrip_zero_shard_open_and_tamper_controls() {
    use std::sync::Arc;
    use verum_types::core_metadata_index::{
        CORE_METADATA_V2_MAGIC, CoreMetadataIndex, encode_metadata_v2, read_v2_content_hash,
    };

    let (mut metadata, _) = universe_metadata();
    metadata.content_hash = [0xA5; 32];
    let bytes = encode_metadata_v2(&metadata).unwrap();
    assert!(bytes.starts_with(CORE_METADATA_V2_MAGIC));
    assert_eq!(read_v2_content_hash(&bytes), Some([0xA5; 32]));

    // Opening VRMETA2 decodes ONLY the directory and ZERO module AST shards.
    let index = CoreMetadataIndex::open_owned(Arc::from(bytes.as_slice())).unwrap();
    assert!(index.is_sharded());
    assert_eq!(index.loaded_shard_count(), 0);
    assert_eq!(index.version(), CORE_METADATA_VERSION);
    assert_eq!(index.content_hash(), [0xA5; 32]);
    assert_eq!(index.function_count(), metadata.functions.len());

    // Directory-only projection decodes zero shards.
    let projected = verum_types::module_projection::project_modules_from_index(
        &index,
        None,
        |_| verum_modules::ModuleId::new(1),
    )
    .unwrap();
    assert!(!projected.is_empty());
    assert_eq!(index.loaded_shard_count(), 0);

    // Demand-loading one function decodes exactly 1 shard.
    let fn_desc = index.get_function("test.retain").expect("demand-loaded function");
    assert_eq!(fn_desc.name.as_str(), "retain");
    assert_eq!(index.loaded_shard_count(), 1);

    // Full materialization & decode_metadata parity.
    let full = index.materialize_full().unwrap();
    assert_eq!(full.functions, metadata.functions);
    assert_eq!(full.types, metadata.types);
    assert_eq!(full.content_hash, metadata.content_hash);
    let via_v1_entry = decode_metadata(&bytes).unwrap();
    assert_eq!(via_v1_entry.functions, metadata.functions);

    // Negative control 1: trailing garbage rejected on open.
    let mut trailing = bytes.clone();
    trailing.push(0);
    let err = CoreMetadataIndex::open_owned(Arc::from(trailing.as_slice())).unwrap_err();
    assert!(err.contains("trailing"), "{err}");

    // Negative control 2: schema version mismatch rejected on open.
    let mut wrong_ver = bytes.clone();
    wrong_ver[8..12].copy_from_slice(&(CORE_METADATA_VERSION - 1).to_le_bytes());
    let err = CoreMetadataIndex::open_owned(Arc::from(wrong_ver.as_slice())).unwrap_err();
    assert!(err.contains("unsupported metadata schema"), "{err}");

    // Negative control 3: flipping a bit inside a shard fails BLAKE3 integrity on demand load.
    let mut tampered = bytes.clone();
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    let tampered_index = CoreMetadataIndex::open_owned(Arc::from(tampered.as_slice())).unwrap();
    assert_eq!(tampered_index.loaded_shard_count(), 0);
    let err = tampered_index.materialize_full().unwrap_err();
    assert!(err.contains("BLAKE3"), "{err}");
}
