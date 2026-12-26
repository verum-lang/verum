//! A valid implementation declaration is evidence for exactly one carrier role.
use verum_ast::{ItemKind, source_implementation::AssociatedImplementationSource as Source};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError,
    deserialize::{
        deserialize_archive_member_validated, deserialize_module, deserialize_module_validated,
    },
    interpreter::InterpreterImage,
    module::VbcModule,
    serialize::{serialize_archive_member, serialize_module},
    types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind},
    validate::validate_module,
};

const PROTOCOL_ERROR: &str = "protocol carrier contains an inherent implementation";
const INHERENT_ERROR: &str = "inherent carrier contains a protocol implementation";

fn source(owner: &str, syntax: &str) -> Source {
    let ast = Parser::new(syntax).parse_module().unwrap();
    let ItemKind::Impl(declaration) = &ast.items[0].kind else {
        panic!("expected an implementation")
    };
    Source::new(owner.into(), declaration).unwrap()
}

fn fixture() -> VbcModule {
    let mut module = VbcModule::new("consumer".into());
    let protocol = TypeDescriptor {
        id: TypeId(1000),
        kind: TypeKind::Protocol,
        name: module.intern_string("definitions.Marker"),
        ..Default::default()
    };
    let mut record = TypeDescriptor {
        id: TypeId(1001),
        kind: TypeKind::Record,
        name: module.intern_string("models.Cell"),
        ..Default::default()
    };
    record.protocols.push(ProtocolImpl {
        protocol: ProtocolId(protocol.id.0),
        source_implementation: Some(source("instances", "implement Marker for Cell {}")),
        methods: Default::default(),
        associated_types: Default::default(),
        application: None,
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    });
    module.types.push(protocol);
    module.types.push(record);
    module.header.type_table_count = module.types.len().try_into().unwrap();
    module
}

fn rejects_mutable(module: &VbcModule, expected: &str) {
    assert!(matches!(validate_module(module), Err(VbcError::Deserialization(s)) if s == expected));
    for write in [serialize_module, serialize_archive_member] {
        assert!(matches!(write(module), Err(VbcError::Serialization(s)) if s == expected));
    }
}

#[test]
fn imported_and_absent_sources_keep_their_existing_roles() {
    let mut module = fixture();
    module.types[1]
        .source_inherent_implementations
        .push(source("extensions", "implement Cell {}"));
    for present in [true, false] {
        if !present {
            module.types[1].protocols[0].source_implementation = None;
        }
        validate_module(&module).unwrap();
        let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        let descriptor = &restored.types[1];
        assert_eq!(descriptor.protocols, module.types[1].protocols);
        assert_eq!(
            descriptor.source_inherent_implementations,
            module.types[1].source_inherent_implementations
        );
    }
}

#[test]
fn mutable_rows_cannot_exchange_protocol_and_inherent_evidence() {
    let mut module = fixture();
    let protocol = module.types[1].protocols[0]
        .source_implementation
        .replace(source("instances", "implement Cell {}"))
        .unwrap();
    rejects_mutable(&module, PROTOCOL_ERROR);
    module.types[1].protocols[0].source_implementation = Some(protocol.clone());
    module.types[1]
        .source_inherent_implementations
        .push(protocol);
    rejects_mutable(&module, INHERENT_ERROR);
}

#[test]
fn resealed_protocol_row_rejects_a_well_formed_inherent_declaration() {
    let module = fixture();
    let protocol = module.types[1].protocols[0]
        .source_implementation
        .as_ref()
        .unwrap();
    let encode = |s: &Source| s.encode_for_replay().unwrap();
    let original = encode(protocol);
    // Only the provenance string needs padding. The substituted declaration
    // is valid on its own and changes no offsets or section lengths.
    let pad = original.len() - encode(&source("", "implement Cell {}")).len();
    let replacement = encode(&source(&"a".repeat(pad), "implement Cell {}"));
    assert_eq!(replacement.len(), original.len());
    let mut wire = serialize_module(&module).unwrap();
    deserialize_module_validated(&wire).unwrap();
    let offset = wire
        .windows(original.len())
        .position(|w| w == original.as_slice())
        .unwrap();
    wire[offset..offset + original.len()].copy_from_slice(&replacement);
    let hash = blake3::hash(&wire[verum_vbc::format::HEADER_SIZE..]);
    wire[72..80].copy_from_slice(&hash.as_bytes()[..8]);
    for result in [
        deserialize_module(&wire).map(|_| ()),
        deserialize_module_validated(&wire).map(|_| ()),
        deserialize_archive_member_validated(&wire).map(|_| ()),
        InterpreterImage::decode(&wire).map(|_| ()),
    ] {
        assert!(matches!(result, Err(VbcError::Deserialization(s)) if s == PROTOCOL_ERROR));
    }
}

#[test]
fn relabelled_legacy_json_is_rejected_after_header_and_checksum_verification() {
    use verum_vbc::{
        format::{HEADER_SIZE, VERSION_MINOR},
    };
    let mut module = fixture();
    let slot = &mut module.types[1].protocols[0].source_implementation;
    let old = slot.as_ref().unwrap();
    // The retained implementation field in 2.156 was the standalone JSON
    // encoding. No other field of this type-only fixture changed in 2.157.
    let json = serde_json::to_vec(old).unwrap();
    assert_eq!(&serde_json::from_slice::<Source>(&json).unwrap(), old);
    let declaration = old.declaration_ref().unwrap();
    let empty = Source::new("".into(), declaration).unwrap();
    let pad = json
        .len()
        .checked_sub(empty.encode_for_replay().unwrap().len())
        .unwrap();
    // Emit a binary field of exactly the required size so the length prefix,
    // offsets and every unrelated byte remain valid after the substitution.
    let padded = Source::new("a".repeat(pad).into(), declaration).unwrap();
    let field = padded.encode_for_replay().unwrap();
    assert_eq!(field.len(), json.len());
    *slot = Some(padded);
    let mut wire = serialize_module(&module).unwrap();
    deserialize_module_validated(&wire).unwrap();
    let at = wire
        .windows(field.len())
        .position(|w| w == field.as_slice())
        .unwrap();
    wire[at..at + field.len()].copy_from_slice(&json);
    let hash = blake3::hash(&wire[HEADER_SIZE..]);
    wire[72..80].copy_from_slice(&hash.as_bytes()[..8]);
    wire[6..8].copy_from_slice(&156u16.to_le_bytes());
    assert!(matches!(
        deserialize_module_validated(&wire),
        Err(VbcError::UnsupportedVersion {
            major: 2,
            minor: 156,
            ..
        })
    ));

    // The content digest excludes the header. A forged current version
    // clears the version gate but never authorizes the prior carrier.
    wire[6..8].copy_from_slice(&VERSION_MINOR.to_le_bytes());
    assert_eq!(blake3::hash(&wire[HEADER_SIZE..]), hash);
    for result in [
        deserialize_module(&wire).map(|_| ()),
        deserialize_module_validated(&wire).map(|_| ()),
        deserialize_archive_member_validated(&wire).map(|_| ()),
        InterpreterImage::decode(&wire).map(|_| ()),
    ] {
        assert!(matches!(
            result,
            Err(VbcError::Deserialization(s))
                if s == "source implementation owner length exceeds remaining bytes"
        ));
    }
}
