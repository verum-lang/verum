//! Exercise retained and projected declarations at the ordinary writer boundary.
use verum_ast::{ItemKind, source_implementation::AssociatedImplementationSource as Source};
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError, VbcModule,
    deserialize::{deserialize_archive_member_validated, deserialize_module_validated},
    encoding::write_varint,
    interpreter::InterpreterImage,
    serialize::{serialize_archive_member, serialize_interpreter_cache, serialize_module},
    types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind},
};

fn source(text: &str) -> Source {
    let ast = Parser::new(text).parse_module().unwrap();
    let ItemKind::Impl(declaration) = &ast.items[0].kind else {
        panic!("expected implementation")
    };
    Source::new("core.данные".into(), declaration).unwrap()
}

fn module(protocol: Source, inherent: Source) -> VbcModule {
    let mut module = VbcModule::new("reader".into());
    let marker = TypeDescriptor {
        name: module.intern_string("Marker"),
        kind: TypeKind::Protocol,
        id: TypeId(TypeId::FIRST_USER),
        ..Default::default()
    };
    let mut packet = TypeDescriptor {
        name: module.intern_string("Packet"),
        kind: TypeKind::Record,
        id: TypeId(TypeId::FIRST_USER + 1),
        ..Default::default()
    };
    packet.protocols.push(ProtocolImpl {
        protocol: ProtocolId(marker.id.0),
        source_implementation: Some(protocol),
        methods: Default::default(),
        associated_types: Default::default(),
        application: None,
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    });
    packet.source_inherent_implementations.push(inherent);
    module.types.push(marker);
    module.types.push(packet);
    module
}

fn framed(source: &Source) -> List<u8> {
    let envelope = source.encode_for_replay().unwrap();
    let mut expected = List::new();
    write_varint(envelope.len() as u64, &mut expected).unwrap();
    expected.extend_from_slice(&envelope);
    expected
}

#[test]
fn streaming_writes_exact_frames_and_only_projects_unused_inherent_syntax() {
    let protocol = source("implement Marker for Packet {}");
    let inherent = source("implement Packet {}");
    let p = framed(&protocol);
    let i = framed(&inherent);
    let mut module = module(protocol, inherent);
    let occurrences =
        |wire: &[u8], frame: &[u8]| wire.windows(frame.len()).filter(|w| *w == frame).count();
    let regular = serialize_module(&module).unwrap();
    let archive = serialize_archive_member(&module).unwrap();
    for wire in [&regular, &archive] {
        assert_eq!(occurrences(wire, &p), 1);
        assert_eq!(occurrences(wire, &i), 1);
    }
    deserialize_module_validated(&regular).unwrap();
    deserialize_archive_member_validated(&archive).unwrap();
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    assert_eq!(occurrences(&cache, &p), 1);
    assert_eq!(occurrences(&cache, &i), 0);
    let image = InterpreterImage::decode_cache(&cache).unwrap();
    assert_eq!(image.module().types[1].protocols, module.types[1].protocols);
    assert!(
        image.module().types[1]
            .source_inherent_implementations
            .is_empty()
    );
}

#[test]
fn skipping_an_inherent_envelope_still_rejects_oversized_sources() {
    for protocol in [false, true] {
        let mut module = module(
            source("implement Marker for Packet {}"),
            source("implement Packet {}"),
        );
        let packet = &mut module.types[1];
        let slot = if protocol {
            packet.protocols[0].source_implementation.as_mut().unwrap()
        } else {
            &mut packet.source_inherent_implementations[0]
        };
        *slot = Source::new(
            "x".repeat(1024 * 1024).into(),
            slot.declaration_ref().unwrap(),
        )
        .unwrap();
        for failure in [
            serialize_module(&module).unwrap_err(),
            serialize_archive_member(&module).unwrap_err(),
            serialize_interpreter_cache(&mut module).unwrap_err(),
        ] {
            assert!(
                matches!(failure, VbcError::Serialization(reason) if reason == "source implementation exceeds byte budget")
            );
        }
    }
}
