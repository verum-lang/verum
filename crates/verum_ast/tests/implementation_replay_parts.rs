//! Streaming uses the same validated binary envelope as the metadata carrier.
use bincode::Options;
use verum_ast::{
    Ident, Path, Span, Type, TypeKind,
    bounded_bincode::binary_options,
    decl::{ImplDecl, ImplKind},
    source_implementation::AssociatedImplementationSource as Source,
};
use verum_common::List;

const LIMIT: usize = 1024 * 1024;

fn source(owner: &str) -> Source {
    let span = Span::dummy();
    let path = |name| Path::single(Ident::new(name, span));
    let declaration = ImplDecl {
        is_unsafe: false,
        generics: List::new(),
        kind: ImplKind::Protocol {
            protocol: path("Visitor"),
            protocol_args: List::new(),
            for_type: Type::new(TypeKind::Path(path("Packet")), span),
        },
        generic_where_clause: None,
        meta_where_clause: None,
        specialize_attr: None,
        items: List::new(),
        span,
    };
    Source::new(owner.into(), &declaration).unwrap()
}

#[test]
fn replay_fragments_match_the_independent_binary_serializer() {
    let codec = binary_options(LIMIT);
    for owner in ["", "core.visitor", "core.данные"] {
        let captured = source(owner);
        let raw = codec.serialize(&captured).unwrap();
        let restored = Source::decode_for_replay(&raw).unwrap();
        for carrier in [captured, restored] {
            let observed = carrier
                .with_replay_parts(|len, parts| {
                    assert_eq!(len, raw.len());
                    assert_eq!(parts[0], (owner.len() as u64).to_le_bytes());
                    assert_eq!(parts[1], owner.as_bytes());
                    assert_eq!(parts[2], (parts[3].len() as u64).to_le_bytes());
                    let mut cursor = 0;
                    for part in parts {
                        assert_eq!(part, &raw[cursor..cursor + part.len()]);
                        cursor += part.len();
                    }
                    cursor
                })
                .unwrap();
            assert_eq!(observed, raw.len());
            assert_eq!(
                carrier.encode_for_replay().unwrap().as_slice(),
                raw.as_slice()
            );
        }
    }
}

#[test]
fn an_oversized_envelope_cannot_publish_a_length_or_prefix() {
    let available = LIMIT - binary_options(LIMIT).serialize(&source("")).unwrap().len();
    let exact = source(&"x".repeat(available));
    assert_eq!(exact.with_replay_parts(|len, _| len).unwrap(), LIMIT);
    let oversized = source(&"x".repeat(available + 1));
    let error = oversized
        .with_replay_parts(|_, _| -> () {
            panic!("writer called before checking the combined envelope budget")
        })
        .unwrap_err();
    assert_eq!(error.as_str(), "source implementation exceeds byte budget");
    assert_eq!(error, oversized.encode_for_replay().unwrap_err());
}
