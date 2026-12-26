use super::{AssociatedImplementationSource as Source, MAX_BYTES, MAX_DEPTH};
use crate::decl::{ImplDecl, ImplItem, ImplItemKind, ImplKind, Visibility};
use crate::{Ident, Path, Span, Type, TypeKind};
use bincode::Options;
use std::sync::Arc;
use verum_common::List;

fn implementation() -> ImplDecl {
    let span = Span::dummy();
    let path = |name: &str| Path::single(Ident::new(name, span));
    let item = ImplItem {
        attributes: List::new(),
        visibility: Visibility::Public,
        kind: ImplItemKind::Type {
            name: Ident::new("Item", span),
            type_params: List::new(),
            ty: Type::int(span),
        },
        span,
    };
    ImplDecl {
        is_unsafe: false,
        generics: List::new(),
        kind: ImplKind::Protocol {
            protocol: path("Container"),
            protocol_args: List::new(),
            for_type: Type::new(TypeKind::Path(path("Bucket")), span),
        },
        generic_where_clause: None,
        meta_where_clause: None,
        specialize_attr: None,
        items: std::iter::once(item).collect(),
        span,
    }
}

fn decode(owner: &str, declaration: &str) -> serde_json::Result<Source> {
    serde_json::from_value(serde_json::json!({
        "origin_module": owner,
        "declaration": declaration,
    }))
}

#[test]
fn capture_and_json_keep_the_checked_tree_before_first_access() {
    let declaration = implementation();
    let captured = Source::new("core.example".into(), &declaration).unwrap();
    let selected = Source::new_with_items(
        "core.example".into(),
        &declaration,
        &[&declaration.items[0]],
    )
    .unwrap();
    let json = serde_json::to_vec(&captured).unwrap();
    let restored: Source = serde_json::from_slice(&json).unwrap();
    let pretty = decode(
        "core.example",
        &serde_json::to_string_pretty(&declaration).unwrap(),
    )
    .unwrap();
    for source in [&captured, &selected, &restored, &pretty] {
        let tree = source
            .parsed
            .get()
            .expect("no binary replay should be needed");
        assert_eq!(tree.as_ref(), &declaration);
        assert!(Arc::ptr_eq(
            tree,
            &Source::clone(source).declaration_arc().unwrap()
        ));
        assert!(std::ptr::eq(
            tree.as_ref(),
            source.declaration_ref().unwrap()
        ));
        assert!(source.has_unconditional_member("Item"));
        assert_eq!(source, &captured);
        assert_eq!(serde_json::to_vec(source).unwrap(), json);
    }
}

#[test]
fn binary_archive_checks_the_payload_and_retains_only_demanded_trees() {
    let source = Source::new("core.example".into(), &implementation()).unwrap();
    let codec = crate::bounded_bincode::binary_options(MAX_BYTES);
    let bytes = codec.serialize(&source).unwrap();
    let restored: Source = codec.deserialize(&bytes).unwrap();
    assert_eq!(restored, source);
    assert!(restored.is_protocol());
    assert!(restored.has_unconditional_member("Item"));
    assert!(restored.parsed.get().is_none());
    let other = restored.clone();
    let tree = other.declaration_arc().unwrap();
    assert!(std::ptr::eq(
        tree.as_ref(),
        restored.declaration_ref().unwrap()
    ));
    assert_eq!(tree.as_ref(), source.declaration_ref().unwrap());
    assert_eq!(codec.serialize(&restored).unwrap(), bytes);

    // An invalid inner declaration must fail at admission, before lazy access.
    let mut payload = source.declaration.to_vec();
    payload.push(0);
    let malformed = codec.serialize(&(source.origin_module(), payload)).unwrap();
    let error = codec.deserialize::<Source>(&malformed).unwrap_err();
    assert!(error.to_string().contains("trailing bytes"), "{error}");
}

#[test]
fn role_survives_lazy_archive_replay_without_a_uniform_receiver() {
    let codec = crate::bounded_bincode::binary_options(MAX_BYTES);
    let span = Span::dummy();
    for protocol in [true, false] {
        let mut declaration = implementation();
        let receiver = Type::int(span);
        declaration.kind = if protocol {
            ImplKind::Protocol {
                protocol: Path::single(Ident::new("Container", span)),
                protocol_args: List::new(),
                for_type: receiver,
            }
        } else {
            ImplKind::Inherent(receiver)
        };
        let source = Source::new("core.example".into(), &declaration).unwrap();
        let bytes = codec.serialize(&source).unwrap();
        let lazy: Source = codec.deserialize(&bytes).unwrap();
        assert_eq!(source.is_protocol(), protocol);
        assert!(lazy.uniform_requirements().is_none());
        assert_eq!(lazy.clone().is_protocol(), protocol);
        assert!(lazy.parsed.get().is_none());
        assert_eq!(codec.serialize(&lazy).unwrap(), bytes);
    }
}

#[test]
fn json_rejects_bad_ownership_and_invalid_declaration_evidence() {
    let mut declaration = implementation();
    let valid = serde_json::to_string(&declaration).unwrap();
    assert_ne!(
        decode("core.one", &valid).unwrap(),
        decode("core.two", &valid).unwrap()
    );
    assert!(decode("core..example", &valid).is_err());
    let duplicate = declaration.items[0].clone();
    declaration.items.push(duplicate);
    let error = decode(
        "core.example",
        &serde_json::to_string(&declaration).unwrap(),
    )
    .unwrap_err();
    assert!(
        error.to_string().contains("repeated declaration"),
        "{error}"
    );
}

#[test]
fn json_retention_obeys_byte_and_recursion_limits() {
    let error = decode("", &" ".repeat(MAX_BYTES + 1)).unwrap_err();
    assert!(error.to_string().contains("byte budget"), "{error}");

    // Construct nested wire input iteratively, without building a deep AST.
    let declaration = serde_json::to_string(&implementation()).unwrap();
    let leaf = serde_json::to_string(&Type::int(Span::dummy())).unwrap();
    let span = serde_json::to_string(&Span::dummy()).unwrap();
    let start = r#"{"kind":{"Tuple":["#.repeat(MAX_DEPTH);
    let end = format!(r#"]}},"span":{span}}}"#).repeat(MAX_DEPTH);
    let nested = declaration.replace(&leaf, &format!("{start}{leaf}{end}"));
    let error = decode("", &nested).unwrap_err();
    assert!(error.to_string().contains("recursion limit"), "{error}");
}


#[test]
fn binary_replay_retains_the_verified_declaration_with_exact_identity() {
    for owner in ["", "core.example", "core.пример"] {
        let captured = Source::new(owner.into(), &implementation()).unwrap();
        let raw = captured.encode_for_replay().unwrap();
        let codec = crate::bounded_bincode::binary_options(MAX_BYTES);
        assert_eq!(raw.as_slice(), codec.serialize(&captured).unwrap().as_slice());
        let restored = Source::decode_for_replay(&raw).unwrap();
        let first = restored.parsed.get().expect("binary replay already verified");
        assert!(Arc::ptr_eq(first, &restored.clone().declaration_arc().unwrap()));
        assert!(std::ptr::eq(first.as_ref(), restored.declaration_ref().unwrap()));
        assert_eq!(restored, captured);
        assert_eq!(restored.declaration_ref().unwrap(), &implementation());
        assert!(restored.has_unconditional_member("Item"));
        assert_eq!(restored.encode_for_replay().unwrap(), raw);
        let metadata: Source = codec.deserialize(&raw).unwrap();
        assert_eq!(metadata, captured);
        assert!(metadata.parsed.get().is_none());
        let json = serde_json::to_vec(&captured).unwrap();
        assert!(Source::decode_for_replay(&json).is_err());
    }
}

#[test]
fn binary_replay_rejects_invalid_envelopes_and_declarations() {
    let codec = crate::bounded_bincode::binary_options(MAX_BYTES);
    let valid = Source::new("core.example".into(), &implementation()).unwrap();
    let payload = valid.declaration.as_ref();
    let bytes = valid.encode_for_replay().unwrap();
    for end in 0..bytes.len() {
        assert!(Source::decode_for_replay(&bytes.as_slice()[..end]).is_err());
    }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert_eq!(
        Source::decode_for_replay(&trailing).unwrap_err().as_str(),
        "source implementation has trailing bytes"
    );
    let mut inner = payload.to_vec();
    inner.push(0);
    let bad = codec.serialize(&("core.example", inner)).unwrap();
    assert!(Source::decode_for_replay(&bad).unwrap_err().contains("trailing bytes"));
    let mut invalid = bytes.clone();
    invalid[8] = 0xff;
    assert_eq!(
        Source::decode_for_replay(&invalid).unwrap_err().as_str(),
        "source implementation owner is not UTF-8"
    );
    for (name, field) in [("owner", 0), ("declaration", 8 + "core.example".len())] {
        for n in 0..8 {
            let error = Source::decode_for_replay(&bytes.as_slice()[..field + n]).unwrap_err();
            assert_eq!(error.as_str(), format!("source implementation {name} length is truncated"));
        }
        for n in [bytes.len() as u64 - field as u64 - 7, u32::MAX as u64 + 1, u64::MAX] {
            let mut bad = bytes.clone();
            bad.as_mut_slice()[field..field + 8].copy_from_slice(&n.to_le_bytes());
            let error = Source::decode_for_replay(&bad).unwrap_err();
            assert_eq!(error.as_str(), format!("source implementation {name} length exceeds remaining bytes"));
        }
    }
    assert_eq!(
        Source::decode_for_replay(&[0; 16]).unwrap_err().as_str(),
        "source implementation declaration is empty"
    );
    let bad = codec.serialize(&("core..example", payload)).unwrap();
    assert!(Source::decode_for_replay(&bad).unwrap_err().contains("malformed module owner"));
    assert!(Source::decode_for_replay(&vec![0; MAX_BYTES + 1]).unwrap_err().contains("byte budget"));
    let mut duplicate = implementation();
    let item = duplicate.items[0].clone();
    duplicate.items.push(item);
    let bad = codec.serialize(&("core.example", codec.serialize(&duplicate).unwrap())).unwrap();
    assert!(Source::decode_for_replay(&bad).unwrap_err().contains("repeated declaration"));
}

#[test]
fn binary_replay_preserves_depth_and_finite_literal_boundaries() {
    let codec = crate::bounded_bincode::binary_options(MAX_BYTES);
    let wrap = |d: &ImplDecl| codec.serialize(&("", codec.serialize(d).unwrap())).unwrap();
    let span = Span::dummy();
    for literal in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1.25] {
        let mut d = implementation();
        d.items[0].kind = ImplItemKind::Const {
            name: Ident::new("RATE", span),
            ty: Type::new(TypeKind::Path(Path::single(Ident::new("Float", span))), span),
            value: crate::Expr::literal(crate::Literal::float(literal, span)),
        };
        if literal.is_finite() {
            assert_eq!(Source::decode_for_replay(&wrap(&d)).unwrap().declaration_ref().unwrap(), &d);
        } else {
            assert!(Source::decode_for_replay(&wrap(&d)).unwrap_err().contains("nonfinite"));
        }
    }
    // Build a deeply nested *wire* tree from one-layer prefixes. No deeply
    // recursive test serialization and no stack change at either boundary.
    let mut d = implementation();
    let leaf = Type::int(span);
    let end = codec.serialize(&leaf).unwrap();
    let one = Type::new(TypeKind::Tuple(std::iter::once(leaf).collect()), span);
    let outer = codec.serialize(&one).unwrap();
    let pos = outer.windows(end.len()).position(|w| w == end).unwrap();
    let ImplItemKind::Type { ty, .. } = &mut d.items[0].kind else { unreachable!() };
    *ty = one;
    let raw = codec.serialize(&d).unwrap();
    let start = raw.windows(outer.len()).position(|w| w == outer).unwrap();
    let mut nested = raw[..start].to_vec();
    nested.extend_from_slice(&outer[..pos].repeat(MAX_DEPTH));
    nested.extend_from_slice(&end);
    nested.extend_from_slice(&outer[pos + end.len()..].repeat(MAX_DEPTH));
    nested.extend_from_slice(&raw[start + outer.len()..]);
    let bad = codec.serialize(&("", nested)).unwrap();
    assert!(Source::decode_for_replay(&bad).unwrap_err().contains("recursion limit"));
}

#[test]
fn binary_replay_limits_both_fields_together_and_preserves_identity() {
    let declaration = implementation();
    let source = Source::new("".into(), &declaration).unwrap();
    let pad = MAX_BYTES - 16 - source.declaration.len();
    let at_limit = Source::new("x".repeat(pad).into(), &declaration).unwrap();
    let wire = at_limit.encode_for_replay().unwrap();
    assert_eq!(wire.len(), MAX_BYTES);
    let read = Source::decode_for_replay(&wire).unwrap();
    assert_eq!(read, at_limit);
    assert_eq!(read.encode_for_replay().unwrap(), wire);
    let too_long = Source::new("x".repeat(pad + 1).into(), &declaration).unwrap();
    assert_eq!(
        too_long.encode_for_replay().unwrap_err().as_str(),
        "source implementation exceeds byte budget"
    );
    let mut larger = wire;
    larger.push(0);
    assert_eq!(
        Source::decode_for_replay(&larger).unwrap_err().as_str(),
        "source implementation exceeds byte budget"
    );
}

#[test]
fn binary_replay_enforces_fixed_integer_tags_and_inner_roundtrip() {
    let mut raw = Source::new("".into(), &implementation()).unwrap().encode_for_replay().unwrap();
    // Two lengths, empty owner, then ImplDecl.is_unsafe.
    assert_eq!(raw[16], 0);
    for byte in [0, 1] {
        raw[16] = byte;
        let read = Source::decode_for_replay(&raw).unwrap();
        let declaration = read.declaration_ref().unwrap();
        assert_eq!(declaration.is_unsafe, byte == 1);
        assert_eq!(super::encode_binary(declaration).unwrap(), read.declaration);
        assert_eq!(read.encode_for_replay().unwrap(), raw);
    }
    raw[16] = 2;
    let error = Source::decode_for_replay(&raw).unwrap_err();
    assert!(error.contains("invalid u8 while decoding bool"), "{error}");
}
