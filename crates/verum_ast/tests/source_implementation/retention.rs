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
