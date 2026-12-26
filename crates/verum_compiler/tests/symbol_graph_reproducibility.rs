//! Symbol graph bytes are part of the receipt for the published archive.
use verum_common::List;
use verum_compiler::symbol_graph_baked::{BakedSymbolGraph, EncodedFunction};

fn graph(permuted: bool, key: &str, callee: &str, reverse_targets: bool) -> BakedSymbolGraph {
    let entries = ["z".into(), "a".into()];
    let function = |name: &str, module, targets: &[&str]| EncodedFunction {
        name: name.into(),
        module,
        callees: targets.iter().map(|s| (*s).into()).collect(),
    };
    let mut functions = [
        function("z.call", 0, &["external", callee, "external"]),
        function("a.call", 1, &["z.call"]),
        function("z.call", 1, &["discarded"]),
    ];
    let (first, last) = if reverse_targets {
        ("a.call", "z.call")
    } else {
        ("z.call", "a.call")
    };
    let mut leaves = [
        ("call".into(), [first.into()].into()),
        (key.into(), ["a.call".into()].into()),
        ("call".into(), [last.into()].into()),
    ];
    let mut prefixes = [
        ("z".into(), ["z.call".into()].into()),
        ("a".into(), ["a.call".into()].into()),
        ("combined".into(), [first.into(), last.into()].into()),
    ];
    if permuted {
        functions.swap(0, 1);
        leaves.swap(0, 1);
        prefixes.reverse();
    }
    BakedSymbolGraph::from_parts(&entries, &functions, &leaves, &prefixes)
}

#[test]
fn map_order_does_not_change_strings_owners_or_target_order() {
    let a = graph(false, "aux", "a.call", false);
    let b = graph(true, "aux", "a.call", false);
    assert_eq!(a.as_bytes(), b.as_bytes());
    assert_eq!(a.function_count(), 2);
    assert_eq!(a.entry_name(0), "z");
    assert_eq!(a.entry_index("a"), Some(1));
    assert_eq!(a.module_of("z.call"), Some(0));
    let z = a.function_index("z.call").unwrap();
    assert_eq!(
        a.callees(z).collect::<List<_>>().as_slice(),
        &["external", "a.call", "external"]
    );
    for matches in [
        a.leaf_matches("call").unwrap().collect::<List<_>>(),
        a.prefix_matches("combined").unwrap().collect::<List<_>>(),
    ] {
        assert_eq!(
            matches.as_slice(),
            &[z, a.function_index("a.call").unwrap()]
        );
    }
}

#[test]
fn changed_callee_key_and_target_order_remain_observable() {
    let original = graph(false, "aux", "a.call", false);
    let callee = graph(false, "aux", "different", false);
    let key = graph(false, "another", "a.call", false);
    let order = graph(false, "aux", "a.call", true);
    for changed in [&callee, &key, &order] {
        assert_ne!(original.as_bytes(), changed.as_bytes());
    }
    let z = callee.function_index("z.call").unwrap();
    assert_eq!(callee.callees(z).nth(1), Some("different"));
    assert!(key.leaf_matches("aux").is_none());
    assert_eq!(key.leaf_match_count("another"), 1);
    assert_eq!(order.leaf_matches("call").unwrap().last(), Some(z));
    assert_eq!(order.prefix_matches("combined").unwrap().last(), Some(z));
}

#[test]
fn shared_rows_preserve_exact_ids_markers_and_unresolved_names() {
    let mut source = List::new();
    for name in ["z.fn", "entry", "a.fn"] {
        source.push(EncodedFunction {
            name: name.into(),
            module: if name == "z.fn" { 1 } else { 0 },
            callees: ["entry", "a.fn", "type:T", "unknown.fn", "entry", "z.fn"]
                .into_iter()
                .map(Into::into)
                .collect(),
        });
    }
    source.push(EncodedFunction {
        name: "z.empty".into(),
        module: 0,
        callees: Default::default(),
    });
    let entries = ["entry".into(), "other".into()];
    let graph = BakedSymbolGraph::from_parts(&entries, &source, &[], &[]);
    assert_eq!(graph.function_index("entry"), Some(1));
    assert_eq!(graph.entry_index("entry"), Some(0));
    assert_eq!(graph.function_index("other"), None);
    assert_eq!(graph.function_name(3), "z.fn");
    assert_eq!(graph.module_of_index(3), 1);
    assert_eq!(graph.callee_targets(2).count(), 0);
    for idx in [0, 1, 3] {
        assert!(graph.callee_targets(idx).eq([
            ("entry", Some(1)),
            ("a.fn", Some(0)),
            ("type:T", None),
            ("unknown.fn", None),
            ("entry", Some(1)),
            ("z.fn", Some(3)),
        ]));
    }
    let original_len = graph.as_bytes().len();
    source[0].callees.reverse();
    let different = BakedSymbolGraph::from_parts(&entries, &source, &[], &[]);
    assert_eq!(different.as_bytes().len() - original_len, 7 * 4);
    assert_eq!(different.callee_targets(3).next(), Some(("z.fn", Some(3))));
}

#[test]
fn graph_header_rejects_old_versions_impossible_counts_and_offsets() {
    use std::borrow::Cow;
    for g in [
        graph(false, "aux", "a.call", false),
        BakedSymbolGraph::from_parts(&[], &[], &[], &[]),
    ] {
        let read = |bytes: &[u8]| BakedSymbolGraph::from_bytes(Cow::Owned(bytes.to_owned()));
        let bytes = g.as_bytes();
        assert!(read(bytes).is_some());
        assert!(read(&bytes[..bytes.len() - 1]).is_none());
        for slot in 0..22 {
            let mut bad = bytes.to_owned();
            let value: u32 = if slot == 1 { 5 } else { u32::MAX };
            bad[slot * 4..slot * 4 + 4].copy_from_slice(&value.to_le_bytes());
            assert!(read(&bad).is_none(), "header slot {slot}");
        }
    }
}
