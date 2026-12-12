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
