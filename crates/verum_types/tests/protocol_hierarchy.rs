//! A traversal budget limits what the protocol checker can prove (T5937).
use verum_common::{List, Map, Text};
use verum_types::protocol::{
    Protocol, ProtocolBound, ProtocolChecker, ProtocolConstraints, ProtocolError,
    ProtocolErrorKind, ProtocolKind, UnifiedProtocolError,
};

fn protocol(name: &str, supers: &[&str]) -> Protocol {
    Protocol {
        source_parameters: None,
        constraints: ProtocolConstraints::declared_simple(0),
        name: name.into(),
        kind: ProtocolKind::Constraint,
        type_params: List::new(),
        methods: Map::new(),
        associated_types: Map::new(),
        associated_consts: Map::new(),
        super_protocols: supers
            .iter()
            .map(|name| ProtocolBound::object(name))
            .collect(),
        specialization_info: None,
        defining_crate: None,
        span: Default::default(),
    }
}

fn chain_at_limit() -> ProtocolChecker {
    // Forward references keep setup linear. Only the final probe needs to
    // traverse the full chain on the ordinary test thread stack.
    let mut checker = ProtocolChecker::new();
    for i in 0..2047 {
        checker
            .register_protocol(protocol(
                &format!("graph.P{i}"),
                &[&format!("graph.P{}", i + 1)],
            ))
            .unwrap();
    }
    checker
        .register_protocol(protocol("graph.P2047", &[]))
        .unwrap();
    checker
}

#[test]
fn a_shared_ancestor_costs_one_step_and_overflow_reports_the_first_unvisited_name() {
    let mut checker = chain_at_limit();
    // The last node is reachable twice, but only 2048 names are distinct.
    checker
        .register_protocol(protocol("graph.P0", &["graph.P1", "graph.P2047"]))
        .unwrap();
    let root = Text::from("graph.Root");
    let error = checker
        .register_protocol(protocol(root.as_str(), &["graph.P0"]))
        .expect_err("a 2049th distinct name must exceed the work budget");
    assert!(matches!(
        &error,
        ProtocolError::HierarchyLimitExceeded { protocol, next, limit: 2048 }
            if protocol.as_str() == "graph.Root" && next.as_str() == "graph.P2047"
    ));
    assert_eq!(error.kind(), ProtocolErrorKind::HierarchyLimitExceeded);
    assert!(error.kind().meta().is_resource_limit);
    assert!(!error.kind().meta().is_graph_property);
    assert!(error.to_string().contains("2048"));
    assert_eq!(
        UnifiedProtocolError::from(error).inner_kind_name(),
        "protocol/hierarchy_limit_exceeded"
    );
    assert!(!checker.has_protocol(&root));
    checker.check_hierarchy_cycles(&"graph.P0".into()).unwrap();
}

#[test]
fn a_back_edge_at_the_limit_proves_a_cycle_and_preserves_the_previous_binding() {
    let mut checker = chain_at_limit();
    let error = checker
        .register_protocol(protocol("graph.P2047", &["graph.P0"]))
        .expect_err("the last edge closes a 2048-node cycle");
    assert_eq!(error.kind(), ProtocolErrorKind::CyclicInheritance);
    assert!(error.kind().meta().is_graph_property);
    assert!(!error.kind().meta().is_resource_limit);
    let ProtocolError::CyclicInheritance { protocol, cycle } = error else {
        panic!("expected a cycle witness");
    };
    assert_eq!(protocol, "graph.P2047");
    assert_eq!(cycle.len(), 2048);
    assert_eq!(cycle[0], protocol);
    assert_eq!(cycle[2047], "graph.P2046");
    assert!(
        checker
            .get_protocol(&protocol)
            .unwrap()
            .super_protocols
            .is_empty()
    );
    checker.check_hierarchy_cycles(&"graph.P0".into()).unwrap();
}
