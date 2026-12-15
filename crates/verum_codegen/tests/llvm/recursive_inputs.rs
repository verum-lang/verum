//! Native receiver forwarding across recursive, fully observed calls (T5302).
use super::{
    Incoming::{Cell, Parameter},
    List, Requirements, prove_inputs,
};

#[test]
fn a_recursive_receiver_reaches_both_the_partition_and_the_leaf() {
    let edges = Requirements::from_iter([
        ((1, 0), List::from_iter([(0, Cell { indexed: false })])),
        (
            (2, 0),
            List::from_iter([(1, Parameter(0)), (2, Parameter(0)), (2, Parameter(0))]),
        ),
        ((3, 1), List::from_iter([(2, Parameter(0))])),
    ]);
    let proof = prove_inputs(&edges);
    assert!(!proof[&1][&0]);
    assert!(!proof[&2][&0]);
    assert!(!proof[&3][&1]);
}

#[test]
fn a_missing_caller_or_an_unseeded_component_defeats_even_a_direct_cell() {
    let mut edges = Requirements::from_iter([
        (
            (1, 0),
            List::from_iter([(0, Cell { indexed: false }), (2, Parameter(1))]),
        ),
        ((2, 1), List::from_iter([(1, Parameter(0))])),
        (
            (3, 0),
            List::from_iter([(2, Parameter(1)), (0, Cell { indexed: true })]),
        ),
        ((4, 0), List::from_iter([(4, Parameter(0))])),
    ]);
    let proof = prove_inputs(&edges);
    assert!(!proof[&1][&0]);
    assert!(!proof[&2][&1]);
    assert!(proof[&3][&0]);
    assert!(!proof.contains_key(&4));
    for missing in [(4, Parameter(0)), (1, Parameter(1)), (99, Parameter(0))] {
        edges.get_mut(&(2, 1)).unwrap().push(missing);
        assert!(prove_inputs(&edges).is_empty());
        edges.get_mut(&(2, 1)).unwrap().pop();
    }
}

#[test]
fn indexed_provenance_propagates_through_backedges_and_long_chains() {
    let mut edges = Requirements::from_iter([
        (
            (1, 1),
            List::from_iter([(0, Cell { indexed: false }), (2, Parameter(0))]),
        ),
        (
            (2, 0),
            List::from_iter([(1, Parameter(1)), (0, Cell { indexed: true })]),
        ),
    ]);
    for id in 3..=4096 {
        edges.insert((id, 0), List::from_iter([(id - 1, Parameter(0))]));
    }
    let proof = prove_inputs(&edges);
    assert_eq!(proof.len(), 4096);
    assert!(proof[&1][&1]);
    assert!(proof[&4096][&0]);
}
