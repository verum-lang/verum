//! Four fixed worlds from GST 4baa8e16, one-loss-replay.test.mjs.
//! The same tree remains valid under either naming of the direct probe.
use verum_proof::one_loss::{Failure::*, Node::*, *};

#[path = "one_loss/execution.rs"]
mod execution;

const PROBES: [Probe<'static>; 4] = [
    Probe {
        id: "a",
        cost: 2,
        available: Some(true),
    },
    Probe {
        id: "b",
        cost: 1,
        available: Some(true),
    },
    Probe {
        id: "c",
        cost: 1,
        available: Some(true),
    },
    Probe {
        id: "d",
        cost: 1,
        available: Some(true),
    },
];
const ROWS: [World<'static>; 4] = [
    World {
        id: "w0",
        decision: "D0",
        predictions: &[Some("0"), Some("0"), Some("0"), Some("0")],
    },
    World {
        id: "w1",
        decision: "D1",
        predictions: &[Some("1"), Some("0"), Some("1"), Some("1")],
    },
    World {
        id: "w2",
        decision: "D2",
        predictions: &[Some("2"), Some("1"), Some("0"), Some("1")],
    },
    World {
        id: "w3",
        decision: "D3",
        predictions: &[Some("3"), Some("1"), Some("1"), Some("0")],
    },
];
const TABLE: Input<'static> = Input {
    scope: "one-loss/4baa8e16/0000-1011-2101-3110",
    session: "one-loss-replay",
    budget: 3,
    probes: &PROBES,
    worlds: &ROWS,
};

fn ask(
    probe: usize,
    branches: &'static [(&'static str, usize)],
    absent: Option<usize>,
) -> Node<'static> {
    Ask {
        probe,
        cost: PROBES[probe].cost,
        branches,
        absent,
    }
}

fn tree() -> [Node<'static>; 18] {
    let w0 = Decide {
        decision: "D0",
        worlds: &["w0"],
    };
    let w1 = Decide {
        decision: "D1",
        worlds: &["w1"],
    };
    let w2 = Decide {
        decision: "D2",
        worlds: &["w2"],
    };
    let w3 = Decide {
        decision: "D3",
        worlds: &["w3"],
    };
    [
        ask(1, &[("0", 1), ("1", 2)], Some(3)),
        ask(2, &[("0", 4), ("1", 5)], Some(6)),
        ask(2, &[("0", 7), ("1", 8)], Some(9)),
        // Losing b leaves all four worlds. The direct probe costs two.
        ask(0, &[("0", 10), ("1", 11), ("2", 12), ("3", 13)], None),
        w0,
        w1,
        ask(3, &[("0", 14), ("1", 15)], None),
        w2,
        w3,
        ask(3, &[("1", 16), ("0", 17)], None),
        w0,
        w1,
        w2,
        w3,
        w0,
        w1,
        w2,
        w3,
    ]
}

fn check(input: Input<'_>, nodes: &[Node<'_>], worst_cost: u64) -> Result<(u64, usize), Failure> {
    replay(
        Goal::Closed(input),
        &Evidence {
            input,
            nodes,
            worst_cost,
        },
    )
    .map(|result| {
        assert_eq!(input, result.input());
        assert!(std::ptr::eq(nodes, result.nodes()));
        (result.worst_cost(), result.histories())
    })
}

#[test]
fn all_worlds_and_every_loss_position_are_charged() {
    let nodes = tree();
    // Four worlds, each with no loss or a loss on the first or second attempt.
    assert_eq!(check(TABLE, &nodes, 3), Ok((3, 12)));
    assert_eq!(check(TABLE, &nodes, 2), Err(WorstCost));
    assert_eq!(
        check(Input { budget: 2, ..TABLE }, &nodes, 3),
        Err(OverBudget(3))
    );
    let mut changed = PROBES;
    changed[0].id = "z";
    let other = Input {
        probes: &changed,
        ..TABLE
    };
    assert_eq!(check(other, &nodes, 3), Ok((3, 12)));
    let old = Evidence {
        input: TABLE,
        nodes: &nodes,
        worst_cost: 3,
    };
    for goal in [
        other,
        Input {
            session: "other",
            ..TABLE
        },
        Input { budget: 4, ..TABLE },
        Input {
            worlds: &ROWS[..3],
            ..TABLE
        },
    ] {
        assert_eq!(replay(Goal::Closed(goal), &old).unwrap_err(), InputMismatch);
    }
    assert_eq!(replay(Goal::Open, &old).unwrap_err(), Open);
    assert_eq!(replay(Goal::Universal, &old).unwrap_err(), Unsupported);
    changed[0].available = None;
    assert_eq!(
        check(
            Input {
                probes: &changed,
                ..TABLE
            },
            &nodes,
            3
        ),
        Err(Open)
    );
    changed[0].available = Some(false);
    assert_eq!(
        check(
            Input {
                probes: &changed,
                ..TABLE
            },
            &nodes,
            3
        ),
        Err(Unavailable(3))
    );
    assert_eq!(
        check(
            Input {
                worlds: &[ROWS[0]; 129],
                ..TABLE
            },
            &nodes,
            3
        ),
        Err(ResourceExhausted)
    );
}

#[test]
fn reject_hidden_choices_reuse_and_incomplete_trees() {
    let bad = |i: usize, node: Node<'static>, reason| {
        let mut nodes = tree();
        nodes[i] = node;
        assert_eq!(check(TABLE, &nodes, 3), Err(reason));
    };
    bad(0, ask(1, &[("0", 1), ("1", 2)], None), Loss(0));
    bad(6, ask(3, &[("0", 14), ("1", 15)], Some(16)), Loss(6));
    bad(1, ask(1, &[("0", 4), ("1", 5)], Some(6)), Repeated(1));
    bad(3, ask(1, &[("0", 10), ("1", 11)], None), Repeated(3));
    bad(
        0,
        Ask {
            probe: 1,
            cost: 0,
            branches: &[("0", 1), ("1", 2)],
            absent: Some(3),
        },
        Price(0),
    );
    // Same reply must not permit separate branches for different hidden worlds.
    bad(
        0,
        ask(1, &[("0", 1), ("0", 2), ("1", 3)], Some(4)),
        Branches(0),
    );
    bad(
        3,
        ask(0, &[("0", 10), ("1", 11), ("2", 12)], None),
        Branches(3),
    );
    bad(0, ask(1, &[("0", 1), ("1", 1)], Some(3)), Tree(0));
    bad(0, ask(1, &[("0", 0), ("1", 2)], Some(3)), Tree(0));
    bad(9, ask(3, &[("0", 16), ("1", 17)], None), Decision(16));
    bad(
        10,
        Decide {
            decision: "D0",
            worlds: &["w0", "w1"],
        },
        Decision(10),
    );
    assert_eq!(check(TABLE, &tree()[..17], 3), Err(Tree(9)));
}

#[test]
fn missing_forecast_is_not_the_visible_loss() {
    let mut rows = ROWS;
    rows[0].predictions = &[Some("0"), Some("0"), Some("0"), None];
    let mut nodes = tree();
    let input = Input {
        worlds: &rows,
        budget: 4,
        ..TABLE
    };
    assert_eq!(
        check(input, &nodes, 3),
        Err(UnknownForecast { node: 6, world: 0 })
    );
    // Probe d now occurs only below b=1. World w0 is no longer live there.
    nodes[6] = ask(0, &[("0", 14), ("1", 15)], None);
    assert_eq!(check(input, &nodes, 4), Ok((4, 12)));
    rows[0].predictions = &[Some("0"), None, Some("0"), None];
    assert_eq!(
        check(
            Input {
                worlds: &rows,
                ..TABLE
            },
            &nodes,
            3
        ),
        Err(UnknownForecast { node: 0, world: 0 })
    );
}

#[test]
fn one_decision_can_cover_multiple_rows_but_none_can_be_dropped() {
    let mut rows = [ROWS[0], ROWS[1]];
    rows[1].decision = "D0";
    let input = Input {
        worlds: &rows,
        budget: 0,
        ..TABLE
    };
    let leaf = Decide {
        decision: "D0",
        worlds: &["w0", "w1"],
    };
    assert_eq!(check(input, &[leaf], 0), Ok((0, 2)));
    assert_eq!(check(input, &[leaf, leaf], 0), Err(Tree(1)));
    assert_eq!(check(input, &[tree()[4]], 0), Err(Decision(0)));
    assert_eq!(
        check(
            Input {
                worlds: &[],
                ..TABLE
            },
            &[leaf],
            0
        ),
        Err(InvalidScope)
    );
}

#[test]
fn zero_price_consumes_the_probe_and_maximum_price_cannot_wrap() {
    let mut probes = PROBES;
    let mut nodes = tree();
    for price in [0, u64::MAX] {
        probes[1].cost = price;
        nodes[0] = Ask {
            probe: 1,
            cost: price,
            branches: &[("0", 1), ("1", 2)],
            absent: Some(3),
        };
        let input = Input {
            budget: u64::MAX,
            probes: &probes,
            ..TABLE
        };
        if price == 0 {
            assert_eq!(check(input, &nodes, 2), Ok((2, 12)));
            let mut reused = nodes;
            reused[3] = nodes[0];
            assert_eq!(check(input, &reused, 2), Err(Repeated(3)));
        } else {
            assert_eq!(check(input, &nodes, 0), Err(OverBudget(1)));
        }
    }
    probes[0].id = probes[1].id;
    let duplicate = Input {
        probes: &probes,
        ..TABLE
    };
    assert_eq!(check(duplicate, &nodes, 3), Err(InvalidScope));
}
