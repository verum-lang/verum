//! One common fine key must survive all readers before an attempt is issued.
use verum_proof::{
    common_reply::{
        self, Evidence, Failure, Goal, Inventory, Key, Kind, Reader,
        Support::{Disjoint, NotExcluded},
    },
    one_loss::{self, Input, Node, Probe, World},
};

const A: u128 = 1;
const B: u128 = 2;
const C: u128 = 4;
const X: u128 = 1;
const Y: u128 = 2;

const KEYS: [Key<'static>; 3] = [
    Key {
        form: "copy",
        slot: 0,
        context: "alpha",
        frame: Some(0),
    },
    Key {
        form: "copy",
        slot: 0,
        context: "beta",
        frame: Some(0),
    },
    Key {
        form: "copy",
        slot: 1,
        context: "gamma",
        frame: Some(1),
    },
];

const BC: Reader<'static> = Reader {
    id: "r0",
    kind: Kind::Fine,
    menus: &[Some(B | C); 3],
};
const AC: Reader<'static> = Reader {
    id: "r1",
    kind: Kind::Fine,
    menus: &[Some(A | C); 3],
};
const AB: Reader<'static> = Reader {
    id: "r2",
    kind: Kind::Fine,
    menus: &[Some(A | B); 3],
};
const FIXED: Reader<'static> = Reader {
    id: "captured",
    kind: Kind::Fixed,
    menus: &[Some(Y), Some(Y), Some(X)],
};
const INVENTORY: Inventory<'static> = Inventory {
    keys: &KEYS,
    frames: &["X", "Y"],
    readers: &[BC, AC, FIXED],
};
const PROBES: [Probe<'static>; 3] = [
    Probe {
        id: "p",
        cost: 1,
        available: Some(true),
    },
    Probe {
        id: "q",
        cost: 2,
        available: Some(true),
    },
    Probe {
        id: "s",
        cost: 1,
        available: Some(true),
    },
];
const TABLE: Input<'static> = Input {
    scope: "addressed-replies/1",
    session: "attempt",
    probes: &PROBES,
    budget: 3,
    worlds: &[
        World {
            id: "left",
            decision: "L",
            predictions: &[Some("0"); 3],
        },
        World {
            id: "right",
            decision: "R",
            predictions: &[Some("1"); 3],
        },
    ],
};
const L: Node<'static> = Node::Decide {
    decision: "L",
    worlds: &["left"],
};
const R: Node<'static> = Node::Decide {
    decision: "R",
    worlds: &["right"],
};
const TREE: [Node<'static>; 6] = [
    Node::Ask {
        probe: 0,
        cost: 1,
        branches: &[("0", 1), ("1", 2)],
        absent: Some(3),
    },
    L,
    R,
    Node::Ask {
        probe: 1,
        cost: 2,
        branches: &[("0", 4), ("1", 5)],
        absent: None,
    },
    L,
    R,
];

fn offer<'a>(table: Input<'a>, inventory: Inventory<'a>) -> Evidence<'a> {
    Evidence {
        inventory,
        strategy: one_loss::Evidence {
            input: table,
            nodes: &TREE,
            worst_cost: 3,
        },
    }
}

fn check<'a>(inventory: Inventory<'a>) -> Result<common_reply::Checked<'a>, Failure> {
    common_reply::replay(
        Goal::Closed {
            table: TABLE,
            inventory,
        },
        &offer(TABLE, inventory),
    )
}

#[test]
fn pairwise_agreement_cannot_authorize_a_paid_absence() {
    for (readers, keys) in [([BC, AC], C), ([AC, AB], A), ([AB, BC], B)] {
        let checked = check(Inventory {
            readers: &readers,
            ..INVENTORY
        })
        .unwrap();
        assert_eq!(checked.support(), &[NotExcluded { keys }; 3]);
    }
    let inventory = Inventory {
        readers: &[BC, AC, AB],
        ..INVENTORY
    };
    // The original strategy accepts both the reply and the paid loss.
    let submitted = offer(TABLE, inventory);
    assert_eq!(
        one_loss::replay(one_loss::Goal::Closed(TABLE), &submitted.strategy)
            .unwrap()
            .worst_cost(),
        3
    );
    assert_eq!(
        check(inventory).unwrap_err(),
        Failure::Incompatible {
            node: 0,
            probe: 0,
            first_empty: 2,
        }
    );
    // The gate must run before the budget check.
    let poor = Input { budget: 0, ..TABLE };
    assert!(matches!(
        common_reply::replay(
            Goal::Closed {
                table: poor,
                inventory
            },
            &offer(poor, inventory)
        ),
        Err(Failure::Incompatible { node: 0, .. })
    ));
}

#[test]
fn fixed_frames_filter_the_same_fine_key_before_every_choice() {
    for readers in [[BC, AC, FIXED], [BC, FIXED, AC], [FIXED, BC, AC]] {
        let approved = Inventory {
            readers: &readers,
            ..INVENTORY
        };
        let checked = check(approved).unwrap();
        assert_eq!(checked.inventory(), approved);
        assert_eq!(
            checked.support(),
            &[
                NotExcluded { keys: C },
                NotExcluded { keys: C },
                Disjoint { first_empty: 2 }
            ]
        );
        assert_eq!(checked.strategy().input(), TABLE);
        assert_eq!(checked.strategy().histories(), 4);
        assert_eq!(checked.strategy().worst_cost(), 3);
    }
    // Both observers individually admit X. Their only common key C maps to Y.
    let only_x = Reader {
        menus: &[Some(X); 3],
        ..FIXED
    };
    assert!(matches!(
        check(Inventory {
            readers: &[BC, AC, only_x],
            ..INVENTORY
        }),
        Err(Failure::Incompatible { node: 0, .. })
    ));
    // The incompatible probe is reached only after the first loss.
    let backup = Reader {
        menus: &[Some(Y), Some(X), Some(X)],
        ..FIXED
    };
    assert_eq!(
        check(Inventory {
            readers: &[BC, AC, backup],
            ..INVENTORY
        })
        .unwrap_err(),
        Failure::Incompatible {
            node: 3,
            probe: 1,
            first_empty: 2
        }
    );
}

#[test]
fn a_common_key_never_grants_availability_or_changes_the_price() {
    for (available, cost, expected) in [
        (Some(false), 1, one_loss::Failure::Unavailable(0)),
        (None, 1, one_loss::Failure::Open),
        (Some(true), 2, one_loss::Failure::Price(0)),
    ] {
        let mut probes = PROBES;
        probes[0].available = available;
        probes[0].cost = cost;
        let table = Input {
            probes: &probes,
            ..TABLE
        };
        let goal = Goal::Closed {
            table,
            inventory: INVENTORY,
        };
        assert_eq!(
            common_reply::support(goal).unwrap()[0],
            NotExcluded { keys: C }
        );
        assert_eq!(
            common_reply::replay(goal, &offer(table, INVENTORY)).unwrap_err(),
            Failure::Strategy(expected)
        );
    }
}

#[test]
fn evidence_cannot_replace_reader_scope_projection_or_strategy() {
    let goal = Goal::Closed {
        table: TABLE,
        inventory: INVENTORY,
    };
    let mut changed = KEYS;
    changed[0].frame = Some(1);
    for inventory in [
        Inventory {
            readers: &[BC, AC],
            ..INVENTORY
        },
        Inventory {
            readers: &[AC, BC, FIXED],
            ..INVENTORY
        },
        Inventory {
            keys: &changed,
            ..INVENTORY
        },
    ] {
        assert_eq!(
            common_reply::replay(goal, &offer(TABLE, inventory)).unwrap_err(),
            Failure::InputMismatch
        );
    }
    let other = Input {
        session: "next",
        ..TABLE
    };
    assert_eq!(
        common_reply::replay(goal, &offer(other, INVENTORY)).unwrap_err(),
        Failure::Strategy(one_loss::Failure::InputMismatch)
    );
}

#[test]
fn incomplete_or_oversized_tables_never_certify_disjointness() {
    assert_eq!(common_reply::support(Goal::Open), Err(Failure::Open));
    assert_eq!(
        common_reply::support(Goal::Universal),
        Err(Failure::Unsupported)
    );
    let mut partial = KEYS;
    partial[0].frame = None;
    assert_eq!(
        check(Inventory {
            keys: &partial,
            ..INVENTORY
        })
        .unwrap_err(),
        Failure::MissingProjection { key: 0 }
    );
    let unknown = Reader {
        menus: &[Some(X), Some(X), None],
        ..FIXED
    };
    let short = Reader {
        menus: &[Some(X); 2],
        ..FIXED
    };
    for inventory in [
        Inventory {
            readers: &[],
            ..INVENTORY
        },
        Inventory {
            readers: &[BC, AC, AB, unknown],
            ..INVENTORY
        },
        Inventory {
            readers: &[BC, AC, AB, short],
            ..INVENTORY
        },
    ] {
        assert_eq!(check(inventory).unwrap_err(), Failure::Open);
    }
    let bad = Reader {
        menus: &[Some(4); 3],
        ..FIXED
    };
    let duplicate = Key {
        frame: Some(1),
        ..KEYS[0]
    };
    for inventory in [
        Inventory {
            keys: &[KEYS[0], duplicate],
            ..INVENTORY
        },
        Inventory {
            readers: &[BC, BC],
            ..INVENTORY
        },
        Inventory {
            readers: &[BC, AC, AB, bad],
            ..INVENTORY
        },
    ] {
        assert_eq!(check(inventory).unwrap_err(), Failure::InvalidScope);
    }
    let too_many = Inventory {
        readers: &[BC; 129],
        ..INVENTORY
    };
    assert_eq!(check(too_many).unwrap_err(), Failure::ResourceExhausted);
}

#[test]
fn high_key_bit_and_empty_menu_are_distinct_from_an_unknown_menu() {
    let mut keys = [KEYS[0]; 128];
    for (i, key) in keys.iter_mut().enumerate() {
        key.slot = i as u64;
    }
    let high = 1u128 << 127;
    let menu = [Some(high), Some(0), Some(high)];
    let reader = Reader { menus: &menu, ..BC };
    let readers = [
        reader,
        Reader {
            menus: &[Some(X); 3],
            ..FIXED
        },
    ];
    let inventory = Inventory {
        keys: &keys,
        readers: &readers,
        ..INVENTORY
    };
    let goal = Goal::Closed {
        table: TABLE,
        inventory,
    };
    assert_eq!(
        &*common_reply::support(goal).unwrap(),
        &[
            NotExcluded { keys: high },
            Disjoint { first_empty: 0 },
            NotExcluded { keys: high },
        ]
    );
    let unreported = Reader {
        menus: &[Some(A), None, Some(A)],
        ..BC
    };
    let incomplete = [unreported];
    assert_eq!(
        check(Inventory {
            readers: &incomplete,
            ..inventory
        })
        .unwrap_err(),
        Failure::Open
    );
}

#[test]
fn approve_readers_then_pin_the_tree_before_replaying_a_paid_loss() {
    use verum_proof::one_loss_execution::{
        self as execution, Approval, Entry, Offer, Reason, Status,
    };

    fn proposal<'a>(nodes: &'a [Node<'a>]) -> Evidence<'a> {
        Evidence {
            inventory: Inventory {
                keys: &KEYS,
                frames: &["X", "Y"],
                readers: &[BC, AC, FIXED],
            },
            strategy: one_loss::Evidence {
                input: TABLE,
                nodes,
                worst_cost: 3,
            },
        }
    }
    // The reviewer fixes the roster and probe order independently of the tree.
    let goal = Goal::Closed {
        table: TABLE,
        inventory: INVENTORY,
    };
    let admitted = common_reply::replay(goal, &proposal(&TREE)).unwrap();
    let plan = execution::plan_digest(admitted.strategy());
    let trial = Approval {
        plan,
        world: "right",
    };

    // The channel recorded p lost and q returning 1. Construct the journal
    // separately from the next offers which the replay is expected to issue.
    let p = Offer {
        plan,
        node: 0,
        probe: "p",
        cost: 1,
    };
    let q = Offer {
        plan,
        node: 3,
        probe: "q",
        cost: 2,
    };
    let log = [
        Entry {
            issued: p,
            observed: None,
        },
        Entry {
            issued: q,
            observed: Some("1"),
        },
    ];
    let start = execution::replay(trial, admitted.strategy(), "right", &[]).unwrap();
    assert_eq!(start.status(), Status::Pending(p));
    let prefix = start.advance(log[0]).unwrap();
    assert_eq!(prefix.status(), Status::Pending(q));
    assert_eq!((prefix.live(), prefix.remaining()), (0b11, 2));
    let end = execution::replay(trial, admitted.strategy(), "right", &log).unwrap();
    assert_eq!(end.status(), Status::Determined("R"));
    assert_eq!(end.status(), prefix.advance(log[1]).unwrap().status());
    assert_eq!((end.live(), end.spent(), end.remaining()), (0b10, 3, 0));

    // s has p's price and predictions. The bare tree accepts it, but its
    // reader intersection is empty, so there can be no approved paid loss.
    let mut blocked = TREE;
    blocked[0] = Node::Ask {
        probe: 2,
        cost: 1,
        branches: &[("0", 1), ("1", 2)],
        absent: Some(3),
    };
    let candidate = proposal(&blocked);
    assert!(one_loss::replay(one_loss::Goal::Closed(TABLE), &candidate.strategy).is_ok());
    assert_eq!(
        common_reply::replay(goal, &candidate).unwrap_err(),
        Failure::Incompatible {
            node: 0,
            probe: 2,
            first_empty: 2
        }
    );

    // An equally priced admissible tree moves the loss continuation to 1.
    // Neither the whole tree nor its q offer can replace the approved prefix.
    let mut other = TREE;
    other.swap(1, 3);
    other[0] = Node::Ask {
        probe: 0,
        cost: 1,
        branches: &[("0", 3), ("1", 2)],
        absent: Some(1),
    };
    let rival = common_reply::replay(goal, &proposal(&other)).unwrap();
    assert_eq!(
        execution::replay(trial, rival.strategy(), "right", &log)
            .unwrap_err()
            .reason,
        Reason::Plan
    );
    let mut spliced = log;
    spliced[1].issued.node = 1;
    assert_eq!(
        execution::replay(trial, admitted.strategy(), "right", &spliced).unwrap_err(),
        execution::Failure {
            at: 1,
            reason: Reason::Prefix,
            spent: 1
        }
    );
}

#[test]
fn fixed_frames_need_approved_keys_and_total_projection_before_intersection() {
    let readers = [Reader {
        menus: &[Some(X); 3],
        ..FIXED
    }];
    let mut inventory = Inventory {
        frames: &["X"],
        keys: &[],
        readers: &readers,
    };
    assert_eq!(check(inventory).unwrap_err(), Failure::MissingFineKeys);
    let partial = [
        KEYS[0],
        Key {
            frame: None,
            ..KEYS[1]
        },
    ];
    inventory.keys = &partial;
    assert_eq!(
        check(inventory).unwrap_err(),
        Failure::MissingProjection { key: 1 }
    );
    // Equal projected frames preserve both distinct fine keys.
    inventory.keys = &KEYS[..2];
    assert_eq!(
        check(inventory).unwrap().support(),
        &[NotExcluded { keys: A | B }; 3]
    );
    // Closed projection with no key over X is a real exclusion.
    inventory.frames = &["X", "Y"];
    inventory.keys = &KEYS[2..];
    assert_eq!(
        check(inventory).unwrap_err(),
        Failure::Incompatible {
            node: 0,
            probe: 0,
            first_empty: 0
        }
    );
}
