use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    graph_observations::{Failure::Graph, Status::*, *},
    graph_provenance::{self as graph, Edge, Failure as G, Kind, Outcome::*, Proof::*},
};

const fn row(vertex: usize) -> Observation<'static> {
    Observation {
        vertex,
        field: "raw",
        text: "🟢xx",
        status: Available,
    }
}
const fn addr(observation: usize) -> Address {
    Address {
        observation,
        start: 0,
        end: 2,
    }
}

// Identical events 0 and 1 are different physical observations. Two
// parallel edges depend on them independently. Both continue via edge 2.
const ROWS: [Observation<'static>; 4] = [row(0), row(0), row(1), row(2)];
const A: Edge = Edge {
    from: 0,
    to: 1,
    kind: Kind::Context,
};
const BASES: [Basis<'static>; 3] = [
    Basis {
        edge: 0,
        from: &[addr(0)],
        to: &[addr(2)],
    },
    Basis {
        edge: 1,
        from: &[addr(1)],
        to: &[addr(2)],
    },
    Basis {
        edge: 2,
        from: &[
            addr(2),
            Address {
                observation: 2,
                start: 2,
                end: 3,
            },
        ],
        to: &[addr(3)],
    },
];
const FIXED: Input<'static> = Input {
    graph: graph::Input {
        scope: "external-manifest",
        revision: "records-9",
        projection: "links",
        units: "UTF-16",
        vertices: &["a", "b", "c"],
        edges: &[
            A,
            A,
            Edge {
                from: 1,
                to: 2,
                kind: Kind::Context,
            },
        ],
        start: 0,
        targets: &[2],
        revoked: None,
    },
    representation_revision: "projection-3",
    coverage: Coverage::Closed,
    observations: &ROWS,
    bases: &BASES,
};

#[test]
fn coverage_is_external_and_cannot_be_upgraded_by_evidence() {
    assert_ne!(checker_identity(), graph::checker_identity());
    assert_ne!(
        checker_identity(),
        verum_proof::graph_bases::checker_identity()
    );
    let open = Input {
        graph: graph::Input {
            revoked: Some(2),
            ..FIXED.graph
        },
        coverage: Coverage::Open,
        ..FIXED
    };
    let partial = approve(open).unwrap();
    assert_eq!(partial.replay(open, Cut(&[0, 1])), Err(Failure::Incomplete));
    let closed = Input {
        coverage: Coverage::Closed,
        ..open
    };
    assert_eq!(
        partial.replay(closed, Cut(&[0, 1])),
        Err(Graph(G::InputMismatch))
    );
    assert_eq!(
        approve(closed)
            .unwrap()
            .replay(closed, Cut(&[0, 1]))
            .map(Checked::outcome),
        Ok(Separated)
    );
}

#[test]
fn reject_a_different_valid_scope_even_when_the_walk_still_holds() {
    let fixed = approve(FIXED).unwrap();
    let path = Path(&[[0, 1], [2, 2]]);
    let mut moved = BASES;
    moved[1].from = BASES[0].from;
    let variants = [
        Observation {
            text: "🟢xy",
            ..ROWS[1]
        },
        Observation {
            field: "other",
            ..ROWS[1]
        },
        Observation {
            status: Pending,
            ..ROWS[1]
        },
        Observation {
            status: Revoked,
            ..ROWS[1]
        },
    ]
    .map(|o| [ROWS[0], o, ROWS[2], ROWS[3]]);
    for other in [
        Input {
            representation_revision: "projection-4",
            ..FIXED
        },
        Input {
            graph: graph::Input {
                revision: "records-10",
                ..FIXED.graph
            },
            ..FIXED
        },
        Input {
            bases: &moved,
            ..FIXED
        },
        Input {
            graph: graph::Input {
                revoked: Some(1),
                ..FIXED.graph
            },
            ..FIXED
        },
    ]
    .into_iter()
    .chain(variants.iter().map(|rows| Input {
        observations: rows,
        ..FIXED
    })) {
        let valid = approve(other).unwrap().replay(other, path).unwrap();
        assert_eq!(valid.input(), other);
        assert_eq!(valid.outcome(), Reachable { end: 2 });
        assert_eq!(fixed.replay(other, path), Err(Graph(G::InputMismatch)));
    }
}

#[test]
fn validate_every_address_before_replay_and_bound_the_untrusted_copy() {
    let revoked = Input {
        graph: graph::Input {
            revoked: Some(1),
            ..FIXED.graph
        },
        ..FIXED
    };
    for bad in [
        Address {
            start: 1,
            ..addr(1)
        },
        Address { end: 1, ..addr(1) },
        Address { end: 5, ..addr(1) },
        addr(2),
        addr(usize::MAX),
    ] {
        let addresses = [bad];
        let bases = [
            BASES[0],
            Basis {
                from: &addresses,
                ..BASES[1]
            },
            BASES[2],
        ];
        assert_eq!(
            approve(Input {
                bases: &bases,
                ..revoked
            })
            .unwrap_err(),
            G::InvalidScope
        );
    }
    assert_eq!(
        approve(Input {
            bases: &BASES[..2],
            ..revoked
        })
        .unwrap_err(),
        G::InvalidScope
    );
    let mut reordered = BASES;
    reordered.swap(0, 1);
    assert_eq!(
        approve(Input {
            bases: &reordered,
            ..revoked
        })
        .unwrap_err(),
        G::InvalidScope
    );
    let utf8 = Input {
        graph: graph::Input {
            units: "UTF-8",
            ..FIXED.graph
        },
        ..FIXED
    };
    assert_eq!(approve(utf8).unwrap_err(), G::InvalidScope);
    let rows = ROWS.map(|o| Observation { text: "éxx", ..o });
    let bytes = Input {
        observations: &rows,
        ..utf8
    };
    assert_eq!(
        approve(bytes)
            .unwrap()
            .replay(bytes, Path(&[[1, 1], [2, 2]]))
            .map(Checked::outcome),
        Ok(Reachable { end: 2 })
    );
    let huge = "x".repeat(MAX_BYTES);
    let candidate = Input {
        representation_revision: &huge,
        ..FIXED
    };
    let fixed = approve(FIXED).unwrap();
    assert_eq!(
        fixed.replay(candidate, Cut(&[])),
        Err(Graph(G::ResourceExhausted))
    );
    assert_eq!(
        fixed.replay(FIXED, Cut(&vec![0; MAX_NODES])),
        Err(Graph(G::ResourceExhausted))
    );
}

// Independent truth table for the four occurrence statuses. We know
// exactly which edges cross each of the two possible start-side cuts.
#[test]
fn closed_cuts_and_positive_paths_follow_every_withdrawal_combination() {
    let mut count = 0;
    for mut assignment in 0usize..81 {
        let mut obs = ROWS;
        for row in &mut obs {
            row.status = [Available, Pending, Revoked][assignment % 3];
            assignment /= 3;
        }
        for revoked in [None, Some(0), Some(1), Some(2)] {
            let states = [(0, 2), (1, 2), (2, 3)].map(|(a, b)| {
                let pair = [obs[a].status, obs[b].status];
                if revoked == Some(a) || pair.contains(&Revoked) {
                    Revoked
                } else if pair.contains(&Pending) {
                    Pending
                } else {
                    Available
                }
            });
            for coverage in [Coverage::Open, Coverage::Closed] {
                let input = Input {
                    graph: graph::Input {
                        revoked,
                        ..FIXED.graph
                    },
                    coverage,
                    observations: &obs,
                    ..FIXED
                };
                let fixed = approve(input).unwrap();
                for id in 0..2 {
                    let route = [states[id], states[2]];
                    let expected = if route.contains(&Revoked) {
                        Err(Graph(G::InvalidPath))
                    } else if route.contains(&Pending) {
                        Err(Failure::Incomplete)
                    } else {
                        Ok(Reachable { end: 2 })
                    };
                    assert_eq!(
                        fixed
                            .replay(input, Path(&[[id, 1], [2, 2]]))
                            .map(Checked::outcome),
                        expected
                    );
                }
                for (side, crossing) in [(&[0][..], &states[..2]), (&[0, 1][..], &states[2..])] {
                    let expected = if coverage == Coverage::Open || states.contains(&Pending) {
                        Err(Failure::Incomplete)
                    } else if crossing.contains(&Available) {
                        Err(Graph(G::InvalidCut))
                    } else {
                        Ok(Separated)
                    };
                    assert_eq!(
                        fixed.replay(input, Cut(side)).map(Checked::outcome),
                        expected
                    );
                }
                count += 1;
            }
        }
    }
    assert_eq!(count, 648);
}

#[test]
fn pending_does_not_hide_a_malformed_path() {
    assert_eq!(
        approve(Input {
            representation_revision: "",
            ..FIXED
        })
        .unwrap_err(),
        G::InvalidScope
    );
    let mut rows = ROWS;
    rows[0].status = Pending;
    let pending = Input {
        observations: &rows,
        ..FIXED
    };
    assert_eq!(
        approve(pending)
            .unwrap()
            .replay(pending, Path(&[[0, 1], [usize::MAX, 2]])),
        Err(Graph(G::InvalidPath))
    );
}

#[test]
fn reject_empty_vertices_and_duplicate_ids_before_approval() {
    let graph = FIXED.graph;
    for bad in [
        graph::Input {
            vertices: &[],
            edges: &[],
            targets: &[],
            ..graph
        },
        graph::Input {
            targets: &[2, 2],
            ..graph
        },
        graph::Input {
            targets: &[usize::MAX],
            ..graph
        },
    ] {
        let input = Input {
            graph: bad,
            bases: &BASES[..bad.edges.len()],
            ..FIXED
        };
        assert_eq!(approve(input).unwrap_err(), G::InvalidScope);
    }
    let duplicated = [BASES[0], BASES[0], BASES[2]];
    assert_eq!(
        approve(Input {
            bases: &duplicated,
            ..FIXED
        })
        .unwrap_err(),
        G::InvalidScope
    );
    // A nonempty graph without edges or targets still admits a closed cut.
    let isolated = Input {
        graph: graph::Input {
            edges: &[],
            targets: &[],
            ..graph
        },
        bases: &[],
        observations: &[],
        ..FIXED
    };
    let approved = approve(isolated).unwrap();
    assert_eq!(
        approved.replay(isolated, Cut(&[0])).unwrap().outcome(),
        Separated
    );

    let many = vec![addr(0); MAX_NODES];
    let mut bases = BASES;
    bases[0].from = &many;
    let too_large = Input {
        bases: &bases,
        ..FIXED
    };
    assert_eq!(approve(too_large).unwrap_err(), G::ResourceExhausted);
    assert_eq!(
        approved.replay(too_large, Cut(&[0])),
        Err(Graph(G::ResourceExhausted))
    );
}
