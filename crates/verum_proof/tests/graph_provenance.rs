//! The reviewer supplies ordered source records and physical edge IDs before
//! any path or cut. Extraction and the downstream scoring decision stay outside
//! this finite judgment.
use verum_proof::graph_provenance::{
    Edge, Evidence, Failure, Goal, Input, Kind, Outcome, PROFILE, Proof, replay, replay_with_limit,
};

const DOCUMENTS: [&str; 5] = [
    "support|0|Lia near Edo. Which near? Lia.|text:0:12|text:14:24|text:26:29",
    "support|1|Sue near Jon. Which near? Sue.|text:0:12|text:14:24|text:26:29",
    "trial|2|Moe near Mat. Which near? Moe.|text:0:12|text:14:24|text:26:29",
    "target|e|Mia near Tom.|text:0:12|Which near?|question:0:10|unopened",
    "offer|1|Lia near Edo.|text:0:12|Which near?|question:0:10|copy|5|unavailable",
];
const OWNER: Edge = Edge {
    kind: Kind::Owner,
    from: 1,
    to: 4,
};
const CONTEXT: Edge = Edge {
    kind: Kind::Context,
    from: 0,
    to: 4,
};
const BRIDGE: Input<'static> = Input {
    scope: "late-offer|budget=7|observations=[]",
    revision: "offer-control/1",
    projection: "events/distinctions/sources/details",
    units: "UTF-16",
    vertices: &DOCUMENTS,
    edges: &[OWNER, CONTEXT],
    start: 1,
    targets: &[0],
    revoked: None,
};
const ROUTE: Proof<'static> = Proof::Path(&[[0, 4], [1, 0]]);
const REACHED: Outcome = Outcome::Reachable { end: 0 };

fn check(input: Input<'_>, proof: Proof<'_>) -> Result<Outcome, Failure> {
    let evidence = Evidence { input, proof };
    let checked = replay(Goal::Finite(input), &evidence)?;
    assert_eq!(checked.input(), input);
    Ok(checked.outcome())
}

#[test]
fn late_offer_connects_supports_before_observation_and_both_edges_are_necessary() {
    assert_eq!(PROFILE, "verum-finite-graph/1");
    let prefix = Input {
        vertices: &DOCUMENTS[..4],
        edges: &[],
        ..BRIDGE
    };
    assert_eq!(check(prefix, Proof::Cut(&[1])), Ok(Outcome::Separated));
    assert_eq!(check(BRIDGE, ROUTE), Ok(REACHED));
    for (edge, side) in [(0, &[1][..]), (1, &[4, 1][..])] {
        let revoked = Input {
            revoked: Some(edge),
            ..BRIDGE
        };
        assert_eq!(check(revoked, Proof::Cut(side)), Ok(Outcome::Separated));
        assert_eq!(check(revoked, ROUTE), Err(Failure::InvalidPath));
        assert_eq!(check(BRIDGE, Proof::Cut(side)), Err(Failure::InvalidCut));
        assert_eq!(check(BRIDGE, ROUTE), Ok(REACHED));
    }
    let target = Input {
        start: 3,
        targets: &[0, 1, 2],
        ..BRIDGE
    };
    assert_eq!(check(target, Proof::Cut(&[3])), Ok(Outcome::Separated));
    assert_eq!(check(target, Proof::Cut(&[3, 2])), Err(Failure::InvalidCut));

    let mut changed = DOCUMENTS;
    changed[4] = "offer|new|Lia near Edo.|text:0:12|Which near?|question:0:10|copy|5|unavailable";
    let other = Input {
        vertices: &changed,
        edges: &[CONTEXT],
        ..BRIDGE
    };
    assert_eq!(check(other, Proof::Cut(&[1])), Ok(Outcome::Separated));
    assert_eq!(check(other, ROUTE), Err(Failure::InvalidPath));
}

#[test]
fn parallel_edges_survive_single_revocation_without_renumbering() {
    let mut records = DOCUMENTS;
    records[4] = "offer|0|Lia near Edo.|text:0:12|Which near?|question:0:10|copy|5|unavailable";
    let owner = Edge { from: 0, ..OWNER };
    let edges = [owner, CONTEXT];
    let approved = Input {
        vertices: &records,
        edges: &edges,
        start: 4,
        ..BRIDGE
    };
    assert_eq!(check(approved, Proof::Path(&[[0, 0]])), Ok(REACHED));
    for (removed, retained) in [(0, 1), (1, 0)] {
        let goal = Input {
            revoked: Some(removed),
            ..approved
        };
        assert_eq!(check(goal, Proof::Path(&[[retained, 0]])), Ok(REACHED));
        assert_eq!(
            check(goal, Proof::Path(&[[removed, 0]])),
            Err(Failure::InvalidPath)
        );
        assert_eq!(check(goal, Proof::Cut(&[4])), Err(Failure::InvalidCut));
    }
    // All of these remain reachable by the same physical indices. Neither
    // an equal truth value nor equal endpoints authorize a new premise.
    let swapped = [CONTEXT, owner];
    let changed = [
        Edge {
            kind: Kind::Copy,
            ..owner
        },
        CONTEXT,
    ];
    for edges in [&swapped, &changed] {
        let input = Input { edges, ..approved };
        let proof = Proof::Path(&[[0, 0]]);
        assert_eq!(check(input, proof), Ok(REACHED));
        assert_eq!(
            replay(Goal::Finite(approved), &Evidence { input, proof }).unwrap_err(),
            Failure::InputMismatch
        );
    }
}

#[test]
fn bind_the_entire_independently_chosen_graph_and_query() {
    let trusted = Goal::Finite(BRIDGE);
    let mut records = DOCUMENTS;
    records.swap(2, 3); // Neither position occurs on the path.
    let reverse = [
        OWNER,
        Edge {
            from: 4,
            to: 0,
            ..CONTEXT
        },
    ];
    for input in [
        Input {
            scope: "other",
            ..BRIDGE
        },
        Input {
            revision: "offer-control/2",
            ..BRIDGE
        },
        Input {
            projection: "events",
            ..BRIDGE
        },
        Input {
            units: "bytes",
            ..BRIDGE
        },
        Input {
            vertices: &records,
            ..BRIDGE
        },
        Input {
            edges: &reverse,
            ..BRIDGE
        },
        Input {
            targets: &[0, 2],
            ..BRIDGE
        },
    ] {
        assert_eq!(check(input, ROUTE), Ok(REACHED));
        assert_eq!(
            replay(
                trusted,
                &Evidence {
                    input,
                    proof: ROUTE
                }
            )
            .unwrap_err(),
            Failure::InputMismatch
        );
    }
    let evidence = Evidence {
        input: BRIDGE,
        proof: ROUTE,
    };
    for input in [
        Input { start: 4, ..BRIDGE },
        Input {
            revoked: Some(1),
            ..BRIDGE
        },
    ] {
        assert_eq!(
            replay(Goal::Finite(input), &evidence).unwrap_err(),
            Failure::InputMismatch
        );
    }
    for goal in [Goal::AllGraphs, Goal::SourceProjection] {
        assert_eq!(replay(goal, &evidence).unwrap_err(), Failure::Unsupported);
    }
    // Sharing storage does not reduce the logical size of the supplied graph.
    let record = std::str::from_utf8(&[b'x'; 1025]).unwrap();
    let vertices = [record; 1024];
    let excessive = Input {
        vertices: &vertices,
        ..BRIDGE
    };
    assert_eq!(
        replay(
            trusted,
            &Evidence {
                input: excessive,
                proof: ROUTE
            }
        )
        .unwrap_err(),
        Failure::ResourceExhausted
    );
    assert_eq!(
        replay(Goal::Finite(excessive), &evidence).unwrap_err(),
        Failure::ResourceExhausted
    );
}

#[test]
fn an_unfinished_search_is_neither_a_path_nor_a_cut() {
    for path in [
        &[][..],
        &[[0, 4]],
        &[[1, 0]],
        &[[0, 0]],
        &[[0, 4], [0, 0]],
        &[[usize::MAX, 4], [1, 0]],
        &[[0, usize::MAX]],
    ] {
        assert_eq!(check(BRIDGE, Proof::Path(path)), Err(Failure::InvalidPath));
    }
    let disconnected = Input {
        revoked: Some(1),
        ..BRIDGE
    };
    for cut in [
        &[][..],
        &[4],
        &[1],
        &[1, 4, 0],
        &[1, 4, 4],
        &[1, 4, usize::MAX],
    ] {
        assert_eq!(
            check(disconnected, Proof::Cut(cut)),
            Err(Failure::InvalidCut)
        );
    }
    for (input, proof, expected) in [
        (BRIDGE, ROUTE, REACHED),
        (disconnected, Proof::Cut(&[1, 4]), Outcome::Separated),
    ] {
        let evidence = Evidence { input, proof };
        // One request, five documents, two physical edges (including the
        // revoked one), one target and two witness entries.
        for limit in [0, 10] {
            assert_eq!(
                replay_with_limit(Goal::Finite(input), &evidence, limit).unwrap_err(),
                Failure::ResourceExhausted
            );
        }
        assert_eq!(
            replay_with_limit(Goal::Finite(input), &evidence, 11)
                .unwrap()
                .outcome(),
            expected
        );
    }
    let at_target = Input {
        targets: &[0, 1],
        ..BRIDGE
    };
    assert_eq!(
        check(at_target, Proof::Path(&[])),
        Ok(Outcome::Reachable { end: 1 })
    );
    let no_target = Input {
        targets: &[],
        ..BRIDGE
    };
    assert_eq!(
        check(no_target, Proof::Cut(&[0, 1, 4])),
        Ok(Outcome::Separated)
    );
    assert_eq!(check(no_target, ROUTE), Err(Failure::InvalidPath));
    let malformed = [
        OWNER,
        Edge {
            from: usize::MAX,
            ..CONTEXT
        },
    ];
    for input in [
        Input {
            scope: "",
            ..BRIDGE
        },
        Input {
            targets: &[0, 0],
            ..BRIDGE
        },
        Input {
            targets: &[5],
            ..BRIDGE
        },
        Input { start: 5, ..BRIDGE },
        Input {
            revoked: Some(2),
            ..BRIDGE
        },
        Input {
            edges: &malformed,
            revoked: Some(1),
            ..BRIDGE
        },
    ] {
        assert_eq!(
            check(input, Proof::Cut(&[1, 4])),
            Err(Failure::InvalidScope)
        );
    }
}

#[test]
fn physical_ids_stay_distinct_across_membership_words_and_duplicate_records() {
    let input = Input {
        scope: "indexed-copies",
        vertices: &["same"; 66],
        edges: &[
            Edge {
                kind: Kind::Copy,
                from: 63,
                to: 64,
            },
            Edge {
                kind: Kind::Owner,
                from: 64,
                to: 64,
            },
        ],
        start: 63,
        targets: &[65, 0],
        ..BRIDGE
    };
    // The target 0 and member 64 have the same bit number in different words.
    assert_eq!(check(input, Proof::Cut(&[64, 63])), Ok(Outcome::Separated));
    assert_eq!(check(input, Proof::Cut(&[63])), Err(Failure::InvalidCut));
    assert_eq!(
        check(input, Proof::Cut(&[64, 63, 66])),
        Err(Failure::InvalidCut)
    );
    let reachable = Input {
        targets: &[64, 0],
        ..input
    };
    assert_eq!(
        check(reachable, Proof::Path(&[[0, 64], [1, 64]])),
        Ok(Outcome::Reachable { end: 64 })
    );
    assert_eq!(
        check(reachable, Proof::Cut(&[63, 64])),
        Err(Failure::InvalidCut)
    );
}

#[test]
fn paths_and_cuts_agree_with_independent_three_vertex_closure() {
    // Every simple path from 0 to 2 is either direct or goes through 1.
    // A separating side contains 0 and excludes 2, leaving just two options.
    let alphabet = [
        Edge {
            kind: Kind::Owner,
            from: 0,
            to: 1,
        },
        Edge {
            kind: Kind::Context,
            from: 1,
            to: 0,
        },
        Edge {
            kind: Kind::Copy,
            from: 2,
            to: 1,
        },
        Edge {
            kind: Kind::Context,
            from: 0,
            to: 2,
        },
    ];
    for mask in 0..16 {
        let mut edges = alphabet;
        let mut len = 0;
        for (i, edge) in alphabet.into_iter().enumerate() {
            if mask & (1 << i) != 0 {
                edges[len] = edge;
                len += 1;
            }
        }
        let edges = &edges[..len];
        for revoked in (0..len).map(Some).chain([None]) {
            let input = Input {
                scope: "three-vertex-closure",
                vertices: &["a", "b", "c"],
                edges,
                start: 0,
                targets: &[2],
                revoked,
                ..BRIDGE
            };
            let mut rows = [1u8, 2, 4];
            for (id, edge) in edges.iter().enumerate() {
                if Some(id) != revoked {
                    rows[edge.from] |= 1 << edge.to;
                    rows[edge.to] |= 1 << edge.from;
                }
            }
            for k in 0..3 {
                let reachable = rows[k];
                for row in &mut rows {
                    if *row & (1 << k) != 0 {
                        *row |= reachable;
                    }
                }
            }
            let connected = rows[0] & 4 != 0;
            let path = (0..len).any(|a| {
                let accepts = |p: &[[usize; 2]]| {
                    check(input, Proof::Path(p)) == Ok(Outcome::Reachable { end: 2 })
                };
                accepts(&[[a, 2]]) || (0..len).any(|b| accepts(&[[a, 1], [b, 2]]))
            });
            let cut = [&[0][..], &[0, 1]]
                .into_iter()
                .any(|side| check(input, Proof::Cut(side)) == Ok(Outcome::Separated));
            assert_eq!((path, cut), (connected, !connected), "{mask} {revoked:?}");
        }
    }
}
