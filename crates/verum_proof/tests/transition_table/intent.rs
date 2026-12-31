//! The reviewer and the sender construct separate inputs. The fixture mirrors
//! GST 0495368a LeaseHorn.lean 20-38 and does not import any Lean judgment.
use super::{SECOND, X, fixture, model};
use verum_proof::clause_intent::{
    Atom, Clause, Expression, Failure, Predicate, Program, Query, Request, Site,
    Sort::{self, Input, Int, Nat, Reply, State},
    Token::{self, Add, Eq, Flag, Implies, Le, Lt, Ne, OfNat, Sub, Var},
    admit, checker_identity,
};
use verum_proof::transition_table::{
    Answer, Cell, Input as TableInput,
    Side::{Left, Right},
    Table,
};

// SHA-256 of the newline-terminated list of "<lowercase sha256>  <path>"
// in bytewise path order at GST 0495368a, with these root-relative files:
// docs/verification/integration/{LeaseBudget,LeaseHorn,LeaseTransfer}.lean
// examples/assignment/{prefix-plan,prefix-runs}.json
const SOURCE: [u8; 32] = [
    0x36, 0xfe, 0x2a, 0xb4, 0x14, 0x64, 0x2a, 0xf1, 0xc4, 0x2b, 0xdb, 0x19, 0x5f, 0x05, 0x29, 0x0b,
    0xa0, 0x7f, 0x26, 0xce, 0x52, 0xe5, 0xeb, 0x93, 0xad, 0x75, 0xd1, 0x3f, 0x0e, 0x01, 0x69, 0xca,
];

const STATES: [(&str, &str, &str); 5] = [
    ("start", "s0", "t0"),
    ("one", "s1", "t1"),
    ("two", "s2", "t2"),
    ("three", "s3", "t3"),
    ("done", "s4", "t4"),
];
const INPUTS: [(&str, TableInput<'static>); 4] =
    [("op1", X[0]), ("op2", X[1]), ("op3", X[2]), ("op4", X[3])];
const REPLIES: [(&str, Answer<'static>); 2] =
    [("valid", Answer::Symbol("valid")), ("silent", Answer::Null)];

fn request<'a>(program: &'a Program, tables: [Table<'a>; 2]) -> Request<'a> {
    Request {
        source_manifest_sha256: SOURCE,
        program,
        tables,
        states: &STATES,
        inputs: &INPUTS,
        replies: &REPLIES,
    }
}

fn e(code: &[Token]) -> Expression {
    code.into()
}
fn app(predicate: Predicate, args: &[Expression]) -> Atom {
    Atom {
        predicate,
        args: args.into(),
    }
}
fn vars(predicate: Predicate, slots: &[u16]) -> Atom {
    Atom {
        predicate,
        args: slots.iter().map(|&i| e(&[Var(i)])).collect(),
    }
}
fn rule(label: &str, binders: &[Sort], body: &[Atom], head: Atom) -> Clause {
    Clause {
        label: label.into(),
        binders: binders.into(),
        body: body.into(),
        head,
    }
}

// Receiver-authored positional map. In each selector the last four arguments
// are the *current* s, t, k, i. The right-branch cost appears before the left
// cost in the postfix expression for (k + ofNat(d)) - ofNat(c).
fn reviewed(a: bool, b: bool) -> Program {
    use Predicate::{Absent, Guard, Relation, Step};
    let alarm = [State, State, Int, Input];
    let shared = [State, State, State, State, Int, Input, Reply, Nat, Nat];
    let advance = e(&[Var(4), Var(8), OfNat, Add, Var(7), OfNat, Sub]);
    Program {
        relations: Box::new([
            ("reach".into(), [State, State, Int].as_slice().into()),
            ("missing".into(), alarm.as_slice().into()),
            ("changed".into(), alarm.as_slice().into()),
            ("excess".into(), alarm.as_slice().into()),
        ]),
        flags: Box::new([("a".into(), a), ("b".into(), b)]),
        clauses: Box::new([
            rule(
                "init",
                &[],
                &[],
                app(
                    Relation(0),
                    &[
                        e(&[Token::State(0)]),
                        e(&[Token::State(0)]),
                        e(&[Token::Int(0)]),
                    ],
                ),
            ),
            rule(
                "missing",
                &[State, State, State, Int, Input, Reply, Nat],
                &[
                    vars(Relation(0), &[0, 1, 3]),
                    vars(Step(Left), &[0, 4, 5, 6, 2]),
                    vars(Absent(Right), &[1, 4]),
                ],
                vars(Relation(1), &[0, 1, 3, 4]),
            ),
            rule(
                "changed",
                &[
                    State, State, State, State, Int, Input, Reply, Reply, Nat, Nat,
                ],
                &[
                    vars(Relation(0), &[0, 1, 4]),
                    vars(Step(Left), &[0, 5, 6, 8, 2]),
                    vars(Step(Right), &[1, 5, 7, 9, 3]),
                    app(Guard, &[e(&[Var(7), Var(6), Ne])]),
                ],
                vars(Relation(2), &[0, 1, 4, 5]),
            ),
            rule(
                "pass",
                &shared,
                &[
                    vars(Relation(0), &[0, 1, 4]),
                    vars(Step(Left), &[0, 5, 6, 7, 2]),
                    vars(Step(Right), &[1, 5, 6, 8, 3]),
                    app(
                        Guard,
                        &[e(&[
                            Var(4),
                            Var(8),
                            OfNat,
                            Add,
                            Var(7),
                            OfNat,
                            Sub,
                            Token::Int(1),
                            Le,
                        ])],
                    ),
                    app(
                        Guard,
                        &[e(&[
                            Var(0),
                            Token::State(0),
                            Eq,
                            Var(1),
                            Token::State(0),
                            Eq,
                            Var(4),
                            Token::Int(0),
                            Eq,
                            Var(5),
                            Token::Input(0),
                            Eq,
                            Flag(0),
                            Token::Bool(true),
                            Eq,
                            Implies,
                            Implies,
                            Implies,
                            Implies,
                        ])],
                    ),
                ],
                app(Relation(0), &[e(&[Var(2)]), e(&[Var(3)]), advance]),
            ),
            rule(
                "over",
                &shared,
                &[
                    vars(Relation(0), &[0, 1, 4]),
                    vars(Step(Left), &[0, 5, 6, 7, 2]),
                    vars(Step(Right), &[1, 5, 6, 8, 3]),
                    app(
                        Guard,
                        &[e(&[
                            Token::Int(1),
                            Var(4),
                            Var(8),
                            OfNat,
                            Add,
                            Var(7),
                            OfNat,
                            Sub,
                            Lt,
                        ])],
                    ),
                    app(
                        Guard,
                        &[e(&[
                            Var(0),
                            Token::State(1),
                            Eq,
                            Var(1),
                            Token::State(1),
                            Eq,
                            Var(4),
                            Token::Int(1),
                            Eq,
                            Var(5),
                            Token::Input(1),
                            Eq,
                            Flag(1),
                            Token::Bool(true),
                            Eq,
                            Implies,
                            Implies,
                            Implies,
                            Implies,
                        ])],
                    ),
                ],
                vars(Relation(3), &[0, 1, 4, 5]),
            ),
        ]),
        query: Query::CleanModel,
        variables: Box::new(alarm),
        alarms: Box::new([
            vars(Relation(1), &[0, 1, 2, 3]),
            vars(Relation(2), &[0, 1, 2, 3]),
            vars(Relation(3), &[0, 1, 2, 3]),
        ]),
    }
}

// Sender-side reconstruction from the two data-flow variants. No reads
// from the reviewer's program and no theorem/solver verdict as input.
fn proposal(a: bool, b: bool) -> Program {
    use Predicate::{Absent, Guard, Relation, Step};
    let reach = Relation(0);
    let guard = |g: &[Token]| app(Guard, &[e(g)]);
    let (s, t, u, v, k, i, o, c, d) = (0, 1, 2, 3, 4, 5, 6, 7, 8);
    let cost = [Var(k), Var(d), OfNat, Add, Var(c), OfNat, Sub];
    let paired = |pass: bool| {
        let pos = if pass { 0 } else { 1 };
        let boundary = Token::Int(1);
        let bound = if pass {
            guard(&[cost.as_slice(), &[boundary, Le]].concat())
        } else {
            guard(&[&[boundary][..], cost.as_slice(), &[Lt]].concat())
        };
        let enabled = guard(&[
            Var(s),
            Token::State(pos),
            Eq,
            Var(t),
            Token::State(pos),
            Eq,
            Var(k),
            Token::Int(i64::from(pos)),
            Eq,
            Var(i),
            Token::Input(pos),
            Eq,
            Flag(pos),
            Token::Bool(true),
            Eq,
            Implies,
            Implies,
            Implies,
            Implies,
        ]);
        let head = if pass {
            app(reach, &[e(&[Var(u)]), e(&[Var(v)]), e(&cost)])
        } else {
            vars(Relation(3), &[s, t, k, i])
        };
        rule(
            if pass { "pass" } else { "over" },
            &[State, State, State, State, Int, Input, Reply, Nat, Nat],
            &[
                vars(reach, &[s, t, k]),
                vars(Step(Left), &[s, i, o, c, u]),
                vars(Step(Right), &[t, i, o, d, v]),
                bound,
                enabled,
            ],
            head,
        )
    };
    let seed = e(&[Token::State(0)]);
    let init = rule(
        "init",
        &[],
        &[],
        app(reach, &[seed.clone(), seed, e(&[Token::Int(0)])]),
    );
    let missing = {
        let (k, i, o, c) = (3, 4, 5, 6);
        rule(
            "missing",
            &[State, State, State, Int, Input, Reply, Nat],
            &[
                vars(reach, &[s, t, k]),
                vars(Step(Left), &[s, i, o, c, u]),
                vars(Absent(Right), &[t, i]),
            ],
            vars(Relation(1), &[s, t, k, i]),
        )
    };
    let changed = {
        let (p, c, d) = (7, 8, 9);
        rule(
            "changed",
            &[
                State, State, State, State, Int, Input, Reply, Reply, Nat, Nat,
            ],
            &[
                vars(reach, &[s, t, k]),
                vars(Step(Left), &[s, i, o, c, u]),
                vars(Step(Right), &[t, i, p, d, v]),
                guard(&[Var(p), Var(o), Ne]),
            ],
            vars(Relation(2), &[s, t, k, i]),
        )
    };
    let sorts = [State, State, Int, Input];
    Program {
        relations: ["reach", "missing", "changed", "excess"]
            .into_iter()
            .enumerate()
            .map(|(index, name)| {
                let arity = if index == 0 { 3 } else { 4 };
                (name.into(), sorts[..arity].into())
            })
            .collect(),
        flags: Box::new([("a".into(), a), ("b".into(), b)]),
        clauses: Box::new([init, missing, changed, paired(true), paired(false)]),
        query: Query::CleanModel,
        variables: Box::new(sorts),
        alarms: (1..=3)
            .map(|id| vars(Relation(id), &[0, 1, 2, 3]))
            .collect(),
    }
}

fn refused(expected: &Program, actual: &Program) -> Failure {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    let mut searches = 0;
    let result = admit(request(expected, tables), request(actual, tables)).map(|_| searches += 1);
    assert_eq!(searches, 0, "the search boundary was reached");
    result.unwrap_err()
}

#[test]
fn ordered_program_keeps_approval_and_covered_tables_together() {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    let mut permuted = right;
    permuted.reverse();
    for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
        let expected = reviewed(a, b);
        let candidate = proposal(a, b);
        let matched = admit(
            request(&expected, tables),
            request(&candidate, model(&left, &permuted)),
        )
        .unwrap();
        assert!(std::ptr::eq(matched.program(), &expected));
        assert_eq!(
            matched.tables().lookup(Right, "t1", X[1]),
            Some(Cell::Step {
                answer: Answer::Null,
                cost: 2,
                after: "t2"
            })
        );
    }
    let expected = reviewed(false, false);
    let mut altered = right;
    altered[SECOND].cell = Cell::Absent;
    assert!(matches!(
        admit(
            request(&expected, tables),
            request(&proposal(false, false), model(&left, &altered))
        ),
        Err(Failure::Tables(_))
    ));
}

#[test]
fn two_off_closure_controls_are_rejected_before_search() {
    let expected = reviewed(false, false);
    // Extra reach(start,one,0) forces missing(start,one,0,op1).
    let mut candidate = proposal(false, false);
    candidate.clauses[1].head.args[1] = e(&[Var(0)]);
    assert_eq!(
        refused(&expected, &candidate),
        Failure::Mismatch {
            site: Site::Head(1),
            argument: Some(1)
        }
    );
    // Extra reach(one,one,2) forces excess(one,one,2,op2), even with b=false.
    let mut candidate = proposal(false, false);
    candidate.clauses[4].head.args[2] = e(&[Token::Int(1)]);
    assert_eq!(
        refused(&expected, &candidate),
        Failure::Mismatch {
            site: Site::Head(4),
            argument: Some(2)
        }
    );
}

#[test]
fn rejects_valid_but_different_slots_guards_budgets_and_polarities() {
    let expected = reviewed(false, false);
    let check = |change: fn(&mut Program), at: Site| {
        let mut candidate = proposal(false, false);
        change(&mut candidate);
        assert!(matches!(refused(&expected, &candidate),
            Failure::Mismatch { site, .. } if site == at));
    };
    check(|p| p.flags[0].1 = true, Site::Flags);
    check(|p| p.flags.swap(0, 1), Site::Flags);
    check(|p| p.query = Query::ReachAlarm, Site::Query);
    check(|p| p.alarms[0].args.swap(0, 1), Site::Alarm(0));
    check(|p| p.clauses[3].head.args.swap(0, 1), Site::Head(3));
    check(|p| p.clauses[1].body.swap(1, 2), Site::Body(1, 1));
    check(|p| p.clauses[2].body[1].args.swap(0, 4), Site::Body(2, 1));
    check(
        |p| p.clauses[3].body[3].args[0][7] = Token::Int(2),
        Site::Body(3, 3),
    );
    check(
        |p| p.clauses[4].body[4].args[0][12] = Flag(0),
        Site::Body(4, 4),
    );
    check(
        |p| p.clauses[4].body[4].args[0][6] = Token::Int(1),
        Site::Body(4, 4),
    );
    check(|p| p.clauses[3].head.args[2].swap(1, 4), Site::Head(3));
    check(
        |p| p.clauses[3].body[1].predicate = Predicate::Step(Right),
        Site::Body(3, 1),
    );
    check(
        |p| {
            p.clauses[3].head.args[2] = e(&[
                Var(4),
                Var(8),
                OfNat,
                Add,
                Var(7),
                OfNat,
                Sub,
                Token::Int(-1),
                Add,
            ])
        },
        Site::Head(3),
    );
    check(
        |p| p.clauses[3].body = p.clauses[3].body[..4].into(),
        Site::Clause(3),
    );
    check(
        |p| p.clauses[0].head.args[0] = e(&[Token::State(1)]),
        Site::Head(0),
    );
    check(|p| p.clauses.swap(3, 4), Site::Clause(3));
    check(|p| p.clauses = p.clauses[..4].into(), Site::Clauses);
}

#[test]
fn rejects_malformed_terms_and_unbound_slots_even_in_the_review() {
    let valid = reviewed(false, false);
    let check = |change: fn(&mut Program)| {
        let mut bad = proposal(false, false);
        change(&mut bad);
        assert!(matches!(
            refused(&valid, &bad),
            Failure::Invalid {
                submitted: true,
                ..
            }
        ));
        assert!(matches!(
            refused(&bad, &bad),
            Failure::Invalid {
                submitted: false,
                ..
            }
        ));
    };
    check(|p| p.clauses[3].head.args[2] = e(&[Var(7)])); // Nat instead of Int
    check(|p| p.clauses[4].head.args[0] = e(&[Var(10)]));
    check(|p| p.clauses[1].binders.swap(0, 3));
    check(|p| p.relations[3].1[2] = Nat);
    check(|p| p.clauses[3].body[2].args[4] = e(&[Var(2)])); // v left unbound
    check(|p| p.clauses[3].body[4].args[0][12] = Flag(2));
    check(|p| p.clauses[0].head.args[1] = e(&[Token::State(5)]));
    check(|p| p.clauses[2].body[3].args[0] = e(&[Var(7), Ne]));
    check(|p| p.clauses[2].body[3].args[0] = e(&[Var(7), Var(6)]));
    check(|p| p.clauses[3].head.predicate = Predicate::Guard);
    check(|p| p.flags[1].0 = "a".into());
    let mut huge = proposal(false, false);
    huge.clauses[4].head.args[2] =
        std::iter::repeat_n(Token::Int(0), verum_proof::admission::MAX_DEPTH + 1).collect();
    assert_eq!(refused(&valid, &huge), Failure::ResourceExhausted);
}

#[test]
fn query_allows_repeated_slots_but_rejects_unused_quantifiers() {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    let mut expected = reviewed(false, false);
    let mut candidate = proposal(false, false);
    for p in [&mut expected, &mut candidate] {
        // Repeating s is permitted in a separately approved goal. Other
        // atoms still reference t. The last use of k is inside an expression.
        p.alarms[0].args[1] = e(&[Var(0)]);
        p.alarms[0].args[2] = e(&[Token::Int(0)]);
        p.alarms[1].args[2] = e(&[Token::Int(0)]);
        p.alarms[2].args[2] = e(&[Var(2), Token::Int(-1), Add]);
    }
    admit(request(&expected, tables), request(&candidate, tables)).unwrap();
    candidate.alarms[2].args[2] = e(&[Token::Int(-1)]);
    assert_eq!(
        refused(&expected, &candidate),
        Failure::Invalid {
            submitted: true,
            site: Site::Query
        }
    );
    expected.variables = Box::new([State, State, Int, Input, State]);
    assert_eq!(
        refused(&expected, &expected),
        Failure::Invalid {
            submitted: false,
            site: Site::Query
        }
    );
}

#[test]
fn ordinal_maps_are_injective_and_checked_against_each_side() {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    let expected = reviewed(false, false);
    let approved = request(&expected, tables);
    let mut states = STATES;
    states[1].2 = "t2";
    states[2].2 = "t1";
    let shifted = Request {
        states: &states,
        ..approved
    };
    assert_eq!(
        admit(shifted, shifted).unwrap_err(),
        Failure::Invalid {
            submitted: false,
            site: Site::States
        }
    );
    // Even coordinated right-hand relabelling cannot change a pinned table.
    let reordered = ["t0", "t2", "t1", "t3", "t4"];
    let mut coordinated = shifted;
    coordinated.tables[1].states = &reordered;
    assert!(matches!(
        admit(approved, coordinated),
        Err(Failure::Tables(_))
    ));
    let mut crossed = STATES;
    crossed[0] = ("start", "t0", "s0");
    let bad = Request {
        states: &crossed,
        ..approved
    };
    assert_eq!(
        admit(approved, bad).unwrap_err(),
        Failure::Invalid {
            submitted: true,
            site: Site::States
        }
    );
    let mut aliased = STATES;
    aliased[1].0 = "start";
    let bad = Request {
        states: &aliased,
        ..approved
    };
    assert_eq!(
        admit(approved, bad).unwrap_err(),
        Failure::Invalid {
            submitted: true,
            site: Site::States
        }
    );
    let mut inputs = INPUTS;
    inputs[1].1 = X[0];
    let bad = Request {
        inputs: &inputs,
        ..approved
    };
    assert_eq!(
        admit(approved, bad).unwrap_err(),
        Failure::Invalid {
            submitted: true,
            site: Site::Inputs
        }
    );
    let replies = [REPLIES[0], REPLIES[1], ("extra", Answer::Null)];
    for codes in [&replies[..], &REPLIES[..1]] {
        let bad = Request {
            replies: codes,
            ..approved
        };
        assert_eq!(
            admit(approved, bad).unwrap_err(),
            Failure::Invalid {
                submitted: true,
                site: Site::Replies
            }
        );
    }
    let mut renamed = STATES;
    renamed[1].0 = "prime";
    let changed = Request {
        states: &renamed,
        ..approved
    };
    assert_eq!(
        admit(approved, changed).unwrap_err(),
        Failure::Mismatch {
            site: Site::States,
            argument: None
        }
    );
}

#[test]
fn structural_digest_covers_every_cell_and_distinguishes_query_and_manifest() {
    let (left, right) = fixture();
    let expected = reviewed(false, false);
    let candidate = proposal(false, false);
    let tables = model(&left, &right);
    let approval = request(&expected, tables);
    let submitted = request(&candidate, tables);
    let baseline = admit(approval, submitted).unwrap().input_digest().unwrap();
    let mut reverse = right;
    reverse.reverse();
    let reordered = request(&expected, model(&left, &reverse));
    assert_eq!(
        admit(reordered, submitted).unwrap().input_digest().unwrap(),
        baseline
    );
    for index in 0..40 {
        let mut pair = [left, right];
        let cell = &mut pair[index / 20][index % 20].cell;
        *cell = match *cell {
            Cell::Absent => Cell::Step {
                answer: Answer::Null,
                cost: 0,
                after: if index < 20 { "s0" } else { "t0" },
            },
            Cell::Step {
                answer,
                cost,
                after,
            } => Cell::Step {
                answer,
                cost: cost + 1,
                after,
            },
        };
        let edited = request(&candidate, model(&pair[0], &pair[1]));
        assert!(matches!(admit(approval, edited), Err(Failure::Tables(_))));
        // A deliberate re-review changes the fingerprint even off the trace.
        let reapproved = request(&expected, model(&pair[0], &pair[1]));
        assert_ne!(
            admit(reapproved, edited).unwrap().input_digest().unwrap(),
            baseline
        );
    }
    let mut altered = submitted;
    altered.source_manifest_sha256[0] ^= 1;
    assert_eq!(
        admit(approval, altered).unwrap_err(),
        Failure::Mismatch {
            site: Site::Manifest,
            argument: None
        }
    );
    let mut updated = approval;
    updated.source_manifest_sha256 = altered.source_manifest_sha256;
    assert_ne!(
        admit(updated, altered).unwrap().input_digest().unwrap(),
        baseline
    );
    for (a, b) in [(false, true), (true, false), (true, true)] {
        let review = reviewed(a, b);
        let actual = proposal(a, b);
        let accepted = admit(request(&review, tables), request(&actual, tables)).unwrap();
        assert_ne!(accepted.input_digest().unwrap(), baseline);
    }
    let mut changed = candidate.clone();
    changed.query = Query::ReachAlarm;
    let mut reviewed_query = expected.clone();
    reviewed_query.query = Query::ReachAlarm;
    let changed = admit(request(&reviewed_query, tables), request(&changed, tables)).unwrap();
    assert_ne!(changed.input_digest().unwrap(), baseline);
    assert_ne!(
        checker_identity().to_hex().as_str(),
        verum_proof::admission::checker_identity().as_str()
    );
}

#[test]
fn t6832_no_unconsumed_input_on_either_side_of_admission() {
    use verum_proof::transition_table::{Difference, Failure as TableError};

    let (left, right) = fixture();
    let tables = model(&left, &right);
    let review = reviewed(true, true);
    let candidate = proposal(true, true);
    let approval = request(&review, tables);
    admit(approval, request(&candidate, tables)).unwrap();

    for side in [0, 1] {
        let rows = tables[side].rows;
        // Preserve cardinality. Both affected cells are explicit absences
        // off the observed path, yet one key is duplicated and one omitted.
        let mut replaced: Box<[_]> = rows.into();
        replaced[19] = replaced[18];
        let mut same_size = tables;
        same_size[side].rows = &replaced;
        let err = admit(approval, request(&candidate, same_size)).unwrap_err();
        let Failure::Tables(TableError::Rows(diff)) = err else {
            panic!("expected physical row witnesses");
        };
        assert_eq!(diff[side].missing_from_submission, Some(19));
        assert_eq!(diff[side].extra_in_submission, Some(19));
        assert_eq!(diff[side].submitted.duplicate, Some([18, 19]));
        assert_eq!(diff[1 - side], Difference::default());

        // A malformed review can agree with the submission. Inserting the
        // same extra key on both sides of that comparison leaves no diff.
        // It sorts strictly after every state, at physical input offset 0.
        let mut extended = [rows[19]; 21];
        extended[1..].copy_from_slice(rows);
        extended[0].before = "zz-outside";
        let mut trailing = tables;
        trailing[side].rows = &extended;
        assert_eq!(
            admit(request(&review, trailing), request(&candidate, trailing)).unwrap_err(),
            Failure::Tables(TableError::OutsideDomain { side, row: 0 }),
        );

        // Delete each cell from both copies, including every explicit Absent.
        // Report domain indices, independent of the physical row order.
        for omitted in 0..rows.len() {
            let mut shortened: Box<[_]> = rows.into();
            shortened.swap(omitted, 19);
            let mut incomplete = tables;
            incomplete[side].rows = &shortened[..19];
            assert_eq!(
                admit(
                    request(&review, incomplete),
                    request(&candidate, incomplete)
                )
                .unwrap_err(),
                Failure::Tables(TableError::MissingDefinition {
                    side,
                    state: omitted / X.len(),
                    input: omitted % X.len(),
                }),
            );
        }
    }

    // A redundant but well-formed clause with a fresh label must not be
    // ignored even if all observed conclusions and path steps remain valid.
    let mut additional = proposal(true, true);
    let mut extra = additional.clauses[0].clone();
    extra.label = "extra_initial".into();
    additional.clauses = additional.clauses.iter().cloned().chain([extra]).collect();
    assert_eq!(
        refused(&review, &additional),
        Failure::Mismatch {
            site: Site::Clauses,
            argument: None
        },
    );
}

#[path = "intent/credit.rs"]
mod credit;

#[path = "intent/ground.rs"]
mod ground;

#[path = "intent/shared.rs"]
mod shared;
