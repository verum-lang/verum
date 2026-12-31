use verum_proof::functional_dependency::{Failure, Goal, Input, Outcome, Row, produce, replay};

fn input<'a>(rows: &'a [Row<'a>]) -> Input<'a> {
    Input {
        scope: "document/1:byte-ranges",
        key_columns: &["event.start", "event.end", "source.start", "source.end"],
        value_columns: &["mention.start", "mention.end"],
        rows,
    }
}

const A: Row<'static> = Row {
    active: true,
    key: &[17, 31, 0, 3],
    value: &[17, 20],
};
const B: Row<'static> = Row {
    key: &[17, 31, 5, 8],
    ..A
};
const ALT: Row<'static> = Row {
    value: &[28, 31],
    ..A
};
const OFF: Row<'static> = Row {
    active: false,
    ..ALT
};

#[test]
fn first_pair_is_ordered_by_second_then_first_position_in_the_unfiltered_input() {
    // The first key in sorted order conflicts later. Either copy of B
    // witnesses the earlier conflict, but only the first is canonical.
    let rows = [A, OFF, B, B, Row { key: B.key, ..ALT }, ALT, OFF];
    let expected = input(&rows);
    let mut proof = produce(expected).unwrap();
    let checked = replay(Goal::Finite(expected), &proof).unwrap();
    assert_eq!(
        checked.outcome(),
        Outcome::FirstConflict { left: 2, right: 4 }
    );
    assert_eq!(checked.lookup(B.key), Some(B.value));
    for other in [
        Outcome::FirstConflict { left: 3, right: 4 },
        Outcome::FirstConflict { left: 0, right: 5 },
        Outcome::FirstConflict { left: 0, right: 1 },
        Outcome::Recoverable,
    ] {
        proof.outcome = other;
        assert_eq!(
            replay(Goal::Finite(expected), &proof).unwrap_err(),
            Failure::WrongOutcome
        );
    }

    // Removing even a trailing inactive row preserves both witness indices.
    let truncated = produce(input(&rows[..6])).unwrap();
    assert_eq!(
        truncated.outcome,
        Outcome::FirstConflict { left: 2, right: 4 }
    );
    assert_eq!(
        replay(Goal::Finite(expected), &truncated).unwrap_err(),
        Failure::InputMismatch
    );
}

#[test]
fn exact_coverage_even_for_equal_rows_and_no_universal_claim() {
    let rows = [OFF, A, A, B];
    let expected = input(&rows);
    let mut proof = produce(expected).unwrap();
    assert_eq!(
        replay(Goal::Finite(expected), &proof).unwrap().outcome(),
        Outcome::Recoverable
    );
    assert_eq!(
        replay(Goal::AllLists, &proof).unwrap_err(),
        Failure::Unsupported
    );
    let other = Input {
        scope: "other",
        ..expected
    };
    assert_eq!(
        replay(Goal::Finite(other), &proof).unwrap_err(),
        Failure::InputMismatch
    );
    let reordered = [A, OFF, A, B];
    assert_eq!(
        replay(Goal::Finite(input(&reordered)), &proof).unwrap_err(),
        Failure::InputMismatch
    );
    for order in [
        &[1, 3][..],
        &[2, 1, 3],
        &[1, 1, 3],
        &[0, 1, 3],
        &[1, 2, usize::MAX],
    ] {
        proof.order = order.into();
        assert_eq!(
            replay(Goal::Finite(expected), &proof).unwrap_err(),
            Failure::InvalidOrder
        );
    }
    // Repeating the same borrowed tuple still consumes its full logical size.
    let big = [Row {
        key: &[0; 128],
        ..A
    }; 1024];
    assert!(matches!(
        produce(Input { key_columns: &["word"; 128], ..input(&big) }),
        Err(Failure::ResourceExhausted)
    ));
}

#[test]
fn never_promote_a_finite_or_empty_table_to_another_domain() {
    let zeros = [Row {
        active: true,
        key: &[0, 0, 0, 0],
        value: &[0, 0],
    }];
    for rows in [&zeros[..], &[]] {
        let approved = input(rows);
        let proof = produce(approved).unwrap();
        let checked = replay(Goal::Finite(approved), &proof).unwrap();
        assert_eq!(checked.input(), approved);
        assert_eq!(replay(Goal::AllLists, &proof).unwrap_err(), Failure::Unsupported);
        let swapped = Input {
            key_columns: &["source.start", "source.end", "event.start", "event.end"],
            ..approved
        };
        let changed = Input {
            value_columns: &["site.start", "site.end"],
            ..approved
        };
        for other in [swapped, changed] {
            let untrusted = produce(other).unwrap();
            assert_eq!(untrusted.outcome, proof.outcome);
            assert_eq!(
                replay(Goal::Finite(approved), &untrusted).unwrap_err(),
                Failure::InputMismatch
            );
        }
    }
    let rows = [A, OFF];
    let approved = input(&rows);
    for other in [[Row { active: false, ..A }, OFF], [A, Row { value: A.value, ..OFF }]] {
        let forged = produce(input(&other)).unwrap();
        assert_eq!(forged.outcome, Outcome::Recoverable);
        assert_eq!(
            replay(Goal::Finite(approved), &forged).unwrap_err(),
            Failure::InputMismatch
        );
    }
    let invalid = [Row { value: &[], ..OFF }];
    assert!(matches!(produce(input(&invalid)), Err(Failure::InvalidScope)));
}

#[test]
fn identical_decision_text_cannot_establish_equality_of_physical_sites() {
    let text = Row {
        active: true,
        key: &[0, 0],
        value: &[76, 105, 97],
    };
    let labels = [text, text];
    let named = Input {
        scope: "document/1",
        key_columns: &["history", "situation"],
        value_columns: &["byte.0", "byte.1", "byte.2"],
        rows: &labels,
    };
    let proof = produce(named).unwrap();
    assert_eq!(
        replay(Goal::Finite(named), &proof).unwrap().outcome(),
        Outcome::Recoverable
    );
    let locations = [
        Row {
            value: &[54, 57],
            ..text
        },
        Row {
            value: &[63, 66],
            ..text
        },
    ];
    let sites = Input {
        scope: "document/1",
        key_columns: &["history", "situation"],
        value_columns: &["site.start", "site.end"],
        rows: &locations,
    };
    assert_eq!(
        replay(Goal::Finite(sites), &proof).unwrap_err(),
        Failure::InputMismatch
    );
    let proof = produce(sites).unwrap();
    assert_eq!(
        replay(Goal::Finite(sites), &proof).unwrap().outcome(),
        Outcome::FirstConflict { left: 0, right: 1 }
    );
}

#[test]
fn compare_with_independent_ordered_pair_search_on_small_lists() {
    let alphabet = [OFF, A, B, ALT, Row { key: B.key, ..ALT }];
    for n in 0..=5 {
        for mut code in 0..alphabet.len().pow(n) {
            let mut rows = [OFF; 5];
            let rows = &mut rows[..n as usize];
            for row in rows.iter_mut() {
                *row = alphabet[code % alphabet.len()];
                code /= alphabet.len();
            }
            let mut want = Outcome::Recoverable;
            'outer: for (right, b) in rows.iter().enumerate() {
                for (left, a) in rows[..right].iter().enumerate() {
                    if a.active && b.active && a.key == b.key && a.value != b.value {
                        want = Outcome::FirstConflict { left, right };
                        break 'outer;
                    }
                }
            }
            let expected = input(rows);
            let proof = produce(expected).unwrap();
            let checked = replay(Goal::Finite(expected), &proof).unwrap();
            assert_eq!(checked.outcome(), want);
            let restored = rows
                .iter()
                .filter(|r| r.active)
                .all(|r| checked.lookup(r.key) == Some(r.value));
            assert_eq!(restored, want == Outcome::Recoverable);
            assert_eq!(checked.lookup(&[]), None);
            if n == 0 {
                assert_eq!(checked.lookup(A.key), None);
            }
        }
    }
}
