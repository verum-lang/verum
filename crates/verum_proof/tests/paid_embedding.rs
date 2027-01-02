//! The relation is external. Equal words still have distinct physical sites.
use verum_proof::{
    paid_embedding::{
        Cell::{self, Allowed as A, Forbidden as F, Unknown},
        Checked, Direction, Evidence, Failure, Image, MAX_STEPS, Outcome, Plan, Sequence,
        Witness::{self, Blocked, Full, Missing},
        verify,
    },
    paid_suffix::Span,
};

fn plan<'a>(left: &'a str, right: &'a str, relation: &'a [Cell]) -> Plan<'a> {
    Plan {
        left: Sequence {
            owner: "one",
            text: left,
        },
        right: Sequence {
            owner: "two",
            text: right,
        },
        relation,
        closed: true,
    }
}

fn site(i: usize) -> Span {
    Span {
        start: 4 * i,
        end: 4 * i + 3,
    }
}

fn image(i: usize, j: usize) -> Image {
    Image {
        left: site(i),
        right: site(j),
    }
}

fn replay(p: Plan<'_>, earliest: Witness<'_>, latest: Witness<'_>) -> Result<Checked, Failure> {
    let pin = p.pin()?;
    verify(
        p,
        pin,
        Evidence {
            pin,
            earliest,
            latest,
        },
        MAX_STEPS,
    )
}

#[test]
fn same_word_at_two_sites_is_ambiguous_unless_the_relation_excludes_one() {
    let p = plan("red?", "red red?", &[A, A]);
    let a = [image(0, 0)];
    let b = [image(0, 1)];
    assert_eq!(
        replay(p, Full(&a), Full(&b)).unwrap().outcome,
        Outcome::Ambiguous {
            at: site(0),
            earliest: site(0),
            latest: site(1)
        }
    );
    assert_eq!(
        replay(p, Full(&a), Full(&a)),
        Err(Failure::Mismatch(Direction::Latest))
    );
    assert_eq!(
        replay(p, Full(&b), Full(&a)),
        Err(Failure::Mismatch(Direction::Earliest))
    );
    let q = Plan {
        relation: &[F, A],
        ..p
    };
    let pin = p.pin().unwrap();
    let stale = Evidence {
        pin,
        earliest: Full(&b),
        latest: Full(&b),
    };
    assert_eq!(verify(q, pin, stale, MAX_STEPS), Err(Failure::Approval));
    assert_eq!(
        verify(q, q.pin().unwrap(), stale, MAX_STEPS),
        Err(Failure::Approval)
    );
    assert_eq!(
        replay(q, Full(&b), Full(&b)).unwrap().outcome,
        Outcome::Unique
    );
    let other_bytes = plan("red?", "red RED?", &[A, A]);
    assert_ne!(pin, other_bytes.pin().unwrap());
    assert_ne!(
        pin,
        Plan {
            left: Sequence {
                owner: "other",
                ..p.left
            },
            ..p
        }
        .pin()
        .unwrap()
    );
}

#[test]
fn raw_axis_end_can_equal_4096_for_both_extrema() {
    use verum_proof::paid_embedding_scope::{Count, Scope, check};

    // No question mark or trailing whitespace. End is exactly the byte cap.
    let text = format!("{}red", " ".repeat(4093));
    let p = plan("red", &text, &[A]);
    let scope = Scope {
        mask: &[0],
        counts: &[Count {
            word: "red",
            total: 1,
            selected: 1,
        }],
        closed: true,
    };
    check(p, p.pin().unwrap(), [scope; 2]).unwrap();
    let mut claim = [Image {
        left: site(0),
        right: Span {
            start: 4093,
            end: 4096,
        },
    }];
    assert_eq!(
        replay(p, Full(&claim), Full(&claim)).unwrap().outcome,
        Outcome::Unique
    );
    let correct = claim;
    claim[0].right.end -= 1;
    assert_eq!(
        replay(p, Full(&correct), Full(&claim)),
        Err(Failure::Mismatch(Direction::Latest))
    );
    let extra = format!("{text}?");
    assert_eq!(plan("red", &extra, &[A]).pin(), Err(Failure::Limit));
}

#[test]
fn a_single_occurrence_cannot_discharge_both_contacts() {
    let p = plan("red red", "red", &[A, A]);
    let first = [image(0, 0)];
    let last = [image(1, 0)];
    let lo = Blocked {
        at: site(1),
        path: &first,
    };
    let hi = Blocked {
        at: site(0),
        path: &last,
    };
    assert_eq!(
        replay(p, lo, hi).unwrap().outcome,
        Outcome::Impossible {
            forward: site(1),
            backward: site(0)
        }
    );
    assert_eq!(replay(p, lo, Missing), Err(Failure::Incomplete));
    assert_eq!(replay(p, Full(&first), hi), Err(Failure::Incomplete));
    assert_eq!(
        replay(p, Full(&[first[0], last[0]]), hi),
        Err(Failure::Mismatch(Direction::Earliest))
    );
    assert_eq!(
        replay(
            p,
            lo,
            Blocked {
                at: site(1),
                path: &last
            }
        ),
        Err(Failure::Mismatch(Direction::Latest))
    );
}

#[test]
fn a_hole_or_exhausted_scan_never_authorizes_a_verdict() {
    let p = plan("red red", "red red", &[A; 4]);
    let pin = p.pin().unwrap();
    let good = [image(0, 0), image(1, 1)];
    let e = Evidence {
        pin,
        earliest: Full(&good),
        latest: Full(&good),
    };
    assert_eq!(verify(p, pin, e, 3), Err(Failure::Budget));
    assert_eq!(
        verify(p, pin, e, 4),
        Ok(Checked {
            pin,
            outcome: Outcome::Unique,
            steps: 4
        })
    );
    assert_eq!(
        replay(
            p,
            Blocked {
                at: site(1),
                path: &good[..1]
            },
            Full(&good)
        ),
        Err(Failure::Mismatch(Direction::Earliest))
    );
    for q in [
        Plan { closed: false, ..p },
        Plan {
            relation: &[A, A, A],
            ..p
        },
        Plan {
            relation: &[A, Unknown, F, A],
            ..p
        },
    ] {
        assert_eq!(verify(q, pin, e, 4), Err(Failure::Incomplete));
    }
    assert_eq!(
        Plan {
            relation: &[A; 5],
            ..p
        }
        .pin(),
        Err(Failure::ExtraCells)
    );
    assert_eq!(plan("réd", "red", &[A]).pin(), Err(Failure::Unsupported));
    assert_eq!(
        plan("red", &"red ".repeat(129), &[A; 129]).pin(),
        Err(Failure::Limit)
    );
}

#[test]
fn both_orders_against_all_increasing_pairs_in_every_two_by_three_relation() {
    // These are all physical 2-subsets of a 3-word destination. Their
    // componentwise order is total for these dimensions.
    for bits in 0u8..64 {
        let allowed = |k: usize| (bits & (1 << k)) != 0;
        let cells: [Cell; 6] = std::array::from_fn(|i| if allowed(i) { A } else { F });
        let p = plan("red red?", "red red red?", &cells);
        let mut solutions = [[0; 2]; 3];
        let mut count = 0;
        for [a, b] in [[0, 1], [0, 2], [1, 2]] {
            if allowed(a) && allowed(3 + b) {
                solutions[count] = [a, b];
                count += 1;
            }
        }
        if count == 0 {
            let a = (0..3).find(|&j| allowed(j)).map(|j| image(0, j));
            let b = (0..3).rfind(|&j| allowed(3 + j)).map(|j| image(1, j));
            let forward = site(usize::from(a.is_some()));
            let backward = site(usize::from(b.is_none()));
            let lo = Blocked {
                path: a.as_slice(),
                at: forward,
            };
            let hi = Blocked {
                path: b.as_slice(),
                at: backward,
            };
            assert_eq!(
                replay(p, lo, hi).unwrap().outcome,
                Outcome::Impossible { forward, backward },
                "{bits}"
            );
        } else {
            let path = |[a, b]: [usize; 2]| [image(0, a), image(1, b)];
            let lo = path(solutions[0]);
            let hi = path(solutions[count - 1]);
            let got = replay(p, Full(&lo), Full(&hi)).unwrap();
            let expected = if count == 1 {
                Outcome::Unique
            } else {
                let i = usize::from(lo[0] == hi[0]);
                Outcome::Ambiguous {
                    at: site(i),
                    earliest: lo[i].right,
                    latest: hi[i].right,
                }
            };
            assert_eq!(got.outcome, expected, "{bits}");
        }
    }
}
