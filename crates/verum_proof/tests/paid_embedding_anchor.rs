use verum_proof::{
    paid_embedding::{self as path, Image, Plan, Sequence, Witness},
    paid_embedding_anchor::{Approval, Binding, Error, Evidence, verify},
    paid_embedding_extension as ext, paid_embedding_relation as relation,
    paid_embedding_scope::{self as scope, Count, Scope},
    paid_embedding_slots::{Slot, Submission},
    paid_provenance::renaming::Atom::{Literal as L, Variable as V},
    paid_suffix::Span,
};

const fn image(a: usize, b: usize, c: usize, d: usize) -> Image {
    Image {
        left: Span { start: a, end: b },
        right: Span { start: c, end: d },
    }
}

fn count(word: &str, total: usize, selected: usize) -> Count<'_> {
    Count {
        word,
        total,
        selected,
    }
}

// Independent coordinates. In the narrow case the word 'tags' is still
// present on both axes but belongs to neither full mask.
fn example(two: bool, narrow: bool, test: impl FnOnce(ext::Approval<'_>, Submission<'_>)) {
    let left = Sequence {
        owner: "a",
        text: "Who tags box?",
    };
    let right = Sequence {
        owner: "b",
        text: if two {
            "Who tags red red lid?"
        } else {
            "Who tags red lid?"
        },
    };
    let n = if two { 2 } else { 1 };
    let tag = count("tags", 1, usize::from(!narrow));
    let small = [count("Who", 1, 0), tag, count("box", 1, 1)];
    let large = [small[0], tag, count("red", n, n), count("lid", 1, 1)];
    let q = usize::from(narrow);
    let masks = [&[1, 2][q..], &[1, 2, 3, 4][q..n + 2]];
    let scopes = [
        Scope {
            mask: masks[0],
            counts: &small,
            closed: true,
        },
        Scope {
            mask: masks[1],
            counts: &large,
            closed: true,
        },
    ];
    let r = relation::derive([left, right], scopes).unwrap();
    let slot = Slot {
        id: 7,
        root: r.root,
        ppin: blake3::hash(b"plan").into(),
        spin: blake3::hash(b"scope").into(),
        budget: 10,
        masks,
    };
    let pos = 2 + n;
    let expanded = [L("Who"), L("tags"), L("red"), L("red"), V(4)];
    let short = [L("Who"), L("tags"), L("red"), V(3)];
    let prior = ext::Approval {
        slot,
        closed: true,
        embedding: &[0, 1, pos],
        pattern: &[L("Who"), L("tags"), V(2)],
        expanded: if two { &expanded } else { &short },
        projected: &[1, pos][q..],
    };
    let last = if two {
        image(9, 12, 17, 20)
    } else {
        image(9, 12, 13, 16)
    };
    let hi = [image(0, 3, 0, 3), image(4, 8, 4, 8), last];
    let mut lo = hi;
    if !two {
        lo[2] = image(9, 12, 9, 12);
    }
    test(
        prior,
        Submission {
            id: 7,
            plan_bytes: b"plan",
            scope_bytes: b"scope",
            plan: Plan {
                left,
                right,
                closed: true,
                relation: &r.cells,
            },
            scopes,
            evidence: path::Evidence {
                pin: r.root,
                earliest: Witness::Full(&lo),
                latest: Witness::Full(&hi),
            },
        },
    );
}

const TAG: Binding = Binding {
    positions: [1, 1],
    mask_ranks: [0, 0],
    image: image(4, 8, 4, 8),
};
const BOX: Binding = Binding {
    positions: [2, 4],
    mask_ranks: [1, 3],
    image: image(9, 12, 17, 20),
};

#[test]
fn full_mask_rank_slot_rank_and_word_ordinal_are_distinct() {
    example(true, false, |ext, item| {
        let full = Approval {
            extension_pin: ext.pin().unwrap(),
            slots: &[1, 2],
            pivot: 1,
        };
        let pin = full.pin().unwrap();
        let proof = Evidence {
            pin,
            bindings: &[TAG, BOX],
        };
        let answer = verify(pin, full, ext, item, proof).unwrap();
        assert_eq!(answer.pivot, BOX);
        assert_eq!(&*answer.extension.inserted, &[2, 3]);

        let single = Approval {
            slots: &[2],
            pivot: 0,
            ..full
        };
        for changed in [single, Approval { pivot: 0, ..full }] {
            assert_eq!(verify(pin, changed, ext, item, proof), Err(Error::Approval));
        }
        let approved = single.pin().unwrap();
        let fresh = Evidence {
            pin: approved,
            bindings: &[BOX],
        };
        assert_eq!(
            verify(approved, single, ext, item, fresh).unwrap().pivot,
            BOX
        );
        assert_eq!(
            verify(approved, single, ext, item, proof),
            Err(Error::Approval)
        );

        example(true, true, |other, next| {
            assert_eq!(next.plan.pin(), item.plan.pin());
            assert_eq!(
                verify(approved, single, other, next, fresh),
                Err(Error::Extension(ext::Error::Approval))
            );
            let new = Approval {
                extension_pin: other.pin().unwrap(),
                ..single
            };
            let p = new.pin().unwrap();
            let check =
                |bindings: &[Binding]| verify(p, new, other, next, Evidence { pin: p, bindings });
            assert_eq!(check(&[BOX]), Err(Error::Rank { slot: 0, side: 0 }));
            let expected = Binding {
                mask_ranks: [0, 2],
                ..BOX
            };
            assert_eq!(check(&[expected]).unwrap().pivot, expected);
        });
    });
}

#[test]
fn missing_extra_nonpivot_and_insertion_cannot_select_a_different_anchor() {
    example(true, false, |ext, item| {
        let a = Approval {
            extension_pin: ext.pin().unwrap(),
            slots: &[1, 2],
            pivot: 1,
        };
        let pin = a.pin().unwrap();
        let check = |bindings: &[Binding]| verify(pin, a, ext, item, Evidence { pin, bindings });
        assert_eq!(check(&[TAG]), Err(Error::Missing(1)));
        assert_eq!(check(&[TAG, BOX, BOX]), Err(Error::Extra(2)));
        assert_eq!(
            check(&[BOX, TAG]),
            Err(Error::Position { slot: 0, side: 0 })
        );
        for side in 0..2 {
            let mut bad = TAG;
            bad.mask_ranks[side] = usize::MAX;
            assert_eq!(check(&[bad, BOX]), Err(Error::Rank { slot: 0, side }));
            bad = TAG;
            bad.positions[side] = usize::MAX;
            assert_eq!(check(&[bad, BOX]), Err(Error::Position { slot: 0, side }));
            bad = TAG;
            if side == 0 {
                bad.image.left.end += 1
            } else {
                bad.image.right.start += 1
            }
            assert_eq!(check(&[bad, BOX]), Err(Error::Span { slot: 0, side }));
        }
        for start in [9, 13] {
            let bad = Binding {
                image: image(9, 12, start, start + 3),
                ..BOX
            };
            assert_eq!(check(&[TAG, bad]), Err(Error::Span { slot: 1, side: 1 }));
        }
        for slots in [&[][..], &[1, 1], &[2, 1]] {
            assert_eq!(Approval { slots, ..a }.pin(), Err(Error::Slots));
        }
        assert_eq!(Approval { pivot: 2, ..a }.pin(), Err(Error::Pivot));
        for i in [0, usize::MAX] {
            let changed = Approval {
                slots: &[i],
                pivot: 0,
                ..a
            };
            let p = changed.pin().unwrap();
            assert_eq!(
                verify(
                    p,
                    changed,
                    ext,
                    item,
                    Evidence {
                        pin: p,
                        bindings: &[TAG]
                    }
                ),
                Err(Error::Unselected { slot: 0, side: 0 })
            );
        }
    });
}

#[test]
fn anchor_does_not_bypass_uniqueness_multiplicity_or_complete_replay() {
    for two in [false, true] {
        example(two, false, |ext, item| {
            // Even a shared first pivot cannot authorize an ambiguous path.
            let a = Approval {
                extension_pin: ext.pin().unwrap(),
                slots: &[1],
                pivot: 0,
            };
            let pin = a.pin().unwrap();
            let check = |submission: Submission<'_>| {
                verify(
                    pin,
                    a,
                    ext,
                    submission,
                    Evidence {
                        pin,
                        bindings: &[TAG],
                    },
                )
            };
            if !two {
                assert_eq!(check(item), Err(Error::Extension(ext::Error::Ambiguous)));
                return;
            }
            assert_eq!(check(item).unwrap().pivot, TAG);
            let mut missing = item;
            missing.evidence.latest = Witness::Missing;
            assert!(matches!(
                check(missing),
                Err(Error::Extension(ext::Error::Replay(_)))
            ));
            let mut counts: [Count; 4] = item.scopes[1].counts.try_into().unwrap();
            counts[2].selected -= 1;
            let mut wrong = item;
            wrong.scopes[1].counts = &counts;
            assert_eq!(
                check(wrong),
                Err(Error::Extension(ext::Error::Relation(
                    relation::Error::Scope(scope::Error::Multiplicity { side: 1, group: 2 })
                )))
            );
        });
    }
}
