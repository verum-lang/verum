use verum_proof::{
    paid_embedding::{Evidence, Image, Outcome, Plan, Sequence, Witness},
    paid_embedding_extension::{Approval, Checked, Error, verify},
    paid_embedding_relation::derive,
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{Slot, Submission},
    paid_provenance::renaming::Atom::{self, Literal as L, Variable as V},
    paid_suffix::Span,
};

fn inventory<'a>(words: &[&'a str], mask: &[usize]) -> Box<[Count<'a>]> {
    words
        .iter()
        .enumerate()
        .filter(|(i, w)| !words[..*i].contains(w))
        .map(|(_, &word)| Count {
            word,
            total: words.iter().filter(|&&w| w == word).count(),
            selected: mask.iter().filter(|&&i| words[i] == word).count(),
        })
        .collect()
}

#[derive(Clone, Copy)]
struct Claim<'a> {
    embedding: &'a [usize],
    short: &'a [Atom<'a>],
    long: &'a [Atom<'a>],
    projected: &'a [usize],
}

fn replay(
    axes: [(&str, &[usize]); 2],
    bounds: [&[usize]; 2],
    claim: Claim<'_>,
    approved: Option<[u8; 32]>,
) -> Result<Checked, Error> {
    let [a, b] = axes.map(|(text, _)| {
        text.trim_end_matches('?')
            .split_ascii_whitespace()
            .collect::<Box<[_]>>()
    });
    let masks = axes.map(|(_, m)| m);
    let ca = inventory(&a, masks[0]);
    let cb = inventory(&b, masks[1]);
    let scopes = [
        Scope {
            mask: masks[0],
            counts: &ca,
            closed: true,
        },
        Scope {
            mask: masks[1],
            counts: &cb,
            closed: true,
        },
    ];
    let left = Sequence {
        owner: "source",
        text: axes[0].0,
    };
    let right = Sequence {
        owner: "dest",
        text: axes[1].0,
    };
    let r = derive([left, right], scopes).unwrap();
    let plan = Plan {
        left,
        right,
        closed: true,
        relation: &r.cells,
    };
    let span = |words: &[&str], i: usize| {
        let start = words[..i].iter().map(|w| w.len() + 1).sum::<usize>();
        Span {
            start,
            end: start + words[i].len(),
        }
    };
    let [lo, hi] = bounds.map(|e| {
        e.iter()
            .enumerate()
            .map(|(i, &j)| Image {
                left: span(&a, i),
                right: span(&b, j),
            })
            .collect::<Box<[_]>>()
    });
    let evidence = Evidence {
        pin: r.root,
        earliest: Witness::Full(&lo),
        latest: Witness::Full(&hi),
    };
    // The two documents are opaque at this typed layer.
    let plan_bytes = left.text.as_bytes();
    let scope_bytes = right.text.as_bytes();
    let slot = Slot {
        id: 7,
        ppin: blake3::hash(plan_bytes).into(),
        spin: blake3::hash(scope_bytes).into(),
        root: r.root,
        masks,
        budget: 2 * b.len(),
    };
    let prior = Approval {
        slot,
        closed: true,
        embedding: claim.embedding,
        pattern: claim.short,
        expanded: claim.long,
        projected: claim.projected,
    };
    let item = Submission {
        id: 7,
        plan_bytes,
        scope_bytes,
        plan,
        scopes,
        evidence,
    };
    verify(
        approved.unwrap_or_else(|| prior.pin().unwrap()),
        prior,
        item,
    )
}

#[test]
fn repeated_insertions_are_allowed_but_never_occupy_a_projected_slot() {
    let questions = [
        ("Who tags box?", &[1, 2][..]),
        ("Who tags red red lid?", &[1, 2, 3, 4][..]),
    ];
    let bounds = [&[0, 1, 4][..]; 2];
    let claim = Claim {
        embedding: bounds[0],
        short: &[L("Who"), L("tags"), V(2)],
        long: &[L("Who"), L("tags"), L("red"), L("red"), V(4)],
        projected: &[1, 4],
    };
    let ok = replay(questions, bounds, claim, None).unwrap();
    assert_eq!(ok.embedding.outcome, Outcome::Unique);
    assert_eq!(&*ok.inserted, &[2, 3]);
    let changed = Claim {
        projected: &[1, 3],
        ..claim
    };
    assert_eq!(
        replay(questions, bounds, changed, Some(ok.pin)),
        Err(Error::Approval)
    );
    assert_eq!(
        replay(questions, bounds, changed, None),
        Err(Error::Projection(1))
    );
    assert_eq!(
        replay(
            questions,
            bounds,
            Claim {
                projected: &[1],
                ..claim
            },
            None
        ),
        Err(Error::Length)
    );
    assert_eq!(
        replay(
            questions,
            bounds,
            Claim {
                long: &[L("Who"), L("tags"), V(2), L("red"), V(4)],
                ..claim
            },
            None
        ),
        Err(Error::Expanded(2))
    );
    let single = [questions[0], ("Who tags red lid?", &[1, 2, 3][..])];
    assert_eq!(
        replay(single, [&[0, 1, 2], &[0, 1, 3]], claim, None),
        Err(Error::Ambiguous)
    );
}

#[test]
fn a_unique_path_can_still_reuse_an_inserted_spelling() {
    // The two fixed landmarks force X and Y onto the two A positions.
    let questions = [
        ("A M A N?", &[0, 2][..]),
        ("X M Y N X Y?", &[0, 2, 4, 5][..]),
    ];
    let bounds = [&[0, 1, 2, 3][..]; 2];
    let claim = Claim {
        embedding: bounds[0],
        short: &[V(0), L("M"), V(0), L("N")],
        long: &[V(0), L("M"), V(0), L("N"), L("X"), L("Y")],
        projected: &[0, 2],
    };
    assert_eq!(
        replay(questions, bounds, claim, None),
        Err(Error::Alias {
            inserted: 4,
            retained: 0
        })
    );
}

#[test]
fn repeated_variable_uses_first_physical_occurrence_on_each_axis() {
    let questions = [("A A?", &[0, 1][..]), ("Z X X?", &[0, 1, 2][..])];
    let bounds = [&[1, 2][..]; 2];
    let claim = Claim {
        embedding: bounds[0],
        short: &[V(0), V(0)],
        long: &[L("Z"), V(1), V(1)],
        projected: &[1, 2],
    };
    let ok = replay(questions, bounds, claim, None).unwrap();
    assert_eq!(&*ok.inserted, &[0]);
    assert_eq!(
        replay(
            questions,
            bounds,
            Claim {
                embedding: &[2, 1],
                ..claim
            },
            None
        ),
        Err(Error::Address(0))
    );
    let split = Claim {
        long: &[L("Z"), V(1), V(2)],
        ..claim
    };
    assert_eq!(
        replay(questions, bounds, split, Some(ok.pin)),
        Err(Error::Approval)
    );
    assert_eq!(
        replay(questions, bounds, split, None),
        Err(Error::Expanded(2))
    );
    assert_eq!(
        replay(
            questions,
            bounds,
            Claim {
                short: &[V(0), V(1)],
                ..claim
            },
            None
        ),
        Err(Error::Pattern(1))
    );
    let fixed = [questions[0], ("Z A A?", &[0, 1, 2][..])];
    let same = Claim {
        short: &[L("A"), L("A")],
        long: &[L("Z"), L("A"), L("A")],
        ..claim
    };
    assert!(replay(fixed, bounds, same, None).is_ok());
    assert_eq!(replay(fixed, bounds, claim, None), Err(Error::Pattern(0)));
}

#[test]
fn distinct_classes_must_not_merge_even_without_inserted_aliases() {
    let questions = [
        ("A M B N A P B?", &[0, 2, 4, 6][..]),
        ("X M X N Y P Y Z?", &[0, 2, 4, 6, 7][..]),
    ];
    let bounds = [&[0, 1, 2, 3, 4, 5, 6][..]; 2];
    let claim = Claim {
        embedding: bounds[0],
        short: &[V(0), L("M"), V(2), L("N"), V(0), L("P"), V(2)],
        long: &[V(0), L("M"), V(2), L("N"), V(0), L("P"), V(2), L("Z")],
        projected: &[0, 2, 4, 6],
    };
    assert_eq!(
        replay(questions, bounds, claim, None),
        Err(Error::Equality {
            first: 0,
            second: 2
        })
    );
}

#[test]
fn first_conflicting_class_is_symmetric_across_a_shifted_image() {
    // Landmarks M, N, P force the same path for all four partitions.
    // At position 4 both classes already exist, with representatives 0 and 2.
    let bounds = [&[1, 2, 3, 4, 5, 6, 7][..]; 2];
    for (a, first, last) in [("A M B N A P B?", 0, 2), ("A M B N B P A?", 2, 0)] {
        for (b, x, y) in [("Z X M Y N X P Y?", 1, 3), ("Z X M Y N Y P X?", 3, 1)] {
            let claim = Claim {
                embedding: bounds[0],
                short: &[V(0), L("M"), V(2), L("N"), V(first), L("P"), V(last)],
                long: &[L("Z"), V(1), L("M"), V(3), L("N"), V(x), L("P"), V(y)],
                projected: &[1, 3, 5, 7],
            };
            let axes = [(a, &[0, 2, 4, 6][..]), (b, &[0, 1, 3, 5, 7][..])];
            let got = replay(axes, bounds, claim, None);
            if first + 1 == x {
                assert_eq!(&*got.unwrap().inserted, &[0]);
            } else {
                assert_eq!(got, Err(Error::Equality { first: 0, second: 4 }));
            }
        }
    }
}

#[test]
fn an_inserted_alias_can_precede_its_first_retained_occurrence() {
    let axes = [
        ("S A M A N?", &[1, 3][..]),
        ("X S X M Y N Y?", &[0, 2, 4, 6][..]),
    ];
    let bounds = [&[1, 2, 3, 4, 5][..]; 2];
    let claim = Claim {
        embedding: bounds[0],
        short: &[L("S"), V(1), L("M"), V(1), L("N")],
        long: &[L("X"), L("S"), V(2), L("M"), V(2), L("N"), L("Y")],
        projected: &[2, 4],
    };
    // The earlier insertion error must win over both the later alias and split.
    assert_eq!(
        replay(axes, bounds, claim, None),
        Err(Error::Alias { inserted: 0, retained: 2 })
    );
}

#[test]
fn gaps_preserve_absolute_references_and_selected_order() {
    let questions = [
        ("A M A?", &[0, 2][..]),
        ("Z Z Z X M X?", &[0, 1, 2, 3, 5][..]),
    ];
    let bounds = [&[3, 4, 5][..]; 2];
    let claim = Claim {
        embedding: bounds[0],
        short: &[V(0), L("M"), V(0)],
        long: &[L("Z"), L("Z"), L("Z"), V(3), L("M"), V(3)],
        projected: &[3, 5],
    };
    assert_eq!(
        &*replay(questions, bounds, claim, None).unwrap().inserted,
        &[0, 1, 2]
    );
    assert_eq!(
        replay(
            questions,
            bounds,
            Claim {
                projected: &[5, 3],
                ..claim
            },
            None
        ),
        Err(Error::Projection(0))
    );
    assert_eq!(
        replay(
            questions,
            bounds,
            Claim {
                embedding: &[usize::MAX, 4, 5],
                ..claim
            },
            None
        ),
        Err(Error::Address(0))
    );
    assert!(matches!(
        replay(questions, [bounds[0], &[3, 4]], claim, None),
        Err(Error::Replay(_))
    ));
}

#[test]
fn repeated_variable_partitions_match_the_pairwise_oracle() {
    // All partitions of six sites into three pairs, up to renaming.
    let pairs = (0..729usize)
        .map(|mut code| {
            std::array::from_fn::<_, 6, _>(|_| {
                let x = code % 3;
                code /= 3;
                x
            })
        })
        .filter(|p| {
            p[0] == 0
                && p.iter().find(|&&x| x != 0) == Some(&1)
                && (0..3).all(|k| p.iter().filter(|&&x| x == k).count() == 2)
        })
        .collect::<Box<[_]>>();
    assert_eq!(pairs.len(), 15);
    let mut accepted = 0;
    for (p, &a) in pairs.iter().enumerate() {
        for (q, &b) in pairs.iter().enumerate() {
            // A singleton literal cannot match a doubled variable. Rotate its
            // location through every gap, including both ends.
            let gap = (p + q) % 7;
            let e = std::array::from_fn::<_, 6, _>(|i| i + usize::from(i >= gap));
            let left = a.map(|x| ["A", "B", "C"][x]).join(" ");
            let mut right = ["Z"; 7];
            let mut short = [V(0); 6];
            let mut long = [L("Z"); 7];
            for i in 0..6 {
                right[e[i]] = ["X", "Y", "W"][b[i]];
                short[i] = V((0..=i).find(|&k| a[i] == a[k]).unwrap());
                long[e[i]] = V(e[(0..=i).find(|&k| b[i] == b[k]).unwrap()]);
            }
            let right = right.join(" ");
            let claim = Claim { embedding: &e, short: &short, long: &long, projected: &e };
            let axes = [
                (left.as_str(), &[0, 1, 2, 3, 4, 5][..]),
                (right.as_str(), &[0, 1, 2, 3, 4, 5, 6][..]),
            ];
            let got = replay(axes, [&e; 2], claim, None);
            // Compare all previous physical pairs in the original error order.
            let conflict = (0..6).find_map(|i| {
                (0..i)
                    .find(|&k| (a[k] == a[i]) != (b[k] == b[i]))
                    .map(|k| Error::Equality { first: k, second: i })
            });
            if let Some(why) = conflict {
                assert_eq!(got, Err(why), "a={a:?}, b={b:?}, gap={gap}");
            } else {
                assert_eq!(&*got.unwrap().inserted, &[gap]);
                accepted += 1;
            }
        }
    }
    assert_eq!(accepted, 15);
}

#[test]
fn final_variable_at_full_width_requires_the_absolute_site_and_unique_order() {
    let names = std::array::from_fn::<_, 126, _>(|i| {
        format!("{}{}", char::from(b'a' + (i / 26) as u8), char::from(b'a' + (i % 26) as u8))
    });
    let prefix = names.join(" ");
    let left = format!("{prefix} A?");
    let right = format!("Z {prefix} X?");
    let axes = [(left.as_str(), &[126][..]), (right.as_str(), &[0, 127][..])];
    let e = std::array::from_fn::<_, 127, _>(|i| i + 1);
    let mut short = [V(126); 127];
    let mut long = [V(127); 128];
    long[0] = L("Z");
    for (i, name) in names.iter().enumerate() {
        short[i] = L(name);
        long[i + 1] = L(name);
    }
    let claim = Claim { embedding: &e, short: &short, long: &long, projected: &[127] };
    assert_eq!(&*replay(axes, [&e; 2], claim, None).unwrap().inserted, &[0]);
    let mut wrong = long;
    wrong[127] = V(126);
    assert_eq!(
        replay(axes, [&e; 2], Claim { long: &wrong, ..claim }, None),
        Err(Error::Expanded(127))
    );
    // Moving Z past all landmarks lets either final position carry the variable.
    let ambiguous = format!("{prefix} Z X?");
    let axes = [axes[0], (ambiguous.as_str(), &[126, 127][..])];
    let lo = std::array::from_fn::<_, 127, _>(|i| i);
    let mut hi = lo;
    hi[126] = 127;
    let mut proposal = [L("X"); 128];
    proposal[..127].copy_from_slice(&short);
    let earliest = Claim { embedding: &lo, short: &short, long: &proposal, projected: &[126] };
    assert_eq!(replay(axes, [&lo, &hi], earliest, None), Err(Error::Ambiguous));
}
