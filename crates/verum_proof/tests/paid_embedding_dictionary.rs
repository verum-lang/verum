//! Independent byte offsets from construction, without splitting or trimming
//! in the oracle. Compare direct, roster and extension replay on the same proof.
use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Evidence, Failure, Image, Plan, Sequence, Witness,
    },
    paid_embedding_extension::{self as ext, Approval},
    paid_embedding_relation as relation,
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{self as slots, Registry, Slot, Submission},
    paid_provenance::renaming::Atom::{Literal, Variable},
    paid_suffix::Span,
};

static COUNTS: [Count<'static>; 3] = [
    Count {
        word: "A",
        total: 2,
        selected: 2,
    },
    Count {
        word: "Z",
        total: 1,
        selected: 1,
    },
    Count {
        word: "X",
        total: 2,
        selected: 2,
    },
];
fn scopes() -> [Scope<'static>; 2] {
    [
        Scope {
            mask: &[0, 1],
            counts: &COUNTS[..1],
            closed: true,
        },
        Scope {
            mask: &[0, 1, 2],
            counts: &COUNTS[1..],
            closed: true,
        },
    ]
}
fn axes<'a>(left: &'a str, right: &'a str) -> [Sequence<'a>; 2] {
    [
        Sequence {
            owner: "left",
            text: left,
        },
        Sequence {
            owner: "right",
            text: right,
        },
    ]
}

#[test]
fn physical_addresses_survive_all_ascii_separators_and_optional_marker() {
    for gap in [" ", "\t", "\r", "\n", "\x0c", "\r\n \t"] {
        for end in ["", "?", " ?\r\n", "\t"] {
            let a = format!("\t A{gap}A{end}");
            let b = format!("\rZ{gap}X{gap}X{end}");
            let axes = axes(&a, &b);
            let scopes = scopes();
            let matrix = relation::derive(axes, scopes).unwrap();
            assert_eq!(&*matrix.cells, &[F, A, A, F, A, A]);
            let mut h = blake3::Hasher::new_derive_key(path::PROFILE);
            for s in ["left", a.as_str(), "right", b.as_str()] {
                h.update(&(s.len() as u64).to_le_bytes());
                h.update(s.as_bytes());
            }
            h.update(&[0, 1, 1, 0, 1, 1]);
            let root: [u8; 32] = h.finalize().into();
            assert_eq!(matrix.root, root);
            let plan = Plan {
                left: axes[0],
                right: axes[1],
                relation: &matrix.cells,
                closed: true,
            };
            let span = |start| Span {
                start,
                end: start + 1,
            };
            let g = gap.len();
            let images = [
                Image {
                    left: span(2),
                    right: span(2 + g),
                },
                Image {
                    left: span(3 + g),
                    right: span(3 + 2 * g),
                },
            ];
            let evidence = Evidence {
                pin: root,
                earliest: Witness::Full(&images),
                latest: Witness::Full(&images),
            };
            let slot = Slot {
                id: 1,
                root,
                budget: 5,
                masks: scopes.map(|s| s.mask),
                ppin: blake3::hash(a.as_bytes()).into(),
                spin: blake3::hash(b.as_bytes()).into(),
            };
            let item = Submission {
                id: 1,
                plan_bytes: a.as_bytes(),
                scope_bytes: b.as_bytes(),
                plan,
                scopes,
                evidence,
            };
            let registration = Approval {
                slot,
                closed: true,
                embedding: &[1, 2],
                projected: &[1, 2],
                pattern: &[Variable(0), Variable(0)],
                expanded: &[Literal("Z"), Variable(1), Variable(1)],
            };
            let pin = registration.pin().unwrap();
            let check = |x| ext::verify(pin, registration, x);
            let registry = Registry {
                closed: true,
                slots: &[slot],
            };
            let direct = path::verify(plan, root, evidence, 5).unwrap();
            assert_eq!(direct.steps, 5);
            assert_eq!(direct.outcome, path::Outcome::Unique);
            assert_eq!(slots::verify(registry, &[item]).unwrap()[0].result, direct);
            assert_eq!(check(item).unwrap().embedding, direct);
            let mut shifted = images;
            shifted[0].right = images[1].right;
            let mut changed = item;
            changed.evidence.latest = Witness::Full(&shifted);
            let mut wrong = item;
            wrong.scope_bytes = b"another";
            let mut other = item;
            other.plan_bytes = b"another";
            let mut moved = item;
            moved.id = 2;
            for x in [changed, wrong, other, moved] {
                let expected = slots::verify(registry, &[x]).unwrap_err();
                assert_eq!(check(x), Err(ext::Error::Replay(expected)));
            }
            let low = Approval {
                slot: Slot { budget: 4, ..slot },
                ..registration
            };
            assert_eq!(
                ext::verify(low.pin().unwrap(), low, item),
                Err(ext::Error::Replay(slots::Failure::Replay(
                    0,
                    Failure::Budget
                )))
            );
        }
    }
}

#[test]
fn retain_the_precedence_of_limits_and_unsupported_syntax() {
    let many = "A ".repeat(129);
    let malformed = format!("{many}!");
    let bad_marker = format!("{}??", "A ".repeat(128));
    let extra = format!("{}A?", " ".repeat(4095));
    use Failure::{Limit, Unsupported};
    for (l, r, direct, inferred) in [
        ("A A??", "Z X X?", Unsupported, Unsupported),
        ("A? A", "Z X X?", Unsupported, Unsupported),
        ("A\x0bA", "Z X X?", Unsupported, Unsupported),
        ("A A", "Z X é?", Unsupported, Unsupported),
        (" ?\n", "Z X X?", Unsupported, Unsupported),
        (&extra, "Z X X?", Limit, Limit),
        (&many, "Z X X?", Limit, Limit),
        (&malformed, "Z X X?", Unsupported, Limit),
        (&bad_marker, "Z X X?", Unsupported, Unsupported),
        ("!", &many, Unsupported, Limit),
    ] {
        let axes = axes(l, r);
        let plan = Plan {
            left: axes[0],
            right: axes[1],
            relation: &[],
            closed: true,
        };
        assert_eq!(plan.pin(), Err(direct));
        assert_eq!(
            relation::derive(axes, scopes()),
            Err(relation::Error::Plan(inferred))
        );
    }
    let full = format!("{}A A?", " ".repeat(4092));
    assert!(relation::derive(axes(&full, "Z X X?"), scopes()).is_ok());
    let long_owner = "a".repeat(1025);
    for (owner, error) in [
        (long_owner.as_str(), Limit),
        (" ", Unsupported),
        ("é", Unsupported),
    ] {
        let mut pair = axes("A A?", "Z X X?");
        pair[1].owner = owner;
        assert_eq!(
            relation::derive(pair, scopes()),
            Err(relation::Error::Plan(error))
        );
    }
}
