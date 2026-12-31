use super::renew_source;
use verum_common::{List, Text};
use verum_source_proof::{
    guard_intent::plan::{
        coverage::{
            Approved,
            Client::{self, *},
            violation::{Failure, State},
        },
        difference::{
            affine::conditional::{
                Scope::All,
                Split,
                violation::{
                    Refusal,
                    wire::{self, Packet, line},
                },
            },
            symbolic::Arm::{Else, Then},
        },
        file::{
            FilePlan,
            Scope::{Only, WholeFile},
        },
    },
    sha256,
};

const NAMES: [(&str, Client); 5] = [
    ("acquire_next_fence", Symbolic),
    ("acquire_deadline", Affine),
    ("authorize_write_guard", Guard),
    ("renew_deadline", ConditionalAll),
    ("release_keeps_fence", Symbolic),
];

fn full_pin(src: &str) -> Text {
    let file = FilePlan::prepare(src, WholeFile).unwrap();
    sha256(line(&file).unwrap().as_slice()).into()
}

// A distinct presentation through the one-declaration violation-replay
// contract. Never ask the packet what file, declaration or goal to check.
fn single(src: &str) -> List<u8> {
    let file = FilePlan::prepare(src, Only(&["renew_deadline"])).unwrap();
    let s = file.selections().next().unwrap();
    let pin = sha256(line(s.plan()).unwrap().as_slice());
    Split::from_selection(s, All)
        .unwrap()
        .violation(1, Then)
        .unwrap()
        .statement(&pin)
        .unwrap()
        .into_bytes()
}

fn packet(pin: &str, result: &str) -> List<u8> {
    line(&Packet {
        goal_sha256: pin.into(),
        inputs: List::from(&[1, 7, 1, 10, 7, 1, 10, 2][..]),
        result: result.into(),
    })
    .unwrap()
}

#[test]
fn one_real_terminal_vc_and_twelve_unchecked_including_its_sibling() {
    let src = renew_source(false, true);
    let whole = full_pin(&src);
    let f = Approved::whole(&src, &whole).unwrap();
    let inventory = f.prepare(&NAMES).unwrap();
    let expected = single(&src);
    let pin = sha256(&expected);
    let pending = inventory.violation(5, 1, Then).unwrap();
    assert_eq!(pending.goal(), expected.as_slice());
    let bound = pending.bind(&expected, &pin).unwrap();
    let raw = packet(&pin, "12");
    let receipt = bound.replay(&raw).unwrap();
    let leaf = receipt.counterexample();
    assert_eq!(leaf.witness_sha256(), sha256(&raw));
    assert_eq!(leaf.witness().result, 12);
    let g = leaf.witness().goal;
    assert_eq!(g.source.sha256, sha256(src.as_bytes()));
    assert_eq!(g.domain_id, inventory.targets().nth(5).unwrap().domain_id);
    assert_eq!(
        (g.ordinal, g.selector.slot, g.selector.component),
        (1, 1, 0)
    );
    let rows = receipt.components();
    assert_eq!(rows.len(), 13);
    for (i, c) in rows.iter().enumerate() {
        assert_eq!(c.file_ordinal, i);
        let target = inventory.targets().nth(c.stream).unwrap();
        assert_eq!(target.selectors[c.local_ordinal], c.selector);
        if i == 10 {
            assert_eq!((c.stream, c.local_ordinal, c.selector), (5, 1, g.selector));
            assert_eq!(c.state, State::Counterexample);
        } else {
            assert_eq!(c.state, State::Unchecked);
        }
    }
    let json = serde_json::to_value(&receipt).unwrap();
    assert_eq!(json["file_plan_sha256"], whole.as_str());
    assert_eq!(json["counterexample"]["goal_sha256"], pin);
    assert_eq!(json["counterexample"]["checked"]["result"], "12");
    // Neither a valid receipt, a wrong answer nor a prior success is evidence.
    assert!(bound.replay(&line(leaf).unwrap()).is_err());
    assert!(matches!(
        bound.replay(&packet(&pin, "10")),
        Err(Failure::Wire(wire::Failure::Check(Refusal::WrongResult)))
    ));
}

#[test]
fn exact_selector_domain_span_and_source_bytes_before_replay() {
    let src = renew_source(false, true);
    let whole = full_pin(&src);
    let f = Approved::whole(&src, &whole).unwrap();
    let inventory = f.prepare(&NAMES).unwrap();
    let original = single(&src);
    let pin = sha256(&original);
    let selected = || inventory.violation(5, 1, Then).unwrap();
    assert!(matches!(
        inventory.violation(2, 1, Then),
        Err(Failure::WrongClient)
    ));
    assert!(matches!(
        inventory.violation(usize::MAX, 1, Then),
        Err(Failure::MissingStream)
    ));
    assert!(matches!(
        selected().bind(&original, "bad"),
        Err(Failure::Wire(wire::Failure::GoalSha256))
    ));
    assert!(matches!(
        inventory
            .violation(5, 0, Else)
            .unwrap()
            .bind(&original, &pin),
        Err(Failure::Wire(wire::Failure::GoalMismatch))
    ));
    let raw = std::str::from_utf8(&original).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&original).unwrap();
    let start = value["goal"]["component_span"]["start"].as_u64().unwrap();
    let span = |n| format!("\"component_span\":{{\"start\":{n},");
    let forged = raw.replace(&span(start), &span(start + 1));
    assert_ne!(forged, raw);
    assert!(matches!(
        selected().bind(forged.as_bytes(), &sha256(forged.as_bytes())),
        Err(Failure::Wire(wire::Failure::GoalMismatch))
    ));
    let other = src.replace("cur_fence < 1000000000", "cur_fence < 1000000001");
    for edited in [renew_source(true, true), renew_source(false, false), other] {
        assert!(Approved::whole(&edited, &whole).is_err());
        let fresh = Approved::whole(&edited, &full_pin(&edited)).unwrap();
        let changed = fresh.prepare(&NAMES).unwrap();
        let new = || changed.violation(5, 1, Then).unwrap();
        assert!(matches!(
            new().bind(&original, &pin),
            Err(Failure::Wire(wire::Failure::GoalMismatch))
        ));
        let bytes = single(&edited);
        let binding = new().bind(&bytes, &sha256(&bytes)).unwrap();
        assert!(matches!(
            binding.replay(&packet(&pin, "12")),
            Err(Failure::Wire(wire::Failure::TargetMismatch))
        ));
    }
}

#[test]
fn refreshing_both_pins_cannot_override_a_real_domain_exclusion() {
    let src = renew_source(true, true);
    let file = Approved::whole(&src, &full_pin(&src)).unwrap();
    let inventory = file.prepare(&NAMES).unwrap();
    let goal = single(&src);
    let pin = sha256(&goal);
    let bound = inventory
        .violation(5, 1, Then)
        .unwrap()
        .bind(&goal, &pin)
        .unwrap();
    assert!(matches!(
        bound.replay(&packet(&pin, "12")),
        Err(Failure::Wire(wire::Failure::Check(Refusal::OutsideDomain(
            0
        ))))
    ));
}

// Unlike the Point tests, each receiver selects the original All goal.
// At equality the strict body chooses Else and the inclusive body Then,
// unless the input is excluded before branch evaluation. Neither WrongArm
// nor a valid result satisfying the postcondition is proof of validity.
#[test]
fn same_expiry_row_in_four_separately_approved_all_domains() {
    use wire::Failure::{Check, TargetMismatch};
    let variants = [(false, false), (false, true), (true, false), (true, true)];
    let goals = variants.map(|(narrow, inclusive)| single(&renew_source(narrow, inclusive)));
    let pins = goals.each_ref().map(|g| sha256(g));
    for (index, (narrow, inclusive)) in variants.into_iter().enumerate() {
        let src = renew_source(narrow, inclusive);
        let owner = Approved::whole(&src, &full_pin(&src)).unwrap();
        let review = owner.prepare(&NAMES).unwrap();
        let bind = || review.violation(5, 1, Then).unwrap();
        let expected = &goals[index];
        let pin = &pins[index];
        let checked = bind().bind(expected, pin).unwrap();
        let check = |bytes: &[u8]| {
            checked
                .replay(bytes)
                .map(|r| r.counterexample().witness().result)
        };
        let refusal = |reason| Err(Failure::Wire(Check(reason)));
        let edge = check(&packet(pin, "12"));
        let old = check(&packet(pin, "10"));
        match (narrow, inclusive) {
            (false, false) => {
                assert_eq!(edge, refusal(Refusal::WrongArm(Else)));
                assert_eq!(old, refusal(Refusal::WrongArm(Else)));
            }
            (false, true) => {
                assert_eq!(edge, Ok(12));
                assert_eq!(old, refusal(Refusal::WrongResult));
            }
            (true, _) => {
                assert_eq!(edge, refusal(Refusal::OutsideDomain(0)));
                assert_eq!(old, refusal(Refusal::OutsideDomain(0)));
            }
        }
        // The tightened domain is nonempty. Then is live just below the
        // edge, yet the second implication is true there in all four files.
        let live = line(&Packet {
            goal_sha256: pin.as_str().into(),
            inputs: List::from(&[1, 7, 1, 10, 7, 1, 9, 2][..]),
            result: "11".into(),
        })
        .unwrap();
        assert_eq!(check(&live), refusal(Refusal::NotViolated));

        // All 12 directed cross-pairs must fail before a claim about the
        // row, even if the mathematical result would be unchanged.
        for (j, other) in pins.iter().enumerate() {
            if j == index {
                continue;
            }
            assert!(matches!(
                bind().bind(&goals[j], other),
                Err(Failure::Wire(wire::Failure::GoalMismatch))
            ));
            assert_eq!(
                check(&packet(other, "12")),
                Err(Failure::Wire(TargetMismatch))
            );
        }
    }
}

// The CLI maps an explicit absent witness to missing_witness after binding.
// At the library boundary no marker can mint a terminal record, and empty
// bytes, incomplete coordinates and a valid tuple outside the domain differ.
#[test]
fn absent_or_short_evidence_cannot_obscure_a_failed_approval() {
    let src = renew_source(true, true);
    let owner = Approved::whole(&src, &full_pin(&src)).unwrap();
    let review = owner.prepare(&NAMES).unwrap();
    let goal = single(&src);
    let pin = sha256(&goal);
    let attempt = |expected: &str, bytes: &[u8]| {
        let bound = review.violation(5, 1, Then)?.bind(&goal, expected)?;
        bound.replay(bytes).map(|_| ())
    };
    let short = line(&Packet {
        goal_sha256: pin.as_str().into(),
        inputs: List::from(&[1, 7, 1, 10, 7, 1, 10][..]),
        result: "12".into(),
    })
    .unwrap();
    let other_pin = sha256(&single(&renew_source(false, true)));
    for bytes in [&[][..], short.as_slice()] {
        assert_eq!(
            attempt(&other_pin, bytes),
            Err(Failure::Wire(wire::Failure::GoalSha256))
        );
    }
    assert_eq!(
        attempt(&pin, &[]),
        Err(Failure::Wire(wire::Failure::Truncated))
    );
    assert_eq!(
        attempt(&pin, &short),
        Err(Failure::Wire(wire::Failure::Check(Refusal::Arity)))
    );
    assert_eq!(
        attempt(&pin, &packet(&pin, "12")),
        Err(Failure::Wire(wire::Failure::Check(Refusal::OutsideDomain(
            0
        ))))
    );
}
