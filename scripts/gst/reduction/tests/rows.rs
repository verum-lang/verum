//! Transport actual segment proofs to logical rows, including each
//! independent negative instance. Replay the changed claims on the same terms.
#![cfg(unix)]
#[path = "support/export.rs"]
mod export;
#[path = "support/fixture.rs"]
mod fixture;
#[path = "support/lean.rs"]
mod lean;
#[path = "rows/sum.rs"]
mod sum;

use fixture::{pair, reject_native, wide_inputs};
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::{List, Maybe};
use verum_gst_reduction::{Candidate, Case, Error, Event, RowEvidence, Verdict};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{finite, sha256};

// Independent targets built from the selector tables of the reviewed
// sums, before applying either source rule. Cases are all, missing, extra.
// All three have field="entry.name", observation=["v"], decision=null.
// The field stays present in the consequent even when the decision is absent.
const ROWS: [[&str; 3]; 3] = [
    [
        "2bb464ecffd0d098a9b7289dc4f98ba5f5e99d273652c82f16c637347abbd06f",
        "e9ee689bfcc35d76f3075745a6d93e943e40d40df1b4801618e40e9dce5f39b3",
        "1b90bbfa98205a63da5586636ebd24c56d51aefcf0b32b136de8196295a68c9d",
    ],
    [
        "bb40e5278b2564927bfdf5989c17b62a6ec21991cb1f037b2cac6c02ab2581ed",
        "d9fa2f0315ef379f5b695172c602d902b9a59b5b00315b5147dac0ca38ca27d4",
        "1cd096671b60a06943a0b773ff096990cc9abc0f568b41baf19ed2cd1a46cb08",
    ],
    [
        "aec376291b7bd1ddc577be6cf472068bc63dfd9aa7ed3d130b766a60c756c1ed",
        "213bbcf1d2cc503afb99237e7704a19564e1daec7cf47317d0171553b43bfce5",
        "4cc76ba78dd913648a274ec98c540b3f25574e1adfe4b6136934409bf0434867",
    ],
];

fn embedded(j: &Judgment) -> (&Term, &Term) {
    let mut cursor = &j.certificate.term;
    for i in 0..3 {
        let Term::App(function, arg) = cursor else {
            panic!("missing premise {i}")
        };
        let Term::Lam(domain, body) = function.as_ref() else {
            panic!("untyped premise {i}")
        };
        if i == 2 {
            return (domain, arg);
        }
        cursor = body;
    }
    unreachable!()
}

fn invert_comparison(claim: &Term, negative: bool) -> Term {
    let mut changed = claim.clone();
    let Term::Pi(input, output) = &mut changed else {
        panic!("expected product")
    };
    let row = if negative {
        let Term::Data { constructors, .. } = output.as_ref() else {
            panic!("missing Void")
        };
        assert!(constructors.is_empty());
        let Term::App(f, _) = input.as_mut() else {
            panic!("missing row application")
        };
        let Term::Lam(_, body) = f.as_mut() else {
            panic!("missing row template")
        };
        body.as_mut()
    } else {
        output.as_mut()
    };
    invert_row(row);
    changed
}

fn invert_row(mut row: &mut Term) {
    for _ in 0..5 {
        let Term::Let { body, .. } = row else {
            panic!("missing table")
        };
        row = body;
    }
    let Term::Sigma(exact, allowed) = row else {
        panic!("missing exactness")
    };
    // Independently check the inactive implication. Its antecedent alone
    // cannot distinguish the field event from an unrestricted decision.
    let holds = |a, b| {
        let tag = |constructor| Term::Construct {
            data: Box::new(finite::boolean()),
            constructor,
            args: Default::default(),
        };
        Term::id_ty(finite::boolean(), tag(a), tag(b))
    };
    let Term::Pi(decision, policy) = allowed.as_ref() else {
        panic!("missing decision guard")
    };
    let Term::Sigma(observed, policy) = policy.as_ref() else {
        panic!("missing observation guard")
    };
    let Term::Sigma(field, _) = policy.as_ref() else {
        panic!("missing field guard")
    };
    assert_eq!(decision.as_ref(), &holds(0, 1));
    assert_eq!(observed.as_ref(), &holds(1, 1));
    assert_eq!(field.as_ref(), &holds(1, 0));
    let Term::Sigma(forward, backward) = exact.as_mut() else {
        panic!("missing iff")
    };
    let (Term::Pi(_, from), Term::Pi(to, _)) = (forward.as_mut(), backward.as_mut()) else {
        panic!("missing implications")
    };
    // Turn successful matching into failed matching in BOTH directions.
    for target in [from, to] {
        let Term::Sigma(_, compatible) = target.as_mut() else {
            panic!("missing presence")
        };
        let Term::Pi(_, matches) = compatible.as_mut() else {
            panic!("missing observer")
        };
        let Term::Id { ty, lhs, rhs } = matches.as_mut() else {
            panic!("missing equality")
        };
        assert_eq!(ty.as_ref(), &finite::boolean());
        assert_eq!(lhs.as_ref(), &Term::var(4));
        let Term::Construct { constructor, .. } = rhs.as_mut() else {
            panic!("missing truth")
        };
        assert_eq!(*constructor, 1);
        *constructor = 0;
    }
}

fn previous(claim: &Term, local: usize) -> Term {
    let mut changed = claim.clone();
    let Term::Pi(input, _) = &mut changed else {
        panic!("expected refutation")
    };
    let Term::App(_, arg) = input.as_mut() else {
        panic!("missing argument")
    };
    let Term::Construct { constructor, .. } = arg.as_mut() else {
        panic!("missing owner")
    };
    assert_eq!(*constructor, local);
    *constructor = local.checked_sub(1).unwrap();
    changed
}

fn check_binding(e: &RowEvidence<'_>) {
    assert_eq!(e.judgment.profile, admission::PROFILE);
    assert_eq!(e.judgment.statement, e.judgment.certificate.claimed_type);
    assert_eq!(e.native.outcome, ReplayOutcome::Accepted);
    assert!(e.native.worker.as_ref().unwrap().installed.is_some());
    assert_eq!(
        sha256(&serde_json::to_vec(e.finite).unwrap()),
        e.segment.judgment_sha256.as_str()
    );
    let (domain, proof) = embedded(&e.judgment);
    assert_eq!(domain, &e.finite.statement);
    assert_eq!(proof, &e.finite.certificate.term);
}

fn nine(lean: Maybe<&Path>) {
    let pair = pair();
    let mut export = if lean.is_none() {
        export::Export::open()
    } else {
        None
    };
    for (case, bytes) in wide_inputs().into_iter().enumerate() {
        let input = Case::parse(&bytes).unwrap();
        let plan = input.plan().unwrap();
        let original = plan.review(&pair).unwrap();
        let mut count = 0;
        let checked = plan
            .replay_rows(&pair, original.manifest(), admission::MAX_BYTES, |e| {
                let segment = e.segment;
                let local = match (case, count) {
                    (1 | 2, 1) => Some(21),
                    (2, 2) => Some(64),
                    _ => None,
                };
                assert_eq!(segment.bounds.ordinal, count);
                assert_eq!(segment.bounds.slots.start, 96 * count);
                assert_eq!(segment.counterexample, local);
                assert_eq!(segment, &original.manifest().segments[count]);
                check_binding(e);
                let j = &e.judgment;
                assert_eq!(
                    sha256(&serde_json::to_vec(&j.statement).unwrap()),
                    ROWS[case][count]
                );
                let mut changes = List::new();
                changes.push(("mismatch", invert_comparison(&j.statement, local.is_some())));
                if let Some(index) = local {
                    changes.push(("index", previous(&j.statement, index)));
                }
                let mut controls = List::new();
                for &(name, ref claim) in &changes {
                    let mut substitution = j.clone();
                    substitution.statement = claim.clone();
                    substitution.certificate.claimed_type = claim.clone();
                    let native = reject_native(&substitution, "type_mismatch");
                    if export.is_some() {
                        controls.push(export::Control {
                            mutation: name,
                            judgment: substitution,
                            native,
                        });
                    }
                }
                let label = format!("{}-{count}", ["all", "missing", "extra"][case]);
                if let Some(out) = &mut export {
                    out.add(&label, &bytes, original.manifest(), e, controls.as_slice());
                }
                if let Some(path) = lean {
                    lean::replay(path, &label, j, changes.as_slice());
                }
                count += 1;
                Ok(())
            })
            .unwrap();
        assert_eq!(count, 3);
        assert_eq!(checked.verdict(), original.verdict());
        assert_eq!(checked.manifest(), original.manifest());
    }
    if let Some(out) = export {
        out.finish();
    }
}

#[test]
fn universal_rows_and_local_denials_follow_the_actual_finite_terms() {
    nine(None);
}

#[test]
#[ignore = "requires VERUM_LEAN_REPLAY and both externally pinned workers"]
fn independent_row_replay() {
    let checker = PathBuf::from(env::var_os("VERUM_LEAN_REPLAY").unwrap());
    nine(Some(&checker));
}

#[test]
fn changed_witness_and_short_budget_cannot_issue_rows() {
    let pair = pair();
    let [all, _, _] = wide_inputs();
    let case = Case::parse(&all).unwrap();
    let plan = case.plan().unwrap();
    let review = plan.review(&pair).unwrap();
    let manifest = review.manifest();
    let mut size = 0;
    plan.replay_rows(&pair, manifest, admission::MAX_BYTES, |e| {
        if e.segment.bounds.ordinal == 0 {
            size = serde_json::to_vec(&e.judgment).unwrap().len();
        }
        Ok(())
    })
    .unwrap();
    assert!((1..=admission::MAX_BYTES).contains(&size));
    let mut forged = manifest.clone();
    forged.segments[0].counterexample = Some(0);
    for (input, budget, failure) in [
        (&forged, usize::MAX, Error::EvidenceMismatch),
        (manifest, size - 1, Error::Exhausted("row_bytes".into())),
    ] {
        let err = plan
            .replay_rows(&pair, input, budget, |_| panic!("premature row"))
            .unwrap_err();
        assert_eq!(err, failure);
    }
}

#[test]
fn empty_unobserved_and_projected_rows_retain_their_guards() {
    let pair = pair();
    let verify = |event: &Event, expected: Verdict| {
        let plan = event.plan().unwrap();
        let review = plan.review(&pair).unwrap();
        let mut count = 0;
        let replay = plan
            .replay_rows(&pair, review.manifest(), admission::MAX_BYTES, |e| {
                check_binding(e);
                count += 1;
                Ok(())
            })
            .unwrap();
        assert_eq!(count, 1);
        assert_eq!(replay.verdict(), &expected);
        let sum = plan
            .compose_rows(&pair, review.manifest(), admission::MAX_BYTES)
            .unwrap();
        assert_eq!(sum.native().outcome, ReplayOutcome::Accepted);
        assert_eq!(sum.composition().checked().verdict(), &expected);
    };
    let mut event = Event {
        field_only: false,
        positions: List::new(),
        candidates: List::new(),
        retained: List::new(),
        observation: Some(List::new()),
        decision: None,
    };
    verify(&event, Verdict::Valid);
    event.decision = Some(List::new());
    verify(
        &event,
        Verdict::Invalid {
            ordinal: 0,
            local: 0,
            id: None,
        },
    );
    event.candidates = [(10, 2), (35, 9)]
        .into_iter()
        .map(|(id, last)| Candidate {
            id,
            output: [1, last].into_iter().collect(),
        })
        .collect();
    event.observation = None;
    event.decision = None;
    event.positions.push(0);
    event.retained = [10, 35].into_iter().collect();
    verify(&event, Verdict::Valid);
    event.observation = Some([1].into_iter().collect());
    event.decision = Some([1, 2].into_iter().collect());
    verify(
        &event,
        Verdict::Invalid {
            ordinal: 0,
            local: 1,
            id: Some(35),
        },
    );
    event.candidates[1].output[1] = 2;
    verify(&event, Verdict::Valid);
    event.field_only = true;
    verify(
        &event,
        Verdict::Invalid {
            ordinal: 0,
            local: 0,
            id: Some(10),
        },
    );
}
