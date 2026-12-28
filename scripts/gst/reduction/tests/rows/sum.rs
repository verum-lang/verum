//! Check the complete logical dispatch on each side of the finite sum.
use super::{
    embedded,
    fixture::{owners, pair, reject_native, wide_inputs},
    invert_row, lean,
};
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::{List, Maybe};
use verum_gst_reduction::{Case, Error, Manifest, RowComposition, Verdict};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::{DataConstructor, DataField, Level, Term as T},
};
use verum_source_proof::sha256;

// All three compact lambda bodies in order, including the nominal
// local owner types. Reconstructed offline from the reviewed segment
// tables. The enclosing sum name also binds the runtime worker pair.
const ARMS: [&str; 3] = [
    "54121eb1eadda7841f6ea14dec15665662d14c3c82f78a8010e1f06c9f495622",
    "8ef4aee05867600051a73613e187255c76a9e977e37cf7d01e9c0f8572830f3a",
    "e128402f304417ae88e712c567970e2edbe79502dc7149caad59dff7ea489e84",
];

fn goal(case: usize, manifest: &Manifest, arms: &[T]) -> T {
    assert_eq!(arms.len(), 3);
    assert_eq!(sha256(&serde_json::to_vec(arms).unwrap()), ARMS[case]);
    let hash = sha256(&serde_json::to_vec(manifest).unwrap());
    let mut fields = List::new();
    for (ordinal, arm) in arms.iter().enumerate() {
        let T::Let { value: owner, .. } = arm else {
            panic!("missing owner binding")
        };
        let T::Data {
            constructors, name, ..
        } = owner.as_ref()
        else {
            panic!("missing nominal type")
        };
        assert_eq!(
            constructors.len(),
            [96, 96, if case == 2 { 65 } else { 64 }][ordinal]
        );
        assert!(name.contains(manifest.segments[ordinal].source_sha256.as_str()));
        fields.push(DataConstructor {
            fields: [DataField::Value(owner.clone())].into(),
            indices: Default::default(),
        });
    }
    let union = T::Data {
        name: format!("gst-owner-sum/1:{hash}"),
        level: Level::Concrete(0),
        indices: Default::default(),
        constructors: fields.into_iter().collect(),
    };
    let row = T::lam(
        union.clone(),
        T::Induct {
            scrutinee: Box::new(T::var(0)),
            motive: Box::new(T::lam(union.clone(), T::universe(0))),
            cases: arms.iter().cloned().collect(),
        },
    );
    let body = if case == 0 {
        T::pi(union, T::app(T::var(1), T::var(0)))
    } else {
        let T::Let { value: owner, .. } = &arms[1] else {
            unreachable!()
        };
        let point = T::Construct {
            data: Box::new(union),
            constructor: 1,
            args: [T::Construct {
                data: owner.clone(),
                constructor: 21,
                args: Default::default(),
            }]
            .into(),
        };
        let void = T::Data {
            name: "Void".into(),
            level: Level::Concrete(0),
            indices: Default::default(),
            constructors: Default::default(),
        };
        T::pi(T::app(T::var(0), point), void)
    };
    T::Let {
        value: Box::new(row),
        body: Box::new(body),
    }
}

fn assert_sum(c: &RowComposition, case: usize, manifest: &Manifest) {
    let finite = c.composition();
    assert_eq!(finite.checked().manifest(), manifest);
    assert_eq!(finite.native().outcome, ReplayOutcome::Accepted);
    assert_eq!(c.native().outcome, ReplayOutcome::Accepted);
    assert!(c.native().worker.as_ref().unwrap().installed.is_some());
    assert_eq!(
        finite.checked().verdict(),
        &if case == 0 {
            Verdict::Valid
        } else {
            Verdict::Invalid {
                ordinal: 1,
                local: 21,
                id: Some(117),
            }
        }
    );
    let j = c.judgment();
    let (domain, arg) = embedded(j);
    assert_eq!(domain, &finite.judgment().statement);
    assert_eq!(arg, &finite.judgment().certificate.term);
    let T::Let { value, .. } = &j.statement else {
        panic!("missing global rows")
    };
    let T::Lam(_, dispatch) = value.as_ref() else {
        panic!("missing lambda")
    };
    let T::Induct { cases, .. } = dispatch.as_ref() else {
        panic!("missing elimination")
    };
    assert_eq!(j.profile, admission::PROFILE);
    assert_eq!(j.statement, j.certificate.claimed_type);
    assert_eq!(j.statement, goal(case, manifest, cases));
}

fn change_claim(j: &Judgment, positive: bool) -> Judgment {
    let mut k = j.clone();
    let T::Let { value, body } = &mut k.statement else {
        panic!("missing global rows")
    };
    if positive {
        let T::Lam(_, d) = value.as_mut() else {
            panic!("missing lambda")
        };
        let T::Induct { cases, .. } = d.as_mut() else {
            panic!("missing elimination")
        };
        for arm in cases {
            let T::Let { body, .. } = arm else {
                panic!("missing binding")
            };
            let T::Lam(_, row) = body.as_mut() else {
                panic!("missing local row")
            };
            invert_row(row);
        }
    } else {
        let T::Pi(input, _) = body.as_mut() else {
            panic!("missing negation")
        };
        let T::App(_, point) = input.as_mut() else {
            panic!("missing point")
        };
        let T::Construct { args, .. } = point.as_mut() else {
            panic!("missing owner")
        };
        let [T::Construct { constructor, .. }] = args.as_mut_slice() else {
            panic!("missing local owner")
        };
        assert_eq!(*constructor, 21);
        *constructor = 20;
    }
    k.certificate.claimed_type = k.statement.clone();
    k
}

fn swap(j: &Judgment) -> Judgment {
    let mut k = j.clone();
    let mut cursor = &mut k.certificate.term;
    for _ in 0..3 {
        let T::App(f, _) = cursor else {
            panic!("missing application")
        };
        let T::Lam(_, t) = f.as_mut() else {
            panic!("missing premise")
        };
        cursor = t;
    }
    let T::Let { body, .. } = cursor else {
        panic!("missing row binding")
    };
    let T::Lam(_, ind) = body.as_mut() else {
        panic!("missing induction")
    };
    let T::Induct { cases, .. } = ind.as_mut() else {
        panic!("missing arms")
    };
    cases.swap(0, 1);
    k
}

fn three(lean: Maybe<&Path>) {
    let pair = pair();
    for (case, input) in wide_inputs().into_iter().enumerate() {
        let input = Case::parse(&input).unwrap();
        let plan = input.plan().unwrap();
        let review = plan.review(&pair).unwrap();
        let checked = plan
            .compose_rows(&pair, review.manifest(), usize::MAX)
            .unwrap();
        assert_sum(&checked, case, review.manifest());
        let j = checked.judgment();
        let bytes = serde_json::to_vec(j).unwrap();
        assert!(bytes.len() <= admission::MAX_BYTES);
        let label = ["all", "missing", "extra"][case];
        eprintln!(
            "logical sum {label}, {} bytes, {}",
            bytes.len(),
            sha256(&bytes)
        );
        let mut changes = List::new();
        if case == 0 {
            changes.push(("mismatch", change_claim(j, true)));
            changes.push(("swap", swap(j)));
        } else {
            changes.push(("previous", change_claim(j, false)));
        }
        for (id, k) in &changes {
            let bytes = serde_json::to_vec(k).unwrap();
            eprintln!(
                "logical sum {label}/{id}, {} bytes, {}",
                bytes.len(),
                sha256(&bytes)
            );
            reject_native(k, "type_mismatch");
        }
        if let Some(path) = lean {
            lean::replay_controls(
                path,
                label,
                j,
                changes
                    .iter()
                    .map(|(id, k)| (*id, &k.certificate.term, &k.statement)),
            );
        }
    }
}

#[test]
fn logical_sums_use_the_unchanged_boolean_compositions() {
    three(None);
}

#[test]
#[ignore = "requires VERUM_LEAN_REPLAY and both externally pinned workers"]
fn independent_logical_sum_replay() {
    let checker = PathBuf::from(env::var_os("VERUM_LEAN_REPLAY").unwrap());
    three(Some(&checker));
}

#[test]
fn incomplete_or_changed_tail_cannot_issue_a_refutation() {
    let pair = pair();
    let [_, _, extra] = wide_inputs();
    let case = Case::parse(&extra).unwrap();
    let plan = case.plan().unwrap();
    let review = plan.review(&pair).unwrap();
    // A genuine counterexample in block one cannot bypass checking block two.
    let mut forged = review.manifest().clone();
    assert_eq!(forged.segments[1].counterexample, Some(21));
    forged.segments[2].counterexample = None;
    assert_eq!(
        plan.compose_rows(&pair, &forged, usize::MAX).unwrap_err(),
        Error::EvidenceMismatch
    );
    forged.segments.pop();
    assert_eq!(
        plan.compose_rows(&pair, &forged, usize::MAX).unwrap_err(),
        Error::EvidenceMismatch
    );
    let checked = plan
        .compose_rows(&pair, review.manifest(), admission::MAX_BYTES)
        .unwrap();
    let n = serde_json::to_vec(checked.judgment()).unwrap().len();
    for limit in [1, n - 1] {
        assert_eq!(
            plan.compose_rows(&pair, review.manifest(), limit)
                .unwrap_err(),
            Error::Exhausted("row_composition_bytes".into())
        );
    }
}

#[test]
fn the_kernel_ceiling_also_applies_after_boolean_admission() {
    // The compact Boolean sum fits here. Even with an unlimited caller
    // budget, the additional logical judgment would exceed 1 MiB.
    let pair = pair();
    let event = owners(768);
    let plan = event.plan().unwrap();
    let review = plan.review(&pair).unwrap();
    assert_eq!(review.verdict(), &Verdict::Valid);
    assert_eq!(
        plan.compose_rows(&pair, review.manifest(), usize::MAX)
            .unwrap_err(),
        Error::Exhausted("row_composition_bytes".into())
    );
}
