//! Independent transfer of six universal certificates, three concrete
//! refutations, three sums and compact sums over 768 and 1024 deciding owners.
//! Lean checks the closed terms. The codec and correspondence between
//! segment tables and GST's lists remain outside these judgments.
#![cfg(unix)]

#[path = "support/fixture.rs"]
mod fixture;
#[path = "support/lean.rs"]
mod lean;
#[path = "support/mixed.rs"]
mod mixed;
use lean::replay;
use serde::Serialize;
use std::{
    env,
    ops::Range,
    path::{Path, PathBuf},
};
use verum_common::{List, Maybe, Text};
use verum_gst_reduction::{Bounds, Case, Evidence, Manifest, Pair, Plan, SCHEMA, Verdict};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::{DataField, Level, Term},
};
use verum_source_proof::{elaborator_identity, finite, sha256};

struct EventPin {
    label: &'static str,
    input: &'static str,
    event: &'static str,
    segments: [Goal; 3],
}

struct Goal {
    slots: Range<usize>,
    candidates: Range<usize>,
    retained: Range<usize>,
    refuted_id: Maybe<usize>,
    source: &'static str,
    statement: &'static str,
    judgment: &'static str,
}

// Fixed review vectors for the three README inputs. In this fixture the
// sorted union is contiguous from zero, so the slot ordinal equals the ID.
// The independent verifier binaries are pinned separately at invocation.
const CASES: [EventPin; 3] = [
    EventPin {
        label: "all",
        input: "398e9121683273ddb6d26694bff0b43be3259c196d6e05c753797e83fdf7f89a",
        event: "ca47642e32e3936f91d168bba1e6af4a1dcfa4c190da3f23b08491ebee647d7f",
        segments: [
            Goal {
                slots: 0..96,
                candidates: 0..96,
                retained: 0..96,
                refuted_id: None,
                source: "17eff1e2fc4b57db7b61e7e8c5ec501e30170ada531e06c4ee8233e90bb1ee81",
                statement: "234bbd3688863366d39117e2f24adff5512622cbc001aa7df443858ef6685ba6",
                judgment: "bf9debbf7f197867842e275dbc78c4635ffa4f9776e1affeffd6319be26617a1",
            },
            Goal {
                slots: 96..192,
                candidates: 96..192,
                retained: 96..192,
                refuted_id: None,
                source: "19428b0674475fa0b764b0b8b267147515e80be77a1fd5931271f3b589cbd148",
                statement: "f52f8ffbf3d8a375538eb5273716ea79ba9ad253d3686aabb42431b2d681326a",
                judgment: "cda6563b3435a31ae3133250213103030ab3a3597d0e1981688518cfe47ccd4b",
            },
            Goal {
                slots: 192..256,
                candidates: 192..256,
                retained: 192..256,
                refuted_id: None,
                source: "a41e8240f8e0c68a74ab1c3d9f7e09eecb3b80c8b974326fad2bfbbc26252d19",
                statement: "e91f308b0922d4882c64be9eaa7bd83d637865841cae78d285e2e87a77b6a2d9",
                judgment: "f71109ef72e1eb967368cac485c540c307d5ec9173a78d4d616a7ef8bf8c6879",
            },
        ],
    },
    EventPin {
        label: "missing",
        input: "b5991767034711a42ea71df21e169e9772465b29e4a4b291dc8b7b67ea30d6ac",
        event: "798a780d9fec80b42f4e6ff19b23b7e866a9d8b86ca432e943682345289b879d",
        segments: [
            Goal {
                slots: 0..96,
                candidates: 0..96,
                retained: 0..96,
                refuted_id: None,
                source: "d0193d54337065e6f564838d8bc4d580e0e9b72b9af8a9cbcfa2a579ffee4d5d",
                statement: "cb9ae4bb98b114abfa4c4a1787eb0fa98ee963c23bcd1b7634ff15ba6b3db75d",
                judgment: "1ebc73f26c4a33ad7a59863c690e205521bd457633ddb59162465d6100da93d9",
            },
            Goal {
                slots: 96..192,
                candidates: 96..192,
                retained: 96..191,
                refuted_id: Some(117),
                source: "e9353986bdeb8ba89672109661e86585d39812c9f95aa9c121bea5d08ffda8d9",
                statement: "dcaaa78a81e9ed3be30056230adef2d5d91a7b99935fee44573e90b77d47c910",
                judgment: "48eac11c5d751a276fa0d3c13ef433949cc220733093bb3c6ff3c8fa8faffb70",
            },
            Goal {
                slots: 192..256,
                candidates: 192..256,
                retained: 191..255,
                refuted_id: None,
                source: "243238dd43267cf4ea93d74a14829f1eed675a98f57148429cf62852ade224b7",
                statement: "2a924c8c56d5fb604a5c370b21fd757add7c3afb9877bc2b689778dcaae6c444",
                judgment: "ef673a0fa6a1e3fe5160c1fd3300e600e7d9353b6c4fe3494fff5664042cb7eb",
            },
        ],
    },
    EventPin {
        label: "extra",
        input: "acd12f28eeb2d33877ee5b7a331c7b5bc0a5142fa6642f7e074403ca52566927",
        event: "5a22fe8082e4e5065589e59c4712d278179ea0d499f2264196545881f151cc2f",
        segments: [
            Goal {
                slots: 0..96,
                candidates: 0..96,
                retained: 0..96,
                refuted_id: None,
                source: "cd2b3c6fcb7e6cb99cd61f2de50802dcfd1191f1e6a7b6d455ffc7d505172f6f",
                statement: "f91e41a48819afeb83eb7a5e3b1106255c5dcbb109f5849066ae1338e2b1eb0f",
                judgment: "ae7fc536adeb2f1cd66de9849881ebe2a56fb782fb6fa1770fc3c2304f1eb1b4",
            },
            Goal {
                slots: 96..192,
                candidates: 96..192,
                retained: 96..191,
                refuted_id: Some(117),
                source: "d44c03114c5bda5baf27b1bd9cc96c9d97f308b595d874a0416ae1248cef9166",
                statement: "99100407c483ef6376af8fb4c69b857c6de746c95db1aebcf8717642f258356b",
                judgment: "07e43eecff68968dd88b7885265b46a27a9b80ab2407043a6adedce50cf18baa",
            },
            Goal {
                slots: 192..257,
                candidates: 192..256,
                retained: 191..256,
                refuted_id: Some(256),
                source: "de7879a1575322cd0277b19a7f91a76ccb3b219a871f7e5f22a0c929251e6d4c",
                statement: "bceac0a0cdb8944086e144432dedbcfcfbea1c34018966e9e5c9b2d188a024e1",
                judgment: "f1bebb00a90933d5b2d8b37c361d740dc8ad014ce630e05902168be3b3db9263",
            },
        ],
    },
];

fn digest(value: &impl Serialize) -> Text {
    sha256(&serde_json::to_vec(value).unwrap()).into()
}

fn selected<'a>(e: &'a Evidence, goal: &Goal) -> &'a Judgment {
    let s = &e.segment;
    assert_eq!(e.request.profile, finite::PROFILE);
    assert_eq!(e.request.declaration, "valid");
    assert_eq!(sha256(e.request.source.as_bytes()), goal.source);
    assert_eq!(s.source_sha256.as_str(), goal.source);
    assert_eq!(s.request_sha256, digest(&e.request));
    assert_eq!(s.statement_sha256.as_str(), goal.statement);
    assert_eq!(s.judgment_sha256.as_str(), goal.judgment);
    assert!(e.source_worker.installed.is_some());
    assert!(e.native.worker.as_ref().unwrap().installed.is_some());
    assert_eq!(e.native.outcome, ReplayOutcome::Accepted);

    // A rejected universal certificate is never evidence for a false
    // instance. Select the separately certified equality at that owner.
    let report = &e.report;
    let universal = report.native.as_ref().unwrap();
    let j = match goal.refuted_id {
        None => {
            assert_eq!(s.counterexample, None);
            assert_eq!(report.status, "verified");
            assert_eq!(universal.outcome, ReplayOutcome::Accepted);
            assert!(report.counterexample.is_none());
            report.judgment.as_ref().unwrap()
        }
        Some(id) => {
            assert!(goal.slots.contains(&id));
            let local = id - goal.slots.start;
            assert_eq!(s.counterexample, Some(local));
            assert_eq!(report.status, "rejected");
            assert_eq!(universal.outcome, ReplayOutcome::Rejected);
            assert_eq!(report.diagnostic.as_ref().unwrap().code, "type_mismatch");
            let witness = report.counterexample.as_ref().unwrap();
            assert_eq!(witness.arguments.len(), 1);
            assert_eq!(witness.arguments[0].as_str(), format!("Owner[{local}]"));
            assert_eq!(witness.native.outcome, ReplayOutcome::Accepted);
            assert_eq!(witness.judgment_sha256, s.judgment_sha256);
            &witness.judgment
        }
    };
    assert_eq!(j.profile, admission::PROFILE);
    assert_eq!(j.certificate.claimed_type, j.statement);
    assert_eq!(digest(&j.statement), s.statement_sha256);
    assert_eq!(digest(j), s.judgment_sha256);
    j
}

// Keep the exact predicate, quantified domain or concrete argument, and term.
// Only reverse the Boolean endpoint of the final Id type.
fn opposite(statement: &Term, goal: &Goal) -> Term {
    let mut changed = statement.clone();
    let equality = if goal.refuted_id.is_none() {
        let Term::Let { body, .. } = &mut changed else {
            panic!("expected predicate binding")
        };
        let Term::Pi(owner, equality) = body.as_mut() else {
            panic!("expected universal claim")
        };
        assert!(
            matches!(owner.as_ref(), Term::Data { constructors, .. } if constructors.len() == goal.slots.len())
        );
        equality.as_mut()
    } else {
        &mut changed
    };
    let Term::Id { ty, lhs, rhs } = equality else {
        panic!("expected equality")
    };
    assert_eq!(ty.as_ref(), &finite::boolean());
    if let Some(id) = goal.refuted_id {
        let Term::Let { body, .. } = lhs.as_ref() else {
            panic!("expected concrete predicate")
        };
        let Term::App(function, owner) = body.as_ref() else {
            panic!("expected predicate application")
        };
        assert_eq!(function.as_ref(), &Term::var(0));
        assert!(
            matches!(owner.as_ref(), Term::Construct { constructor, args, .. }
            if *constructor == id - goal.slots.start && args.is_empty())
        );
    } else {
        assert_eq!(lhs.as_ref(), &Term::app(Term::var(1), Term::var(0)));
    }
    let Term::Construct {
        data,
        constructor,
        args,
    } = rhs.as_mut()
    else {
        panic!("expected Boolean")
    };
    assert_eq!(data.as_ref(), ty.as_ref());
    assert!(args.is_empty());
    assert_eq!(*constructor, usize::from(goal.refuted_id.is_none()));
    *constructor = 1 - *constructor;
    changed
}

// Retain only two fingerprints after each pinned local judgment has
// passed, including the refutations whose predicate occurs under Id.
struct Branch {
    predicate: Text,
    proof: Text,
}

fn branch(j: &Judgment) -> Branch {
    let claim = match &j.statement {
        Term::Id { lhs, .. } => lhs.as_ref(),
        claim => claim,
    };
    let Term::Let { value, .. } = claim else {
        panic!("missing local predicate")
    };
    Branch {
        predicate: digest(value),
        proof: digest(&j.certificate.term),
    }
}

fn tag(domain: &Term, constructor: usize) -> Term {
    Term::Construct {
        data: Box::new(domain.clone()),
        constructor,
        args: Default::default(),
    }
}

// A position consists of both the summand and its own local constructor.
// Rebuild a fully typed claim, including the local domain when changing blocks.
fn sum_claim(dispatch: &Term, position: Maybe<(usize, usize)>, bit: bool) -> Term {
    let Term::Lam(sum, _) = dispatch else {
        panic!("missing dispatch")
    };
    let assertion = |lhs| {
        Term::id_ty(
            finite::boolean(),
            lhs,
            tag(&finite::boolean(), usize::from(bit)),
        )
    };
    let body = match position {
        None => Term::pi(
            sum.as_ref().clone(),
            assertion(Term::app(Term::var(1), Term::var(0))),
        ),
        Some((ordinal, local)) => {
            let Term::Data { constructors, .. } = sum.as_ref() else {
                panic!("missing sum")
            };
            let [DataField::Value(domain)] = constructors[ordinal].fields.as_slice() else {
                panic!("missing local owner")
            };
            let point = Term::Construct {
                data: sum.clone(),
                constructor: ordinal,
                args: [tag(domain, local)].into(),
            };
            assertion(Term::app(Term::var(0), point))
        }
    };
    Term::Let {
        value: Box::new(dispatch.clone()),
        body: Box::new(body),
    }
}

fn dispatch_cases<'a>(j: &'a Judgment, manifest: &Manifest) -> (&'a Term, &'a Term, &'a [Term]) {
    assert_eq!(j.profile, admission::PROFILE);
    assert_eq!(j.statement, j.certificate.claimed_type);
    let Term::Let { value, .. } = &j.statement else {
        panic!("missing dispatch binding")
    };
    let Term::Lam(sum, dispatch) = value.as_ref() else {
        panic!("missing dispatch function")
    };
    let Term::Data {
        name,
        level,
        indices,
        constructors,
    } = sum.as_ref()
    else {
        panic!("missing sum")
    };
    assert_eq!(*name, format!("gst-owner-sum/1:{}", digest(manifest)));
    assert_eq!(*level, Level::Concrete(0));
    assert!(indices.is_empty());
    let Term::Induct {
        scrutinee,
        motive,
        cases,
    } = dispatch.as_ref()
    else {
        panic!("missing dispatch cases")
    };
    assert_eq!(scrutinee.as_ref(), &Term::var(0));
    assert_eq!(
        motive.as_ref(),
        &Term::lam(sum.as_ref().clone(), finite::boolean())
    );
    assert_eq!(cases.len(), manifest.segments.len());
    assert_eq!(constructors.len(), cases.len());
    for (i, predicate) in cases.iter().enumerate() {
        let domain = match predicate {
            Term::Lam(domain, _) => domain,
            Term::Let { value, body } => {
                assert!(matches!(body.as_ref(), Term::Lam(d, _) if d.as_ref() == &Term::var(0)));
                value
            }
            _ => panic!("missing predicate argument"),
        };
        let c = &constructors[i];
        assert!(c.indices.is_empty());
        assert_eq!(c.fields.as_slice(), [DataField::Value(domain.clone())]);
    }
    (value, sum, cases)
}

fn replay_sum(
    lean: &Path,
    pair: &Pair,
    plan: &Plan<'_>,
    pin: &EventPin,
    manifest: &Manifest,
    branches: &[Branch],
) {
    let result = plan
        .compose(pair, manifest)
        .expect("single global judgment");
    assert_eq!(result.checked().manifest(), manifest);
    assert_eq!(result.native().outcome, ReplayOutcome::Accepted);
    assert!(result.native().worker.as_ref().unwrap().installed.is_some());
    let j = result.judgment();
    let (value, sum, cases) = dispatch_cases(j, manifest);
    assert_eq!(cases.len(), pin.segments.len());
    assert_eq!(branches.len(), cases.len());
    for (i, predicate) in cases.iter().enumerate() {
        assert_eq!(
            digest(predicate),
            branches[i].predicate,
            "changed predicate in segment {i}"
        );
    }

    // Determine the first witness from the reviewed ranges and IDs,
    // independently of both the replay verdict and the manifest flags.
    let first = pin
        .segments
        .iter()
        .enumerate()
        .find_map(|(i, g)| g.refuted_id.map(|id| (i, id - g.slots.start)));
    assert_eq!(j.statement, sum_claim(value, first, first.is_none()));
    let mut changes = List::new();
    changes.push(("opposite", sum_claim(value, first, first.is_some())));
    if let Some((ordinal, local)) = first {
        assert_eq!(
            result.checked().verdict(),
            &Verdict::Invalid {
                ordinal,
                local,
                id: Some(117)
            }
        );
        assert_eq!(digest(&j.certificate.term), branches[ordinal].proof);
        // Both 118 and 21 really survive. One mutation shifts the local
        // constructor, the other keeps its index and moves to block zero.
        assert_eq!((ordinal, local), (1, 21));
        changes.push(("owner-118", sum_claim(value, Some((1, 22)), false)));
        changes.push(("owner-21", sum_claim(value, Some((0, 21)), false)));
        if pin.segments[2].refuted_id == Some(256) {
            // Another false instance can reduce to the same equality.
            // Exact structural binding, rather than conversion alone,
            // distinguishes this later witness from the required first one.
            assert_ne!(j.statement, sum_claim(value, Some((2, 64)), false));
        }
    } else {
        assert_eq!(result.checked().verdict(), &Verdict::Valid);
        let Term::Let { value: f, body } = &j.certificate.term else {
            panic!("missing proof dispatch")
        };
        assert_eq!(f.as_ref(), value);
        let Term::Lam(domain, induction) = body.as_ref() else {
            panic!("missing proof argument")
        };
        assert_eq!(domain.as_ref(), sum);
        let Term::Induct { cases, .. } = induction.as_ref() else {
            panic!("missing proof branches")
        };
        assert_eq!(cases.len(), branches.len());
        for (proof, local) in cases.iter().zip(branches) {
            assert_eq!(digest(proof), local.proof);
        }
    }
    let label = format!("{}/sum", pin.label);
    replay(lean, &label, j, changes.as_slice());
    eprintln!(
        "{label} first={first:?} judgment={} Lean accepted, {} TypeMismatch",
        digest(j),
        changes.len()
    );
}

fn workers() -> (PathBuf, Pair) {
    let lean = PathBuf::from(env::var_os("VERUM_LEAN_REPLAY").expect("VERUM_LEAN_REPLAY"));
    assert!(lean.is_file());
    (lean, fixture::pair())
}

fn manifest(pair: &Pair, case_sha256: Maybe<Text>, event_sha256: Text) -> Manifest {
    Manifest {
        schema: SCHEMA.into(),
        case_sha256,
        event_sha256,
        pin: pair.pin().clone(),
        profile: finite::PROFILE.into(),
        elaborator: elaborator_identity().into(),
        native_profile: admission::PROFILE.into(),
        checker: admission::checker_identity().into(),
        segments: List::new(),
    }
}

#[test]
#[ignore = "requires VERUM_LEAN_REPLAY and the independently pinned source and native workers"]
fn independent_lean_replays_all_nine_segments_and_three_sums() {
    let (lean, pair) = workers();
    let mut counts = [0; 2];
    for (pin, bytes) in CASES.into_iter().zip(fixture::wide_inputs()) {
        assert_eq!(sha256(&bytes), pin.input);
        let case = Case::parse(&bytes).unwrap();
        assert_eq!(digest(case.event()).as_str(), pin.event);
        let plan = case.plan().unwrap();
        assert_eq!(plan.bounds().len(), pin.segments.len());
        let mut branches = List::new();
        let mut manifest = manifest(&pair, Some(pin.input.into()), pin.event.into());
        for (ordinal, goal) in pin.segments.iter().enumerate() {
            let bounds = Bounds {
                ordinal,
                slots: goal.slots.clone(),
                candidates: goal.candidates.clone(),
                retained: goal.retained.clone(),
                first_id: Some(goal.slots.start as u64),
                last_id: Some((goal.slots.end - 1) as u64),
            };
            assert_eq!(plan.bounds()[ordinal], bounds);
            let evidence = plan.evidence(&pair, ordinal).unwrap();
            assert_eq!(evidence.segment.bounds, bounds);
            let j = selected(&evidence, goal);
            let kind = goal
                .refuted_id
                .map_or_else(|| "universal".to_owned(), |id| format!("false-at-{id}"));
            let label = format!("{}/{ordinal}/{kind}", pin.label);
            replay(
                &lean,
                &label,
                j,
                &[("opposite", opposite(&j.statement, goal))],
            );
            branches.push(branch(j));
            manifest.segments.push(evidence.segment);
            counts[usize::from(goal.refuted_id.is_some())] += 1;
            eprintln!(
                "{label} {bounds:?} judgment={} Lean accepted, opposite TypeMismatch",
                goal.judgment
            );
        }
        replay_sum(&lean, &pair, &plan, &pin, &manifest, branches.as_slice());
    }
    assert_eq!(counts, [6, 3]);
}

fn require_enum(term: &Term, width: usize) {
    let Term::Data {
        level: Level::Concrete(0),
        indices,
        constructors,
        ..
    } = term
    else {
        panic!("expected a closed enumeration")
    };
    assert!(indices.is_empty());
    assert_eq!(constructors.len(), width);
    assert!(
        constructors
            .iter()
            .all(|c| c.fields.is_empty() && c.indices.is_empty())
    );
}

// Check the repeated constructors and each original arm independently of
// the compact encoder. Mixed inputs have two bindings in the retained and
// comparison tables. The required anchor is still a singleton literal.
fn expand_table(
    table: &Term,
    owner: &Term,
    segment: usize,
    column: usize,
    missing: Maybe<usize>,
) -> Term {
    let mixed = missing.is_some();
    let repeated: &[usize] = match column {
        0 => &[1],
        1 if mixed => &[0, 1],
        1 => &[1],
        2 => &[0],
        3 | 4 if mixed => &[2, 3], // Gap, T0, T8, T9
        3 | 4 => &[2],             // Gap, T0, T9
        _ => panic!("unexpected table"),
    };
    let mut values = List::new();
    let mut inner = table;
    for _ in repeated {
        let Term::Let { value, body } = inner else {
            panic!("missing local constant in segment {segment} column {column}")
        };
        values.push(value.as_ref());
        inner = body;
    }
    let mut restored = inner.clone();
    let Term::Induct {
        scrutinee,
        motive,
        cases,
    } = &mut restored
    else {
        panic!("unsupported table body")
    };
    let Term::Lam(domain, codomain) = motive.as_mut() else {
        panic!("unsupported table motive")
    };
    assert_eq!(domain.as_ref(), &Term::var(column + 1 + repeated.len()));
    **domain = owner.clone();
    if column < 3 {
        assert_eq!(codomain.as_ref(), &finite::boolean());
    } else {
        require_enum(codomain, if mixed { 4 } else { 3 });
    }
    for (&value, &index) in values.iter().zip(repeated) {
        assert_eq!(value, &tag(codomain, index));
    }
    assert_eq!(scrutinee.as_ref(), &Term::var(column + repeated.len()));
    **scrutinee = Term::var(column);
    assert_eq!(cases.len(), 64);
    for (slot, arm) in cases.iter_mut().enumerate() {
        let id = 64 * segment + slot;
        let expected = match column {
            0 => 1,
            1 => usize::from(!mixed || (id % 2 == 1 && Some(id) != missing)),
            2 => usize::from(id == usize::from(mixed)),
            3 | 4 => 2 + usize::from(mixed && id % 2 == 1),
            _ => unreachable!(),
        };
        if let Some(index) = repeated.iter().position(|&v| v == expected) {
            assert_eq!(arm, &Term::var(repeated.len() - 1 - index));
            *arm = values[index].clone();
        } else {
            assert_eq!(arm, &tag(codomain, expected));
        }
    }
    restored
}

fn expand_predicate(predicate: &Term, segment: usize, missing: Maybe<usize>) -> Term {
    let Term::Let { value: owner, body } = predicate else {
        panic!("missing shared owner type")
    };
    require_enum(owner, 64);
    let mut restored = body.as_ref().clone();
    let Term::Lam(domain, contract) = &mut restored else {
        panic!("missing owner")
    };
    assert_eq!(domain.as_ref(), &Term::var(0));
    **domain = owner.as_ref().clone();
    let Term::Induct { cases, .. } = contract.as_mut() else {
        panic!("missing contract")
    };
    let [_, Term::Let { value, .. }] = cases.as_mut_slice() else {
        panic!("missing function body")
    };
    let mut locals = value.as_mut();
    for column in 0..5 {
        let Term::Let { value, body } = locals else {
            panic!("missing binding for table {column}")
        };
        let table = if column < 3 {
            value.as_mut()
        } else {
            let Term::Induct {
                scrutinee, cases, ..
            } = value.as_mut()
            else {
                panic!("missing observation or decision comparison")
            };
            let bit = finite::boolean();
            let target = if missing.is_some() { 3 } else { 2 };
            assert_eq!(cases.len(), target + 1);
            for (index, arm) in cases.iter().enumerate() {
                assert_eq!(arm, &tag(&bit, usize::from(index == target)));
            }
            scrutinee.as_mut()
        };
        *table = expand_table(table, owner, segment, column, missing);
        locals = body.as_mut();
    }
    restored
}

#[test]
#[ignore = "requires VERUM_LEAN_REPLAY and the independently pinned source and native workers"]
fn independent_lean_replays_compact_sums_for_768_and_1024_deciding_owners() {
    for segments in [12, 16] {
        check_compact_sum(segments, false);
    }
}

#[test]
#[ignore = "requires VERUM_LEAN_REPLAY and the independently pinned source and native workers"]
fn independent_lean_replays_compact_mixed_tail() {
    for segments in [12, 16] {
        check_compact_sum(segments, true);
    }
}

fn check_compact_sum(segments: usize, mixed: bool) {
    let count = (segments * 64) as u64;
    let (lean, pair) = workers();
    let missing = mixed.then_some(count as usize - 1);
    let event = if mixed {
        mixed::missing_last(count)
    } else {
        fixture::owners(count)
    };
    let plan = event.plan().unwrap();
    assert_eq!(plan.bounds().len(), segments);
    let mut manifest = manifest(&pair, None, digest(&event));
    let mut originals = List::new();
    for ordinal in 0..segments {
        let evidence = plan.evidence(&pair, ordinal).unwrap();
        let start = ordinal * 64;
        let range = start..start + 64;
        let last = mixed && ordinal + 1 == segments;
        let retained = if mixed {
            start / 2..start / 2 + 32 - usize::from(last)
        } else {
            range.clone()
        };
        assert_eq!(
            evidence.segment.bounds,
            Bounds {
                ordinal,
                slots: range.clone(),
                candidates: range,
                retained,
                first_id: Some(start as u64),
                last_id: Some((start + 63) as u64),
            }
        );
        assert_eq!(evidence.segment.counterexample, last.then_some(63));
        assert_eq!(evidence.native.outcome, ReplayOutcome::Accepted);
        let original = if last {
            assert_eq!(evidence.report.status, "rejected");
            assert_eq!(
                evidence.report.native.unwrap().outcome,
                ReplayOutcome::Rejected
            );
            assert_eq!(evidence.report.diagnostic.unwrap().code, "type_mismatch");
            let witness = evidence
                .report
                .counterexample
                .expect("concrete false instance");
            assert_eq!(witness.native.outcome, ReplayOutcome::Accepted);
            assert_eq!(witness.arguments.len(), 1);
            assert_eq!(witness.arguments[0].as_str(), "Owner[63]");
            witness.judgment
        } else {
            evidence.report.judgment.expect("universal segment")
        };
        assert_eq!(digest(&original), evidence.segment.judgment_sha256);
        assert_eq!(original.statement, original.certificate.claimed_type);
        originals.push(original);
        manifest.segments.push(evidence.segment);
    }

    let result = plan
        .compose(&pair, &manifest)
        .expect("compact global judgment");
    assert_eq!(result.checked().manifest(), &manifest);
    assert_eq!(result.native().outcome, ReplayOutcome::Accepted);
    assert!(result.native().worker.as_ref().unwrap().installed.is_some());
    let j = result.judgment();
    let (dispatch, _, predicates) = dispatch_cases(j, &manifest);
    for (i, predicate) in predicates.iter().enumerate() {
        let restored = expand_predicate(predicate, i, missing);
        if mixed && i + 1 == segments {
            let Term::Lam(owner, _) = &restored else {
                panic!("missing restored owner domain")
            };
            let call = Term::app(Term::var(0), tag(owner, 63));
            let lhs = Term::Let {
                value: Box::new(restored),
                body: Box::new(call),
            };
            let bit = finite::boolean();
            assert_eq!(
                originals[i].statement,
                Term::id_ty(bit.clone(), lhs, tag(&bit, 0))
            );
        } else {
            assert_eq!(originals[i].statement, sum_claim(&restored, None, true));
        }
    }
    if let Some(id) = missing {
        let ordinal = segments - 1;
        let witness = Some((ordinal, 63));
        assert_eq!(
            result.checked().verdict(),
            &Verdict::Invalid {
                ordinal,
                local: 63,
                id: Some(id as u64)
            }
        );
        assert_eq!(j.certificate.term, originals[ordinal].certificate.term);
        assert_eq!(j.statement, sum_claim(dispatch, witness, false));
        // The preceding even owner is incompatible and correctly omitted.
        // The last owner of the preceding segment is correctly retained.
        let changes = [
            ("opposite", sum_claim(dispatch, witness, true)),
            (
                "previous-owner",
                sum_claim(dispatch, Some((ordinal, 62)), false),
            ),
            (
                "previous-block",
                sum_claim(dispatch, Some((ordinal - 1, 63)), false),
            ),
        ];
        for (_, claim) in &changes {
            let mut changed = j.clone();
            changed.statement = claim.clone();
            changed.certificate.claimed_type = claim.clone();
            fixture::reject_native(&changed, "type_mismatch");
        }
        replay(&lean, &format!("owners-{count}/missing-last"), j, &changes);
        eprintln!(
            "owners-{count}/missing-last owner={id} judgment={} Lean accepted, 3 TypeMismatch",
            digest(j)
        );
        return;
    }
    assert_eq!(result.checked().verdict(), &Verdict::Valid);
    assert_eq!(result.shared_predicates(), originals.len());
    assert_eq!(j.statement, sum_claim(dispatch, None, true));
    let mut proof = &j.certificate.term;
    for (i, predicate) in predicates.iter().enumerate() {
        let Term::Let { value, body } = proof else {
            panic!("missing definition for segment {i}")
        };
        assert_eq!(value.as_ref(), predicate);
        proof = body;
    }

    // Also follow each reference on the proof side. One lambda separates
    // the dispatch from its definitions, and the proof binds dispatch too.
    let Term::Let { value, body } = proof else {
        panic!("missing shared dispatch")
    };
    fn branches(term: &Term) -> &[Term] {
        let Term::Lam(_, induction) = term else {
            panic!("missing lambda")
        };
        let Term::Induct { cases, .. } = induction.as_ref() else {
            panic!("missing induction")
        };
        cases
    }
    let refs = branches(value);
    let cases = branches(body);
    let n = originals.len();
    assert_eq!(refs.len(), n);
    assert_eq!(cases.len(), n);
    for i in 0..n {
        assert_eq!(refs[i], Term::var(n - i));
        let Term::Let { value, body } = &cases[i] else {
            panic!("missing branch definition")
        };
        assert_eq!(value.as_ref(), &Term::var(n - i + 1));
        let Term::Let { body: local, .. } = &originals[i].certificate.term else {
            panic!("missing original induction")
        };
        assert_eq!(body, local);
    }
    // Send exactly the admitted compact proof, including both layers of sharing.
    replay(
        &lean,
        &format!("owners-{count}/sum"),
        j,
        &[("opposite", sum_claim(dispatch, None, false))],
    );
    eprintln!(
        "owners-{count}/sum judgment={} Lean accepted, opposite TypeMismatch",
        digest(j)
    );
}
