//! Public consumer path. Both trusted worker digests are supplied separately
//! from the executable paths and from every untrusted manifest.
#![cfg(unix)]

use serde_json::json;
use std::{env, path::PathBuf};
use verum_common::{List, Text};
use verum_gst_reduction::Case;
use verum_gst_reduction::{
    Candidate, Checked, Error, Event, MAX_ATOMS, MAX_CASE_BYTES, MAX_COMPARISONS, MAX_SEGMENTS,
    MAX_SLOTS, Manifest, Pair, Pin, Verdict,
};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    process,
    proof_checker::{DataField, Term},
};
use verum_source_proof::{WORKER_LIMITS, finite, sha256};

fn wide_inputs() -> [List<u8>; 3] {
    // GST f149e5ee, tests/test_partial_event.py, applied to the last case
    // in examples/partial-event/fixture.json. Preserve the reversed input.
    let mut names: List<_> = (0..256).map(|i| format!("owner-{i}")).collect();
    let candidates: List<_> = names
        .iter()
        .map(|name| json!({"id":name,"output":["v"]}))
        .collect();
    names.as_mut_slice().reverse();
    let raw = |names: &List<_>| {
        serde_json::to_vec(&json!({
            "id":"coordinate", "history":"h", "source":"s", "field":"entry.name",
            "projection":[0],"candidates":candidates,"observation":["v"],
            "retained":names,"decision":null
        }))
        .unwrap()
    };
    let bytes = raw(&names);
    names.retain(|id| id != "owner-117");
    let missing = raw(&names);
    names.push("unknown".into());
    [bytes.into(), missing.into(), raw(&names).into()]
}

#[test]
fn gst_wide_same_value_does_not_erase_owners() {
    let pair = pair();
    let [bytes, missing, extra] = wide_inputs();
    assert_eq!(
        sha256(&bytes),
        "398e9121683273ddb6d26694bff0b43be3259c196d6e05c753797e83fdf7f89a"
    );
    let case = Case::parse(&bytes).unwrap();
    let event = case.event();
    assert!(event.field_only && event.decision.is_none());
    assert_eq!(
        event.retained.as_slice(),
        (0..256).collect::<List<u64>>().as_slice()
    );
    assert_eq!(event.observation.as_ref().unwrap().as_slice(), [0]);
    let plan = case.plan().unwrap();
    let checked = plan.review(&pair).unwrap();
    assert_eq!(checked.verdict(), &Verdict::Valid);
    let manifest = checked.manifest();
    assert_eq!(
        manifest.event_sha256.as_str(),
        "ca47642e32e3936f91d168bba1e6af4a1dcfa4c190da3f23b08491ebee647d7f"
    );
    assert_eq!(
        manifest.case_sha256.as_ref().unwrap().as_str(),
        sha256(&bytes)
    );
    assert_eq!(manifest.segments.last().unwrap().bounds.slots.end, 256);
    let mut changed_bytes = bytes.clone();
    changed_bytes.push(b' ');
    let changed = Case::parse(&changed_bytes).unwrap();
    assert_eq!(changed.event(), event);
    assert_eq!(
        changed.plan().unwrap().replay(&pair, manifest).unwrap_err(),
        Error::EvidenceMismatch
    );

    assert_eq!(
        sha256(&missing),
        "b5991767034711a42ea71df21e169e9772465b29e4a4b291dc8b7b67ea30d6ac"
    );
    let missing = Case::parse(&missing).unwrap();
    let missing = missing.plan().unwrap().review(&pair).unwrap();
    assert!(matches!(
        missing.verdict(),
        Verdict::Invalid { id: Some(117), .. }
    ));
    assert_eq!(
        sha256(&extra),
        "acd12f28eeb2d33877ee5b7a331c7b5bc0a5142fa6642f7e074403ca52566927"
    );
    let extra = Case::parse(&extra).unwrap();
    let extra_plan = extra.plan().unwrap();
    let extra = extra_plan.review(&pair).unwrap();
    let failures: List<_> = extra
        .manifest()
        .segments
        .iter()
        .filter_map(|s| s.counterexample.map(|i| s.bounds.slots.start + i))
        .collect();
    assert_eq!(failures.as_slice(), [117, 256]);
    assert_eq!(
        extra_plan
            .replay(&pair, extra.manifest())
            .unwrap()
            .verdict(),
        extra.verdict()
    );
}

fn reject_native(judgment: &Judgment, code: &str) {
    let bytes = serde_json::to_vec(judgment).unwrap();
    let report = process::replay(&config().1, &bytes);
    assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
    assert_eq!(report.diagnostic.unwrap().code, code);
    assert!(report.worker.unwrap().installed.is_some());
}

#[test]
fn compose_checks_the_global_sum_and_its_first_refutation() {
    let pair = pair();
    for (index, bytes) in wide_inputs().into_iter().enumerate() {
        let case = Case::parse(&bytes).unwrap();
        let plan = case.plan().unwrap();
        let review = plan.review(&pair).unwrap();
        let manifest = review.manifest();
        let result = plan.compose(&pair, manifest).unwrap();
        assert_eq!(result.shared_predicates(), 0);
        assert_eq!(result.checked().manifest(), manifest);
        assert_eq!(result.checked().verdict(), review.verdict());
        assert_eq!(result.native().outcome, ReplayOutcome::Accepted);
        assert!(result.native().worker.unwrap().installed.is_some());
        let j = result.judgment();
        assert_eq!(j.statement, j.certificate.claimed_type);
        assert_eq!(j.profile, admission::PROFILE);
        let Term::Let { value, body } = &j.statement else {
            panic!("expected global dispatch")
        };
        let Term::Lam(union, dispatch) = value.as_ref() else {
            panic!("expected a predicate on the sum")
        };
        let Term::Data {
            constructors, name, ..
        } = union.as_ref()
        else {
            panic!("missing sum type")
        };
        let pin = sha256(&serde_json::to_vec(manifest).unwrap());
        assert_eq!(*name, format!("gst-owner-sum/1:{pin}"));
        let Term::Induct { cases, .. } = dispatch.as_ref() else {
            panic!("expected an eliminator")
        };
        assert_eq!(cases.len(), 3);
        assert_eq!(constructors.len(), 3);
        let widths = [96, 96, if index == 2 { 65 } else { 64 }];
        for (i, c) in constructors.iter().enumerate() {
            let [DataField::Value(domain)] = c.fields.as_slice() else {
                panic!("each block takes exactly its own owner")
            };
            let Term::Data {
                name, constructors, ..
            } = domain.as_ref()
            else {
                panic!("missing owner declaration")
            };
            assert_eq!(constructors.len(), widths[i]);
            assert!(name.contains(manifest.segments[i].source_sha256.as_str()));
            assert!(matches!(&cases[i], Term::Lam(input, _) if input == domain));
        }
        if index == 0 {
            assert_eq!(review.verdict(), &Verdict::Valid);
            assert!(matches!(body.as_ref(), Term::Pi(input, _) if input == union));
            // Both equal-width blocks have identical output values. Their
            // distinct source owners still prevent exchanging proofs.
            for skip in [false, true] {
                let mut changed = j.clone();
                let Term::Let { body, .. } = &mut changed.certificate.term else {
                    panic!("expected shared predicate")
                };
                let Term::Lam(_, proof) = body.as_mut() else {
                    panic!("expected a global proof")
                };
                let Term::Induct { cases, .. } = proof.as_mut() else {
                    panic!("expected induction over the sum")
                };
                if skip {
                    cases.pop();
                    reject_native(&changed, "invalid_inductive");
                } else {
                    cases.swap(0, 1);
                    reject_native(&changed, "type_mismatch");
                }
            }
        } else {
            assert_eq!(
                review.verdict(),
                &Verdict::Invalid {
                    ordinal: 1,
                    local: 21,
                    id: Some(117)
                }
            );
            let mut changed = j.clone();
            let Term::Let { body, .. } = &mut changed.statement else {
                panic!("missing dispatch")
            };
            let Term::Id { lhs, .. } = body.as_mut() else {
                panic!("expected a concrete refutation")
            };
            let Term::App(_, owner) = lhs.as_mut() else {
                panic!("missing owner argument")
            };
            let Term::Construct {
                constructor, args, ..
            } = owner.as_mut()
            else {
                panic!("missing block")
            };
            assert_eq!(*constructor, 1);
            let [
                Term::Construct {
                    constructor: local, ..
                },
            ] = args.as_mut_slice()
            else {
                panic!("missing local position")
            };
            assert_eq!(*local, 21);
            // Point the equality at the real, correctly retained owner 118.
            *local += 1;
            changed.certificate.claimed_type = changed.statement.clone();
            reject_native(&changed, "type_mismatch");
        }
        let mut damaged = manifest.clone();
        damaged.segments[1].bounds.slots.start += 1;
        assert_eq!(
            plan.compose(&pair, &damaged).unwrap_err(),
            Error::EvidenceMismatch
        );
    }
}

#[test]
fn composition_shares_exact_predicates_for_256_deciding_owners() {
    let pair = pair();
    let event = owners(256);
    let plan = event.plan().unwrap();
    let review = plan.review(&pair).unwrap();
    let composition = plan.compose(&pair, review.manifest()).unwrap();
    assert_eq!(composition.checked().verdict(), &Verdict::Valid);
    assert_eq!(composition.native().outcome, ReplayOutcome::Accepted);
    let j = composition.judgment();
    assert_eq!(j.statement, j.certificate.claimed_type);
    assert!(serde_json::to_vec(j).unwrap().len() <= admission::MAX_BYTES);
    let n = composition.shared_predicates();
    assert_eq!(n, 4);
    let Term::Let { value, .. } = &j.statement else {
        panic!("missing dispatch")
    };
    let Term::Lam(_, body) = value.as_ref() else {
        panic!("missing carrier")
    };
    let Term::Induct { cases, .. } = body.as_ref() else {
        panic!("missing predicates")
    };
    assert_eq!(cases.len(), n);
    let mut changed = j.clone();
    let mut proof = &mut changed.certificate.term;
    for predicate in cases {
        let Term::Let { value, body } = proof else {
            panic!("missing shared predicate")
        };
        assert_eq!(value.as_ref(), predicate);
        proof = body.as_mut();
    }
    let Term::Let { body, .. } = proof else {
        panic!("missing predicate binding")
    };
    let Term::Lam(_, body) = body.as_mut() else {
        panic!("missing owner binder")
    };
    let Term::Induct { cases, .. } = body.as_mut() else {
        panic!("missing induction")
    };
    let Term::Let { value, .. } = &mut cases[0] else {
        panic!("missing local reference")
    };
    assert_eq!(value.as_ref(), &Term::var(n + 1));
    // Replace only the captured predicate in the first local proof with
    // that of the equally sized second block. Keep both goals unchanged.
    **value = Term::var(n);
    reject_native(&changed, "domain_mismatch");
}

#[test]
fn repeated_cells_share_values_without_merging_owner_arms() {
    let pair = pair();
    // The shorter input exceeds the cap when assembled. The larger one
    // already exceeds it while accumulating the literal predicate tables.
    for count in [320, 768, 1024] {
        let event = owners(count);
        let plan = event.plan().unwrap();
        let review = plan.review(&pair).unwrap();
        let composition = plan.compose(&pair, review.manifest()).unwrap();
        assert_eq!(composition.checked().verdict(), &Verdict::Valid);
        assert_eq!(composition.native().outcome, ReplayOutcome::Accepted);
        assert_eq!(composition.shared_predicates(), count as usize / 64);
        let judgment = composition.judgment();
        let bytes = serde_json::to_vec(judgment).unwrap();
        eprintln!("{count} owners, {} bytes, {}", bytes.len(), sha256(&bytes));
        assert!(bytes.len() <= admission::MAX_BYTES);
        // Change a single owner in a repeated table, leaving the other 63
        // references and both copies of the goal untouched.
        let mut changed = judgment.clone();
        let Term::Let { value, .. } = &mut changed.certificate.term else {
            panic!("missing shared predicate");
        };
        let mut pending = List::new();
        pending.push(value.as_mut());
        let mut edited = false;
        while let Some(node) = pending.pop() {
            match node {
                Term::Lam(_, body) => pending.push(body.as_mut()),
                Term::Let { value, body } => {
                    pending.push(body.as_mut());
                    pending.push(value.as_mut());
                }
                Term::Induct { cases, .. } if cases.len() == 64 => {
                    assert!(cases.iter().all(|c| c == &Term::var(0)));
                    cases[63] = Term::Construct {
                        data: Box::new(finite::boolean()),
                        constructor: 0,
                        args: Default::default(),
                    };
                    edited = true;
                    break;
                }
                Term::Induct { cases, .. } => pending.extend(cases.iter_mut().rev()),
                _ => {}
            }
        }
        assert!(edited);
        reject_native(&changed, "type_mismatch");
    }
}

#[test]
fn compact_tables_preserve_distinct_repeated_cells_and_the_last_refutation() {
    let pair = pair();
    let mut event = owners(768);
    for row in event.candidates.iter_mut().step_by(2) {
        row.output[0] = 8;
    }
    event.retained.retain(|id| id % 2 == 1 && *id != 767);
    let plan = event.plan().unwrap();
    let review = plan.review(&pair).unwrap();
    let composition = plan.compose(&pair, review.manifest()).unwrap();
    assert_eq!(composition.native().outcome, ReplayOutcome::Accepted);
    assert_eq!(
        composition.checked().verdict(),
        &Verdict::Invalid {
            ordinal: 11,
            local: 63,
            id: Some(767)
        }
    );
    // Pairwise comparison to 9 has a true branch and a false branch.
    // Binding both to the same constructor would have lost this witness.
    let mut changed = composition.judgment().clone();
    let Term::Let { body, .. } = &mut changed.statement else {
        panic!("missing dispatch")
    };
    let Term::Id { lhs, .. } = body.as_mut() else {
        panic!("missing witness equality")
    };
    let Term::App(_, owner) = lhs.as_mut() else {
        panic!("missing owner")
    };
    let Term::Construct { args, .. } = owner.as_mut() else {
        panic!("missing segment")
    };
    let Term::Construct { constructor, .. } = &mut args[0] else {
        panic!("missing local index")
    };
    assert_eq!(*constructor, 63);
    *constructor = 62;
    changed.certificate.claimed_type = changed.statement.clone();
    reject_native(&changed, "type_mismatch");
}

#[test]
fn composition_byte_exhaustion_is_not_a_verdict_or_a_segmented_fallback() {
    let pair = pair();
    let event = owners(1536);
    let plan = event.plan().unwrap();
    let review = plan.review(&pair).unwrap();
    assert_eq!(review.verdict(), &Verdict::Valid);
    assert_eq!(review.manifest().segments.len(), 24);
    assert_eq!(
        plan.compose(&pair, review.manifest()).unwrap_err(),
        Error::Exhausted("composition_bytes".into()),
    );
}

#[test]
fn malformed_raw_cases_do_not_become_mathematical_refutations() {
    let sample = r#"{"id":"e","history":"h","source":"s","projection":[0],"candidates":[{"id":"a","output":["x"]}],"observation":null,"retained":["a"],"decision":null}"#;
    assert!(Case::parse(sample.as_bytes()).is_ok());
    for edit in [
        sample.replace(r#"{"id":"a","output":["x"]}"#, r#"["a",["x"]]"#),
        r#"["e","h","s","f",[0],[{"id":"a","output":["x"]}],null,["a"],null]"#.into(),
        format!("{sample} {sample}"),
        sample.replace(r#""decision":null"#, r#""field":null"#),
        sample.replace(r#""decision":null"#, r#""field":null,"decision":null"#),
        sample.replace(
            r#""output":["x"]"#,
            r#""output":["x"]},{"id":"a","output":["y"]"#,
        ),
        sample.replace(r#","decision":null"#, ""),
        sample.replace(r#""observation":null,"#, ""),
        sample.replace("[0]", "[1]"),
        sample.replace("[0]", "[0,0]"),
        sample.replace(r#"["a"]"#, r#"["a","a"]"#),
        sample.replace(r#""history":"h""#, r#""history":"h","history":"h""#),
        sample.replace(r#""source":"s""#, r#""source":"s","unparsed":true"#),
    ] {
        assert!(matches!(
            Case::parse(edit.as_bytes()),
            Err(Error::InvalidCase)
        ));
    }
}

fn config() -> (PathBuf, PathBuf, Pin) {
    let path = |key| PathBuf::from(env::var_os(key).expect(key));
    let hash = |key| Text::from(env::var(key).expect(key));
    (
        path("VERUM_SOURCE_REPLAY"),
        path("VERUM_NATIVE_WORKER"),
        Pin {
            source_sha256: hash("VERUM_SOURCE_SHA256"),
            native_sha256: hash("VERUM_NATIVE_SHA256"),
        },
    )
}

fn pair() -> Pair {
    let (source, native, pin) = config();
    Pair::open(&source, &native, pin).expect("independently pinned verifier pair")
}

fn owners(count: u64) -> Event {
    Event {
        field_only: false,
        positions: [0].into_iter().collect(),
        candidates: (0..count)
            .map(|id| Candidate {
                id,
                output: [9].into_iter().collect(),
            })
            .collect(),
        observation: Some([9].into_iter().collect()),
        retained: (0..count).collect(),
        decision: Some([9].into_iter().collect()),
    }
}

fn run(pair: &Pair, event: &Event) -> Checked {
    event.plan().unwrap().review(pair).unwrap()
}

fn valid(pair: &Pair, event: &Event) {
    assert_eq!(run(pair, event).verdict(), &Verdict::Valid);
}

fn refuted(pair: &Pair, event: &Event) {
    assert!(matches!(
        run(pair, event).verdict(),
        Verdict::Invalid { .. }
    ));
}

#[test]
fn tied_outputs_preserve_all_256_owners_and_each_failed_segment_has_evidence() {
    let pair = pair();
    let mut event = owners(256);
    let plan = event.plan().unwrap();
    let checked = plan.review(&pair).unwrap();
    assert_eq!(checked.verdict(), &Verdict::Valid);
    let manifest = checked.manifest();
    assert_eq!(manifest.segments.len(), 4);
    for (index, segment) in manifest.segments.iter().enumerate() {
        let range = 64 * index..64 * (index + 1);
        assert_eq!(segment.bounds.slots, range);
        assert_eq!(segment.bounds.candidates, range);
        assert_eq!(segment.bounds.retained, range);
        assert!(segment.counterexample.is_none());
    }
    let evidence = plan.evidence(&pair, 2).unwrap();
    assert_eq!(evidence.segment, manifest.segments[2]);
    assert_eq!(evidence.request.source, plan.request(2).unwrap().source);
    assert_eq!(evidence.source_worker.requested, WORKER_LIMITS);
    assert!(evidence.source_worker.installed.is_some());
    assert!(evidence.native.worker.unwrap().installed.is_some());
    assert_eq!(evidence.native.outcome, ReplayOutcome::Accepted);
    let binding = evidence.report.implementation.as_ref().unwrap();
    assert_eq!(binding.input_cases, 64);
    let Term::Pi(domain, body) = &binding.function_type else {
        panic!("expected owner telescope")
    };
    assert_eq!(body.as_ref(), &finite::boolean());
    assert!(matches!(domain.as_ref(),Term::Data {constructors,..} if constructors.len()==64));

    // Distinct violations in a middle segment and the new one-slot suffix.
    event.retained.remove(117);
    event.retained.push(256);
    let plan = event.plan().unwrap();
    let bad = plan.review(&pair).unwrap();
    assert_eq!(
        bad.verdict(),
        &Verdict::Invalid {
            ordinal: 1,
            local: 53,
            id: Some(117)
        }
    );
    let rows = &bad.manifest().segments;
    assert_eq!(rows.len(), 5);
    assert_eq!(rows[1].counterexample, Some(53));
    assert_eq!(rows[4].bounds.slots, 256..257);
    assert_eq!(rows[4].bounds.candidates, 256..256);
    assert_eq!(rows[4].bounds.retained, 255..256);
    assert_eq!(rows[4].counterexample, Some(0));
    let bad_last = plan.evidence(&pair, 4).unwrap();
    assert_eq!(
        bad_last.report.native.as_ref().unwrap().outcome,
        ReplayOutcome::Rejected
    );
    let counter = bad_last.report.counterexample.as_ref().unwrap();
    assert_eq!(counter.arguments[0].as_str(), "Owner[0]");
    assert_eq!(bad_last.native.outcome, ReplayOutcome::Accepted);
    assert!(bad_last.native.worker.unwrap().installed.is_some());
    // Native admission of the false instance itself, not an external reason.
    let raw = serde_json::to_vec(&counter.judgment).unwrap();
    assert_eq!(admission::replay(&raw), counter.native);
}

#[test]
fn sparse_ids_late_witness_and_complete_outputs_cross_segment_boundaries() {
    let pair = pair();
    let mut event = owners(513);
    event.positions = [1].into_iter().collect();
    event.observation = Some([999, 5].into_iter().collect());
    event.decision = Some([9, 5].into_iter().collect());
    event.retained = List::new();
    for (k, row) in event.candidates.iter_mut().enumerate() {
        row.id = 7 + 5 * k as u64;
        row.output = if k >= 250 && k % 2 == 0 {
            event.retained.push(row.id);
            [9, 5].into_iter().collect()
        } else {
            [k as u64, 6].into_iter().collect()
        };
    }
    let result = run(&pair, &event);
    assert_eq!(result.verdict(), &Verdict::Valid);
    let rows = result.manifest().segments.as_slice();
    assert!(rows.len() > 10);
    assert_eq!(rows[0].bounds.retained, 0..0);
    for two in rows.windows(2) {
        let (a, b) = (&two[0].bounds, &two[1].bounds);
        assert_eq!(a.ordinal + 1, b.ordinal);
        assert_eq!(a.slots.end, b.slots.start);
        assert_eq!(a.candidates.end, b.candidates.start);
        assert_eq!(a.retained.end, b.retained.start);
        assert!(a.last_id < b.first_id);
    }
    let last = &rows.last().unwrap().bounds;
    assert_eq!(last.candidates.end, 513);
    assert_eq!(last.retained.end, event.retained.len());
    // Hidden disagreement of the last survivor forbids commitment. The
    // divergent suffix is independent of the projected observation.
    event.candidates[512].output[0] = 10;
    let bad = run(&pair, &event);
    assert!(matches!(
        bad.verdict(),
        Verdict::Invalid { id: Some(2567), .. }
    ));
    event.decision = None;
    valid(&pair, &event);
}

#[test]
fn unknown_ids_before_between_and_after_candidates_keep_their_own_slot() {
    let pair = pair();
    let mut event = owners(3);
    for (candidate, id) in event.candidates.iter_mut().zip([20, 40, 80]) {
        candidate.id = id;
    }
    event.candidates[1].output[0] = 8;
    event.decision = None;
    event.retained = [20, 80].into_iter().collect();
    valid(&pair, &event);
    for (id, local) in [(0, 0), (30, 1), (70, 2), (u64::MAX, 3)] {
        let mut edited = event.clone();
        edited.retained.push(id);
        edited.retained.sort_unstable();
        let checked = run(&pair, &edited);
        assert_eq!(
            checked.verdict(),
            &Verdict::Invalid {
                ordinal: 0,
                local,
                id: Some(id),
            }
        );
    }
}

#[test]
fn decisions_require_observation_nonempty_support_full_agreement_and_permission() {
    let pair = pair();
    let mut event = owners(2);
    event.observation = None;
    refuted(&pair, &event);
    event.decision = None;
    valid(&pair, &event);
    event.retained.pop();
    refuted(&pair, &event);
    event = owners(2);
    event.field_only = true;
    refuted(&pair, &event);
    event.decision = None;
    valid(&pair, &event);
    event.field_only = false;
    event.decision = Some([8].into_iter().collect());
    refuted(&pair, &event);
    event.observation = Some([8].into_iter().collect());
    event.retained = List::new();
    refuted(&pair, &event);
    event.decision = None;
    valid(&pair, &event);
    let mut empty = owners(0);
    assert_eq!(
        run(&pair, &empty).verdict(),
        &Verdict::Invalid {
            ordinal: 0,
            local: 0,
            id: None
        }
    );
    empty.decision = None;
    valid(&pair, &empty);
    empty.retained.push(u64::MAX);
    refuted(&pair, &empty);
}

#[test]
fn missing_coordinates_are_not_zero_and_list_lengths_are_part_of_equality() {
    let pair = pair();
    let mut event = owners(2);
    event.positions = [u64::MAX, 0, 0].into_iter().collect();
    event.observation = Some(List::new());
    event.candidates[0].output = List::new();
    event.candidates[1].output[0] = 0;
    event.retained.pop();
    event.decision = Some(List::new());
    valid(&pair, &event);
    event.decision = Some([0].into_iter().collect());
    refuted(&pair, &event);
    event.positions = List::new();
    event.retained.push(1);
    event.candidates[0].output = [0, 5].into_iter().collect();
    refuted(&pair, &event);
    event.decision = None;
    valid(&pair, &event);
}

#[test]
fn untrusted_manifests_cannot_delete_overlap_relabel_or_reuse_evidence() {
    let pair = pair();
    let mut event = owners(130);
    let plan = event.plan().unwrap();
    let checked = plan.review(&pair).unwrap();
    let wire = serde_json::to_vec(checked.manifest()).unwrap();
    assert!(Manifest::parse(&wire[..wire.len() - 1]).is_err());
    let mut positional = serde_json::to_value(checked.manifest()).unwrap();
    positional["segments"][0]["bounds"]["slots"] = json!([0, 64]);
    assert!(Manifest::parse(&serde_json::to_vec(&positional).unwrap()).is_err());
    let mut truncated = serde_json::to_value(checked.manifest()).unwrap();
    truncated["segments"][0]
        .as_object_mut()
        .unwrap()
        .remove("counterexample");
    assert!(serde_json::from_value::<Manifest>(truncated).is_err());
    let manifest = Manifest::parse(&wire).unwrap();
    assert_eq!(
        plan.replay(&pair, &manifest).unwrap().verdict(),
        &Verdict::Valid
    );
    let mismatch = |mutate: fn(&mut Manifest)| {
        let mut m = manifest.clone();
        mutate(&mut m);
        assert_eq!(plan.replay(&pair, &m).unwrap_err(), Error::EvidenceMismatch);
    };
    mismatch(|m| {
        m.segments.pop();
    });
    mismatch(|m| m.segments[1] = m.segments[0].clone());
    mismatch(|m| m.segments.as_mut_slice().swap(0, 1));
    mismatch(|m| m.segments[0].bounds.slots.end -= 1);
    mismatch(|m| m.segments[1].bounds.candidates.start -= 1);
    mismatch(|m| m.segments[1].bounds.retained.start += 1);
    mismatch(|m| m.segments[2].bounds.first_id = Some(127));
    mismatch(|m| m.segments[0].counterexample = Some(1));
    mismatch(|m| m.segments[0].statement_sha256 = m.segments[1].statement_sha256.clone());
    mismatch(|m| m.segments[0].judgment_sha256 = m.segments[1].judgment_sha256.clone());
    mismatch(|m| m.segments[0].source_sha256 = m.segments[1].source_sha256.clone());
    mismatch(|m| m.segments[0].request_sha256 = m.segments[1].request_sha256.clone());
    mismatch(|m| m.checker.push('0'));
    mismatch(|m| m.elaborator.push('0'));
    mismatch(|m| m.profile.push('0'));
    mismatch(|m| m.native_profile.push('0'));
    mismatch(|m| m.pin.native_sha256.push('0'));
    mismatch(|m| m.pin.source_sha256.push('0'));
    // An observation edit outside the projection does not change the
    // mathematics but does invalidate the original input and source bindings.
    event.observation.as_mut().unwrap().push(3);
    let new = event.plan().unwrap();
    assert_eq!(
        new.replay(&pair, &manifest).unwrap_err(),
        Error::EvidenceMismatch
    );
    let mut forged = manifest;
    forged.event_sha256 = run(&pair, &event).manifest().event_sha256.clone();
    assert_eq!(
        new.replay(&pair, &forged).unwrap_err(),
        Error::EvidenceMismatch
    );
}

#[test]
fn worker_identity_and_noncanonical_or_exhausted_inputs_are_not_refutations() {
    let (source, native, pin) = config();
    assert!(matches!(
        Pair::open(&native, &native, pin.clone()),
        Err(Error::ToolchainMismatch)
    ));
    assert!(matches!(
        Pair::open(&source, &source, pin),
        Err(Error::ToolchainMismatch)
    ));
    let mut event = owners(3);
    event.candidates[2].id = 1;
    assert!(matches!(event.plan(), Err(Error::NonCanonical)));
    event = owners(3);
    event.retained.as_mut_slice().swap(0, 2);
    assert!(matches!(event.plan(), Err(Error::NonCanonical)));
    event = owners(1);
    event.positions = (0..MAX_COMPARISONS as u64).collect();
    assert!(matches!(event.plan(), Err(Error::Exhausted(_))));
    event = owners(0);
    event.retained = (0..=(MAX_SEGMENTS * MAX_SLOTS) as u64).collect();
    assert!(matches!(event.plan(), Err(Error::Exhausted(_))));
}

#[test]
fn last_supported_slot_and_first_out_of_budget_are_distinct() {
    let mut event = owners(0);
    event.decision = None;
    event.positions = (0..MAX_COMPARISONS as u64).collect();
    let capacity = MAX_SEGMENTS * 4;
    event.retained = (0..capacity as u64).collect();
    let plan = event.plan().unwrap();
    assert_eq!(plan.bounds().len(), MAX_SEGMENTS);
    let last = plan.bounds().last().unwrap();
    assert_eq!(last.slots, capacity - 4..capacity);
    assert_eq!(last.candidates, 0..0);
    assert_eq!(last.retained, last.slots);
    assert_eq!(last.last_id, Some(capacity as u64 - 1));
    assert!(plan.request(MAX_SEGMENTS - 1).is_ok());
    assert!(matches!(
        plan.request(usize::MAX),
        Err(Error::EvidenceMismatch)
    ));
    event.retained.push(u64::MAX);
    assert!(matches!(event.plan(),Err(Error::Exhausted(code)) if code.as_str()=="segment_limit"));
    event.observation = Some((0..=MAX_ATOMS as u64).collect());
    assert!(matches!(event.plan(),Err(Error::Exhausted(code)) if code.as_str()=="atom_limit"));
    let input: List<_> = std::iter::repeat_n(b' ', MAX_CASE_BYTES + 1).collect();
    assert!(
        matches!(Case::parse(input.as_slice()),Err(Error::Exhausted(code)) if code.as_str()=="case_bytes")
    );
}

#[test]
fn compose_checks_the_last_and_first_owner_across_a_decision_boundary() {
    let pair = pair();
    let mut event = owners(43);
    event.observation = Some([7].into_iter().collect());
    event.decision = Some([7, 1].into_iter().collect());
    for row in &mut event.candidates {
        row.output = [6, 1].into_iter().collect();
    }
    event.candidates[42].output[0] = 7;
    event.retained = [42].into_iter().collect();

    let check = |event: &Event, expected: Verdict| {
        let plan = event.plan().unwrap();
        let review = plan.review(&pair).unwrap();
        let composition = plan.compose(&pair, review.manifest()).unwrap();
        assert_eq!(composition.native().outcome, ReplayOutcome::Accepted);
        assert_eq!(composition.checked().verdict(), &expected);
        assert_eq!(review.verdict(), &expected);
        review
    };

    // One projected coordinate plus two full coordinates fit 42 owners.
    // The only witness is the first owner of the second segment.
    let right = check(&event, Verdict::Valid);
    let rows = &right.manifest().segments;
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].bounds.slots, 0..42);
    assert_eq!(rows[1].bounds.slots, 42..43);
    assert_eq!(rows[0].bounds.retained, 0..0);
    assert_eq!(rows[1].bounds.retained, 0..1);

    // Move the first witness left by one. Both compatible IDs now count.
    event.candidates[41].output[0] = 7;
    event.retained = [41, 42].into_iter().collect();
    let both = check(&event, Verdict::Valid);
    assert_eq!(both.manifest().segments[0].bounds.retained, 0..1);
    assert_eq!(both.manifest().segments[1].bounds.retained, 1..2);
    for (index, ordinal, local) in [(41, 0, 41), (42, 1, 0)] {
        // The projection still agrees. Only the full decision is refuted.
        let mut changed = event.clone();
        changed.candidates[index].output[1] = 2;
        let bad = check(
            &changed,
            Verdict::Invalid {
                ordinal,
                local,
                id: Some(index as u64),
            },
        );
        let rows = &bad.manifest().segments;
        assert_eq!(rows[ordinal].counterexample, Some(local));
        assert_eq!(rows[1 - ordinal].counterexample, None);
        changed.decision = None;
        check(&changed, Verdict::Valid);
    }
}

#[test]
fn integer_negative_zero_preserves_the_event_and_binds_the_original_bytes() {
    let pair = pair();
    let raw = r#"{"id":"e","history":"h","source":"s","projection":[0],"candidates":[{"id":"a","output":["x"]}],"observation":["x"],"retained":["a"],"decision":null}"#;
    let signed = raw.replace("[0]", "[-0]");
    let plain_case = Case::parse(raw.as_bytes()).unwrap();
    let signed_case = Case::parse(signed.as_bytes()).unwrap();
    assert_eq!(plain_case.event(), signed_case.event());
    assert_eq!(signed_case.event().positions.as_slice(), [0]);

    let plain = plain_case.plan().unwrap().review(&pair).unwrap();
    let plan = signed_case.plan().unwrap();
    let negative = plan.review(&pair).unwrap();
    assert_eq!(plain.verdict(), &Verdict::Valid);
    assert_eq!(negative.verdict(), &Verdict::Valid);
    let a = plain.manifest();
    let b = negative.manifest();
    assert_eq!(a.event_sha256, b.event_sha256);
    assert_eq!(
        a.case_sha256.as_ref().unwrap().as_str(),
        sha256(raw.as_bytes())
    );
    assert_eq!(
        b.case_sha256.as_ref().unwrap().as_str(),
        sha256(signed.as_bytes())
    );
    assert_ne!(a.case_sha256, b.case_sha256);
    assert_eq!(plan.replay(&pair, a).unwrap_err(), Error::EvidenceMismatch);

    for token in [
        "-0,0",
        "-0.0",
        "-0e0",
        "0e-1",
        "0.0",
        "-00",
        "+0",
        "-1",
        "18446744073709551616",
        "false",
        r#""-0""#,
    ] {
        let bytes = raw.replace("[0]", &format!("[{token}]"));
        assert!(
            matches!(Case::parse(bytes.as_bytes()), Err(Error::InvalidCase)),
            "{token}"
        );
    }
}

#[test]
fn compact_mixed_tables_round_trip_every_owner() {
    // Compare the entire predicate with the literal source judgment. Resolve
    // closed definitions by looking up each variable in its lexical scope.
    // None is an original binder, retained on both sides of the comparison.
    fn check_expansion(compact: &Term, literal: &Term) {
        let mut pending = List::new();
        pending.push((compact, literal, List::<verum_common::Maybe<&Term>>::new()));
        while let Some((node, original, mut scope)) = pending.pop() {
            match (node, original) {
                (Term::Let { value, body }, _)
                    if matches!(value.as_ref(), Term::Data { .. } | Term::Construct { .. }) =>
                {
                    scope.push(Some(value.as_ref()));
                    pending.push((body, original, scope));
                }
                (Term::Var(i), _) => {
                    let mut binders = scope.iter().rev();
                    let kept = binders.by_ref().take(*i).filter(|b| b.is_none()).count();
                    match binders.next().expect("closed predicate") {
                        Some(definition) => assert_eq!(*definition, original),
                        None => assert_eq!(original, &Term::var(kept)),
                    }
                }
                (Term::Lam(a, b), Term::Lam(c, d))
                | (Term::Let { value: a, body: b }, Term::Let { value: c, body: d }) => {
                    pending.push((a, c, scope.clone()));
                    scope.push(None);
                    pending.push((b, d, scope));
                }
                (
                    Term::Induct {
                        scrutinee: a,
                        motive: b,
                        cases,
                    },
                    Term::Induct {
                        scrutinee: c,
                        motive: d,
                        cases: arms,
                    },
                ) => {
                    assert_eq!(cases.len(), arms.len());
                    pending.push((a, c, scope.clone()));
                    pending.push((b, d, scope.clone()));
                    for (case, arm) in cases.iter().zip(arms) {
                        pending.push((case, arm, scope.clone()));
                    }
                }
                _ => assert_eq!(node, original),
            }
        }
    }

    fn binding(term: &mut Term) -> (&mut Term, &mut Term) {
        let Term::Let { value, body } = term else {
            panic!("expected let")
        };
        (value, body)
    }

    // Select the observation lookup, leaving the decision column untouched.
    fn observation(predicate: &mut Term) -> &mut [Term] {
        let (_, body) = binding(predicate);
        let Term::Lam(_, contract) = body else {
            panic!("owner")
        };
        let Term::Induct { cases, .. } = contract.as_mut() else {
            panic!("contract")
        };
        let (mut local, _) = binding(&mut cases[1]);
        for _ in 0..3 {
            local = binding(local).1;
        }
        let Term::Induct { scrutinee, .. } = binding(local).0 else {
            panic!("comparison")
        };
        let mut lookup = scrutinee.as_mut();
        while let Term::Let { body, .. } = lookup {
            lookup = body.as_mut();
        }
        let Term::Induct { cases, .. } = lookup else {
            panic!("column")
        };
        cases.as_mut_slice()
    }

    let pair = pair();
    let mut event = owners(322);
    let outside = |i: u64| !(64..320).contains(&i) && i.is_multiple_of(2);
    for row in &mut event.candidates {
        if outside(row.id) {
            row.output[0] = 8;
        }
    }
    event.retained.retain(|id| !outside(*id));
    let plan = event.plan().unwrap();
    let checked = plan.review(&pair).unwrap();
    assert_eq!(checked.verdict(), &Verdict::Valid);
    let result = plan.compose(&pair, checked.manifest()).unwrap();
    assert_eq!(result.native().outcome, ReplayOutcome::Accepted);
    assert_eq!(result.shared_predicates(), 6);
    let judgment = result.judgment();
    let Term::Let { value, .. } = &judgment.statement else {
        panic!("dispatch")
    };
    let Term::Lam(_, dispatch) = value.as_ref() else {
        panic!("sum")
    };
    let Term::Induct { cases, .. } = dispatch.as_ref() else {
        panic!("predicates")
    };
    assert_eq!(cases.len(), 6);
    let mut proof = judgment.certificate.term.clone();
    let mut definition = &mut proof;
    for (index, predicate) in cases.iter().enumerate() {
        let evidence = plan.evidence(&pair, index).unwrap();
        assert_eq!(evidence.segment, checked.manifest().segments[index]);
        let original = evidence.report.judgment.unwrap();
        let Term::Let { value, .. } = &original.statement else {
            panic!("literal predicate")
        };
        check_expansion(predicate, value);
        let (value, body) = binding(definition);
        assert_eq!(&*value, predicate);
        let rows = observation(value);
        assert_eq!(rows.len(), if index == 5 { 2 } else { 64 });
        match index {
            0 => assert_eq!(&rows[..2], &[Term::var(1), Term::var(0)]),
            5 => assert!(rows.iter().all(|row| matches!(row, Term::Construct { .. }))),
            _ => assert!(rows.iter().all(|row| row == &Term::var(0))),
        }
        definition = body;
    }
    // Confuse two well-typed repeated values, then two distinct singletons.
    // Each mutation changes only one row on the proof side.
    for index in [0, 5] {
        let mut changed = judgment.clone();
        let mut definition = &mut changed.certificate.term;
        for _ in 0..index {
            definition = binding(definition).1;
        }
        let rows = observation(binding(definition).0);
        assert_ne!(rows[0], rows[1]);
        rows[0] = rows[1].clone();
        reject_native(&changed, "type_mismatch");
    }
}
