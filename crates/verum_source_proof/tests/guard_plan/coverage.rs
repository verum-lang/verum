//! Complete mathematical projections and independently supervised symbolic
//! guards. Use the original unchanged source fixture in the parent test.
use super::SOURCE;
use std::path::Path;
use verum_common::{List, Text};
use verum_proof::{
    admission::ReplayOutcome,
    difference::{
        Evidence::{self, Cycle, Model},
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::{Case, Request},
    difference_branch_load as wire,
};
use verum_source_proof::{
    finite::implication::ordered::Obligation,
    guard_intent::plan::{
        coverage::{
            Approved,
            Client::{self, *},
            Failure, Review, Status, Submission, Worker,
        },
        difference::{
            affine::{
                Definition, Query as A,
                conditional::{Query as S, Scope::All, Split},
            },
            symbolic::{
                Arm::{Direct, Else, Then},
                Complete,
                Query::{Domain, Violation},
            },
        },
        file::{FilePlan, Scope},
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
fn pin(source: &str, scope: Scope<'_>) -> Text {
    let mut bytes = serde_json::to_vec(&FilePlan::prepare(source, scope).unwrap()).unwrap();
    bytes.push(b'\n');
    sha256(&bytes).into()
}

fn packet(out: &mut List<u8>, req: Request<'_>, proofs: &[Evidence<'_>]) {
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    out.extend_from_slice(&serde_json::to_vec(&wire::packet(req, &cases)).unwrap());
    out.push(b'\n');
}

fn evidence(review: &Review<'_>) -> [List<u8>; 7] {
    let mut bundles: [List<u8>; 7] = std::array::from_fn(|_| List::new());
    let file = FilePlan::prepare(SOURCE, Scope::WholeFile).unwrap();
    let f: Box<[_]> = file.selections().collect();
    let a = Complete::from_selection(f[0]).unwrap();
    for key in a.selectors() {
        let mut emit = |query, proofs: &[Evidence<'_>]| {
            a.with_request(key, query, |r| packet(&mut bundles[0], r, proofs))
                .unwrap()
        };
        emit(Domain, &[Model(&[0, 7, 9, 9, 1, -19])]);
        let h = Cycle(&[F(9), F(11)]);
        let t = Cycle(&[F(10), F(11)]);
        let less = Cycle(&[F(11), R(8)]);
        let greater = Cycle(&[F(11), F(8)]);
        match key.slot {
            0 => {
                emit(Violation(Then), &[h, t, h, t]);
                emit(
                    Violation(Else),
                    &[less, less, less, less, greater, greater, greater, greater],
                );
            }
            1 => {
                emit(
                    Violation(Then),
                    &[Cycle(&[F(13), R(8)]), Cycle(&[F(13), F(8)])],
                );
                let absent = Cycle(&[F(9), F(10)]);
                let expired = Cycle(&[F(9), F(11)]);
                emit(Violation(Else), &[absent, expired, absent, expired]);
            }
            2 => {
                emit(Violation(Then), &[Cycle(&[F(11), R(8)])]);
                emit(Violation(Else), &[Cycle(&[F(10), R(8)]); 2]);
            }
            _ => panic!("extra slot"),
        }
    }

    let deadline = Definition::from_selection(f[1]).unwrap();
    for part in 0..3 {
        let check = deadline.projection(0, part).unwrap();
        bundles[1].extend_from_slice(check.trace());
        bundles[1].push(b'\n');
        check
            .with_request(A::Domain, |r| packet(&mut bundles[1], r, &[Model(&[0, 1])]))
            .unwrap();
        check
            .with_request(A::Violation, |r| match part {
                0 => packet(&mut bundles[1], r, &[Cycle(&[F(4)]); 2]),
                1 => packet(&mut bundles[1], r, &[Cycle(&[F(2), F(4)])]),
                _ => packet(&mut bundles[1], r, &[Cycle(&[F(3), F(4)])]),
            })
            .unwrap();
    }
    for slot in 0..3 {
        let obligation = Obligation::from_selection(f[2], slot, 0).unwrap();
        let proof = obligation.produce().unwrap();
        let target = slot + 2;
        bundles[target].extend_from_slice(review.guard_header(target).unwrap());
        bundles[target].extend_from_slice(&serde_json::to_vec(&proof).unwrap());
        bundles[target].push(b'\n');
    }

    let renew = Split::from_selection(f[3], All).unwrap();
    let mut issue = |slot, query, proofs: &[Evidence<'_>]| {
        renew
            .with_request(slot, query, |r| packet(&mut bundles[5], r, proofs))
            .unwrap()
    };
    let model = Model(&[1, 7, 1, 10, 7, 1, 10, 2]);
    issue(0, S::Domain, &[model]);
    issue(0, S::Violation(Then), &[Cycle(&[F(16)]); 2]);
    issue(
        0,
        S::Inactive(Else),
        &[
            Cycle(&[F(8), F(9)]),
            Cycle(&[F(8), R(10)]),
            Cycle(&[F(8), F(10)]),
            Cycle(&[F(8), R(11)]),
            Cycle(&[F(8), F(11)]),
            Cycle(&[F(8), F(12)]),
        ],
    );
    issue(1, S::Domain, &[model]);
    issue(
        1,
        S::Inactive(Then),
        &[
            Cycle(&[F(12), F(8)]),
            Cycle(&[F(12), R(9)]),
            Cycle(&[F(12), F(9)]),
            Cycle(&[F(12), R(10)]),
            Cycle(&[F(12), F(10)]),
            Cycle(&[F(12), F(11)]),
        ],
    );
    issue(1, S::Violation(Else), &[Cycle(&[F(10)]); 72]);

    let release = Complete::from_selection(f[4]).unwrap();
    for key in release.selectors() {
        release
            .with_request(key, Domain, |r| {
                packet(&mut bundles[6], r, &[Model(&[42, -1])])
            })
            .unwrap();
        release
            .with_request(key, Violation(Direct), |r| {
                if key.component == 0 {
                    packet(
                        &mut bundles[6],
                        r,
                        &[Cycle(&[R(2), F(3)]), Cycle(&[F(2), F(3)])],
                    )
                } else {
                    packet(&mut bundles[6], r, &[Cycle(&[F(3), R(2), F(0)])])
                }
            })
            .unwrap();
    }
    bundles
}

fn submitted<'a>(review: &'a Review<'_>, input: &'a [List<u8>]) -> Box<[Submission<'a>]> {
    review
        .targets()
        .zip(input)
        .map(|(t, p)| Submission {
            target_sha256: t.target_sha256.as_str(),
            evidence: Some(p.as_slice()),
        })
        .collect()
}

#[test]
fn a_coverage_plan_needs_every_source_declaration_and_component() {
    let ordered = NAMES.map(|(n, _)| n);
    let only = pin(SOURCE, Scope::Only(&ordered));
    assert!(matches!(
        Approved::whole(SOURCE, &only),
        Err(Failure::FilePin)
    ));
    let p = pin(SOURCE, Scope::WholeFile);
    let source = Approved::whole(SOURCE, &p).unwrap();
    assert!(matches!(
        Approved::whole(&format!("{SOURCE}\n"), &p),
        Err(Failure::FilePin)
    ));
    assert!(matches!(source.prepare(&NAMES[..4]), Err(Failure::Count)));
    let mut wrong = NAMES;
    wrong.swap(1, 2);
    assert!(matches!(
        source.prepare(&wrong),
        Err(Failure::DeclarationOrder)
    ));
    let mut wrong = NAMES;
    wrong[3].1 = Symbolic;
    assert!(matches!(source.prepare(&wrong), Err(Failure::Unsupported)));
    let review = source.prepare(&NAMES).unwrap();
    assert_eq!(review.targets().len(), 7);
    assert_eq!(
        review.targets().map(|t| t.selectors.len()).sum::<usize>(),
        13
    );
    let empty: Box<[_]> = review
        .targets()
        .map(|t| Submission {
            target_sha256: t.target_sha256.as_str(),
            evidence: None,
        })
        .collect();
    let audit = review.replay(&empty, None).unwrap();
    assert_eq!(
        (
            audit.expected_components,
            audit.offered_streams,
            audit.guard_accepted,
            audit.int_clear
        ),
        (13, 0, 0, 0)
    );
    assert!(
        audit
            .records
            .iter()
            .all(|r| matches!(r.status, Status::Missing))
    );
}

#[test]
fn no_receipt_promotion_or_implicit_worker() {
    let source = Approved::whole(SOURCE, &pin(SOURCE, Scope::WholeFile)).unwrap();
    let review = source.prepare(&NAMES).unwrap();
    let data = evidence(&review);
    let mut sent = submitted(&review, &data);
    let audit = review.replay(&sent, None).unwrap();
    assert_eq!(
        (
            audit.int_components_replayed,
            audit.int_clear,
            audit.guard_accepted
        ),
        (10, 10, 0)
    );
    assert!(matches!(audit.records[2].status, Status::NoWorker));
    assert!(matches!(
        review.replay(&sent[..6], None),
        Err(Failure::Count)
    ));
    sent.swap(0, 6);
    assert!(matches!(
        review.replay(&sent, None),
        Err(Failure::Target(0))
    ));
    sent.swap(0, 6);
    sent[0].evidence = Some(b"{\"outcome\":\"NoViolationInDomain\"}\n");
    sent[1].evidence = Some(data[6].as_slice());
    sent[2].evidence = Some(data[3].as_slice());
    sent[5].evidence = None;
    let audit = review.replay(&sent, None).unwrap();
    assert_eq!(
        (
            audit.int_components_replayed,
            audit.int_clear,
            audit.guard_accepted
        ),
        (2, 2, 0)
    );
    for i in 0..3 {
        assert!(matches!(audit.records[i].status, Status::Refused(_)));
    }
    assert!(matches!(audit.records[5].status, Status::Missing));
}

#[test]
fn empty_domain_counts_separately_and_an_edited_source_cannot_reuse_packets() {
    // Keep the same two postconditions. Make the release domain contradictory.
    let changed = SOURCE.replace(
        "cur_fence >= 0 && cur_fence <= 1000000000",
        "cur_fence >= 1 && cur_fence <= 0",
    );
    let source = Approved::whole(&changed, &pin(&changed, Scope::WholeFile)).unwrap();
    let review = source.prepare(&NAMES).unwrap();
    let file = FilePlan::prepare(&changed, Scope::WholeFile).unwrap();
    let release = Complete::from_selection(file.selections().nth(4).unwrap()).unwrap();
    let mut proof = List::new();
    for key in release.selectors() {
        release
            .with_request(key, Domain, |r| {
                packet(&mut proof, r, &[Cycle(&[F(0), F(1)])])
            })
            .unwrap();
    }
    let mut sent: Box<[_]> = review
        .targets()
        .map(|t| Submission {
            target_sha256: t.target_sha256.as_str(),
            evidence: None,
        })
        .collect();
    sent[6].evidence = Some(proof.as_slice());
    let audit = review.replay(&sent, None).unwrap();
    assert_eq!(
        (
            audit.int_clear,
            audit.int_excluded,
            audit.int_components_replayed
        ),
        (0, 2, 2)
    );
    let original = Approved::whole(SOURCE, &pin(SOURCE, Scope::WholeFile)).unwrap();
    let full = original.prepare(&NAMES).unwrap();
    assert!(matches!(full.replay(&sent, None), Err(Failure::Target(_))));
    let mut copied: Box<[_]> = full
        .targets()
        .map(|t| Submission {
            target_sha256: t.target_sha256.as_str(),
            evidence: None,
        })
        .collect();
    copied[6].evidence = Some(proof.as_slice());
    let denied = full.replay(&copied, None).unwrap();
    assert_eq!(denied.int_components_replayed, 0);
    assert!(matches!(denied.records[6].status, Status::Refused(_)));
}

#[test]
#[ignore = "requires an independently approved VERUM_NATIVE_WORKER and VERUM_NATIVE_SHA256"]
fn native_acceptance_is_tied_to_the_exact_closed_type() {
    let path = std::env::var_os("VERUM_NATIVE_WORKER").expect("approved worker");
    let pin_worker = std::env::var("VERUM_NATIVE_SHA256").expect("approved SHA-256");
    let worker = Worker {
        path: Path::new(&path),
        sha256: pin_worker.as_str(),
    };
    let source = Approved::whole(SOURCE, &pin(SOURCE, Scope::WholeFile)).unwrap();
    let review = source.prepare(&NAMES).unwrap();
    let mut data = evidence(&review);
    let audit = review
        .replay(&submitted(&review, &data), Some(worker))
        .unwrap();
    assert_eq!(
        (
            audit.expected_components,
            audit.int_clear,
            audit.guard_accepted
        ),
        (13, 10, 3)
    );
    for i in 2..5 {
        let Status::Native { report, .. } = &audit.records[i].status else {
            panic!("missing native replay")
        };
        assert_eq!(report.outcome, ReplayOutcome::Accepted);
        assert!(report.worker.unwrap().installed.is_some());
    }
    // Preserve the exact first header but substitute another valid judgment.
    let mut swap = List::from(review.guard_header(2).unwrap());
    swap.extend_from_slice(&data[3].as_slice()[review.guard_header(3).unwrap().len()..]);
    data[2] = swap;
    let mut sent = submitted(&review, &data);
    for (i, item) in sent.iter_mut().enumerate() {
        if i != 2 {
            item.evidence = None;
        }
    }
    let denied = review.replay(&sent, Some(worker)).unwrap();
    assert_eq!(denied.guard_accepted, 0);
    let Status::Native { report, .. } = &denied.records[2].status else {
        panic!("missing diagnostic")
    };
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    assert_eq!(
        report.diagnostic.as_ref().unwrap().code,
        "projection_mismatch"
    );
    assert!(report.worker.is_none());
    let changed = Worker {
        sha256: "",
        ..worker
    };
    let denied = review.replay(&sent, Some(changed)).unwrap();
    assert!(matches!(
        denied.records[2].status,
        Status::Refused(Failure::WorkerPin)
    ));
}

#[test]
fn counterexample_does_not_cover_a_missing_tail_or_clear_a_group() {
    let src = SOURCE.replace("\n    cur_fence\n}\n", "\n    0\n}\n");
    assert_ne!(src, SOURCE);
    let approved = Approved::whole(&src, &pin(&src, Scope::WholeFile)).unwrap();
    let review = approved.prepare(&NAMES).unwrap();
    let sender = FilePlan::prepare(&src, Scope::WholeFile).unwrap();
    let release = Complete::from_selection(sender.selections().nth(4).unwrap()).unwrap();
    let mut proof = List::new();
    for key in release.selectors() {
        release
            .with_request(key, Domain, |r| packet(&mut proof, r, &[Model(&[42, -1])]))
            .unwrap();
        release
            .with_request(key, Violation(Direct), |r| {
                if key.component == 0 {
                    packet(
                        &mut proof,
                        r,
                        &[Model(&[42, 0]), Cycle(&[F(3), F(0), F(2)])],
                    )
                } else {
                    packet(&mut proof, r, &[Cycle(&[F(3), R(2)])])
                }
            })
            .unwrap();
    }
    let mut sent: Box<[_]> = review
        .targets()
        .map(|t| Submission {
            target_sha256: t.target_sha256.as_str(),
            evidence: None,
        })
        .collect();
    sent[6].evidence = Some(proof.as_slice());
    let audit = review.replay(&sent, None).unwrap();
    assert_eq!(
        (
            audit.int_refuted_streams,
            audit.int_clear,
            audit.int_components_replayed
        ),
        (1, 0, 2)
    );
    assert!(matches!(
        audit.records[6].status,
        Status::Counterexample {
            slot: 0,
            component: 0,
            arm: Direct
        }
    ));
    sent[6].evidence = Some(&proof.as_slice()[..proof.len() - 1]);
    let audit = review.replay(&sent, None).unwrap();
    assert!(matches!(
        audit.records[6].status,
        Status::Refused(Failure::Packet)
    ));
    assert_eq!(audit.int_components_replayed, 0);
}

// One correct native proof can be paired with an incorrect occurrence.
// Change a single physical span, keeping the approved hash, slot,
// component ID, declaration and original proof bytes.
#[test]
fn mixed_review_checks_the_guard_span_before_requesting_a_worker() {
    let file = FilePlan::prepare(SOURCE, Scope::WholeFile).unwrap();
    let owner = Approved::whole(SOURCE, &pin(SOURCE, Scope::WholeFile)).unwrap();
    let review = owner.prepare(&NAMES).unwrap();
    let data = evidence(&review);
    let mut sent = submitted(&review, &data);
    let header = review.guard_header(2).unwrap();
    let proof = data[2].strip_prefix(header).unwrap();
    assert_eq!(
        verum_proof::admission::replay(proof).outcome,
        ReplayOutcome::Accepted
    );
    let before = review.replay(&sent, None).unwrap();
    assert!(matches!(before.records[2].status, Status::NoWorker));
    let member = |slot: usize| {
        let span = &file.plans()[2].ensures[slot].conjuncts[0].formula.span;
        format!(
            "\"component_span\":{}",
            serde_json::to_string(span).unwrap()
        )
    };
    let moved = std::str::from_utf8(header)
        .unwrap()
        .replacen(&member(0), &member(1), 1);
    assert_ne!(moved.as_bytes(), header);
    let mut packet = List::from(moved.as_bytes());
    packet.extend_from_slice(proof);
    sent[2].evidence = Some(&packet);
    let after = review.replay(&sent, None).unwrap();
    assert!(matches!(
        after.records[2].status,
        Status::Refused(Failure::Packet)
    ));
    assert_eq!(after.int_clear, 10);
    assert_eq!(after.guard_accepted, 0);
}

#[test]
fn mixed_review_checks_guard_premises_even_under_the_original_header() {
    let owner = Approved::whole(SOURCE, &pin(SOURCE, Scope::WholeFile)).unwrap();
    let review = owner.prepare(&NAMES).unwrap();
    let data = evidence(&review);
    let original = FilePlan::prepare(SOURCE, Scope::WholeFile).unwrap();
    let before = original.selections().nth(2).unwrap();
    let expected = Obligation::from_selection(before, 0, 0).unwrap();
    // The receiver checks a regular file's pin, then compares the exact
    // statement locally. No child process is needed for these mismatches.
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let hash = sha256(include_bytes!("../../Cargo.toml"));
    let worker = Worker {
        path: &fixture,
        sha256: &hash,
    };
    let requires = "cur_fence >= 0 && req_fence >= 0";
    for replacement in ["req_fence >= 0 && cur_fence >= 0", "cur_fence >= 0"] {
        let padded = format!("{replacement:width$}", width = requires.len());
        let source = SOURCE.replacen(requires, &padded, 1);
        let changed = FilePlan::prepare(&source, Scope::WholeFile).unwrap();
        let guard = changed.selections().nth(2).unwrap();
        assert_eq!(before.plan().ensures[0].span, guard.plan().ensures[0].span);
        assert_ne!(before.plan().input_domain, guard.plan().input_domain);
        let other = Obligation::from_selection(guard, 0, 0).unwrap();
        assert_ne!(expected.statement(), other.statement());
        let proof = serde_json::to_vec(&other.produce().unwrap()).unwrap();
        assert_eq!(
            verum_proof::admission::replay(&proof).outcome,
            ReplayOutcome::Accepted
        );
        let mut packet = List::from(review.guard_header(2).unwrap());
        packet.extend_from_slice(&proof);
        packet.push(b'\n');
        let mut sent = submitted(&review, &data);
        sent[2].evidence = Some(&packet);
        sent[3].evidence = None;
        sent[4].evidence = None;
        let audit = review.replay(&sent, Some(worker)).unwrap();
        let Status::Native { report, .. } = &audit.records[2].status else {
            panic!("expected a local statement check");
        };
        assert_eq!(report.outcome, ReplayOutcome::Rejected);
        assert_eq!(
            report.diagnostic.as_ref().unwrap().code,
            "projection_mismatch"
        );
        assert!(report.worker.is_none());
        assert_eq!((audit.int_clear, audit.guard_accepted), (10, 0));
    }
}

#[test]
fn mixed_review_checks_the_final_domain_rows_even_with_the_same_model() {
    use verum_proof::difference::Conclusion::Sat;
    let owner = Approved::whole(SOURCE, &pin(SOURCE, Scope::WholeFile)).unwrap();
    let review = owner.prepare(&NAMES).unwrap();
    let data = evidence(&review);
    let lines: List<_> = data[6].split_inclusive(|&b| b == b'\n').collect();
    assert_eq!(lines.len(), 4);
    let file = FilePlan::prepare(SOURCE, Scope::WholeFile).unwrap();
    let release = Complete::from_selection(file.selections().nth(4).unwrap()).unwrap();
    let key = release.selectors().last().unwrap();
    release
        .with_request(key, Domain, |request| {
            // The last Domain has just the lower and upper bounds. Keep the
            // original manifest and SAT model, including the unused result slot.
            let original = lines[2].strip_suffix(b"\n").unwrap();
            assert_eq!(wire::replay(request, original), Ok(Sat));
            let [lower, upper] = request.rows else {
                panic!("expected two bounds")
            };
            let rows = [*upper, *lower];
            for changed in [&rows[..], &rows[..1], &rows[1..]] {
                let other = Request {
                    rows: changed,
                    ..request
                };
                let mut fresh = List::new();
                packet(&mut fresh, other, &[Model(&[42, -1])]);
                let bytes = fresh.strip_suffix(b"\n").unwrap();
                assert_eq!(wire::replay(other, bytes), Ok(Sat));
                assert_eq!(
                    wire::replay(request, bytes),
                    Err(wire::Error::WrongInputOrEncoding)
                );
                let mut altered = List::new();
                for row in [lines[0], lines[1], fresh.as_slice(), lines[3]] {
                    altered.extend_from_slice(row);
                }
                let mut sent = submitted(&review, &data);
                sent[6].evidence = Some(&altered);
                let audit = review.replay(&sent, None).unwrap();
                assert!(matches!(
                    audit.records[6].status,
                    Status::Refused(Failure::Packet)
                ));
                // A refusal on the last leaf withholds credit from the entire stream.
                assert_eq!(
                    (
                        audit.expected_components,
                        audit.int_components_replayed,
                        audit.int_clear
                    ),
                    (13, 8, 8)
                );
            }
        })
        .unwrap();
}
