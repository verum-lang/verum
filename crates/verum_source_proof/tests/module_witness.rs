//! Cross-file dependent elimination must retain the producer's exact witness.
#![cfg(unix)]

use serde_json::json;
use std::path::Path;
use verum_common::List;
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};
use verum_source_proof::{PROFILE, modules};

fn bundle(consumer: &str, producer: &str) -> List<u8> {
    serde_json::to_vec(&json!({
        "schema": modules::REQUEST_SCHEMA,
        "profile": PROFILE,
        "root": "demo.test",
        "modules": [
            {"name":"demo.test","source":consumer},
            {"name":"demo.support","source":producer}
        ]
    }))
    .unwrap()
    .into()
}

fn check_pair(valid: &[u8], invalid: &[u8], failed_module: &str, parameters: usize) {
    assert_ne!(valid, invalid);
    let worker = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let review = modules::review(worker, valid)
        .unwrap_or_else(|failure| panic!("review failed: {:?}", failure.diagnostic));
    let [producer, consumer] = review.evidence.as_slice() else {
        panic!("expected producer and consumer");
    };
    assert_eq!(producer.name.as_str(), "demo.support");
    assert_eq!(consumer.name.as_str(), "demo.test");
    // The import is a definition inside the proof. It contributes no
    // hypothesis to the proposition being approved.
    let mut statement = &consumer.judgment.statement;
    let mut proof = &consumer.judgment.certificate.term;
    for _ in 0..parameters {
        let (Term::Pi(domain, tail), Term::Lam(argument, body)) = (statement, proof) else {
            panic!("missing declared parameter");
        };
        assert_eq!(domain, argument);
        statement = tail;
        proof = body;
    }
    assert!(!matches!(statement, Term::Pi(..)));
    assert!(matches!(proof, Term::Let { .. }));
    let receipt = modules::replay(worker, worker, valid, &review.goal);
    assert_eq!(
        receipt.outcome(),
        ReplayOutcome::Accepted,
        "{:?}",
        receipt.diagnostic()
    );
    assert!(receipt.source_worker().installed.is_some());
    assert_eq!(receipt.native().len(), 2);
    assert!(receipt.native().iter().all(|report| {
        report.accepted
            && report.is_consistent()
            && report
                .worker
                .is_some_and(|worker| worker.installed.is_some())
    }));

    // First attempt fresh admission of the mutation. A stale digest alone
    // would not demonstrate that the new proof actually fails type checking.
    let failure = modules::review(worker, invalid)
        .err()
        .expect("the modified proof was admitted");
    assert_eq!(failure.diagnostic.code, "ill_typed_source");
    assert_eq!(failure.module.as_deref(), Some(failed_module));
    let stale = modules::replay(worker, worker, invalid, &review.goal);
    assert_ne!(stale.outcome(), ReplayOutcome::Accepted);
    assert!(stale.native().is_empty());
}

#[test]
fn imported_exists_eliminates_evidence_only_at_the_paired_index() {
    let producer = r#"
public theorem build_pair(X:Type,P:fn(X)->Type,x:X,h:P(x)): exists z:X. P(z)
proof = (x,h);"#;
    let consumer = r#"
mount demo.support.build_pair as pack_witness;
public theorem take_pair(
    X:Type,P:fn(X)->Type,x:X,y:X,h:P(x),R:Type,
    eliminate:fn<z:meta X>(P(z))->R
): R
proof {
    have packed: exists z:X. P(z) by exact(pack_witness(X,P,x,h));
    obtain (found,witness_at) from packed;
    exact(eliminate(found,witness_at));
}"#;
    let wrong = consumer.replace("eliminate(found,witness_at)", "eliminate(y,witness_at)");
    check_pair(
        &bundle(consumer, producer),
        &bundle(&wrong, producer),
        "demo.test",
        7,
    );
}

#[test]
fn gst_left_inverse_transports_a_dependent_label_property_across_files() {
    // T6158 supplies an equality of labels, without a cardinality assumption.
    // Only the producer changes in the negative control.
    let producer = include_str!("gst_address/injective.vr");
    let consumer = r#"
mount demo.support.left_inverse_injective as project_labels;
public theorem transport_label(
    label:Type,address:Type,
    encode:fn(label)->address,decode:fn(address)->label,
    reads:fn<i:meta label>()->Path<label>(decode(encode(i)),i),
    x:label,y:label,collision:Path<address>(encode(x),encode(y)),
    P:fn(label)->Type,h:P(x)
): P(y)
proof {
    have equality: x == y by exact(project_labels(label,address,encode,decode,reads,x,y,collision));
    rewrite < (equality);
    exact(h);
}"#;
    let missing_step = producer.replace("rewrite(collision); ", "");
    check_pair(
        &bundle(consumer, producer),
        &bundle(consumer, &missing_step),
        "demo.support",
        10,
    );
}
