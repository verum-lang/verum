//! External four-input contract. The first conjunct is missing from the body.
use super::*;

const OMIT: &str = "@verify(formal)\nfn join_check(a: Bool, b: Bool, c: Bool, d: Bool) -> Bool\n    ensures (result) == ((a || b) && (c || d))\n{ c || d }";
const SOURCE_PIN: &str = "d1f63af70ae67661eb9af86721c4fb71569f11814ba0ce974eff890c80cfbef8";
const GOAL_PIN: &str = "d5b8888db8ac8af8f2fff38fcf732d6a19d54289bfb5f3254b7be973903f1e63";
const POINT_JUDGMENT_PIN: &str = "cc8c2b6ac1883184952a61ef695064f028bf20540c211f40e765d492baa16b30";
const FIRST: &[bool] = &[false, false, false, true];
const OTHER: &[bool] = &[false, false, true, false];
const HOLDS: &[bool] = &[false, true, false, true];

fn bytes(value: &impl serde::Serialize) -> verum_common::List<u8> {
    let mut raw: verum_common::List<u8> = serde_json::to_vec(value).unwrap().into();
    raw.push(b'\n');
    raw
}

// Independent syntax and byte pins established before calling the producer.
fn reviewed() -> Approved {
    let b = Term::Data {
        name: "verum-source-finite/1:Bool".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [DataConstructor::from(vec![]), DataConstructor::from(vec![])].into(),
    };
    let bit = |constructor| Term::Construct {
        data: Box::new(b.clone()),
        constructor,
        args: [].into(),
    };
    let choose = |test, yes, no| Term::Induct {
        scrutinee: Box::new(test),
        motive: Box::new(Term::lam(b.clone(), b.clone())),
        cases: [no, yes].into(),
    };
    let v = Term::var;
    let left = choose(v(4), bit(1), v(3));
    let right = choose(v(2), bit(1), v(1));
    let rhs = choose(left, right, bit(0));
    let equation = choose(v(0), rhs.clone(), choose(rhs, bit(0), bit(1)));
    let post = Term::Let {
        value: Box::new(choose(v(1), bit(1), v(0))),
        body: Box::new(choose(bit(1), equation, bit(0))),
    };
    let mut predicate = choose(bit(1), post, bit(1));
    let applied = [3, 2, 1, 0].into_iter().map(v).fold(v(4), Term::app);
    let mut conclusion = Term::id_ty(b.clone(), applied, bit(1));
    for _ in 0..4 {
        predicate = Term::lam(b.clone(), predicate);
        conclusion = Term::pi(b.clone(), conclusion);
    }
    let root = Term::Let {
        value: Box::new(predicate),
        body: Box::new(conclusion),
    };
    assert_eq!(sha256(bytes(&root).as_slice()), GOAL_PIN);
    Approved::prepare(&request(OMIT), SOURCE_PIN, "join_check", &root).unwrap()
}

#[test]
fn complete_assignment_agrees_with_the_independent_point_and_the_finite_search() {
    let contract = reviewed();
    for row in [&FIRST[..3], &[][..], &[false; 5][..]] {
        assert!(matches!(
            contract.false_at(row),
            Err(BindingError::Assignment)
        ));
    }
    let point = contract.false_at(FIRST).unwrap();
    assert_eq!(point.arguments(), FIRST);
    assert_eq!(point.contract().source().sha256, SOURCE_PIN);
    let candidate = bytes(&point.candidate());
    assert_eq!(sha256(candidate.as_slice()), POINT_JUDGMENT_PIN);
    assert_eq!(
        admission::replay(candidate.as_slice()).outcome,
        ReplayOutcome::Accepted
    );
    let searched = formal_bool::check(&request(OMIT))
        .unwrap()
        .counterexample
        .unwrap();
    assert_eq!(bytes(&searched.judgment), candidate);
}

#[test]
fn two_valid_witnesses_with_identical_proof_terms_cannot_exchange_roots() {
    let contract = reviewed();
    let point = contract.false_at(FIRST).unwrap();
    let other = contract.false_at(OTHER).unwrap();
    let first = point.candidate();
    let second = other.candidate();
    assert_eq!(first.certificate.term, second.certificate.term);
    assert_ne!(point.statement(), other.statement());
    let raw = bytes(&second);
    assert_eq!(
        admission::replay(raw.as_slice()).outcome,
        ReplayOutcome::Accepted
    );
    let absent = std::path::Path::new("absent-bool-worker");
    for refusal in [
        point.replay_supervised(absent, raw.as_slice(), Default::default()),
        contract.replay_supervised(absent, raw.as_slice(), Default::default()),
    ] {
        assert_eq!(refusal.outcome, ReplayOutcome::Rejected);
        assert!(refusal.worker.is_none());
        assert_eq!(refusal.diagnostic.unwrap().code, "projection_mismatch");
    }
}

#[test]
#[cfg(unix)]
fn worker_replays_the_selected_point_even_when_another_witness_exists() {
    let contract = reviewed();
    let worker = std::env::var_os("VERUM_NATIVE_WORKER")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_verum-source-replay").into());
    for (args, expected) in [
        (OTHER, ReplayOutcome::Accepted),
        (HOLDS, ReplayOutcome::Rejected),
    ] {
        let point = contract.false_at(args).unwrap();
        let raw = bytes(&point.candidate());
        let report = point.replay_supervised(&worker, raw.as_slice(), Default::default());
        assert_eq!(report.outcome, expected, "{report:?}");
        assert!(report.worker.unwrap().installed.is_some());
        if expected == ReplayOutcome::Rejected {
            let diagnostic = report.diagnostic.unwrap();
            assert_eq!(diagnostic.stage, "substitution");
            assert_eq!(diagnostic.code, "type_mismatch");
        }
    }
}
