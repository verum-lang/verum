use verum_proof::admission::{self, ReplayOutcome};
use verum_proof::proof_checker::{DataConstructor, Level, Term};
use verum_source_proof::finite::formal_bool::{Approved, BindingError};
use verum_source_proof::{
    SourceRequest,
    finite::{self, formal_bool},
    replay,
    scoped::Error,
    sha256,
};

const SOURCE: &str = r"@verify(formal)
fn join_check(a: Bool, b: Bool, c: Bool) -> Bool
    ensures (result) == ((a || b) && c)
{ (a || b) && c }";

fn request(src: &str) -> SourceRequest {
    SourceRequest {
        profile: formal_bool::PROFILE.into(),
        declaration: "join_check".into(),
        source: src.into(),
    }
}

#[test]
fn all_eight_inputs_and_a_checked_counterexample_to_a_dropped_conjunct() {
    let original = formal_bool::check(&request(SOURCE)).unwrap();
    assert_eq!(original.source.sha256, sha256(SOURCE.as_bytes()));
    assert_eq!(original.implementation.semantics, formal_bool::PROFILE);
    assert_eq!(original.implementation.input_cases, 8);
    assert_eq!(original.native.outcome, ReplayOutcome::Accepted);
    assert!(admission::replay(&serde_json::to_vec(&original.candidate).unwrap()).accepted);
    assert!(original.counterexample.is_none());
    let changed = SOURCE.replace("{ (a || b) && c }", "{ c }");
    let bad = formal_bool::check(&request(&changed)).unwrap();
    assert_ne!(original.candidate.statement, bad.candidate.statement);
    assert_eq!(bad.native.outcome, ReplayOutcome::Rejected);
    let witness = bad.counterexample.unwrap();
    assert_eq!(witness.obligation.owner.sha256, sha256(changed.as_bytes()));
    assert_eq!(
        serde_json::to_value(&witness.arguments).unwrap(),
        serde_json::json!(["false", "false", "true"])
    );
    assert!(admission::replay(&serde_json::to_vec(&witness.judgment).unwrap()).accepted);
}

#[test]
fn attribute_types_and_equality_are_mandatory_and_finite_v1_is_unchanged() {
    for source in [
        SOURCE.replace("formal", "other"),
        SOURCE.replace("@verify(formal)", ""),
        SOURCE.replace("a: Bool", "a: Int"),
        SOURCE.replace("==", "!="),
        SOURCE.replace("== ((a || b) && c)", "== result"),
        SOURCE.replace("ensures", "requires false ensures"),
    ] {
        assert!(matches!(
            formal_bool::check(&request(&source)),
            Err(Error::Unsupported(_))
        ));
    }
    let mut old = request(SOURCE);
    old.profile = finite::PROFILE.into();
    assert!(matches!(
        formal_bool::check(&old),
        Err(Error::Unsupported(_))
    ));
    assert_eq!(
        replay(&serde_json::to_vec(&old).unwrap()).status,
        "unsupported"
    );
    old.source = SOURCE.replace("@verify(formal)", "");
    assert_eq!(
        replay(&serde_json::to_vec(&old).unwrap()).status,
        "verified"
    );
}

const IDENTITY: &str = r"@verify(formal)
fn join_check(a: Bool) -> Bool
    ensures result == a
{ a }";

// Construct the reviewed goal from the calculus, before asking the producer
// for anything. Bool has two nullary constructors in false, true order.
fn reviewed_identity() -> Term {
    let b = Term::Data {
        name: "verum-source-finite/1:Bool".into(),
        level: Level::Concrete(0),
        indices: Default::default(),
        constructors: [DataConstructor::from(vec![]), DataConstructor::from(vec![])].into(),
    };
    let bit = |constructor| Term::Construct {
        data: Box::new(b.clone()),
        constructor,
        args: Default::default(),
    };
    let branch = |test: Term, yes, no| Term::Induct {
        scrutinee: Box::new(test),
        motive: Box::new(Term::lam(b.clone(), b.clone())),
        cases: [no, yes].into(),
    };
    // Under the result binding, #0 is result and #1 is a.
    let equation = branch(
        Term::var(0),
        Term::var(1),
        branch(Term::var(1), bit(0), bit(1)),
    );
    let post = Term::Let {
        value: Box::new(Term::var(0)),
        body: Box::new(branch(bit(1), equation, bit(0))),
    };
    let predicate = Term::lam(b.clone(), branch(bit(1), post, bit(1)));
    Term::Let {
        value: Box::new(predicate),
        body: Box::new(Term::pi(
            b.clone(),
            Term::id_ty(b.clone(), Term::app(Term::var(1), Term::var(0)), bit(1)),
        )),
    }
}

#[test]
fn even_pinned_bytes_require_one_attribute_and_one_equation() {
    let root = reviewed_identity();
    for source in [
        format!("@inline\n{IDENTITY}"),
        format!("@verify(formal)\n{IDENTITY}"),
        IDENTITY.replace("ensures", "@ghost ensures"),
        IDENTITY.replace("{ a }", "{ @inline a }"),
        IDENTITY.replace("ensures result == a", ""),
        IDENTITY.replace("ensures", "ensures result == a ensures"),
    ] {
        let altered = request(&source);
        assert!(
            matches!(
                formal_bool::check(&altered),
                Err(Error::Unsupported(_) | Error::Rejected(_))
            ),
            "{source}"
        );
        assert!(
            matches!(
                Approved::prepare(&altered, &sha256(source.as_bytes()), "join_check", &root),
                Err(BindingError::Elaboration(
                    Error::Unsupported(_) | Error::Rejected(_)
                ))
            ),
            "{source}"
        );
    }
    let commented = format!("/* @inline */\n{IDENTITY}");
    Approved::prepare(
        &request(&commented),
        &sha256(commented.as_bytes()),
        "join_check",
        &root,
    )
    .unwrap();
}

#[test]
fn marker_rejects_a_discarded_strategy_separator_but_allows_trivia() {
    let root = reviewed_identity();
    for marker in ["@verify(formal,)", "@verify( formal /* ignored */ , )"] {
        let source = IDENTITY.replace("@verify(formal)", marker);
        let input = request(&source);
        assert!(matches!(
            formal_bool::check(&input),
            Err(Error::Unsupported(_) | Error::Rejected(_))
        ));
        assert!(matches!(
            Approved::prepare(&input, &sha256(source.as_bytes()), "join_check", &root),
            Err(BindingError::Elaboration(
                Error::Unsupported(_) | Error::Rejected(_)
            ))
        ));
    }
    let source = IDENTITY.replace("@verify(formal)", "@verify( /* @, */ formal )");
    Approved::prepare(
        &request(&source),
        &sha256(source.as_bytes()),
        "join_check",
        &root,
    )
    .unwrap();
}

#[test]
fn approved_source_and_statement_cannot_replace_each_other() {
    let root = reviewed_identity();
    let pin = sha256(IDENTITY.as_bytes());
    let approved = Approved::prepare(&request(IDENTITY), &pin, "join_check", &root).unwrap();
    assert_eq!(approved.source().sha256, pin);
    assert_eq!(approved.statement(), &root);
    // Unchanged interpretation, different bytes.
    let other = request(&format!("{IDENTITY}\n"));
    assert!(matches!(
        Approved::prepare(&other, &pin, "join_check", &root),
        Err(BindingError::Source)
    ));
    assert_eq!(
        formal_bool::check(&other).unwrap().candidate.statement,
        root
    );
    // The very same predicate can also have a different declaration name.
    let renamed = IDENTITY.replace("join_check", "another");
    let mut request_renamed = request(&renamed);
    request_renamed.declaration = "another".into();
    assert!(matches!(
        Approved::prepare(
            &request_renamed,
            &sha256(renamed.as_bytes()),
            "join_check",
            &root
        ),
        Err(BindingError::Declaration)
    ));
    // Even a fresh source pin cannot grant approval to another valid goal.
    let flipped = IDENTITY.replace("result == a", "a == result");
    assert!(matches!(
        Approved::prepare(
            &request(&flipped),
            &sha256(flipped.as_bytes()),
            "join_check",
            &root
        ),
        Err(BindingError::Statement)
    ));
    let foreign = formal_bool::check(&request(&flipped)).unwrap();
    assert_eq!(foreign.native.outcome, ReplayOutcome::Accepted);
    let refused = approved.replay_supervised(
        std::path::Path::new("absent-bool-worker"),
        &serde_json::to_vec(&foreign.candidate).unwrap(),
        Default::default(),
    );
    assert_eq!(refused.outcome, ReplayOutcome::Rejected);
    assert!(refused.worker.is_none());
    assert_eq!(refused.diagnostic.unwrap().code, "projection_mismatch");
}

#[test]
fn unchanged_proof_is_not_approval_for_a_convertible_statement() {
    let approved = Approved::prepare(
        &request(IDENTITY),
        &sha256(IDENTITY.as_bytes()),
        "join_check",
        &reviewed_identity(),
    )
    .unwrap();
    let mut j = formal_bool::check(&request(IDENTITY)).unwrap().candidate;
    assert_eq!(&j.statement, approved.statement());
    let original_term = j.certificate.term.clone();
    let refuse = |j: &admission::Judgment, code: &str| {
        assert_eq!(j.certificate.term, original_term);
        let report = approved.replay_supervised(
            std::path::Path::new("absent-bool-worker"),
            &serde_json::to_vec(j).unwrap(),
            Default::default(),
        );
        assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
        assert!(report.is_consistent() && report.worker.is_none());
        assert_eq!(report.diagnostic.unwrap().code, code);
    };
    j.statement = Term::Let {
        value: Box::new(j.statement),
        body: Box::new(Term::var(0)),
    };
    refuse(&j, "statement_mismatch");
    j.certificate.claimed_type = j.statement.clone();
    // Transparent let preserves provability but changes the intensional root.
    let alternate = admission::replay(&serde_json::to_vec(&j).unwrap());
    assert_eq!(alternate.outcome, ReplayOutcome::Accepted, "{alternate:?}");
    refuse(&j, "projection_mismatch");
}

#[test]
#[cfg(unix)]
fn approved_goal_requires_actual_worker_acceptance() {
    let approved = Approved::prepare(
        &request(IDENTITY),
        &sha256(IDENTITY.as_bytes()),
        "join_check",
        &reviewed_identity(),
    )
    .unwrap();
    let worker = std::env::var_os("VERUM_NATIVE_WORKER")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_verum-source-replay").into());
    let mut j = formal_bool::check(&request(IDENTITY)).unwrap().candidate;
    let run = |j: &admission::Judgment| {
        approved.replay_supervised(&worker, &serde_json::to_vec(j).unwrap(), Default::default())
    };
    let accepted = run(&j);
    assert_eq!(accepted.outcome, ReplayOutcome::Accepted, "{accepted:?}");
    assert!(accepted.worker.unwrap().installed.is_some());
    j.certificate.term = Term::universe(0);
    let refused = run(&j);
    assert_eq!(refused.outcome, ReplayOutcome::Rejected, "{refused:?}");
    assert!(refused.worker.unwrap().installed.is_some());
}

#[test]
fn freshly_pinned_headers_cannot_erase_types_or_duplicate_parameters() {
    let root = reviewed_identity();
    for source in [
        IDENTITY.replace("a: Bool", "a: Bool, a: Bool"),
        IDENTITY.replace("a: Bool", "a: Bool, result: Bool"),
        IDENTITY.replace("a: Bool", "a: Bool, spare: Int"),
        IDENTITY.replace("-> Bool", "-> Int"),
    ] {
        let input = request(&source);
        assert!(
            matches!(
                formal_bool::check(&input),
                Err(Error::Unsupported(_) | Error::Rejected(_))
            ),
            "{source}"
        );
        assert!(
            matches!(
                Approved::prepare(&input, &sha256(source.as_bytes()), "join_check", &root),
                Err(BindingError::Elaboration(
                    Error::Unsupported(_) | Error::Rejected(_)
                ))
            ),
            "{source}"
        );
    }
}

#[test]
fn both_profiles_are_fixed_before_starting_the_worker() {
    let root = reviewed_identity();
    let pin = sha256(IDENTITY.as_bytes());
    let mut input = request(IDENTITY);
    input.profile = finite::PROFILE.into();
    assert!(matches!(
        Approved::prepare(&input, &pin, "join_check", &root),
        Err(BindingError::Elaboration(Error::Unsupported(_)))
    ));
    input.profile = formal_bool::PROFILE.into();
    let approved = Approved::prepare(&input, &pin, "join_check", &root).unwrap();
    let mut j = formal_bool::check(&input).unwrap().candidate;
    j.profile = admission::EXTENSIONAL_PROFILE.into();
    let wrong_profile = approved.replay_supervised(
        std::path::Path::new("absent-bool-worker"),
        &serde_json::to_vec(&j).unwrap(),
        Default::default(),
    );
    assert_eq!(wrong_profile.outcome, ReplayOutcome::Unsupported);
    assert!(wrong_profile.worker.is_none());
    assert_eq!(
        wrong_profile.diagnostic.unwrap().code,
        "unsupported_profile"
    );
}

#[test]
fn replacing_only_the_true_branch_cannot_prove_the_approved_root() {
    let input = request(IDENTITY);
    let root = reviewed_identity();
    let approved =
        Approved::prepare(&input, &sha256(IDENTITY.as_bytes()), "join_check", &root).unwrap();
    let mut j = formal_bool::check(&input).unwrap().candidate;
    assert_eq!(
        admission::replay(&serde_json::to_vec(&j).unwrap()).outcome,
        ReplayOutcome::Accepted
    );
    // Alter only the true case of the closed induction. Both endpoints of
    // the approved equation and the first proof branch remain unchanged.
    let Term::Let { body, .. } = &mut j.certificate.term else {
        panic!("missing shared predicate")
    };
    let Term::Lam(_, induction) = body.as_mut() else {
        panic!("missing Bool input")
    };
    let Term::Induct { cases, .. } = induction.as_mut() else {
        panic!("missing Bool induction")
    };
    let [_, Term::Refl(bit)] = cases.as_mut_slice() else {
        panic!("expected a reflexivity proof at the second constructor")
    };
    let Term::Construct { constructor, .. } = bit.as_mut() else {
        panic!("missing Bool constructor")
    };
    assert_eq!(*constructor, 1);
    *constructor = 0;
    assert_eq!(&j.statement, approved.statement());
    assert_eq!(j.certificate.claimed_type, root);
    let report = admission::replay(&serde_json::to_vec(&j).unwrap());
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    let diagnostic = report.diagnostic.unwrap();
    assert_eq!(diagnostic.stage, "substitution");
    assert_eq!(diagnostic.code, "type_mismatch");
}

#[path = "formal_bool/false_at.rs"]
mod false_at;
