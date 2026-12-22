use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{
    SourceRequest,
    finite::{
        self,
        reachability::{self, Checked, Outcome},
    },
    replay,
    scoped::Error,
    sha256,
};

fn request(source: &str) -> SourceRequest {
    SourceRequest {
        profile: finite::PROFILE.into(),
        declaration: "t".into(),
        source: source.into(),
    }
}

fn verdict(judgment: &Judgment) -> ReplayOutcome {
    let report = admission::replay(&serde_json::to_vec(judgment).unwrap());
    assert!(report.is_consistent(), "{report:?}");
    report.outcome
}

fn checked(source: &str) -> Checked {
    let request = request(source);
    let original = replay(&serde_json::to_vec(&request).unwrap());
    assert_eq!(original.status, "verified", "{original:?}");
    let checked = reachability::check(&request).unwrap();
    assert_eq!(checked.source(), &original.source);
    assert_eq!(checked.source().sha256, sha256(source.as_bytes()));
    assert_eq!(
        checked.contract().statement,
        original.judgment.unwrap().statement
    );
    assert_eq!(verdict(checked.contract()), ReplayOutcome::Accepted);
    let proof = match checked.outcome() {
        Outcome::Unconditional => return checked,
        Outcome::Inconclusive { diagnostic } => panic!("{diagnostic:?}"),
        Outcome::Empty { proof, .. } | Outcome::Inhabited { proof, .. } => proof,
    };
    assert_ne!(proof.statement, checked.contract().statement);
    assert_eq!(verdict(proof), ReplayOutcome::Accepted);
    checked
}

fn bit(index: usize) -> Term {
    Term::Construct {
        data: Box::new(finite::boolean()),
        constructor: index,
        args: Default::default(),
    }
}

#[test]
fn helper_witness_contains_actual_arguments_in_order() {
    let evidence = checked(
        "fn is_valid(a:Bool,b:Bool)->Bool { a && !b } \
         fn t(a:Bool,b:Bool)->Bool requires is_valid(a,b) ensures result { a }",
    );
    let Outcome::Inhabited {
        arguments, proof, ..
    } = evidence.outcome()
    else {
        panic!("expected a checked tuple")
    };
    assert_eq!(arguments.as_slice(), &[bit(1), bit(0)]);
    let mut bad = proof.clone();
    let Term::Pair(first, _) = &mut bad.certificate.term else {
        panic!("expected a constructive sigma pair")
    };
    **first = bit(0);
    assert_eq!(verdict(&bad), ReplayOutcome::Rejected);
}

#[test]
fn empty_domain_requires_a_complete_independent_induction() {
    let evidence = checked("fn t(a:Bool)->Bool requires a && !a ensures result { false }");
    let Outcome::Empty { proof, .. } = evidence.outcome() else {
        panic!("contradictory precondition")
    };
    let mut bad = proof.clone();
    let Term::Let { body, .. } = &mut bad.certificate.term else {
        panic!()
    };
    let Term::Lam(_, induction) = body.as_mut() else {
        panic!()
    };
    let Term::Induct { cases, .. } = induction.as_mut() else {
        panic!()
    };
    cases[0] = Term::refl(bit(0));
    assert_eq!(verdict(&bad), ReplayOutcome::Rejected);
    assert!(matches!(
        checked(
            "fn is_valid(a:Bool,b:Bool)->Bool { a && !b && (a==b) } \
             fn t(a:Bool,b:Bool)->Bool requires is_valid(a,b) ensures result { a }"
        )
        .outcome(),
        Outcome::Empty { .. }
    ));
    // Relaxing the guard falsifies the original implication.
    assert!(matches!(
        reachability::check(&request(
            "fn t(a:Bool)->Bool requires a ensures result { false }"
        )),
        Err(Error::Rejected(_))
    ));
}

#[test]
fn absent_guard_differs_from_a_true_or_false_nullary_guard() {
    assert!(matches!(
        checked("fn t()->Bool ensures result { true }").outcome(),
        Outcome::Unconditional
    ));
    assert!(matches!(
        checked("fn t()->Bool requires true ensures result { true }").outcome(),
        Outcome::Inhabited { arguments, .. } if arguments.is_empty()
    ));
    assert!(matches!(
        checked("fn t()->Bool requires false ensures result { false }").outcome(),
        Outcome::Empty { .. }
    ));
}

#[test]
fn guard_calls_must_be_legal_before_their_results_can_be_used() {
    let legal = checked(
        "fn gated(x:Bool)->Bool requires x { x } \
         fn t(a:Bool)->Bool requires a && gated(a) ensures result { a }",
    );
    assert!(
        matches!(legal.outcome(), Outcome::Inhabited { arguments, .. }
        if arguments.as_slice() == [bit(1)])
    );
    let illegal = request(
        "fn gated(x:Bool)->Bool requires x { x } \
         fn t(a:Bool)->Bool requires gated(a) && a ensures result { a }",
    );
    assert!(matches!(
        reachability::check(&illegal),
        Err(Error::Rejected(_))
    ));
}

#[test]
fn witness_is_typed_by_the_declared_finite_carrier() {
    let evidence = checked(
        "type Phase is Ready | Waiting | Done; \
         fn done(x:Phase)->Bool { match x { Phase.Done => true, _ => false } } \
         fn t(x:Phase)->Bool requires done(x) ensures result { done(x) }",
    );
    let Outcome::Inhabited {
        arguments, proof, ..
    } = evidence.outcome()
    else {
        panic!()
    };
    assert!(matches!(
        arguments.as_slice(),
        [Term::Construct { constructor: 2, .. }]
    ));
    let mut bad = proof.clone();
    let Term::Pair(first, _) = &mut bad.certificate.term else {
        panic!()
    };
    **first = bit(1);
    assert_eq!(verdict(&bad), ReplayOutcome::Rejected);
}

#[test]
fn case_limit_is_neither_an_empty_guard_nor_a_counterexample() {
    let request = request(
        "fn t(a:Bool,b:Bool,c:Bool,d:Bool,e:Bool,f:Bool,g:Bool,h:Bool,\
              i:Bool,j:Bool,k:Bool,l:Bool,m:Bool)->Bool requires a ensures result { a }",
    );
    assert!(matches!(
        reachability::check(&request),
        Err(Error::Inconclusive {
            code: "finite_case_limit",
            ..
        })
    ));
}
