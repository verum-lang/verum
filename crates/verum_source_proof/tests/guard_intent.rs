use verum_proof::admission::{self, ReplayOutcome};
use verum_proof::proof_checker::Term;
use verum_proof::projection::{
    Atom::{Equal, Proposition},
    Projection, ProjectionError,
};
use verum_source_proof::finite::implication::Obligation;
use verum_source_proof::guard_intent::{Error, Predicate, Primitive, extract};

const GUARD: &str = r#"
@verify(formal)
fn guard(present: Bool, owner: Int, epoch: Int, deadline: Int, caller: Int, request: Int, now: Int) -> Bool
    requires epoch >= 0 && request >= 0 && now >= 0 && deadline >= 0
    ensures (request != epoch) -> !result
    ensures (now >= deadline) -> !result
    ensures (!present || caller != owner) -> !result
{
    present && owner == caller && epoch == request && now < deadline
}
"#;

#[test]
fn binds_the_full_source_but_only_projects_the_selected_goal() {
    let i = extract(GUARD, "guard", 0).unwrap();
    assert_eq!(i.clause_count, 3);
    assert_eq!(i.parameters.len(), 7);
    assert_eq!(i.parameters[0].1, Primitive::Bool);
    assert_eq!(i.denied, (5, 2));
    assert_eq!(i.premises[0].1, Predicate::Nonnegative(2));
    assert_eq!(i.factors[2].1, Predicate::Equal(2, 5));
    assert_eq!(i.factors[3].1, Predicate::Less(6, 3));
    let p = reviewed_projection();
    let j = p.produce().unwrap();
    i.check_binding(GUARD, &j.statement).unwrap();
    assert!(p.replay(&serde_json::to_vec(&j).unwrap()).unwrap().accepted);
    // A different valid abstract proof cannot bind this source.
    let other = Projection {
        denied: (0, 3),
        ..p
    }
    .produce()
    .unwrap();
    assert_eq!(
        i.check_binding(GUARD, &other.statement),
        Err(Error::ChangedRoot)
    );
    for n in [1, 2, 3] {
        assert!(extract(GUARD, "guard", n).is_err());
    }
}

#[test]
fn abstract_equality_is_insufficient_for_source_binding() {
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed.abstract_statement().unwrap();
    for changed in [
        GUARD.replace("now < deadline", "deadline < now"),
        GUARD.replace("epoch >= 0 && request >= 0", "request >= 0 && epoch >= 0"),
        GUARD.replace("request != epoch", "!(request == epoch)"),
        GUARD.replace("caller != owner", "request != owner"),
    ] {
        assert_eq!(
            extract(&changed, "guard", 0)
                .unwrap()
                .abstract_statement()
                .unwrap(),
            root
        );
        assert_eq!(
            reviewed.check_binding(&changed, &root),
            Err(Error::ChangedContext)
        );
    }
    let mut changed = reviewed.clone();
    changed.clause_span.start += 1;
    assert_eq!(
        changed.check_binding(GUARD, &root),
        Err(Error::ChangedContext)
    );
    changed = reviewed.clone();
    changed.checker = "foreign".into();
    assert_eq!(
        changed.check_binding(GUARD, &root),
        Err(Error::ChangedContext)
    );
}

#[test]
fn unsupported_inputs_never_yield_a_closed_guard_intent() {
    for (old, new) in [
        ("request: Int", "request: Unresolved"),
        ("request: Int", "request: Bool"),
        ("present: Bool", "result: Bool"),
        ("epoch >= 0", "epoch >= 1"),
        ("epoch >= 0", "trusted(epoch)"),
        ("epoch == request", "epoch == external"),
        ("epoch == request", "compare(epoch, request)"),
        ("caller != owner", "caller != unknown"),
        ("-> !result", "-> !present"),
        ("@verify(formal)", "@verify(runtime)"),
        (
            "requires epoch",
            "@ghost(extra: Int = epoch) requires epoch",
        ),
    ] {
        assert!(
            extract(&GUARD.replace(old, new), "guard", 0).is_err(),
            "{new}"
        );
    }
    for extra in [
        "mount other.helpers;",
        "type Wrapper is (Int);",
        "@verify(formal) fn extra(x: Int) -> Int;",
        "@verify(formal) fn guard(x: Int) -> Bool { x == x }",
    ] {
        assert!(
            extract(&format!("{extra}\n{GUARD}"), "guard", 0).is_err(),
            "{extra}"
        );
    }
}

#[test]
fn comments_and_ordinary_names_are_not_modifiers() {
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed.abstract_statement().unwrap();
    for source in [
        GUARD.replace("@verify(formal)", "@verify(/* ghost */ formal) // ghost fn"),
        GUARD.replace(
            "requires epoch",
            "/* @ghost(extra: Int = epoch) */ requires epoch",
        ),
        GUARD.replace("epoch: Int", "/* 1 * */ epoch: /* async */ Int"),
        GUARD.replace("owner", "ghost"),
        GUARD.replace("fn guard", "public fn guard"),
    ] {
        let intent = extract(&source, "guard", 0).unwrap();
        assert_eq!(intent.abstract_statement().unwrap(), root);
        assert_eq!(
            reviewed.check_binding(&source, &root),
            Err(Error::ChangedContext)
        );
    }
}

#[test]
fn erased_modifiers_cannot_become_plain_slots_or_runtime_clauses() {
    for (old, new) in [
        ("fn guard", "ghost /* declaration */ fn guard"),
        ("fn guard", "pure fn guard"),
        ("epoch: Int", "1 epoch: Int"),
        ("epoch: Int", "* epoch: Int"),
        ("epoch: Int", "epoch: async Int"),
        ("-> Bool", "-> async Bool"),
        ("@verify(formal)", "@verify((formal))"),
        ("@verify(formal)", "@verify(formal)]"),
        ("requires epoch", "@ghost requires epoch"),
        ("present && owner", "@inline present && owner"),
        ("epoch == request", "(epoch == request || present)"),
        ("ensures (request", "@ /* gap */ ghost ensures (request"),
        ("ensures (now", "@ghost ensures (now"),
    ] {
        let changed = GUARD.replace(old, new);
        assert_ne!(changed, GUARD);
        assert!(
            matches!(
                extract(&changed, "guard", 0),
                Err(Error::Unsupported | Error::Parse)
            ),
            "{new}"
        );
    }
}

// An independent reference for the seven-slot fixture. Construct this root
// before asking the producer for anything. It contains the whole Boolean
// calculation, original operand order and an explicit symmetry hypothesis.
fn reviewed_boolean_root() -> Term {
    use verum_proof::proof_checker::{DataConstructor, Level};
    // Pin the carrier independently of the producer's finite::boolean().
    fn boolean() -> Term {
        Term::Data {
            name: "verum-source-finite/1:Bool".into(),
            level: Level::Concrete(0),
            indices: Default::default(),
            constructors: (0..2)
                .map(|_| DataConstructor { fields: Default::default(), indices: Default::default() })
                .collect(),
        }
    }
    let (app, id_ty, lam, pi, var) = (Term::app, Term::id_ty, Term::lam, Term::pi, Term::var);
    let value = |constructor| Term::Construct {
        data: Box::new(boolean()),
        constructor,
        args: Default::default(),
    };
    let branch = |test, yes, no| Term::Induct {
        scrutinee: Box::new(test),
        motive: Box::new(lam(boolean(), boolean())),
        cases: [no, yes].into_iter().collect(),
    };
    let and = |a, b| branch(a, b, value(0));
    let imp = |a, b| branch(a, b, value(1));
    let not = |a| branch(a, value(0), value(1));
    let call = |f, x, y| app(app(var(f), var(x)), var(y));
    // Before binding result, slots 6..0 are present..now, 8 is Eq, 9 is Less.
    let body = and(and(and(var(6), call(8, 5, 2)), call(8, 4, 1)), call(9, 0, 3));
    // Inside the let, 0 is result, 11 is Nonnegative and 9 is Eq.
    let nn = |x| app(var(11), var(x));
    let pre = and(and(and(nn(5), nn(2)), nn(1)), nn(4));
    let conclusion = imp(pre, imp(not(call(9, 2, 5)), not(var(0))));
    let mut goal = Term::Let {
        value: Box::new(body),
        body: Box::new(id_ty(boolean(), conclusion, value(1))),
    };
    for d in (5..=10).rev() {
        goal = pi(var(d), goal);
    }
    goal = pi(boolean(), goal);
    let sym = pi(var(3), pi(var(4), id_ty(boolean(), call(2, 1, 0), call(2, 0, 1))));
    goal = pi(sym, goal);
    goal = pi(pi(var(2), pi(var(3), boolean())), goal);
    goal = pi(pi(var(1), pi(var(2), boolean())), goal);
    goal = pi(pi(var(0), boolean()), goal);
    pi(Term::universe(0), goal)
}

fn reviewed_projection() -> Projection<'static> {
    Projection {
        values: 6,
        propositions: 6,
        premises: &[0, 1, 2, 3],
        denied: (4, 1),
        conjunction: &[Proposition(4), Equal(0, 3), Equal(1, 4), Proposition(5)],
    }
}

#[test]
fn boolean_guard_reduces_the_bound_result_under_both_checkers() {
    let expected = reviewed_boolean_root();
    let abstract_root = reviewed_projection().statement().unwrap();
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let obligation = Obligation::prepare(GUARD, &reviewed, &abstract_root).unwrap();
    assert_eq!(obligation.statement(), &expected);
    let mut judgment = obligation.produce().unwrap();
    assert_eq!(judgment.statement, expected);
    let report = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
    // Keep both type fields unchanged and remove the actual transport step.
    let mut t = &mut judgment.certificate.term;
    for _ in 0..12 {
        let Term::Lam(_, body) = t else { panic!("missing domain") };
        t = body.as_mut();
    }
    let Term::J { base, .. } = t else { panic!("missing transport") };
    *t = base.as_ref().clone();
    let failed = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert_eq!(failed.outcome, ReplayOutcome::Rejected, "{failed:?}");
}

#[test]
fn correct_alternatives_cannot_discharge_the_reviewed_goal() {
    let expected = reviewed_boolean_root();
    let abstract_root = reviewed_projection().statement().unwrap();
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let goal = Obligation::prepare(GUARD, &reviewed, &abstract_root).unwrap();
    let absent = std::path::Path::new("must-never-launch");
    for changed in [
        GUARD.replace("now < deadline", "deadline < now"),
        GUARD.replace("requires epoch", "requires caller"),
    ] {
        assert!(matches!(
            Obligation::prepare(&changed, &reviewed, &abstract_root),
            Err(Error::ChangedContext)
        ));
        // These guards had identical Pi/Id projections. The new root still
        // distinguishes the changed operand or premise even after re-review.
        let other = extract(&changed, "guard", 0).unwrap();
        let alt = Obligation::prepare(&changed, &other, &abstract_root).unwrap();
        assert_ne!(alt.statement(), &expected);
        let bytes = serde_json::to_vec(&alt.produce().unwrap()).unwrap();
        assert_eq!(admission::replay(&bytes).outcome, ReplayOutcome::Accepted);
        let failure = goal.replay_supervised(&expected, absent, &bytes, Default::default()).unwrap();
        assert_eq!(failure.outcome, ReplayOutcome::Rejected);
        assert_eq!(failure.diagnostic.unwrap().code, "projection_mismatch");
        assert!(failure.worker.is_none());
        assert_eq!(
            goal.replay_supervised(alt.statement(), absent, &bytes, Default::default()),
            Err(Error::ChangedRoot)
        );
    }
}

#[test]
fn missing_conjunct_leaves_the_obligation_open_and_direct_orientation_works() {
    let changed = GUARD.replace("epoch == request && ", "");
    let intent = extract(&changed, "guard", 0).unwrap();
    let projection = Projection {
        conjunction: &[Proposition(4), Equal(0, 3), Proposition(5)],
        ..reviewed_projection()
    }.statement().unwrap();
    let open = Obligation::prepare(&changed, &intent, &projection).unwrap();
    assert!(matches!(open.produce(), Err(ProjectionError::NoProjection)));

    let direct = GUARD.replace("request != epoch", "epoch != request");
    let intent = extract(&direct, "guard", 0).unwrap();
    let projection = Projection { denied: (1, 4), ..reviewed_projection() }.statement().unwrap();
    let plan = Obligation::prepare(&direct, &intent, &projection).unwrap();
    let bytes = serde_json::to_vec(&plan.produce().unwrap()).unwrap();
    assert_eq!(admission::replay(&bytes).outcome, ReplayOutcome::Accepted);
}

// The independent approval is the pair (reviewed source intent, symbolic
// statement). Another clause can change while the selected theorem is equal.
#[test]
fn equal_guard_roots_do_not_authorize_rebinding_the_source_or_selector() {
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let projection = reviewed_projection().statement().unwrap();
    let approved = reviewed_boolean_root();
    for changed in [
        GUARD.replace("caller != owner", "request != owner"),
        GUARD.replace("request != epoch", "!(request == epoch)"),
        GUARD.replace("ensures (now", "ensures (request != epoch) -> !result\n    ensures (now"),
    ] {
        assert!(matches!(
            Obligation::prepare(&changed, &reviewed, &projection),
            Err(Error::ChangedContext)
        ));
        let different = extract(&changed, "guard", 0).unwrap();
        let other = Obligation::prepare(&changed, &different, &projection).unwrap();
        assert_eq!(other.statement(), &approved);
        assert_ne!(different.owner.sha256, reviewed.owner.sha256);
    }
    let mutations: [fn(&mut verum_source_proof::guard_intent::Intent); 11] = [
        |i| i.elaborator = "other".into(),
        |i| i.declared_mode = "certified".into(),
        |i| i.schema = "other".into(),
        |i| i.owner.sha256 = "other".into(),
        |i| i.body_span.start += 1,
        |i| i.clause_count -= 1,
        |i| i.parameters[1].1 = Primitive::Bool,
        |i| { i.premises.pop(); },
        |i| i.premises.as_mut_slice().swap(1, 2),
        |i| i.factors[2].1 = Predicate::Equal(5, 2),
        |i| i.denied = (2, 5),
    ];
    for change in mutations {
        let mut altered = reviewed.clone();
        change(&mut altered);
        assert!(matches!(
            Obligation::prepare(GUARD, &altered, &projection),
            Err(Error::ChangedContext)
        ));
    }
}

#[test]
fn valid_weakened_statement_and_profile_changes_fail_before_worker_launch() {
    let intent = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed_boolean_root();
    let projection = reviewed_projection().statement().unwrap();
    let plan = Obligation::prepare(GUARD, &intent, &projection).unwrap();
    let original = plan.produce().unwrap();
    let refuse = |j: &admission::Judgment, outcome, code: &str| {
        let bytes = serde_json::to_vec(j).unwrap();
        let report = plan.replay_supervised(&root, std::path::Path::new("absent-guard-worker"),
            &bytes, Default::default()).unwrap();
        assert!(report.is_consistent() && report.worker.is_none());
        assert_eq!(report.outcome, outcome, "{report:?}");
        assert_eq!(report.diagnostic.unwrap().code, code);
    };
    let mut j = original.clone();
    j.certificate.claimed_type = Term::pi(Term::universe(0), root.clone());
    refuse(&j, ReplayOutcome::Rejected, "statement_mismatch");
    j.statement = j.certificate.claimed_type.clone();
    j.certificate.term = Term::lam(Term::universe(0), j.certificate.term);
    // The proof is valid under the extra binder. It must still be rejected.
    let alternate = admission::replay(&serde_json::to_vec(&j).unwrap());
    assert_eq!(alternate.outcome, ReplayOutcome::Accepted, "{alternate:?}");
    refuse(&j, ReplayOutcome::Rejected, "projection_mismatch");
    j = original.clone();
    j.profile = admission::EXTENSIONAL_PROFILE.into();
    refuse(&j, ReplayOutcome::Unsupported, "unsupported_profile");
    j = original.clone();
    j.certificate.term = Term::var(0);
    refuse(&j, ReplayOutcome::Rejected, "unbound_variable");
    j = original;
    let Term::Pi(ref mut domain, _) = j.statement else { panic!("missing carrier") };
    **domain = Term::universe(1);
    j.certificate.claimed_type = j.statement.clone();
    refuse(&j, ReplayOutcome::Rejected, "projection_mismatch");
}

#[test]
fn policy_and_admission_failures_are_not_semantic_rejections() {
    use verum_proof::limits::ReplayLimits;
    let intent = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed_boolean_root();
    let projection = reviewed_projection().statement().unwrap();
    let plan = Obligation::prepare(GUARD, &intent, &projection).unwrap();
    let bytes = serde_json::to_vec(&plan.produce().unwrap()).unwrap();
    let check = |limits: ReplayLimits, outcome, code: &str| {
        let report = plan.replay_supervised(&root, std::path::Path::new("absent-guard-worker"),
            &bytes, limits).unwrap();
        assert_eq!(report.outcome, outcome, "{report:?}");
        assert_eq!(report.limits, limits.admission);
        assert!(report.is_consistent() && report.worker.is_none());
        assert_eq!(report.diagnostic.unwrap().code, code);
    };
    let mut limits = ReplayLimits::default();
    limits.admission.max_bytes = bytes.len() - 1;
    check(limits, ReplayOutcome::ResourceExhausted, "byte_limit");
    limits = ReplayLimits::default();
    limits.admission.max_nodes = 1;
    check(limits, ReplayOutcome::ResourceExhausted, "structural_limit");
    limits = ReplayLimits::default();
    limits.admission.max_depth = 0;
    check(limits, ReplayOutcome::ResourceExhausted, "json_depth_limit");
    limits = ReplayLimits::default();
    limits.process.cpu_seconds = 0;
    check(limits, ReplayOutcome::Inconclusive, "invalid_limits");
}

#[test]
#[cfg(unix)]
fn supervised_replay_accepts_another_derivation_but_checks_the_term() {
    use verum_proof::limits::ReplayLimits;
    let intent = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed_boolean_root();
    let projection = reviewed_projection().statement().unwrap();
    let plan = Obligation::prepare(GUARD, &intent, &projection).unwrap();
    let worker = std::env::var_os("VERUM_NATIVE_WORKER")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_verum-source-replay").into());
    let mut j = plan.produce().unwrap();
    let run = |j: &admission::Judgment, limits: ReplayLimits| {
        plan.replay_supervised(&root, &worker, &serde_json::to_vec(j).unwrap(), limits).unwrap()
    };
    let mut policy = ReplayLimits::default();
    policy.process.wall_time_ms = 0;
    let exhausted = run(&j, policy);
    assert_eq!(exhausted.outcome, ReplayOutcome::ResourceExhausted, "{exhausted:?}");
    assert_eq!(exhausted.diagnostic.unwrap().code, "wall_limit");
    assert!(exhausted.worker.unwrap().installed.is_none());

    // Transparent let with exactly the same closed type.
    j.certificate.term = Term::Let {
        value: Box::new(j.certificate.term),
        body: Box::new(Term::var(0)),
    };
    let policy = ReplayLimits::default();
    let accepted = run(&j, policy);
    assert_eq!(accepted.outcome, ReplayOutcome::Accepted, "{accepted:?}");
    let receipt = accepted.worker.unwrap();
    assert_eq!(receipt.requested, policy);
    assert_eq!(receipt.installed, Some(verum_proof::process::effective_limits(policy.process).unwrap()));

    // Both declared type fields are still exact. A matching header alone is insufficient.
    j.certificate.term = Term::universe(0);
    let invalid = run(&j, policy);
    assert_eq!(invalid.outcome, ReplayOutcome::Rejected, "{invalid:?}");
    assert!(invalid.worker.unwrap().installed.is_some());
    assert_eq!(invalid.diagnostic.unwrap().stage, "substitution");
}

#[test]
fn one_symbolic_root_selects_exactly_one_approved_component() {
    use verum_source_proof::guard_intent::plan::{Op, build};
    let expected = reviewed_boolean_root();
    let projection = reviewed_projection().statement().unwrap();
    let intent = extract(GUARD, "guard", 0).unwrap();
    let approved = build(GUARD, "guard").unwrap();
    let obligation = Obligation::prepare(GUARD, &intent, &projection).unwrap();
    let component = obligation.bind_component(GUARD, &approved, &expected).unwrap();
    assert!(std::ptr::eq(component, &approved.ensures[0].conjuncts[0]));
    assert_eq!(approved.ensures.len(), 3);
    assert_eq!(
        obligation.bind_component(GUARD, &approved, &projection),
        Err(Error::ChangedRoot)
    );

    // Keep all IDs intact but replace the law of the selected component.
    let mut forged = approved.clone();
    forged.ensures[0].conjuncts[0].formula.postfix[0] = Op::Literal(false);
    assert_eq!(
        obligation.bind_component(GUARD, &forged, &expected),
        Err(Error::ChangedContext)
    );

    // The selected native theorem is identical when another postcondition
    // changes. Only an independently reapproved manifest could be used.
    let changed = GUARD.replace("caller != owner", "request != owner");
    let other = extract(&changed, "guard", 0).unwrap();
    let other_plan = build(&changed, "guard").unwrap();
    let other_obligation = Obligation::prepare(&changed, &other, &projection).unwrap();
    assert_eq!(other_obligation.statement(), &expected);
    assert_eq!(
        obligation.bind_component(&changed, &other_plan, &expected),
        Err(Error::ChangedContext)
    );
    assert_eq!(
        other_obligation.bind_component(&changed, &approved, &expected),
        Err(Error::ChangedContext)
    );

    // Projection extracts ordered factors, whereas the source plan keeps the
    // expression tree. Matching factors cannot justify reassociation.
    let regrouped = GUARD.replace("present && owner == caller && epoch == request",
        "present && (owner == caller && epoch == request)");
    let regrouped_intent = extract(&regrouped, "guard", 0).unwrap();
    let plan = build(&regrouped, "guard").unwrap();
    let symbolic = Obligation::prepare(&regrouped, &regrouped_intent, &projection).unwrap();
    assert_eq!(symbolic.statement(), &expected);
    assert_eq!(
        symbolic.bind_component(&regrouped, &plan, &expected),
        Err(Error::Unsupported)
    );
}
