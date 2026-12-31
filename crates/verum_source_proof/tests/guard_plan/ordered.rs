//! Same source as the source-inventory regressions. Explicitly symbolic
//! conclusions only. No arithmetic or execution of the Verum code is checked.
use super::{BODY, Error, NAME, SOURCE, build, extract, strengthen};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::finite::implication::{self, ordered::Obligation};

#[test]
fn typed_guard_uses_the_reviewed_component_in_the_original_parameter_order() {
    let plan = build(SOURCE, NAME).unwrap();
    let reported = build(SOURCE, NAME).unwrap();
    let intent = extract(SOURCE, NAME, 0).unwrap();
    let original =
        implication::Obligation::prepare(SOURCE, &intent, &intent.abstract_statement().unwrap())
            .unwrap();
    let mut roots = verum_common::List::new();
    for slot in 0..3 {
        let claim = Obligation::prepare(SOURCE, &plan, &reported, slot, 0).unwrap();
        assert!(std::ptr::eq(
            claim.component(),
            &plan.ensures[slot].conjuncts[0]
        ));
        let root = claim.statement().clone();
        if slot == 0 {
            assert_eq!(&root, original.statement());
        }
        assert!(!roots.contains(&root));
        let mut proof = claim.produce().unwrap();
        assert_eq!(proof.statement, root);
        let check = |j: &admission::Judgment| admission::replay(&serde_json::to_vec(j).unwrap());
        let report = check(&proof);
        assert_eq!(
            report.outcome,
            ReplayOutcome::Accepted,
            "slot {slot}: {report:?}"
        );
        if slot == 2 {
            // Removing equality transport must fail even with both correct
            // type fields, the complete context and a valid proof body.
            let mut term = &mut proof.certificate.term;
            while let Term::Lam(_, body) = term {
                term = body.as_mut();
            }
            let Term::J { base, .. } = term else {
                panic!("missing Eq symmetry transport")
            };
            *term = base.as_ref().clone();
            assert_eq!(check(&proof).outcome, ReplayOutcome::Rejected);
        }
        roots.push(root);
    }
    let mut altered = reported.clone();
    altered.ensures[2].conjuncts[0].formula.span = plan.ensures[1].span.clone();
    assert!(matches!(
        Obligation::prepare(SOURCE, &plan, &altered, 1, 0),
        Err(Error::ChangedRoot)
    ));
    assert!(matches!(
        Obligation::prepare(SOURCE, &plan, &reported, 2, 1),
        Err(Error::Missing)
    ));
}

#[test]
fn an_unrelated_order_test_cannot_prove_a_denial() {
    let changed = SOURCE.replace("ensures (now >= expires_at)", "ensures (expires_at >= now)");
    let other = build(&changed, NAME).unwrap();
    let plan = build(SOURCE, NAME).unwrap();
    assert!(matches!(
        Obligation::prepare(&changed, &plan, &other, 1, 0),
        Err(Error::ChangedContext)
    ));
    let altered = Obligation::prepare(&changed, &other, &other, 1, 0).unwrap();
    let current = Obligation::prepare(SOURCE, &plan, &plan, 1, 0).unwrap();
    assert_ne!(altered.statement(), current.statement());
    let candidate = altered.produce().unwrap();
    let report = admission::replay(&serde_json::to_vec(&candidate).unwrap());
    assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
}

#[test]
fn explicit_positive_component_distinguishes_permanent_refusal() {
    let denied = SOURCE.replacen(BODY, "false", 1);
    for (source, expected) in [
        (strengthen(SOURCE), ReplayOutcome::Accepted),
        (strengthen(&denied), ReplayOutcome::Rejected),
    ] {
        let plan = build(&source, NAME).unwrap();
        let gate = Obligation::prepare(&source, &plan, &plan, 2, 1).unwrap();
        let candidate = gate.produce().unwrap();
        assert_eq!(gate.statement(), &candidate.statement);
        let report = admission::replay(&serde_json::to_vec(&candidate).unwrap());
        assert_eq!(report.outcome, expected, "{report:?}");
    }
}

#[test]
fn independent_direction_requires_both_ordered_equality_transports() {
    let grant =
        "has_holder && req_owner == holder_id && req_fence == cur_fence && now < expires_at";
    let source = strengthen(SOURCE).replacen(BODY, grant, 1);
    let plan = build(&source, NAME).unwrap();
    let check = |j: &admission::Judgment| admission::replay(&serde_json::to_vec(j).unwrap());
    let positive = Obligation::prepare(&source, &plan, &plan, 2, 1).unwrap();
    let proof = positive.produce().unwrap();
    assert_eq!(proof.statement, *positive.statement());
    let report = check(&proof);
    assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
    for skip in 0..2 {
        let mut mutated = proof.clone();
        let mut term = &mut mutated.certificate.term;
        while let Term::Lam(_, body) = term {
            term = body.as_mut();
        }
        for _ in 0..skip {
            let Term::J { base, .. } = term else {
                panic!("missing outer transport")
            };
            term = base.as_mut();
        }
        let Term::J { base, .. } = term else {
            panic!("missing transport")
        };
        *term = base.as_ref().clone();
        assert_eq!(check(&mutated).outcome, ReplayOutcome::Rejected);
    }
    let denied = source.replacen(BODY, "false", 1);
    let plan = build(&denied, NAME).unwrap();
    for (slot, component, expected) in [
        (0, 0, ReplayOutcome::Accepted),
        (1, 0, ReplayOutcome::Accepted),
        (2, 0, ReplayOutcome::Accepted),
        (2, 1, ReplayOutcome::Rejected),
    ] {
        let gate = Obligation::prepare(&denied, &plan, &plan, slot, component).unwrap();
        assert_eq!(check(&gate.produce().unwrap()).outcome, expected);
    }
}
