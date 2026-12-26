//! Grounding uses conjunction inside each rule and universal obstruction
//! over alternatives. Check the witness order independently of elaboration.
mod gst_support;
use gst_support::{check, reject_pi};
use verum_proof::proof_checker::Term;
use verum_source_proof::{PROFILE, SourceOutcome, SourceReport};

const GROUND: &str = include_str!("gst_grounding/grounding.vr");
const STAGES: &str = include_str!("gst_grounding/stages.vr");

fn symbol(report: &SourceReport, name: &str, depth: usize) -> Term {
    let offset = report
        .telescope
        .iter()
        .rev()
        .position(|b| b.name.as_deref() == Some(name))
        .unwrap();
    Term::var(depth + offset)
}

// depth includes v at the outermost slot and, for the forward direction,
// a hypothesis that v is not grounded. All other indices are bound locally.
fn blocked(report: &SourceReport, depth: usize) -> Term {
    let sym = |name, local| symbol(report, name, depth + local);
    let app = Term::app;
    let var = Term::var;
    let pi = Term::pi;
    let sigma = Term::sigma;
    let outside = pi(app(sym("root", 4), var(1)), sym("void", 5));
    let licensed = app(app(sym("rule", 6), var(3)), var(0));
    let member = app(app(sym("mem", 8), var(2)), var(0));
    let missing = sigma(sym("V", 7), sigma(member, app(var(8), var(1))));
    let all = pi(sym("L", 5), pi(licensed, missing));
    let obstructs = pi(sym("V", 2), pi(app(var(2), var(0)), sigma(outside, all)));
    sigma(
        pi(sym("V", 0), Term::universe(0)),
        sigma(app(var(0), var(depth)), obstructs),
    )
}

fn negative(report: &SourceReport, depth: usize) -> Term {
    Term::pi(
        Term::app(symbol(report, "G", depth), Term::var(depth - 1)),
        symbol(report, "void", depth + 1),
    )
}

#[test]
fn every_alternative_requires_a_blocked_input() {
    let f = check(PROFILE, "obstruction", GROUND, SourceOutcome::Verified);
    let g = check(PROFILE, "no_bootstrap", GROUND, SourceOutcome::Verified);
    assert_eq!(
        f.conclusion.as_ref(),
        Some(&Term::pi(
            symbol(&f, "V", 0),
            Term::pi(negative(&f, 1), blocked(&f, 2))
        ))
    );
    assert_eq!(
        g.conclusion.as_ref(),
        Some(&Term::pi(
            symbol(&g, "V", 0),
            Term::pi(blocked(&g, 1), negative(&g, 2))
        ))
    );
    reject_pi(
        "obstruction",
        GROUND,
        "rule(x,p) implies\n        (exists y:V. exists m:mem(p,y). blocked(y)))\nproof",
        "rule(x,p) implies\n        (forall y:V. mem(p,y) implies blocked(y)))\nproof",
    );
    reject_pi(
        "obstruction",
        GROUND,
        "fn(fn(G(x))->void)->R",
        "fn(G(x))->R",
    );
    reject_pi("obstruction", GROUND, "close(x,p,a,all)", "initial(x,a)");
    reject_pi(
        "no_bootstrap",
        GROUND,
        "exists outside:fn(root(x))->void. forall p:L. rule(x,p) implies\n        (exists y:V. exists m:mem(p,y). blocked(y)))) implies (G(v) implies void)",
        "exists outside:fn(root(x))->void. exists p:L. rule(x,p) implies\n        (exists y:V. exists m:mem(p,y). blocked(y)))) implies (G(v) implies void)",
    );
}

#[test]
fn premises_reach_a_common_stage_and_entail_least_closure() {
    for name in ["common_stage", "least_closure"] {
        check(PROFILE, name, STAGES, SourceOutcome::Verified);
    }
    reject_pi(
        "common_stage",
        STAGES,
        "right(a.0,b.0,y,b.1(y,m))",
        "b.1(y,m)",
    );
    reject_pi(
        "least_closure",
        STAGES,
        "reached(s(b.0),x,add(b.0,x,p,a,b.1))",
        "reached(b.0,x,add(b.0,x,p,a,b.1))",
    );
    reject_pi("least_closure", STAGES, "ih(y,all(y,m))", "ih(x,all(y,m))");
}

#[test]
fn nonempty_rules_and_decreasing_certificates() {
    for name in ["certificate", "no_roots"] {
        check(PROFILE, name, GROUND, SourceOutcome::Verified);
    }
    reject_pi(
        "no_roots",
        GROUND,
        "(forall x:V. forall p:L. rule(x,p) implies (exists y:V. mem(p,y)))",
        "(forall x:V. forall p:L. rule(x,p) implies (exists y:V. rule(x,p)))",
    );
    // A non-strict relation cannot justify an induction step that
    // explicitly requires a strictly smaller predecessor.
    let with_le = GROUND.replace("lt:fn(N,N)->Type,", "lt:fn(N,N)->Type, le:fn(N,N)->Type,");
    check(PROFILE, "certificate", &with_le, SourceOutcome::Verified);
    reject_pi(
        "certificate",
        &with_le,
        "fn<y:meta V>(mem(p,y))->lt(rank(y),rank(x)))->R",
        "fn<y:meta V>(mem(p,y))->le(rank(y),rank(x)))->R",
    );
    reject_pi(
        "certificate",
        GROUND,
        "complete:fn<x:meta V,p:meta L>(rule(x,p),fn<y:meta V>(mem(p,y))->mark(y))->mark(x)",
        "complete:fn<x:meta V,p:meta L>(rule(x,p),fn<y:meta V>(mem(p,y))->mark(y))->G(x)",
    );
}
