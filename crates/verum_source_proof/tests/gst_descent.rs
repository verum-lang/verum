//! T6161. Compose two maps of presentations. Each square commutes on
//! generators. The first relation maps into the second, whose related
//! generators have equal images. Computation and coverage are explicit.
//! This does not construct a quotient, identify functions by extensionality,
//! or assert higher coherence, sheaf descent or a universe transition.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "compose_descents";
const SOURCE: &str = r#"public theorem compose_descents(
    A:Type, B:Type, C:Type, Q:Type, S:Type,
    R:fn(A,A)->Type, T:fn(B,B)->Type,
    point:fn(A)->Q, tag:fn(B)->S,
    f:fn(A)->B, g:fn(B)->C, first:fn(Q)->S, second:fn(S)->C,
    preserve:fn<x:meta A,y:meta A>(R(x,y))->T(f(x),f(y)),
    respect:fn<u:meta B,v:meta B>(T(u,v))->Path<C>(g(u),g(v)),
    lower:fn<x:meta A>()->Path<S>(first(point(x)),tag(f(x))),
    upper:fn<y:meta B>()->Path<C>(second(tag(y)),g(y)),
    descend:fn<h:meta fn(A)->C>(
        fn<x:meta A,y:meta A>(R(x,y))->Path<C>(h(x),h(y))
    )->fn(Q)->C
)
    requires forall h:fn(A)->C.
        forall p:fn<x:meta A,y:meta A>(R(x,y))->Path<C>(h(x),h(y)).
        forall x:A. descend(h,p)(point(x)) == h(x)
    requires forall u:fn(Q)->C. forall v:fn(Q)->C.
        (forall x:A. u(point(x)) == v(point(x))) implies (forall q:Q. u(q) == v(q))
    : exists ok:fn<x:meta A,y:meta A>(R(x,y))->Path<C>(g(f(x)),g(f(y))).
        forall q:Q. second(first(q)) == descend(|t:A| g(f(t)),ok)(q)
proof {
    have compute: forall h:fn(A)->C.
        forall p:fn<x:meta A,y:meta A>(R(x,y))->Path<C>(h(x),h(y)).
        forall x:A. descend(h,p)(point(x)) == h(x) by assumption;
    have cover: forall u:fn(Q)->C. forall v:fn(Q)->C.
        (forall x:A. u(point(x)) == v(point(x))) implies (forall q:Q. u(q) == v(q))
        by assumption;
    have compatible: forall x:A. forall y:A. R(x,y) implies g(f(x)) == g(f(y))
        by intro(x,y,e), exact(respect(f(x),f(y),preserve(x,y,e)));
    have agree: forall x:A. second(first(point(x))) == g(f(x))
        by intro(x), rewrite(lower(x)), exact(upper(f(x)));
    have compare: forall h:fn(A)->C.
        forall p:fn<x:meta A,y:meta A>(R(x,y))->Path<C>(h(x),h(y)).
        (forall x:A. second(first(point(x))) == h(x)) implies
        (forall x:A. second(first(point(x))) == descend(h,p)(point(x)))
        by intro(h,p,on_points,x), rewrite(compute(h,p,x)), exact(on_points(x));
    exact((compatible,cover(
        |q:Q| second(first(q)),
        descend(|t:A| g(f(t)),compatible),
        compare(|t:A| g(f(t)),compatible,agree))));
}"#;

#[test]
fn direct_descent_agrees_with_both_stages_on_every_point() {
    let report = check(PROFILE, NAME, SOURCE, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 20);

    // Rebuild the dependent conclusion. The same witness of compatibility
    // must be passed to the direct recursor under the final point binder.
    let symbol = |name: &str, depth: usize| {
        let slot = report
            .telescope
            .iter()
            .rev()
            .position(|binder| binder.name.as_deref() == Some(name))
            .unwrap();
        Term::var(slot + depth)
    };
    let (v, app, pi, id) = (Term::var, Term::app, Term::pi, Term::id_ty);
    let composite = |x| app(symbol("g", 3), app(symbol("f", 3), v(x)));
    let related = app(app(symbol("R", 2), v(1)), v(0));
    let compatible = pi(
        symbol("A", 0),
        pi(
            symbol("A", 1),
            pi(related, id(symbol("C", 3), composite(2), composite(1))),
        ),
    );
    let stages = app(symbol("second", 2), app(symbol("first", 2), v(0)));
    let generators = Term::lam(symbol("A", 2), composite(0));
    let direct = app(app(app(symbol("descend", 2), generators), v(1)), v(0));
    let goal = |lhs, rhs| {
        Term::sigma(
            compatible.clone(),
            pi(symbol("Q", 1), id(symbol("C", 2), lhs, rhs)),
        )
    };
    assert_eq!(
        report.conclusion,
        Some(goal(stages.clone(), direct.clone()))
    );

    // The reverse equation requires a new proof. Changing both copies
    // of the statement cannot make the original term prove it.
    let mut wrong = report.judgment.unwrap();
    wrong.statement = report
        .telescope
        .iter()
        .rev()
        .fold(goal(direct, stages), |body, binder| {
            pi(binder.domain.clone(), body)
        });
    wrong.certificate.claimed_type = wrong.statement.clone();
    let rejected = admission::replay(&serde_json::to_vec(&wrong).unwrap());
    assert_eq!(rejected.outcome, ReplayOutcome::Rejected);
    assert_eq!(rejected.diagnostic.unwrap().code, "type_mismatch");

    // Reverse the relation, erase each square separately, weaken coverage,
    // or try to skip the computation law on generators.
    for (old, new) in [
        ("preserve(x,y,e)", "preserve(y,x,e)"),
        (
            "first(point(x)),tag(f(x))",
            "first(point(x)),first(point(x))",
        ),
        ("second(tag(y)),g(y)", "g(y),g(y)"),
        (
            "(forall q:Q. u(q) == v(q))\n    : exists",
            "(forall q:Q. u(q) == u(q))\n    : exists",
        ),
        (
            "rewrite(compute(h,p,x)), exact(on_points(x))",
            "exact(on_points(x))",
        ),
    ] {
        reject_pi(NAME, SOURCE, old, new);
    }
}
