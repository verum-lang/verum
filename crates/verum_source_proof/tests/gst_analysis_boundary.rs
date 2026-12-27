//! T6160, T-96. Propagate equality along directed nonzero edges, then
//! compare two unit traces by summing the common product A[r,r] * u.
//! No sign condition on either embedded coefficient alpha or a is needed.
//! The hypotheses include off-diagonal stationarity with the commutator
//! expanded for diagonal A, linearity of the sum, recognition of U and the
//! dichotomy diagonal(A) or pos(q). Instantiation for actual matrices,
//! including the squared-norm interpretation of q, remains separate.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "connected_coherence";
const LAW: &str = r#"
public theorem connected_coherence(
    I:Type, M:Type, C:Type, R:Type, bottom:Type,
    cell:fn(M,I,I)->C, diagonal:fn(M)->Type, H:fn(I,I)->C,
    mul:fn(C,C)->C, add:fn(C,C)->C, sub:fn(C,C)->C,
    zero:C, J:C, alpha:C, a:C, A:M, Y:M, q:R, pos:fn(R)->Type,
    mul_zero:fn<x:meta C>()->Path<C>(mul(x,zero),zero),
    add_zero:fn<x:meta C>()->Path<C>(add(x,zero),x),
    sub_zero:Path<C>(sub(zero,zero),zero),
    equal:fn<x:meta C,y:meta C>(Path<C>(sub(x,y),zero))->Path<C>(x,y),
    cancel:fn<x:meta C,y:meta C>(fn(Path<C>(x,zero))->bottom,
        Path<C>(mul(x,y),zero))->Path<C>(y,zero),
    phase:fn(Path<C>(J,zero))->bottom,
    off:fn<B:meta M,i:meta I,j:meta I>(diagonal(B),fn(Path<I>(i,j))->bottom)
        ->Path<C>(cell(B,i,j),zero),
    preserve:fn(diagonal(A))->diagonal(Y),
    balance:fn<i:meta I,j:meta I>(diagonal(A),fn(Path<I>(i,j))->bottom)->Path<C>(
        add(mul(J,mul(H(i,j),sub(cell(A,j,j),cell(A,i,i)))),mul(alpha,cell(A,i,j))),
        mul(a,sub(cell(Y,i,j),cell(A,i,j)))),
    connected:fn<P:meta fn(I)->Type,r:meta I,t:meta I>(P(r),
        fn<i:meta I,j:meta I>(P(i),fn(Path<I>(i,j))->bottom,
            fn(Path<C>(H(i,j),zero))->bottom)->P(j))->P(t),
    one:C, u:C, U:M, total:fn(fn(I)->C)->C,
    scaled:fn<x:meta C,f:meta fn(I)->C,g:meta fn(I)->C>(
        fn<i:meta I>()->Path<C>(g(i),mul(x,f(i))))->Path<C>(mul(x,total(f)),total(g)),
    unit:fn<x:meta C>()->Path<C>(mul(x,one),x),
    commute:fn<x:meta C,y:meta C>()->Path<C>(mul(x,y),mul(y,x)),
    diag:fn(I)->C, level_u:fn(I)->C,
    diag_cell:fn<i:meta I>()->Path<C>(diag(i),cell(A,i,i)),
    ref_cell:fn<i:meta I>()->Path<C>(level_u(i),u),
    trace:Path<C>(total(diag),one), normalized:Path<C>(total(level_u),one),
    uniform:fn(diagonal(A),fn<i:meta I>()->Path<C>(cell(A,i,i),u))->Path<M>(A,U),
    nonuniform:fn(Path<M>(A,U))->bottom,
    norm:fn<T:meta Type>(fn(diagonal(A))->T,fn(pos(q))->T)->T,
    absurd:fn<T:meta Type>(bottom)->T
): pos(q)
proof {
    have dephase: forall d:diagonal(A). forall i:I. forall j:I.
        ((i == j) implies bottom) implies forall x:C. add(x,mul(alpha,cell(A,i,j))) == x
        by intro(d,i,j,diff,x), rewrite(off(A,i,j,d,diff)), rewrite(mul_zero(alpha)),
           exact(add_zero(x));
    have vanishes: forall d:diagonal(A). forall i:I. forall j:I.
        ((i == j) implies bottom) implies
        mul(J,mul(H(i,j),sub(cell(A,j,j),cell(A,i,i)))) == zero
        by intro(d,i,j,diff),
           rewrite < (dephase(d,i,j,diff,mul(J,mul(H(i,j),sub(cell(A,j,j),cell(A,i,i)))))),
           rewrite(balance(i,j,d,diff)), rewrite(off(Y,i,j,preserve(d),diff)),
           rewrite(off(A,i,j,d,diff)), rewrite(sub_zero), rewrite(mul_zero(a)), reflexivity;
    have step: forall d:diagonal(A). forall r:I. forall i:I. forall j:I.
        (cell(A,i,i) == cell(A,r,r)) implies ((i == j) implies bottom) implies
        ((H(i,j) == zero) implies bottom) implies cell(A,j,j) == cell(A,r,r)
        by intro(d,r,i,j,ih,diff,edge),
           rewrite(equal(cell(A,j,j),cell(A,i,i),
               cancel(H(i,j),sub(cell(A,j,j),cell(A,i,i)),edge,
               cancel(J,mul(H(i,j),sub(cell(A,j,j),cell(A,i,i))),phase,
                   vanishes(d,i,j,diff))))), exact(ih);
    have base: forall r:I. cell(A,r,r) == cell(A,r,r) by intro(r), reflexivity;
    have constant: forall d:diagonal(A). forall r:I. forall t:I. cell(A,t,t) == cell(A,r,r)
        by intro(d,r,t), exact(connected(|k:I| cell(A,k,k) == cell(A,r,r),r,t,
            base(r),step(d,r)));
    have left: forall r:I. forall i:I. mul(cell(A,r,r),u) == mul(cell(A,r,r),level_u(i))
        by intro(r,i), rewrite(ref_cell(i)), reflexivity;
    have right: forall d:diagonal(A). forall r:I. forall i:I. mul(cell(A,r,r),u) == mul(u,diag(i))
        by intro(d,r,i), rewrite(diag_cell(i)), rewrite(constant(d,r,i)),
           exact(commute(cell(A,r,r),u));
    have common: forall x:C. forall g:fn(I)->C.
        (mul(x,total(level_u)) == total(g)) implies
        (mul(u,total(diag)) == total(g)) implies x == u
        by intro(x,g,h,k), rewrite < (unit(x)), rewrite < (normalized),
           rewrite(h), rewrite < (k), rewrite(trace), exact(unit(u));
    have same: forall d:diagonal(A). forall r:I. cell(A,r,r) == u
        by intro(d,r), exact(common(cell(A,r,r),|k:I| mul(cell(A,r,r),u),
            scaled(cell(A,r,r),level_u,|k:I| mul(cell(A,r,r),u),left(r)),
            scaled(u,diag,|k:I| mul(cell(A,r,r),u),right(d,r))));
    exact(norm(pos(q),|d:diagonal(A)| absurd(pos(q),nonuniform(uniform(d,same(d)))),|h:pos(q)| h));
}
"#;

#[test]
fn connected_stationary_nonuniform_state_has_strictly_positive_coherence() {
    let report = check(PROFILE, NAME, LAW, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 46);
    let v = Term::var;
    assert_eq!(report.conclusion, Some(Term::app(v(27), v(28)))); // pos(q)

    // The other side of the norm dichotomy is diagonal(A). The same proof
    // must fail there even if both statement and claimed type are replaced.
    let mut judgment = report.judgment.unwrap();
    judgment.statement = report
        .telescope
        .iter()
        .rev()
        .fold(Term::app(v(39), v(30)), |body, binder| {
            Term::pi(binder.domain.clone(), body)
        });
    judgment.certificate.claimed_type = judgment.statement.clone();
    let replay = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Rejected);
    assert_eq!(replay.diagnostic.unwrap().code, "type_mismatch");
}

#[test]
fn the_edge_cancellation_and_both_trace_normalizations_are_used() {
    // With H = 0 only reflexive paths remain. Returning P(r) imposes
    // no connectivity requirement, even on a disconnected support.
    reject_pi(NAME, LAW, "->P(j))->P(t)", "->P(j))->P(r)");
    for (old, new) in [
        ("fn(Path<C>(H(i,j),zero))->bottom", "Path<C>(H(i,j),zero)"),
        ("phase:fn(Path<C>(J,zero))", "phase:fn(Path<C>(a,zero))"),
        (
            "preserve:fn(diagonal(A))->diagonal(Y)",
            "preserve:fn(diagonal(A))->diagonal(A)",
        ),
        (
            "add(mul(J,mul(H(i,j),sub(cell(A,j,j)",
            "add(mul(J,mul(H(i,j),sub(cell(A,i,i)",
        ),
        (
            "normalized:Path<C>(total(level_u),one)",
            "normalized:Path<C>(total(diag),one)",
        ),
        (
            "trace:Path<C>(total(diag),one)",
            "trace:Path<C>(total(level_u),one)",
        ),
        ("nonuniform:fn(Path<M>(A,U))", "nonuniform:fn(Path<M>(Y,U))"),
    ] {
        reject_pi(NAME, LAW, old, new);
    }
}
