//! GST f149e5ee, examples/partial-event/Exact.lean, lower and increasing.
//! Fix an observation and its compatibility decision. The order checks
//! have local rules for empty lists and cons. Bound weakening follows
//! from these rules and transitivity. Skipping a candidate uses i ≤ next(i).
//! Strictness, the implementation on Nat and the complete quickIff
//! equivalence are separate obligations.
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/relabel.rs"]
mod relabel;

use gst_support::{check, reject_pi};
use verum_proof::proof_checker::Term;
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "wanted_increasing";
const LAW: &str = r#"public theorem wanted_increasing(
    C:Type, L:Type, nil:L, cons:fn(C,L)->L,
    lists:fn<pred:meta fn(L)->Type>(pred(nil),fn<x:meta C,xs:meta L>(pred(xs))->pred(cons(x,xs)))->fn<xs:meta L>()->pred(xs),
    I:Type, IL:Type, inil:IL, icons:fn(I,IL)->IL,
    ilists:fn<pred:meta fn(IL)->Type>(pred(inil),fn<i:meta I,isq:meta IL>(pred(isq))->pred(icons(i,isq)))->fn<isq:meta IL>()->pred(isq),
    key:fn(C)->I, next:fn(I)->I, le:fn(I,I)->Type,
    rise:fn<i:meta I>()->le(i,next(i)),
    trans:fn<i:meta I,j:meta I,k:meta I>(le(i,j),le(j,k))->le(i,k),
    ordered:fn(I,L)->Type, sorted:fn(I,IL)->Type,
    bound:fn<lo:meta I,p:meta C,ps:meta L>(ordered(lo,cons(p,ps)))->le(lo,key(p)),
    suffix:fn<lo:meta I,p:meta C,ps:meta L>(ordered(lo,cons(p,ps)))->ordered(next(key(p)),ps),
    empty:fn<lo:meta I>()->sorted(lo,inil),
    front:fn<lo:meta I,i:meta I,ys:meta IL>(sorted(lo,icons(i,ys)))->le(lo,i),
    rest:fn<lo:meta I,i:meta I,ys:meta IL>(sorted(lo,icons(i,ys)))->sorted(next(i),ys),
    build:fn<lo:meta I,i:meta I,ys:meta IL>(le(lo,i),sorted(next(i),ys))->sorted(lo,icons(i,ys)),
    compatible:fn(C)->Type, wanted:fn(L)->IL, initial:Path<IL>(wanted(nil),inil),
    decide:fn<p:meta C,t:meta Type>(fn(compatible(p))->t,fn(fn<z:meta Type>(compatible(p))->z)->t)->t,
    keep:fn<p:meta C,ps:meta L>(compatible(p))->Path<IL>(wanted(cons(p,ps)),icons(key(p),wanted(ps))),
    drop:fn<p:meta C,ps:meta L>(fn<z:meta Type>(compatible(p))->z)->Path<IL>(wanted(cons(p,ps)),wanted(ps))
): forall ps:L. forall lo:I. ordered(lo,ps) implies sorted(lo,wanted(ps))
proof {
    have weaken: forall i:I. forall ys:IL. forall hi:I. sorted(hi,icons(i,ys)) implies
        forall lo:I. le(lo,hi) implies sorted(lo,icons(i,ys))
        by intro(i,ys,hi,h,lo,e), exact(build(lo,i,ys,
            trans(lo,hi,i,e,front(hi,i,ys,h)),rest(hi,i,ys,h)));
    have lower: forall ids:IL. forall hi:I. sorted(hi,ids) implies
        forall lo:I. le(lo,hi) implies sorted(lo,ids)
        by exact(ilists(
            |ids:IL| forall hi:I. sorted(hi,ids) implies forall lo:I. le(lo,hi) implies sorted(lo,ids),
            |hi:I| |h:sorted(hi,inil)| |lo:I| |e:le(lo,hi)| empty(lo),
            |i:I| |ys:IL| |ih:fn<hi:meta I>(sorted(hi,ys))->fn<lo:meta I>(le(lo,hi))->sorted(lo,ys)| weaken(i,ys)));
    have base: forall lo:I. ordered(lo,nil) implies sorted(lo,wanted(nil))
        by intro(lo,h), rewrite(initial), exact(empty(lo));
    have yes: forall p:C. forall ps:L. forall lo:I. ordered(lo,cons(p,ps)) implies
        sorted(next(key(p)),wanted(ps)) implies compatible(p) implies sorted(lo,wanted(cons(p,ps)))
        by intro(p,ps,lo,h,t,c), rewrite(keep(p,ps,c)),
            exact(build(lo,key(p),wanted(ps),bound(lo,p,ps,h),t));
    have no: forall p:C. forall ps:L. forall lo:I. ordered(lo,cons(p,ps)) implies
        sorted(next(key(p)),wanted(ps)) implies (forall z:Type. compatible(p) implies z) implies
        sorted(lo,wanted(cons(p,ps)))
        by intro(p,ps,lo,h,t,c), rewrite(drop(p,ps,c)), exact(lower(wanted(ps),next(key(p)),t,
            lo,trans(lo,key(p),next(key(p)),bound(lo,p,ps,h),rise(key(p)))));
    have step: forall p:C. forall ps:L.
        (forall lo:I. ordered(lo,ps) implies sorted(lo,wanted(ps))) implies
        forall lo:I. ordered(lo,cons(p,ps)) implies sorted(lo,wanted(cons(p,ps)))
        by intro(p,ps,ih,lo,h), exact(decide(p,sorted(lo,wanted(cons(p,ps))),
            yes(p,ps,lo,h,ih(next(key(p)),suffix(lo,p,ps,h))),
            no(p,ps,lo,h,ih(next(key(p)),suffix(lo,p,ps,h)))));
    exact(lists(|ps:L| forall lo:I. ordered(lo,ps) implies sorted(lo,wanted(ps)),base,step));
}"#;

fn telescope<const N: usize>(domains: [Term; N], result: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(result, |b, a| Term::pi(a, b))
}

// Reconstruct every domain, including the two list eliminators. Each of
// the first two blocks adds five binders and is closed over its own type.
fn statement(raise_lower_bound: bool) -> Term {
    let (v, pi, app, eq) = (Term::var, Term::pi, Term::app, Term::id_ty);
    let u = || Term::universe(0);
    let call = |f, x, y| app(app(v(f), x), y);
    let cons = || pi(v(2), pi(v(2), v(3)));
    let lists = || {
        let step = telescope(
            [v(5), v(5), app(v(3), v(0))],
            app(v(4), call(5, v(2), v(1))),
        );
        telescope(
            [pi(v(2), u()), app(v(0), v(2)), step, v(5)],
            app(v(3), v(0)),
        )
    };
    let key = pi(v(9), v(5));
    let next = pi(v(5), v(6));
    let le = telescope([v(6), v(7)], u());
    let rise = pi(v(7), call(1, v(0), app(v(2), v(0))));
    let trans = telescope(
        [v(8), v(9), v(10), call(4, v(2), v(1)), call(5, v(2), v(1))],
        call(6, v(4), v(2)),
    );
    let ordered = telescope([v(9), v(14)], u());
    let sorted = telescope([v(10), v(10)], u());

    // Candidate and ID order checks have distinct list carriers.
    let bound = telescope(
        [v(11), v(17), v(17), call(4, v(2), call(16, v(1), v(0)))],
        call(8, v(3), app(v(10), v(2))),
    );
    let suffix = telescope(
        [v(12), v(18), v(18), call(5, v(2), call(17, v(1), v(0)))],
        call(6, app(v(10), app(v(11), v(2))), v(1)),
    );
    let empty = pi(v(13), call(3, v(0), v(12)));
    let front = telescope(
        [v(14), v(15), v(15), call(6, v(2), call(14, v(1), v(0)))],
        call(11, v(3), v(2)),
    );
    let rest = telescope(
        [v(15), v(16), v(16), call(7, v(2), call(15, v(1), v(0)))],
        call(8, app(v(13), v(2)), v(1)),
    );
    let build = telescope(
        [
            v(16),
            v(17),
            v(17),
            call(12, v(2), v(1)),
            call(9, app(v(14), v(2)), v(1)),
        ],
        call(10, v(4), call(18, v(3), v(2))),
    );

    // Negation eliminates evidence of compatibility into arbitrary z.
    let compatible = pi(v(22), u());
    let wanted = pi(v(22), v(18));
    let initial = eq(v(18), app(v(0), v(22)), v(17));
    let decide = telescope(
        [
            v(25),
            u(),
            pi(app(v(4), v(1)), v(1)),
            pi(telescope([u(), app(v(6), v(3))], v(1)), v(2)),
        ],
        v(2),
    );
    let keep = telescope(
        [v(26), v(26), app(v(5), v(1))],
        eq(
            v(23),
            app(v(5), call(26, v(2), v(1))),
            call(21, app(v(19), v(2)), app(v(5), v(1))),
        ),
    );
    let drop = telescope(
        [v(27), v(27), telescope([u(), app(v(7), v(2))], v(1))],
        eq(v(24), app(v(6), call(27, v(2), v(1))), app(v(6), v(1))),
    );

    // Under ps, lo and the input order proof, next is at offset 20.
    let lo = if raise_lower_bound {
        app(v(20), v(1))
    } else {
        v(1)
    };
    let conclusion = telescope(
        [v(27), v(24), call(15, v(0), v(1))],
        call(15, lo, app(v(7), v(2))),
    );
    telescope(
        [
            u(),
            u(),
            v(0),
            cons(),
            lists(),
            u(),
            u(),
            v(0),
            cons(),
            lists(),
            key,
            next,
            le,
            rise,
            trans,
            ordered,
            sorted,
            bound,
            suffix,
            empty,
            front,
            rest,
            build,
            compatible,
            wanted,
            initial,
            decide,
            keep,
            drop,
        ],
        conclusion,
    )
}

#[test]
fn filtering_and_projecting_preserves_every_input_lower_bound() {
    let report = check(PROFILE, NAME, LAW, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 29);
    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.statement, statement(false));
    lists::specialize(
        &report,
        &[
            &["C", "L", "nil", "cons", "lists"],
            &["I", "IL", "inil", "icons", "ilists"],
        ],
    );
    // A retained first key may be exactly lo. Keeping the original term
    // while requiring next(lo) changes the claim on that first element.
    relabel::check(NAME, judgment, statement(true));
}

#[test]
fn each_branch_uses_the_actual_key_and_the_successor_bound_on_the_tail() {
    for (old, new) in [
        ("le(lo,key(p))", "le(key(p),lo)"),
        ("ordered(next(key(p)),ps)", "ordered(key(p),ps)"),
        ("icons(key(p),wanted(ps))", "icons(next(key(p)),wanted(ps))"),
        (
            "Path<IL>(wanted(cons(p,ps)),wanted(ps))",
            "Path<IL>(wanted(cons(p,ps)),icons(key(p),wanted(ps)))",
        ),
        ("trans(lo,hi,i,e,front", "trans(hi,lo,i,e,front"),
        (
            "rise:fn<i:meta I>()->le(i,next(i))",
            "rise:fn<i:meta I>()->le(next(i),i)",
        ),
        ("yes(p,ps,lo,h,ih(next(key(p))", "yes(p,ps,lo,h,ih(lo"),
        ("no(p,ps,lo,h,ih(next(key(p))", "no(p,ps,lo,h,ih(lo"),
    ] {
        reject_pi(NAME, LAW, old, new);
    }
}
