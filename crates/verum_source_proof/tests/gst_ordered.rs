//! GST f149e5ee, examples/partial-event/Exact.lean, extensional.
//! The induction hypothesis ranges over every right-hand list. A sorted
//! cons has a sorted tail and its head strictly precedes each tail element.
//! These two consequences of ordered/loBound, asymmetry, empty elimination
//! and membership rules are explicit hypotheses. The native specialization
//! discharges the list constructors and induction, not those hypotheses.
//! Filtering, the order test on Nat, and quickIff remain separate obligations.
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/relabel.rs"]
mod relabel;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome, finite};

const NAME: &str = "ordered_extensional";
const LAW: &str = r#"public theorem ordered_extensional(
    I:Type, L:Type, nil:L, cons:fn(I,L)->L,
    lists:fn<pred:meta fn(L)->Type>(pred(nil),fn<x:meta I,xs:meta L>(pred(xs))->pred(cons(x,xs)))->fn<xs:meta L>()->pred(xs),
    mem:fn(L,I)->Type, sorted:fn(L)->Type, lt:fn(I,I)->Type,
    void:Type, absurd:fn<t:meta Type>(void)->t,
    empty:fn<i:meta I>(mem(nil,i))->void,
    head:fn<a:meta I,xs:meta L>()->mem(cons(a,xs),a),
    tail:fn<a:meta I,xs:meta L,i:meta I>(mem(xs,i))->mem(cons(a,xs),i),
    split:fn<a:meta I,xs:meta L,i:meta I,t:meta Type>(
        mem(cons(a,xs),i),fn(Path<I>(i,a))->t,fn(mem(xs,i))->t)->t,
    rest:fn<a:meta I,xs:meta L>(sorted(cons(a,xs)))->sorted(xs),
    strict:fn<a:meta I,xs:meta L,i:meta I>(sorted(cons(a,xs)),mem(xs,i))->lt(a,i),
    asym:fn<a:meta I,b:meta I>(lt(a,b),lt(b,a))->void
): forall xs:L. forall ys:L. sorted(xs) implies sorted(ys) implies
    (forall i:I. mem(xs,i) implies mem(ys,i)) implies
    (forall i:I. mem(ys,i) implies mem(xs,i)) implies xs == ys
proof {
    have decompose: forall p:fn(L)->Type. p(nil) implies
        (forall a:I. forall xs:L. p(cons(a,xs))) implies forall xs:L. p(xs)
        by intro(p,n,c), exact(lists(p,n,|a:I| |xs:L| |ih:p(xs)| c(a,xs)));
    have flip: forall a:I. forall b:I. (a == b) implies b == a
        by intro(a,b,e), rewrite(e), reflexivity;
    have clash: forall a:I. forall b:I. (b == a) implies lt(a,b) implies void
        by intro(a,b,e), rewrite(e), intro(edge), exact(asym(a,a,edge,edge));
    have heads: forall x:I. forall xs:L. forall y:I. forall ys:L.
        sorted(cons(x,xs)) implies sorted(cons(y,ys)) implies
        mem(cons(y,ys),x) implies mem(cons(x,xs),y) implies x == y
        by intro(x,xs,y,ys,l,r,m,n), exact(split(y,ys,x,(x == y),m,
            |e:Path<I>(x,y)| e,
            |u:mem(ys,x)| split(x,xs,y,(x == y),n,flip(y,x),
                |w:mem(xs,y)| absurd((x == y),
                    asym(x,y,strict(x,xs,y,l,w),strict(y,ys,x,r,u))))));
    have strip: forall a:I. forall xs:L. forall ys:L. sorted(cons(a,xs)) implies
        (forall i:I. mem(cons(a,xs),i) implies mem(cons(a,ys),i)) implies
        forall i:I. mem(xs,i) implies mem(ys,i)
        by intro(a,xs,ys,l,f,i,m), exact(split(a,ys,i,mem(ys,i),f(i,tail(a,xs,i,m)),
            |e:Path<I>(i,a)| absurd(mem(ys,i),clash(a,i,e,strict(a,xs,i,l,m))),
            |h:mem(ys,i)| h));
    have congruent: forall a:I. forall xs:L. forall ys:L. (xs == ys) implies
        cons(a,xs) == cons(a,ys)
        by intro(a,xs,ys,e), rewrite(e), reflexivity;
    have join: forall x:I. forall xs:L. forall y:I. forall ys:L. (x == y) implies
        sorted(cons(x,xs)) implies sorted(cons(y,ys)) implies
        (forall i:I. mem(cons(x,xs),i) implies mem(cons(y,ys),i)) implies
        (forall i:I. mem(cons(y,ys),i) implies mem(cons(x,xs),i)) implies
        (sorted(xs) implies sorted(ys) implies
            (forall i:I. mem(xs,i) implies mem(ys,i)) implies
            (forall i:I. mem(ys,i) implies mem(xs,i)) implies xs == ys) implies
        cons(x,xs) == cons(y,ys)
        by intro(x,xs,y,ys,eq), rewrite < eq, intro(l,r,f,g,ih), exact(congruent(x,xs,ys,
            ih(rest(x,xs,l),rest(x,ys,r),strip(x,xs,ys,l,f),strip(x,ys,xs,r,g))));
    have neither: sorted(nil) implies sorted(nil) implies
        (forall i:I. mem(nil,i) implies mem(nil,i)) implies
        (forall i:I. mem(nil,i) implies mem(nil,i)) implies nil == nil
        by intro(l,r,f,g), reflexivity;
    have right: forall y:I. forall ys:L. sorted(nil) implies sorted(cons(y,ys)) implies
        (forall i:I. mem(nil,i) implies mem(cons(y,ys),i)) implies
        (forall i:I. mem(cons(y,ys),i) implies mem(nil,i)) implies nil == cons(y,ys)
        by intro(y,ys,l,r,f,g), exact(absurd((nil == cons(y,ys)),empty(y,g(y,head(y,ys)))));
    have left: forall x:I. forall xs:L. sorted(cons(x,xs)) implies sorted(nil) implies
        (forall i:I. mem(cons(x,xs),i) implies mem(nil,i)) implies
        (forall i:I. mem(nil,i) implies mem(cons(x,xs),i)) implies cons(x,xs) == nil
        by intro(x,xs,l,r,f,g), exact(absurd((cons(x,xs) == nil),empty(x,f(x,head(x,xs)))));
    have base: forall ys:L. sorted(nil) implies sorted(ys) implies
        (forall i:I. mem(nil,i) implies mem(ys,i)) implies
        (forall i:I. mem(ys,i) implies mem(nil,i)) implies nil == ys
        by exact(decompose(|ys:L| sorted(nil) implies sorted(ys) implies
            (forall i:I. mem(nil,i) implies mem(ys,i)) implies
            (forall i:I. mem(ys,i) implies mem(nil,i)) implies nil == ys,neither,right));
    have both: forall x:I. forall xs:L.
        (forall zs:L. sorted(xs) implies sorted(zs) implies
            (forall i:I. mem(xs,i) implies mem(zs,i)) implies
            (forall i:I. mem(zs,i) implies mem(xs,i)) implies xs == zs) implies
        forall y:I. forall ys:L. sorted(cons(x,xs)) implies sorted(cons(y,ys)) implies
        (forall i:I. mem(cons(x,xs),i) implies mem(cons(y,ys),i)) implies
        (forall i:I. mem(cons(y,ys),i) implies mem(cons(x,xs),i)) implies
        cons(x,xs) == cons(y,ys)
        by intro(x,xs,ih,y,ys,l,r,f,g), exact(join(x,xs,y,ys,
            heads(x,xs,y,ys,l,r,f(x,head(x,xs)),g(y,head(y,ys))),l,r,f,g,ih(ys)));
    have step: forall x:I. forall xs:L.
        (forall zs:L. sorted(xs) implies sorted(zs) implies
            (forall i:I. mem(xs,i) implies mem(zs,i)) implies
            (forall i:I. mem(zs,i) implies mem(xs,i)) implies xs == zs) implies
        forall ys:L. sorted(cons(x,xs)) implies sorted(ys) implies
            (forall i:I. mem(cons(x,xs),i) implies mem(ys,i)) implies
            (forall i:I. mem(ys,i) implies mem(cons(x,xs),i)) implies cons(x,xs) == ys
        by intro(x,xs,ih), exact(decompose(|ys:L| sorted(cons(x,xs)) implies sorted(ys) implies
            (forall i:I. mem(cons(x,xs),i) implies mem(ys,i)) implies
            (forall i:I. mem(ys,i) implies mem(cons(x,xs),i)) implies cons(x,xs) == ys,
            left(x,xs),both(x,xs,ih)));
    exact(lists(|xs:L| forall ys:L. sorted(xs) implies sorted(ys) implies
        (forall i:I. mem(xs,i) implies mem(ys,i)) implies
        (forall i:I. mem(ys,i) implies mem(xs,i)) implies xs == ys,base,step));
}"#;

fn telescope<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::pi(domain, body))
}

// Rebuild the full type, including the local laws. Each domain is scoped
// under all preceding binders. No type or binder is copied from the worker.
fn statement(forward_twice: bool) -> Term {
    let (v, pi, app, eq) = (Term::var, Term::pi, Term::app, Term::id_ty);
    let u = || Term::universe(0);
    let call = |f, x, y| app(app(v(f), x), y);
    let step = telescope(
        [v(5), v(5), app(v(3), v(0))],
        app(v(4), call(5, v(2), v(1))),
    );
    let lists = telescope(
        [pi(v(2), u()), app(v(0), v(2)), step, v(5)],
        app(v(3), v(0)),
    );
    let empty = telescope([v(9), call(5, v(8), v(0))], v(3));
    let head = telescope([v(10), v(10)], call(7, call(9, v(1), v(0)), v(1)));
    let tail = telescope(
        [v(11), v(11), v(13), call(9, v(1), v(0))],
        call(10, call(12, v(3), v(2)), v(1)),
    );
    let split = telescope(
        [
            v(12),
            v(12),
            v(14),
            u(),
            call(11, call(13, v(3), v(2)), v(1)),
            pi(eq(v(17), v(2), v(4)), v(2)),
            pi(call(13, v(4), v(3)), v(3)),
        ],
        v(3),
    );
    let rest = telescope(
        [v(13), v(13), app(v(9), call(12, v(1), v(0)))],
        app(v(10), v(1)),
    );
    let strict = telescope(
        [
            v(14),
            v(14),
            v(16),
            app(v(11), call(14, v(2), v(1))),
            call(13, v(2), v(1)),
        ],
        call(12, v(4), v(2)),
    );
    let asym = telescope(
        [v(15), v(16), call(10, v(1), v(0)), call(11, v(1), v(2))],
        v(11),
    );

    // Under xs, ys, sorted(xs), sorted(ys), the first inclusion goes
    // from xs to ys. The second must go back despite the extra binder.
    let forward = telescope([v(20), call(16, v(4), v(0))], call(17, v(4), v(1)));
    let (src, dst) = if forward_twice { (5, 5) } else { (4, 6) };
    let second = telescope([v(21), call(17, v(src), v(0))], call(18, v(dst), v(1)));
    let conclusion = telescope(
        [
            v(15),
            v(16),
            app(v(12), v(1)),
            app(v(13), v(1)),
            forward,
            second,
        ],
        eq(v(21), v(5), v(4)),
    );
    telescope(
        [
            u(),
            u(),
            v(0),
            pi(v(2), pi(v(2), v(3))),
            lists,
            pi(v(3), pi(v(5), u())),
            pi(v(4), u()),
            pi(v(6), pi(v(7), u())),
            u(),
            pi(u(), pi(v(1), v(1))),
            empty,
            head,
            tail,
            split,
            rest,
            strict,
            asym,
        ],
        conclusion,
    )
}

#[test]
fn both_inclusions_determine_every_strictly_ordered_list() {
    let report = check(PROFILE, NAME, LAW, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 17);
    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.statement, statement(false));
    lists::specialize(&report, &[&["I", "L", "nil", "cons", "lists"]]);
    relabel::check(NAME, judgment, statement(true));
}

#[test]
fn both_order_bounds_and_membership_directions_are_essential() {
    let ordered = "): forall xs:L. forall ys:L. sorted(xs) implies sorted(ys) implies";
    for (old, new) in [
        (
            ordered,
            "): forall xs:L. forall ys:L. sorted(xs) implies sorted(xs) implies",
        ),
        (
            ordered,
            "): forall xs:L. forall ys:L. sorted(ys) implies sorted(ys) implies",
        ),
        (
            "(forall i:I. mem(xs,i) implies mem(ys,i)) implies\n    (forall i:I. mem(ys,i)",
            "(forall i:I. mem(ys,i) implies mem(xs,i)) implies\n    (forall i:I. mem(ys,i)",
        ),
        (
            "(forall i:I. mem(ys,i) implies mem(xs,i)) implies xs == ys\nproof",
            "(forall i:I. mem(xs,i) implies mem(ys,i)) implies xs == ys\nproof",
        ),
        ("strip(x,ys,xs,r,g)", "strip(x,xs,ys,l,f)"),
        ("f(i,tail(a,xs,i,m))", "f(a,head(a,xs))"),
        ("strict(y,ys,x,r,u)", "strict(x,xs,y,l,w)"),
        (
            "sorted(cons(a,xs)))->sorted(xs)",
            "sorted(cons(a,xs)))->sorted(cons(a,xs))",
        ),
    ] {
        reject_pi(NAME, LAW, old, new);
    }
}

// Independent boundary controls on false < true. The left list is [x]
// or [x,true], the right list [a,b]. Test membership at both possible IDs.
// Only the second order check changes in the two refutations.
const PAIRS: &str = r#"fn contains(x:Bool, y:Bool, two:Bool, i:Bool)->Bool {
    (x==i) || (two && (y==i))
}
fn boundary(x:Bool, two:Bool, a:Bool, b:Bool)->Bool
    requires !two || !x
    requires !a && b
    ensures result
{
    let zeros = contains(x,true,two,false) == contains(a,b,true,false);
    let ones = contains(x,true,two,true) == contains(a,b,true,true);
    let equal = two && (x==a) && b;
    !(zeros && ones) || equal
}"#;

#[test]
fn duplicates_and_permutations_preserve_membership_but_break_equality() {
    let valid = check(finite::PROFILE, "boundary", PAIRS, SourceOutcome::Verified);
    assert_eq!(valid.implementation.unwrap().input_cases, 16);
    for (condition, expected) in [
        ("!a || b", ["false", "false", "false", "false"]), // [0] vs [0,0]
        ("a!=b", ["false", "true", "true", "false"]),      // [0,1] vs [1,0]
    ] {
        let source = PAIRS.replace("!a && b", condition);
        let report = check(
            finite::PROFILE,
            "boundary",
            &source,
            SourceOutcome::Rejected,
        );
        assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
        assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
        let witness = report.counterexample.unwrap();
        assert!(witness.arguments.iter().map(|x| x.as_str()).eq(expected));
        let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
        assert_eq!(replay.outcome, ReplayOutcome::Accepted);
        assert_eq!(replay, witness.native);
    }
}
