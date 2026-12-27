//! GST f149e5ee, examples/partial-event/Exact.lean, uniqueId.
//! Prove injectivity of key on members of one sorted candidate list,
//! as required by exact_membership. No global injectivity or decision
//! procedure on candidates is assumed. The order test on Nat and loBound
//! still have to establish rest and strict for the concrete representation.
//! Only the elimination directions of membership are needed here.
#[path = "gst_unique_ids/composition.rs"]
mod composition;
#[path = "gst_support/exact.rs"]
mod exact;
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

const NAME: &str = "unique_ids";
const LAW: &str = r#"public theorem unique_ids(
    C:Type, L:Type, nil:L, cons:fn(C,L)->L,
    lists:fn<pred:meta fn(L)->Type>(
        pred(nil),fn<x:meta C,xs:meta L>(pred(xs))->pred(cons(x,xs))
    )->fn<xs:meta L>()->pred(xs),
    I:Type, key:fn(C)->I, mem:fn(L,C)->Type, sorted:fn(L)->Type, lt:fn(I,I)->Type,
    void:Type, absurd:fn<t:meta Type>(void)->t,
    empty:fn<p:meta C>(mem(nil,p))->void,
    split:fn<a:meta C,xs:meta L,p:meta C,t:meta Type>(
        mem(cons(a,xs),p),fn(Path<C>(p,a))->t,fn(mem(xs,p))->t)->t,
    rest:fn<a:meta C,xs:meta L>(sorted(cons(a,xs)))->sorted(xs),
    strict:fn<a:meta C,xs:meta L,p:meta C>(sorted(cons(a,xs)),mem(xs,p))->lt(key(a),key(p)),
    asym:fn<i:meta I,j:meta I>(lt(i,j),lt(j,i))->void
): forall xs:L. sorted(xs) implies forall p:C. forall q:C.
    mem(xs,p) implies mem(xs,q) implies (key(p) == key(q)) implies p == q
proof {
    have flip: forall i:I. forall j:I. (i == j) implies j == i
        by intro(i,j,e), rewrite(e), reflexivity;
    have heads: forall a:C. forall p:C. forall q:C. (p == a) implies (q == a) implies p == q
        by intro(a,p,q,e,f), rewrite(e), rewrite(f), reflexivity;
    have clash: forall i:I. forall j:I. (i == j) implies lt(i,j) implies void
        by intro(i,j,e), rewrite(e), intro(edge), exact(asym(j,j,edge,edge));
    have separate: forall a:C. forall xs:L. sorted(cons(a,xs)) implies forall p:C. forall q:C.
        (p == a) implies mem(xs,q) implies (key(p) == key(q)) implies void
        by intro(a,xs,l,p,q,e), rewrite(e), intro(v,h),
           exact(clash(key(a),key(q),h,strict(a,xs,q,l,v)));
    have base: sorted(nil) implies forall p:C. forall q:C.
        mem(nil,p) implies mem(nil,q) implies (key(p) == key(q)) implies p == q
        by intro(l,p,q,m,n,h), exact(absurd((p == q),empty(p,m)));
    have step: forall a:C. forall xs:L.
        (sorted(xs) implies forall p:C. forall q:C.
            mem(xs,p) implies mem(xs,q) implies (key(p) == key(q)) implies p == q) implies
        sorted(cons(a,xs)) implies forall p:C. forall q:C.
            mem(cons(a,xs),p) implies mem(cons(a,xs),q) implies (key(p) == key(q)) implies p == q
        by intro(a,xs,ih,l,p,q,m,n,h), exact(split(a,xs,p,(p == q),m,
            |e:Path<C>(p,a)| split(a,xs,q,(p == q),n,heads(a,p,q,e),
                |v:mem(xs,q)| absurd((p == q),separate(a,xs,l,p,q,e,v,h))),
            |u:mem(xs,p)| split(a,xs,q,(p == q),n,
                |e:Path<C>(q,a)| absurd((p == q),separate(a,xs,l,q,p,e,u,flip(key(p),key(q),h))),
                |v:mem(xs,q)| ih(rest(a,xs,l),p,q,u,v,h))));
    exact(lists(|xs:L| sorted(xs) implies forall p:C. forall q:C.
        mem(xs,p) implies mem(xs,q) implies (key(p) == key(q)) implies p == q,base,step));
}"#;

fn telescope<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::pi(domain, body))
}

// Rebuild the full judgment independently of the elaborator. The first
// five parameters are C, L, nil, cons and the list induction principle.
// Shared signature through asym. No hypothesis of global key injectivity.
fn unique_prefix(conclusion: Term) -> Term {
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
    let empty = telescope([v(11), call(5, v(10), v(0))], v(3));
    let split = telescope(
        [
            v(12),
            v(12),
            v(14),
            u(),
            call(9, call(13, v(3), v(2)), v(1)),
            pi(eq(v(17), v(2), v(4)), v(2)),
            pi(call(11, v(4), v(3)), v(3)),
        ],
        v(3),
    );
    let rest = telescope(
        [v(13), v(13), app(v(7), call(12, v(1), v(0)))],
        app(v(8), v(1)),
    );
    let strict = telescope(
        [
            v(14),
            v(14),
            v(16),
            app(v(9), call(14, v(2), v(1))),
            call(11, v(2), v(1)),
        ],
        call(10, app(v(13), v(4)), app(v(13), v(2))),
    );
    let asym = telescope(
        [v(10), v(11), call(8, v(1), v(0)), call(9, v(1), v(2))],
        v(9),
    );
    telescope(
        [
            u(),
            u(),
            v(0),
            pi(v(2), pi(v(2), v(3))),
            lists,
            u(),
            pi(v(5), v(1)),
            pi(v(5), pi(v(7), u())),
            pi(v(6), u()),
            pi(v(3), pi(v(4), u())),
            u(),
            pi(u(), pi(v(1), v(1))),
            empty,
            split,
            rest,
            strict,
            asym,
        ],
        conclusion,
    )
}

fn statement(self_comparison: bool) -> Term {
    let (v, app, eq) = (Term::var, Term::app, Term::id_ty);
    let call = |f, x, y| app(app(v(f), x), y);
    // Under xs, sorted(xs), p, q and both memberships, p and q are
    // at offsets 3 and 2. The conclusion lives in C, not the ID type I.
    let rhs = if self_comparison { 3 } else { 2 };
    let conclusion = telescope(
        [
            v(15),
            app(v(9), v(0)),
            v(18),
            v(19),
            call(13, v(3), v(1)),
            call(14, v(4), v(1)),
            eq(v(17), app(v(16), v(3)), app(v(16), v(rhs))),
        ],
        eq(v(23), v(4), v(3)),
    );
    unique_prefix(conclusion)
}

#[test]
fn equal_ids_identify_candidates_within_one_sorted_list() {
    let report = check(PROFILE, NAME, LAW, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 17);
    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.statement, statement(false));
    lists::specialize(&report, &[&["C", "L", "nil", "cons", "lists"]]);
    // Replacing key(p) = key(q) by reflexivity would identify any two
    // members of a sorted list, even when their keys differ.
    relabel::check(NAME, judgment, statement(true));
}

#[test]
fn both_memberships_and_the_recursive_step_are_checked() {
    let goal = "mem(xs,p) implies mem(xs,q) implies (key(p) == key(q)) implies p == q\nproof";
    for (old, new) in [
        (
            goal,
            "mem(xs,p) implies mem(xs,p) implies (key(p) == key(q)) implies p == q\nproof",
        ),
        (
            goal,
            "mem(xs,q) implies mem(xs,q) implies (key(p) == key(q)) implies p == q\nproof",
        ),
        (
            "(key(p) == key(q)) implies p == q\nproof",
            "(key(p) == key(p)) implies p == q\nproof",
        ),
        (
            "mem(xs,p))->lt(key(a),key(p))",
            "mem(xs,p))->lt(key(p),key(p))",
        ),
        (
            "sorted(cons(a,xs)))->sorted(xs)",
            "sorted(cons(a,xs)))->sorted(cons(a,xs))",
        ),
        ("heads(a,p,q,e)", "heads(a,q,p,e)"),
        ("separate(a,xs,l,p,q,e,v,h)", "separate(a,xs,l,p,q,e,n,h)"),
        ("flip(key(p),key(q),h)", "h"),
        ("ih(rest(a,xs,l),p,q,u,v,h)", "ih(rest(a,xs,l),p,q,v,u,h)"),
    ] {
        reject_pi(NAME, LAW, old, new);
    }
}

// A separate boundary example for the use of unique_ids by exact_membership.
// Interpret false and true as 0 and 1. The candidates (i,[a]), (j,[b])
// have one position [0] and the observation is some [some 0].
// Retained IDs are exactly the image of compatible candidates. Can either
// candidate inherit a retained ID despite its own incompatible output?
const OWNERS: &str = r#"fn kept(k:Bool,i:Bool,j:Bool,a:Bool,b:Bool)->Bool {
    ((k==i) && !a) || ((k==j) && !b)
}
fn two_candidates(i:Bool,j:Bool,a:Bool,b:Bool)->Bool
    requires i!=j
    ensures result
{
    (kept(i,i,j,a,b) == !a) && (kept(j,i,j,a,b) == !b)
}"#;

#[test]
fn a_shared_id_can_keep_an_incompatible_candidate() {
    let name = "two_candidates";
    let valid = check(finite::PROFILE, name, OWNERS, SourceOutcome::Verified);
    assert_eq!(valid.implementation.unwrap().input_cases, 16);
    let without_distinct_ids = OWNERS.replace("requires i!=j", "");
    let report = check(
        finite::PROFILE,
        name,
        &without_distinct_ids,
        SourceOutcome::Rejected,
    );
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.unwrap();
    assert!(
        witness
            .arguments
            .iter()
            .map(|x| x.as_str())
            .eq(["false", "false", "false", "true"])
    );
    let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, witness.native);
}
