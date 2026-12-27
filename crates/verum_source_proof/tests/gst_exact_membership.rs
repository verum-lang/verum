//! GST f149e5ee, examples/partial-event/{PartialEvent,Exact}.lean.
//! The pointwise part of checkExact, parameterized by candidate membership,
//! compatibility at a fixed observation, and retained ID membership. Both
//! implications are proved. Uniqueness of candidate IDs is a hypothesis.
//! Membership cannot observe order or duplicates. The computation of wanted,
//! ordered lists, their extensionality, and the other quickIff clauses remain open.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_common::Text;
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "exact_membership";

fn theorem() -> Text {
    // These abbreviations expand to plain source. In particular neither
    // connective is an abstract relation supplied by the caller.
    let both = "(|a:Type| |b:Type| exists x:a. b)";
    let iff = "(|a:Type| |b:Type| exists f:fn(a)->b. b implies a)";
    let witness = "(exists q:C. exists m:candidate(q). exists e:Path<I>(key(q),i). compatible(q))";
    let image = format!("(forall i:I. {iff}(retained(i),{witness}))");
    let kept = "(exists j:I. exists k:retained(j). j == key(p))";
    let origin = "(exists q:C. exists m:candidate(q). key(q) == i)";
    let rows = format!("(forall p:C. candidate(p) implies {iff}({kept},compatible(p)))");
    let exact = format!("{both}({rows}, (forall i:I. retained(i) implies {origin}))");

    format!(
        r#"public theorem exact_membership(
    C:Type, I:Type, key:fn(C)->I,
    candidate:fn(C)->Type, compatible:fn(C)->Type, retained:fn(I)->Type,
    unique:fn<x:meta C,y:meta C>(
        candidate(x),candidate(y),Path<I>(key(x),key(y)))->Path<C>(x,y)
): {iff}({image},{exact})
proof {{
    have keep: forall i:I. (exists j:I. exists k:retained(j). j == i) implies retained(i)
        by intro(i,z), rewrite < (z.1.1), exact(z.1.0);
    have identify: forall p:C. candidate(p) implies
        (exists q:C. exists n:candidate(q). exists e:Path<I>(key(q),key(p)). compatible(q))
        implies compatible(p)
        by intro(p,m,w), rewrite < unique(w.0,p,w.1.0,m,w.1.1.0), exact(w.1.1.1);
    have sound: {image} implies forall p:C. candidate(p) implies {kept} implies compatible(p)
        by intro(h,p,m,k), exact(identify(p,m,h(key(p)).0(keep(key(p),k))));
    have forget: forall i:I. {witness} implies {origin}
        by intro(i,w), exact((w.0,(w.1.0,w.1.1.0)));
    have forward: {image} implies {exact}
        by intro(h), exact((
            |p:C| |m:candidate(p)| (sound(h,p,m),
                |c:compatible(p)| (key(p),(h(key(p)).1((p,(m,(@builtin_refl(key(p)),c)))),
                    @builtin_refl(key(p))))),
            |i:I| |r:retained(i)| forget(i,h(i).0(r))));

    have flip: forall i:I. forall j:I. (i == j) implies (j == i)
        by intro(i,j,e), rewrite(e), reflexivity;
    have expand: {exact} implies forall i:I. retained(i) implies {origin} implies {witness}
        by intro(ex,i,r,w), exact((w.0,(w.1.0,(w.1.1,
            ex.0(w.0,w.1.0).0((i,(r,flip(key(w.0),i,w.1.1))))))));
    have retain: {exact} implies forall i:I. {witness} implies retained(i)
        by intro(ex,i,w), rewrite < (w.1.1.0), exact(keep(key(w.0),ex.0(w.0,w.1.0).1(w.1.1.1)));
    have reverse: {exact} implies {image}
        by intro(ex,i), exact((|r:retained(i)| expand(ex,i,r,ex.1(i,r)),retain(ex,i)));
    exact((forward,reverse));
}}"#
    )
    .into()
}

// Reconstruct the closed goal independently. Under its seven binders
// 6..0 denote C, I, key, candidate, compatible, retained, unique.
fn statement(swap_predicates_in_rows: bool) -> Term {
    let v = Term::var;
    let pi = Term::pi;
    let sigma = Term::sigma;
    let eq = Term::id_ty;
    let app = Term::app;
    let u = || Term::universe(0);
    let binary = |body, a, b| app(app(Term::lam(u(), Term::lam(u(), body)), a), b);
    let iff = |a, b| binary(sigma(pi(v(1), v(1)), pi(v(1), v(3))), a, b);
    let compatible_owner = sigma(
        v(7),
        sigma(
            app(v(5), v(0)),
            sigma(eq(v(8), app(v(7), v(1)), v(2)), app(v(6), v(2))),
        ),
    );
    let image = pi(v(5), iff(app(v(2), v(0)), compatible_owner));
    let kept = sigma(
        v(7),
        sigma(app(v(4), v(0)), eq(v(9), v(1), app(v(8), v(3)))),
    );
    let (member, compatible) = if swap_predicates_in_rows {
        (3, 5)
    } else {
        (4, 4)
    };
    let rows = pi(
        v(6),
        pi(app(v(member), v(0)), iff(kept, app(v(compatible), v(1)))),
    );
    let origin = sigma(
        v(8),
        sigma(app(v(6), v(0)), eq(v(9), app(v(8), v(1)), v(3))),
    );
    let no_invention = pi(v(5), pi(app(v(2), v(0)), origin));
    let exact = binary(sigma(v(1), v(1)), rows, no_invention);
    let unique = [
        v(5),
        v(6),
        app(v(4), v(1)),
        app(v(5), v(1)),
        eq(v(8), app(v(7), v(3)), app(v(7), v(2))),
    ]
    .into_iter()
    .rev()
    .fold(eq(v(10), v(4), v(3)), |body, domain| pi(domain, body));
    [
        u(),
        u(),
        pi(v(1), v(1)),
        pi(v(2), u()),
        pi(v(3), u()),
        pi(v(3), u()),
        unique,
    ]
    .into_iter()
    .rev()
    .fold(iff(image, exact), |body, domain| pi(domain, body))
}

#[test]
fn exact_iff_retained_ids_are_the_compatible_image() {
    let source = theorem();
    let report = check(PROFILE, NAME, &source, SourceOutcome::Verified);
    let mut judgment = report.judgment.unwrap();
    assert_eq!(judgment.statement, statement(false));

    // A well-formed permutation of two C -> Type predicates on just the
    // Exact side cannot reuse this proof, even if both type fields agree.
    judgment.statement = statement(true);
    judgment.certificate.claimed_type = judgment.statement.clone();
    let replay = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Rejected);
    assert_eq!(replay.diagnostic.unwrap().code, "type_mismatch");
}

#[test]
fn equality_direction_membership_and_compatibility_are_not_interchangeable() {
    let source = theorem();
    for (old, new) in [
        (
            "unique(w.0,p,w.1.0,m,w.1.1.0)",
            "unique(p,w.0,m,w.1.0,w.1.1.0)",
        ),
        (
            "(m,(@builtin_refl(key(p)),c))",
            "(c,(@builtin_refl(key(p)),m))",
        ),
        ("(w.0,(w.1.0,w.1.1.0))", "(w.0,(w.1.0,@builtin_refl(i)))"),
        ("flip(key(w.0),i,w.1.1)", "w.1.1"),
        ("ex.0(w.0,w.1.0).1(w.1.1.1)", "ex.0(w.0,w.1.1.1).1(w.1.0)"),
    ] {
        reject_pi(NAME, &source, old, new);
    }
}
