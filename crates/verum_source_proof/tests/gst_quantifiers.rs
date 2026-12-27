//! GSTPort.Joint supplies incoming legs from one incidence node. A node
//! need not be a phase. Check all three cases of the incidence eliminator,
//! even if the destinations and diagonals of the pair factors can vary.
//! The concrete orbit and the delay classification are separate obligations.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "no_common_source";
const SOURCE: &str = r#"
public theorem no_common_source(
    phase:Type, value:Type, left:value, now:fn(phase)->value, later:fn(phase)->value,
    D:Type, a:D, b:D, c:D,
    node:Type, base:fn(phase)->node, vertex:fn(D)->node, cap:node,
    into:fn(node,D)->Type, r:Type,
    read_a:fn<i:meta phase>(into(base(i),a))->Path<value>(now(i),left),
    read_b:fn<i:meta phase>(into(base(i),b))->Path<value>(later(i),left),
    changed:fn<i:meta phase>(into(base(i),c),Path<value>(now(i),later(i)))->r,
    at_vertex:fn<v:meta D,x:meta D>(into(vertex(v),x))->Path<D>(v,x),
    distinct:fn(Path<D>(a,b))->r,
    at_cap:fn<x:meta D>(into(cap,x))->r,
    split:fn<t:meta node,p:meta fn(node)->Type>(
        fn<i:meta phase>()->p(base(i)),fn<v:meta D>()->p(vertex(v)),p(cap))->p(t)
): (exists src:node. forall x:D. forall y:D. exists leg:into(src,x). into(src,y)) implies r
proof {
    intro(q);
    obtain (s,pairs) from q;
    have ab: exists ha:into(s,a). into(s,b) by exact(pairs(a,b));
    have ac: exists ha:into(s,a). into(s,c) by exact(pairs(a,c));
    have same: forall i:phase. forall ha:into(base(i),a). forall hb:into(base(i),b).
        now(i) == later(i)
        by intro(i,ha,hb), rewrite(read_a(i,ha)), rewrite(read_b(i,hb)), reflexivity;
    have equal: forall v:D. forall f:into(vertex(v),a). forall g:into(vertex(v),b). a == b
        by intro(v,f,g), rewrite < at_vertex(v,a,f), exact(at_vertex(v,b,g));
    exact(split(s,
        |t:node| into(t,a) implies into(t,b) implies into(t,c) implies r,
        |i:phase| |f:into(base(i),a)| |g:into(base(i),b)| |h:into(base(i),c)|
            changed(i,h,same(i,f,g)),
        |v:D| |f:into(vertex(v),a)| |g:into(vertex(v),b)| |h:into(vertex(v),c)|
            distinct(equal(v,f,g)),
        |f:into(cap,a)| |g:into(cap,b)| |h:into(cap,c)| at_cap(a,f),
        ab.0,ab.1,ac.1));
}
"#;

#[test]
fn a_shared_source_is_impossible_even_with_separate_pair_legs() {
    let report = check(PROFILE, NAME, SOURCE, SourceOutcome::Verified);
    // Read the expected goal independently of the generated certificate.
    // Each leg must start at the same source, including after binding leg.
    let symbol = |name: &str, depth: usize| {
        let offset = report
            .telescope
            .iter()
            .rev()
            .position(|b| b.name.as_deref() == Some(name))
            .unwrap();
        Term::var(offset + depth)
    };
    let v = Term::var;
    let pi = Term::pi;
    let sigma = Term::sigma;
    let leg = |depth, src, x| Term::app(Term::app(symbol("into", depth), v(src)), v(x));
    let shared = sigma(
        symbol("node", 0),
        pi(
            symbol("D", 1),
            pi(symbol("D", 2), sigma(leg(3, 2, 1), leg(4, 3, 1))),
        ),
    );
    assert_eq!(report.telescope.len(), 22);
    assert_eq!(report.conclusion, Some(pi(shared, symbol("r", 1))));

    // Replace both advertised types, keeping the original term. The new
    // source depends on x and y. The kernel itself must reject this.
    let per_pair = pi(
        symbol("D", 0),
        pi(
            symbol("D", 1),
            sigma(symbol("node", 2), sigma(leg(3, 0, 2), leg(4, 1, 2))),
        ),
    );
    let mut wrong = report.judgment.unwrap();
    wrong.statement = report
        .telescope
        .iter()
        .rev()
        .fold(pi(per_pair, symbol("r", 1)), |body, binder| {
            pi(binder.domain.clone(), body)
        });
    wrong.certificate.claimed_type = wrong.statement.clone();
    let result = admission::replay(&serde_json::to_vec(&wrong).unwrap());
    assert_eq!(result.outcome, ReplayOutcome::Rejected);
    assert_eq!(result.diagnostic.unwrap().code, "type_mismatch");

    for (old, new) in [
        (
            "exists src:node. forall x:D. forall y:D.",
            "forall x:D. forall y:D. exists src:node.",
        ),
        ("ab.0,ab.1,ac.1", "ab.0,ab.1,ab.1"),
        ("distinct(equal(v,f,g))", "distinct(equal(v,f,h))"),
        ("at_cap(a,f)", "at_cap(b,f)"),
    ] {
        reject_pi(NAME, SOURCE, old, new);
    }
}
