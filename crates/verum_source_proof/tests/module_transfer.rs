//! Scoped cross-file consequences. Every extra hypothesis is explicit in
//! the consumer. These do not discharge the concrete model assumptions.
#![cfg(unix)]

use serde_json::json;
use std::path::Path;
use verum_common::List;
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{PROFILE, modules};

fn transfer(dependencies: &[(&str, &str)], consumer: &str, correct: &str, wrong: &str) {
    let bundle = |root: &str| {
        let mut files = List::from_iter([json!({"name": "claim", "source": root})]);
        files.extend(dependencies.iter().map(|(name, source)| {
            json!({
                "name": name, "source": source
            })
        }));
        serde_json::to_vec(&json!({
            "schema": modules::REQUEST_SCHEMA,
            "profile": PROFILE,
            "root": "claim",
            "modules": files
        }))
        .unwrap()
    };
    let worker = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let bytes = bundle(consumer);
    let approved = modules::review(worker, &bytes).expect("the composed proof must type check");
    let root = approved.evidence.last().unwrap();
    assert_eq!(root.name.as_str(), "claim");
    assert_eq!(root.imports.len(), dependencies.len());
    for (name, source) in dependencies {
        let node = approved
            .evidence
            .iter()
            .find(|node| node.name.as_str() == *name)
            .unwrap();
        assert_eq!(
            node.source.sha256,
            verum_source_proof::sha256(source.as_bytes())
        );
    }
    let receipt = modules::replay(worker, worker, &bytes, &approved.goal);
    assert_eq!(
        receipt.outcome(),
        ReplayOutcome::Accepted,
        "{:?}",
        receipt.diagnostic()
    );
    assert_eq!(receipt.native().len(), dependencies.len() + 1);
    assert!(receipt.native().iter().all(|native| {
        native.accepted
            && native.is_consistent()
            && native
                .worker
                .is_some_and(|worker| worker.installed.is_some())
    }));

    // Fresh review distinguishes a type failure from a changed source digest.
    assert_eq!(consumer.matches(correct).count(), 1);
    let mutation = bundle(&consumer.replace(correct, wrong));
    let failure = modules::review(worker, &mutation).unwrap_err();
    assert_eq!(failure.module.as_deref(), Some("claim"));
    assert_eq!(failure.diagnostic.code, "ill_typed_source", "{failure:?}");
    let stale = modules::replay(worker, worker, &mutation, &approved.goal);
    assert_ne!(stale.outcome(), ReplayOutcome::Accepted);
    assert!(stale.native().is_empty());
}

#[test]
fn pairwise_evidence_does_not_supply_a_uniform_phase() {
    // T6159. Take the exact complete first declaration of each multi-theorem
    // fixture. One module admits one theorem. No hypothesis about time,
    // transition, parity or factorization is inferred by this argument.
    let pairs = include_str!("gst_port/witnesses.vr")
        .split_once("// One phase satisfying")
        .unwrap()
        .0;
    let obstruction = include_str!("gst_port/quantifiers.vr")
        .split_once("// Even choosing")
        .unwrap()
        .0;
    let claim = r#"
mount windows.three_windows;
mount obstruction.no_uniform_pairs;
public theorem no_uniformizer(
    phase:Type, value:Type, left:value, now:fn(phase)->value, later:fn(phase)->value,
    D:Type, a:D, b:D, c:D, member:fn(phase,D)->Type,
    split:fn<p:meta fn(D)->Type>(p(a),p(b),p(c))->fn<t:meta D>()->p(t),
    ll:phase, lr:phase, rl:phase,
    la:member(ll,a), lb:member(ll,b), ra:member(lr,a), rc:member(lr,c),
    sb:member(rl,b), sc:member(rl,c),
    read_a:fn<i:meta phase>(member(i,a))->Path<value>(now(i),left),
    read_b:fn<i:meta phase>(member(i,b))->Path<value>(later(i),left),
    r:Type, changed:fn<i:meta phase>(member(i,c),Path<value>(now(i),later(i)))->r
): ((forall x:D. forall y:D. exists i:phase. exists hx:member(i,x). member(i,y)) implies
     (exists i:phase. forall x:D. forall y:D. exists hx:member(i,x). member(i,y))) implies r
proof {
    intro(uniformize);
    have per_pair: forall x:D. forall y:D. exists i:phase. exists hx:member(i,x). member(i,y)
        by exact(three_windows(phase,D,a,b,c,member,split,ll,lr,rl,la,lb,ra,rc,sb,sc));
    exact(no_uniform_pairs(phase,value,left,now,later,D,a,b,c,member,read_a,read_b,r,changed,
        uniformize(per_pair)));
}"#;
    transfer(
        &[("windows", pairs), ("obstruction", obstruction)],
        claim,
        "uniformize(per_pair)",
        "per_pair",
    );
}

#[test]
fn positive_overlap_rules_out_a_zero_gap_given_nonvanishing() {
    // T6160. A new explicit apartness condition connects positivity to zero.
    // No matrix balance, connectivity or real/complex instance is derived.
    let claim = r#"
mount balance.overlap_excess;
public theorem nonzero_gap(
    R:Type, C:Type, mul:fn(R,R)->R, times:fn(C,C)->C,
    embed:fn(R)->C, inv:fn(R)->R, pos:fn(R)->Type, one:R,
    assoc:fn<x:meta R,y:meta R,z:meta R>()->Path<R>(mul(x,mul(y,z)),mul(mul(x,y),z)),
    comm:fn<x:meta R,y:meta R>()->Path<R>(mul(x,y),mul(y,x)),
    neutral:fn<x:meta R>()->Path<R>(mul(one,x),x),
    inverse:fn<x:meta R>(pos(x))->Path<R>(mul(inv(x),x),one),
    pos_inv:fn<x:meta R>(pos(x))->pos(inv(x)),
    pos_mul:fn<x:meta R,y:meta R>(pos(x),pos(y))->pos(mul(x,y)),
    product:fn<x:meta R,y:meta R>()->Path<C>(times(embed(x),embed(y)),embed(mul(x,y))),
    cancel:fn<x:meta R,y:meta C,z:meta C>(
        pos(x),Path<C>(times(embed(x),y),times(embed(x),z)))->Path<C>(y,z),
    alpha:R, a:R, coh:R, gap:C, dephasing:pos(alpha), coherence:pos(coh), active:pos(a),
    law:Path<C>(embed(mul(alpha,coh)),times(embed(a),gap)),
    zero:C, bottom:Type, apart:fn<e:meta R>(pos(e),Path<C>(embed(e),zero))->bottom
): (gap == zero) implies bottom
proof {
    intro(vanish);
    have positive_gap: exists e:R. exists h:pos(e). gap == embed(e)
        by exact(overlap_excess(R,C,mul,times,embed,inv,pos,one,assoc,comm,neutral,inverse,
            pos_inv,pos_mul,product,cancel,alpha,a,coh,gap,dephasing,coherence,active,law));
    obtain (e,(h,match_gap)) from positive_gap;
    have at_zero: embed(e) == zero by rewrite < (match_gap), exact(vanish);
    exact(apart(e,h,at_zero));
}"#;
    transfer(
        &[("balance", include_str!("gst_analysis/excess.vr"))],
        claim,
        "apart(e,h,at_zero)",
        "apart(a,active,at_zero)",
    );
}

#[test]
fn quotient_descent_is_pointwise_independent_of_the_compatibility_witness() {
    // T6161. Pointwise equality for a given quotient recursor with computation
    // and coverage rules. This uses neither function extensionality nor proof
    // irrelevance and asserts no higher coherence or stackification.
    let claim = r#"
mount presentation.quotient_descent;
public theorem same_descents(
    A:Type, R:fn(A,A)->Type, Q:Type, B:Type,
    point:fn(A)->Q, leg:fn(A)->B,
    left_ok:fn<x:meta A,y:meta A>(R(x,y))->Path<B>(leg(x),leg(y)),
    right_ok:fn<x:meta A,y:meta A>(R(x,y))->Path<B>(leg(x),leg(y)),
    descend:fn<f:meta fn(A)->B>(
        fn<x:meta A,y:meta A>(R(x,y))->Path<B>(f(x),f(y))
    )->fn(Q)->B
)
    requires forall f:fn(A)->B.
        forall h:fn<x:meta A,y:meta A>(R(x,y))->Path<B>(f(x),f(y)).
        forall x:A. descend(f,h)(point(x)) == f(x)
    requires forall f:fn(Q)->B. forall g:fn(Q)->B.
        (forall x:A. f(point(x)) == g(point(x))) implies (forall q:Q. f(q) == g(q))
    : forall q:Q. descend(leg,right_ok)(q) == descend(leg,left_ok)(q)
proof {
    have compute: forall f:fn(A)->B.
        forall h:fn<x:meta A,y:meta A>(R(x,y))->Path<B>(f(x),f(y)).
        forall x:A. descend(f,h)(point(x)) == f(x) by assumption;
    have cover: forall f:fn(Q)->B. forall g:fn(Q)->B.
        (forall x:A. f(point(x)) == g(point(x))) implies (forall q:Q. f(q) == g(q)) by assumption;
    intro(q);
    exact(quotient_descent(A,R,Q,B,point,leg,left_ok,descend,compute,cover,
        descend(leg,right_ok),compute(leg,right_ok),q));
}"#;
    transfer(
        &[("presentation", include_str!("fixtures/quotient_descent.vr"))],
        claim,
        "compute(leg,right_ok)",
        "compute(leg,left_ok)",
    );
}
