//! T6158, goal:strata:incidence. GSTIncidence.pairCount uses i.val < j.val,
//! while gst_incidence/pairs.vr uses a start and a short cyclic distance.
//! Check the two inverse maps and observables in the same finite model.
//! This does not establish a translation theorem between Lean and Verum.
#[allow(dead_code)]
mod gst_support;

use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{SourceOutcome, finite};

const MODEL: &str = concat!(
    include_str!("gst_incidence/model.vr"),
    "\n",
    include_str!("gst_incidence/pairs.vr"),
    r#"
// Compare positions in the printed table, never their nonmonotone words.
fn earlier(a: Ix, b: Ix) -> Bool {
    match b {
        Ix.I0 => false,
        Ix.I1 => match a { Ix.I0 => true, _ => false },
        Ix.I2 => match a { Ix.I0 => true, Ix.I1 => true, _ => false },
        Ix.I3 => match a { Ix.I0 => true, Ix.I1 => true, Ix.I2 => true, _ => false },
        Ix.I4 => match a { Ix.I4 => false, Ix.I5 => false, Ix.I6 => false, _ => true },
        Ix.I5 => match a { Ix.I5 => false, Ix.I6 => false, _ => true },
        Ix.I6 => match a { Ix.I6 => false, _ => true },
    }
}

// The strict lower set is empty at zero and gains exactly the preceding
// position at each non-wrapping step.
fn index_order(a: Ix, b: Ix) -> Bool ensures result {
    let c = step(b);
    let below = if same(c,Ix.I0) { false } else { same(a,b) || earlier(a,b) };
    earlier(a,c) == below
}

fn short_start(a: Ix, b: Ix) -> Ix {
    let x = step(a);
    let y = step(x);
    if same(x,b) || same(y,b) || same(step(y),b) { a } else { b }
}

fn short_distance(s: Ix, t: Ix) -> Place {
    let one = step(s);
    if same(one,t) { Place.First }
    else if same(step(one),t) { Place.Second }
    else { Place.Third }
}

fn same_distance(d: Place, e: Place) -> Bool {
    match d {
        Place.First => match e { Place.First => true, _ => false },
        Place.Second => match e { Place.Second => true, _ => false },
        Place.Third => match e { Place.Third => true, _ => false },
    }
}

fn ordered_roundtrip(a: Ix, b: Ix) -> Bool ensures result {
    let s = short_start(a,b);
    let t = if same(s,a) { b } else { a };
    let j = partner(s,short_distance(s,t));
    let asc = earlier(s,j);
    let lo = if asc { s } else { j };
    let hi = if asc { j } else { s };
    !earlier(a,b) || (same(a,lo) && same(b,hi))
}

fn cyclic_roundtrip(i: Ix, d: Place) -> Bool ensures result {
    let j = partner(i,d);
    let asc = earlier(i,j);
    let a = if asc { i } else { j };
    let b = if asc { j } else { i };
    let s = short_start(a,b);
    let t = if same(s,a) { b } else { a };
    earlier(a,b) && !earlier(b,a) && same(s,i) && same_distance(short_distance(s,t),d)
}

fn observables(i: Ix, d: Place) -> Bool ensures result {
    let j = partner(i,d);
    let asc = earlier(i,j);
    let a = if asc { i } else { j };
    let b = if asc { j } else { i };
    same_separators(i,j,a,b) && same_parity(high(i),high(j),high(a),high(b))
        && same_parity(middle(i),middle(j),middle(a),middle(b))
        && same_parity(low(i),low(j),low(a),low(b))
}
"#
);

fn verified(name: &str, second: (&str, usize)) {
    // check() reconstructs the closed statement and independently replays
    // the certificate. Also bind both finite carriers to their declarations.
    let report = gst_support::check(finite::PROFILE, name, MODEL, SourceOutcome::Verified);
    let binding = report.implementation.unwrap();
    assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
    assert_eq!(binding.obligations.len(), 1);
    assert_eq!(binding.obligations[0].owner, report.source);
    assert_eq!(binding.input_cases, 7 * second.1);
    let mut ty = &binding.function_type;
    for (carrier, n) in [("Ix", 7), second] {
        let Term::Pi(domain, rest) = ty else {
            panic!("missing {carrier} binder")
        };
        let Term::Data {
            name, constructors, ..
        } = domain.as_ref()
        else {
            panic!("expected finite carrier")
        };
        let offset = MODEL.find(&format!("type {carrier} is ")).unwrap();
        assert_eq!(
            name,
            &format!("source:{}:{offset}:{carrier}", report.source.sha256)
        );
        assert_eq!(constructors.len(), n);
        assert!(constructors.iter().all(|c| c.fields.is_empty()));
        ty = rest;
    }
    assert_eq!(*ty, finite::boolean());
}

fn refuted(name: &str, old: &str, new: &str, expected: [&str; 2]) {
    assert_eq!(MODEL.matches(old).count(), 1);
    let report = gst_support::check(
        finite::PROFILE,
        name,
        &MODEL.replace(old, new),
        SourceOutcome::Rejected,
    );
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.unwrap();
    assert!(
        witness.arguments.iter().map(|a| a.as_str()).eq(expected),
        "{name}: {:?}",
        witness.arguments
    );
    let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, witness.native);
}

#[test]
fn increasing_pairs_and_short_arcs_are_mutual_inverses() {
    verified("index_order", ("Ix", 7));
    verified("ordered_roundtrip", ("Ix", 7));
    verified("cyclic_roundtrip", ("Place", 3));
    refuted(
        "index_order",
        "if same(c,Ix.I0)",
        "if same(c,Ix.I1)",
        ["Ix[0]", "Ix[0]"],
    );
    // 0 < 4, yet the short arc starts at 4 and wraps around.
    refuted(
        "ordered_roundtrip",
        "same(step(y),b) { a } else { b }",
        "same(step(y),b) { a } else { a }",
        ["Ix[0]", "Ix[4]"],
    );
    refuted(
        "cyclic_roundtrip",
        "else { Place.Third }",
        "else { Place.Second }",
        ["Ix[0]", "Place[2]"],
    );
}

#[test]
fn ordering_preserves_all_seven_cuts_and_all_three_pole_bits() {
    verified("observables", ("Place", 3));
    refuted(
        "observables",
        "same_separators(i,j,a,b)",
        "same_separators(i,j,a,a)",
        ["Ix[0]", "Place[0]"],
    );
    refuted(
        "observables",
        "same_parity(low(i),low(j),low(a),low(b))",
        "same_parity(low(i),low(j),low(a),low(a))",
        ["Ix[0]", "Place[0]"],
    );
}
