//! Source proofs quantify over an induction principle and operations. Discharge
//! those premises here with ordinary native declarations, including the actual
//! four-state recurrence. The imported case replays every dependency. No
//! correspondence with Lean is assumed.
mod gst_support;
use gst_support::{check, reject_pi};
use serde_json::json;
use std::path::Path;
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::{DataConstructor, DataField, Level, Term},
};
use verum_source_proof::{PROFILE, SourceOutcome, modules};

const SOURCE: &str = include_str!("gst_indexed/phase.vr");
const PERIOD: &str = include_str!("gst_port/period.vr");

#[test]
fn one_index_must_witness_the_position_and_the_phase_at_each_delay() {
    let report = check(PROFILE, "indexed_phase", SOURCE, SourceOutcome::Verified);
    // In the telescope before d, N, s, Fin, val, P, orbit, readout have
    // offsets 18, 16, 15, 11, 8, 5, 2. Each Sigma binds one further slot.
    let v = Term::var;
    let app = Term::app;
    let bound = |depth: usize| app(v(16 + depth), v(depth - 1));
    let index = app(v(16), bound(1));
    let position = Term::id_ty(v(20), app(app(v(13), bound(2)), v(0)), v(1));
    let reading = Term::id_ty(v(11), app(app(v(5), bound(3)), v(1)), app(v(8), v(2)));
    let goal = Term::pi(v(18), Term::sigma(index, Term::sigma(position, reading)));
    assert_eq!(report.telescope.len(), 19);
    assert_eq!(report.conclusion, Some(goal));
    for (old, new) in [
        ("tick(readout(n,i))", "readout(n,i)"),
        ("tick(orbit(n))", "tick(tick(orbit(n)))"),
        ("next(s(n),h.0)", "next(n,h.0)"),
        ("val(s(d),i),d", "val(s(d),i),s(d)"),
        ("phase(n,h.0,h.1.1)", "phase(n,h.0,h.1.0)"),
        (
            "readout(s(d),i) == orbit(d)",
            "readout(s(d),i) == orbit(s(d))",
        ),
        ("(first,(at_zero,base))", "(first,(at_zero,initial))"),
    ] {
        reject_pi("indexed_phase", SOURCE, old, new);
    }
}

fn ctor<const N: usize>(data: Term, constructor: usize, args: [Term; N]) -> Term {
    Term::Construct {
        data: Box::new(data),
        constructor,
        args: args.into(),
    }
}

fn induct<const N: usize>(value: Term, motive: Term, cases: [Term; N]) -> Term {
    Term::Induct {
        scrutinee: Box::new(value),
        motive: Box::new(motive),
        cases: cases.into(),
    }
}

fn nat() -> Term {
    Term::Data {
        name: "Nat".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![vec![].into(), vec![DataField::Recursive].into()],
    }
}

fn zero() -> Term {
    ctor(nat(), 0, [])
}

fn succ(n: Term) -> Term {
    ctor(nat(), 1, [n])
}

fn successor() -> Term {
    Term::lam(nat(), succ(Term::var(0)))
}

// λ d M base step. induct d M base step, with a dependent step at each k.
fn induction() -> Term {
    let v = Term::var;
    let app = Term::app;
    let lam = Term::lam;
    let step = Term::pi(nat(), Term::pi(app(v(2), v(0)), app(v(3), succ(v(1)))));
    let body = induct(v(3), v(2), [v(1), v(0)]);
    lam(
        nat(),
        lam(
            Term::pi(nat(), Term::universe(0)),
            lam(app(v(0), zero()), lam(step, body)),
        ),
    )
}

fn fin() -> Term {
    // zero : (n : Nat) -> Fin (s n)
    // succ : (n : Nat) -> Fin n -> Fin (s n)
    let n = DataField::Value(Box::new(nat()));
    Term::Data {
        name: "Fin".into(),
        level: Level::Concrete(0),
        indices: vec![nat()],
        constructors: vec![
            DataConstructor {
                fields: vec![n.clone()],
                indices: vec![succ(Term::var(0))],
            },
            DataConstructor {
                fields: vec![n, DataField::RecursiveAt(vec![Term::var(0)])],
                indices: vec![succ(Term::var(1))],
            },
        ],
    }
}

fn indexed(body: Term) -> Term {
    Term::lam(nat(), Term::lam(Term::app(fin(), Term::var(0)), body))
}

fn value() -> Term {
    let first = Term::lam(nat(), zero());
    let next = indexed(Term::lam(nat(), succ(Term::var(0))));
    indexed(induct(Term::var(0), indexed(nat()), [first, next]))
}

fn phases() -> Term {
    Term::Data {
        name: "Phase".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![DataConstructor::from(vec![]); 4],
    }
}

fn phase(i: usize) -> Term {
    ctor(phases(), i, [])
}

fn tick(wrap: usize) -> Term {
    let cases = [phase(1), phase(2), phase(3), phase(wrap)];
    Term::lam(
        phases(),
        induct(Term::var(0), Term::lam(phases(), phases()), cases),
    )
}

fn orbit(tick: &Term) -> Term {
    let step = Term::lam(
        nat(),
        Term::lam(phases(), Term::app(tick.clone(), Term::var(0))),
    );
    Term::lam(
        nat(),
        induct(Term::var(0), Term::lam(nat(), phases()), [phase(0), step]),
    )
}

fn advance(tick: &Term) -> Term {
    let now = Term::app(orbit(tick), Term::var(0));
    Term::lam(nat(), Term::refl(Term::app(tick.clone(), now)))
}

// Ascribe the independently replayed source type to the original certificate.
// All arguments, including the induction principle, must check at that type.
fn specialize<const N: usize>(proof: &Judgment, args: [Term; N], goal: Term) -> admission::Report {
    let applied = args.into_iter().fold(Term::var(0), Term::app);
    let mut instance = proof.clone();
    instance.certificate.term = Term::app(
        Term::lam(proof.statement.clone(), applied),
        instance.certificate.term,
    );
    instance.certificate.claimed_type = goal.clone();
    instance.statement = goal;
    admission::replay(&serde_json::to_vec(&instance).unwrap())
}

fn rejected(report: admission::Report, code: &str) {
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    assert_eq!(report.diagnostic.unwrap().code, code);
}

#[test]
fn natural_induction_selects_the_correct_finite_index_for_every_phase() {
    let proof = check(PROFILE, "indexed_phase", SOURCE, SourceOutcome::Verified)
        .judgment
        .unwrap();
    let v = Term::var;
    let app = Term::app;
    let tick = tick(0);
    let val = |d, i| app(app(value(), d), i);
    let current = val(v(1), v(0));
    let readout = indexed(app(orbit(&tick), current.clone()));
    let follow = indexed(Term::refl(app(
        tick.clone(),
        app(app(readout.clone(), v(1)), v(0)),
    )));
    let args = [
        nat(),
        zero(),
        successor(),
        fin(),
        ctor(fin(), 0, [zero()]),
        indexed(ctor(fin(), 1, [v(1), v(0)])),
        induction(),
        value(),
        Term::refl(zero()),
        indexed(Term::refl(succ(current))),
        phases(),
        phase(0),
        tick.clone(),
        orbit(&tick),
        Term::refl(phase(0)),
        advance(&tick),
        readout,
        Term::refl(phase(0)),
        follow,
    ];
    // The closed claim mentions only Nat, Fin, the position and the phase orbit.
    let goal = |position| {
        let index = app(fin(), succ(v(0)));
        let at = Term::id_ty(nat(), val(succ(v(1)), v(0)), position);
        let phase_at = |n| app(orbit(&tick), n);
        let reading = Term::id_ty(phases(), phase_at(val(succ(v(2)), v(1))), phase_at(v(2)));
        Term::pi(nat(), Term::sigma(index, Term::sigma(at, reading)))
    };
    let valid = specialize(&proof, args.clone(), goal(v(1)));
    assert_eq!(
        valid.outcome,
        ReplayOutcome::Accepted,
        "{:?}",
        valid.diagnostic
    );
    rejected(
        specialize(&proof, args.clone(), goal(succ(v(1)))),
        "type_mismatch",
    );
    // These alternatives have the correct function type, but invalidate laws
    // used in the dependent step. Returning zero loses progress.
    let mut reset = args.clone();
    reset[5] = indexed(ctor(fin(), 0, [v(1)]));
    rejected(specialize(&proof, reset, goal(v(1))), "domain_mismatch");
    let mut stalled = args;
    stalled[12] = Term::lam(phases(), v(0));
    rejected(specialize(&proof, stalled, goal(v(1))), "domain_mismatch");
}

#[test]
fn the_fourth_edge_is_required_even_when_the_orbit_uses_the_changed_transition() {
    let proof = check(PROFILE, "period", PERIOD, SourceOutcome::Verified)
        .judgment
        .unwrap();
    check_four_edges(&proof);
}

fn check_four_edges(proof: &Judgment) {
    let period = |wrap| {
        let tick = tick(wrap);
        let args = [
            nat(),
            zero(),
            successor(),
            phases(),
            phase(0),
            tick.clone(),
            orbit(&tick),
            Term::refl(phase(0)),
            advance(&tick),
            Term::refl(phase(0)),
            induction(),
        ];
        let now = Term::app(orbit(&tick), Term::var(0));
        let later = Term::app(orbit(&tick), succ(succ(succ(succ(Term::var(0))))));
        specialize(
            proof,
            args,
            Term::pi(nat(), Term::id_ty(phases(), later, now)),
        )
    };
    let valid = period(0);
    assert_eq!(
        valid.outcome,
        ReplayOutcome::Accepted,
        "{:?}",
        valid.diagnostic
    );
    rejected(period(1), "domain_mismatch");
}

#[test]
fn arbitrary_observations_inherit_the_period_and_identity_recovers_the_orbit() {
    // The first complete theorem is the sole declaration in the leaf module.
    // The recurrence proof and the concrete native specialization are shared
    // with the direct check above.
    let leaf = PERIOD
        .split_once("// The parameters pair and joint")
        .unwrap()
        .0;
    let observation = r#"
mount timing.period;
public theorem observed_period(
    N:Type, z:N, s:fn(N)->N,
    stock:Type, seed:stock, tick:fn(stock)->stock, orbit:fn(N)->stock,
    start:Path<stock>(orbit(z),seed),
    step:fn<n:meta N>()->Path<stock>(orbit(s(n)),tick(orbit(n))),
    cycle:Path<stock>(tick(tick(tick(tick(seed)))),seed),
    steps:fn<d:meta N,M:meta fn(N)->Type>(M(z),fn<k:meta N>(M(k))->M(s(k)))->M(d),
    O:Type, observe:fn(stock)->O
): forall d:N. observe(orbit(s(s(s(s(d)))))) == observe(orbit(d))
proof {
    intro(d);
    rewrite(period(N,z,s,stock,seed,tick,orbit,start,step,cycle,steps,d));
    reflexivity;
}"#;
    let root = r#"
mount sensor.observed_period;
public theorem full_period(
    N:Type, z:N, s:fn(N)->N,
    stock:Type, seed:stock, tick:fn(stock)->stock, orbit:fn(N)->stock,
    start:Path<stock>(orbit(z),seed),
    step:fn<n:meta N>()->Path<stock>(orbit(s(n)),tick(orbit(n))),
    cycle:Path<stock>(tick(tick(tick(tick(seed)))),seed),
    steps:fn<d:meta N,M:meta fn(N)->Type>(M(z),fn<k:meta N>(M(k))->M(s(k)))->M(d)
): forall d:N. orbit(s(s(s(s(d))))) == orbit(d)
proof {
    intro(d);
    exact(observed_period(N,z,s,stock,seed,tick,orbit,start,step,cycle,steps,stock,|x:stock| x,d));
}"#;
    let request = |claim: &str| {
        serde_json::to_vec(&json!({
            "schema": modules::REQUEST_SCHEMA, "profile": PROFILE, "root": "law",
            "modules": [
                {"name":"law","source":claim},
                {"name":"sensor","source":observation},
                {"name":"timing","source":leaf}
            ]
        }))
        .unwrap()
    };
    let worker = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let bytes = request(root);
    let goal = modules::review(worker, &bytes).unwrap().goal;
    let receipt = modules::replay(worker, worker, &bytes, &goal);
    assert_eq!(
        receipt.outcome(),
        ReplayOutcome::Accepted,
        "{:?}",
        receipt.diagnostic()
    );
    assert_eq!(receipt.native().len(), 3);
    let [base, middle, derived] = receipt.review().unwrap().evidence.as_slice() else {
        panic!("expected exactly the transitive proof closure");
    };
    assert!(base.imports.is_empty());
    assert_eq!(middle.imports.len(), 1);
    assert_eq!(derived.imports.len(), 1);
    assert_eq!(middle.imports[0].module, base.name);
    assert_eq!(derived.imports[0].module, middle.name);
    assert_eq!(derived.judgment.statement, base.judgment.statement);
    check_four_edges(&derived.judgment);

    let shifted = request(&root.replace("|x:stock| x,d", "|x:stock| x,s(d)"));
    let failure = modules::review(worker, &shifted).unwrap_err();
    assert_eq!(failure.module.as_deref(), Some("law"));
    assert_eq!(failure.diagnostic.code, "ill_typed_source");
}
