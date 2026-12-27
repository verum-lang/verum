//! T6158. Pull a global predicate (e.g. the row of segmented_iff) back
//! along a covered family of dependent slots. This statement allows
//! overlap. It implies neither disjointness nor a formula for counts.
//! The executable producer must still identify its actual domain and
//! discharge coverage for that domain, including the empty-event sentinel.
mod gst_support;
#[path = "gst_support/relabel.rs"]
mod relabel;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{Judgment, ReplayOutcome},
    proof_checker::{DataConstructor, Level, Term},
};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "partition_iff";
const SOURCE: &str = include_str!("gst_partition/partition_iff.vr");

fn iff(a: Term, b: Term) -> Term {
    let (v, pi, lam, app) = (Term::var, Term::pi, Term::lam, Term::app);
    let u = || Term::universe(0);
    let body = Term::sigma(pi(v(1), v(1)), pi(v(1), v(3)));
    app(app(lam(u(), lam(u(), body)), a), b)
}

fn statement(skip_owner: bool) -> Term {
    let (v, pi, app, sigma) = (Term::var, Term::pi, Term::app, Term::sigma);
    let u = || Term::universe(0);
    // Context after the five parameters: P 0, owner 1, K 2, J 3, Owner 4.
    // Binding o, j, k shifts owner to 4 and o to 2. A reflexivity witness
    // for o alone would not link the returned slot to the requested owner.
    let at = || app(app(v(4), v(1)), v(0));
    let path = Term::id_ty(v(7), if skip_owner { v(2) } else { at() }, v(2));
    let cover = pi(v(4), sigma(v(4), sigma(app(v(4), v(0)), path)));
    let global = pi(v(5), app(v(2), v(0)));
    let local = pi(v(4), pi(app(v(4), v(0)), app(v(3), at())));
    [
        u(),
        u(),
        pi(v(0), u()),
        pi(v(1), pi(app(v(1), v(0)), v(4))),
        pi(v(3), u()),
        cover,
    ]
    .into_iter()
    .rev()
    .fold(iff(global, local), |body, ty| pi(ty, body))
}

#[test]
fn every_global_owner_must_have_a_matching_local_slot() {
    let report = check(PROFILE, NAME, SOURCE, SourceOutcome::Verified);
    let proof = report.judgment.unwrap();
    assert_eq!(proof.statement, statement(false));
    relabel::check(NAME, &proof, statement(true));
    verify_two_blocks(&proof);
}

#[test]
fn coverage_must_identify_the_requested_owner_and_its_actual_slot() {
    for (old, new) in [
        ("owner(j,k) == o", "o == o"),
        ("owner(j,k) == o", "owner(j,k) == owner(j,k)"),
        ("rewrite < e, exact(h)", "exact(h)"),
    ] {
        reject_pi(NAME, SOURCE, old, new);
    }
    // A shift endomorphism is well typed on each block. It is not known
    // to preserve owners, even when all its images are in bounds.
    let shifted = SOURCE.replace(
        "P:fn(Owner)->Type",
        "P:fn(Owner)->Type, shift:fn<j:meta J>(K(j))->K(j)",
    );
    reject_pi(
        NAME,
        &shifted,
        "all(owner(j,k))",
        "all(owner(j,shift(j,k)))",
    );
}

// Two blocks of widths 2 and 1 over three owners. The concrete coverage
// map is supplied by elimination on Owner, independently of the predicate.
fn finite(name: &str, width: usize) -> Term {
    Term::Data {
        name: name.into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![DataConstructor::from(vec![]); width],
    }
}

fn owners() -> Term {
    finite("Owner", 3)
}

fn blocks() -> Term {
    finite("Block", 2)
}

fn first() -> Term {
    finite("FirstSlot", 2)
}

fn last() -> Term {
    finite("LastSlot", 1)
}

fn tag(ty: Term, index: usize) -> Term {
    Term::Construct {
        data: Box::new(ty),
        constructor: index,
        args: vec![],
    }
}

fn eliminate<const N: usize>(domain: Term, family: Term, cases: [Term; N]) -> Term {
    Term::Induct {
        scrutinee: Box::new(Term::var(0)),
        motive: Box::new(Term::lam(domain, family)),
        cases: cases.into(),
    }
}

fn slots(j: Term) -> Term {
    let family = eliminate(blocks(), Term::universe(0), [first(), last()]);
    Term::app(Term::lam(blocks(), family), j)
}

fn owner(j: Term, k: Term) -> Term {
    let left = eliminate(first(), owners(), [tag(owners(), 0), tag(owners(), 1)]);
    let lookup = eliminate(
        blocks(),
        Term::pi(slots(Term::var(0)), owners()),
        [
            Term::lam(first(), left),
            Term::lam(last(), tag(owners(), 2)),
        ],
    );
    Term::app(Term::app(Term::lam(blocks(), lookup), j), k)
}

fn verify_two_blocks(proof: &Judgment) {
    let (v, pi, lam, app, sigma) = (Term::var, Term::pi, Term::lam, Term::app, Term::sigma);
    let global = pi(owners(), app(v(1), v(0)));
    let local = pi(blocks(), pi(slots(v(0)), app(v(2), owner(v(1), v(0)))));
    let goal = pi(pi(owners(), Term::universe(0)), iff(global, local));
    let family = sigma(
        blocks(),
        sigma(slots(v(0)), Term::id_ty(owners(), owner(v(1), v(0)), v(2))),
    );
    let witness = |o, j, k| {
        Term::pair(
            tag(blocks(), j),
            Term::pair(k, Term::refl(tag(owners(), o))),
        )
    };
    let instance = |middle, end| {
        let cases = [witness(0, 0, tag(first(), 0)), middle, end];
        let cover = lam(owners(), eliminate(owners(), family.clone(), cases));
        let args = [
            owners(),
            blocks(),
            lam(blocks(), slots(v(0))),
            lam(blocks(), lam(slots(v(0)), owner(v(1), v(0)))),
            v(0),
            cover,
        ];
        let body = lam(
            pi(owners(), Term::universe(0)),
            args.into_iter().fold(v(1), app),
        );
        let mut j = proof.clone();
        j.statement = goal.clone();
        j.certificate.claimed_type = goal.clone();
        j.certificate.term = app(lam(proof.statement.clone(), body), j.certificate.term);
        j
    };
    let middle = || witness(1, 0, tag(first(), 1));
    let end = || witness(2, 1, tag(last(), 0));
    relabel::assert_native(&instance(middle(), end()), ReplayOutcome::Accepted, None);
    for bad in [
        // Omitting owner 1 by repeating the witness for owner 0.
        instance(witness(0, 0, tag(first(), 0)), end()),
        // Redirecting the last owner to a valid slot of the wrong block.
        instance(middle(), witness(2, 0, tag(first(), 1))),
        // Shifting the local index, still within the first block.
        instance(witness(1, 0, tag(first(), 0)), end()),
        // Even offset zero cannot be copied across different slot types.
        instance(middle(), witness(2, 1, tag(first(), 0))),
    ] {
        // The bad witness occurs in the final argument of the theorem.
        relabel::assert_native(&bad, ReplayOutcome::Rejected, Some("domain_mismatch"));
    }
}
