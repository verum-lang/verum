//! Close actual proved terms by ordinary application. All type and bit
//! eliminators here use the same native calculus as the finite proof.
use super::Rules;
mod sum;
use crate::{
    Error, Event, Result,
    judgment::{bind, truth, value},
};
pub use sum::RowComposition;
use verum_common::Maybe;
use verum_proof::{
    admission::{self, Judgment},
    proof_checker::{Certificate, DataConstructor, Level, Term},
};
use verum_source_proof::finite::boolean;

use Term as T;

fn v(index: usize) -> T {
    T::var(index)
}

fn apply<const N: usize>(f: T, args: [T; N]) -> T {
    args.into_iter().fold(f, T::app)
}

fn lam<const N: usize>(args: [T; N], body: T) -> T {
    args.into_iter().rev().fold(body, |b, d| T::lam(d, b))
}

fn universe() -> T {
    T::universe(0)
}

fn holds(b: T) -> T {
    T::id_ty(boolean(), b, truth(true))
}

fn void() -> T {
    T::Data {
        name: "Void".into(),
        level: Level::Concrete(0),
        indices: Default::default(),
        constructors: Default::default(),
    }
}

fn eliminate(x: T, motive: T, cases: impl IntoIterator<Item = T>) -> T {
    T::Induct {
        scrutinee: Box::new(x),
        motive: Box::new(motive),
        cases: cases.into_iter().collect(),
    }
}

// Distinguish false and true by transporting Unit along the claimed
// identity in the type-valued family [Unit, Void].
fn clash() -> T {
    let unit = T::Data {
        name: "Unit".into(),
        level: Level::Concrete(0),
        indices: Default::default(),
        constructors: vec![DataConstructor {
            fields: Default::default(),
            indices: Default::default(),
        }],
    };
    let motive = T::lam(
        boolean(),
        eliminate(v(0), T::lam(boolean(), universe()), [unit.clone(), void()]),
    );
    T::lam(holds(truth(false)), T::j(motive, value(&unit, 0), v(0)))
}

fn bits() -> T {
    let negative = |x| T::id_ty(boolean(), x, truth(false));
    // At x, eliminate to ∀t. (x=yes → t) → (x=no → t) → t.
    let result = T::pi(
        universe(),
        T::pi(
            T::pi(holds(v(1)), v(1)),
            T::pi(T::pi(negative(v(2)), v(2)), v(2)),
        ),
    );
    let arm = |tag| {
        lam(
            [
                universe(),
                T::pi(holds(truth(tag)), v(1)),
                T::pi(negative(truth(tag)), v(2)),
            ],
            T::app(v(usize::from(tag)), T::refl(truth(tag))),
        )
    };
    T::lam(
        boolean(),
        eliminate(v(0), T::lam(boolean(), result), [arm(false), arm(true)]),
    )
}

fn specialize_bits(rule: T) -> T {
    let absurd = lam(
        [universe(), void()],
        eliminate(v(0), T::lam(void(), v(2)), []),
    );
    let selector = lam(
        [boolean(), boolean(), boolean()],
        eliminate(v(2), T::lam(boolean(), boolean()), [v(0), v(1)]),
    );
    apply(
        rule,
        [
            boolean(),
            truth(true),
            truth(false),
            void(),
            absurd,
            clash(),
            bits(),
            selector,
            lam([boolean(), boolean()], T::refl(v(1))),
            lam([boolean(), boolean()], T::refl(v(0))),
        ],
    )
}

// With the first five input bindings in scope, indices 4..0 are present,
// kept, required, projected comparison, complete comparison. The target
// uses these reads directly. It contains neither the computed survival
// flag nor the postcondition as an assumption.
fn survives(seen: &T, depth: usize) -> T {
    T::sigma(
        holds(v(4 + depth)),
        T::pi(holds(seen.clone()), holds(v(3 + depth))),
    )
}

fn row(seen: &T, active: &T, field: &T) -> T {
    let kept = |depth: usize| holds(v(3 + depth));
    let exact = T::sigma(
        T::pi(kept(0), survives(seen, 1)),
        T::pi(survives(seen, 1), kept(2)),
    );
    // Under exact, active, seen, field, required is 2 + 4.
    // Under the anchor obligation and a survivor, full is 0 + 6.
    let anchor = T::pi(holds(v(6)), survives(seen, 5));
    let agree = T::pi(survives(seen, 5), holds(v(6)));
    T::sigma(
        exact,
        T::pi(
            holds(active.clone()),
            T::sigma(
                holds(seen.clone()),
                T::sigma(
                    T::id_ty(boolean(), field.clone(), truth(false)),
                    T::sigma(anchor, agree),
                ),
            ),
        ),
    )
}

enum Site<'a> {
    Local,
    Counterexample,
    Summand(&'a T, usize),
}

// Six table inputs, then the local owner. In a sum induction arm the
// shared owner type, union scrutinee and dispatch precede those seven
// binders. Outside are the finite proof, live_iff and the row rule.
fn application(seen: T, active: T, field: T, site: Site<'_>) -> T {
    let (proof, evidence) = match site {
        Site::Local => (7, T::app(v(7), v(6))),
        Site::Counterexample => (7, v(7)),
        Site::Summand(carrier, ordinal) => (10, T::app(v(10), sum::inject(carrier, ordinal, v(6)))),
    };
    let live = apply(specialize_bits(v(proof + 1)), [v(5), seen.clone(), v(2)]);
    let retained = holds(v(4));
    let id = T::lam(retained.clone(), v(0));
    let marker = if matches!(site, Site::Counterexample) {
        T::lam(holds(v(3)), v(0))
    } else {
        lam([holds(active.clone()), holds(v(4))], v(0))
    };
    // The compared proposition is the complete table read. It is used
    // only in the presence of a decision and of an actual survivor.
    let full = lam(
        [holds(active.clone()), survives(&seen, 2), holds(v(3))],
        v(0),
    );
    apply(
        specialize_bits(v(proof + 2)),
        [
            retained,
            survives(&seen, 1),
            holds(v(3)),
            holds(v(1)),
            v(4),
            v(0),
            v(3),
            v(1),
            seen,
            active,
            field,
            id.clone(),
            id,
            T::fst(live.clone()),
            T::snd(live),
            marker,
            full,
            evidence,
        ],
    )
}

struct Arm {
    owner: T,
    target: T,
    derived: Maybe<T>,
}

fn arm(event: &Event, function: &T, site: Maybe<Site<'_>>) -> Result<Arm> {
    let T::Lam(owner, function) = function else {
        return Err(Error::EvidenceMismatch);
    };
    let mut cursor = function.as_ref();
    let mut inputs = [cursor; 6];
    for input in &mut inputs {
        let T::Let { value, body } = cursor else {
            return Err(Error::EvidenceMismatch);
        };
        *input = value.as_ref();
        cursor = body;
    }
    let wrap = |body, n: usize| {
        inputs[..n]
            .iter()
            .rev()
            .fold(body, |b, value| bind((**value).clone(), b))
    };
    let seen = truth(event.observation.is_some());
    let active = truth(event.decision.is_some());
    let field = truth(event.field_only);
    let target = wrap(row(&seen, &active, &field), 5);
    let derived = site.map(|site| wrap(application(seen, active, field, site), 6));
    Ok(Arm {
        owner: owner.as_ref().clone(),
        target,
        derived,
    })
}

pub(super) fn specialize(
    rules: &Rules,
    event: &Event,
    function: &T,
    evidence: &Judgment,
    local: Maybe<usize>,
) -> Result<Judgment> {
    let site = if local.is_some() {
        Site::Counterexample
    } else {
        Site::Local
    };
    let Arm {
        owner: domain,
        target,
        derived,
    } = arm(event, function, Some(site))?;
    let derived = derived.ok_or(Error::EvidenceMismatch)?;
    let (rule, statement, term) = if let Some(i) = local {
        let index = value(&domain, i);
        let at = T::app(T::lam(domain, target), index.clone());
        (&rules.negative, T::pi(at, void()), bind(index, derived))
    } else {
        (
            &rules.positive,
            T::pi(domain.clone(), target),
            T::lam(domain, derived),
        )
    };
    Ok(close(rule, &rules.live, evidence, statement, term))
}

fn close(
    rule: &Judgment,
    live: &Judgment,
    evidence: &Judgment,
    statement: T,
    mut term: T,
) -> Judgment {
    // Preserve each original certificate and the type it was checked
    // against, including the independently verified negative instance.
    for proof in [evidence, live, rule] {
        term = T::app(
            T::lam(proof.statement.clone(), term),
            proof.certificate.term.clone(),
        );
    }
    Judgment {
        profile: admission::PROFILE.into(),
        certificate: Certificate {
            term,
            claimed_type: statement.clone(),
            metadata: Default::default(),
        },
        statement,
    }
}
