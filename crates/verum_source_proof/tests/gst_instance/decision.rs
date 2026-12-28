//! Native decisions. Both tags carry evidence, and branch elimination
//! supplies the equality linking the read bit to that same decision.
use super::nat::*;
use verum_proof::proof_checker::{DataField, Term};
pub(super) use verum_source_proof::finite::boolean;

// Absolute marks let the families in the two nested inductions refer to
// an outer index without duplicating offset arithmetic for Nat and List.
#[derive(Clone, Copy, Default)]
pub(super) struct Scope(usize);
#[derive(Clone, Copy)]
pub(super) struct Mark(usize);

impl Scope {
    pub fn at(self, mark: Mark) -> Term {
        v(self.0 - mark.0 - 1)
    }
    pub fn lam(self, ty: Term, f: impl FnOnce(Self, Mark) -> Term) -> Term {
        Term::lam(ty, f(Self(self.0 + 1), Mark(self.0)))
    }
    pub fn pi(self, ty: Term, f: impl FnOnce(Self, Mark) -> Term) -> Term {
        Term::pi(ty, f(Self(self.0 + 1), Mark(self.0)))
    }
}

pub(super) fn yes() -> Term {
    construct(boolean(), 1, [])
}
pub(super) fn no() -> Term {
    construct(boolean(), 0, [])
}
pub(super) fn holds(bit: Term) -> Term {
    Term::id_ty(boolean(), bit, yes())
}
pub(super) fn denial(goal: Term) -> Term {
    Term::pi(goal, void())
}
pub(super) fn decision(goal: Term) -> Term {
    let one = |ty| vec![DataField::Value(Box::new(ty))].into();
    data("Decision", [one(goal.clone()), one(denial(goal))])
}
pub(super) fn pos(goal: Term, proof: Term) -> Term {
    construct(decision(goal), 0, [proof])
}
pub(super) fn neg(goal: Term, proof: Term) -> Term {
    construct(decision(goal), 1, [proof])
}
pub(super) fn read() -> Term {
    lam(
        [universe(), decision(v(0))],
        induct(
            v(0),
            Term::lam(decision(v(1)), boolean()),
            [Term::lam(v(1), yes()), Term::lam(denial(v(1)), no())],
        ),
    )
}

pub(super) fn branch() -> Term {
    // a : Type, d : D a. Build the two continuations AFTER eliminating
    // d, so read reduces to the constructor's bit in each branch.
    fn result(c: Scope, a: Mark, d: Mark) -> Term {
        c.pi(universe(), |c, t| {
            let continuation = |c: Scope, ty, bit| {
                c.pi(ty, |c, _| {
                    c.pi(
                        Term::id_ty(boolean(), apply(read(), [c.at(a), c.at(d)]), bit),
                        |c, _| c.at(t),
                    )
                })
            };
            let positive = continuation(c, c.at(a), yes());
            c.pi(positive, |c, _| {
                let negative = continuation(c, denial(c.at(a)), no());
                c.pi(negative, |c, _| c.at(t))
            })
        })
    }
    fn choose(c: Scope, a: Mark, positive: bool) -> Term {
        let arg = if positive { c.at(a) } else { denial(c.at(a)) };
        c.lam(arg, |c, p| {
            c.lam(universe(), |c, t| {
                let continuation = |c: Scope, ty, bit| {
                    c.pi(ty, |c, _| {
                        c.pi(
                            Term::id_ty(boolean(), if positive { yes() } else { no() }, bit),
                            |c, _| c.at(t),
                        )
                    })
                };
                c.lam(continuation(c, c.at(a), yes()), |c, f| {
                    c.lam(continuation(c, denial(c.at(a)), no()), |c, g| {
                        apply(
                            c.at(if positive { f } else { g }),
                            [c.at(p), Term::refl(if positive { yes() } else { no() })],
                        )
                    })
                })
            })
        })
    }
    Scope::default().lam(universe(), |c, a| {
        c.lam(decision(c.at(a)), |c, d| {
            let motive = c.lam(decision(c.at(a)), |c, x| result(c, a, x));
            induct(c.at(d), motive, [choose(c, a, true), choose(c, a, false)])
        })
    })
}

pub(super) fn clash() -> Term {
    // Transport Unit along false = true in the family [Unit, Void].
    let motive = Term::lam(
        boolean(),
        induct(v(0), Term::lam(boolean(), universe()), [unit(), void()]),
    );
    Term::lam(holds(no()), Term::j(motive, star(), v(0)))
}

pub(super) fn bits() -> Term {
    // Under t, then under its positive continuation, x moves out one slot.
    let result = pi(
        [
            universe(),
            Term::pi(holds(v(1)), v(1)),
            Term::pi(Term::id_ty(boolean(), v(2), no()), v(2)),
        ],
        v(2),
    );
    let arm = |b: Term, yes_arm: bool| {
        lam(
            [
                universe(),
                Term::pi(holds(b.clone()), v(1)),
                Term::pi(Term::id_ty(boolean(), b.clone(), no()), v(2)),
            ],
            Term::app(v(usize::from(yes_arm)), Term::refl(b)),
        )
    };
    Term::lam(
        boolean(),
        induct(
            v(0),
            Term::lam(boolean(), result),
            [arm(no(), false), arm(yes(), true)],
        ),
    )
}

pub(super) fn join() -> Term {
    lam(
        [boolean(), boolean()],
        induct(v(1), Term::lam(boolean(), boolean()), [no(), v(0)]),
    )
}
