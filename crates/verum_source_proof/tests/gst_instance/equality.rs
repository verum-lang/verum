//! Construct decisions of equality by induction on Nat and List Nat.
//! Distinct constructors separate by transport. For two recursive cases
//! the inverse maps are congruence with predecessor, head or tail.
use super::{
    decision::{Mark, Scope, decision, denial, neg, pos},
    filter::{empty, items, numeral, push},
    nat::*,
};
use verum_common::Maybe;
use verum_proof::proof_checker::Term;

#[derive(Clone, Copy)]
pub(super) enum Shape {
    Number,
    Sequence,
}

#[derive(Clone, Copy)]
struct Node {
    head: Maybe<Mark>,
    tail: Mark,
}

impl Node {
    fn at(self, c: Scope) -> Term {
        self.with_tail(c, c.at(self.tail))
    }
    fn with_tail(self, c: Scope, x: Term) -> Term {
        match self.head {
            Some(h) => push(c.at(h), x),
            None => succ(x),
        }
    }
}

impl Shape {
    fn ty(self) -> Term {
        match self {
            Self::Number => nat(),
            Self::Sequence => items(),
        }
    }
    fn base(self) -> Term {
        match self {
            Self::Number => numeral(0),
            Self::Sequence => empty(),
        }
    }
    fn eq(self, x: Term, y: Term) -> Term {
        Term::id_ty(self.ty(), x, y)
    }

    // Both data types have one recursive field. For lists a head precedes it.
    fn step(
        self,
        c: Scope,
        goal: impl Fn(Scope, Mark) -> Term,
        body: impl FnOnce(Scope, Node, Mark) -> Term,
    ) -> Term {
        let step = |c: Scope, head| {
            c.lam(self.ty(), |c, tail| {
                c.lam(goal(c, tail), |c, ih| body(c, Node { head, tail }, ih))
            })
        };
        match self {
            Self::Number => step(c, None),
            Self::Sequence => c.lam(nat(), |c, h| step(c, Some(h))),
        }
    }

    fn distinct(self, c: Scope, other: Node, swap: bool) -> Term {
        let (x, y, cases) = if swap {
            (other.at(c), self.base(), [void(), unit()])
        } else {
            (self.base(), other.at(c), [unit(), void()])
        };
        let ty = self.eq(x, y);
        let [base, step] = cases;
        let discriminate = Term::lam(
            self.ty(),
            induct(
                v(0),
                Term::lam(self.ty(), universe()),
                [base, self.step(c, |_, _| universe(), |_, _, _| step)],
            ),
        );
        neg(
            ty.clone(),
            Term::lam(ty, Term::j(discriminate, star(), v(0))),
        )
    }

    fn project(self, input: Term, head: bool) -> Term {
        let sort = if head { Self::Number } else { self };
        let projection = self.step(
            Scope::default(),
            |_, _| sort.ty(),
            |c, x, _| c.at(if head { x.head.unwrap() } else { x.tail }),
        );
        induct(
            input,
            Term::lam(self.ty(), sort.ty()),
            [sort.base(), projection],
        )
    }

    // Any equality would give an equality of the selected components.
    fn conflict(self, c: Scope, l: Node, r: Node, deny: Mark, head: bool) -> Term {
        let goal = self.eq(l.at(c), r.at(c));
        let sort = if head { Self::Number } else { self };
        let reject = c.lam(goal.clone(), |c, e| {
            let motive = c.lam(self.ty(), |c, y| {
                sort.eq(self.project(l.at(c), head), self.project(c.at(y), head))
            });
            let projected = Term::j(motive, Term::refl(self.project(l.at(c), head)), c.at(e));
            Term::app(c.at(deny), projected)
        });
        neg(goal, reject)
    }

    fn matching(self, c: Scope, l: Node, r: Node, ih: Mark) -> Term {
        let target = |c| decision(self.eq(l.at(c), r.at(c)));
        let tails = self.eq(c.at(l.tail), c.at(r.tail));
        let same_tail = c.lam(tails.clone(), |c, e| {
            let lift_tail = |c: Scope| {
                Term::j(
                    c.lam(self.ty(), |c, t| self.eq(l.at(c), l.with_tail(c, c.at(t)))),
                    Term::refl(l.at(c)),
                    c.at(e),
                )
            };
            if let (Some(x), Some(y)) = (l.head, r.head) {
                let heads = Term::id_ty(nat(), c.at(x), c.at(y));
                let both = c.lam(heads.clone(), |c, eh| {
                    let motive = c.lam(nat(), |c, h| self.eq(l.at(c), push(c.at(h), c.at(r.tail))));
                    pos(
                        self.eq(l.at(c), r.at(c)),
                        Term::j(motive, lift_tail(c), c.at(eh)),
                    )
                });
                let different = c.lam(denial(heads.clone()), |c, n| {
                    self.conflict(c, l, r, n, true)
                });
                induct(
                    apply(Self::Number.compare(), [c.at(x), c.at(y)]),
                    c.lam(decision(heads), |c, _| target(c)),
                    [both, different],
                )
            } else {
                pos(self.eq(l.at(c), r.at(c)), lift_tail(c))
            }
        });
        let different = c.lam(denial(tails.clone()), |c, n| {
            self.conflict(c, l, r, n, false)
        });
        induct(
            Term::app(c.at(ih), c.at(r.tail)),
            c.lam(decision(tails), |c, _| target(c)),
            [same_tail, different],
        )
    }

    pub(super) fn compare(self) -> Term {
        let left = |c: Scope, x| c.pi(self.ty(), |c, y| decision(self.eq(c.at(x), c.at(y))));
        Scope::default().lam(self.ty(), |c, x| {
            let zero = c.lam(self.ty(), |c, y| {
                let right = |c: Scope, y| decision(self.eq(self.base(), c.at(y)));
                let equal = pos(self.eq(self.base(), self.base()), Term::refl(self.base()));
                let other = self.step(c, right, |c, r, _| self.distinct(c, r, false));
                induct(c.at(y), c.lam(self.ty(), right), [equal, other])
            });
            let step = self.step(c, left, |c, l, ih| {
                c.lam(self.ty(), |c, y| {
                    let right = |c: Scope, y| decision(self.eq(l.at(c), c.at(y)));
                    let other = self.distinct(c, l, true);
                    let both = self.step(c, right, |c, r, _| self.matching(c, l, r, ih));
                    induct(c.at(y), c.lam(self.ty(), right), [other, both])
                })
            });
            induct(c.at(x), c.lam(self.ty(), left), [zero, step])
        })
    }
}

#[test]
fn decisions_compare_both_fields_and_constructor_tags() {
    use super::{decision::*, filter::literal, relabel};
    use verum_proof::admission::ReplayOutcome::{Accepted, Rejected};
    let left = literal(&[1, 2]);
    for (ys, expected) in [
        (&[1, 2][..], true),
        (&[1, 3], false),
        (&[0, 2], false),
        (&[1], false),
        (&[1, 2, 3], false),
    ] {
        let right = literal(ys);
        let claim = Term::id_ty(items(), left.clone(), right.clone());
        let test = apply(Shape::Sequence.compare(), [left.clone(), right]);
        let out = apply(read(), [claim.clone(), test.clone()]);
        let branch_value = apply(
            branch(),
            [
                claim.clone(),
                test,
                boolean(),
                lam([claim.clone(), holds(out.clone())], yes()),
                lam(
                    [denial(claim), Term::id_ty(boolean(), out.clone(), no())],
                    no(),
                ),
            ],
        );
        let bit = if expected { yes() } else { no() };
        let pair = Term::sigma(
            Term::id_ty(boolean(), out.clone(), bit.clone()),
            Term::id_ty(boolean(), branch_value, bit.clone()),
        );
        let proof = Term::pair(Term::refl(bit.clone()), Term::refl(bit));
        relabel::assert_native(&judgment(proof, pair), Accepted, None);
        if !expected {
            relabel::assert_native(
                &judgment(Term::refl(yes()), holds(out)),
                Rejected,
                Some("type_mismatch"),
            );
        }
    }
}
