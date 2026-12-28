//! The list of candidate records and its computed key table give the
//! same right fold for every result type, initial value and reducer.
//! Strict order is the actual Boolean predicate used by quick_iff_event.
use super::{
    decision::{Mark, Scope, decision, holds},
    filter::{absurd, empty, items, push},
    fold::{select, selection_law},
    labelled,
    nat::*,
    order::{Law, law, ordered_bit},
    relabel,
};
use verum_proof::proof_checker::{DataField, Term};

#[path = "records/applications.rs"]
mod applications;
#[path = "records/exact.rs"]
mod exact;
#[path = "records/membership.rs"]
mod membership;
#[path = "records/policy.rs"]
mod policy;

fn rows() -> Term {
    data(
        "Rows",
        [
            vec![].into(),
            vec![
                DataField::Value(Box::new(nat())),
                DataField::Value(Box::new(items())),
                DataField::Recursive,
            ]
            .into(),
        ],
    )
}

fn nil() -> Term {
    construct(rows(), 0, [])
}

fn cons(id: Term, value: Term, rest: Term) -> Term {
    construct(rows(), 1, [id, value, rest])
}

fn dictionary() -> Term {
    Term::pi(nat(), items())
}

fn comparator() -> Term {
    pi([nat(), nat()], decision(Term::id_ty(nat(), v(1), v(0))))
}

// A : Type, z : A, step : Nat → List Nat → A → A.
fn algebra() -> [Term; 3] {
    [universe(), v(0), pi([nat(), items(), v(3)], v(4))]
}

fn fold_rows() -> Term {
    // A,z,step,rows,id,value,rest,ih.
    let step = lam(
        [nat(), items(), rows(), v(6)],
        apply(v(5), [v(3), v(2), v(0)]),
    );
    let body = induct(v(0), Term::lam(rows(), v(4)), [v(2), step]);
    lam(algebra(), Term::lam(rows(), body))
}

fn fold_keys() -> Term {
    // A,z,step,table,keys,id,rest,ih.
    let step = lam(
        [nat(), items(), v(6)],
        apply(v(5), [v(2), Term::app(v(4), v(2)), v(0)]),
    );
    let body = induct(v(0), Term::lam(items(), v(5)), [v(3), step]);
    lam(algebra(), lam([dictionary(), items()], body))
}

fn keys(input: Term) -> Term {
    let keep_key = lam([nat(), items(), items()], push(v(2), v(0)));
    apply(fold_rows(), [items(), empty(), keep_key, input])
}

fn table(compare: Term, input: Term) -> Term {
    // compare,id,value,remaining dictionary,query. The first matching
    // key wins. A missing key maps to [], never an invented candidate.
    let update = lam(
        [nat(), items(), dictionary(), nat()],
        apply(
            select(),
            [
                Term::id_ty(nat(), v(0), v(3)),
                v(2),
                Term::app(v(1), v(0)),
                apply(v(4), [v(0), v(3)]),
            ],
        ),
    );
    let build = Term::lam(
        comparator(),
        apply(
            fold_rows(),
            [dictionary(), Term::lam(nat(), empty()), update],
        ),
    );
    apply(build, [compare, input])
}

fn sorted(lo: Term, input: Term) -> Term {
    holds(apply(ordered_bit(), [lo, keys(input)]))
}

#[derive(Clone, Copy)]
struct Fold {
    compare: Mark,
    ty: Mark,
    initial: Mark,
    step: Mark,
}

impl Fold {
    fn run(self, c: Scope, function: Term) -> Term {
        apply(
            function,
            [c.at(self.ty), c.at(self.initial), c.at(self.step)],
        )
    }

    fn indexed(self, c: Scope, t: Mark, input: Mark) -> Term {
        apply(self.run(c, fold_keys()), [c.at(t), keys(c.at(input))])
    }

    fn direct(self, c: Scope, input: Mark) -> Term {
        Term::app(self.run(c, fold_rows()), c.at(input))
    }

    // A suffix can keep using the entire original table because its
    // queries are above every discarded key. Only this internal invariant
    // quantifies over an externally provided function.
    fn agrees(self, c: Scope, xs: impl Fn(Scope) -> Term, lo: Mark, t: Mark) -> Term {
        c.pi(nat(), |c, q| {
            c.pi(le(c.at(lo), c.at(q)), |c, _| {
                Term::id_ty(
                    items(),
                    Term::app(c.at(t), c.at(q)),
                    Term::app(table(c.at(self.compare), xs(c)), c.at(q)),
                )
            })
        })
    }

    fn invariant(self, c: Scope, xs: Mark) -> Term {
        c.pi(nat(), |c, lo| {
            c.pi(sorted(c.at(lo), c.at(xs)), |c, _| {
                c.pi(dictionary(), |c, t| {
                    c.pi(self.agrees(c, |c| c.at(xs), lo, t), |c, _| {
                        Term::id_ty(c.at(self.ty), self.indexed(c, t, xs), self.direct(c, xs))
                    })
                })
            })
        })
    }

    fn base(self, c: Scope) -> Term {
        c.lam(nat(), |c, lo| {
            c.lam(sorted(c.at(lo), nil()), |c, _| {
                c.lam(dictionary(), |c, t| {
                    c.lam(self.agrees(c, |_| nil(), lo, t), |c, _| {
                        Term::refl(c.at(self.initial))
                    })
                })
            })
        })
    }
}

// Lift equalities of the output and tail through the same reducer.
// A, f : List Nat → A → A, x,y : List Nat, u,v : A, xy, uv.
fn congruence() -> Term {
    let start = || apply(v(7), [v(6), v(4)]);
    let head = Term::j(
        Term::lam(
            items(),
            Term::id_ty(v(8), start(), apply(v(7), [v(0), v(4)])),
        ),
        Term::refl(apply(v(6), [v(5), v(3)])),
        v(1),
    );
    let tail = Term::j(
        Term::lam(v(7), Term::id_ty(v(8), start(), apply(v(7), [v(5), v(0)]))),
        head,
        v(0),
    );
    lam(
        [
            universe(),
            pi([items(), v(1)], v(2)),
            items(),
            items(),
            v(3),
            v(4),
            Term::id_ty(items(), v(3), v(2)),
            Term::id_ty(v(6), v(2), v(1)),
        ],
        tail,
    )
}

#[derive(Clone, Copy)]
struct Head {
    fold: Fold,
    id: Mark,
    output: Mark,
    rest: Mark,
    ih: Mark,
    lo: Mark,
    ordered: Mark,
    t: Mark,
    agrees: Mark,
}

impl Head {
    fn order(self, c: Scope, rule: Law) -> Term {
        apply(
            law(rule),
            [
                c.at(self.lo),
                c.at(self.id),
                keys(c.at(self.rest)),
                c.at(self.ordered),
            ],
        )
    }

    // At the head q=id. In the tail S id ≤ q, so q=id would imply
    // S id ≤ id. Reduce the same decision used to build the table.
    fn at(self, c: Scope, q: Mark, bound: Term, evidence: Term, found: bool) -> Term {
        let theorem = selection_law(found);
        let compare = c.at(self.fold.compare);
        let select_eq = apply(
            theorem,
            [
                Term::id_ty(nat(), c.at(q), c.at(self.id)),
                c.at(self.output),
                Term::app(table(compare.clone(), c.at(self.rest)), c.at(q)),
                apply(compare, [c.at(q), c.at(self.id)]),
                evidence,
            ],
        );
        Term::j(
            c.lam(items(), |c, result| {
                Term::id_ty(items(), Term::app(c.at(self.t), c.at(q)), c.at(result))
            }),
            apply(c.at(self.agrees), [c.at(q), bound]),
            select_eq,
        )
    }

    fn suffix(self, c: Scope) -> Term {
        c.lam(nat(), |c, q| {
            c.lam(le(succ(c.at(self.id)), c.at(q)), |c, after| {
                let adjacent = apply(
                    transitivity(),
                    [
                        c.at(self.lo),
                        c.at(self.id),
                        succ(c.at(self.id)),
                        self.order(c, Law::Bound),
                        Term::app(rise(), c.at(self.id)),
                    ],
                );
                let bound = apply(
                    transitivity(),
                    [
                        c.at(self.lo),
                        succ(c.at(self.id)),
                        c.at(q),
                        adjacent,
                        c.at(after),
                    ],
                );
                let refute = c.lam(universe(), |c, z| {
                    c.lam(Term::id_ty(nat(), c.at(q), c.at(self.id)), |c, path| {
                        let back = Term::j(
                            c.lam(nat(), |c, k| le(succ(c.at(self.id)), c.at(k))),
                            c.at(after),
                            c.at(path),
                        );
                        apply(absurd(), [c.at(z), apply(no_back(), [c.at(self.id), back])])
                    })
                });
                self.at(c, q, bound, refute, false)
            })
        })
    }

    fn prove(self, c: Scope) -> Term {
        let head = self.at(
            c,
            self.id,
            self.order(c, Law::Bound),
            Term::refl(c.at(self.id)),
            true,
        );
        let tail = apply(
            c.at(self.ih),
            [
                succ(c.at(self.id)),
                self.order(c, Law::Suffix),
                c.at(self.t),
                self.suffix(c),
            ],
        );
        apply(
            congruence(),
            [
                c.at(self.fold.ty),
                Term::app(c.at(self.fold.step), c.at(self.id)),
                Term::app(c.at(self.t), c.at(self.id)),
                c.at(self.output),
                self.fold.indexed(c, self.t, self.rest),
                self.fold.direct(c, self.rest),
                head,
                tail,
            ],
        )
    }
}

fn induction(c: Scope, fold: Fold, xs: Mark) -> Term {
    let base = fold.base(c);
    let step = c.lam(nat(), |c, id| {
        c.lam(items(), |c, output| {
            c.lam(rows(), |c, rest| {
                let input = |c: Scope| cons(c.at(id), c.at(output), c.at(rest));
                c.lam(fold.invariant(c, rest), |c, ih| {
                    c.lam(nat(), |c, lo| {
                        c.lam(sorted(c.at(lo), input(c)), |c, ordered| {
                            c.lam(dictionary(), |c, t| {
                                c.lam(fold.agrees(c, input, lo, t), |c, agrees| {
                                    Head {
                                        fold,
                                        id,
                                        output,
                                        rest,
                                        ih,
                                        lo,
                                        ordered,
                                        t,
                                        agrees,
                                    }
                                    .prove(c)
                                })
                            })
                        })
                    })
                })
            })
        })
    });
    induct(
        c.at(xs),
        c.lam(rows(), |c, x| fold.invariant(c, x)),
        [base, step],
    )
}

fn proof() -> Term {
    // Externally choose the table built from exactly the input records.
    Scope::default().lam(comparator(), |c, compare| {
        c.lam(universe(), |c, ty| {
            c.lam(c.at(ty), |c, initial| {
                c.lam(algebra()[2].clone(), |c, step| {
                    let fold = Fold {
                        compare,
                        ty,
                        initial,
                        step,
                    };
                    c.lam(rows(), |c, xs| {
                        c.lam(nat(), |c, lo| {
                            c.lam(sorted(c.at(lo), c.at(xs)), |c, order| {
                                let out = |c: Scope| table(c.at(compare), c.at(xs));
                                let agree = c.lam(nat(), |c, q| {
                                    c.lam(le(c.at(lo), c.at(q)), |c, _| {
                                        Term::refl(Term::app(out(c), c.at(q)))
                                    })
                                });
                                apply(
                                    induction(c, fold, xs),
                                    [c.at(lo), c.at(order), out(c), agree],
                                )
                            })
                        })
                    })
                })
            })
        })
    })
}

// Independently specify the complete exposed equality without any
// assumption about the lookup function. A changed key list is not valid.
fn statement(shift: bool) -> Term {
    // cmp,A,z,step,rs,lo,order
    let ids = keys(v(2));
    let left = apply(
        fold_keys(),
        [
            v(5),
            v(4),
            v(3),
            table(v(6), v(2)),
            if shift { push(v(1), ids) } else { ids },
        ],
    );
    let right = apply(fold_rows(), [v(5), v(4), v(3), v(2)]);
    Term::pi(
        comparator(),
        pi(
            algebra(),
            pi(
                [rows(), nat(), sorted(v(0), v(1))],
                Term::id_ty(v(5), left, right),
            ),
        ),
    )
}

#[test]
fn arbitrary_record_folds_are_preserved() {
    let name = "record_folds";
    let checked = labelled(name, proof(), statement(false));
    relabel::check(name, &checked, statement(true));
}
