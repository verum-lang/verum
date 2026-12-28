//! Transport membership in both directions. In particular, the default
//! output for an absent key does not create an empty-output candidate.
use super::super::{
    decision::{Mark, Scope},
    equality::Shape,
    event::{bind, both, iff},
    filter::{absurd, items, member, push},
    labelled,
    nat::*,
    relabel,
};
use super::{
    applications::{expand, input, roundtrip},
    cons, dictionary, keys, rows, table,
};
use verum_proof::proof_checker::{DataField, Term};

// Membership in the record list compares BOTH original fields directly.
// At a cons the witness is either a pair of equalities or a tail witness.
pub(super) fn contains(input: Term, k: Term, out: Term) -> Term {
    // Query key, query output, records, head key, head output, tail, IH.
    let here = both(
        Term::id_ty(nat(), v(6), v(3)),
        Term::id_ty(items(), v(5), v(2)),
    );
    let payload = |term| vec![DataField::Value(Box::new(term))].into();
    let either = data("HereOrLater", [payload(here), payload(v(0))]);
    let step = lam([nat(), items(), rows(), universe()], either);
    let lookup = lam(
        [nat(), items(), rows()],
        induct(v(0), Term::lam(rows(), universe()), [void(), step]),
    );
    apply(lookup, [k, out, input])
}

fn agreement(t: Term, k: Term, out: Term) -> Term {
    Term::id_ty(items(), out, Term::app(t, k))
}

#[derive(Clone, Copy)]
struct Query {
    t: Mark,
    k: Mark,
    out: Mark,
}

impl Query {
    fn at(self, c: Scope, k: Term) -> Term {
        agreement(c.at(self.t), k, c.at(self.out))
    }

    fn property(self, c: Scope, ids: Mark) -> Term {
        let input = expand(c.at(ids), c.at(self.t));
        let left = contains(input, c.at(self.k), c.at(self.out));
        let right = both(member(c.at(ids), c.at(self.k)), self.at(c, c.at(self.k)));
        iff(left, right)
    }

    fn step(self, c: Scope) -> Term {
        c.lam(nat(), |c, head| {
            c.lam(items(), |c, rest| {
                c.lam(self.property(c, rest), |c, ih| {
                    let step = Step {
                        q: self,
                        head,
                        rest,
                        ih,
                    };
                    Term::pair(step.forward(c), step.reverse(c))
                })
            })
        })
    }
}

#[derive(Clone, Copy)]
struct Step {
    q: Query,
    head: Mark,
    rest: Mark,
    ih: Mark,
}

impl Step {
    fn key_member(self, c: Scope) -> Term {
        member(push(c.at(self.head), c.at(self.rest)), c.at(self.q.k))
    }

    fn row_member(self, c: Scope) -> Term {
        let value = Term::app(c.at(self.q.t), c.at(self.head));
        let xs = expand(c.at(self.rest), c.at(self.q.t));
        contains(
            cons(c.at(self.head), value, xs),
            c.at(self.q.k),
            c.at(self.q.out),
        )
    }

    fn key_eq(self, c: Scope) -> Term {
        Term::id_ty(nat(), c.at(self.q.k), c.at(self.head))
    }

    // From a row at this head, transport the payload equality back
    // along k = head. For a row further down, preserve both witnesses.
    fn forward(self, c: Scope) -> Term {
        let q = self.q;
        c.lam(self.row_member(c), |c, m| {
            let goal = c.lam(self.row_member(c), |c, _| {
                both(self.key_member(c), q.at(c, c.at(q.k)))
            });
            let here = both(self.key_eq(c), q.at(c, c.at(self.head)));
            let first = c.lam(here, |c, h| {
                let path = Term::fst(c.at(h));
                let motive = c.lam(nat(), |c, x| {
                    c.pi(q.at(c, c.at(x)), |c, _| q.at(c, c.at(q.k)))
                });
                let identity = Term::lam(q.at(c, c.at(q.k)), v(0));
                let back = Term::j(motive, identity, path.clone());
                Term::pair(
                    construct(self.key_member(c), 0, [path]),
                    Term::app(back, Term::snd(c.at(h))),
                )
            });
            let tail = contains(expand(c.at(self.rest), c.at(q.t)), c.at(q.k), c.at(q.out));
            let later = c.lam(tail, |c, m| {
                let pair = Term::app(Term::fst(c.at(self.ih)), c.at(m));
                Term::pair(
                    construct(self.key_member(c), 1, [Term::fst(pair.clone())]),
                    Term::snd(pair),
                )
            });
            induct(c.at(m), goal, [first, later])
        })
    }

    // The result must use the same query key. Transport the supplied
    // equality to the head's output or send it unchanged to the tail.
    fn reverse(self, c: Scope) -> Term {
        let q = self.q;
        c.lam(both(self.key_member(c), q.at(c, c.at(q.k))), |c, p| {
            let goal = c.lam(self.key_member(c), |c, _| self.row_member(c));
            let first = c.lam(self.key_eq(c), |c, e| {
                let motive = c.lam(nat(), |c, x| q.at(c, c.at(x)));
                let fit = Term::j(motive, Term::snd(c.at(p)), c.at(e));
                construct(self.row_member(c), 0, [Term::pair(c.at(e), fit)])
            });
            let later = c.lam(member(c.at(self.rest), c.at(q.k)), |c, m| {
                let witness = Term::pair(c.at(m), Term::snd(c.at(p)));
                construct(
                    self.row_member(c),
                    1,
                    [Term::app(Term::snd(c.at(self.ih)), witness)],
                )
            });
            induct(Term::fst(c.at(p)), goal, [first, later])
        })
    }
}

// t,k,out,ids. This part works for any table and any key list.
fn expanded_membership() -> Term {
    Scope::default().lam(dictionary(), |c, t| {
        c.lam(nat(), |c, k| {
            c.lam(items(), |c, out| {
                let q = Query { t, k, out };
                c.lam(items(), |c, ids| {
                    let from_empty = c.lam(void(), |c, empty| {
                        apply(absurd(), [both(void(), q.at(c, c.at(k))), c.at(empty)])
                    });
                    let to_empty = Term::lam(both(void(), q.at(c, c.at(k))), Term::fst(v(0)));
                    let base = Term::pair(from_empty, to_empty);
                    induct(
                        c.at(ids),
                        c.lam(items(), |c, i| q.property(c, i)),
                        [base, q.step(c)],
                    )
                })
            })
        })
    })
}

// rs,lo,ordered,id,output. Transport along the proved reconstruction
// equality, without substituting a new hypothesis for that equality.
fn proof() -> Term {
    let source = roundtrip();
    // In the context of the source and these five parameters, bind t.
    let outputs = table(Shape::Number.compare(), v(4));
    let motive = Term::lam(
        rows(),
        iff(
            contains(v(0), v(3), v(2)),
            both(member(keys(v(6)), v(3)), agreement(v(1), v(3), v(2))),
        ),
    );
    let base = apply(expanded_membership(), [v(0), v(2), v(1), keys(v(5))]);
    let equality = apply(v(6), [v(5), v(4), v(3)]);
    let body = lam(
        input(),
        lam(
            [nat(), items()],
            bind(outputs, Term::j(motive, base, equality)),
        ),
    );
    Term::app(Term::lam(source.statement, body), source.certificate.term)
}

fn statement(shift: bool) -> Term {
    let t = table(Shape::Number.compare(), v(4));
    let key = if shift { succ(v(1)) } else { v(1) };
    let row = contains(v(4), v(1), v(0));
    let location = both(member(keys(v(4)), v(1)), agreement(t, key, v(0)));
    pi(input(), pi([nat(), items()], iff(row, location)))
}

pub(super) fn theorem() -> verum_proof::admission::Judgment {
    labelled("record_membership", proof(), statement(false))
}

#[test]
fn candidate_record_iff_key_membership_and_matching_output() {
    relabel::check("record_membership", &theorem(), statement(true));
}
