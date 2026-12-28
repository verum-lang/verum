//! Preserve both clauses of GST Exact. A retained key is witnessed
//! explicitly, and every retained entry must have an actual source row.
use super::super::{
    equality::Shape,
    event::{both, iff},
    filter::{items, member},
    labelled,
    nat::*,
    relabel,
};
use super::{
    applications::input,
    dictionary, keys,
    membership::contains,
    policy::{condition, locate, recover, transfer},
    rows, table,
};
use verum_proof::proof_checker::Term;

fn kept(ids: Term, k: Term) -> Term {
    // Kept ids k = Σ i. Σ m : i ∈ ids. i = k
    let witness = Term::sigma(
        nat(),
        Term::sigma(member(v(2), v(0)), Term::id_ty(nat(), v(1), v(2))),
    );
    apply(lam([items(), nat()], witness), [ids, k])
}

fn records(input: Term, ids: Term, p: Term) -> Term {
    // records, retained, compatibility. No order on retained is needed.
    let matches = pi(
        [nat(), items(), contains(v(4), v(1), v(0))],
        iff(kept(v(4), v(2)), apply(v(3), [v(2), v(1)])),
    );
    // Each i ∈ retained requires k,y,m : (k,y) ∈ records and k=i.
    let origin = pi(
        [nat(), member(v(2), v(0))],
        Term::sigma(
            nat(),
            Term::sigma(
                items(),
                Term::sigma(contains(v(6), v(1), v(0)), Term::id_ty(nat(), v(2), v(4))),
            ),
        ),
    );
    let law = lam([rows(), items(), condition()], both(matches, origin));
    apply(law, [input, ids, p])
}

fn indexed(owners: Term, t: Term, ids: Term, p: Term, shift: bool) -> Term {
    // owners,table,retained,compatibility. Keep lookup in the fit
    // clause unchanged when substituting the requested origin key.
    let matches = pi(
        [nat(), member(v(4), v(0))],
        iff(kept(v(3), v(1)), apply(v(2), [v(1), Term::app(v(4), v(1))])),
    );
    let requested = if shift { succ(v(3)) } else { v(3) };
    let origin = pi(
        [nat(), member(v(2), v(0))],
        Term::sigma(
            nat(),
            Term::sigma(member(v(6), v(0)), Term::id_ty(nat(), v(1), requested)),
        ),
    );
    let law = lam(
        [items(), dictionary(), items(), condition()],
        both(matches, origin),
    );
    apply(law, [owners, t, ids, p])
}

// Common context: source, records, lo, strict, table, keys, relation,
// retained, P. Both directions preserve the explicit equality k=i.
fn forward() -> Term {
    // g,k,m. Recover the actual record at this key.
    let output = Term::app(v(7), v(1));
    let row = recover(v(5), v(1), output.clone(), v(0));
    let matches = lam(
        [nat(), member(v(5), v(0))],
        apply(Term::fst(v(2)), [v(1), output, row]),
    );
    // g,i,m. Forget only the output component of the origin witness.
    let witness = apply(Term::snd(v(2)), [v(1), v(0)]);
    let k = Term::fst(witness.clone());
    let rest = Term::snd(witness);
    let payload = Term::snd(rest.clone());
    let location = locate(v(5), k.clone(), Term::fst(rest), Term::fst(payload.clone()));
    let origin = lam(
        [nat(), member(v(3), v(0))],
        Term::pair(k, Term::pair(Term::fst(location), Term::snd(payload))),
    );
    Term::lam(records(v(7), v(1), v(0)), Term::pair(matches, origin))
}

fn reverse() -> Term {
    // g,k,y,m. Transport Kept(ids,k) ↔ P(k,table(k)) back to y.
    let location = locate(v(6), v(2), v(1), v(0));
    let result = apply(Term::fst(v(3)), [v(2), Term::fst(location.clone())]);
    let fit = |depth: usize, value| {
        iff(
            kept(v(5 + depth), v(2 + depth)),
            apply(v(4 + depth), [v(2 + depth), value]),
        )
    };
    let back = Term::lam(items(), Term::pi(fit(1, v(0)), fit(2, v(3))));
    let identity = Term::lam(fit(0, v(1)), v(0));
    let matches = lam(
        [nat(), items(), contains(v(10), v(1), v(0))],
        Term::app(Term::j(back, identity, Term::snd(location)), result),
    );
    // g,i,m. The supplied owner comes from keys, not a default lookup.
    let witness = apply(Term::snd(v(2)), [v(1), v(0)]);
    let k = Term::fst(witness.clone());
    let rest = Term::snd(witness);
    let output = Term::app(v(7), k.clone());
    let row = recover(v(5), k.clone(), output.clone(), Term::fst(rest.clone()));
    let origin = lam(
        [nat(), member(v(3), v(0))],
        Term::pair(k, Term::pair(output, Term::pair(row, Term::snd(rest)))),
    );
    Term::lam(
        indexed(v(3), v(4), v(1), v(0), false),
        Term::pair(matches, origin),
    )
}

fn proof() -> Term {
    let goal = iff(
        records(v(7), v(1), v(0)),
        indexed(v(3), v(4), v(1), v(0), false),
    );
    let checked = Term::app(Term::lam(goal, v(0)), Term::pair(forward(), reverse()));
    transfer(lam([items(), condition()], checked))
}

fn statement(shift: bool) -> Term {
    let record_law = records(v(4), v(1), v(0));
    let key_law = indexed(
        keys(v(4)),
        table(Shape::Number.compare(), v(4)),
        v(1),
        v(0),
        shift,
    );
    pi(
        input(),
        pi([items(), condition()], iff(record_law, key_law)),
    )
}

#[test]
fn retained_and_origin_witnesses_transfer_in_both_directions() {
    let name = "record_exact";
    let checked = labelled(name, proof(), statement(false));
    relabel::check(name, &checked, statement(true));
}
