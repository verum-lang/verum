//! Two independent predicates P and Q on a key and a complete output.
//! Transfer (some member satisfies P) and (every member satisfying P
//! also satisfies Q). No premise asserts that the two policies agree.
use super::super::{
    equality::Shape,
    event::{bind, both, iff},
    filter::{items, member},
    labelled,
    nat::*,
    relabel,
};
use super::{
    applications::input,
    dictionary, keys,
    membership::{contains, theorem},
    rows, table,
};
use verum_proof::proof_checker::Term;

pub(super) fn condition() -> Term {
    pi([nat(), items()], universe())
}

fn records(input: Term, p: Term, q: Term) -> Term {
    // rows, P, Q. The same record witnesses membership and compatibility.
    let exists = Term::sigma(
        nat(),
        Term::sigma(
            items(),
            both(contains(v(4), v(1), v(0)), apply(v(3), [v(1), v(0)])),
        ),
    );
    let all = pi(
        [
            nat(),
            items(),
            contains(v(4), v(1), v(0)),
            apply(v(4), [v(2), v(1)]),
        ],
        apply(v(4), [v(3), v(2)]),
    );
    let law = lam([rows(), condition(), condition()], both(exists, all));
    apply(law, [input, p, q])
}

fn indexed(ids: Term, t: Term, p: Term, q: Term, shift: bool) -> Term {
    // keys, table, P, Q. Mutate only the lookup under universal agreement.
    let exists = Term::sigma(
        nat(),
        both(
            member(v(4), v(0)),
            apply(v(2), [v(0), Term::app(v(3), v(0))]),
        ),
    );
    let key = if shift { succ(v(2)) } else { v(2) };
    let all = pi(
        [
            nat(),
            member(v(4), v(0)),
            apply(v(3), [v(1), Term::app(v(4), v(1))]),
        ],
        apply(v(3), [v(2), Term::app(v(5), key)]),
    );
    let law = lam(
        [items(), dictionary(), condition(), condition()],
        both(exists, all),
    );
    apply(law, [ids, t, p, q])
}

pub(super) fn locate(relation: Term, k: Term, y: Term, member: Term) -> Term {
    Term::app(Term::fst(apply(relation, [k, y])), member)
}

pub(super) fn recover(relation: Term, k: Term, output: Term, member: Term) -> Term {
    let reconstruct = Term::snd(apply(relation, [k, output.clone()]));
    Term::app(reconstruct, Term::pair(member, Term::refl(output)))
}

// Both directions start with src,rows,lo,strict,table,keys,relation,P,Q.
fn forward() -> Term {
    // g.1 supplies k,y,(membership,P). Carry P(k,y) along y = table(k).
    let witness = |g| Term::fst(g);
    let owner = |g| Term::fst(witness(g));
    let row = Term::snd(witness(v(0)));
    let evidence = Term::snd(row.clone());
    let pair = locate(
        v(3),
        owner(v(0)),
        Term::fst(row),
        Term::fst(evidence.clone()),
    );
    let transport = Term::lam(items(), apply(v(3), [owner(v(1)), v(0)]));
    let fit = Term::j(transport, Term::snd(evidence), Term::snd(pair.clone()));
    let exists = Term::pair(owner(v(0)), Term::pair(Term::fst(pair), fit));

    // g,k,m,p. Rebuild the original record using the exact table value.
    let output = Term::app(v(8), v(2));
    let candidate = recover(v(6), v(2), output.clone(), v(1));
    let all = lam(
        [
            nat(),
            member(v(5), v(0)),
            apply(v(4), [v(1), Term::app(v(7), v(1))]),
        ],
        apply(Term::snd(v(3)), [v(2), output, candidate, v(0)]),
    );
    Term::lam(records(v(7), v(1), v(0)), Term::pair(exists, all))
}

fn reverse() -> Term {
    let witness = Term::fst(v(0));
    let id = Term::fst(witness.clone());
    let evidence = Term::snd(witness);
    let value = Term::app(v(5), id.clone());
    let row = recover(v(3), id.clone(), value.clone(), Term::fst(evidence.clone()));
    let exists = Term::pair(id, Term::pair(value, Term::pair(row, Term::snd(evidence))));

    // g,k,y,m,p. P moves forward along the output equality, Q moves back.
    let pair = locate(v(7), v(3), v(2), v(1));
    let path = Term::snd(pair.clone());
    let fit = Term::j(
        Term::lam(items(), apply(v(7), [v(4), v(0)])),
        v(0),
        path.clone(),
    );
    let result = apply(Term::snd(v(4)), [v(3), Term::fst(pair), fit]);
    let back = Term::lam(
        items(),
        Term::pi(apply(v(6), [v(4), v(0)]), apply(v(7), [v(5), v(4)])),
    );
    let identity = Term::lam(apply(v(5), [v(3), v(2)]), v(0));
    let all = lam(
        [
            nat(),
            items(),
            contains(v(10), v(1), v(0)),
            apply(v(5), [v(2), v(1)]),
        ],
        Term::app(Term::j(back, identity, path), result),
    );
    Term::lam(
        indexed(v(3), v(4), v(1), v(0), false),
        Term::pair(exists, all),
    )
}

fn proof() -> Term {
    // Supply the dependent goal when checking the existential witnesses.
    // Inferring the family from a pair alone would fix its first field.
    let goal = iff(
        records(v(7), v(1), v(0)),
        indexed(v(3), v(4), v(1), v(0), false),
    );
    let checked = Term::app(Term::lam(goal, v(0)), Term::pair(forward(), reverse()));
    transfer(lam([condition(), condition()], checked))
}

// Both Exact and Permitted consume the same relation for the same
// records, lower bound and order proof. Neither is an extra assumption.
pub(super) fn transfer(body: Term) -> Term {
    let source = theorem();
    let relation = apply(v(5), [v(4), v(3), v(2)]);
    let application = lam(
        input(),
        bind(
            table(Shape::Number.compare(), v(2)),
            bind(keys(v(3)), bind(relation, body)),
        ),
    );
    Term::app(
        Term::lam(source.statement, application),
        source.certificate.term,
    )
}

fn statement(shift: bool) -> Term {
    let direct = records(v(4), v(1), v(0));
    let via_keys = indexed(
        keys(v(4)),
        table(Shape::Number.compare(), v(4)),
        v(1),
        v(0),
        shift,
    );
    pi(
        input(),
        pi([condition(), condition()], iff(direct, via_keys)),
    )
}

#[test]
fn existence_and_full_agreement_transfer_in_both_directions() {
    let name = "record_policy";
    let checked = labelled(name, proof(), statement(false));
    relabel::check(name, &checked, statement(true));
}
