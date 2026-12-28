//! Apply the actual quick_iff proof to all of its inputs. Eliminate the
//! existential package using its own pair of decisions. The read bits must
//! reduce inside the checker, including the Boolean order at both spines.
use super::{
    decision::*,
    equality::Shape,
    exact_with,
    filter::*,
    labelled,
    nat::*,
    order::{Law, law, ordered_bit},
    projection::Payload,
    relabel, theorem,
};
use verum_common::List;
use verum_proof::{admission::Judgment, proof_checker::Term};

#[derive(Clone, Copy)]
struct Event {
    payload: Payload,
    candidates: &'static [usize],
    field_only: bool,
}

#[derive(Clone, Copy)]
enum Equality {
    Inline,
    Shared,
}

// When the observation is present, compatibility is a function from the
// presence proof to the equality of projected atoms. Reuse the filter's
// equations by applying that function, or by abstracting over its input.
fn compatible(payload: Payload, p_under_presence: Term) -> Term {
    Term::pi(holds(yes()), payload.projected_fit(p_under_presence))
}

// Structural laws are shared by concrete events and the universal proof.
pub(super) fn prefix(output: Term, view: Term) -> List<Term> {
    let mut args = spines();
    args.extend([
        boolean(),
        Term::lam(universe(), decision(v(0))),
        output,
        view,
        identity(),
        Term::lam(nat(), succ(v(0))),
        comparison(),
        rise(),
        transitivity(),
        yes(),
        no(),
        void(),
        absurd(),
        clash(),
        bits(),
        join(),
        Term::lam(boolean(), Term::refl(v(0))),
        Term::lam(boolean(), Term::refl(no())),
        ordered_bit(),
        ordered_bit(),
        law(Law::Bound),
        law(Law::Suffix),
        Term::lam(nat(), Term::refl(yes())),
        law(Law::Bound),
        law(Law::Suffix),
        law(Law::Build),
        at_nat(membership(0)),
        at_nat(membership(0)),
    ]);
    args.extend(member_laws());
    args.extend(member_laws());
    args.extend([
        no_back(),
        read(),
        branch(),
        lam([universe(), v(0)], pos(v(1), v(0))),
        lam([universe(), denial(v(0))], neg(v(1), v(0))),
    ]);
    assert_eq!(args.len(), 51);
    args
}

fn arguments(event: Event, list_equality: Term) -> List<Term> {
    let Event {
        payload,
        candidates,
        field_only,
    } = event;
    let keep_seen = lam(
        [nat(), items(), compatible(payload, v(2))],
        apply(
            keep(),
            [
                v(2),
                v(1),
                payload.to_atom(v(2), Term::app(v(0), Term::refl(yes()))),
            ],
        ),
    );
    let drop_seen = lam(
        [
            nat(),
            items(),
            pi([universe(), compatible(payload, v(3))], v(1)),
        ],
        apply(
            drop_head(),
            [
                v(2),
                v(1),
                lam(
                    [universe(), fits(v(3))],
                    apply(
                        v(2),
                        [v(1), Term::lam(holds(yes()), payload.lift_atom(v(5), v(1)))],
                    ),
                ),
            ],
        ),
    );
    let mut args = prefix(payload.carrier(), payload.carrier());
    args.extend([
        list_equality.clone(),
        Term::lam(nat(), payload.emit(v(0))),
        payload.compare(&list_equality),
        payload.projection(),
        payload.compare(&list_equality),
        literal(&[0]),
        yes(),
        payload.observation(),
        yes(),
        payload.decision(),
        if field_only { yes() } else { no() },
        filter(),
        Term::refl(empty()),
        keep_seen,
        drop_seen,
        numeral(0),
        literal(candidates),
        literal(&[1, 2]),
        Term::refl(yes()),
    ]);
    assert_eq!(args.len(), 70);
    args
}

// Independently express Exact × (Permitted × field policy), retaining
// nonemptiness separately from agreement over every compatible candidate.
fn valid(event: Event) -> Term {
    let Event {
        payload,
        candidates,
        field_only,
    } = event;
    let ps = literal(candidates);
    let some = Term::sigma(
        nat(),
        Term::sigma(member(ps.clone(), v(0)), compatible(payload, v(2))),
    );
    let all = pi(
        [nat(), member(ps, v(0)), compatible(payload, v(2))],
        payload.agrees(v(2)),
    );
    let allowed = Term::pi(
        holds(yes()),
        Term::sigma(holds(yes()), Term::sigma(some, all)),
    );
    let policy = Term::pi(
        holds(if field_only { yes() } else { no() }),
        Term::id_ty(boolean(), yes(), no()),
    );
    Term::sigma(
        exact_with(literal(candidates), &[1, 2], compatible(payload, v(2))),
        Term::sigma(allowed, policy),
    )
}

use Direction::{Forward, Reverse};

enum Direction {
    Forward,
    Reverse,
}

pub(super) fn decision_rule(q: Term) -> Term {
    apply(
        Term::snd(Term::snd(q.clone())),
        [Term::fst(q.clone()), Term::fst(Term::snd(q))],
    )
}

fn close(
    proof: &Judgment,
    event: Event,
    equality: Equality,
    using: Direction,
    label: &str,
) -> Judgment {
    // Under the lambda binding the source theorem at Var(0), Var(1)
    // refers to the outer list comparator in the shared presentation.
    let comparator = match equality {
        Equality::Inline => Shape::Sequence.compare(),
        Equality::Shared => v(1),
    };
    let applied = arguments(event, comparator)
        .into_iter()
        .fold(v(0), Term::app);
    let result = Term::app(
        Term::lam(proof.statement.clone(), applied),
        proof.certificate.term.clone(),
    );
    // q : Σd₀. Σg₀. Πd g. (read(d) && read(g) = true) ↔ Valid.
    // Use d₀ and g₀, including the computed guard, with no asserted tags.
    let refute = matches!(using, Reverse);
    let q = v(usize::from(refute));
    let rule = decision_rule(q);
    let (body, goal) = if refute {
        let tag = Term::app(Term::snd(rule), v(0));
        (
            Term::lam(valid(event), Term::app(clash(), tag)),
            denial(valid(event)),
        )
    } else {
        (Term::app(Term::fst(rule), Term::refl(yes())), valid(event))
    };
    let decision = Term::Let {
        value: Box::new(result),
        body: Box::new(body),
    };
    let term = match equality {
        Equality::Inline => decision,
        Equality::Shared => Term::Let {
            value: Box::new(Shape::Sequence.compare()),
            body: Box::new(decision),
        },
    };
    labelled(label, term, goal)
}

#[test]
fn quick_accepts_the_event_and_refutes_its_field_only_twin() {
    let proof = theorem("quick_iff");
    let plain = Event {
        payload: Payload::Atom,
        candidates: &[0, 1, 2],
        field_only: false,
    };
    let restricted = Event {
        field_only: true,
        ..plain
    };
    let ok = "quick_iff_kept";
    let bad = "quick_iff_forbidden";
    relabel::check(
        ok,
        &close(&proof, plain, Equality::Inline, Forward, ok),
        valid(restricted),
    );
    relabel::check(
        bad,
        &close(&proof, restricted, Equality::Inline, Reverse, bad),
        denial(valid(plain)),
    );
}

fn compare_outputs(
    candidates: &'static [usize],
    equality: Equality,
    contradiction: &str,
    agreement: &str,
) {
    let proof = theorem("quick_iff");
    let different = Event {
        payload: Payload::WithId,
        candidates,
        field_only: false,
    };
    let same = Event {
        payload: Payload::WithOne,
        ..different
    };
    // The same [1,2] survive at [0]. Only owner 2's unobserved atom
    // distinguishes their full outputs [1,1] and [1,2].
    let negative = close(&proof, different, equality, Reverse, contradiction);
    let positive = close(&proof, same, equality, Forward, agreement);
    if matches!(equality, Equality::Shared) {
        // Compare the same type and metadata with three expanded copies.
        // No assumption about the verdict or cost of the expanded term.
        for (short, expanded) in [
            (
                &negative,
                close(&proof, different, Equality::Inline, Reverse, contradiction),
            ),
            (
                &positive,
                close(&proof, same, Equality::Inline, Forward, agreement),
            ),
        ] {
            assert_eq!(short.statement, expanded.statement);
            assert_eq!(short.certificate.metadata, expanded.certificate.metadata);
            assert!(
                serde_json::to_vec(short).unwrap().len()
                    < serde_json::to_vec(&expanded).unwrap().len()
            );
        }
    }
    relabel::check(contradiction, &negative, denial(valid(same)));
    // Prove the proposition whose refutation the substitution claimed.
    // This proof must in turn fail on the original, conflicting event.
    relabel::check(agreement, &positive, valid(different));
}

#[test]
fn quick_rejects_disagreement_hidden_by_the_projected_coordinate() {
    compare_outputs(
        &[1, 2],
        Equality::Inline,
        "quick_iff_disagreement",
        "quick_iff_agreement",
    );
}

#[test]
fn quick_shares_list_equality_across_ids_outputs_and_views() {
    // Include the incompatible row at zero. The filter must drop it
    // while still checking the full outputs of both retained candidates.
    compare_outputs(
        &[0, 1, 2],
        Equality::Shared,
        "quick_iff_shared_disagreement",
        "quick_iff_shared_agreement",
    );
}
