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
    relabel, theorem,
};
use verum_common::List;
use verum_proof::{admission::Judgment, proof_checker::Term};

// When the observation is present, compatibility is a function from the
// presence proof to the equality of projected atoms. Reuse the filter's
// equations by applying that function, or by abstracting over its input.
fn compatible(p_under_presence: Term) -> Term {
    Term::pi(holds(yes()), fits(p_under_presence))
}

fn arguments(field_only: bool) -> List<Term> {
    let keep_seen = lam(
        [nat(), items(), compatible(v(2))],
        apply(keep(), [v(2), v(1), Term::app(v(0), Term::refl(yes()))]),
    );
    let drop_seen = lam(
        [nat(), items(), pi([universe(), compatible(v(3))], v(1))],
        apply(
            drop_head(),
            [
                v(2),
                v(1),
                lam(
                    [universe(), fits(v(3))],
                    apply(v(2), [v(1), Term::lam(holds(yes()), v(1))]),
                ),
            ],
        ),
    );
    let mut args = spines();
    args.extend([
        boolean(),
        Term::lam(universe(), decision(v(0))),
        nat(),
        nat(),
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
        Shape::Sequence.compare(),
        Term::lam(nat(), output(v(0))),
        Shape::Number.compare(),
        // At the fixed position [0] the projected view is the output atom.
        lam([items(), nat()], v(0)),
        Shape::Number.compare(),
        literal(&[0]),
        yes(),
        numeral(1),
        yes(),
        numeral(1),
        if field_only { yes() } else { no() },
        filter(),
        Term::refl(empty()),
        keep_seen,
        drop_seen,
        numeral(0),
        literal(&[0, 1, 2]),
        literal(&[1, 2]),
        Term::refl(yes()),
    ]);
    assert_eq!(args.len(), 70);
    args
}

// Independently express Exact × (Permitted × field policy), retaining
// nonemptiness separately from agreement over every compatible candidate.
fn valid(field_only: bool) -> Term {
    let ps = literal(&[0, 1, 2]);
    let some = Term::sigma(
        nat(),
        Term::sigma(member(ps.clone(), v(0)), compatible(v(2))),
    );
    let all = pi([nat(), member(ps, v(0)), compatible(v(2))], fits(v(2)));
    let allowed = Term::pi(
        holds(yes()),
        Term::sigma(holds(yes()), Term::sigma(some, all)),
    );
    let policy = Term::pi(
        holds(if field_only { yes() } else { no() }),
        Term::id_ty(boolean(), yes(), no()),
    );
    Term::sigma(
        exact_with(&[1, 2], compatible(v(2))),
        Term::sigma(allowed, policy),
    )
}

fn close(proof: &Judgment, field_only: bool, label: &str) -> Judgment {
    let applied = arguments(field_only).into_iter().fold(v(0), Term::app);
    let result = Term::app(
        Term::lam(proof.statement.clone(), applied),
        proof.certificate.term.clone(),
    );
    // q : Σd₀. Σg₀. Πd g. (read(d) && read(g) = true) ↔ Valid.
    // Use d₀ and g₀, including the computed guard, with no asserted tags.
    let q = v(usize::from(field_only));
    let rule = apply(
        Term::snd(Term::snd(q.clone())),
        [Term::fst(q.clone()), Term::fst(Term::snd(q))],
    );
    let (body, goal) = if field_only {
        let tag = Term::app(Term::snd(rule), v(0));
        (
            Term::lam(valid(true), Term::app(clash(), tag)),
            denial(valid(true)),
        )
    } else {
        (Term::app(Term::fst(rule), Term::refl(yes())), valid(false))
    };
    labelled(
        label,
        Term::Let {
            value: Box::new(result),
            body: Box::new(body),
        },
        goal,
    )
}

#[test]
fn quick_accepts_the_event_and_refutes_its_field_only_twin() {
    let proof = theorem("quick_iff");
    let ok = "quick_iff_kept";
    let bad = "quick_iff_forbidden";
    relabel::check(ok, &close(&proof, false, ok), valid(true));
    relabel::check(bad, &close(&proof, true, bad), denial(valid(false)));
}
