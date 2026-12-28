//! Native projection of list outputs. Each coordinate is an option encoded
//! by zero for missing and successor for a present atom. No lookup assumes
//! that the position exists or that positions are sorted or distinct.
use super::{equality::Shape, filter::*, nat::*};
use verum_proof::proof_checker::Term;

// Fold a list to its lookup function. At (head,tail) index zero succeeds
// and successor i delegates to the induction hypothesis on tail at i.
fn lookup() -> Term {
    let family = Term::pi(nat(), nat());
    let missing = Term::lam(nat(), numeral(0));
    let next = lam([nat(), nat()], Term::app(v(3), v(1)));
    let step = lam(
        [nat(), items(), family.clone(), nat()],
        induct(v(0), Term::lam(nat(), nat()), [succ(v(3)), next]),
    );
    Term::lam(
        items(),
        induct(v(0), Term::lam(items(), family), [missing, step]),
    )
}

fn project() -> Term {
    // Under positions, output, position, remaining positions, mapped tail.
    let atom = apply(lookup(), [v(3), v(2)]);
    let step = lam([nat(), items(), items()], push(atom, v(0)));
    lam(
        [items(), items()],
        induct(v(1), Term::lam(items(), items()), [empty(), step]),
    )
}

#[derive(Clone, Copy)]
pub(super) enum Payload {
    // A singleton output and its view represented by the contained atom.
    Atom,
    // Two-coordinate outputs. Coordinate 1 contains either the owner ID
    // or the same atom 1 for everyone. Observe only coordinate 0.
    WithId,
    WithOne,
}

impl Payload {
    pub(super) fn candidates(self) -> Term {
        match self {
            Self::Atom => literal(&[0, 1, 2]),
            Self::WithId | Self::WithOne => literal(&[1, 2]),
        }
    }

    pub(super) fn carrier(self) -> Term {
        match self {
            Self::Atom => nat(),
            Self::WithId | Self::WithOne => items(),
        }
    }

    pub(super) fn compare(self) -> Term {
        match self {
            Self::Atom => Shape::Number.compare(),
            Self::WithId | Self::WithOne => Shape::Sequence.compare(),
        }
    }

    pub(super) fn emit(self, p: Term) -> Term {
        let first = output(p.clone());
        match self {
            Self::Atom => first,
            Self::WithId => push(first, push(p, empty())),
            Self::WithOne => push(first, literal(&[1])),
        }
    }

    pub(super) fn observation(self) -> Term {
        match self {
            Self::Atom => numeral(1),
            Self::WithId | Self::WithOne => literal(&[1]),
        }
    }

    pub(super) fn decision(self) -> Term {
        match self {
            Self::Atom => numeral(1),
            Self::WithId | Self::WithOne => literal(&[1, 1]),
        }
    }

    pub(super) fn projection(self) -> Term {
        match self {
            Self::Atom => lam([items(), nat()], v(0)),
            Self::WithId | Self::WithOne => project(),
        }
    }

    // Independently reconstruct the normal form at positions [0]. The
    // application must check against the result of the recursive map.
    fn view(self, x: Term) -> Term {
        match self {
            Self::Atom => x,
            Self::WithId | Self::WithOne => push(succ(x), empty()),
        }
    }

    pub(super) fn projected_fit(self, p: Term) -> Term {
        Term::id_ty(self.carrier(), self.view(output(p)), self.view(numeral(1)))
    }

    pub(super) fn agrees(self, p: Term) -> Term {
        Term::id_ty(self.carrier(), self.emit(p), self.decision())
    }

    // The filter equations use a single atom. Transport along equality of
    // actual views in one direction and along atom equality in the other.
    pub(super) fn to_atom(self, p: Term, path: Term) -> Term {
        if matches!(self, Self::Atom) {
            return path;
        }
        // This total map is a left inverse on [some x]. Empty and missing
        // are irrelevant to the inverse law and are not used as evidence.
        let first = induct(
            v(0),
            Term::lam(items(), nat()),
            [numeral(0), lam([nat(), items(), nat()], v(2))],
        );
        let decode = induct(
            first,
            Term::lam(nat(), nat()),
            [numeral(0), lam([nat(), nat()], v(1))],
        );
        let motive = Term::lam(items(), Term::id_ty(nat(), output(v(2)), decode));
        let recover = lam(
            [nat(), self.projected_fit(v(0))],
            Term::j(motive, Term::refl(output(v(1))), v(0)),
        );
        apply(recover, [p, path])
    }

    pub(super) fn lift_atom(self, p: Term, path: Term) -> Term {
        if matches!(self, Self::Atom) {
            return path;
        }
        let motive = Term::lam(
            nat(),
            Term::id_ty(items(), self.view(output(v(2))), self.view(v(0))),
        );
        let lift = lam(
            [nat(), fits(v(0))],
            Term::j(motive, Term::refl(self.view(output(v(1)))), v(0)),
        );
        apply(lift, [p, path])
    }
}

#[test]
fn projection_distinguishes_absence_from_zero_and_preserves_position_order() {
    use super::relabel;
    use verum_proof::admission::ReplayOutcome::{Accepted, Rejected};
    let positions = literal(&[2, 0, 1, 0]);
    let actual = apply(project(), [positions, literal(&[0, 7])]);
    let expected = literal(&[0, 1, 8, 1]);
    let check = |claim: Term| {
        judgment(
            Term::refl(claim.clone()),
            Term::id_ty(items(), actual.clone(), claim),
        )
    };
    relabel::assert_native(&check(expected), Accepted, None);
    for wrong in [[1, 1, 8, 1], [0, 8, 1, 1]] {
        relabel::assert_native(&check(literal(&wrong)), Rejected, Some("type_mismatch"));
    }
}

#[test]
fn survivors_share_a_view_even_when_their_outputs_differ() {
    use super::relabel;
    use verum_proof::admission::ReplayOutcome::Accepted;
    for (model, tails) in [(Payload::WithId, [1, 2]), (Payload::WithOne, [1, 1])] {
        // Pin the actual rows and the two images independently. A single
        // observed atom 1 is represented by [some 1], encoded as [2].
        for (p, last) in [1, 2].into_iter().zip(tails) {
            let row = model.emit(numeral(p));
            let view = apply(model.projection(), [literal(&[0]), row.clone()]);
            let expected = literal(&[1, last]);
            let image = literal(&[2]);
            let pair = Term::sigma(
                Term::id_ty(items(), row, expected.clone()),
                Term::id_ty(items(), view, image.clone()),
            );
            let witness = Term::pair(Term::refl(expected), Term::refl(image));
            relabel::assert_native(&judgment(witness, pair), Accepted, None);
        }
    }
}
