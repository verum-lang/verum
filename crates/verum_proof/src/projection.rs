//! Proof production for a conjunction containing a denied equality.
//!
//! The reviewer supplies the ordered context and goal independently. Values
//! range over an arbitrary type. Other propositions are parameters. No source,
//! integer domain, arithmetic, or Boolean-to-proposition mapping is checked.
use crate::admission::{self, AdmissionLimits, Judgment, ReplayOutcome, Report};
use crate::proof_checker::{Certificate, Foundation, Term};

/// Slots are numbered from zero in declaration order within each group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    Proposition(usize),
    Equal(usize, usize),
}

/// For arbitrary D, values in D, propositions and F, prove
/// premises -> (Id(D,x,y) -> F) -> conjunction -> F.
/// The conjunction is a left-associated product in the given order.
#[derive(Clone, Copy, Debug)]
pub struct Projection<'a> {
    pub values: usize,
    pub propositions: usize,
    pub premises: &'a [usize],
    /// Ordered endpoints. A reversed conjunct requires explicit transport.
    pub denied: (usize, usize),
    pub conjunction: &'a [Atom],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionError {
    TooLarge,
    InvalidContext,
    /// The producer found no direct projection. This does not refute the goal.
    NoProjection,
}

impl Projection<'_> {
    fn validate(&self) -> Result<(), ProjectionError> {
        // Bound indices and tree construction before any arithmetic or walks.
        let mut room = admission::MAX_DEPTH.saturating_sub(12);
        for n in [
            self.values,
            self.propositions,
            self.premises.len(),
            self.conjunction.len(),
        ] {
            room = room.checked_sub(n).ok_or(ProjectionError::TooLarge)?;
        }
        let (x, y) = self.denied;
        if self.conjunction.is_empty()
            || x == y
            || x >= self.values
            || y >= self.values
            || self.premises.iter().any(|&i| i >= self.propositions)
            || self.conjunction.iter().any(|&atom| match atom {
                Atom::Proposition(i) => i >= self.propositions,
                Atom::Equal(i, j) => i >= self.values || j >= self.values,
            })
        {
            return Err(ProjectionError::InvalidContext);
        }
        Ok(())
    }

    // Extra binders since D, values, propositions, F.
    fn value(&self, slot: usize, extra: usize) -> Term {
        Term::var(extra + self.propositions + self.values - slot)
    }

    fn carrier(&self, extra: usize) -> Term {
        Term::var(extra + self.propositions + self.values + 1)
    }

    fn atom(&self, atom: Atom, extra: usize) -> Term {
        match atom {
            Atom::Proposition(i) => Term::var(extra + self.propositions - i),
            Atom::Equal(i, j) => Term::id_ty(
                self.carrier(extra),
                self.value(i, extra),
                self.value(j, extra),
            ),
        }
    }

    fn close(&self, inner: Term, bind: fn(Term, Term) -> Term) -> Term {
        let k = self.premises.len();
        let (x, y) = self.denied;
        let contra = Term::pi(self.atom(Atom::Equal(x, y), k), Term::var(k + 1));
        let mut product = self.atom(self.conjunction[0], k + 1);
        for &next in &self.conjunction[1..] {
            // The right component of Sigma has one additional binder.
            product = Term::sigma(product, self.atom(next, k + 2));
        }
        let mut t = bind(contra, bind(product, inner));
        for (i, &slot) in self.premises.iter().enumerate().rev() {
            t = bind(self.atom(Atom::Proposition(slot), i), t);
        }
        for _ in 0..=self.propositions {
            t = bind(Term::universe(0), t);
        }
        for i in (0..self.values).rev() {
            t = bind(Term::var(i), t);
        }
        bind(Term::universe(0), t)
    }

    /// Build the exact root without consulting the proof or running search.
    pub fn statement(&self) -> Result<Term, ProjectionError> {
        self.validate()?;
        Ok(self.close(Term::var(self.premises.len() + 2), Term::pi))
    }

    /// Construct ordinary native evidence. This never decides acceptance.
    pub fn produce(&self) -> Result<Judgment, ProjectionError> {
        let statement = self.statement()?;
        let (x, y) = self.denied;
        let index = self
            .conjunction
            .iter()
            .position(|&a| a == Atom::Equal(x, y) || a == Atom::Equal(y, x))
            .ok_or(ProjectionError::NoProjection)?;
        let mut proof = Term::var(0);
        for _ in index + 1..self.conjunction.len() {
            proof = Term::fst(proof);
        }
        if index > 0 {
            proof = Term::snd(proof);
        }
        if self.conjunction[index] == Atom::Equal(y, x) {
            // Transport refl(y) along y = x with motive z ↦ Id(D,z,y).
            let k = self.premises.len() + 2;
            let motive = Term::lam(
                self.carrier(k),
                Term::id_ty(self.carrier(k + 1), Term::var(0), self.value(y, k + 1)),
            );
            proof = Term::j(motive, Term::refl(self.value(y, k)), proof);
        }
        let term = self.close(Term::app(Term::var(1), proof), Term::lam);
        Ok(Judgment {
            profile: admission::PROFILE.into(),
            certificate: Certificate {
                term,
                claimed_type: statement.clone(),
                metadata: Default::default(),
            },
            statement,
        })
    }

    /// Direct replay for bounded local fixtures.
    pub fn replay(&self, bytes: &[u8]) -> Result<Report, ProjectionError> {
        Ok(check_root(
            &self.statement()?,
            bytes,
            AdmissionLimits::default(),
            admission::replay,
        ))
    }

    /// Bind the root before starting the independent checker. The host owns
    /// the worker path, executable pin, resource policy and projection.
    /// Only a worker receipt with installed limits documents a worker run.
    #[cfg(feature = "process")]
    pub fn replay_supervised(
        &self,
        worker: &std::path::Path,
        bytes: &[u8],
        limits: crate::limits::ReplayLimits,
    ) -> Result<Report, ProjectionError> {
        Ok(replay_supervised_at(&self.statement()?, worker, bytes, limits))
    }
}

/// Replay one intensional judgment under a separate, verifier-owned root.
/// The expected type must be fixed before inspecting submitted evidence.
#[cfg(feature = "process")]
pub fn replay_supervised_at(
    expected: &Term,
    worker: &std::path::Path,
    bytes: &[u8],
    limits: crate::limits::ReplayLimits,
) -> Report {
    if !limits.is_valid() {
        return Report::refusal(
            Foundation::Intensional,
            limits.admission,
            ReplayOutcome::Inconclusive,
            "policy",
            "invalid_limits",
            "Invalid replay policy.",
        );
    }
    check_root(expected, bytes, limits.admission, |input| {
        crate::process::replay_with_limits(worker, input, Foundation::Intensional, limits)
    })
}

fn check_root(
    expected: &Term,
    bytes: &[u8],
    limits: AdmissionLimits,
    check: impl FnOnce(&[u8]) -> Report,
) -> Report {
    let foundation = Foundation::Intensional;
    let submitted = match admission::decode_judgment(bytes, foundation, limits) {
        Ok(judgment) => judgment,
        Err(report) => return report,
    };
    if &submitted.statement != expected {
        return Report::refusal(
            foundation,
            limits,
            ReplayOutcome::Rejected,
            "statement",
            "projection_mismatch",
            "The submitted judgment differs from the independently supplied projection.",
        );
    }
    // Replay the same immutable bytes through the existing admission path.
    drop(submitted);
    check(bytes)
}
