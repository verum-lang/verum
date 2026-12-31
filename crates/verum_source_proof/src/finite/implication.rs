//! A symbolic Boolean consequence of one reviewed immutable guard.
//!
//! For arbitrary D, nonnegative and less predicates, symmetric Boolean Eq
//! and the source parameters, prove
//! `let result = ordered_body in (requires -> (!Eq(x,y) -> !result)) = true`.
//! Here != means negated Eq. This is a theorem of that model only. Neither
//! the concrete Int operators nor the rest of the source VC plan are certified.
//! The existing finite profile and its accepted source fragment are unchanged.
use super::{abstract_over, and, boolean, choose, implies, proof, truth};
use crate::SourceSpan;
use crate::guard_intent::{
    Error, Intent, Predicate, Primitive,
    plan::{self, Component, Op, Plan},
};
use std::path::Path;
use verum_common::List;
use verum_proof::{
    admission::{self, Judgment, Report},
    limits::ReplayLimits,
    projection::{ProjectionError, replay_supervised_at},
    proof_checker::{Certificate, Term},
};

pub mod ordered;

// Absolute telescope slots. Source parameters keep their original order.
const D: usize = 0;
const NONNEGATIVE: usize = 1;
const LESS: usize = 2;
const EQUAL: usize = 3;
const SYMMETRY: usize = 4;
const INPUTS: usize = 5;

fn var(depth: usize, slot: usize) -> Term {
    Term::var(depth - 1 - slot)
}

fn binary(depth: usize, op: usize, x: usize, y: usize) -> Term {
    Term::app(Term::app(var(depth, op), var(depth, x)), var(depth, y))
}

fn close(
    parameters: &[(verum_common::Text, Primitive)],
    mut body: Term,
    bind: fn(Term, Term) -> Term,
) -> Term {
    for (i, (_, ty)) in parameters.iter().enumerate().rev() {
        let domain = match ty {
            Primitive::Int => var(INPUTS + i, D),
            Primitive::Bool => boolean(),
        };
        body = bind(domain, body);
    }
    let relation = |depth| Term::pi(var(depth, D), Term::pi(var(depth + 1, D), boolean()));
    // Symmetry is an explicit input to the theorem, never a kernel rule.
    let x = SYMMETRY;
    let y = x + 1;
    let symmetry = Term::pi(
        var(x, D),
        Term::pi(
            var(y, D),
            Term::id_ty(
                boolean(),
                binary(y + 1, EQUAL, x, y),
                binary(y + 1, EQUAL, y, x),
            ),
        ),
    );
    body = bind(symmetry, body);
    body = bind(relation(EQUAL), body);
    body = bind(relation(LESS), body);
    body = bind(Term::pi(var(NONNEGATIVE, D), boolean()), body);
    bind(Term::universe(0), body)
}

fn atom(depth: usize, p: Predicate) -> Term {
    match p {
        Predicate::Flag(i) => var(depth, INPUTS + i),
        Predicate::Nonnegative(i) => Term::app(var(depth, NONNEGATIVE), var(depth, INPUTS + i)),
        Predicate::Less(i, j) => binary(depth, LESS, INPUTS + i, INPUTS + j),
        Predicate::Equal(i, j) => binary(depth, EQUAL, INPUTS + i, INPUTS + j),
    }
}

fn conjunction(depth: usize, terms: &[(SourceSpan, Predicate)]) -> Term {
    terms.iter().map(|(_, p)| atom(depth, *p)).reduce(and).unwrap_or_else(|| truth(true))
}

fn claim(requires: Term, equality: Term, result: Term) -> Term {
    let not = |x| choose(x, boolean(), truth(false), truth(true));
    implies(requires, implies(not(equality), not(result)))
}

// In the J motive there is one extra binder for the endpoint. The let always
// supplies result, including in the motive, so it cannot be a free hypothesis.
fn goal(i: &Intent, transport: bool) -> Term {
    let depth = INPUTS + i.parameters.len() + usize::from(transport);
    let eq = if transport {
        Term::var(1)
    } else {
        atom(depth + 1, Predicate::Equal(i.denied.0, i.denied.1))
    };
    let requires = conjunction(depth + 1, i.premises.as_slice());
    Term::Let {
        value: Box::new(conjunction(depth, i.factors.as_slice())),
        body: Box::new(Term::id_ty(boolean(), claim(requires, eq, Term::var(0)), truth(true))),
    }
}

/// An immutable source binding and full native root, fixed before any replay.
pub struct Obligation<'a> {
    intent: &'a Intent,
    statement: Term,
}

impl<'a> Obligation<'a> {
    /// Both reviewed inputs come from the verifier. No candidate is read here.
    pub fn prepare(source: &str, intent: &'a Intent, projection: &Term) -> Result<Self, Error> {
        intent.check_binding(source, projection)?;
        // Leave space for the fixed binders, the three inductions and J.
        let cost = intent.parameters.len() + intent.premises.len() + intent.factors.len();
        if cost > admission::MAX_DEPTH.saturating_sub(40) {
            return Err(Error::Limit);
        }
        Ok(Self { intent, statement: close(&intent.parameters, goal(intent, false), Term::pi) })
    }

    pub fn statement(&self) -> &Term {
        &self.statement
    }

    /// Locate the single symbolic target in an independently reviewed source
    /// manifest. This cannot discharge the slot or its siblings. In particular
    /// an equal native root for another source must not transfer approval.
    pub fn bind_component<'p>(
        &self,
        source: &str,
        reviewed: &'p Plan,
        approved: &Term,
    ) -> Result<&'p Component, Error> {
        if approved != self.statement() {
            return Err(Error::ChangedRoot);
        }
        let i = self.intent;
        if i.owner != reviewed.context.owner
            || &plan::build(source, &i.owner.declaration)? != reviewed
        {
            return Err(Error::ChangedContext);
        }
        let slot = reviewed.ensures.get(i.clause).ok_or(Error::Missing)?;
        let [only] = slot.conjuncts.as_slice() else {
            return Err(Error::Unsupported);
        };
        let expected = [
            Op::Atom(Predicate::Equal(i.denied.0, i.denied.1)),
            Op::Not, Op::Result, Op::Not, Op::Implies,
        ];
        if slot.span != i.clause_span || only.formula.postfix.as_slice() != expected.as_slice() {
            return Err(Error::ChangedRoot);
        }

        // The producer folds from the left. Do not silently identify a
        // differently parenthesized term without a proof of reassociation.
        let ordered = |atoms: &[(SourceSpan, Predicate)]| {
            let mut ops = List::new();
            for (n, (_, predicate)) in atoms.iter().enumerate() {
                ops.push(Op::Atom(*predicate));
                if n != 0 {
                    ops.push(Op::And);
                }
            }
            ops
        };
        let mut premises = List::new();
        for (n, clause) in reviewed.context.requires.iter().enumerate() {
            premises.extend(clause.postfix.iter().copied());
            if n != 0 {
                premises.push(Op::And);
            }
        }
        if premises != ordered(i.premises.as_slice())
            || reviewed.context.result_equals.postfix != ordered(i.factors.as_slice())
        {
            return Err(Error::Unsupported);
        }
        Ok(only)
    }

    /// Produce a candidate only. NoProjection leaves this obligation open.
    pub fn produce(&self) -> Result<Judgment, ProjectionError> {
        let i = self.intent;
        let (x, y) = i.denied;
        let factors = i.factors.as_slice();
        let at = factors.iter().position(|(_, p)| {
            *p == Predicate::Equal(x, y) || *p == Predicate::Equal(y, x)
        }).ok_or(ProjectionError::NoProjection)?;
        let depth = INPUTS + i.parameters.len();
        // Split only three Booleans: the complete premise, prefix and selected
        // equality. All suffix operands remain symbolic in the *same* scope.
        // The checker reduces each of the eight leaves to true or rejects it.
        let domains = [boolean(), boolean(), boolean()];
        let result = factors[at + 1..].iter().fold(
            and(Term::var(1), Term::var(0)),
            |left, (_, p)| and(left, atom(depth + 3, *p)),
        );
        let predicate = abstract_over(&domains, claim(Term::var(2), Term::var(0), result));
        let mut term = Term::Let {
            value: Box::new(predicate),
            body: Box::new(proof::induction(&domains, &[2; 3], &mut List::new(), &boolean(), 0)),
        };
        // Instantiate the general derivation with the exact original operands.
        term = Term::app(term, conjunction(depth, i.premises.as_slice()));
        term = Term::app(term, conjunction(depth, &factors[..at]));
        term = Term::app(term, atom(depth, factors[at].1));
        if factors[at].1 == Predicate::Equal(y, x) {
            term = Term::j(
                Term::lam(boolean(), goal(i, true)),
                term,
                binary(depth, SYMMETRY, INPUTS + y, INPUTS + x),
            );
        }
        Ok(Judgment {
            profile: admission::PROFILE.into(),
            statement: self.statement.clone(),
            certificate: Certificate {
                term: close(&i.parameters, term, Term::lam),
                claimed_type: self.statement.clone(),
                metadata: Default::default(),
            },
        })
    }

    /// Reject another well-typed conclusion before invoking the pinned native
    /// checker. The returned verdict is only about the symbolic Boolean root.
    pub fn replay_supervised(
        &self, approved: &Term, worker: &Path, bytes: &[u8], limits: ReplayLimits,
    ) -> Result<Report, Error> {
        if approved != self.statement() {
            return Err(Error::ChangedRoot);
        }
        Ok(replay_supervised_at(approved, worker, bytes, limits))
    }
}
