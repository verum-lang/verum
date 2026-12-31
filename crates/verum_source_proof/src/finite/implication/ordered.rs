//! Bind one ordered Boolean component to its exact symbolic native type.
//!
//! Model: the existing implication telescope (arbitrary D, Nonnegative,
//! Less and Boolean Eq with an explicit symmetry argument). Ge(x,y) is
//! DEFINED as !Less(x,y) here. No totality, reflexivity or transitivity is
//! assumed. Review that interpretation separately before any source claim.
//! The proof quantifies over independent observations, then instantiates
//! them at the original terms, with an explicit J for reversed equality.
//! No sibling postcondition is a premise. Even a successful native replay
//! concerns this model only, never the arithmetic or execution of Int.
use super::{
    INPUTS, SYMMETRY, abstract_over, and, atom, binary, boolean, choose, close, implies, proof,
    truth,
};
use crate::guard_intent::{
    Error, Predicate, Primitive,
    plan::{Component, Context, Formula, Op, Plan},
};
use verum_common::{List, Maybe};
use verum_proof::{
    admission::{self, Judgment},
    proof_checker::{Certificate, Term},
};
type Result<T> = std::result::Result<T, Error>;

const MAX_ARGUMENTS: usize = 6;

fn formula(f: &Formula, mut read: impl FnMut(Predicate) -> Result<Term>) -> Result<Term> {
    let mut stack = List::new();
    let not = |t| choose(t, boolean(), truth(false), truth(true));
    for op in &f.postfix {
        let term = match *op {
            Op::Atom(p) => read(p)?,
            Op::Ge(x, y) => not(read(Predicate::Less(x, y))?),
            Op::Literal(b) => truth(b),
            Op::Result => Term::var(0), // allowed only under the postcondition Let
            Op::Not => not(stack.pop().ok_or(Error::Unsupported)?),
            Op::And | Op::Or | Op::Implies => {
                let b = stack.pop().ok_or(Error::Unsupported)?;
                let a = stack.pop().ok_or(Error::Unsupported)?;
                match op {
                    Op::And => and(a, b),
                    Op::Or => choose(a, boolean(), truth(true), b),
                    _ => implies(a, b),
                }
            }
            Op::Integer(_) => return Err(Error::Unsupported),
        };
        stack.push(term);
    }
    if stack.len() != 1 {
        return Err(Error::Unsupported);
    }
    stack.pop().ok_or(Error::Unsupported)
}

fn requirements(ctx: &Context, depth: usize) -> Result<Term> {
    let mut clauses = ctx
        .requires
        .iter()
        .map(|f| formula(f, |p| Ok(atom(depth, p))));
    let Some(first) = clauses.next() else {
        return Ok(truth(true));
    };
    clauses.try_fold(first?, |lhs, rhs| Ok(and(lhs, rhs?)))
}

fn goal(
    ctx: &Context,
    post: &Formula,
    transport: Maybe<Predicate>,
    pending: &[Predicate],
) -> Result<Term> {
    let depth = INPUTS + ctx.parameters.len() + usize::from(transport.is_some());
    let value = formula(&ctx.result_equals, |p| Ok(atom(depth, p)))?;
    let clause = formula(post, |p| {
        Ok(if Some(p) == transport {
            Term::var(1)
        } else if let Predicate::Equal(x, y) = p
            && pending.contains(&p)
        {
            // Later transports still have the orientation used by the body.
            atom(depth + 1, Predicate::Equal(y, x))
        } else {
            atom(depth + 1, p)
        })
    })?;
    let assertion = implies(requirements(ctx, depth + 1)?, clause);
    Ok(Term::Let {
        value: Box::new(value),
        body: Box::new(Term::id_ty(boolean(), assertion, truth(true))),
    })
}

/// Select the declaration and both zero-based indices on the verifier side.
/// Pin the complete Plan and statement before inspecting a candidate.
/// For supervised replay use projection::replay_supervised_at on statement().
pub struct Obligation<'a> {
    context: &'a Context,
    component: &'a Component,
    statement: Term,
}
impl<'a> Obligation<'a> {
    pub fn prepare(
        source: &str,
        approved: &'a Plan,
        reported: &Plan,
        slot: usize,
        part: usize,
    ) -> Result<Self> {
        approved.check_inventory(source, reported)?;
        Self::checked(approved, slot, part)
    }

    /// Construct the receiver's goal without reparsing the entire file.
    /// This does not approve any reported plan or candidate proof.
    pub fn from_selection(
        selection: crate::guard_intent::plan::file::Selection<'a>,
        slot: usize,
        part: usize,
    ) -> Result<Self> {
        Self::checked(selection.plan(), slot, part)
    }

    fn checked(approved: &'a Plan, slot: usize, part: usize) -> Result<Self> {
        let ctx = &approved.context;
        if ctx.result_type != Primitive::Bool {
            return Err(Error::Unsupported);
        }
        let component = approved
            .ensures
            .get(slot)
            .and_then(|s| s.conjuncts.get(part))
            .ok_or(Error::Missing)?;
        // Bound the depth of both the formula and generated application chain.
        let cost = ctx.parameters.len()
            + ctx.result_equals.postfix.len()
            + component.formula.postfix.len()
            + ctx
                .requires
                .iter()
                .map(|f| 1 + f.postfix.len())
                .sum::<usize>();
        if cost > admission::MAX_DEPTH.saturating_sub(48) {
            return Err(Error::Limit);
        }
        let root = goal(ctx, &component.formula, None, &[])?;
        Ok(Self {
            context: ctx,
            component,
            statement: close(&ctx.parameters, root, Term::pi),
        })
    }

    pub fn statement(&self) -> &Term {
        &self.statement
    }
    pub fn component(&self) -> &Component {
        self.component
    }

    /// Candidate only. The kernel must still validate all constructor cases.
    pub fn produce(&self) -> Result<Judgment> {
        let ctx = self.context;
        let post = &self.component.formula;
        let mut symbols = List::new();
        let body = formula(&ctx.result_equals, |p| variable(&mut symbols, p, 0))?;
        let body_len = symbols.len();
        let mut reversed = List::new();
        let clause = formula(post, |mut p| {
            // At most one transport per distinct body equality. The body
            // and all premises keep their original binder order.
            if let Predicate::Equal(x, y) = p {
                let opposite = Predicate::Equal(y, x);
                let inputs = &symbols.as_slice()[..body_len];
                if !inputs.contains(&p) && inputs.contains(&opposite) {
                    if !reversed.contains(&p) {
                        reversed.push(p);
                    }
                    p = opposite;
                }
            }
            variable(&mut symbols, p, 1)
        })?;
        // One fresh Boolean for the entire antecedent. Abstract variables
        // are numbered inside-out, below the result binder in clause.
        let n = symbols.len() + 1;
        let domains: List<_> = (0..n).map(|_| boolean()).collect();
        let predicate = abstract_over(
            &domains,
            Term::Let {
                value: Box::new(body),
                body: Box::new(implies(Term::var(n), clause)),
            },
        );
        let mut term = Term::Let {
            value: Box::new(predicate),
            body: Box::new(proof::induction(
                &domains,
                &[2; MAX_ARGUMENTS][..n],
                &mut List::new(),
                &boolean(),
                0,
            )),
        };
        let depth = INPUTS + ctx.parameters.len();
        term = Term::app(term, requirements(ctx, depth)?);
        for &p in symbols.iter().rev() {
            term = Term::app(term, atom(depth, p));
        }
        for (i, &predicate) in reversed.iter().enumerate() {
            let Predicate::Equal(x, y) = predicate else {
                return Err(Error::Unsupported);
            };
            term = Term::j(
                Term::lam(
                    boolean(),
                    goal(ctx, post, Some(predicate), &reversed.as_slice()[i + 1..])?,
                ),
                term,
                binary(depth, SYMMETRY, INPUTS + y, INPUTS + x),
            );
        }
        Ok(Judgment {
            profile: admission::PROFILE.into(),
            statement: self.statement.clone(),
            certificate: Certificate {
                term: close(&ctx.parameters, term, Term::lam),
                claimed_type: self.statement.clone(),
                metadata: Default::default(),
            },
        })
    }
}

fn variable(symbols: &mut List<Predicate>, p: Predicate, offset: usize) -> Result<Term> {
    if let Some(i) = symbols.iter().position(|atom| *atom == p) {
        return Ok(Term::var(i + offset));
    }
    // Together with the independent antecedent this gives at most 64 leaves.
    if symbols.len() >= MAX_ARGUMENTS - 1 {
        return Err(Error::Limit);
    }
    let i = symbols.len();
    symbols.push(p);
    Ok(Term::var(i + offset))
}
