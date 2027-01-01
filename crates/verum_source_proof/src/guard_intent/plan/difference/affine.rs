//! A receiver-selected component of a direct mathematical-Int definition.
//! Under r = B(x), a comparison on D(x,r) = lhs - rhs is precisely the
//! same comparison on D(x,B(x)). Projecting away r is bijective on models:
//! every input tuple has exactly one extension. No input is fixed and no
//! sibling postcondition is assumed. The output model contains inputs only.
//!
//! Trace coefficients are in source parameter order followed by result.
//! Premise addresses use the original clause ID, byte span, and half-open
//! postfix range within that clause. A trace is never a proof. The signed
//! difference reader still checks every case of each selected query.
//! This establishes no claim about machine arithmetic or operator resolution.
use super::{
    Atom, IntOp, List, Manifest, Maybe, Op, Plan, Primitive, Request, Serialize, Sort, Term, Text,
    check_plan, comparison, complement, fixed_rows,
    symbolic::{Arm, Outcome, Selector},
    wire,
};
use crate::guard_intent::plan::file::Selection;
use crate::{SourceSpan, guard_intent::Error as SourceError, sha256};
use verum_common::Shared;
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    difference::Conclusion,
};

pub mod conditional;
pub mod entailment;

const TAG: &str = "verum-int-affine-elimination/1";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Source(SourceError),
    Unsupported,
    NotDifference,
    ArithmeticRange,
    ResourceExhausted,
    TraceMismatch,
    Missing,
    Trailing,
    Packet(wire::Error),
}

type Result<T> = std::result::Result<T, Failure>;

#[derive(Serialize, Clone, Copy)]
pub enum Query {
    Domain,
    Violation,
}

#[derive(Serialize, Clone)]
struct Linear {
    coefficients: List<i64>,
    constant: i64,
}

impl Linear {
    // Bound the operand stack by the checked postfix work budget. The last slot
    // is the result. Preserve subtraction order and reject nonlinear products.
    fn read(rest: &mut &[Op], n: usize, post: bool) -> Result<Self> {
        let all = *rest;
        let mut needed = 1;
        while needed != 0 {
            let (&op, tail) = rest.split_last().ok_or(Failure::Unsupported)?;
            *rest = tail;
            match op {
                Op::Integer(IntOp::Add | IntOp::Sub | IntOp::Mul) => needed += 1,
                Op::Integer(IntOp::Param(i)) if i < n => needed -= 1,
                Op::Integer(IntOp::Constant(_)) => needed -= 1,
                Op::Result if post => needed -= 1,
                _ => return Err(Failure::Unsupported),
            }
        }
        let expression = &all[rest.len()..];
        budget(expression.len(), n)?;
        let mut stack = List::<Self>::new();
        for &op in expression {
            match op {
                Op::Integer(binary @ (IntOp::Add | IntOp::Sub | IntOp::Mul)) => {
                    let rhs = stack.pop().ok_or(Failure::Unsupported)?;
                    let mut lhs = stack.pop().ok_or(Failure::Unsupported)?;
                    if binary == IntOp::Mul {
                        if rhs.coefficients.iter().all(|&x| x == 0) {
                            lhs.scale(rhs.constant)?;
                        } else if lhs.coefficients.iter().all(|&x| x == 0) {
                            let factor = lhs.constant;
                            lhs = rhs;
                            lhs.scale(factor)?;
                        } else {
                            return Err(Failure::Unsupported);
                        }
                    } else {
                        lhs.add_scaled(if binary == IntOp::Add { 1 } else { -1 }, &rhs)?;
                    }
                    stack.push(lhs);
                }
                _ => {
                    let mut coefficients = List::new();
                    coefficients.resize(n + 1, 0);
                    let mut constant = 0;
                    match op {
                        Op::Integer(IntOp::Param(i)) => coefficients[i] = 1,
                        Op::Integer(IntOp::Constant(c)) => constant = c,
                        Op::Result => coefficients[n] = 1,
                        _ => return Err(Failure::Unsupported),
                    }
                    stack.push(Self {
                        coefficients,
                        constant,
                    });
                }
            }
        }
        stack.pop().ok_or(Failure::Unsupported)
    }

    fn scale(&mut self, factor: i64) -> Result<()> {
        for x in self
            .coefficients
            .iter_mut()
            .chain(std::iter::once(&mut self.constant))
        {
            *x = x.checked_mul(factor).ok_or(Failure::ArithmeticRange)?;
        }
        Ok(())
    }

    fn add_scaled(&mut self, scale: i64, other: &Self) -> Result<()> {
        let add = |a: i64, b: i64| {
            scale
                .checked_mul(b)
                .and_then(|v| a.checked_add(v))
                .ok_or(Failure::ArithmeticRange)
        };
        self.constant = add(self.constant, other.constant)?;
        for (a, &b) in self.coefficients.iter_mut().zip(&other.coefficients) {
            *a = add(*a, b)?;
        }
        Ok(())
    }

    fn comparison(rest: &mut &[Op], n: usize, post: bool) -> Result<(IntOp, Self)> {
        let Some((&Op::Integer(op), tail)) = (*rest).split_last() else {
            return Err(Failure::Unsupported);
        };
        // Validate the operator before testing representability of any arm.
        comparison(op, Term::Int(0), Term::Int(0)).map_err(Failure::Source)?;
        *rest = tail;
        let rhs = Self::read(rest, n, post)?;
        let mut difference = Self::read(rest, n, post)?;
        difference.add_scaled(-1, &rhs)?;
        Ok((op, difference))
    }

    fn substitute(&self, body: &Self) -> Result<Self> {
        let mut reduced = self.clone();
        let last = reduced
            .coefficients
            .as_mut_slice()
            .last_mut()
            .ok_or(Failure::Missing)?;
        let scale = std::mem::take(last);
        reduced.add_scaled(scale, body)?;
        Ok(reduced)
    }

    fn evaluate(&self, inputs: &[i64]) -> Result<i128> {
        if inputs.len().checked_add(1) != Some(self.coefficients.len())
            || self.coefficients.as_slice().last() != Some(&0)
        {
            return Err(Failure::Missing);
        }
        let mut result = i128::from(self.constant);
        for (&x, &k) in inputs.iter().zip(&self.coefficients) {
            let term = i128::from(k)
                .checked_mul(i128::from(x))
                .ok_or(Failure::ArithmeticRange)?;
            result = result.checked_add(term).ok_or(Failure::ArithmeticRange)?;
        }
        Ok(result)
    }

    fn atom(&self, op: IntOp) -> Result<Atom> {
        let mut positive = None;
        let mut negative = None;
        for (i, &c) in self.coefficients.iter().enumerate() {
            let key = u16::try_from(i).map_err(|_| Failure::ResourceExhausted)?;
            match c {
                0 => (),
                1 if positive.is_none() => positive = Some(key),
                -1 if negative.is_none() => negative = Some(key),
                _ => return Err(Failure::NotDifference),
            }
        }
        let bound = self
            .constant
            .checked_neg()
            .ok_or(Failure::ArithmeticRange)?;
        let lhs = positive.map_or(Term::Int(0), Term::Var);
        let rhs = match negative {
            None => Term::Int(bound),
            Some(i) if bound == 0 => Term::Var(i),
            Some(i) => Term::Shift(i, bound),
        };
        comparison(op, lhs, rhs).map_err(Failure::Source)
    }
}

#[derive(Serialize)]
struct Reduction<'a> {
    span: &'a SourceSpan,
    postfix: std::ops::Range<usize>,
    comparison: IntOp,
    difference: Linear,
    reduced: Linear,
    atom: Atom,
}

fn relation<'a>(
    rest: &mut &[Op],
    span: &'a SourceSpan,
    n: usize,
    body: Maybe<&Linear>,
) -> Result<Reduction<'a>> {
    let end = rest.len();
    let (op, difference) = Linear::comparison(rest, n, body.is_some())?;
    let reduced = match body {
        Some(definition) => difference.substitute(definition)?,
        None => difference.clone(),
    };
    let atom = reduced.atom(op)?;
    Ok(Reduction {
        span,
        postfix: rest.len()..end,
        comparison: op,
        difference,
        reduced,
        atom: if body.is_some() {
            complement(atom)
        } else {
            atom
        },
    })
}

/// Checked, reusable context of a single direct integer declaration.
/// The sender cannot construct this from a serialized, editable plan.
pub struct Definition<'a>(Shared<Common<'a>>);

struct Common<'a> {
    plan: &'a Plan,
    plan_pin: Text,
    variables: List<(&'a str, Sort)>,
    definition: Linear,
    rows: List<(Text, Atom)>,
    steps: List<Reduction<'a>>,
    work: usize,
    prefix: Manifest,
}

pub struct Elimination<'a> {
    common: Shared<Common<'a>>,
    denial: (Text, Atom),
    prefix: Manifest,
    trace: List<u8>,
}

/// All components must be admissible before an evidence stream is read.
/// The immutable selection fixes their physical order and identities.
pub struct BoundComponent<'a> {
    pub selector: Selector<'a>,
    pub check: Elimination<'a>,
}

pub struct ProjectionError<'a> {
    pub selector: Maybe<Selector<'a>>,
    pub cause: Failure,
}

fn budget(work: usize, n: usize) -> Result<()> {
    if work.saturating_mul(n + 1).saturating_mul(2) > MAX_NODES {
        return Err(Failure::ResourceExhausted);
    }
    Ok(())
}

// Both version-one elimination profiles admit only additive syntax.
// Check before normalization can erase a subtraction or product.
fn require_additive(plan: &Plan) -> Result<()> {
    let ctx = &plan.context;
    let posts = plan.ensures.iter().flat_map(|s| s.conjuncts.iter().map(|c| &c.formula));
    let mut formulas = ctx.requires.iter().chain([&ctx.result_equals]).chain(posts);
    if formulas.any(|f| f.postfix.iter().any(|op| matches!(op, Op::Integer(IntOp::Sub | IntOp::Mul)))) {
        return Err(Failure::Unsupported);
    }
    Ok(())
}

impl<'a> Definition<'a> {
    pub fn from_selection(selection: Selection<'a>) -> Result<Self> {
        require_additive(selection.plan())?;
        Self::from_affine_selection(selection)
    }

    fn from_affine_selection(selection: Selection<'a>) -> Result<Self> {
        let plan = selection.plan();
        let index = super::integer_domain(plan).map_err(Failure::Source)?;
        Self::checked(plan, index)
    }

    fn checked(approved: &'a Plan, index: u16) -> Result<Self> {
        let n = usize::from(index);
        let ctx = &approved.context;
        if n == 0 || ctx.parameters.iter().any(|(_, ty)| *ty != Primitive::Int) {
            return Err(Failure::Unsupported);
        }
        let definition = &ctx.result_equals;
        let work =
            ctx.requires.iter().map(|f| f.postfix.len()).sum::<usize>() + definition.postfix.len();
        budget(work, n)?;
        let mut rest = definition.postfix.as_slice();
        let body = Linear::read(&mut rest, n, false)?;
        if !rest.is_empty() {
            return Err(Failure::Unsupported);
        }
        let mut rows = List::new();
        let mut steps = List::new();
        for (i, f) in ctx.requires.iter().enumerate() {
            let id = approved
                .input_domain
                .premise_ids
                .get(i)
                .ok_or(Failure::Missing)?;
            let mut rest = f.postfix.as_slice();
            let mut needed = 1;
            let mut group = List::new();
            while needed != 0 {
                if let Some((&Op::And, tail)) = rest.split_last() {
                    needed += 1;
                    rest = tail;
                } else {
                    group.push(relation(&mut rest, &f.span, n, None)?);
                    needed -= 1;
                }
            }
            if !rest.is_empty() {
                return Err(Failure::Unsupported);
            }
            group.reverse();
            for (j, reduction) in group.into_iter().enumerate() {
                rows.push((Text::from(format!("requires:{id}:{j}")), reduction.atom));
                steps.push(reduction);
            }
        }
        let mut encoded = serde_json::to_vec(approved).map_err(|_| Failure::Unsupported)?;
        encoded.push(b'\n');
        let variables = ctx
            .parameters
            .iter()
            .map(|(name, _)| (name.as_str(), Sort::Int))
            .collect();
        Ok(Self(Shared::new(Common {
            plan: approved,
            plan_pin: sha256(&encoded).into(),
            variables,
            definition: body,
            rows,
            steps,
            work,
            prefix: Manifest::start(approved, TAG).map_err(Failure::Source)?,
        })))
    }

    /// SHA-256 of the direct Int plan including its final LF.
    pub fn plan_sha256(&self) -> &str {
        self.0.plan_pin.as_str()
    }

    /// Bind the same exhaustive sequence for both inventory and replay.
    /// Bound the sum as well as each trace. A large shared premise appears
    /// in the input stream once per component.
    pub fn complete(&self) -> std::result::Result<List<BoundComponent<'a>>, ProjectionError<'a>> {
        let incomplete = || ProjectionError {
            selector: None,
            cause: Failure::Missing,
        };
        let mut budget = MAX_BYTES;
        let mut targets = List::new();
        for (slot, clause) in self.0.plan.ensures.iter().enumerate() {
            if clause.conjuncts.is_empty() {
                return Err(incomplete());
            }
            for (component, leaf) in clause.conjuncts.iter().enumerate() {
                let selector = Selector {
                    slot,
                    component,
                    id: leaf.id.as_str(),
                };
                let at = |cause| ProjectionError {
                    selector: Some(selector),
                    cause,
                };
                let check = self.projection(slot, component).map_err(at)?;
                budget = budget
                    .checked_sub(check.trace().len() + 1)
                    .ok_or_else(|| at(Failure::ResourceExhausted))?;
                targets.push(BoundComponent { selector, check });
            }
        }
        if targets.is_empty() {
            return Err(incomplete());
        }
        Ok(targets)
    }

    pub fn projection(&self, slot: usize, component: usize) -> Result<Elimination<'a>> {
        let shared = &self.0;
        let approved = shared.plan;
        let ctx = &approved.context;
        let clause = approved.ensures.get(slot).ok_or(Failure::Missing)?;
        let leaf = clause.conjuncts.get(component).ok_or(Failure::Missing)?;
        let selector = Selector {
            slot,
            component,
            id: leaf.id.as_str(),
        };
        let n = shared.variables.len();
        budget(shared.work.saturating_add(leaf.formula.postfix.len()), n)?;
        let mut rest = leaf.formula.postfix.as_slice();
        let denied = relation(&mut rest, &leaf.formula.span, n, Some(&shared.definition))?;
        if !rest.is_empty() {
            return Err(Failure::Unsupported);
        }
        let denial = (Text::from(format!("deny:{}:0", selector.id)), denied.atom);
        let labels: List<_> = shared
            .rows
            .iter()
            .map(|(label, _)| label)
            .chain(std::iter::once(&denial.0))
            .collect();
        let steps: List<_> = shared
            .steps
            .iter()
            .chain(std::iter::once(&denied))
            .collect();
        let record = serde_json::json!({
            "projection":TAG, "plan_sha256":shared.plan_pin, "source":ctx.owner,
            "domain":approved.input_domain, "parameters":ctx.parameters,
            "definition":{"span":ctx.result_equals.span,"form":shared.definition}, "selector":selector,
            "ensures_id":clause.id, "labels":labels, "steps":steps
        });
        let bytes = serde_json::to_vec(&record).map_err(|_| Failure::Unsupported)?;
        if bytes.len() > MAX_BYTES {
            return Err(Failure::ResourceExhausted);
        }
        let mut prefix = shared.prefix.clone();
        prefix.element(sha256(&bytes)).map_err(Failure::Source)?;
        Ok(Elimination {
            common: shared.clone(),
            denial,
            prefix,
            trace: bytes.into(),
        })
    }
}

impl<'a> Elimination<'a> {
    pub fn prepare(
        source: &str,
        approved: &'a Plan,
        reported: &Plan,
        slot: usize,
        component: usize,
    ) -> Result<Self> {
        let index = check_plan(source, approved, reported).map_err(Failure::Source)?;
        require_additive(approved)?;
        Definition::checked(approved, index)?.projection(slot, component)
    }

    /// Compare canonical bytes, never trust a sender-selected normal form.
    pub fn trace(&self) -> &[u8] {
        self.trace.as_slice()
    }

    /// Evaluate the eliminated coordinate only. Admission of a witness
    /// still requires full packet replay under this same receiver binding.
    pub fn result_at(&self, inputs: &[i64]) -> Result<i128> {
        self.common.definition.evaluate(inputs)
    }

    pub fn with_request<T>(
        &self,
        query: Query,
        consume: impl FnOnce(Request<'_>) -> T,
    ) -> Result<T> {
        let mut rows: List<_> = fixed_rows(self.common.rows.as_slice()).collect();
        if matches!(query, Query::Violation) {
            rows.extend(fixed_rows(std::slice::from_ref(&self.denial)));
        }
        Ok(consume(Request {
            source_manifest_sha256: self.prefix.finish(query).map_err(Failure::Source)?,
            variables: self.common.variables.as_slice(),
            rows: rows.as_slice(),
        }))
    }

    /// Domain has only source premises. Violation additionally denies the
    /// selected comparison after substitution. No receipt asserts coverage
    /// of other components or execution of the source.
    pub fn replay(&self, trace: &[u8], domain: &[u8], violation: Maybe<&[u8]>) -> Result<Outcome> {
        if trace
            .len()
            .saturating_add(domain.len())
            .saturating_add(violation.map_or(0, <[u8]>::len))
            > MAX_BYTES
        {
            return Err(Failure::ResourceExhausted);
        }
        if trace != self.trace() {
            return Err(Failure::TraceMismatch);
        }
        let check = |q, data: &[u8]| {
            self.with_request(q, |req| wire::replay(req, data))?
                .map_err(Failure::Packet)
        };
        match (check(Query::Domain, domain)?, violation) {
            (Conclusion::Unsat, None) => Ok(Outcome::EmptyDomain),
            (Conclusion::Unsat, Some(_)) => Err(Failure::Trailing),
            (Conclusion::Sat, None) => Err(Failure::Missing),
            (Conclusion::Sat, Some(packet)) => Ok(match check(Query::Violation, packet)? {
                Conclusion::Unsat => Outcome::NoViolationInDomain,
                Conclusion::Sat => Outcome::Counterexample(Arm::Direct),
            }),
        }
    }
}
