//! Whole-domain replay for mathematical Int expressions. The direct and
//! conditional profiles have separate entry points and evidence formats.
//! The consumer derives every row. Each implication needs an input witness.
//! A nonnegative sum of the premises must imply each target. Failure of this
//! sufficient rule is inconclusive and cannot provide a counterexample.
use super::super::integer_domain;
use super::{
    Failure, IntOp, Linear, MAX_BYTES, Op, Plan, Primitive, Selection, Serialize, budget, sha256,
};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use verum_common::{List, Maybe, Text};

pub mod branches;

pub const PROFILE: &str = "verum-int-affine-entailment/1";

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Refusal(pub &'static str);
type Result<T> = std::result::Result<T, Refusal>;

/// Only the typed replay loop can attribute an error to a checked selector.
/// Do not infer positions from the refusal code or the input packet.
pub(crate) enum ReplayError {
    Packet(Refusal),
    Record(usize, Refusal),
}

impl From<Refusal> for ReplayError {
    fn from(cause: Refusal) -> Self {
        Self::Packet(cause)
    }
}

impl ReplayError {
    fn cause(self) -> Refusal {
        match self {
            Self::Packet(cause) | Self::Record(_, cause) => cause,
        }
    }
}

pub(crate) type Checked = std::result::Result<Value, ReplayError>;

impl From<Failure> for Refusal {
    fn from(e: Failure) -> Self {
        match e {
            Failure::ArithmeticRange => Self("arithmetic_range"),
            Failure::ResourceExhausted => Self("resource_exhausted"),
            _ => Self("unsupported"),
        }
    }
}

#[derive(Serialize)]
struct Goal<'a> {
    slot: usize,
    component: usize,
    id: &'a str,
    premises: List<Linear>,
    #[serde(skip_serializing_if = "List::is_empty")]
    targets: List<Linear>,
    #[serde(skip_serializing_if = "List::is_empty")]
    alternatives: List<List<Linear>>,
}

#[derive(Clone, Copy)]
enum Consequent {
    Comparison,
    ComparisonChain,
}

// Each row denotes a*x + constant <= 0. Strict comparisons are discrete.
fn rows(op: IntOp, mut form: Linear, dst: &mut List<Linear>) -> Result<()> {
    match op {
        IntOp::Eq => {
            dst.push(form.clone());
            form.scale(-1)?;
        }
        IntOp::Gt | IntOp::Ge => form.scale(-1)?,
        IntOp::Le | IntOp::Lt => {}
        _ => return Err(Refusal("unsupported_comparison")),
    }
    if matches!(op, IntOp::Gt | IntOp::Lt) {
        form.constant = form
            .constant
            .checked_add(1)
            .ok_or(Refusal("arithmetic_range"))?;
    }
    dst.push(form);
    Ok(())
}

// Consume one postfix comparison or homogeneous chain. The stack reads
// right-to-left. Restore source order here, before Eq expands to two rows.
// A single comparison does not require a temporary collection.
fn comparisons(
    rest: &mut &[Op],
    n: usize,
    body: Maybe<&Linear>,
    join: Maybe<Op>,
    mut emit: impl FnMut(IntOp, Linear) -> Result<()>,
) -> Result<()> {
    let mut needed = 1;
    let mut conditions = List::new();
    while needed != 0 {
        if join.is_some() && rest.last().copied() == join {
            let source = *rest;
            *rest = &source[..source.len() - 1];
            needed += 1;
            continue;
        }
        let (op, form) = Linear::comparison(rest, n, body.is_some())?;
        let reduced = match body {
            Some(body) => form.substitute(body)?,
            None => form,
        };
        if conditions.is_empty() && needed == 1 {
            return emit(op, reduced);
        }
        conditions.push((op, reduced));
        needed -= 1;
    }
    for (op, form) in conditions.into_iter().rev() {
        emit(op, form)?;
    }
    Ok(())
}

// A local hypothesis may itself mention result, so it must be specialized
// to the very same body as the target.
fn conjunction(
    mut rest: &[Op],
    n: usize,
    body: Maybe<&Linear>,
    premises: &mut List<Linear>,
) -> Result<()> {
    comparisons(&mut rest, n, body, Some(Op::And), |op, form| {
        rows(op, form, premises)
    })?;
    if !rest.is_empty() {
        return Err(Refusal("unsupported_expression"));
    }
    Ok(())
}

// Both entailment profiles consume affine rows directly. A precondition
// with more than two nonzero coefficients is not a difference-logic atom.
fn lower<T>(
    plan: &Plan,
    invalid_domain: Refusal,
    read_body: impl FnOnce(&[Op], usize) -> Result<T>,
) -> Result<(T, List<Linear>, usize)> {
    let n = usize::from(integer_domain(plan).map_err(|_| invalid_domain)?);
    let ctx = &plan.context;
    if n == 0 || ctx.parameters.iter().any(|(_, ty)| *ty != Primitive::Int) {
        return Err(invalid_domain);
    }
    let mut work = ctx.result_equals.postfix.len();
    for clause in &ctx.requires {
        work = work.saturating_add(clause.postfix.len());
    }
    budget(work, n)?;
    let body = read_body(ctx.result_equals.postfix.as_slice(), n)?;
    let mut domain = List::new();
    for clause in &ctx.requires {
        conjunction(clause.postfix.as_slice(), n, None, &mut domain)?;
    }
    Ok((body, domain, work))
}

struct Direct<'a> {
    plan: &'a Plan,
    definition: Linear,
    goals: List<Goal<'a>>,
}

impl<'a> Direct<'a> {
    fn prepare(selection: Selection<'a>) -> Result<Self> {
        let plan = selection.plan();
        let (definition, domain, mut work) = lower(plan, Refusal("unsupported"), |mut rest, n| {
            let body = Linear::read(&mut rest, n, false)?;
            if !rest.is_empty() {
                return Err(Refusal("unsupported"));
            }
            Ok(body)
        })?;
        let goals = specialize(
            plan,
            &definition,
            &domain,
            &mut work,
            Consequent::Comparison,
        )?;
        Ok(Self {
            plan,
            definition,
            goals,
        })
    }

    fn render(&self) -> Result<Value> {
        bounded(json!({
            "profile": PROFILE, "plan_sha256": line_pin(self.plan)?,
            "arithmetic": "mathematical_int", "machine_arithmetic": "not_checked",
            "parameters": self.plan.context.parameters, "definition": self.definition,
            "goals": self.goals
        }))
    }
}

fn specialize<'a>(
    plan: &'a Plan,
    body: &Linear,
    shared: &List<Linear>,
    work: &mut usize,
    shape: Consequent,
) -> Result<List<Goal<'a>>> {
    let n = plan.context.parameters.len();
    let mut result = List::new();
    for (slot, clause) in plan.ensures.iter().enumerate() {
        if clause.conjuncts.is_empty() {
            return Err(Refusal("empty_clause"));
        }
        for (component, leaf) in clause.conjuncts.iter().enumerate() {
            let mut rest = leaf.formula.postfix.as_slice();
            *work = work.saturating_add(rest.len()).saturating_add(shared.len());
            budget(*work, n)?;
            let mut premises = shared.clone();
            let implication = rest.last() == Some(&Op::Implies);
            if implication {
                rest = &rest[..rest.len() - 1];
            }
            let mut targets = List::new();
            let mut alternatives = List::new();
            let join = match (shape, rest.last().copied()) {
                (Consequent::ComparisonChain, op @ Some(Op::And | Op::Or)) => op,
                _ => None,
            };
            comparisons(&mut rest, n, Some(body), join, |op, form| {
                if join == Some(Op::Or) {
                    // The two inequalities of one equality must stay together.
                    let mut group = List::new();
                    rows(op, form, &mut group)?;
                    alternatives.push(group);
                    Ok(())
                } else {
                    rows(op, form, &mut targets)
                }
            })?;
            if implication {
                conjunction(rest, n, Some(body), &mut premises)?;
            } else if !rest.is_empty() {
                return Err(Refusal("unsupported_expression"));
            }
            result.push(Goal {
                slot,
                component,
                id: leaf.id.as_str(),
                premises,
                targets,
                alternatives,
            });
        }
    }
    if result.is_empty() {
        return Err(Refusal("empty_inventory"));
    }
    Ok(result)
}

fn bounded(value: Value) -> Result<Value> {
    if serde_json::to_vec(&value)
        .map_err(|_| Refusal("encoding"))?
        .len()
        >= MAX_BYTES
    {
        return Err(Refusal("resource_exhausted"));
    }
    Ok(value)
}

fn line_pin(value: &impl Serialize) -> Result<Text> {
    let mut bytes = serde_json::to_vec(value).map_err(|_| Refusal("encoding"))?;
    bytes.push(b'\n');
    Ok(sha256(&bytes).into())
}

pub fn statement(selection: Selection<'_>) -> Result<Value> {
    Direct::prepare(selection)?.render()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    statement_sha256: Box<str>,
    records: Box<[Record]>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    id: Box<str>,
    inputs: Box<[i64]>,
    proof: Evidence,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Evidence {
    Weights(Box<[Box<[u64]>]>),
    Counterexample(()),
}

fn proves(premises: &[Linear], weights: &[u64], target: &Linear) -> Result<()> {
    if weights.len() != premises.len() {
        return Err(Refusal("weight_count"));
    }
    let mut sum = target.clone();
    sum.scale(0)?;
    for (row, &weight) in premises.iter().zip(weights) {
        if weight != 0 {
            sum.add_scaled(
                i64::try_from(weight).map_err(|_| Refusal("arithmetic_range"))?,
                row,
            )?;
        }
    }
    // With equal variable coefficients a larger constant gives a stronger bound.
    if sum.coefficients != target.coefficients || sum.constant < target.constant {
        return Err(Refusal("invalid_combination"));
    }
    Ok(())
}

fn decode<T: DeserializeOwned>(evidence: &[u8], proof_shape: impl Fn(&Value) -> bool) -> Result<T> {
    if evidence.len() > MAX_BYTES {
        return Err(Refusal("resource_exhausted"));
    }
    // Serde's struct visitor also accepts positional arrays. Require named
    // records and an explicit proof field, even for a counterexample. Keep
    // the typed pass on the original bytes so duplicate keys are rejected.
    {
        let shape: Value = serde_json::from_slice(evidence).map_err(|_| Refusal("malformed"))?;
        let records = shape
            .get("records")
            .and_then(Value::as_array)
            .ok_or(Refusal("malformed"))?;
        if records
            .iter()
            .any(|r| !r.get("proof").is_some_and(&proof_shape))
        {
            return Err(Refusal("malformed"));
        }
    }
    serde_json::from_slice(evidence).map_err(|_| Refusal("malformed"))
}

fn witness(n: usize, premises: &[Linear], inputs: &[i64]) -> Result<()> {
    if inputs.len() != n {
        return Err(Refusal("model_width"));
    }
    for p in premises {
        if p.evaluate(inputs)? > 0 {
            return Err(Refusal("outside_premises"));
        }
    }
    Ok(())
}

fn cover(premises: &[Linear], targets: &[Linear], matrix: &[Box<[u64]>]) -> Result<()> {
    if targets.is_empty() || matrix.len() != targets.len() {
        return Err(Refusal("target_count"));
    }
    for (target, weights) in targets.iter().zip(matrix) {
        proves(premises, weights, target)?;
    }
    Ok(())
}

fn violated(targets: &[Linear], inputs: &[i64]) -> Result<bool> {
    let mut failed = false;
    for target in targets {
        failed |= target.evaluate(inputs)? > 0;
    }
    Ok(failed)
}

fn active(
    goal: &Goal<'_>,
    n: usize,
    inputs: &[i64],
    proof: Maybe<&[Box<[u64]>]>,
) -> Result<&'static str> {
    witness(n, goal.premises.as_slice(), inputs)?;
    if let Some(matrix) = proof {
        if !goal.alternatives.is_empty() {
            return Err(Refusal("missing_alternative"));
        }
        cover(goal.premises.as_slice(), goal.targets.as_slice(), matrix)?;
        return Ok("proved");
    }
    if goal.alternatives.is_empty() {
        if !violated(goal.targets.as_slice(), inputs)? {
            return Err(Refusal("not_a_counterexample"));
        }
    } else {
        // One assignment must falsify every disjunct.
        for group in &goal.alternatives {
            if !violated(group.as_slice(), inputs)? {
                return Err(Refusal("not_a_counterexample"));
            }
        }
    }
    Ok("refuted")
}

/// Even after a counterexample all remaining records must check.
pub fn replay(selection: Selection<'_>, evidence: &[u8]) -> Result<Value> {
    replay_indexed(selection, evidence).map_err(ReplayError::cause)
}

pub(crate) fn replay_indexed(selection: Selection<'_>, evidence: &[u8]) -> Checked {
    let review = Direct::prepare(selection)?;
    let pin = line_pin(&review.render()?)?;
    let packet: Packet = decode(evidence, |proof| proof.is_null() || proof.is_array())?;
    if packet.statement_sha256.as_ref() != pin.as_str() {
        return Err(Refusal("statement_mismatch").into());
    }
    if packet.records.len() != review.goals.len() {
        return Err(Refusal("coverage").into());
    }
    let mut refuted = false;
    let mut records = List::new();
    for (index, (goal, row)) in review.goals.iter().zip(packet.records.iter()).enumerate() {
        if goal.id != row.id.as_ref() {
            return Err(Refusal("selector_mismatch").into());
        }
        let here = |cause| ReplayError::Record(index, cause);
        let proof = match &row.proof {
            Evidence::Weights(matrix) => Some(matrix.as_ref()),
            Evidence::Counterexample(()) => None,
        };
        let outcome = active(
            goal,
            review.plan.context.parameters.len(),
            &row.inputs,
            proof,
        )
        .map_err(here)?;
        refuted |= outcome == "refuted";
        let value = review
            .definition
            .evaluate(&row.inputs)
            .map_err(|e| here(e.into()))?;
        records.push(
            json!({"slot":goal.slot, "component":goal.component, "id":goal.id,
            "outcome":outcome, "inputs":row.inputs, "result_decimal":value.to_string()}),
        );
    }
    Ok(
        json!({"profile": PROFILE, "statement_sha256":pin, "evidence_sha256":sha256(evidence),
        "arithmetic":"mathematical_int", "machine_arithmetic":"not_checked",
        "outcome": if refuted { "refuted" } else { "proved" }, "records":records}),
    )
}
