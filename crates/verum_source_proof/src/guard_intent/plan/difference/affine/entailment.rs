//! Whole-domain replay for direct, mathematical Int expressions.
//! The consumer derives every row. Each implication needs an input witness.
//! A nonnegative sum of the premises must imply each target. Failure of this
//! sufficient rule is inconclusive and cannot provide a counterexample.
use super::{
    Definition, Failure, IntOp, Linear, MAX_BYTES, Op, Selection, Serialize, budget, sha256,
};
use serde::Deserialize;
use serde_json::{Value, json};
use verum_common::List;
pub const PROFILE: &str = "verum-int-affine-entailment/1";

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Refusal(pub &'static str);
type Result<T> = std::result::Result<T, Refusal>;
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
    targets: List<Linear>,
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

fn goals<'a>(def: &Definition<'a>) -> Result<List<Goal<'a>>> {
    let common = &def.0;
    let n = common.variables.len();
    let mut shared = List::new();
    for row in &common.steps {
        rows(row.comparison, row.reduced.clone(), &mut shared)?;
    }
    let mut work = common.work;
    let mut result = List::new();
    for (slot, clause) in common.plan.ensures.iter().enumerate() {
        if clause.conjuncts.is_empty() {
            return Err(Refusal("empty_clause"));
        }
        for (component, leaf) in clause.conjuncts.iter().enumerate() {
            let mut rest = leaf.formula.postfix.as_slice();
            work = work.saturating_add(rest.len()).saturating_add(shared.len());
            budget(work, n)?;
            let mut premises = shared.clone();
            let implication = rest.last() == Some(&Op::Implies);
            if implication {
                rest = &rest[..rest.len() - 1];
            }
            let (op, form) = Linear::comparison(&mut rest, n, true)?;
            let mut targets = List::new();
            rows(op, form.substitute(&common.definition)?, &mut targets)?;
            if implication {
                let mut needed = 1;
                let mut conditions = List::new();
                while needed != 0 {
                    if rest.last() == Some(&Op::And) {
                        rest = &rest[..rest.len() - 1];
                        needed += 1;
                    } else {
                        conditions.push(Linear::comparison(&mut rest, n, true)?);
                        needed -= 1;
                    }
                }
                for (op, form) in conditions.into_iter().rev() {
                    rows(op, form.substitute(&common.definition)?, &mut premises)?;
                }
            }
            if !rest.is_empty() {
                return Err(Refusal("unsupported_expression"));
            }
            result.push(Goal {
                slot,
                component,
                id: leaf.id.as_str(),
                premises,
                targets,
            });
        }
    }
    if result.is_empty() {
        return Err(Refusal("empty_inventory"));
    }
    Ok(result)
}

fn render(def: &Definition<'_>, goals: &[Goal<'_>]) -> Result<Value> {
    let value = json!({
        "profile": PROFILE, "plan_sha256": def.plan_sha256(),
        "arithmetic": "mathematical_int", "machine_arithmetic": "not_checked",
        "parameters": def.0.plan.context.parameters, "definition": def.0.definition,
        "goals": goals
    });
    if serde_json::to_vec(&value)
        .map_err(|_| Refusal("encoding"))?
        .len()
        >= MAX_BYTES
    {
        return Err(Refusal("resource_exhausted"));
    }
    Ok(value)
}

pub fn statement(selection: Selection<'_>) -> Result<Value> {
    let def = Definition::from_affine_selection(selection)?;
    render(&def, goals(&def)?.as_slice())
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

/// Even after a counterexample all remaining records must check.
pub fn replay(selection: Selection<'_>, evidence: &[u8]) -> Result<Value> {
    let def = Definition::from_affine_selection(selection)?;
    let goals = goals(&def)?;
    let mut approved =
        serde_json::to_vec(&render(&def, goals.as_slice())?).map_err(|_| Refusal("encoding"))?;
    approved.push(b'\n');
    let pin = sha256(&approved);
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
        if records.iter().any(|r| r.get("proof").is_none()) {
            return Err(Refusal("malformed"));
        }
    }
    let packet: Packet = serde_json::from_slice(evidence).map_err(|_| Refusal("malformed"))?;
    if packet.statement_sha256.as_ref() != pin.as_str() {
        return Err(Refusal("statement_mismatch"));
    }
    if packet.records.len() != goals.len() {
        return Err(Refusal("coverage"));
    }
    let mut refuted = false;
    let mut records = List::new();
    for (goal, row) in goals.iter().zip(packet.records.iter()) {
        if goal.id != row.id.as_ref() {
            return Err(Refusal("selector_mismatch"));
        }
        if row.inputs.len() != def.0.variables.len() {
            return Err(Refusal("model_width"));
        }
        for p in &goal.premises {
            if p.evaluate(&row.inputs)? > 0 {
                return Err(Refusal("outside_premises"));
            }
        }
        let outcome = match &row.proof {
            Evidence::Weights(matrix) => {
                if matrix.len() != goal.targets.len() {
                    return Err(Refusal("target_count"));
                }
                for (target, weights) in goal.targets.iter().zip(matrix.iter()) {
                    proves(goal.premises.as_slice(), weights, target)?;
                }
                "proved"
            }
            Evidence::Counterexample(()) => {
                let mut violated = false;
                for target in &goal.targets {
                    violated |= target.evaluate(&row.inputs)? > 0;
                }
                if !violated {
                    return Err(Refusal("not_a_counterexample"));
                }
                refuted = true;
                "refuted"
            }
        };
        let value = def.0.definition.evaluate(&row.inputs)?;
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
