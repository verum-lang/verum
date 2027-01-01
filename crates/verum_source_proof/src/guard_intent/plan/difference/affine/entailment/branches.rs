//! Two exhaustive arms of one affine integer comparison. Each component has
//! a separate proof on each arm. Inactivity needs a checked contradiction,
//! and at least one arm must exhibit an input for that component.
//! A conjunction in the consequent needs every row. A flat disjunction
//! needs one complete comparison on the whole arm, or a single model
//! refuting all of them. No disjunctive premises or expansion to DNF.
use super::{
    Checked, Consequent, Goal, IntOp, Linear, List, Op, Plan, Refusal, ReplayError, Result,
    Selection, active, bounded, cover, decode, line_pin, lower, proves, rows, sha256, specialize,
    witness,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

pub const PROFILE: &str = "verum-int-affine-entailment-if/1";

#[derive(Serialize)]
struct Arm {
    name: &'static str,
    guard: Linear,
    definition: Linear,
}

#[derive(Serialize)]
struct Obligation<'a> {
    arm: &'static str,
    #[serde(flatten)]
    goal: Goal<'a>,
}

struct Review<'a> {
    plan: &'a Plan,
    domain: List<Linear>,
    arms: [Arm; 2],
    goals: List<Obligation<'a>>,
}

fn arms(mut rest: &[Op], n: usize) -> Result<[Arm; 2]> {
    let Some((&Op::Integer(IntOp::Select), prefix)) = rest.split_last() else {
        return Err(Refusal("unsupported_body"));
    };
    rest = prefix;
    let no = Linear::read(&mut rest, n, false)?;
    let yes = Linear::read(&mut rest, n, false)?;
    let (op, difference) = Linear::comparison(&mut rest, n, false)?;
    if !rest.is_empty() || !matches!(op, IntOp::Le | IntOp::Lt | IntOp::Ge | IntOp::Gt) {
        return Err(Refusal("unsupported_guard"));
    }
    let mut normalized = List::new();
    rows(op, difference, &mut normalized)?;
    let positive = normalized.pop().ok_or(Refusal("unsupported_guard"))?;
    // For integers exactly one of g <= 0 and 1 - g <= 0 holds.
    let mut negative = positive.clone();
    negative.scale(-1)?;
    negative.constant = negative
        .constant
        .checked_add(1)
        .ok_or(Refusal("arithmetic_range"))?;
    Ok([
        Arm {
            name: "then",
            guard: positive,
            definition: yes,
        },
        Arm {
            name: "else",
            guard: negative,
            definition: no,
        },
    ])
}

impl<'a> Review<'a> {
    fn prepare(selection: Selection<'a>) -> Result<Self> {
        let plan = selection.plan();
        let (arms, domain, mut work) = lower(plan, Refusal("unsupported_domain"), arms)?;
        let mut branch = |arm: &Arm| {
            let mut premises = domain.clone();
            premises.push(arm.guard.clone());
            specialize(
                plan,
                &arm.definition,
                &premises,
                &mut work,
                Consequent::ComparisonChain,
            )
        };
        let yes = branch(&arms[0])?;
        let no = branch(&arms[1])?;
        if yes.len() != no.len() {
            return Err(Refusal("coverage"));
        }
        let mut goals = List::new();
        for (left, right) in yes.into_iter().zip(no) {
            goals.push(Obligation {
                arm: arms[0].name,
                goal: left,
            });
            goals.push(Obligation {
                arm: arms[1].name,
                goal: right,
            });
        }
        Ok(Self {
            plan,
            domain,
            arms,
            goals,
        })
    }

    fn render(&self) -> Result<Value> {
        bounded(json!({
            "profile": PROFILE, "plan_sha256": line_pin(self.plan)?,
            "arithmetic":"mathematical_int", "machine_arithmetic":"not_checked",
            "parameters":self.plan.context.parameters, "domain":self.domain,
            "arms":self.arms, "goals":self.goals
        }))
    }
}

pub fn statement(selection: Selection<'_>) -> Result<Value> {
    Review::prepare(selection)?.render()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    statement_sha256: Box<str>,
    domain_inputs: Box<[i64]>,
    records: Box<[Record]>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    id: Box<str>,
    arm: Box<str>,
    proof: Proof,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Proof {
    Prove {
        inputs: Box<[i64]>,
        weights: Box<[Box<[u64]>]>,
    },
    Choose {
        inputs: Box<[i64]>,
        alternative: usize,
        weights: Box<[Box<[u64]>]>,
    },
    Refute {
        inputs: Box<[i64]>,
    },
    Unreachable {
        weights: Box<[u64]>,
    },
}

/// No asserted reachability flags. Derive the whole partition and all targets
/// before reading a single record. A refutation never excuses missing siblings.
pub fn replay(selection: Selection<'_>, evidence: &[u8]) -> Result<Value> {
    replay_indexed(selection, evidence).map_err(ReplayError::cause)
}

pub(crate) fn replay_indexed(selection: Selection<'_>, evidence: &[u8]) -> Checked {
    let review = Review::prepare(selection)?;
    let pin = line_pin(&review.render()?)?;
    let packet: Packet = decode(evidence, Value::is_object)?;
    if packet.statement_sha256.as_ref() != pin.as_str() {
        return Err(Refusal("statement_mismatch").into());
    }
    if packet.records.len() != review.goals.len() {
        return Err(Refusal("coverage").into());
    }
    let n = review.plan.context.parameters.len();
    witness(n, review.domain.as_slice(), &packet.domain_inputs)?;

    // A nonnegative combination deriving 1 <= 0 rules out this arm's
    // premises. It says nothing about any other component or branch.
    let mut impossible = review.arms[0].guard.clone();
    impossible.scale(0).map_err(Refusal::from)?;
    impossible.constant = 1;
    let mut records = List::new();
    let mut refuted = false;
    let mut inhabited = false;
    for (index, (item, row)) in review.goals.iter().zip(packet.records.iter()).enumerate() {
        let goal = &item.goal;
        let arm = &review.arms[index % 2];
        if goal.id != row.id.as_ref() || item.arm != row.arm.as_ref() {
            return Err(Refusal("selector_mismatch").into());
        }
        let here = |cause| ReplayError::Record(index, cause);
        let mut record = json!({
            "id":goal.id, "slot":goal.slot, "component":goal.component, "arm":item.arm
        });
        let activation = match &row.proof {
            Proof::Prove { inputs, weights } => Some((
                inputs,
                active(goal, n, inputs, Some(weights)).map_err(here)?,
            )),
            Proof::Refute { inputs } => {
                Some((inputs, active(goal, n, inputs, None).map_err(here)?))
            }
            Proof::Choose {
                inputs,
                alternative,
                weights,
            } => {
                let targets = goal
                    .alternatives
                    .get(*alternative)
                    .ok_or_else(|| here(Refusal("invalid_alternative")))?;
                witness(n, goal.premises.as_slice(), inputs).map_err(here)?;
                cover(goal.premises.as_slice(), targets.as_slice(), weights).map_err(here)?;
                record["alternative"] = json!(alternative);
                Some((inputs, "proved"))
            }
            Proof::Unreachable { weights } => {
                proves(goal.premises.as_slice(), weights, &impossible).map_err(|err| {
                    here(match err {
                        Refusal("invalid_combination") => Refusal("invalid_contradiction"),
                        _ => err,
                    })
                })?;
                None
            }
        };
        if let Some((inputs, outcome)) = activation {
            inhabited = true;
            refuted |= outcome == "refuted";
            record["outcome"] = json!(outcome);
            record["inputs"] = json!(inputs);
            let value = arm
                .definition
                .evaluate(inputs)
                .map_err(|e| here(e.into()))?;
            record["result_decimal"] = json!(value.to_string());
        } else {
            record["outcome"] = json!("unreachable");
        }
        records.push(record);
        if index % 2 == 1 {
            if !inhabited {
                return Err(Refusal("empty_antecedent").into());
            }
            inhabited = false;
        }
    }
    Ok(json!({
        "profile": PROFILE, "statement_sha256":pin, "evidence_sha256":sha256(evidence),
        "arithmetic":"mathematical_int", "machine_arithmetic":"not_checked",
        "outcome":if refuted { "refuted" } else { "proved" },
        "domain_inputs":packet.domain_inputs, "records":records
    }))
}
