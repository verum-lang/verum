//! Exhaustive paths through affine integer comparisons. Each component has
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
use std::fmt::Write;
use verum_common::Text;

pub const PROFILE: &str = "verum-int-affine-entailment-if/1";

/// Explicit opt-in. Even a two-leaf statement has different addresses and pin.
pub const PATH_PROFILE: &str = "verum-int-affine-entailment-if/2";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Single,
    Paths,
}

#[derive(Serialize)]
struct Step {
    select: usize,
    arm: &'static str,
    guard: Linear,
}

struct Arm {
    name: Text,
    steps: List<Step>,
    definition: Linear,
}

#[derive(Serialize)]
struct Obligation<'a> {
    arm: Text,
    #[serde(flatten)]
    goal: Goal<'a>,
}

struct Review<'a> {
    profile: &'static str,
    plan: &'a Plan,
    domain: List<Linear>,
    arms: List<Arm>,
    goals: List<Obligation<'a>>,
}

fn guards(rest: &mut &[Op], n: usize, root: bool) -> Result<[Linear; 2]> {
    let (op, difference) = Linear::comparison(rest, n, false)?;
    if (root && !rest.is_empty()) || !matches!(op, IntOp::Le | IntOp::Lt | IntOp::Ge | IntOp::Gt) {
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
    Ok([positive, negative])
}

// A Select may only be the root of a body or sub-body. Reading postfix
// backwards visits else, then, guard. Join restores source order without
// merging equal definitions or making assumptions about reachability.
fn arms(mut rest: &[Op], n: usize, mode: Mode) -> Result<List<Arm>> {
    const MAX_PATHS: usize = 32;
    const MAX_STEPS: usize = 8;
    enum Visit {
        Body(usize),
        Join(usize),
    }
    let select = Op::Integer(IntOp::Select);
    if rest.last() != Some(&select) {
        return Err(Refusal("unsupported_body"));
    }
    let mut count = 1;
    let mut work = rest.len();
    let mut pending = List::from_single(Visit::Body(0));
    let mut done = List::<List<Arm>>::new();
    while let Some(task) = pending.pop() {
        match task {
            Visit::Body(depth)
                if (depth == 0 || mode == Mode::Paths) && rest.last() == Some(&select) =>
            {
                if depth == MAX_STEPS || count == MAX_PATHS {
                    return Err(Refusal("resource_exhausted"));
                }
                count += 1;
                rest = &rest[..rest.len() - 1];
                pending.push(Visit::Join(rest.len()));
                pending.push(Visit::Body(depth + 1));
                pending.push(Visit::Body(depth + 1));
            }
            Visit::Body(_) => done.push(List::from_single(Arm {
                name: Text::new(),
                steps: List::new(),
                definition: Linear::read(&mut rest, n, false)?,
            })),
            Visit::Join(select) => {
                let mut yes = done.pop().ok_or(Refusal("coverage"))?;
                let mut no = done.pop().ok_or(Refusal("coverage"))?;
                let [positive, negative] = guards(&mut rest, n, pending.is_empty())?;
                if mode == Mode::Paths {
                    // Charge all copies of the two guard rows before expanding.
                    work += yes.len() + no.len();
                    super::budget(work, n)?;
                }
                for (leaves, arm, guard) in
                    [(&mut yes, "then", positive), (&mut no, "else", negative)]
                {
                    for leaf in leaves {
                        leaf.steps.push(Step {
                            select,
                            arm,
                            guard: guard.clone(),
                        });
                    }
                }
                yes.extend(no);
                done.push(yes);
            }
        }
    }
    let mut leaves = done.pop().ok_or(Refusal("coverage"))?;
    if !rest.is_empty() || !done.is_empty() || leaves.len() != count {
        return Err(Refusal("coverage"));
    }
    for leaf in &mut leaves {
        leaf.steps.reverse();
        for step in &leaf.steps {
            if mode == Mode::Paths {
                if !leaf.name.is_empty() {
                    leaf.name.push('/');
                }
                write!(leaf.name, "{}:", step.select).map_err(|_| Refusal("encoding"))?;
            }
            leaf.name.push_str(step.arm);
        }
    }
    Ok(leaves)
}

impl<'a> Review<'a> {
    fn prepare(selection: Selection<'a>, mode: Mode) -> Result<Self> {
        let plan = selection.plan();
        let (arms, domain, mut work) = lower(plan, Refusal("unsupported_domain"), |rest, n| {
            arms(rest, n, mode)
        })?;
        if mode == Mode::Paths {
            work += arms.iter().map(|arm| arm.steps.len()).sum::<usize>();
            super::budget(work, plan.context.parameters.len())?;
        }
        let mut columns = List::new();
        for arm in &arms {
            let mut premises = domain.clone();
            premises.extend(arm.steps.iter().map(|step| step.guard.clone()));
            let column = specialize(
                plan,
                &arm.definition,
                &premises,
                &mut work,
                Consequent::ComparisonChain,
            )?;
            columns.push(column.into_iter());
        }
        // One contiguous group of all paths per source component.
        let height = columns.first().ok_or(Refusal("coverage"))?.len();
        if columns.iter().any(|column| column.len() != height) {
            return Err(Refusal("coverage"));
        }
        let mut goals = List::new();
        for _ in 0..height {
            for (arm, column) in arms.iter().zip(&mut columns) {
                goals.push(Obligation {
                    arm: arm.name.clone(),
                    goal: column.next().ok_or(Refusal("coverage"))?,
                });
            }
        }
        Ok(Self {
            profile: match mode {
                Mode::Single => PROFILE,
                Mode::Paths => PATH_PROFILE,
            },
            plan,
            domain,
            arms,
            goals,
        })
    }

    fn render(&self) -> Result<Value> {
        let arms: List<_> = self.arms.iter().map(|arm| {
            if self.profile == PROFILE {
                json!({"name":arm.name, "guard":arm.steps[0].guard, "definition":arm.definition})
            } else {
                json!({"name":arm.name, "steps":arm.steps, "definition":arm.definition})
            }
        }).collect();
        bounded(json!({
            "profile": self.profile, "plan_sha256": line_pin(self.plan)?,
            "arithmetic":"mathematical_int", "machine_arithmetic":"not_checked",
            "parameters":self.plan.context.parameters, "domain":self.domain,
            "arms":arms, "goals":self.goals
        }))
    }
}

pub fn statement(selection: Selection<'_>) -> Result<Value> {
    Review::prepare(selection, Mode::Single)?.render()
}

/// Derive every target before accepting evidence. The address of each
/// path lists zero-based Select offsets in the body postfix expression
/// and their outcomes in root-to-leaf order, e.g. "10:then/8:else".
pub fn path_statement(selection: Selection<'_>) -> Result<Value> {
    Review::prepare(selection, Mode::Paths)?.render()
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
    check(Review::prepare(selection, Mode::Single)?, evidence)
}

/// Replay the path profile against this source-derived selection only.
pub fn replay_paths(selection: Selection<'_>, evidence: &[u8]) -> Result<Value> {
    replay_paths_indexed(selection, evidence).map_err(ReplayError::cause)
}

pub(crate) fn replay_paths_indexed(selection: Selection<'_>, evidence: &[u8]) -> Checked {
    check(Review::prepare(selection, Mode::Paths)?, evidence)
}

fn check(review: Review<'_>, evidence: &[u8]) -> Checked {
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
    let width = review.arms.len();
    let mut impossible = review.arms[0].definition.clone();
    impossible.scale(0).map_err(Refusal::from)?;
    impossible.constant = 1;
    let mut records = List::new();
    let mut refuted = false;
    let mut inhabited = false;
    for (index, (item, row)) in review.goals.iter().zip(packet.records.iter()).enumerate() {
        let goal = &item.goal;
        let arm = &review.arms[index % width];
        if goal.id != row.id.as_ref() || item.arm.as_str() != row.arm.as_ref() {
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
        if (index + 1) % width == 0 {
            if !inhabited {
                return Err(Refusal("empty_antecedent").into());
            }
            inhabited = false;
        }
    }
    Ok(json!({
        "profile": review.profile, "statement_sha256":pin, "evidence_sha256":sha256(evidence),
        "arithmetic":"mathematical_int", "machine_arithmetic":"not_checked",
        "outcome":if refuted { "refuted" } else { "proved" },
        "domain_inputs":packet.domain_inputs, "records":records
    }))
}
