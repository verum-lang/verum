//! Counterexamples to a universal, conditional affine projection whose
//! activated residual is outside differences. The original Split replay
//! remains unchanged: mere activation proves nothing about that residual.
//!
//! Only a reviewer-prepared All target can issue an obligation. Recompute
//! the original typed formulas without the elimination trace, a supplied
//! choice of case, a point result, or any sibling postcondition. Success
//! refutes this one component at an admitted tuple. No path here proves
//! validity, machine semantics, reachability of other inputs or a CLI run.
//!
//! Mathematical integers with i64 witness coordinates and checked i128 sums.
//! These are limits of this witness checker, never extra premises. The
//! plan bounds total postfix work and the value stack by MAX_NODES.
use super::{Arm, IntOp, List, Maybe, Op, Primitive, Query, Selector, Serialize, Split};
use crate::{
    SourceBinding, SourceSpan,
    guard_intent::{
        Predicate,
        plan::{Formula, Plan},
    },
};
use verum_proof::admission::MAX_NODES;

pub mod wire;

pub const PROFILE: &str = "verum-int-affine-violation/1";

/// Exact source, domain, address and original Inactive(arm) request.
/// The request manifest includes the complete plan, All, arithmetic,
/// checker, selector and query. Compare every field before evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Goal<'a> {
    pub profile: &'a str,
    pub scope: &'a str,
    pub all_manifest_sha256: [u8; 32],
    pub source: &'a SourceBinding,
    pub domain_id: &'a str,
    pub ordinal: usize,
    pub selector: Selector<'a>,
    pub component_span: &'a SourceSpan,
    pub arm: Arm,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Witness<'a> {
    pub goal: Goal<'a>,
    /// Exactly one coordinate per source parameter in declaration order.
    /// A Bool coordinate is 0 or 1. Result is never an input coordinate.
    pub inputs: &'a [i64],
    #[serde(serialize_with = "decimal")]
    pub result: i128,
}
fn decimal<S: serde::Serializer>(value: &i128, s: S) -> std::result::Result<S::Ok, S::Error> {
    s.collect_str(value)
}

/// Only a successful re-evaluation can construct this record.
#[derive(Debug, Serialize)]
pub struct Counterexample<'a> {
    witness: Witness<'a>,
}
impl<'a> Counterexample<'a> {
    pub fn witness(&self) -> Witness<'a> {
        self.witness
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    PointScope,
    WrongQuery,
    TargetMismatch,
    Arity,
    InvalidBool(usize),
    OutsideDomain(usize),
    WrongArm(Arm),
    WrongResult,
    NotViolated,
    Unsupported,
    ArithmeticRange,
    ResourceExhausted,
}

type Result<T> = std::result::Result<T, Refusal>;

pub struct Obligation<'a> {
    plan: &'a Plan,
    component: &'a Formula,
    goal: Goal<'a>,
}

impl<'a> Split<'a> {
    /// Select an existing non-difference goal before reading a witness.
    /// Use the existing full replay for arms that already have a denial row.
    pub fn violation(&self, ordinal: usize, arm: Arm) -> Result<Obligation<'a>> {
        if self.values.is_some() {
            return Err(Refusal::PointScope);
        }
        let selector = self
            .targets
            .get(ordinal)
            .ok_or(Refusal::WrongQuery)?
            .selector;
        let all_manifest_sha256 = self
            .with_request(ordinal, Query::Inactive(arm), |req| {
                req.source_manifest_sha256
            })
            .map_err(|_| Refusal::WrongQuery)?;
        let plan = self.plan;
        let leaf = plan
            .ensures
            .get(selector.slot)
            .and_then(|slot| slot.conjuncts.get(selector.component))
            .filter(|leaf| leaf.id == selector.id)
            .ok_or(Refusal::WrongQuery)?;
        let goal = Goal {
            profile: PROFILE,
            scope: "All",
            all_manifest_sha256,
            source: &plan.context.owner,
            domain_id: plan.input_domain.id.as_str(),
            ordinal,
            selector,
            component_span: &leaf.formula.span,
            arm,
        };
        Ok(Obligation {
            plan,
            component: &leaf.formula,
            goal,
        })
    }
}

impl<'a> Obligation<'a> {
    pub fn goal(&self) -> Goal<'a> {
        self.goal
    }

    pub fn replay<'w>(&'w self, witness: Witness<'w>) -> Result<Counterexample<'w>> {
        if witness.goal != self.goal {
            return Err(Refusal::TargetMismatch);
        }
        let ctx = &self.plan.context;
        let inputs = witness.inputs;
        if inputs.len() != ctx.parameters.len() {
            return Err(Refusal::Arity);
        }
        let mut arguments = List::new();
        for (i, (&value, (_, ty))) in inputs.iter().zip(&ctx.parameters).enumerate() {
            arguments.push(match ty {
                Primitive::Int => Value::Int(i128::from(value)),
                Primitive::Bool if matches!(value, 0 | 1) => Value::Bool(value == 1),
                Primitive::Bool => return Err(Refusal::InvalidBool(i)),
            });
        }
        let mut machine = Evaluation {
            arguments,
            stack: List::new(),
            left: MAX_NODES,
        };
        for (i, formula) in ctx.requires.iter().enumerate() {
            if !machine.read(formula, None)?.0.boolean()? {
                return Err(Refusal::OutsideDomain(i));
            }
        }
        let (computed, branch) = machine.read(&ctx.result_equals, None)?;
        let arm = branch.ok_or(Refusal::Unsupported)?;
        if arm != self.goal.arm {
            return Err(Refusal::WrongArm(arm));
        }
        let result = computed.integer()?;
        if result != witness.result {
            return Err(Refusal::WrongResult);
        }
        if machine.read(self.component, Some(result))?.0.boolean()? {
            return Err(Refusal::NotViolated);
        }
        Ok(Counterexample {
            witness: Witness {
                goal: self.goal,
                inputs,
                result,
            },
        })
    }
}

#[derive(Clone, Copy)]
enum Value {
    Int(i128),
    Bool(bool),
}
impl Value {
    fn boolean(self) -> Result<bool> {
        match self {
            Self::Bool(b) => Ok(b),
            _ => Err(Refusal::Unsupported),
        }
    }
    fn integer(self) -> Result<i128> {
        match self {
            Self::Int(n) => Ok(n),
            _ => Err(Refusal::Unsupported),
        }
    }
}

struct Evaluation {
    arguments: List<Value>,
    stack: List<Value>,
    left: usize,
}

impl Evaluation {
    fn pop(&mut self) -> Result<Value> {
        self.stack.pop().ok_or(Refusal::Unsupported)
    }
    fn argument(&self, index: usize) -> Result<Value> {
        self.arguments
            .get(index)
            .copied()
            .ok_or(Refusal::Unsupported)
    }
    // The approved split permits a single terminal Select. Both additive
    // operands are pure total mathematical sums. Only the chosen value is
    // bound to Result. No recursive descent or numeric truthiness.
    fn read(&mut self, f: &Formula, result: Maybe<i128>) -> Result<(Value, Maybe<Arm>)> {
        use Value::{Bool, Int};
        self.left = self
            .left
            .checked_sub(f.postfix.len())
            .ok_or(Refusal::ResourceExhausted)?;
        let mut branch = None;
        for (i, &op) in f.postfix.iter().enumerate() {
            let value = match op {
                Op::Atom(Predicate::Flag(index)) => Bool(self.argument(index)?.boolean()?),
                Op::Integer(IntOp::Param(index)) => Int(self.argument(index)?.integer()?),
                Op::Integer(IntOp::Constant(value)) => Int(i128::from(value)),
                Op::Result => Int(result.ok_or(Refusal::Unsupported)?),
                Op::Literal(value) => Bool(value),
                Op::Not => Bool(!self.pop()?.boolean()?),
                Op::And | Op::Or | Op::Implies => {
                    let b = self.pop()?.boolean()?;
                    let a = self.pop()?.boolean()?;
                    Bool(match op {
                        Op::And => a && b,
                        Op::Or => a || b,
                        _ => !a || b,
                    })
                }
                Op::Integer(IntOp::Select) if i + 1 == f.postfix.len() => {
                    let no = self.pop()?.integer()?;
                    let yes = self.pop()?.integer()?;
                    let test = self.pop()?.boolean()?;
                    branch = Some(if test { Arm::Then } else { Arm::Else });
                    Int(if test { yes } else { no })
                }
                Op::Integer(kind) => {
                    let b = self.pop()?.integer()?;
                    let a = self.pop()?.integer()?;
                    match kind {
                        IntOp::Add => Int(a.checked_add(b).ok_or(Refusal::ArithmeticRange)?),
                        IntOp::Eq => Bool(a == b),
                        IntOp::Ne => Bool(a != b),
                        IntOp::Lt => Bool(a < b),
                        IntOp::Le => Bool(a <= b),
                        IntOp::Gt => Bool(a > b),
                        IntOp::Ge => Bool(a >= b),
                        _ => return Err(Refusal::Unsupported),
                    }
                }
                _ => return Err(Refusal::Unsupported),
            };
            self.stack.push(value);
        }
        let value = self.pop()?;
        if !self.stack.is_empty() {
            return Err(Refusal::Unsupported);
        }
        Ok((value, branch))
    }
}
