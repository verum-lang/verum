//! Linear postfix projection over an already revalidated, typed source plan.
//! No distributive expansion here. The branch checker owns the Cartesian
//! product, budgets, model checks and cycle replay.
use super::super::{IntOp, Primitive, comparison, term};
use super::{Atom, Error, List, Op, Plan, Result, Role, Row, Term, Text, complement};
use crate::guard_intent::Predicate;
use std::ops::Range;
use verum_common::Maybe;

// The parser's parameter type check is part of the input contract. Each
// integer bit has exactly two legal valuations. On that domain the literal
// 0 < x and its complement x <= 0 denote precisely true and false.
pub(in super::super) fn premises(plan: &Plan, result: u16) -> Result<Rows> {
    let mut rows = Rows::default();
    let sorts = plan
        .context
        .parameters
        .iter()
        .map(|(_, ty)| *ty)
        .chain(std::iter::once(plan.context.result_type));
    for (i, ty) in sorts.enumerate() {
        if ty == Primitive::Bool {
            let bit = Term::Var(u16::try_from(i).map_err(|_| Error::Limit)?);
            rows.one(
                format!("bool:{i}:lower").into(),
                Atom::Le(Term::Int(0), bit),
            );
            rows.one(
                format!("bool:{i}:upper").into(),
                Atom::Le(bit, Term::Int(1)),
            );
        }
    }
    if plan.input_domain.premise_ids.len() != plan.context.requires.len() {
        return Err(Error::ChangedContext);
    }
    for (id, formula) in plan
        .input_domain
        .premise_ids
        .iter()
        .zip(&plan.context.requires)
    {
        let mut rest = formula.postfix.as_slice();
        let clause = flat(&mut rest, result, plan.context.result_type)?;
        finish(rest)?;
        rows.append(&clause, false, |i| format!("requires:{id}:{i}").into());
    }
    Ok(rows)
}

fn pop(rest: &mut &[Op]) -> Result<Op> {
    let (&op, tail) = (*rest).split_last().ok_or(Error::Unsupported)?;
    *rest = tail;
    Ok(op)
}

fn finish(rest: &[Op]) -> Result<()> {
    if rest.is_empty() {
        Ok(())
    } else {
        Err(Error::Unsupported)
    }
}

// An addition must be precisely one variable and one literal. Never
// reinterpret x+y as a difference constraint, even on an unused arm.
fn operand(rest: &mut &[Op], result: u16) -> Result<Term> {
    let rhs = pop(rest)?;
    if rhs != Op::Integer(IntOp::Add) {
        return term(rhs, result);
    }
    let right = term(pop(rest)?, result)?;
    let left = term(pop(rest)?, result)?;
    match (left, right) {
        (Term::Var(x), Term::Int(k)) | (Term::Int(k), Term::Var(x)) => Ok(Term::Shift(x, k)),
        _ => Err(Error::Unsupported),
    }
}

struct Flat {
    disjunction: bool,
    atoms: List<Atom>,
}

fn input(i: usize, result: u16) -> Result<Term> {
    if i >= usize::from(result) {
        return Err(Error::Unsupported);
    }
    Ok(Term::Var(i as u16))
}

// Consume one expression from the right without recursion. All internal
// nodes in this expression use the same connective. A Not negates a leaf.
fn flat(rest: &mut &[Op], result: u16, kind: Primitive) -> Result<Flat> {
    let mut pending = 1usize;
    let mut atoms = List::new();
    let mut join = None;
    while pending != 0 {
        let op = pop(rest)?;
        if matches!(op, Op::And | Op::Or) {
            if join.is_some_and(|prior| prior != op) {
                return Err(Error::Unsupported);
            }
            join = Some(op);
            pending += 1;
            continue;
        }
        let negate = op == Op::Not;
        let leaf = if negate { pop(rest)? } else { op };
        let atom = match leaf {
            Op::Atom(Predicate::Flag(i)) => Atom::Lt(Term::Int(0), input(i, result)?),
            // The source planner only emits these predicates on checked
            // Int slots of a Bool declaration. Keep operand order explicit.
            Op::Atom(Predicate::Nonnegative(x)) if kind == Primitive::Bool => {
                Atom::Le(Term::Int(0), input(x, result)?)
            }
            Op::Atom(Predicate::Equal(x, y)) if kind == Primitive::Bool => {
                Atom::Eq(input(x, result)?, input(y, result)?)
            }
            Op::Atom(Predicate::Less(x, y)) if kind == Primitive::Bool => {
                Atom::Lt(input(x, result)?, input(y, result)?)
            }
            Op::Ge(x, y) if kind == Primitive::Bool => {
                Atom::Le(input(y, result)?, input(x, result)?)
            }
            Op::Result if kind == Primitive::Bool => Atom::Lt(Term::Int(0), Term::Var(result)),
            Op::Literal(value) if kind == Primitive::Bool => {
                Atom::Lt(Term::Int(0), Term::Int(i64::from(value)))
            }
            Op::Integer(op) if kind == Primitive::Int => {
                let rhs = operand(rest, result)?;
                let lhs = operand(rest, result)?;
                comparison(op, lhs, rhs)?
            }
            _ => return Err(Error::Unsupported),
        };
        atoms.push(if negate { complement(atom) } else { atom });
        pending -= 1;
    }
    atoms.reverse();
    Ok(Flat {
        disjunction: join == Some(Op::Or),
        atoms,
    })
}

// A request is a conjunction of nonempty disjunctive rows. Each atom
// occurs once per polarity and in original operand order.
#[derive(Default)]
pub(in super::super) struct Rows {
    atoms: List<Atom>,
    labels: List<(Text, Range<usize>)>,
}
impl Rows {
    fn one(&mut self, label: Text, atom: Atom) {
        let start = self.atoms.len();
        self.atoms.push(atom);
        self.labels.push((label, start..start + 1));
    }
    fn append(&mut self, clause: &Flat, negate: bool, label: impl Fn(usize) -> Text) {
        let atoms = clause
            .atoms
            .iter()
            .map(|&a| if negate { complement(a) } else { a });
        if clause.disjunction != negate {
            let start = self.atoms.len();
            self.atoms.extend(atoms);
            self.labels.push((label(0), start..self.atoms.len()));
        } else {
            for (i, a) in atoms.enumerate() {
                self.one(label(i), a);
            }
        }
    }
    pub(in super::super) fn iter(&self) -> impl Iterator<Item = Row<'_>> {
        self.labels.iter().map(move |(label, range)| Row {
            label: label.as_str(),
            role: Role::Fixed,
            any: &self.atoms.as_slice()[range.clone()],
        })
    }
}

pub(super) fn denial(formula: &[Op], result: u16, id: &str, kind: Primitive) -> Result<Rows> {
    let (conditional, mut rest) = match formula.split_last() {
        Some((&Op::Implies, tail)) => (true, tail),
        _ => (false, formula),
    };
    let conclusion = flat(&mut rest, result, kind)?;
    let mut rows = Rows::default();
    if conditional {
        // !(P -> Q) is P AND !Q. The antecedent never enters Domain.
        let premise = flat(&mut rest, result, kind)?;
        rows.append(&premise, false, |j| format!("antecedent:{id}:{j}").into());
    }
    finish(rest)?;
    rows.append(&conclusion, true, |j| format!("deny:{id}:{j}").into());
    Ok(rows)
}

pub(super) struct Body {
    pub(super) yes: Term,
    pub(super) split: Maybe<Box<(Term, Rows, Rows)>>,
}
pub(super) fn body(formula: &[Op], result: u16) -> Result<Body> {
    let Some((&Op::Integer(IntOp::Select), mut rest)) = formula.split_last() else {
        let mut rest = formula;
        let yes = operand(&mut rest, result)?;
        finish(rest)?;
        return Ok(Body { yes, split: None });
    };
    let no = operand(&mut rest, result)?;
    let yes = operand(&mut rest, result)?;
    let [positive, negative] = polarity_pair(rest, result)?;
    Ok(Body {
        yes,
        split: Some(Box::new((no, positive, negative))),
    })
}

/// A Bool expression selects exactly one of the two possible result bits.
/// Both polarities share the same atoms, including equality and its denial.
pub(super) fn guard(formula: &[Op], result: u16) -> Result<Body> {
    let [yes, no] = polarities(formula, result, Primitive::Bool)?;
    Ok(Body {
        yes: Term::Int(1),
        split: Some(Box::new((Term::Int(0), yes, no))),
    })
}

pub(in super::super) fn polarity_pair(rest: &[Op], result: u16) -> Result<[Rows; 2]> {
    polarities(rest, result, Primitive::Int)
}

fn polarities(mut rest: &[Op], result: u16, kind: Primitive) -> Result<[Rows; 2]> {
    if rest.contains(&Op::Result) {
        return Err(Error::Unsupported);
    }
    let guard = flat(&mut rest, result, kind)?;
    finish(rest)?;
    let mut positive = Rows::default();
    let mut negative = Rows::default();
    let label = |i: usize| {
        if i == 0 {
            Text::from("body:condition")
        } else {
            format!("body:condition:{i}").into()
        }
    };
    positive.append(&guard, false, label);
    negative.append(&guard, true, label);
    Ok([positive, negative])
}

// A negation of a whole group reverses its connective. The antecedent
// must mention inputs only because this scope eliminates the result.
pub(in super::super) fn antecedent(formula: &[Op], result: u16, id: &str) -> Result<Rows> {
    if formula.contains(&Op::Result) {
        return Err(Error::Unsupported);
    }
    let (negative, mut rest) = match formula.split_last() {
        Some((&Op::Not, prior)) => (true, prior),
        _ => (false, formula),
    };
    let group = flat(&mut rest, result, Primitive::Int)?;
    finish(rest)?;
    let mut rows = Rows::default();
    rows.append(&group, negative, |j| format!("antecedent:{id}:{j}").into());
    Ok(rows)
}
