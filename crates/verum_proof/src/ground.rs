//! Check one supplied, linear ground derivation from an admitted Horn problem.
//! No search or name resolution. Failure to replay a path says nothing about
//! existence of another path. All successful integer operations are exact.
use crate::admission::{MAX_BYTES, MAX_DEPTH, MAX_NODES};
use crate::clause_intent::{self, Atom, Matched, Predicate, Query, Sort, Token};
use crate::transition_table::{Answer, Cell, Side};
use serde::Serialize;

pub const PROFILE: &str = "verum-horn-ground/1";

pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum linear Horn replay v1");
    h.update(clause_intent::checker_identity().as_bytes());
    h.update(include_bytes!("ground.rs"));
    h.finalize()
}

/// State, Input and Reply index the three approved, injective dictionaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Value {
    State(u16),
    Input(u16),
    Reply(u16),
    Nat(u64),
    Int(i64),
    Bool(bool),
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Fact<'a> {
    pub relation: u16,
    pub args: &'a [Value],
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Step<'a> {
    pub clause: usize,
    pub substitution: &'a [Value],
    /// Index of the immediately preceding step, absent only at the root.
    pub from: Option<usize>,
    pub result: Fact<'a>,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Path<'a> {
    pub input_digest: [u8; 32],
    pub steps: &'a [Step<'a>],
}

/// Selected by the consumer independently from the supplied path.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Goal<'a> {
    pub alarm: usize,
    pub substitution: &'a [Value],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Conclusion {
    AlarmReached,
    CleanModelRefuted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Site {
    Input,
    Step(usize),
    Premise(usize, usize),
    Head(usize),
    Goal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Reason {
    Encoding,
    WrongInput,
    UnknownIndex,
    InvalidBinding,
    UnsupportedNonlinear,
    OutOfRange,
    ResourceExhausted,
    BrokenLink,
    FalsePremise,
    WrongHead,
    WrongAlarm,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Failure {
    pub site: Site,
    pub reason: Reason,
}

struct Check<'m, 'a> {
    matched: &'m Matched<'a>,
    nodes: usize,
    bytes: usize,
    site: Site,
}

type Result<T> = std::result::Result<T, Failure>;

impl Check<'_, '_> {
    fn failure(&self, reason: Reason) -> Failure {
        Failure {
            site: self.site,
            reason,
        }
    }

    fn charge(&mut self, nodes: usize) -> Result<()> {
        self.nodes = self
            .nodes
            .checked_sub(nodes)
            .ok_or_else(|| self.failure(Reason::ResourceExhausted))?;
        Ok(())
    }

    fn text(&mut self, s: &str) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_sub(s.len())
            .ok_or_else(|| self.failure(Reason::ResourceExhausted))?;
        Ok(())
    }

    fn binding(&mut self, sorts: &[Sort], values: &[Value]) -> Result<()> {
        let input = self.matched.approved();
        self.charge(values.len())?;
        if sorts.len() != values.len()
            || !sorts.iter().zip(values).all(|(sort, v)| match (sort, *v) {
                (Sort::State, Value::State(i)) => usize::from(i) < input.states.len(),
                (Sort::Input, Value::Input(i)) => usize::from(i) < input.inputs.len(),
                (Sort::Reply, Value::Reply(i)) => usize::from(i) < input.replies.len(),
                (Sort::Int, Value::Int(_))
                | (Sort::Nat, Value::Nat(_))
                | (Sort::Bool, Value::Bool(_)) => true,
                _ => false,
            })
        {
            return Err(self.failure(Reason::InvalidBinding));
        }
        Ok(())
    }

    // Only expressions from Matched enter here. Its type checker has already
    // verified all token indices, operation domains and the postfix shape.
    fn eval(&mut self, expr: &[Token], binding: &[Value]) -> Result<Value> {
        self.charge(expr.len())?;
        let mut stack = [Value::Bool(false); MAX_DEPTH];
        let mut top = 0usize;
        let site = self.site;
        let malformed = || Failure {
            site,
            reason: Reason::InvalidBinding,
        };
        let overflow = || Failure {
            site,
            reason: Reason::OutOfRange,
        };
        for &op in expr {
            let next = match op {
                Token::Var(i) => *binding.get(usize::from(i)).ok_or_else(malformed)?,
                Token::Flag(i) => Value::Bool(self.matched.program().flags[usize::from(i)].1),
                Token::State(i) => Value::State(i),
                Token::Input(i) => Value::Input(i),
                Token::Int(n) => Value::Int(n),
                Token::Nat(n) => Value::Nat(n),
                Token::Bool(x) => Value::Bool(x),
                Token::OfNat => {
                    top = top.checked_sub(1).ok_or_else(malformed)?;
                    let Value::Nat(n) = stack[top] else {
                        return Err(malformed());
                    };
                    Value::Int(i64::try_from(n).map_err(|_| overflow())?)
                }
                binary => {
                    top = top.checked_sub(2).ok_or_else(malformed)?;
                    match (binary, stack[top], stack[top + 1]) {
                        (Token::Eq, x, y) => Value::Bool(x == y),
                        (Token::Ne, x, y) => Value::Bool(x != y),
                        (Token::Implies, Value::Bool(a), Value::Bool(b)) => Value::Bool(!a || b),
                        (Token::Add, Value::Int(a), Value::Int(b)) => {
                            Value::Int(a.checked_add(b).ok_or_else(overflow)?)
                        }
                        (Token::Sub, Value::Int(a), Value::Int(b)) => {
                            Value::Int(a.checked_sub(b).ok_or_else(overflow)?)
                        }
                        (Token::Le, Value::Int(a), Value::Int(b)) => Value::Bool(a <= b),
                        (Token::Lt, Value::Int(a), Value::Int(b)) => Value::Bool(a < b),
                        _ => return Err(malformed()),
                    }
                }
            };
            *stack.get_mut(top).ok_or_else(malformed)? = next;
            top += 1;
        }
        if top != 1 {
            return Err(malformed());
        }
        Ok(stack[0])
    }

    fn same(&mut self, atom: &Atom, binding: &[Value], fact: Fact<'_>) -> Result<bool> {
        if atom.predicate != Predicate::Relation(fact.relation)
            || atom.args.len() != fact.args.len()
        {
            return Ok(false);
        }
        for (arg, &value) in atom.args.iter().zip(fact.args) {
            if self.eval(arg, binding)? != value {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn table(&mut self, side: Side, args: &[Value]) -> Result<bool> {
        use Value::*;
        let [State(s), Input(i), rest @ ..] = args else {
            return Err(self.failure(Reason::InvalidBinding));
        };
        let input = self.matched.approved();
        let state = |slot: u16| {
            let (_, left, right) = input.states[usize::from(slot)];
            match side {
                Side::Left => left,
                Side::Right => right,
            }
        };
        let before = state(*s);
        let key = input.inputs[usize::from(*i)].1;
        for field in [before, key.history, key.question, key.action] {
            self.text(field)?;
        }
        let expected = match rest {
            [] => Cell::Absent,
            [Reply(o), Nat(cost), State(u)] => {
                let answer = input.replies[usize::from(*o)].1;
                let after = state(*u);
                self.text(after)?;
                if let Answer::Symbol(name) = answer {
                    self.text(name)?;
                }
                Cell::Step {
                    answer,
                    cost: *cost,
                    after,
                }
            }
            _ => return Err(self.failure(Reason::InvalidBinding)),
        };
        Ok(self.matched.tables().lookup(side, before, key) == Some(expected))
    }

    fn step(&mut self, n: usize, step: Step<'_>, prior: Option<Fact<'_>>) -> Result<()> {
        self.site = Site::Step(n);
        let clause = self
            .matched
            .program()
            .clauses
            .get(step.clause)
            .ok_or_else(|| self.failure(Reason::UnknownIndex))?;
        self.charge(clause.body.len())?;
        let links = clause
            .body
            .iter()
            .filter(|p| matches!(p.predicate, Predicate::Relation(_)))
            .count();
        if links > 1 {
            return Err(self.failure(Reason::UnsupportedNonlinear));
        }
        if step.from != n.checked_sub(1) || links != usize::from(prior.is_some()) {
            return Err(self.failure(Reason::BrokenLink));
        }
        let env = step.substitution;
        self.binding(&clause.binders, env)?;
        for (j, atom) in clause.body.iter().enumerate() {
            self.site = Site::Premise(n, j);
            match atom.predicate {
                Predicate::Relation(_) => {
                    let prev = prior.ok_or_else(|| self.failure(Reason::BrokenLink))?;
                    if !self.same(atom, env, prev)? {
                        return Err(self.failure(Reason::BrokenLink));
                    }
                }
                Predicate::Guard => {
                    if self.eval(&atom.args[0], env)? != Value::Bool(true) {
                        return Err(self.failure(Reason::FalsePremise));
                    }
                }
                Predicate::Step(side) | Predicate::Absent(side) => {
                    // The input schema fixes the arities at five and two.
                    let mut args = [Value::Bool(false); 5];
                    for (arg, place) in atom.args.iter().zip(&mut args) {
                        *place = self.eval(arg, env)?;
                    }
                    if !self.table(side, &args[..atom.args.len()])? {
                        return Err(self.failure(Reason::FalsePremise));
                    }
                }
            }
        }
        self.site = Site::Head(n);
        if !self.same(&clause.head, env, step.result)? {
            return Err(self.failure(Reason::WrongHead));
        }
        Ok(())
    }
}

/// Replay from a rule without intensional premises. Every subsequent rule
/// must consume exactly the preceding checked fact. All data is immutable
/// during verification and no trusted prefix can be passed by the caller.
pub fn replay(matched: &Matched<'_>, expected: Goal<'_>, path: Path<'_>) -> Result<Conclusion> {
    let input = |reason| Failure {
        site: Site::Input,
        reason,
    };
    let digest = matched
        .input_digest()
        .map_err(|_| input(Reason::Encoding))?;
    if digest.as_bytes() != &path.input_digest {
        return Err(input(Reason::WrongInput));
    }
    let mut check = Check {
        matched,
        nodes: MAX_NODES,
        bytes: MAX_BYTES,
        site: Site::Input,
    };
    check.charge(path.steps.len())?;
    let mut prior = None;
    for (n, &step) in path.steps.iter().enumerate() {
        check.step(n, step, prior)?;
        prior = Some(step.result);
    }
    check.site = Site::Goal;
    let final_fact = prior.ok_or_else(|| check.failure(Reason::BrokenLink))?;
    let program = matched.program();
    let alarm = program
        .alarms
        .get(expected.alarm)
        .ok_or_else(|| check.failure(Reason::UnknownIndex))?;
    check.binding(&program.variables, expected.substitution)?;
    if !check.same(alarm, expected.substitution, final_fact)? {
        return Err(check.failure(Reason::WrongAlarm));
    }
    Ok(match program.query {
        Query::CleanModel => Conclusion::CleanModelRefuted,
        Query::ReachAlarm => Conclusion::AlarmReached,
    })
}
