//! Structural admission for ordered, range-restricted Horn input over two
//! finite transition tables. No search, induction, source extraction or proof.
//! State and Input literals are zero-based positions in the approved domains.
//! Both state alphabets must use the same ordinal correspondence. Step projects
//! only defined cells (including null replies); Absent projects explicit absence.
//! Int denotes mathematical signed integers. Only literals are width bounded.
//! The consumer must preserve these sorts and the order of every operand.
use crate::admission::{MAX_BYTES, MAX_DEPTH, MAX_NODES};
use crate::transition_table::{self, Answer, Cell, Covered, Input as TableInput, Side, Table};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Sort {
    State,
    Input,
    Reply,
    Nat,
    Int,
    Bool,
}

/// Flat postfix terms. Slots count forward in the *current* clause only.
/// Relational heads cannot be used as Boolean data, or under negation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Token {
    Var(u16),
    Flag(u16),
    State(u16),
    Input(u16),
    Int(i64),
    Nat(u64),
    Bool(bool),
    OfNat,
    Add,
    Sub,
    Eq,
    Ne,
    Lt,
    Le,
    Implies,
}

pub type Expression = Box<[Token]>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Predicate {
    Relation(u16),
    Step(Side),
    Absent(Side),
    Guard,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Atom {
    pub predicate: Predicate,
    pub args: Box<[Expression]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Clause {
    pub label: Box<str>,
    pub binders: Box<[Sort]>,
    pub body: Box<[Atom]>,
    pub head: Atom,
}

/// CleanModel asks for some interpretation satisfying all positive rules
/// and forbidding each alarm for all bindings. ReachAlarm asks whether any
/// alarm is reachable in the least model. Never interchange their polarities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Query {
    CleanModel,
    ReachAlarm,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Program {
    /// Predicate slots, including names and ordered signatures.
    pub relations: Box<[(Box<str>, Box<[Sort]>)]>,
    pub flags: Box<[(Box<str>, bool)]>,
    pub clauses: Box<[Clause]>,
    pub query: Query,
    /// Universally quantified variables shared by the ordered alarm atoms.
    pub variables: Box<[Sort]>,
    pub alarms: Box<[Atom]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Site {
    Manifest,
    States,
    Inputs,
    Replies,
    Relations,
    Flags,
    Clauses,
    Clause(usize),
    Body(usize, usize),
    Head(usize),
    Query,
    Alarm(usize),
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Failure {
    Tables(transition_table::Failure),
    UnsupportedStateAlignment,
    Encoding,
    ResourceExhausted,
    Invalid { submitted: bool, site: Site },
    Mismatch { site: Site, argument: Option<usize> },
}

pub const PROFILE: &str = "verum-horn-input/1";

/// Application-level identity for this structural checker, separate from
/// verum-native/1. Pin the actual executable and dependency build separately.
pub fn checker_identity() -> blake3::Hash {
    let mut hash = blake3::Hasher::new_derive_key("Verum Horn input checker v1");
    for part in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("transition_table.rs"),
        include_str!("clause_intent.rs"),
    ] {
        hash.update(&(part.len() as u64).to_le_bytes());
        hash.update(part.as_bytes());
    }
    for limit in [MAX_BYTES, MAX_NODES, MAX_DEPTH] {
        hash.update(&(limit as u64).to_le_bytes());
    }
    hash.finalize()
}

/// The reviewer pins the manifest of source inputs outside this API. Its
/// digest does not establish source extraction or link a proof to those files.
/// States are (domain label, left spelling, right spelling) in slot order.
/// Labels are unique within each sort, not across distinct sorts.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Request<'a> {
    pub source_manifest_sha256: [u8; 32],
    pub program: &'a Program,
    pub tables: [Table<'a>; 2],
    pub states: &'a [(&'a str, &'a str, &'a str)],
    pub inputs: &'a [(&'a str, TableInput<'a>)],
    pub replies: &'a [(&'a str, Answer<'a>)],
}

/// Only the reviewer's immutable tables and clauses survive the boundary.
/// Successful construction grants no status to a solver result.
#[derive(Debug)]
pub struct Matched<'a> {
    tables: Covered<'a>,
    approved: Request<'a>,
}

impl<'a> Matched<'a> {
    pub fn tables(&self) -> &Covered<'a> {
        &self.tables
    }
    pub fn program(&self) -> &'a Program {
        self.approved.program
    }
    pub fn approved(&self) -> Request<'a> {
        self.approved
    }

    /// Hash compact JSON of (profile, request without rows, left rows,
    /// right rows). Row order is canonical, all other orders are significant.
    pub fn input_digest(&self) -> Result<blake3::Hash, Failure> {
        let scope = Request {
            tables: self
                .approved
                .tables
                .map(|table| Table { rows: &[], ..table }),
            ..self.approved
        };
        let payload = (
            PROFILE,
            scope,
            self.tables.ordered_rows(Side::Left),
            self.tables.ordered_rows(Side::Right),
        );
        let mut hash = blake3::Hasher::new_derive_key("Verum Horn reviewed input v1");
        serde_json::to_writer(&mut hash, &payload).map_err(|_| Failure::Encoding)?;
        Ok(hash.finalize())
    }
}

struct Budget {
    nodes: usize,
    bytes: usize,
}

impl Budget {
    fn consume(&mut self, count: usize) -> Result<(), Failure> {
        self.nodes = self
            .nodes
            .checked_sub(count)
            .ok_or(Failure::ResourceExhausted)?;
        Ok(())
    }

    fn names<'a>(
        &mut self,
        names: impl ExactSizeIterator<Item = &'a str>,
        invalid: Failure,
    ) -> Result<(), Failure> {
        self.consume(names.len())?;
        let mut labels: Box<[_]> = names.collect();
        for name in labels.iter() {
            self.bytes = self
                .bytes
                .checked_sub(name.len())
                .ok_or(Failure::ResourceExhausted)?;
        }
        labels.sort_unstable();
        if labels.first() == Some(&"") || labels.windows(2).any(|w| w[0] == w[1]) {
            return Err(invalid);
        }
        Ok(())
    }
}

impl Request<'_> {
    // Called only after both table domains and all their cells were checked.
    fn validate_symbols(&self, submitted: bool, budget: &mut Budget) -> Result<(), Failure> {
        let invalid = |site| Failure::Invalid { submitted, site };
        let [left, right] = self.tables;
        budget.names(self.states.iter().map(|x| x.0), invalid(Site::States))?;
        budget.names(self.inputs.iter().map(|x| x.0), invalid(Site::Inputs))?;
        budget.names(self.replies.iter().map(|x| x.0), invalid(Site::Replies))?;
        if self.states.len() != left.states.len()
            || self
                .states
                .iter()
                .enumerate()
                .any(|(i, &(_, l, r))| l != left.states[i] || r != right.states[i])
        {
            return Err(invalid(Site::States));
        }
        if self.inputs.len() != left.inputs.len()
            || self
                .inputs
                .iter()
                .enumerate()
                .any(|(i, &(_, key))| key != left.inputs[i])
        {
            return Err(invalid(Site::Inputs));
        }
        let mut answers: Box<[_]> = self.replies.iter().map(|x| x.1).collect();
        for answer in answers.iter() {
            if let Answer::Symbol(name) = answer {
                budget.bytes = budget
                    .bytes
                    .checked_sub(name.len())
                    .ok_or(Failure::ResourceExhausted)?;
            }
        }
        answers.sort_unstable();
        if answers.windows(2).any(|pair| pair[0] == pair[1])
            || self.tables.iter().flat_map(|t| t.rows).any(|r| {
                matches!(r.cell, Cell::Step { answer, .. } if answers.binary_search(&answer).is_err())
            })
        {
            return Err(invalid(Site::Replies));
        }
        Ok(())
    }
}

struct Scope<'a> {
    program: &'a Program,
    states: usize,
    inputs: usize,
    submitted: bool,
}

impl Scope<'_> {
    fn invalid(&self, site: Site) -> Failure {
        Failure::Invalid {
            submitted: self.submitted,
            site,
        }
    }

    fn infer(&self, vars: &[Sort], expr: &[Token]) -> Option<Sort> {
        use Token::*;
        let mut stack = [Sort::Bool; MAX_DEPTH];
        let mut depth = 0usize;
        for &token in expr {
            let result = match token {
                Var(i) => *vars.get(usize::from(i))?,
                Flag(i) if usize::from(i) < self.program.flags.len() => Sort::Bool,
                State(i) if usize::from(i) < self.states => Sort::State,
                Input(i) if usize::from(i) < self.inputs => Sort::Input,
                Int(_) => Sort::Int,
                Nat(_) => Sort::Nat,
                Bool(_) => Sort::Bool,
                OfNat => {
                    depth = depth.checked_sub(1)?;
                    if stack[depth] != Sort::Nat {
                        return None;
                    }
                    Sort::Int
                }
                Add | Sub | Eq | Ne | Lt | Le | Implies => {
                    depth = depth.checked_sub(2)?;
                    let operand = stack[depth];
                    if stack[depth + 1] != operand {
                        return None;
                    }
                    match token {
                        Eq | Ne => Sort::Bool,
                        Lt | Le if operand == Sort::Int => Sort::Bool,
                        Add | Sub if operand == Sort::Int => Sort::Int,
                        Implies if operand == Sort::Bool => Sort::Bool,
                        _ => return None,
                    }
                }
                _ => return None,
            };
            *stack.get_mut(depth)? = result;
            depth += 1;
        }
        (depth == 1).then_some(stack[0])
    }

    fn atom(
        &self,
        vars: &[Sort],
        atom: &Atom,
        site: Site,
        budget: &mut Budget,
    ) -> Result<(), Failure> {
        use Sort::*;
        let sorts: &[Sort] = match atom.predicate {
            Predicate::Relation(i) => {
                &self
                    .program
                    .relations
                    .get(usize::from(i))
                    .ok_or_else(|| self.invalid(site))?
                    .1
            }
            _ if !matches!(site, Site::Body(..)) => return Err(self.invalid(site)),
            Predicate::Step(_) => &[State, Input, Reply, Nat, State],
            Predicate::Absent(_) => &[State, Input],
            Predicate::Guard => &[Bool],
        };
        budget.consume(atom.args.len())?;
        if atom.args.len() != sorts.len() {
            return Err(self.invalid(site));
        }
        for (arg, &sort) in atom.args.iter().zip(sorts) {
            budget.consume(arg.len())?;
            if arg.len() > MAX_DEPTH {
                return Err(Failure::ResourceExhausted);
            }
            if self.infer(vars, arg) != Some(sort) {
                return Err(self.invalid(site));
            }
        }
        Ok(())
    }

    fn validate(&self, budget: &mut Budget) -> Result<(), Failure> {
        let p = self.program;
        budget.names(
            p.relations.iter().map(|x| x.0.as_ref()),
            self.invalid(Site::Relations),
        )?;
        budget.names(
            p.flags.iter().map(|x| x.0.as_ref()),
            self.invalid(Site::Flags),
        )?;
        budget.names(
            p.clauses.iter().map(|c| c.label.as_ref()),
            self.invalid(Site::Clauses),
        )?;
        for (_, signature) in p.relations.iter() {
            budget.consume(signature.len())?;
        }
        if p.clauses.is_empty() {
            return Err(self.invalid(Site::Clauses));
        }
        for (i, clause) in p.clauses.iter().enumerate() {
            budget.consume(clause.binders.len())?;
            budget.consume(clause.body.len())?;
            if clause.binders.len() > MAX_DEPTH {
                return Err(Failure::ResourceExhausted);
            }
            let mut bound = [false; MAX_DEPTH];
            for (j, premise) in clause.body.iter().enumerate() {
                self.atom(&clause.binders, premise, Site::Body(i, j), budget)?;
                if premise.predicate != Predicate::Guard {
                    for arg in premise.args.iter() {
                        if let [Token::Var(slot)] = arg.as_ref() {
                            // The type check above verified the index in this clause.
                            bound[usize::from(*slot)] = true;
                        }
                    }
                }
            }
            if bound[..clause.binders.len()].contains(&false) {
                return Err(self.invalid(Site::Clause(i)));
            }
            self.atom(&clause.binders, &clause.head, Site::Head(i), budget)?;
        }
        budget.consume(p.variables.len())?;
        budget.consume(p.alarms.len())?;
        if p.alarms.is_empty() {
            return Err(self.invalid(Site::Query));
        }
        if p.variables.len() > MAX_DEPTH {
            return Err(Failure::ResourceExhausted);
        }
        let mut used = [false; MAX_DEPTH];
        for (i, atom) in p.alarms.iter().enumerate() {
            self.atom(&p.variables, atom, Site::Alarm(i), budget)?;
            for token in atom.args.iter().flat_map(|arg| arg.iter()) {
                if let Token::Var(slot) = token {
                    used[usize::from(*slot)] = true;
                }
            }
        }
        if used[..p.variables.len()].contains(&false) {
            return Err(self.invalid(Site::Query));
        }
        Ok(())
    }
}

fn same_atom(expected: &Atom, actual: &Atom, site: Site) -> Result<(), Failure> {
    if expected.predicate != actual.predicate || expected.args.len() != actual.args.len() {
        return Err(Failure::Mismatch {
            site,
            argument: None,
        });
    }
    for (index, (a, b)) in expected.args.iter().zip(actual.args.iter()).enumerate() {
        if a != b {
            return Err(Failure::Mismatch {
                site,
                argument: Some(index),
            });
        }
    }
    Ok(())
}

fn compare(a: &Program, b: &Program) -> Result<(), Failure> {
    let different = |site| Failure::Mismatch {
        site,
        argument: None,
    };
    if a.relations != b.relations {
        return Err(different(Site::Relations));
    }
    if a.flags != b.flags {
        return Err(different(Site::Flags));
    }
    if a.clauses.len() != b.clauses.len() {
        return Err(different(Site::Clauses));
    }
    for (i, (left, right)) in a.clauses.iter().zip(b.clauses.iter()).enumerate() {
        if left.label != right.label
            || left.binders != right.binders
            || left.body.len() != right.body.len()
        {
            return Err(different(Site::Clause(i)));
        }
        for (j, (x, y)) in left.body.iter().zip(right.body.iter()).enumerate() {
            same_atom(x, y, Site::Body(i, j))?;
        }
        same_atom(&left.head, &right.head, Site::Head(i))?;
    }
    if a.query != b.query || a.variables != b.variables || a.alarms.len() != b.alarms.len() {
        return Err(different(Site::Query));
    }
    for (j, (x, y)) in a.alarms.iter().zip(b.alarms.iter()).enumerate() {
        same_atom(x, y, Site::Alarm(j))?;
    }
    Ok(())
}

/// The reviewer fixes the first request before receiving the second. No source
/// derivation or independence of those inputs can be inferred by this API.
pub fn admit<'a>(approved: Request<'a>, submitted: Request<'_>) -> Result<Matched<'a>, Failure> {
    let tables =
        transition_table::compare(approved.tables, submitted.tables).map_err(
            |error| match error {
                transition_table::Failure::ResourceExhausted => Failure::ResourceExhausted,
                other => Failure::Tables(other),
            },
        )?;
    let left = tables.table(Side::Left);
    if left.states.len() != tables.table(Side::Right).states.len() {
        return Err(Failure::UnsupportedStateAlignment);
    }
    let mut budget = Budget {
        nodes: MAX_NODES,
        bytes: MAX_BYTES,
    };
    for (request, is_submission) in [(approved, false), (submitted, true)] {
        request.validate_symbols(is_submission, &mut budget)?;
        Scope {
            program: request.program,
            states: left.states.len(),
            inputs: left.inputs.len(),
            submitted: is_submission,
        }
        .validate(&mut budget)?;
    }
    for (site, same) in [
        (
            Site::Manifest,
            approved.source_manifest_sha256 == submitted.source_manifest_sha256,
        ),
        (Site::States, approved.states == submitted.states),
        (Site::Inputs, approved.inputs == submitted.inputs),
        (Site::Replies, approved.replies == submitted.replies),
    ] {
        if !same {
            return Err(Failure::Mismatch {
                site,
                argument: None,
            });
        }
    }
    compare(approved.program, submitted.program)?;
    Ok(Matched { tables, approved })
}
