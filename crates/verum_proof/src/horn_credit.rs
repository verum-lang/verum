//! Directed finite prefix queries over independently admitted machine pairs.
//!
//! The reviewer compiles the ordered plan and pins its exact terminal claim.
//! Use clause_intent::admit to compare the sender's full program, source
//! manifest and both complete tables before replay. Row order in a transition
//! relation is immaterial; order and multiplicity of plan occurrences are not.
//! Successful replay establishes one path, never absence of another path.
//! The source-to-table mapping, completeness of the owner's observation set
//! and selection of conditions remain external assumptions.
use crate::{
    admission::{MAX_BYTES, MAX_DEPTH, MAX_NODES},
    clause_intent::{Atom, Clause, Expression, Matched, Predicate, Program, Query, Sort, Token},
    ground::{self, Goal, Path},
    transition_table::Side,
};
use serde::Serialize;

pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum directed prefix credit v1");
    h.update(ground::checker_identity().as_bytes());
    h.update(include_bytes!("horn_credit.rs"));
    h.finalize()
}

#[derive(Debug, Clone, Copy)]
pub struct Operation<'a> {
    /// Exact index into the admitted input dictionary.
    pub input: u16,
    /// Optional postfix Bool expression. Slots 0..8 are left/right before,
    /// left/right after, prior signed debt, input, common reply, left/right cost.
    pub condition: Option<&'a [Token]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Claim {
    /// Execute a nonempty prefix even if some intermediate debt exceeds credit.
    Reach(usize),
    /// All earlier debts are within credit. The selected step exceeds it.
    FirstOver(usize),
    /// Every step of the entire fixed plan stays within credit.
    WithinPlan,
}

#[derive(Debug, Clone, Copy)]
pub struct Plan<'a> {
    pub operations: &'a [Operation<'a>],
    pub flags: &'a [(&'a str, bool)],
    pub initial: [u16; 2],
    pub credit: i64,
    /// Prefix lengths are one-based, not alphabet indices.
    pub claim: Claim,
    pub end: [u16; 2],
    pub debt: i64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    InvalidPlan,
    ResourceExhausted,
    DifferentProgram,
    WrongInitialState,
    Replay(ground::Failure),
}

#[derive(Debug)]
pub struct Prepared {
    program: Program,
    initial: [u16; 2],
    claim: Claim,
}

fn atom(predicate: Predicate, args: &[&[Token]]) -> Atom {
    Atom {
        predicate,
        args: args.iter().map(|s| Expression::from(*s)).collect(),
    }
}

/// Generate one relation for each plan position. Its sole producer consumes
/// precisely the preceding position. This binds even the unused suffix in
/// the reviewed program digest. No unbounded iteration or rule search occurs.
pub fn prepare(plan: Plan<'_>) -> Result<Prepared, Failure> {
    use Predicate::{Guard, Relation, Step};
    use Token::{Add, Eq, Input, Int, Le, Lt, OfNat, State, Sub, Var};
    let n = plan.operations.len();
    let through = match plan.claim {
        Claim::Reach(i) | Claim::FirstOver(i) => i,
        Claim::WithinPlan => n,
    };
    if through == 0 || through > n || plan.credit < 0 {
        return Err(Failure::InvalidPlan);
    }
    // Preflight before constructing the per-occurrence syntax. Each expanded
    // operation alone consumes at least 32 nodes in clause admission.
    if n > MAX_NODES / 32 || n > usize::from(u16::MAX) || plan.flags.len() > MAX_NODES {
        return Err(Failure::ResourceExhausted);
    }
    let mut nodes = MAX_NODES - n * 32;
    for op in plan.operations {
        if let Some(guard) = op.condition {
            if guard.len() > MAX_DEPTH {
                return Err(Failure::ResourceExhausted);
            }
            nodes = nodes
                .checked_sub(guard.len())
                .ok_or(Failure::ResourceExhausted)?;
        }
    }
    let mut bytes = MAX_BYTES;
    for (label, _) in plan.flags {
        bytes = bytes
            .checked_sub(label.len())
            .ok_or(Failure::ResourceExhausted)?;
    }
    let b = Int(plan.credit);
    let advance = [Var(4), Var(8), OfNat, Add, Var(7), OfNat, Sub];
    // The claim kind remains part of the reviewed program even when an
    // explicit condition has exactly the same formula as a credit guard.
    let start = match plan.claim {
        Claim::Reach(_) => "start_reach",
        Claim::FirstOver(_) => "start_first_over",
        Claim::WithinPlan => "start_within",
    };
    let seed = Clause {
        label: start.into(),
        binders: Box::new([]),
        body: Box::new([]),
        head: atom(
            Relation(0),
            &[
                &[State(plan.initial[0])],
                &[State(plan.initial[1])],
                &[Int(0)],
                &[b],
            ],
        ),
    };
    let steps = plan.operations.iter().enumerate().map(|(i, op)| {
        let mut body = vec![
            atom(Relation(i as u16), &[&[Var(0)], &[Var(1)], &[Var(4)], &[b]]),
            atom(
                Step(Side::Left),
                &[&[Var(0)], &[Var(5)], &[Var(6)], &[Var(7)], &[Var(2)]],
            ),
            atom(
                Step(Side::Right),
                &[&[Var(1)], &[Var(5)], &[Var(6)], &[Var(8)], &[Var(3)]],
            ),
            atom(Guard, &[&[Var(5), Input(op.input), Eq]]),
        ];
        if let Some(condition) = op.condition {
            body.push(atom(Guard, &[condition]));
        }
        let boundary = match plan.claim {
            Claim::WithinPlan | Claim::FirstOver(_)
                if i + 1 < through || plan.claim == Claim::WithinPlan =>
            {
                Some([advance.as_slice(), &[b, Le]].concat())
            }
            Claim::FirstOver(at) if i + 1 == at => {
                Some([&[b][..], advance.as_slice(), &[Lt]].concat())
            }
            _ => None,
        };
        if let Some(check) = boundary {
            body.push(atom(Guard, &[&check]));
        }
        Clause {
            label: format!("step{}", i + 1).into(),
            binders: Box::new([
                Sort::State,
                Sort::State,
                Sort::State,
                Sort::State,
                Sort::Int,
                Sort::Input,
                Sort::Reply,
                Sort::Nat,
                Sort::Nat,
            ]),
            body: body.into_boxed_slice(),
            head: atom(
                Relation((i + 1) as u16),
                &[&[Var(2)], &[Var(3)], &advance, &[b]],
            ),
        }
    });
    let program = Program {
        relations: (0..=n)
            .map(|i| {
                (
                    format!("position{i}").into_boxed_str(),
                    [Sort::State, Sort::State, Sort::Int, Sort::Int]
                        .as_slice()
                        .into(),
                )
            })
            .collect(),
        flags: plan
            .flags
            .iter()
            .map(|&(name, x)| (name.into(), x))
            .collect(),
        clauses: std::iter::once(seed).chain(steps).collect(),
        query: Query::ReachAlarm,
        variables: Box::new([]),
        alarms: Box::new([atom(
            Relation(through as u16),
            &[
                &[State(plan.end[0])],
                &[State(plan.end[1])],
                &[Int(plan.debt)],
                &[b],
            ],
        )]),
    };
    Ok(Prepared {
        program,
        initial: plan.initial,
        claim: plan.claim,
    })
}

impl Prepared {
    pub fn program(&self) -> &Program {
        &self.program
    }
    /// The caller supplies a Matched value from independently approved
    /// tables and manifest. The plan alone cannot authenticate either.
    /// No arithmetic is performed by this adapter. The checked ground
    /// evaluator validates both table rows, every condition, the signed
    /// recurrence, exact predecessor links, the terminal fact and input digest.
    pub fn replay(&self, matched: &Matched<'_>, path: Path<'_>) -> Result<Claim, Failure> {
        if matched.program() != &self.program {
            return Err(Failure::DifferentProgram);
        }
        for (side, id) in [Side::Left, Side::Right].into_iter().zip(self.initial) {
            let t = matched.tables().table(side);
            if t.states.get(usize::from(id)).copied() != Some(t.initial) {
                return Err(Failure::WrongInitialState);
            }
        }
        ground::replay(
            matched,
            Goal {
                alarm: 0,
                substitution: &[],
            },
            path,
        )
        .map_err(Failure::Replay)?;
        Ok(self.claim)
    }
}
