//! Replay a finite, adaptive strategy with at most one visible lost reply.
//! The reviewer fixes the complete ordered table, including prices, physical
//! decision IDs and scope, before receiving a tree. A world stays fixed.
//! Success certifies the offered strategy and its worst cost. Optimality,
//! extraction, real channels and native proof terms are outside this scope.
//! An open inventory or unknown availability gives Unknown (Failure::Open).
//! No failure, including resource exhaustion, establishes impossibility.
use crate::admission::{MAX_BYTES, MAX_NODES};

const WIDTH: usize = u128::BITS as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Probe<'a> {
    pub id: &'a str,
    /// Exact nonnegative units. A free attempt still consumes this probe.
    pub cost: u64,
    pub available: Option<bool>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct World<'a> {
    pub id: &'a str,
    pub decision: &'a str,
    /// One entry per probe in source order. None is an unknown forecast.
    pub predictions: &'a [Option<&'a str>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Input<'a> {
    /// Exact observation manifest and revision approved by the reviewer.
    pub scope: &'a str,
    pub session: &'a str,
    pub budget: u64,
    pub probes: &'a [Probe<'a>],
    pub worlds: &'a [World<'a>],
}

pub enum Goal<'a> {
    Closed(Input<'a>),
    Open,
    Universal,
}

/// Flat tree, root at index 0. Each child has one parent and a larger
/// index. A branch is identified by the complete observed reply.
#[derive(Clone, Copy, Debug)]
pub enum Node<'a> {
    Ask {
        /// Zero-based index in the receiver's ordered list of probes.
        probe: usize,
        cost: u64,
        branches: &'a [(&'a str, usize)],
        /// The paid loss continuation, exactly while a loss remains possible.
        absent: Option<usize>,
    },
    Decide {
        decision: &'a str,
        /// Every remaining world ID in the original order.
        worlds: &'a [&'a str],
    },
}

pub struct Evidence<'a> {
    pub input: Input<'a>,
    pub nodes: &'a [Node<'a>],
    pub worst_cost: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Open,
    Unsupported,
    ResourceExhausted,
    InvalidScope,
    InputMismatch,
    Tree(usize),
    Decision(usize),
    Unavailable(usize),
    Repeated(usize),
    Price(usize),
    OverBudget(usize),
    UnknownForecast { node: usize, world: usize },
    Branches(usize),
    Loss(usize),
    WorstCost,
}

#[derive(Debug)]
pub struct Checked<'a> {
    input: Input<'a>,
    nodes: &'a [Node<'a>],
    worst_cost: u64,
    histories: usize,
}

impl<'a> Checked<'a> {
    pub fn input(&self) -> Input<'a> {
        self.input
    }
    pub fn nodes(&self) -> &'a [Node<'a>] {
        self.nodes
    }
    pub fn worst_cost(&self) -> u64 {
        self.worst_cost
    }
    /// Reachable (fixed world, loss schedule) pairs through identification.
    pub fn histories(&self) -> usize {
        self.histories
    }
}

fn debit(left: &mut usize, n: usize) -> Result<(), Failure> {
    *left = left.checked_sub(n).ok_or(Failure::ResourceExhausted)?;
    Ok(())
}

impl Input<'_> {
    fn validate(self) -> Result<(), Failure> {
        if self.worlds.len() > WIDTH || self.probes.len() > WIDTH {
            return Err(Failure::ResourceExhausted);
        }
        if self.scope.is_empty() || self.session.is_empty() || self.worlds.is_empty() {
            return Err(Failure::InvalidScope);
        }
        let mut bytes = MAX_BYTES;
        debit(&mut bytes, self.scope.len())?;
        debit(&mut bytes, self.session.len())?;
        for (i, p) in self.probes.iter().enumerate() {
            debit(&mut bytes, p.id.len())?;
            if p.id.is_empty() || self.probes[..i].iter().any(|q| p.id == q.id) {
                return Err(Failure::InvalidScope);
            }
            if p.available.is_none() {
                return Err(Failure::Open);
            }
        }
        for (i, w) in self.worlds.iter().enumerate() {
            debit(&mut bytes, w.id.len())?;
            debit(&mut bytes, w.decision.len())?;
            if w.id.is_empty()
                || w.decision.is_empty()
                || w.predictions.len() != self.probes.len()
                || self.worlds[..i].iter().any(|v| w.id == v.id)
            {
                return Err(Failure::InvalidScope);
            }
            for signal in w.predictions.iter().flatten() {
                debit(&mut bytes, signal.len())?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct State {
    live: u128,
    used: u128,
    spent: u64,
    loss_left: bool,
}

fn members(mut mask: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

/// Up to 128 probes and 128 nonempty world rows. Charge all submitted
/// nodes, live memberships and branch scans against the work allowance.
pub fn replay<'a>(goal: Goal<'a>, offered: &Evidence<'a>) -> Result<Checked<'a>, Failure> {
    let input = match goal {
        Goal::Closed(input) => input,
        Goal::Open => return Err(Failure::Open),
        Goal::Universal => return Err(Failure::Unsupported),
    };
    input.validate()?;
    if input != offered.input {
        return Err(Failure::InputMismatch);
    }

    let mut work = MAX_NODES;
    let mut bytes = MAX_BYTES;
    debit(&mut work, offered.nodes.len())?;
    let mut pending: Box<[Option<State>]> = (0..offered.nodes.len()).map(|_| None).collect();
    *pending.first_mut().ok_or(Failure::Tree(0))? = Some(State {
        live: u128::MAX >> (WIDTH - input.worlds.len()),
        used: 0,
        spent: 0,
        loss_left: true,
    });
    let mut worst = 0;
    let mut histories = 0;
    for (i, &node) in offered.nodes.iter().enumerate() {
        let state = pending[i].take().ok_or(Failure::Tree(i))?;
        let count = state.live.count_ones() as usize;
        debit(&mut work, count)?;
        let first = input.worlds[state.live.trailing_zeros() as usize].decision;
        let mut determined = true;
        for w in members(state.live) {
            debit(&mut bytes, input.worlds[w].decision.len())?;
            determined &= input.worlds[w].decision == first;
        }
        let (probe, cost, branches, absent) = match node {
            Node::Decide { decision, worlds } => {
                let ids = members(state.live).map(|w| input.worlds[w].id);
                if !determined || decision != first || !ids.eq(worlds.iter().copied()) {
                    return Err(Failure::Decision(i));
                }
                histories += count;
                worst = worst.max(state.spent);
                continue;
            }
            Node::Ask {
                probe,
                cost,
                branches,
                absent,
            } => (probe, cost, branches, absent),
        };
        if determined {
            return Err(Failure::Decision(i));
        }
        let p = input
            .probes
            .get(probe)
            .filter(|p| p.available == Some(true))
            .ok_or(Failure::Unavailable(i))?;
        if state.used & (1 << probe) != 0 {
            return Err(Failure::Repeated(i));
        }
        if cost != p.cost {
            return Err(Failure::Price(i));
        }
        if cost > input.budget - state.spent {
            return Err(Failure::OverBudget(i));
        }
        if state.loss_left != absent.is_some() {
            return Err(Failure::Loss(i));
        }
        if branches.is_empty() || branches.len() > count {
            return Err(Failure::Branches(i));
        }

        // Derive cells from live rows only. Equal observations have one
        // continuation. An extra or duplicate label leaves an empty cell.
        let mut cells = [0u128; WIDTH];
        for w in members(state.live) {
            let signal = input.worlds[w].predictions[probe]
                .ok_or(Failure::UnknownForecast { node: i, world: w })?;
            debit(&mut work, branches.len())?;
            debit(&mut bytes, signal.len().saturating_mul(branches.len()))?;
            let j = branches
                .iter()
                .position(|&(s, _)| s == signal)
                .ok_or(Failure::Branches(i))?;
            cells[j] |= 1 << w;
        }

        // One charge and one consumed ID on every continuation. A visible
        // loss conveys no information about the actual world.
        let next = State {
            used: state.used | (1 << probe),
            spent: state.spent + cost,
            ..state
        };
        let mut send = |child: usize, state: State| -> Result<(), Failure> {
            let slot = pending
                .get_mut(child)
                .filter(|s| child > i && s.is_none())
                .ok_or(Failure::Tree(i))?;
            *slot = Some(state);
            Ok(())
        };
        for (&(_, child), &live) in branches.iter().zip(&cells) {
            if live == 0 {
                return Err(Failure::Branches(i));
            }
            send(child, State { live, ..next })?;
        }
        if let Some(child) = absent {
            send(
                child,
                State {
                    loss_left: false,
                    ..next
                },
            )?;
        }
    }
    if offered.worst_cost != worst {
        return Err(Failure::WorstCost);
    }
    Ok(Checked {
        input,
        nodes: offered.nodes,
        worst_cost: worst,
        histories,
    })
}
