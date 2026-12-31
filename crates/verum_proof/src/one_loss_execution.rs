//! Replay a journal against the exact finite one-loss tree fixed before trial.
//! An external reviewer retains the plan digest and the trial's original
//! world independently. This checks consistency, not publication time or an
//! actual channel. Offers expose no hidden world. No optimization or replanning.
use crate::one_loss::{Checked, Input, Node};
use blake3::Hasher;

/// BLAKE3 derive-key over the ordered typed table and tree. Lengths and
/// indices are u64 little-endian. Strings are byte-counted UTF-8. Flags
/// and node tags are single bytes. This is separate from the v1 wire ID.
pub fn plan_digest(checked: &Checked<'_>) -> [u8; 32] {
    fn index(h: &mut Hasher, i: usize) {
        h.update(&(i as u64).to_le_bytes());
    }
    fn text(h: &mut Hasher, s: &str) {
        index(h, s.len());
        h.update(s.as_bytes());
    }
    let mut h = Hasher::new_derive_key("Verum fixed-world one-loss execution v1");
    let table = checked.input();
    text(&mut h, table.scope);
    text(&mut h, table.session);
    h.update(&table.budget.to_le_bytes());
    index(&mut h, table.probes.len());
    for probe in table.probes {
        text(&mut h, probe.id);
        h.update(&probe.cost.to_le_bytes());
        // Checked rules out unknown availability.
        h.update(&[u8::from(probe.available == Some(true))]);
    }
    index(&mut h, table.worlds.len());
    for world in table.worlds {
        text(&mut h, world.id);
        text(&mut h, world.decision);
        for prediction in world.predictions {
            h.update(&[u8::from(prediction.is_some())]);
            if let Some(signal) = prediction {
                text(&mut h, signal);
            }
        }
    }
    h.update(&checked.worst_cost().to_le_bytes());
    index(&mut h, checked.nodes().len());
    for &node in checked.nodes() {
        match node {
            Node::Ask {
                probe,
                cost,
                branches,
                absent,
            } => {
                h.update(&[1]);
                index(&mut h, probe);
                h.update(&cost.to_le_bytes());
                index(&mut h, branches.len());
                for &(signal, child) in branches {
                    text(&mut h, signal);
                    index(&mut h, child);
                }
                // All child indices are strictly positive.
                index(&mut h, absent.unwrap_or(0));
            }
            Node::Decide { .. } => {
                // Checked uniquely fixes the ordered live IDs and decision
                // from this table and the incoming path. Avoid rehashing
                // potentially long world IDs once for every possible loss.
                h.update(&[0]);
            }
        }
    }
    *h.finalize().as_bytes()
}

#[derive(Debug, Clone, Copy)]
pub struct Approval<'a> {
    pub plan: [u8; 32],
    pub world: &'a str,
}

/// In a checked tree every non-root node has exactly one incoming edge.
/// Together with the plan digest, its index binds the whole observed prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Offer<'a> {
    pub plan: [u8; 32],
    pub node: usize,
    pub probe: &'a str,
    pub cost: u64,
}

#[derive(Debug, Clone, Copy)]
pub struct Entry<'a> {
    pub issued: Offer<'a>,
    /// None is a visible, paid loss. An unfinished prefix omits the entry.
    pub observed: Option<&'a str>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status<'a> {
    Pending(Offer<'a>),
    Determined(&'a str),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reason {
    Plan,
    World,
    AfterDecision,
    Prefix,
    Probe,
    Price,
    Observation,
    LossExceeded,
}

/// Zero-based rejected turn and the amount charged through that event.
/// A foreign offer is never charged. Once issued, even a second loss or a
/// reply inconsistent with the pinned world consumes the attempt.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Failure {
    pub at: usize,
    pub reason: Reason,
    pub spent: u64,
}

#[derive(Debug)]
pub struct Prefix<'a> {
    input: Input<'a>,
    nodes: &'a [Node<'a>],
    plan: [u8; 32],
    world: usize,
    node: usize,
    live: u128,
    used: u128,
    spent: u64,
    lost: bool,
}

impl<'a> Prefix<'a> {
    pub fn status(&self) -> Status<'a> {
        match self.nodes[self.node] {
            Node::Ask { probe, cost, .. } => Status::Pending(Offer {
                plan: self.plan,
                node: self.node,
                probe: self.input.probes[probe].id,
                cost,
            }),
            Node::Decide { decision, .. } => Status::Determined(decision),
        }
    }

    pub fn spent(&self) -> u64 {
        self.spent
    }

    pub fn remaining(&self) -> u64 {
        self.input.budget - self.spent
    }

    /// Bit positions follow the approved world order.
    pub fn live(&self) -> u128 {
        self.live
    }

    /// Bit positions follow the approved probe order.
    pub fn used(&self) -> u128 {
        self.used
    }

    pub fn loss_used(&self) -> bool {
        self.lost
    }

    /// Consume exactly the previously offered choice before inspecting its reply.
    pub fn advance(mut self, entry: Entry<'_>) -> Result<Self, Failure> {
        let at = self.used.count_ones() as usize;
        let fail = |reason, spent| Failure { at, reason, spent };
        let Node::Ask {
            probe,
            cost,
            branches,
            absent,
        } = self.nodes[self.node]
        else {
            return Err(fail(Reason::AfterDecision, self.spent));
        };
        let issued = entry.issued;
        if issued.plan != self.plan {
            return Err(fail(Reason::Plan, self.spent));
        }
        if issued.node != self.node {
            return Err(fail(Reason::Prefix, self.spent));
        }
        if issued.probe != self.input.probes[probe].id {
            return Err(fail(Reason::Probe, self.spent));
        }
        if issued.cost != cost {
            return Err(fail(Reason::Price, self.spent));
        }

        // Checked proved the budget and single-use condition for this path.
        self.spent += cost;
        self.used |= 1u128 << probe;
        self.node = if let Some(signal) = entry.observed {
            if self.input.worlds[self.world].predictions[probe] != Some(signal) {
                return Err(fail(Reason::Observation, self.spent));
            }
            for (i, world) in self.input.worlds.iter().enumerate() {
                if self.live & (1u128 << i) != 0 && world.predictions[probe] != Some(signal) {
                    self.live &= !(1u128 << i);
                }
            }
            branches
                .iter()
                .find(|(label, _)| *label == signal)
                .ok_or_else(|| fail(Reason::Observation, self.spent))?
                .1
        } else {
            self.lost = true;
            absent.ok_or_else(|| fail(Reason::LossExceeded, self.spent))?
        };
        Ok(self)
    }
}

/// Start with an empty slice to obtain the first offer, or replay any
/// recorded prefix. The journal's world ID must match the external trial.
/// Each accepted entry consumes a distinct probe, bounding the loop at
/// 128 accepted turns and at most one rejected turn, even at zero cost.
pub fn replay<'a>(
    approval: Approval<'_>,
    checked: &Checked<'a>,
    recorded_world: &str,
    entries: &[Entry<'_>],
) -> Result<Prefix<'a>, Failure> {
    let before = |reason| Failure {
        at: 0,
        reason,
        spent: 0,
    };
    if plan_digest(checked) != approval.plan {
        return Err(before(Reason::Plan));
    }
    let input = checked.input();
    let world = input
        .worlds
        .iter()
        .position(|w| w.id == approval.world)
        .filter(|&i| input.worlds[i].id == recorded_world)
        .ok_or_else(|| before(Reason::World))?;
    let mut prefix = Prefix {
        input,
        nodes: checked.nodes(),
        plan: approval.plan,
        world,
        node: 0,
        live: u128::MAX >> (u128::BITS as usize - input.worlds.len()),
        used: 0,
        spent: 0,
        lost: false,
    };
    for &entry in entries {
        prefix = prefix.advance(entry)?;
    }
    Ok(prefix)
}
