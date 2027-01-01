//! One independently selected direct rule, two observed question widths.
//! Extends equal-width registration only over a complete, unique joint replay.
//! No extrapolation to other widths, program search, observation or payment.
use crate::{
    paid_embedding_anchor as anchor, paid_embedding_equal as equal,
    paid_embedding_extension as ext, paid_embedding_facts as facts, paid_embedding_joint as joint,
    paid_embedding_slots::Submission,
    paid_provenance::renaming::{self as model, Atom, Record},
};

pub const PROFILE: &str = "verum-ascii-embedding-cross/1";

/// First registration, before the scenes. The index names an entry in the
/// complete ordered program roster covered by the equal-width lesson pin.
pub fn choice(equal_pin: [u8; 32], program: usize) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&[0]);
    h.update(&equal_pin);
    h.update(&(program as u64).to_le_bytes());
    h.finalize().into()
}

/// Second registration, before replay. The joint pin commits to both scenes,
/// all question and file pins, masks, projected positions, slots and pivot.
pub fn pin(choice: [u8; 32], joint_pin: [u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&[1]);
    h.update(&choice);
    h.update(&joint_pin);
    h.finalize().into()
}

#[derive(Clone, Copy)]
pub struct Goal<'a> {
    pub pair: model::Pair<'a>,
    pub program: usize,
    pub prior: facts::Approval<'a>,
    pub selection: anchor::Approval<'a>,
    pub extension: ext::Approval<'a>,
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub seeds: equal::Evidence<'a>,
    pub joint: joint::Evidence<'a>,
    /// Exact row-major ledger, pinned by pin(choice(...), joint_pin).
    /// Windows 2 and 3 are short and long. Include all rows and contacts,
    /// then every physical Copy of the selected rule within each row.
    pub ledger: model::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    Equal(equal::Error),
    Program,
    Joint(joint::Error),
    Owner(usize),
    Split(usize),
    Slots,
    Pivot,
    Pattern(usize),
    Ledger(model::Failure),
    Ambiguous(usize),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    pub pin: [u8; 32],
    pub joint: joint::Checked,
    /// Exactly one checked Record::Copy per side, short then long.
    pub copies: [Record<'a>; 2],
}

/// Both subproofs are replayed here. The registrar is responsible for
/// authenticating the two stages and decoding the pinned files consistently.
pub fn verify<'a>(
    approved: [u8; 32],
    goal: Goal<'_>,
    item: Submission<'_>,
    evidence: Evidence<'a>,
) -> Result<Checked<'a>, Error> {
    let ep = equal::pin(evidence.seeds.lessons.pin);
    let jp = evidence.joint.pin;
    if pin(choice(ep, goal.program), jp) != approved || evidence.ledger.pin != approved {
        return Err(Error::Approval);
    }
    let frozen = equal::verify(ep, goal.pair, evidence.seeds).map_err(Error::Equal)?;
    let pivot = evidence
        .seeds
        .pivots
        .get(goal.program)
        .ok_or(Error::Program)?;
    let joint = joint::verify(
        jp,
        goal.prior,
        goal.selection,
        goal.extension,
        item,
        evidence.joint,
    )
    .map_err(Error::Joint)?;

    // The same physical lid can have a different rank in a larger slot list.
    // Require both the complete original list and the selected rule's rank.
    if goal.selection.slots != goal.pair.slots {
        return Err(Error::Slots);
    }
    if goal.selection.pivot != pivot.rank || joint.facts.anchor.pivot.positions[0] != pivot.position
    {
        return Err(Error::Pivot);
    }
    let x = goal.extension;
    if x.pattern.len() != goal.pair.pattern.len() {
        return Err(Error::Pattern(x.pattern.len().min(goal.pair.pattern.len())));
    }
    // Restrict changes to precisely the registered singleton variables.
    // Extension already rules out insertions aliasing a retained word.
    for (i, (&a, &b)) in goal.pair.pattern.iter().zip(x.pattern).enumerate() {
        match (a, b) {
            (Atom::Literal(l), Atom::Literal(r)) if l.eq_ignore_ascii_case(r) => {}
            (Atom::Variable(l), Atom::Variable(r)) if l == i && r == i => {}
            _ => return Err(Error::Pattern(i)),
        }
    }
    let axes = [item.plan.left, item.plan.right];
    let scenes = [0, 1].map(|i| model::Scene {
        owner: axes[i].owner,
        facts: goal.prior.sources[i].facts,
        question: axes[i].text,
        mask: x.slot.masks[i],
    });
    for (i, scene) in scenes.iter().enumerate() {
        if (i == 1 && scene.owner == scenes[0].owner)
            || goal.pair.lessons.iter().any(|l| l.owner == scene.owner)
        {
            return Err(Error::Owner(i));
        }
        if joint.coverage[i] == joint::Coverage::Split {
            return Err(Error::Split(i));
        }
    }
    frozen
        .replay_selected(goal.program, scenes, x.embedding, approved, evidence.ledger)
        .map_err(Error::Ledger)?;

    // The ordinary ledger permits a common source reached from two anchors.
    // Require anchor uniqueness here, only after checking the complete ledger.
    let mut copies = [None; 2];
    let mut side = 0;
    for &record in evidence.ledger.records {
        match record {
            Record::Row { window: 2, .. } => side = 0,
            Record::Row { window: 3, .. } => side = 1,
            Record::Row { .. } => return Err(Error::Ledger(model::Failure::Unsupported)),
            Record::Contact { .. } => {}
            Record::Copy { .. } => {
                if copies[side].replace(record).is_some() {
                    return Err(Error::Ambiguous(side));
                }
            }
        }
    }
    Ok(Checked {
        pin: approved,
        joint,
        copies: [
            copies[0].ok_or(Error::Split(0))?,
            copies[1].ok_or(Error::Split(1))?,
        ],
    })
}
