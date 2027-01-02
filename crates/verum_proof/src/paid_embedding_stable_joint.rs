//! Bind stable lesson support to two independently approved fact fields.
//! Both full masks must occur jointly, each in its own scene. Require a
//! single physical pivot mention per side, even counting incomplete rows.
//! This says nothing about which rule would copy a word or about its value.
use crate::{
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_facts as facts, paid_embedding_joint as joint, paid_embedding_slots::Submission,
    paid_embedding_stable as stable, paid_embedding_support as support,
};

pub const PROFILE: &str = "verum-ascii-embedding-stable-joint/1";

/// Register the ordered pair of typed judgments before seeing paths.
/// Each component commits independently to the very same anchor.
pub fn pin(goal: [u8; 32], joint: [u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&goal);
    h.update(&joint);
    h.finalize().into()
}

#[derive(Clone, Copy)]
pub struct Goal<'a> {
    pub selection: anchor::Approval<'a>,
    pub extension: ext::Approval<'a>,
    pub facts: facts::Approval<'a>,
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    pub joint: joint::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    Support(stable::Error),
    Facts(facts::Error),
    Owner(usize),
    Joint(joint::Error),
    /// Returned only for complete, independently verified evidence. Retain
    /// both counts even when the other side lacks a covering row.
    Split {
        coverage: [joint::Coverage; 2],
        mentions: [usize; 2],
    },
    AmbiguousPivot {
        mentions: [usize; 2],
    },
}

pub struct Frozen<'a> {
    approved: [u8; 32],
    joint: [u8; 32],
    goal: Goal<'a>,
    pub(crate) prepared: Option<&'a crate::paid_embedding_relation::Prepared<'a>>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub joint: joint::Checked,
}

/// The registrar provides R and pin(G, JPIN), never a claimed prior result.
/// No new paths, row counts or selected mentions enter this step.
pub fn freeze<'a>(
    registered: [u8; 32],
    approved: [u8; 32],
    registry: stable::Registry<'_>,
    entries: &[stable::Lessons<'_>],
    goal: Goal<'a>,
) -> Result<Frozen<'a>, Error> {
    freeze_bound(
        registered,
        Expected::Joint(approved),
        registry,
        entries,
        goal,
    )
    .map(|(frozen, _)| frozen)
}

// Only these two existing obligations can authorize this token. In
// particular, no caller supplies a function to validate its own approval.
pub(crate) enum Expected {
    Joint([u8; 32]),
    Rule([u8; 32]),
}

pub(crate) fn freeze_bound<'a, 'l>(
    registered: [u8; 32],
    expected: Expected,
    registry: stable::Registry<'_>,
    entries: &[stable::Lessons<'l>],
    goal: Goal<'a>,
) -> Result<(Frozen<'a>, support::Selected<'l>), Error> {
    let gp = stable::pin(registered, goal.facts.anchor_pin);
    let jp = joint::pin(goal.facts.pin().map_err(Error::Facts)?);
    let approved = pin(gp, jp);
    let authorized = match expected {
        Expected::Joint(p) => approved == p,
        Expected::Rule(p) => crate::paid_embedding_stable_rule::pin(approved) == p,
    };
    if !authorized {
        return Err(Error::Approval);
    }
    // This checks R, G, the actual APIN, the complete roster and the
    // unique support. Keep those same immutable arguments for joint replay.
    let (_, selected) = support::stable_preflight(
        registered,
        gp,
        registry,
        entries,
        goal.selection,
        goal.extension,
    )
    .map_err(Error::Support)?;
    for (side, source) in goal.facts.sources.iter().enumerate() {
        // Keep empty fields out of the typed token just as joint --freeze
        // does. Only replay establishes the actual rows and their coverage.
        if source.facts.trim_ascii().is_empty() {
            return Err(Error::Facts(facts::Error::Unsupported));
        }
        if source.owner.trim_ascii().is_empty()
            || (side == 1 && source.owner == goal.facts.sources[0].owner)
            || entries
                .iter()
                .any(|e| e.pair.lessons.iter().any(|l| l.owner == source.owner))
        {
            return Err(Error::Owner(side));
        }
    }
    Ok((
        Frozen {
            approved,
            joint: jp,
            goal,
            prepared: None,
        },
        selected,
    ))
}

impl<'a> Frozen<'a> {
    pub(crate) fn goal(&self) -> &Goal<'a> {
        &self.goal
    }

    pub fn verify(self, item: Submission<'_>, proof: Evidence<'_>) -> Result<Checked, Error> {
        if proof.pin != self.approved {
            return Err(Error::Approval);
        }
        let goal = self.goal;
        // A single anchor and path. joint::verify includes facts::verify_in,
        // which already checks both the entire anchor and the ASCII class
        // separation required by stable::Frozen::verify on this submission.
        let checked = joint::verify_with(
            self.joint,
            goal.facts,
            goal.selection,
            goal.extension,
            item,
            proof.joint,
            self.prepared,
        )
        .map_err(Error::Joint)?;
        let mentions = checked.facts.pivot_mentions;
        if checked.coverage.contains(&joint::Coverage::Split) {
            return Err(Error::Split {
                coverage: checked.coverage,
                mentions,
            });
        }
        // The selected pivot belongs to each covered mask. One distinct
        // mention per side is therefore the only admissible cardinality.
        if mentions != [1, 1] {
            return Err(Error::AmbiguousPivot { mentions });
        }
        Ok(Checked {
            pin: self.approved,
            joint: checked,
        })
    }
}
