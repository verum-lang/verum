//! A selected direct rule over the two confirmed physical masks of a /2
//! goal. No search, alternative program, response or payment is admitted.
use crate::{
    paid_embedding_slots::Submission,
    paid_embedding_stable as stable, paid_embedding_stable_joint as link,
    paid_provenance::renaming::{self as model, Record},
};

pub mod receipt;

pub const PROFILE: &str = "verum-ascii-embedding-stable-rule/1";

/// The nested link already binds both the ordered roster and the chosen
/// pair and program via R, as well as the exact goal and two new scenes.
pub fn pin(link_pin: [u8; 32]) -> [u8; 32] {
    blake3::derive_key(PROFILE, &link_pin)
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    Link(link::Error),
    Limit,
    Ledger(model::Failure),
    Binding(usize),
}

pub struct Frozen<'a> {
    approved: [u8; 32],
    registered: [u8; 32],
    pair: usize,
    joint: link::Frozen<'a>,
    lessons: model::Frozen<'a>,
    program: usize,
    remaining: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    pub pin: [u8; 32],
    pub link: link::Checked,
    /// Checked physical Copy records in short, long order.
    pub copies: [Record<'a>; 2],
}

/// Verify the entire roster once and consume the selected pair from that
/// same preflight. Keep the original rule-only record budget.
pub fn freeze<'a>(
    registered: [u8; 32],
    approved: [u8; 32],
    registry: stable::Registry<'_>,
    entries: &[stable::Lessons<'a>],
    goal: link::Goal<'a>,
) -> Result<Frozen<'a>, Error> {
    let (joint, selected) = link::freeze_bound(
        registered,
        link::Expected::Rule(approved),
        registry,
        entries,
        goal,
    )
    .map_err(|e| match e {
        link::Error::Approval => Error::Approval,
        other => Error::Link(other),
    })?;
    Ok(Frozen {
        registered,
        pair: registry.pair,
        approved,
        joint,
        lessons: selected.lessons,
        program: registry.program,
        remaining: selected.rule_budget.ok_or(Error::Limit)?,
    })
}

impl<'a> Frozen<'a> {
    /// Reuse the matrix only if the submitted axes, scopes and cells match.
    /// The external approval and the rule ledger remain independent.
    pub fn with_prepared(mut self, prepared: &'a crate::paid_embedding_relation::Prepared<'a>) -> Self {
        self.joint.prepared = Some(prepared);
        self
    }
}

impl Frozen<'_> {
    /// The ledger pin is the independent rule approval, not the embedded
    /// anchor or joint pin. Use windows 2 then 3 and every physical record.
    pub fn verify<'a>(
        self,
        item: Submission<'_>,
        proof: link::Evidence<'_>,
        ledger: model::Evidence<'a>,
    ) -> Result<Checked<'a>, Error> {
        if ledger.pin != self.approved {
            return Err(Error::Approval);
        }
        let contacts = proof.joint.facts.contacts;
        self.remaining
            .checked_sub(contacts.len())
            .and_then(|n| n.checked_sub(proof.joint.rows.len()))
            .and_then(|n| n.checked_sub(ledger.records.len()))
            .ok_or(Error::Limit)?;
        // Extract only immutable scene references before consuming the one
        // token. No decoding, copying of fact strings or second joint replay.
        let g = self.joint.goal();
        let image = g.extension.embedding;
        let axes = [item.plan.left, item.plan.right];
        let scenes = [0, 1].map(|side| model::Scene {
            owner: axes[side].owner,
            facts: g.facts.sources[side].facts,
            question: axes[side].text,
            mask: g.extension.slot.masks[side],
        });
        let checked = self.joint.verify(item, proof).map_err(Error::Link)?;
        self.lessons
            .replay_selected(self.program, scenes, image, self.approved, ledger)
            .map_err(Error::Ledger)?;

        // The canonical ledger was checked in full, in window order. The
        // joint evidence established one pivot mention and a covering row on
        // each side. Bind both copies to those contacts, including the exact
        // question span and physical occurrence, before returning either.
        let pivot = checked.joint.facts.anchor.pivot;
        let mut copies = ledger
            .records
            .iter()
            .filter(|r| matches!(r, Record::Copy { .. }));
        let mut take = |side: usize| {
            let actual = *copies.next().ok_or(Error::Binding(side))?;
            let Record::Copy {
                slot,
                query,
                anchor,
                ..
            } = actual
            else {
                return Err(Error::Binding(side));
            };
            // Distinct covering rows would need distinct pivot mentions.
            // Thus the checked rows are exactly one per side, in order.
            let row = proof.joint.rows.get(side).ok_or(Error::Binding(side))?;
            let site = row
                .indices
                .get(pivot.mask_ranks[side])
                .and_then(|&i| contacts.get(i))
                .ok_or(Error::Binding(side))?;
            if slot != pivot.positions[side]
                || query != [pivot.image.left, pivot.image.right][side]
                || row.side != side
                || site.side != side
                || site.row != row.row
                || site.position != slot
                || site.query != query
                || site.mention != anchor
            {
                return Err(Error::Binding(side));
            }
            Ok(actual)
        };
        let pair = [take(0)?, take(1)?];
        if copies.next().is_some() {
            return Err(Error::Binding(1));
        }
        Ok(Checked {
            pin: self.approved,
            link: checked,
            copies: pair,
        })
    }
}
