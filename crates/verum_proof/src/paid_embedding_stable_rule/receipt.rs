//! Exact read-only projection of a successful typed rule replay. A public
//! Checked value is never an input. This is not a receipt for an action.
use super::{Checked, Frozen, PROFILE, Record, Submission, link, model, stable};
use serde_json::{Value, json};

/// Limit includes the final LF. All strings were bounded by the native
/// replay (two owner IDs, program IDs and copied ASCII words).
pub const MAX_BYTES: usize = 65_536;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Rule(super::Error),
    Encoding,
    Limit,
    Mismatch,
}

/// Regenerate this object locally from the independently approved inputs.
/// No wire parser, imported Checked or self-asserted success is accepted.
#[derive(Debug)]
pub struct Receipt<'a> {
    checked: Checked<'a>,
    packet: Box<[u8]>,
}

impl<'a> Receipt<'a> {
    pub fn as_bytes(&self) -> &[u8] {
        &self.packet
    }

    /// Supply the entire bounded file, including LF, after definite EOF.
    pub fn confirm(self, received: &[u8]) -> Result<Checked<'a>, Error> {
        if received.len() > MAX_BYTES {
            return Err(Error::Limit);
        }
        if received != self.as_bytes() {
            return Err(Error::Mismatch);
        }
        Ok(self.checked)
    }
}

fn hex(x: [u8; 32]) -> Box<str> {
    blake3::Hash::from(x).to_hex().as_str().into()
}

impl Frozen<'_> {
    /// Consume exactly one frozen goal. Generate no packet on a refusal,
    /// including an absent row or multiple pivot mentions in different rows.
    pub fn verify_with_receipt<'a>(
        self,
        item: Submission<'_>,
        proof: link::Evidence<'_>,
        ledger: model::Evidence<'a>,
    ) -> Result<Receipt<'a>, Error> {
        let (registry, pair, program) = (self.registered, self.pair, self.program);
        let goal = *self.joint.goal();
        let checked = self.verify(item, proof, ledger).map_err(Error::Rule)?;
        let joint = &checked.link.joint;
        let facts = &joint.facts;
        let anchor = &facts.anchor;
        let slot = goal.extension.slot;
        let site = |side: usize| -> Result<Value, Error> {
            let Record::Copy {
                program,
                slot,
                query,
                anchor: mention,
                source,
                value,
            } = checked.copies[side]
            else {
                return Err(Error::Encoding);
            };
            let row = proof.joint.rows.get(side).ok_or(Error::Encoding)?;
            let rank = anchor.pivot.mask_ranks[side];
            let contact = row.indices.get(rank).ok_or(Error::Encoding)?;
            Ok(json!({
                "window": side + 2, "owner": goal.facts.sources[side].owner,
                "row": row.row, "event": [row.event.start, row.event.end],
                "program": program, "slot": slot, "mask_rank": rank, "contact": contact,
                "query": [query.start, query.end], "anchor": [mention.start, mention.end],
                "source": [source.start, source.end], "value": value,
            }))
        };
        let copies = [site(0)?, site(1)?];
        let mut data = json!({
            "profile": PROFILE, "format": 1, "outcome": "checked_rule_copies",
            "registry_pin": hex(registry), "pair": pair, "program": program,
            "goal_pin": hex(stable::pin(registry, anchor.pin)),
            "rule_pin": hex(checked.pin), "link_pin": hex(checked.link.pin),
            "joint_pin": hex(joint.pin), "facts_pin": hex(facts.pin),
            "anchor_pin": hex(anchor.pin), "extension_pin": hex(anchor.extension.pin),
            "id": slot.id, "root": hex(slot.root), "files": [hex(slot.ppin), hex(slot.spin)],
            "steps": anchor.extension.embedding.steps, "embedding": goal.extension.embedding,
            "inserted": &anchor.extension.inserted, "slots": goal.selection.slots,
            "pivot": goal.selection.pivot, "contacts": facts.contacts,
            "pivot_mentions": facts.pivot_mentions, "copies": copies,
        });
        // Stable even if the host enables serde_json's preserve_order.
        data.sort_all_objects();
        let mut packet = serde_json::to_vec(&data).map_err(|_| Error::Encoding)?;
        packet.push(b'\n');
        if packet.len() > MAX_BYTES {
            return Err(Error::Limit);
        }
        Ok(Receipt {
            checked,
            packet: packet.into_boxed_slice(),
        })
    }
}
