//! Source and joint packet codecs. Keep the submitted owner strings,
//! fields and row indices alive for one borrowed, independently approved goal.
//! Successful decoding alone never authorizes a copy.
use super::{credit_wire, embedding_anchor, wire};
use credit_wire::{Name, Reject, Result, Rows, hash};
use embedding_anchor::{Admission, Packet, file, header};
use serde::Deserialize;
use serde_json::{Value, json};
use std::ffi::OsStr;
use verum_proof::{
    admission::MAX_BYTES, paid_embedding_facts as facts, paid_embedding_joint as joint,
    paid_embedding_slots::Submission, paid_suffix::Span,
};
use wire::Object;

pub(super) fn identity() -> Result<Value> {
    let anchor = embedding_anchor::identity();
    let mut h = blake3::Hasher::new_derive_key("Verum ASCII embedding joint checker v2");
    for s in [
        joint::PROFILE,
        facts::PROFILE,
        anchor["checker"].as_str().ok_or(Reject::Malformed)?,
        include_str!("../paid-embedding-joint.rs"),
        include_str!("mod.rs"),
        include_str!("../../src/paid_domain.rs"),
        include_str!("../../src/paid_embedding_facts.rs"),
        include_str!("../../src/paid_embedding_joint.rs"),
    ] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    let checker = h.finalize().to_hex();
    Ok(json!({"profile":joint::PROFILE,"checker":checker.as_str(),
        "facts":{"profile":facts::PROFILE,"checker":checker.as_str()},"anchor":anchor}))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sources {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    anchor_blake3: Name,
    anchor_pin: Name,
    sources: [(Name, Name, bool); 2],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Contacts {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    sources_blake3: Name,
    approval: Name,
    anchor: Object<Packet>,
    contacts: ContactRows,
}

type EventRow = (usize, usize, usize, usize, Rows<usize, 128>);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RowsProof {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    approval: Name,
    facts: Object<Contacts>,
    rows: EventRows,
}

pub(super) type ContactRows = Rows<[usize; 7], 4096>;
pub(super) type EventRows = Rows<EventRow, 256>;

pub(super) fn contacts(data: &ContactRows) -> Result<Box<[facts::Contact]>> {
    Ok(data
        .get()?
        .iter()
        .map(|&[side, position, l, r, row, start, end]| facts::Contact {
            side,
            position,
            query: Span { start: l, end: r },
            row,
            mention: Span { start, end },
        })
        .collect::<Box<[_]>>())
}

pub(super) fn rows(data: &EventRows) -> Result<Box<[joint::Row<'_>]>> {
    data.get()?
        .iter()
        .map(|&(side, row, start, end, ref indices)| {
            Ok(joint::Row {
                side,
                row,
                event: Span { start, end },
                indices: indices.get()?,
            })
        })
        .collect::<Result<Box<[_]>>>()
}

pub(super) struct SourceFile<'a> {
    input: Admission<'a>,
    dp: &'a str,
    version: &'a Value,
    fields: [(Name, Name, bool); 2],
}

pub(super) fn sources<'a>(
    input: Admission<'a>,
    path: &OsStr,
    dp: &'a str,
    version: &'a Value,
) -> Result<SourceFile<'a>> {
    let raw = file(path, dp)?;
    let Object(d): Object<Sources> = serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
    header(&version["facts"], &d.profile, &d.checker, d.closed)?;
    let id = input.prior.slot.id;
    if d.id != id || d.anchor_blake3.as_ref() != input.hp {
        return Err(Reject::InputMismatch);
    }
    if hash(&d.anchor_pin)? != input.pin {
        return Err(Reject::ApprovalMismatch);
    }

    Ok(SourceFile {
        input,
        dp,
        version,
        fields: d.sources,
    })
}

pub(super) struct Bound<'a> {
    input: Admission<'a>,
    dp: &'a str,
    version: &'a Value,
    pub(super) prior: facts::Approval<'a>,
    pub(super) fp: [u8; 32],
    pub(super) jp: [u8; 32],
}

impl SourceFile<'_> {
    pub(super) fn bind(&self) -> std::result::Result<Bound<'_>, facts::Error> {
        let prior = facts::Approval {
            anchor_pin: self.input.pin,
            sources: self
                .fields
                .each_ref()
                .map(|(owner, facts, closed)| facts::Source {
                    owner,
                    facts,
                    closed: *closed,
                }),
        };
        let fp = prior.pin()?;
        Ok(Bound {
            input: self.input,
            dp: self.dp,
            version: self.version,
            prior,
            fp,
            jp: joint::pin(fp),
        })
    }
}

/// The caller selects the obligation before reading the packet. Neither
/// a missing rows field nor a successful facts replay can imply Joint.
#[derive(Clone, Copy)]
pub(super) enum Mode {
    Facts,
    Joint,
}

pub(super) enum Evidence<'a> {
    Facts(facts::Evidence<'a>),
    Joint(joint::Evidence<'a>),
}

impl Bound<'_> {
    /// Each consumer checks the owner policy at its original stage.
    /// Cross also excludes owners of the registered lessons.
    pub(super) fn owner_mismatch(&self, reused: impl Fn(&str) -> bool) -> Result<Option<usize>> {
        let plan = self.input.plan;
        for (side, axis) in [plan.left, plan.right].into_iter().enumerate() {
            if self.prior.sources[side].owner != axis.owner || reused(axis.owner) {
                return Ok(Some(side));
            }
            if self.prior.sources[side].facts.trim_ascii().is_empty()
                || !axis.text.trim_ascii_end().ends_with('?')
            {
                return Err(Reject::Unsupported);
            }
        }
        Ok(None)
    }

    /// Decode a full frame after external approval. Validate the two evidence
    /// headers against this very same input, then decode one anchor and path.
    pub(super) fn with_packet(
        &self,
        mode: Mode,
        raw: &[u8],
        finish: impl FnOnce(Submission<'_>, Evidence<'_>) -> Result<()>,
    ) -> Result<()> {
        if raw.len() > MAX_BYTES {
            return Err(Reject::ResourceExhausted);
        }
        let input = self.input;
        let (id, dp, fp, jp) = (input.prior.slot.id, self.dp, self.fp, self.jp);
        let version = self.version;
        let layer = &version["facts"];
        let anchor = &version["anchor"];
        let (packet, events) = if matches!(mode, Mode::Facts) {
            let Object(c): Object<Contacts> =
                serde_json::from_slice(raw).map_err(|_| Reject::Malformed)?;
            (c, None)
        } else {
            let Object(j): Object<RowsProof> =
                serde_json::from_slice(raw).map_err(|_| Reject::Malformed)?;
            header(version, &j.profile, &j.checker, j.closed)?;
            if j.id != id || hash(&j.approval)? != jp {
                return Err(Reject::InputMismatch);
            }
            (j.facts.0, Some(j.rows))
        };
        header(layer, &packet.profile, &packet.checker, packet.closed)?;
        if packet.id != id || packet.sources_blake3.as_ref() != dp || hash(&packet.approval)? != fp
        {
            return Err(Reject::InputMismatch);
        }

        let records = contacts(&packet.contacts)?;
        input.with_packet(anchor, packet.anchor.0, |item, claims| {
            let evidence = facts::Evidence {
                pin: fp,
                closed: true,
                contacts: &records,
                anchor: claims,
            };

            if let Some(events) = events {
                let entries = rows(&events)?;
                let complete = joint::Evidence {
                    pin: jp,
                    closed: true,
                    facts: evidence,
                    rows: &entries,
                };

                finish(item, Evidence::Joint(complete))
            } else {
                finish(item, Evidence::Facts(evidence))
            }
        })
    }
}

pub(super) fn reject_facts(out: &mut Value, err: facts::Error) {
    use facts::Error::*;
    let (reason, site) = match err {
        Anchor(e) => return embedding_anchor::fail_anchor(out, e),
        Approval => ("approval_mismatch", Value::Null),
        OpenSource(side) => ("open_source", json!({"side":side})),
        OpenEvidence => ("incomplete", Value::Null),
        Limit => ("resource_exhausted", Value::Null),
        Unsupported => ("unsupported", Value::Null),
        Owner(side) => ("owner_mismatch", json!({"side":side})),
        Mask { side, position } => ("mask_mismatch", json!({"side":side,"position":position})),
        Missing(i) => ("missing_contact", json!({"contact":i})),
        Mismatch(i) => ("contact_mismatch", json!({"contact":i})),
        Extra(i) => ("extra_contact", json!({"contact":i})),
    };
    out["reason"] = json!(reason);
    if !site.is_null() {
        out["site"] = site;
    }
}

pub(super) fn reject_joint(out: &mut Value, err: joint::Error) {
    use joint::Error::*;
    let (reason, site) = match err {
        Facts(e) => return reject_facts(out, e),
        Approval => ("approval_mismatch", Value::Null),
        Open => ("incomplete", Value::Null),
        Limit => ("resource_exhausted", Value::Null),
        Order(i) => ("row_order", json!({"index":i})),
        Missing { side, row } => ("missing_row", json!({"side":side,"row":row})),
        Extra(i) => ("extra_row", json!({"index":i})),
        Event(i) => ("event_mismatch", json!({"index":i})),
        Length(i) => ("row_length", json!({"index":i})),
        Address { index, rank } => ("row_address", json!({"index":index,"rank":rank})),
    };
    out["reason"] = json!(reason);
    if !site.is_null() {
        out["site"] = site;
    }
}
