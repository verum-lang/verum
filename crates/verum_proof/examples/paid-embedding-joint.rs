//! Register both source fields before evidence. Verify all contacts alone,
//! or also the complete list of rows with sufficient physical multiplicity.
//! No inference about the selected program, answer or actual execution.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
mod embedding_anchor;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use embedding_anchor::{Admission, Packet, file, header, output, with_registration};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{env, ffi::OsString, io, process::ExitCode};
use verum_proof::{
    paid_embedding_facts as facts, paid_embedding_joint as joint, paid_suffix::Span,
};
use wire::Object;

fn identity() -> Result<Value> {
    let anchor = embedding_anchor::identity();
    let mut h = blake3::Hasher::new_derive_key("Verum ASCII embedding joint checker v1");
    for s in [
        joint::PROFILE,
        facts::PROFILE,
        anchor["checker"].as_str().ok_or(Reject::Malformed)?,
        include_str!("paid-embedding-joint.rs"),
        include_str!("../src/paid_domain.rs"),
        include_str!("../src/paid_embedding_facts.rs"),
        include_str!("../src/paid_embedding_joint.rs"),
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
    contacts: Rows<[usize; 7], 4096>,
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
    rows: Rows<EventRow, 256>,
}

fn reject_facts(out: &mut Value, err: facts::Error) {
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

fn reject_joint(out: &mut Value, err: joint::Error) {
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

fn run(args: &[OsString], version: &Value, out: &mut Value) -> Result<()> {
    let anchor = &version["anchor"];
    let layer = &version["facts"];
    with_registration(args, anchor, out, |input: Admission<'_>, out| {
        out["stage"] = json!("sources");
        let dp = args[8].to_str().ok_or(Reject::Malformed)?;
        let raw = file(&args[7], dp)?;
        let Object(d): Object<Sources> =
            serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
        header(layer, &d.profile, &d.checker, d.closed)?;
        let id = input.prior.slot.id;
        if d.id != id || d.anchor_blake3.as_ref() != input.hp {
            return Err(Reject::InputMismatch);
        }
        if hash(&d.anchor_pin)? != input.pin {
            return Err(Reject::ApprovalMismatch);
        }
        let prior = facts::Approval {
            anchor_pin: input.pin,
            sources: d
                .sources
                .each_ref()
                .map(|(owner, facts, closed)| facts::Source {
                    owner,
                    facts,
                    closed: *closed,
                }),
        };
        let fp = match prior.pin() {
            Ok(pin) => pin,
            Err(e) => {
                reject_facts(out, e);
                return Ok(());
            }
        };
        for (side, axis) in [input.plan.left, input.plan.right].into_iter().enumerate() {
            if prior.sources[side].owner != axis.owner {
                reject_facts(out, facts::Error::Owner(side));
                return Ok(());
            }
            if prior.sources[side].facts.trim_ascii().is_empty()
                || !axis.text.trim_ascii_end().ends_with('?')
            {
                return Err(Reject::Unsupported);
            }
        }
        let jp = joint::pin(fp);
        let facts_only = args[0] == "--replay-facts";
        let expected = if facts_only { fp } else { jp };
        if args[0] != "--freeze" && hash(args[9].to_str().ok_or(Reject::Malformed)?)? != expected {
            return Err(Reject::ApprovalMismatch);
        }
        input.describe(out);
        out["anchor_pin"] = json!(d.anchor_pin);
        out["sources_blake3"] = json!(dp);
        out["facts_pin"] = json!(blake3::Hash::from_bytes(fp).to_hex().as_str());
        out["approval"] = json!(blake3::Hash::from_bytes(expected).to_hex().as_str());
        if args[0] == "--freeze" {
            out["outcome"] = json!("frozen");
            return Ok(());
        }
        out["stage"] = json!("evidence");
        let mut digest = None;
        let raw = frame(io::stdin().lock(), &mut digest)?;
        out["evidence_blake3"] = json!(digest);
        let (contacts, rows) = if facts_only {
            let Object(c): Object<Contacts> =
                serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
            (c, None)
        } else {
            let Object(j): Object<RowsProof> =
                serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
            header(version, &j.profile, &j.checker, j.closed)?;
            if j.id != id || hash(&j.approval)? != jp {
                return Err(Reject::InputMismatch);
            }
            (j.facts.0, Some(j.rows))
        };
        header(layer, &contacts.profile, &contacts.checker, contacts.closed)?;
        if contacts.id != id
            || contacts.sources_blake3.as_ref() != dp
            || hash(&contacts.approval)? != fp
        {
            return Err(Reject::InputMismatch);
        }
        let records = contacts
            .contacts
            .get()?
            .iter()
            .map(|&[side, position, l, r, row, start, end]| facts::Contact {
                side,
                position,
                query: Span { start: l, end: r },
                row,
                mention: Span { start, end },
            })
            .collect::<Box<[_]>>();
        input.with_packet(anchor, contacts.anchor.0, |item, claims| {
            let evidence = facts::Evidence {
                pin: fp,
                closed: true,
                contacts: &records,
                anchor: claims,
            };
            let checked = if let Some(rows) = rows {
                let entries = rows
                    .get()?
                    .iter()
                    .map(|&(side, row, start, end, ref indices)| {
                        Ok(joint::Row {
                            side,
                            row,
                            event: Span { start, end },
                            indices: indices.get()?,
                        })
                    })
                    .collect::<Result<Box<[_]>>>()?;
                let complete = joint::Evidence {
                    pin: jp,
                    closed: true,
                    facts: evidence,
                    rows: &entries,
                };
                match joint::verify(jp, prior, input.selection, input.prior, item, complete) {
                    Ok(got) => {
                        out["outcome"] = json!("checked_joint");
                        out["coverage"] = json!(got.coverage.map(|v| match v {
                            joint::Coverage::Covered(n) => json!({"kind":"covered","rows":n}),
                            joint::Coverage::Split => json!({"kind":"split"}),
                        }));
                        got.facts
                    }
                    Err(e) => {
                        reject_joint(out, e);
                        return Ok(());
                    }
                }
            } else {
                match facts::verify(fp, prior, input.selection, input.prior, item, evidence) {
                    Ok(got) => {
                        out["outcome"] = json!("checked_facts");
                        got
                    }
                    Err(e) => {
                        reject_facts(out, e);
                        return Ok(());
                    }
                }
            };
            out["contacts"] = json!(checked.contacts);
            out["pivot_mentions"] = json!(checked.pivot_mentions);
            out["steps"] = json!(checked.anchor.extension.embedding.steps);
            Ok(())
        })
    })
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(11).collect::<Box<[_]>>();
    let Ok(version) = identity() else {
        return ExitCode::from(2);
    };
    if args.len() == 1 && args[0] == "--identity" {
        return output(&version, 0);
    }
    if !((args.len() == 9 && args[0] == "--freeze")
        || (args.len() == 10 && (args[0] == "--replay" || args[0] == "--replay-facts")))
    {
        eprintln!(
            "usage: paid-embedding-joint --identity | (--freeze | --replay-facts | --replay) PLAN PPIN SCOPE SPIN ANCHOR HPIN SOURCES DPIN [FPIN|JPIN] < PACKET"
        );
        return ExitCode::from(2);
    }
    let mut out = version.clone();
    if args[0] == "--replay-facts" {
        out["profile"] = json!(facts::PROFILE);
    }
    out["outcome"] = json!("unknown");
    if let Err(reason) = run(&args, &version, &mut out) {
        out["reason"] = json!(reason);
    }
    output(&out, u8::from(out["outcome"] == "unknown"))
}
