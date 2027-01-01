//! Register one rule before scenes. Check all file pins and both external
//! approvals before reading a single bounded cross-width witness.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
mod embedding_anchor;
#[allow(dead_code)]
mod renaming_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, hash};
use embedding_anchor::{file, header, output, with_registration};
use renaming_wire as rw;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{env, ffi::OsString, io, process::ExitCode};
use verum_proof::{
    paid_embedding::Image, paid_embedding_cross as cross, paid_embedding_equal as equal,
    paid_embedding_facts as facts, paid_embedding_joint as joint, paid_provenance::renaming as r,
    paid_suffix::Span,
};
use wire::Object;

fn hex(p: [u8; 32]) -> Value {
    json!(blake3::Hash::from_bytes(p).to_hex().as_str())
}

fn identity() -> Result<Value> {
    // Use the sibling registrations verbatim. Their identifiers describe file
    // formats and implementations. No previous result is consumed as proof.
    let anchor = embedding_anchor::identity();
    let ep = rw::checker(
        "Verum ASCII equal question checker v1",
        &[
            equal::PROFILE,
            include_str!("paid-renaming-equal.rs"),
            include_str!("../src/paid_embedding.rs"),
            include_str!("../src/paid_embedding_equal.rs"),
        ],
    )
    .to_hex();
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
    let jp = h.finalize().to_hex();
    let digest = rw::checker(
        "Verum ASCII embedding cross checker v1",
        &[
            cross::PROFILE,
            ep.as_str(),
            jp.as_str(),
            include_str!("paid-embedding-cross.rs"),
            include_str!("../src/paid_embedding_cross.rs"),
        ],
    );
    Ok(
        json!({"profile":cross::PROFILE,"checker":digest.to_hex().as_str(),
        "equal":{"profile":equal::PROFILE,"checker":ep.as_str()},
        "facts":{"profile":facts::PROFILE,"checker":jp.as_str()},"anchor":anchor}),
    )
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lessons {
    profile: Name,
    checker: Name,
    closed: bool,
    root: Name,
    lessons: rw::Lessons,
    slots: rw::Slots,
    pattern: rw::Pattern,
    programs: rw::Programs,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sources {
    profile: Name,
    checker: Name,
    closed: bool,
    id: u64,
    anchor_blake3: Name,
    anchor_pin: Name,
    sources: [(Name, Name, bool); 2],
}

type Event = (usize, usize, usize, usize, Rows<usize, 128>);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    profile: Name,
    checker: Name,
    closed: bool,
    lessons_blake3: Name,
    sources_blake3: Name,
    choice: Name,
    joint_pin: Name,
    approval: Name,
    seed_records: rw::Records,
    words: Rows<[usize; 4], 128>,
    pivots: Rows<[usize; 12], 128>,
    anchor: Object<embedding_anchor::Packet>,
    contacts: Rows<[usize; 7], 4096>,
    rows: Rows<Event, 256>,
    records: rw::Records,
}

fn refuse(out: &mut Value, e: cross::Error) {
    use cross::Error as C;
    use equal::Error as E;
    use facts::Error as F;
    use joint::Error as J;
    let (reason, at) = match e {
        C::Approval | C::Equal(E::Approval) | C::Joint(J::Approval | J::Facts(F::Approval)) => {
            ("approval_mismatch", Value::Null)
        }
        C::Equal(E::Lessons(e)) => {
            out["stage"] = json!("seeds");
            return rw::refuse(out, e);
        }
        C::Ledger(e) => {
            out["stage"] = json!("ledger");
            return rw::refuse(out, e);
        }
        C::Joint(J::Facts(F::Anchor(e))) => return embedding_anchor::fail_anchor(out, e),
        C::Equal(E::Limit) | C::Joint(J::Limit | J::Facts(F::Limit)) => {
            ("resource_exhausted", Value::Null)
        }
        C::Equal(E::Open) | C::Joint(J::Open | J::Facts(F::OpenEvidence)) => {
            ("incomplete", Value::Null)
        }
        C::Equal(E::Unsupported) | C::Joint(J::Facts(F::Unsupported)) => {
            ("unsupported", Value::Null)
        }
        C::Equal(E::WordCount) => ("word_count", Value::Null),
        C::Equal(E::Word { side, position }) => {
            ("word_mismatch", json!({"side":side,"position":position}))
        }
        C::Equal(E::ProgramCount) => ("program_count", Value::Null),
        C::Equal(E::Ambiguous { side, program }) => {
            ("ambiguous_seed", json!({"side":side,"program":program}))
        }
        C::Equal(E::Pivot(program)) => ("seed_pivot", json!({"program":program})),
        C::Equal(E::MaskRank { side, program }) => {
            ("seed_rank", json!({"side":side,"program":program}))
        }
        C::Equal(E::Address { side, program }) => {
            ("seed_address", json!({"side":side,"program":program}))
        }
        C::Program => ("invalid_program", Value::Null),
        C::Owner(side) | C::Joint(J::Facts(F::Owner(side))) => {
            ("owner_mismatch", json!({"side":side}))
        }
        C::Split(side) => ("split_contacts", json!({"side":side})),
        C::Slots => ("slots_mismatch", Value::Null),
        C::Pivot => ("pivot_mismatch", Value::Null),
        C::Pattern(i) => ("pattern_mismatch", json!({"left":i})),
        C::Ambiguous(side) => ("ambiguous_anchor", json!({"side":side})),
        C::Joint(J::Facts(F::OpenSource(side))) => ("open_source", json!({"side":side})),
        C::Joint(J::Facts(F::Mask { side, position })) => {
            ("mask_mismatch", json!({"side":side,"position":position}))
        }
        C::Joint(J::Facts(F::Missing(i))) => ("missing_contact", json!({"contact":i})),
        C::Joint(J::Facts(F::Extra(i))) => ("extra_contact", json!({"contact":i})),
        C::Joint(J::Facts(F::Mismatch(i))) => ("contact_mismatch", json!({"contact":i})),
        C::Joint(J::Order(i)) => ("row_order", json!({"index":i})),
        C::Joint(J::Missing { side, row }) => ("missing_row", json!({"side":side,"row":row})),
        C::Joint(J::Extra(i)) => ("extra_row", json!({"index":i})),
        C::Joint(J::Event(i)) => ("event_mismatch", json!({"index":i})),
        C::Joint(J::Length(i)) => ("row_length", json!({"index":i})),
        C::Joint(J::Address { index, rank }) => ("row_address", json!({"index":index,"rank":rank})),
    };
    out["reason"] = json!(reason);
    if !at.is_null() {
        out["site"] = at;
    }
}

fn copy(record: r::Record<'_>) -> Result<Value> {
    let r::Record::Copy {
        program,
        slot,
        query,
        anchor,
        source,
        value,
    } = record
    else {
        return Err(Reject::InvalidProof);
    };
    Ok(
        json!({"kind":"copy","program":program,"slot":slot,"query":rw::span(query),
        "anchor":rw::span(anchor),"source":rw::span(source),"value":value}),
    )
}

fn run(args: &[OsString], version: &Value, out: &mut Value) -> Result<()> {
    out["stage"] = json!("lessons");
    let lp = rw::pin(&args[2])?;
    let Object(l): Object<Lessons> =
        serde_json::from_slice(&file(&args[1], lp)?).map_err(|_| Reject::Malformed)?;
    header(&version["equal"], &l.profile, &l.checker, l.closed)?;
    let terms = rw::inputs(&l.lessons, &l.slots, &l.pattern, &l.programs)?;
    let pair = terms.pair();
    let pp = match pair.pin() {
        Ok(v) => v,
        Err(e) => {
            rw::refuse(out, e);
            return Ok(());
        }
    };
    if hash(&l.root)? != pp {
        return Err(Reject::ApprovalMismatch);
    }
    let raw = args[3].to_str().ok_or(Reject::Malformed)?;
    let program = raw.parse::<usize>().map_err(|_| Reject::Malformed)?;
    if program.to_string() != raw {
        return Err(Reject::Malformed);
    }
    if program >= pair.programs.len() {
        refuse(out, cross::Error::Program);
        return Ok(());
    }
    let ep = equal::pin(pp);
    let cp = cross::choice(ep, program);
    if args[0] == "--choice" {
        out["outcome"] = json!("registered");
        out["lessons_blake3"] = json!(lp);
        out["equal_pin"] = hex(ep);
        out["choice"] = hex(cp);
        out["index"] = json!(program);
        return Ok(());
    }
    if hash(rw::pin(&args[4])?)? != cp {
        return Err(Reject::ApprovalMismatch);
    }
    let av = &version["anchor"];
    // with_registration consumes positions 1..=6 of this slice.
    with_registration(&args[4..11], av, out, |input, out| {
        out["stage"] = json!("sources");
        let dp = rw::pin(&args[12])?;
        let Object(d): Object<Sources> =
            serde_json::from_slice(&file(&args[11], dp)?).map_err(|_| Reject::Malformed)?;
        header(&version["facts"], &d.profile, &d.checker, d.closed)?;
        if d.id != input.prior.slot.id || d.anchor_blake3.as_ref() != input.hp {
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
            Ok(p) => p,
            Err(e) => {
                refuse(out, cross::Error::Joint(joint::Error::Facts(e)));
                return Ok(());
            }
        };
        let jp = joint::pin(fp);
        if hash(rw::pin(&args[13])?)? != jp {
            return Err(Reject::ApprovalMismatch);
        }
        let bp = cross::pin(cp, jp);
        if args[0] == "--replay" && hash(rw::pin(&args[14])?)? != bp {
            return Err(Reject::ApprovalMismatch);
        }
        if pair.slots != input.selection.slots {
            refuse(out, cross::Error::Slots);
            return Ok(());
        }
        for (i, axis) in [input.plan.left, input.plan.right].into_iter().enumerate() {
            if prior.sources[i].owner != axis.owner
                || pair.lessons.iter().any(|l| l.owner == axis.owner)
            {
                refuse(out, cross::Error::Owner(i));
                return Ok(());
            }
            if prior.sources[i].facts.trim_ascii().is_empty()
                || !axis.text.trim_ascii_end().ends_with('?')
            {
                return Err(Reject::Unsupported);
            }
        }
        if args[0] == "--freeze" {
            out["outcome"] = json!("frozen");
        } else {
            out["stage"] = json!("evidence");
            let packet: Packet = rw::decode(io::stdin().lock(), &mut out["evidence_blake3"], None)?;
            header(version, &packet.profile, &packet.checker, packet.closed)?;
            if packet.lessons_blake3.as_ref() != lp || packet.sources_blake3.as_ref() != dp {
                return Err(Reject::InputMismatch);
            }
            if hash(&packet.choice)? != cp
                || hash(&packet.joint_pin)? != jp
                || hash(&packet.approval)? != bp
            {
                return Err(Reject::ApprovalMismatch);
            }
            let goal = cross::Goal {
                pair,
                program,
                prior,
                selection: input.selection,
                extension: input.prior,
            };
            let seeds = rw::decode_records(&packet.seed_records)?;
            let records = rw::decode_records(&packet.records)?;
            let words = packet
                .words
                .get()?
                .iter()
                .map(|&[a, b, c, d]| Image {
                    left: Span { start: a, end: b },
                    right: Span { start: c, end: d },
                })
                .collect::<Box<[_]>>();
            let pivots = packet
                .pivots
                .get()?
                .iter()
                .map(
                    |&[rank, position, l, r, a, b, c, d, e, f, g, h]| equal::Pivot {
                        rank,
                        position,
                        mask_ranks: [l, r],
                        anchors: [Span { start: a, end: b }, Span { start: c, end: d }],
                        sources: [Span { start: e, end: f }, Span { start: g, end: h }],
                    },
                )
                .collect::<Box<[_]>>();
            let contacts = packet
                .contacts
                .get()?
                .iter()
                .map(|&[side, position, l, r, row, a, b]| facts::Contact {
                    side,
                    position,
                    query: Span { start: l, end: r },
                    row,
                    mention: Span { start: a, end: b },
                })
                .collect::<Box<[_]>>();
            let rows = packet
                .rows
                .get()?
                .iter()
                .map(|&(side, row, a, b, ref indices)| {
                    Ok(joint::Row {
                        side,
                        row,
                        event: Span { start: a, end: b },
                        indices: indices.get()?,
                    })
                })
                .collect::<Result<Box<[_]>>>()?;
            input.with_packet(av, packet.anchor.0, |item, anchor| {
                let evidence = cross::Evidence {
                    seeds: equal::Evidence {
                        closed: true,
                        lessons: r::Evidence {
                            pin: pp,
                            closed: true,
                            records: &seeds,
                        },
                        words: &words,
                        pivots: &pivots,
                    },
                    joint: joint::Evidence {
                        pin: jp,
                        closed: true,
                        rows: &rows,
                        facts: facts::Evidence {
                            pin: fp,
                            closed: true,
                            anchor,
                            contacts: &contacts,
                        },
                    },
                    ledger: r::Evidence {
                        pin: bp,
                        closed: true,
                        records: &records,
                    },
                };
                match cross::verify(bp, goal, item, evidence) {
                    Err(e) => refuse(out, e),
                    Ok(checked) => {
                        let [left, right] = checked.copies;
                        out["copies"] = json!([copy(left)?, copy(right)?]);
                        out["contacts"] = json!(checked.joint.facts.contacts);
                        out["records"] = json!(records.len());
                        out["outcome"] = json!("checked_cross");
                    }
                }
                Ok(())
            })?;
            if out["outcome"] == "unknown" {
                return Ok(());
            }
        }
        out["lessons_blake3"] = json!(lp);
        out["sources_blake3"] = json!(dp);
        out["equal_pin"] = hex(ep);
        out["joint_pin"] = hex(jp);
        out["choice"] = hex(cp);
        out["index"] = json!(program);
        out["approval"] = hex(bp);
        Ok(())
    })
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(16).collect::<Box<[_]>>();
    let Ok(id) = identity() else {
        return ExitCode::from(2);
    };
    if args.len() == 1 && args[0] == "--identity" {
        return output(&id, 0);
    }
    if !matches!(
        (args.first().and_then(|a| a.to_str()), args.len()),
        (Some("--choice"), 4) | (Some("--freeze"), 14) | (Some("--replay"), 15)
    ) {
        eprintln!(
            "usage: paid-embedding-cross --identity | --choice LESSONS LPIN INDEX | (--freeze | --replay) LESSONS LPIN INDEX CPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN SOURCES DPIN JPIN [BPIN] < EVIDENCE"
        );
        return ExitCode::from(2);
    }
    let mut out = json!({"profile":cross::PROFILE,"checker":id["checker"],"outcome":"unknown"});
    if let Err(e) = run(&args, &id, &mut out) {
        out["reason"] = json!(e);
    }
    output(&out, u8::from(out["outcome"] == "unknown"))
}
