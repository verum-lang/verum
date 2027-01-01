//! Admit a closed lesson inventory before receiving the two new paths.
//! Checks one supported slot list, not program uniqueness or new facts.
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
use embedding_anchor as anchor_io;
use renaming_wire as rw;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{env, ffi::OsString, fs::File, io, process::ExitCode};
use verum_proof::{
    paid_embedding::Image, paid_embedding_anchor as anchor, paid_embedding_equal as equal,
    paid_embedding_support as support, paid_provenance::renaming as model, paid_suffix::Span,
};
use wire::Object;

const PROFILE: &str = "verum-ascii-embedding-support/1";

fn identity() -> Value {
    let parent = anchor_io::identity();
    // Same /1 protocol and strict policy. The rebuilt executable now
    // authenticates both files used by the shared preflight.
    let checker = rw::checker(
        "Verum ASCII embedding support checker v2",
        &[
            PROFILE,
            equal::PROFILE,
            parent["checker"].as_str().expect("anchor identity"),
            include_str!("paid-embedding-support.rs"),
            include_str!("../src/paid_embedding_equal.rs"),
            include_str!("../src/paid_embedding_support.rs"),
            include_str!("../src/paid_embedding_stable.rs"),
            include_str!("../src/admission.rs"),
            include_str!("../src/limits.rs"),
        ],
    );
    json!({"profile":PROFILE,"checker":checker.to_hex().as_str(),"anchor":parent})
}

// The registrar approves the ordered list and choice before the new scene.
// No lesson file or packet can supply this approval for itself.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    profile: Name,
    checker: Name,
    closed: bool,
    lesson_pins: Rows<Name, 128>,
    pair: usize,
    program: usize,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inventory {
    profile: Name,
    checker: Name,
    closed: bool,
    registry_blake3: Name,
    entries: Rows<Object<Entry>, 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    closed: bool,
    root: Name,
    lessons: rw::Lessons,
    slots: rw::Slots,
    pattern: rw::Pattern,
    programs: rw::Programs,
    records: rw::Records,
    words: Rows<[usize; 4], 128>,
    pivots: Rows<[usize; 12], 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    profile: Name,
    checker: Name,
    closed: bool,
    approval: Name,
    anchor: Object<anchor_io::Packet>,
}

struct Seed<'a> {
    terms: rw::Inputs<'a>,
    records: Box<[model::Record<'a>]>,
    words: Box<[Image]>,
    pivots: Box<[equal::Pivot]>,
    root: [u8; 32],
    closed: bool,
}
impl<'a> Seed<'a> {
    fn decode(Object(entry): &'a Object<Entry>) -> Result<Self> {
        let span = |start, end| Span { start, end };
        Ok(Self {
            terms: rw::inputs(
                &entry.lessons,
                &entry.slots,
                &entry.pattern,
                &entry.programs,
            )?,
            records: rw::decode_records(&entry.records)?,
            words: entry
                .words
                .get()?
                .iter()
                .map(|&[a, b, c, d]| Image {
                    left: span(a, b),
                    right: span(c, d),
                })
                .collect(),
            pivots: entry
                .pivots
                .get()?
                .iter()
                .map(
                    |&[rank, position, l, r, a, b, c, d, e, f, g, h]| equal::Pivot {
                        rank,
                        position,
                        mask_ranks: [l, r],
                        anchors: [span(a, b), span(c, d)],
                        sources: [span(e, f), span(g, h)],
                    },
                )
                .collect(),
            root: hash(&entry.root)?,
            closed: entry.closed,
        })
    }
    fn borrow(&self) -> support::Lessons<'_> {
        support::Lessons {
            pair: self.terms.pair(),
            proof: equal::Evidence {
                closed: self.closed,
                lessons: model::Evidence {
                    pin: self.root,
                    closed: self.closed,
                    records: &self.records,
                },
                words: &self.words,
                pivots: &self.pivots,
            },
        }
    }
}

fn reject(out: &mut Value, error: support::Error) {
    use equal::Error as E;
    use support::Error as S;
    let reason = match error {
        S::Lessons(i, error) => {
            out["entry"] = json!(i);
            match error {
                E::Lessons(e) => return rw::refuse(out, e),
                E::Approval => "lesson_pin_mismatch",
                E::Open => "incomplete",
                E::Limit => "resource_exhausted",
                E::Unsupported => "unsupported",
                E::WordCount => "word_count",
                E::ProgramCount => "program_count",
                E::Word { side, position } => {
                    out["site"] = json!({"side":side,"position":position});
                    "word_mismatch"
                }
                E::Pivot(program) => {
                    out["site"] = json!({"program":program});
                    "seed_pivot"
                }
                E::Ambiguous { side, program } => {
                    out["site"] = json!({"side":side,"program":program});
                    "ambiguous_seed"
                }
                E::Address { side, program } => {
                    out["site"] = json!({"side":side,"program":program});
                    "seed_address"
                }
                E::MaskRank { side, program } => {
                    out["site"] = json!({"side":side,"program":program});
                    "seed_rank"
                }
            }
        }
        S::Anchor(e) => return anchor_io::fail_anchor(out, e),
        S::Extension(e) => return anchor_io::fail_anchor(out, anchor::Error::Extension(e)),
        S::Approval => "approval_mismatch",
        S::Open => "incomplete",
        S::Limit => "resource_exhausted",
        S::Count => "entry_count",
        S::UnsupportedChoice => "unsupported_choice",
        S::Ambiguous { first, second } => {
            out["site"] = json!({"first":first,"second":second});
            "ambiguous_support"
        }
        S::Slots => "slots_mismatch",
        S::Pivot => "pivot_mismatch",
    };
    out["reason"] = json!(reason);
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    let version = out.clone();
    out["stage"] = json!("registry");
    let rp = rw::pin(&args[2])?;
    let registry: Registry = rw::decode(
        File::open(&args[1]).map_err(|_| Reject::Io)?,
        &mut out["registry_blake3"],
        Some(rp),
    )?;
    anchor_io::header(
        &version,
        &registry.profile,
        &registry.checker,
        registry.closed,
    )?;
    let pins = registry
        .lesson_pins
        .get()?
        .iter()
        .map(|p| hash(p))
        .collect::<Result<Box<[_]>>>()?;
    if pins.is_empty() {
        return Err(Reject::Incomplete);
    }
    out["stage"] = json!("lessons");
    let lp = rw::pin(&args[4])?;
    let inventory: Inventory = rw::decode(
        File::open(&args[3]).map_err(|_| Reject::Io)?,
        &mut out["lessons_blake3"],
        Some(lp),
    )?;
    anchor_io::header(
        &version,
        &inventory.profile,
        &inventory.checker,
        inventory.closed,
    )?;
    if inventory.registry_blake3.as_ref() != rp {
        return Err(Reject::InputMismatch);
    }
    let seeds = inventory
        .entries
        .get()?
        .iter()
        .map(Seed::decode)
        .collect::<Result<Box<[_]>>>()?;
    let entries = seeds.iter().map(Seed::borrow).collect::<Box<[_]>>();
    let av = &version["anchor"];
    // The shared admission reads PLAN..HPIN from positions 1..=6.
    anchor_io::with_registration(&args[4..11], av, out, |input, out| {
        out["stage"] = json!("support");
        let approved = support::Approval {
            closed: registry.closed,
            lesson_pins: &pins,
            pair: registry.pair,
            program: registry.program,
            anchor_pin: input.pin,
        };
        let frozen = match support::freeze(approved, &entries, input.selection, input.prior) {
            Ok(token) => token,
            Err(e) => {
                reject(out, e);
                return Ok(());
            }
        };
        // Fixed-size digest fields. APIN already includes XPIN and thus both
        // raw PLAN and SCOPE digests. HPIN binds the actual anchor document.
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        for digest in [
            hash(&registry.checker)?,
            hash(rp)?,
            hash(lp)?,
            hash(input.hp)?,
            input.pin,
        ] {
            h.update(&digest);
        }
        let pin = h.finalize();
        if args[0] == "--replay" && hash(rw::pin(&args[11])?)? != *pin.as_bytes() {
            return Err(Reject::ApprovalMismatch);
        }
        input.describe(out);
        out["anchor_pin"] = out["approval"].take();
        out["approval"] = json!(pin.to_hex().as_str());
        out["pair"] = json!(registry.pair);
        out["program"] = json!(registry.program);
        out["entries"] = json!(entries.len());
        if args[0] == "--freeze" {
            out["outcome"] = json!("frozen");
            return Ok(());
        }

        out["stage"] = json!("evidence");
        let packet: Packet = rw::decode(io::stdin().lock(), &mut out["evidence_blake3"], None)?;
        anchor_io::header(&version, &packet.profile, &packet.checker, packet.closed)?;
        if hash(&packet.approval)? != *pin.as_bytes() {
            return Err(Reject::ApprovalMismatch);
        }
        input.with_packet(av,packet.anchor.0,|item,evidence|{
            match frozen.verify(item,evidence) {
                Err(e)=>anchor_io::fail_anchor(out,e),
                Ok(checked)=>{
                    let p=checked.pivot;
                    out["outcome"]=json!("checked_support");
                    out["steps"]=json!(checked.extension.embedding.steps);
                    out["slots"]=json!(input.selection.slots);
                    out["embedding"]=json!(input.prior.embedding);
                    out["projected"]=json!(input.prior.projected);
                    out["inserted"]=json!(checked.extension.inserted);
                    out["pivot"]=json!({"slot":input.selection.pivot,"positions":p.positions,
                        "mask_ranks":p.mask_ranks,"spans":[[p.image.left.start,p.image.left.end],[p.image.right.start,p.image.right.end]]});
                }
            }
            Ok(())
        })
    })
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(13).collect::<Box<[_]>>();
    let mut out = identity();
    match args.as_ref() {
        [flag] if flag == "--identity" => return anchor_io::output(&out, 0),
        [flag, ..]
            if (flag == "--freeze" && args.len() == 11)
                || (flag == "--replay" && args.len() == 12) => {}
        _ => {
            eprintln!(
                "usage: paid-embedding-support --identity | --freeze REGISTRY RPIN LESSONS LPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN | --replay REGISTRY RPIN LESSONS LPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN BPIN < PACKET"
            );
            return ExitCode::from(2);
        }
    }
    out["outcome"] = json!("unknown");
    if let Err(e) = run(&args, &mut out) {
        out["reason"] = json!(e);
    }
    let rc = u8::from(out["outcome"] == "unknown");
    anchor_io::output(&out, rc)
}
