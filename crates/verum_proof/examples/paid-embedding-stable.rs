//! Bind an ordered registry first, then an exact /2 goal, then the paths.
//! Retained spellings require variable evidence in both earlier lessons.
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
    paid_embedding_stable as stable, paid_provenance::renaming as model, paid_suffix::Span,
};
use wire::Object;

use stable::PROFILE;

fn identity() -> Value {
    let parent = anchor_io::identity();
    let checker = rw::checker(
        "Verum ASCII stable embedding support checker v1",
        &[
            PROFILE,
            equal::PROFILE,
            parent["checker"].as_str().expect("anchor identity"),
            include_str!("paid-embedding-stable.rs"),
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
    goal_pin: Name,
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
    fn borrow(&self) -> stable::Lessons<'_> {
        stable::Lessons {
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

fn reject(out: &mut Value, error: stable::Error) {
    use equal::Error as E;
    use stable::Error as S;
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

fn hex(pin: [u8; 32]) -> Value {
    json!(blake3::Hash::from_bytes(pin).to_hex().as_str())
}

// G already covers the ordered lesson pins and choice via R and both raw
// PLAN and SCOPE pins via the anchor. Commit also to exact wire bytes of
// the remaining files and the specific checker. No packet enters here.
fn wire_pin(checker: &str, rp: &str, lp: &str, hp: &str, goal: [u8; 32]) -> Result<[u8; 32]> {
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&[2]);
    for digest in [hash(checker)?, hash(rp)?, hash(lp)?, hash(hp)?, goal] {
        h.update(&digest);
    }
    Ok(h.finalize().into())
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    let version = out.clone();
    out["stage"] = json!("registry");
    let rp = rw::pin(&args[2])?;
    let roster: Registry = rw::decode(
        File::open(&args[1]).map_err(|_| Reject::Io)?,
        &mut out["registry_blake3"],
        Some(rp),
    )?;
    anchor_io::header(&version, &roster.profile, &roster.checker, roster.closed)?;
    let pins = roster
        .lesson_pins
        .get()?
        .iter()
        .map(|p| hash(p))
        .collect::<Result<Box<[_]>>>()?;
    let registry = stable::Registry {
        closed: roster.closed,
        lesson_pins: &pins,
        pair: roster.pair,
        program: roster.program,
    };
    let registered = match registry.pin() {
        Ok(r) => r,
        Err(error) => {
            reject(out, error);
            return Ok(());
        }
    };
    if roster.pair >= pins.len() || roster.program >= 128 {
        reject(out, stable::Error::UnsupportedChoice);
        return Ok(());
    }
    if args[0] != "--register" && hash(rw::pin(&args[3])?)? != registered {
        return Err(Reject::ApprovalMismatch);
    }
    out["registry_pin"] = hex(registered);
    out["pair"] = json!(roster.pair);
    out["program"] = json!(roster.program);
    out["entries"] = json!(pins.len());
    if args[0] == "--register" {
        out["outcome"] = json!("registered");
        return Ok(());
    }

    out["stage"] = json!("lessons");
    let lp = rw::pin(&args[5])?;
    let inventory: Inventory = rw::decode(
        File::open(&args[4]).map_err(|_| Reject::Io)?,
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
    anchor_io::with_registration(&args[5..12], av, out, |input, out| {
        out["stage"] = json!("support");
        let replay = args[0] == "--replay";
        let goal = if replay {
            hash(rw::pin(&args[12])?)?
        } else {
            stable::pin(registered, input.pin)
        };
        let approved = wire_pin(&roster.checker, rp, lp, input.hp, goal)?;
        if replay && hash(rw::pin(&args[13])?)? != approved {
            return Err(Reject::ApprovalMismatch);
        }
        let frozen = match stable::freeze(
            registered,
            goal,
            registry,
            &entries,
            input.selection,
            input.prior,
        ) {
            Ok(frozen) => frozen,
            Err(error) => {
                reject(out, error);
                return Ok(());
            }
        };
        input.describe(out);
        out["anchor_pin"] = out["approval"].take();
        out["goal_pin"] = hex(goal);
        out["approval"] = hex(approved);
        if !replay {
            out["outcome"] = json!("frozen");
            return Ok(());
        }
        out["stage"] = json!("evidence");
        let packet: Packet = rw::decode(io::stdin().lock(), &mut out["evidence_blake3"], None)?;
        anchor_io::header(&version, &packet.profile, &packet.checker, packet.closed)?;
        if hash(&packet.approval)? != approved {
            return Err(Reject::ApprovalMismatch);
        }
        let pin = hash(&packet.goal_pin)?;
        if pin != goal {
            return Err(Reject::ApprovalMismatch);
        }
        input.with_packet(av, packet.anchor.0, |item, anchor| {
            let verified = match frozen.verify(item, stable::Evidence {pin, anchor}) {
                Ok(checked) => checked.anchor,
                Err(error) => {
                    reject(out, error);
                    return Ok(());
                }
            };
            let p = verified.pivot;
            out["outcome"] = json!("checked_stable_support");
            out["steps"] = json!(verified.extension.embedding.steps);
            out["slots"] = json!(input.selection.slots);
            out["embedding"] = json!(input.prior.embedding);
            out["projected"] = json!(input.prior.projected);
            out["inserted"] = json!(verified.extension.inserted);
            out["pivot"] = json!({
                "slot": input.selection.pivot, "positions": p.positions, "mask_ranks": p.mask_ranks,
                "spans": [[p.image.left.start, p.image.left.end],[p.image.right.start, p.image.right.end]]
            });
            Ok(())
        })
    })
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(15).collect::<Box<[_]>>();
    let mut out = identity();
    match args.as_ref() {
        [flag] if flag == "--identity" => return anchor_io::output(&out, 0),
        [flag, ..]
            if (flag == "--register" && args.len() == 3)
                || (flag == "--freeze" && args.len() == 12)
                || (flag == "--replay" && args.len() == 14) => {}
        _ => {
            eprintln!(
                "usage: paid-embedding-stable --identity | --register REGISTRY RPIN | --freeze REGISTRY RPIN R LESSONS LPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN | --replay REGISTRY RPIN R LESSONS LPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN G WPIN < PACKET"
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
