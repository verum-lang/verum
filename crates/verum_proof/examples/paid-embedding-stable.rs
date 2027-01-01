//! Bind an ordered registry first, then an exact /2 goal, then the paths.
//! Retained spellings require variable evidence in both earlier lessons.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
mod embedding_anchor;
mod embedding_stable;
#[allow(dead_code)]
mod renaming_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;
use credit_wire::{Name, Reject, Result, hash};
use embedding_anchor as anchor_io;
use embedding_stable::{identity, reject, with_registration};
use renaming_wire as rw;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{env, ffi::OsString, io, process::ExitCode};
use verum_proof::paid_embedding_stable as stable;
use wire::Object;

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

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    let version = out.clone();
    let av = &version["anchor"];
    with_registration(args, &version, out, |a, out| {
        let (registered, goal, registry, entries, input, approved) = (
            a.registered,
            a.goal,
            a.registry,
            a.entries,
            a.input,
            a.approved,
        );
        let replay = args[0] == "--replay";
        let frozen = match stable::freeze(
            registered,
            goal,
            registry,
            entries,
            input.selection,
            input.prior,
        ) {
            Ok(frozen) => frozen,
            Err(error) => {
                reject(out, error);
                return Ok(());
            }
        };
        a.describe(out);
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
