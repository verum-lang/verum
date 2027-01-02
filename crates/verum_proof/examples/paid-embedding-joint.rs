//! Register both source fields before evidence. Verify all contacts alone,
//! or also the complete list of rows with sufficient physical multiplicity.
//! No inference about the selected program, answer or actual execution.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
mod embedding_anchor;
mod embedding_joint;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Reject, Result, frame, hash};
use embedding_anchor::{Admission, output, with_registration};
use embedding_joint::{Evidence, Mode, identity, reject_facts, reject_joint};
use serde_json::{Value, json};
use std::{env, ffi::OsString, io, process::ExitCode};
use verum_proof::{paid_embedding_facts as facts, paid_embedding_joint as joint};

fn run(args: &[OsString], version: &Value, out: &mut Value) -> Result<()> {
    let anchor = &version["anchor"];
    with_registration(args, anchor, out, |input: Admission<'_>, out| {
        out["stage"] = json!("sources");
        let dp = args[8].to_str().ok_or(Reject::Malformed)?;

        let source = embedding_joint::sources(input, &args[7], dp, version)?;
        let bound = match source.bind() {
            Ok(v) => v,
            Err(e) => {
                reject_facts(out, e);
                return Ok(());
            }
        };

        let (prior, fp, jp) = (bound.prior, bound.fp, bound.jp);
        if let Some(side) = bound.owner_mismatch(|_| false)? {
            reject_facts(out, facts::Error::Owner(side));
            return Ok(());
        }
        let (mode, expected) = if args[0] == "--replay-facts" {
            (Mode::Facts, fp)
        } else {
            (Mode::Joint, jp)
        };
        if args[0] != "--freeze" && hash(args[9].to_str().ok_or(Reject::Malformed)?)? != expected {
            return Err(Reject::ApprovalMismatch);
        }
        input.describe(out);
        out["anchor_pin"] = out["approval"].take();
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

        bound.with_packet(mode, &raw, |item, packet| {
            let checked = match packet {
                Evidence::Joint(complete) => {
                    match joint::verify_with(
                        jp, prior, input.selection, input.prior, item, complete, Some(input.prepared),
                    ) {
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
                }
                Evidence::Facts(evidence) => {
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
