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

const PIVOTS: &str = "verum-ascii-embedding-joint-pivots/1";

fn pivot_version(version: &Value) -> Value {
    let mut v = version.clone();
    v["joint_profile"] = json!(joint::PROFILE);
    v["profile"] = json!(PIVOTS);
    v
}

fn fields(c: &facts::Contact) -> [usize; 7] {
    [
        c.side,
        c.position,
        c.query.start,
        c.query.end,
        c.row,
        c.mention.start,
        c.mention.end,
    ]
}

// Bind independently approved source bytes, selected anchor and every
// occurrence, including rows that may subsequently prove incomplete.
fn pivot_pin(
    checker: [u8; 32],
    jp: [u8; 32],
    dp: [u8; 32],
    targets: &[Box<[facts::Contact]>; 2],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(PIVOTS);
    h.update(&checker);
    h.update(&jp);
    h.update(&dp);
    for axis in targets {
        h.update(&(axis.len() as u64).to_le_bytes());
        for c in axis {
            for n in fields(c) {
                h.update(&(n as u64).to_le_bytes());
            }
        }
    }
    h.finalize().into()
}

fn describe_site(site: &joint::PivotSite<'_>) -> Value {
    let mut v = json!({"index":site.index, "contact":fields(&site.contact)});
    match &site.placement {
        Some(p) => {
            let event = p.event();
            v["status"] = json!("possible");
            v["event"] = json!([event.start, event.end]);
            v["indices"] = json!(p.indices().collect::<Box<[_]>>());
        }
        None => v["status"] = json!("no_full_row"),
    }
    v
}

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
        let (mode, expected, targets) = if args[0] == "--freeze-pivots"
            || args[0] == "--replay-pivots"
        {
            out["stage"] = json!("pivots");
            // Admission checked every ordinal against both masks and the
            // extension's image. Use the chosen slot, never the pivot rank.
            let i = input.selection.slots[input.selection.pivot];
            let j = input.prior.embedding[i];
            let sites = match prior.physical_pivots([input.plan.left, input.plan.right], [i, j]) {
                Ok(sites) => sites,
                Err(e) => {
                    reject_facts(out, e);
                    return Ok(());
                }
            };
            let checker = hash(version["checker"].as_str().ok_or(Reject::Malformed)?)?;
            let vp = pivot_pin(checker, jp, hash(dp)?, &sites);
            (Mode::Joint, vp, Some(sites))
        } else if args[0] == "--replay-facts" {
            (Mode::Facts, fp, None)
        } else {
            (Mode::Joint, jp, None)
        };
        if args[0] != "--freeze" && hash(args[9].to_str().ok_or(Reject::Malformed)?)? != expected {
            return Err(Reject::ApprovalMismatch);
        }
        input.describe(out);
        out["anchor_pin"] = out["approval"].take();
        out["sources_blake3"] = json!(dp);
        out["facts_pin"] = json!(blake3::Hash::from_bytes(fp).to_hex().as_str());
        out["approval"] = json!(blake3::Hash::from_bytes(expected).to_hex().as_str());
        if targets.is_some() {
            out["joint_pin"] = json!(blake3::Hash::from_bytes(jp).to_hex().as_str());
            if args[0] == "--freeze-pivots" {
                out["outcome"] = json!("frozen_pivots");
                return Ok(());
            }
        }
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
                    let result = if let Some(targets) = &targets {
                        let verified = match joint::verify_pivots_with(
                            jp,
                            prior,
                            input.selection,
                            input.prior,
                            item,
                            complete,
                            Some(input.prepared),
                        ) {
                            Ok(v) => v,
                            Err(e) => {
                                reject_joint(out, e);
                                return Ok(());
                            }
                        };
                        if !verified
                            .sites
                            .iter()
                            .map(|s| &s.contact)
                            .eq(targets.iter().flat_map(|a| a.iter()))
                        {
                            return Err(Reject::InputMismatch);
                        }
                        out["sites"] =
                            Value::Array(verified.sites.iter().map(describe_site).collect());
                        Ok(verified.checked)
                    } else {
                        joint::verify_with(
                            jp,
                            prior,
                            input.selection,
                            input.prior,
                            item,
                            complete,
                            Some(input.prepared),
                        )
                    };
                    match result {
                        Ok(got) => {
                            out["outcome"] = json!(if targets.is_some() {
                                "checked_pivots"
                            } else {
                                "checked_joint"
                            });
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
    if args.len() == 1 && args[0] == "--identity-pivots" {
        return output(&pivot_version(&version), 0);
    }
    let pivots = args.len() == 10 && (args[0] == "--freeze-pivots" || args[0] == "--replay-pivots");
    if !(pivots
        || (args.len() == 9 && args[0] == "--freeze")
        || (args.len() == 10 && (args[0] == "--replay" || args[0] == "--replay-facts")))
    {
        eprintln!(
            "usage: paid-embedding-joint --identity | --identity-pivots | (--freeze | --replay-facts | --replay | --freeze-pivots | --replay-pivots) PLAN PPIN SCOPE SPIN ANCHOR HPIN SOURCES DPIN [FPIN|JPIN|VPIN] < PACKET"
        );
        return ExitCode::from(2);
    }
    let mut out = if pivots {
        pivot_version(&version)
    } else {
        version.clone()
    };
    if args[0] == "--replay-facts" {
        out["profile"] = json!(facts::PROFILE);
    }
    out["outcome"] = json!("unknown");
    if let Err(reason) = run(&args, &version, &mut out) {
        out["reason"] = json!(reason);
    }
    output(&out, u8::from(out["outcome"] == "unknown"))
}
