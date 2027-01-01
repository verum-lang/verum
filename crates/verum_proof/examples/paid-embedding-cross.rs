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

mod embedding_cross;
use embedding_anchor::output;
use embedding_cross::{copy, identity, refuse};
use serde_json::json;
use std::{env, io, process::ExitCode};
use verum_proof::paid_embedding_cross as cross;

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
    if let Err(e) = embedding_cross::run(
        &args,
        &id,
        &mut out,
        |digest| renaming_wire::decode(io::stdin().lock(), digest, None),
        |bp, goal, item, evidence, out| {
            match cross::verify(bp, goal, item, evidence) {
                Err(e) => refuse(out, e),
                Ok(checked) => {
                    let [left, right] = checked.copies;
                    out["copies"] = json!([copy(left)?, copy(right)?]);
                    out["contacts"] = json!(checked.joint.facts.contacts);
                    out["records"] = json!(evidence.ledger.records.len());
                    out["outcome"] = json!("checked_cross");
                }
            }
            Ok(())
        },
    ) {
        out["reason"] = json!(e);
    }
    output(&out, u8::from(out["outcome"] == "unknown"))
}
