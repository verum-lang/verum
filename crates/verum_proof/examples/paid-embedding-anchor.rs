//! Register a pivot and replay its bindings on one physical extension.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

mod embedding_anchor;

use credit_wire::{Reject, Result, frame, hash};
use embedding_anchor::{fail_anchor, identity, output, with_registration};
use serde_json::{Value, json};
use std::{env, ffi::OsString, io, process::ExitCode};
use verum_proof::{paid_embedding as path, paid_embedding_anchor as anchor};
use wire::Object;

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    let version = out.clone();
    with_registration(args, &version, out, |input, out| {
        let pin = input.pin;
        let selection = input.selection;
        let prior = input.prior;
        if args[0] == "--replay" && hash(args[7].to_str().ok_or(Reject::Malformed)?)? != pin {
            return Err(Reject::ApprovalMismatch);
        }
        input.describe(out);
        if args[0] == "--freeze" {
            out["outcome"] = json!("frozen");
            return Ok(());
        }
        out["stage"] = json!("evidence");
        let mut digest = None;
        let raw = frame(io::stdin().lock(), &mut digest)?;
        out["evidence_blake3"] = json!(digest);

        let Object(packet) = serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
        input.with_packet(&version, packet, |item, claims| {
    match anchor::verify(pin, selection, prior, item, claims) {
        Err(err) => fail_anchor(out, err),
        Ok(checked) => {
            let pivot = checked.pivot;
            let path::Image { left, right } = pivot.image;
            out["outcome"] = json!("checked_anchor");
            out["steps"] = json!(checked.extension.embedding.steps);
            out["inserted"] = json!(checked.extension.inserted);
            out["projected"] = json!(prior.projected);
            out["pivot"] = json!({"slot":selection.pivot,"positions":pivot.positions,
                "mask_ranks":pivot.mask_ranks,"spans":[[left.start,left.end],[right.start,right.end]]});
        }
    }
    Ok(())
        })
    })
}
fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(9).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, _, _, _, _, _, _] if flag == "--freeze" => run_code(&args, &mut out),
        [flag, _, _, _, _, _, _, _] if flag == "--replay" => run_code(&args, &mut out),
        _ => {
            eprintln!(
                "usage: paid-embedding-anchor --identity | --freeze PLAN PPIN SCOPE SPIN ANCHOR HPIN | --replay PLAN PPIN SCOPE SPIN ANCHOR HPIN APIN < PACKET"
            );
            return ExitCode::from(2);
        }
    };
    output(&out, rc)
}
fn run_code(args: &[OsString], out: &mut Value) -> u8 {
    out["outcome"] = json!("unknown");
    if let Err(e) = run(args, out) {
        out["reason"] = json!(e);
    }
    u8::from(out["outcome"] == "unknown")
}
