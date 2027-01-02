//! Reconstruct one stable /2 judgment, including every registered lesson,
//! one joint path and an ordered rule ledger. The submitted receipt is
//! compared byte for byte only after native verification.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
mod embedding_anchor;
#[allow(dead_code)]
mod embedding_joint;
mod embedding_stable;
#[allow(dead_code)]
mod renaming_wire;
mod stable_rule_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Reject, Result, hash};
use embedding_joint::{Evidence, Mode, reject_facts, reject_joint};
use embedding_stable::hex;
use renaming_wire as rw;
use serde_json::{Value, json};
use stable_rule_wire::{PairError, Replay};
use std::{
    env,
    ffi::OsString,
    fs::File,
    io::{self, Read},
    process::ExitCode,
};
use verum_proof::{
    paid_embedding_stable as stable, paid_embedding_stable_joint as link,
    paid_embedding_stable_rule as rule,
};

fn identity() -> Result<Value> {
    let stable = embedding_stable::identity();
    let joint = embedding_joint::identity()?;
    if stable["anchor"] != joint["anchor"] {
        return Err(Reject::CheckerMismatch);
    }
    let checker = rw::checker(
        "Verum ASCII stable rule receipt checker v1",
        &[
            rule::PROFILE,
            link::PROFILE,
            stable["checker"].as_str().ok_or(Reject::Malformed)?,
            joint["checker"].as_str().ok_or(Reject::Malformed)?,
            include_str!("paid-embedding-stable-rule.rs"),
            include_str!("stable_rule_wire/mod.rs"),
            include_str!("../src/paid_embedding_stable_joint.rs"),
            include_str!("../src/paid_embedding_stable_rule.rs"),
            include_str!("../src/paid_embedding_stable_rule/receipt.rs"),
        ],
    );
    Ok(
        json!({"profile":rule::PROFILE, "checker":checker.to_hex().as_str(),
        "stable":stable,"joint":joint}),
    )
}

fn reject(out: &mut Value, e: rule::Error) {
    use link::Error as L;
    use rule::Error::*;
    let reason = match e {
        Approval | Link(L::Approval) => "approval_mismatch",
        Limit => "resource_exhausted",
        Ledger(e) => return rw::refuse(out, e),
        Binding(side) => {
            out["site"] = json!({"side":side});
            "binding_mismatch"
        }
        Link(L::Support(e)) => return embedding_stable::reject(out, e),
        Link(L::Facts(e)) => return reject_facts(out, e),
        Link(L::Joint(e)) => return reject_joint(out, e),
        Link(L::Owner(side)) => {
            out["site"] = json!({"side":side});
            "owner_mismatch"
        }
        Link(L::AmbiguousPivot { mentions }) => {
            out["pivot_mentions"] = json!(mentions);
            "ambiguous_pivot"
        }
        Link(L::Split { mentions, .. }) => {
            out["pivot_mentions"] = json!(mentions);
            "split_contacts"
        }
    };
    out["reason"] = json!(reason);
}

// The adapter itself enforces the limit, EOF and exact bytes. Keep just the
// last byte to distinguish a missing final LF from other receipt mismatches.
struct Tail<R>(R, Option<u8>);
impl<R: Read> Read for Tail<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.0.read(buf)?;
        if n != 0 {
            self.1 = Some(buf[n - 1]);
        }
        Ok(n)
    }
}

fn run(args: &[OsString], version: &Value, out: &mut Value) -> Result<()> {
    out["stage"] = json!("checker");
    if version["checker"] != rw::pin(&args[18])? {
        return Err(Reject::CheckerMismatch);
    }
    embedding_stable::with_registration(&args[..14], &version["stable"], out, |a, out| {
        if a.goal != stable::pin(a.registered, a.input.pin) {
            return Err(Reject::ApprovalMismatch);
        }
        out["stage"] = json!("sources");
        let dp = rw::pin(&args[15])?;
        let sources = embedding_joint::sources(a.input, &args[14], dp, &version["joint"])?;
        let bound = match sources.bind() {
            Ok(v) => v,
            Err(e) => {
                reject_facts(out, e);
                return Ok(());
            }
        };
        if let Some(side) = bound.owner_mismatch(|_| false)? {
            reject(out, rule::Error::Link(link::Error::Owner(side)));
            return Ok(());
        }
        if bound.jp != hash(rw::pin(&args[16])?)? {
            return Err(Reject::ApprovalMismatch);
        }
        out["stage"] = json!("rule");
        let b = link::pin(a.goal, bound.jp);
        let approved = hash(rw::pin(&args[17])?)?;
        let goal = link::Goal {
            selection: a.input.selection,
            extension: a.input.prior,
            facts: bound.prior,
        };
        let frozen = match rule::freeze(a.registered, approved, a.registry, a.entries, goal) {
            Ok(v) => v.with_prepared(a.input.prepared),
            Err(e) => {
                reject(out, e);
                return Ok(());
            }
        };
        a.describe(out);
        out["stable_pin"] = out["approval"].take();
        out["sources_blake3"] = json!(dp);
        out["facts_pin"] = hex(bound.fp);
        out["joint_pin"] = hex(bound.jp);
        out["link_pin"] = hex(b);
        out["rule_pin"] = hex(approved);
        if args[0] == "--freeze" {
            out["outcome"] = json!("frozen");
            return Ok(());
        }

        out["stage"] = json!("joint");
        let jfile = rw::pin(&args[20])?;
        let lfile = rw::pin(&args[22])?;
        let raw = embedding_anchor::file(&args[19], jfile)?;
        bound.with_packet(Mode::Joint, &raw, |item, evidence| {
            let Evidence::Joint(joint) = evidence else {
                return Err(Reject::InvalidProof);
            };
            let replay = Replay {
                frozen,
                approved,
                item,
                proof: link::Evidence { pin: b, joint },
            };
            out["stage"] = json!("ledger");
            let ledger = File::open(&args[21]).map_err(|_| Reject::Io)?;
            let mut receipt = Tail(io::stdin().lock(), None);
            use rule::receipt::Error as E;
            match replay.confirm(ledger, hash(lfile)?, &mut receipt, |c| hex(c.pin)) {
                Err(PairError::Ledger(e)) => return Err(e),
                Err(PairError::Receipt(E::Rule(e))) => {
                    out["stage"] = json!(match &e {
                        rule::Error::Link(_) => "joint",
                        rule::Error::Ledger(_) => "ledger",
                        _ => "rule",
                    });
                    reject(out, e);
                }
                result => {
                    out["stage"] = json!("receipt");
                    match result {
                        Ok(pin) => {
                            out["outcome"] = json!("confirmed_rule_receipt");
                            out["confirmed_pin"] = pin;
                            out["joint_blake3"] = json!(jfile);
                            out["ledger_blake3"] = json!(lfile);
                        }
                        Err(PairError::ReceiptIo) => return Err(Reject::Io),
                        Err(PairError::Receipt(E::Limit)) => return Err(Reject::ResourceExhausted),
                        Err(PairError::Receipt(E::Encoding)) => {
                            out["reason"] = json!("receipt_encoding")
                        }
                        Err(PairError::Receipt(E::Mismatch)) => {
                            out["reason"] = json!(if receipt.1 == Some(b'\n') {
                                "receipt_mismatch"
                            } else {
                                "receipt_unterminated"
                            })
                        }
                        _ => return Err(Reject::InvalidProof),
                    }
                }
            }
            Ok(())
        })
    })
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(24).collect::<Box<[_]>>();
    let Ok(version) = identity() else {
        return ExitCode::from(2);
    };
    match args.as_ref() {
        [flag] if flag == "--identity" => return embedding_anchor::output(&version, 0),
        [flag, ..]
            if (flag == "--freeze" && args.len() == 19)
                || (flag == "--replay" && args.len() == 23) => {}
        _ => {
            eprintln!(
                "usage: paid-embedding-stable-rule --identity | --freeze REGISTRY RPIN R LESSONS LPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN G WPIN SOURCES DPIN JPIN P CHECKER | --replay <same arguments> JOINT JFILEPIN LEDGER LFILEPIN < RECEIPT"
            );
            return ExitCode::from(2);
        }
    }
    let mut out = version.clone();
    out["outcome"] = json!("unknown");
    if let Err(e) = run(&args, &version, &mut out) {
        out["reason"] = json!(e);
    }
    embedding_anchor::output(&out, u8::from(out["outcome"] == "unknown"))
}
