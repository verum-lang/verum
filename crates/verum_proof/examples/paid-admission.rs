//! Admission binds exact request bytes and a paid-attempts P before any ACK.
//! A conditional slot check consumes raw text only after the admission matches.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
use credit_wire::{Reject, Result, frame, hash};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{admission::MAX_BYTES, paid_admission as model, paid_attempts, paid_provenance};

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum pre-ACK admission checker v1");
    for item in [
        model::PROFILE,
        include_str!("paid-admission.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("../src/paid_admission.rs"),
        include_str!("../src/paid_attempts.rs"),
        include_str!("../src/paid_domain.rs"),
        include_str!("../src/paid_provenance.rs"),
        include_str!("../src/paid_prior.rs"),
        include_str!("../src/paid_readers.rs"),
        include_str!("../src/paid_suffix.rs"),
    ] {
        h.update(&(item.len() as u64).to_le_bytes());
        h.update(item.as_bytes());
    }
    h.update(&(MAX_BYTES as u64).to_le_bytes());
    json!({"profile":model::PROFILE,"checker":h.finalize().to_hex().as_str()})
}
fn read(path: &OsStr) -> Result<Box<[u8]>> {
    Ok(frame(File::open(path).map_err(|_| Reject::Io)?, &mut None)?.into_boxed_slice())
}
fn pin(s: &OsStr) -> Result<[u8; 32]> {
    hash(s.to_str().ok_or(Reject::Malformed)?)
}
fn refuse(r: &mut Value, f: model::Failure) {
    use model::Failure::*;
    let code = match f {
        Limit => "resource_exhausted",
        Malformed => "malformed",
        Unsupported => "unsupported",
        Open => "open",
        Exhausted => "exhausted",
        Profile => "profile_mismatch",
        Checker => "checker_mismatch",
        RequestPin => "request_mismatch",
        DomainPin => "domain_pin_mismatch",
        PriorPin => "prior_pin_mismatch",
        RulesPin => "rules_pin_mismatch",
        RegistryPin => "registry_pin_mismatch",
        AttemptsPin => "attempts_pin_mismatch",
        DomainMismatch => "domain_mismatch",
        RulesMismatch => "rules_mismatch",
        Context => "context_mismatch",
        Frame => "frame_mismatch",
        Price => "price_mismatch",
        Publication => "publication_mismatch",
        Target(i) => {
            r["prediction"] = json!(i);
            "target_mismatch"
        }
        Attempt(i) => {
            r["attempt"] = json!(i);
            "attempt_mismatch"
        }
        Inventory(paid_attempts::Failure::DuplicateKey(i)) => {
            r["attempt"] = json!(i);
            "duplicate_key"
        }
        Inventory(paid_attempts::Failure::Limit) => "resource_exhausted",
        Inventory(_) => "invalid_inventory",
        Origin(f) => {
            use paid_provenance::Failure as P;
            match f {
                P::Limit => "resource_exhausted",
                P::Unsupported => "unsupported",
                P::Roster => "roster_mismatch",
                P::Cue(i) => {
                    r["prediction"] = json!(i);
                    "cue_mismatch"
                }
                P::Uncovered(i) => {
                    r["prediction"] = json!(i);
                    "uncovered"
                }
                P::Incomplete(i) => {
                    r["prediction"] = json!(i);
                    "incomplete_paths"
                }
                P::Source(i) => {
                    r["prediction"] = json!(i);
                    "support_mismatch"
                }
                P::Domain(_) => "invalid_domain",
            }
        }
    };
    r["reason"] = json!(code);
}

fn run(files: &[OsString], extra: &[OsString], r: &mut Value) -> Result<()> {
    let [q, qsha, d, dp, p, pp, rules, rp, g, gp, a, ap] = files else {
        return Err(Reject::Malformed);
    };
    let approved = model::Pins {
        request_sha256: pin(qsha)?,
        d_blake3: pin(dp)?,
        p_blake3: pin(pp)?,
        rules_blake3: pin(rp)?,
        registry_blake3: pin(gp)?,
        attempts_blake3: pin(ap)?,
    };
    let [q, d, p, rules, g, a] = [
        read(q)?,
        read(d)?,
        read(p)?,
        read(rules)?,
        read(g)?,
        read(a)?,
    ];
    let input = model::Inputs {
        request: &q,
        d: &d,
        p: &p,
        rules: &rules,
        registry: &g,
        attempts: &a,
    };
    // This profile composes the released domain, origin and serial contracts.
    // Their independent executables are checked in the differential suite.
    let checkers = model::Checkers {
        admission: r["checker"].as_str().ok_or(Reject::CheckerMismatch)?,
        domain: "081c0dac1e5f43d925f08c1f8874b61ea8bbe4d303293f5b38e4bc74ac3d49da",
        provenance: "09c3ad3c856ae46f2f2a0497d48242ca9434324239c6cbb5f9589c634bfb48fd",
        attempts: "d0e1ec844aedb62ad9ecc4d96f401f107fe78bc7d3d66f0dd40725aa901ba50e",
    };
    let frozen = match model::freeze(checkers, approved, input) {
        Ok(v) => v,
        Err(f) => {
            refuse(r, f);
            return Ok(());
        }
    };
    let receipt = frozen.receipt();
    if let [claim, raw_pin] = extra {
        r["stage"] = json!("slot");
        if pin(claim)? != receipt {
            r["reason"] = json!("admission_mismatch");
            return Ok(());
        }
        let expected = pin(raw_pin)?;
        let bytes = frame(io::stdin().lock(), &mut None)?;
        let reply = std::str::from_utf8(&bytes).map_err(|_| Reject::Malformed)?;
        let (forecast, probe) = frozen.publication();
        let compact =
            serde_json::to_vec(&(forecast, probe, reply)).map_err(|_| Reject::Malformed)?;
        let actual: [u8; 32] = Sha256::digest(compact).into();
        if actual != expected {
            r["reason"] = json!("observed_mismatch");
            return Ok(());
        }
        match frozen.slot(reply) {
            Ok(Some(s)) => {
                r["applicability"] = json!("inside_frame");
                r["slot_utf16"] = json!({"start":s.start,"end":s.end});
            }
            Ok(None) => {
                r["applicability"] = json!("outside_frame");
                r["slot_utf16"] = Value::Null;
            }
            Err(f) => {
                refuse(r, f);
                return Ok(());
            }
        }
        r["observed_sha256"] = json!(raw_pin.to_str().ok_or(Reject::Malformed)?);
        r["outcome"] = json!("classified");
    } else {
        r["outcome"] = json!("frozen");
    }
    r["admission_blake3"] = json!(blake3::Hash::from(receipt).to_hex().as_str());
    r["attempts_blake3"] = json!(ap.to_str().ok_or(Reject::Malformed)?);
    r["request_sha256"] = json!(qsha.to_str().ok_or(Reject::Malformed)?);
    r["selected"] = json!(frozen.selected());
    r["attempts"] = json!(frozen.keys().count());
    r["targets"] = json!(frozen.targets().count());
    Ok(())
}
fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    let mut response = identity();
    let rc = match args.as_ref() {
        [arg] if arg == "--identity" => 0,
        [mode, files @ ..]
            if (mode == "--freeze" && files.len() == 12)
                || (mode == "--slot" && files.len() == 14) =>
        {
            let (files, extra) = files.split_at(12);
            response["outcome"] = json!("unknown");
            response["stage"] = json!("admission");
            response["applicability"] = json!("not_checked");
            response["execution"] = json!("not_checked");
            response["payment"] = json!("not_checked");
            response["delivery"] = json!("not_checked");
            response["decision"] = Value::Null;
            if let Err(e) = run(files, extra, &mut response) {
                response["reason"] = json!(e)
            }
            if response["outcome"] == "unknown" {
                1
            } else {
                0
            }
        }
        _ => {
            eprintln!(
                "usage: paid-admission --identity | --freeze Q SHA D DP P PP RULES RP REG GP ATTEMPTS AP | --slot <same arguments> ADMISSION OBSERVED < RAW"
            );
            return ExitCode::from(2);
        }
    };
    let mut out = io::stdout().lock();
    if serde_json::to_writer(&mut out, &response).is_err()
        || out.write_all(b"\n").is_err()
        || out.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
