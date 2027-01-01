//! --freeze PREFIX SHA256 REQUEST SHA256 D B3 P B3 RULES B3 REGISTRY B3 ATTEMPTS B3
//! PREFIX contains profile, checker, plan, programs, first, entry. Plan, first and
//! entry use paid-chain objects. Programs cover all original worlds in order.
//! The consumer approves all seven digests and pins the executable separately.
//! A frozen continuation is a pre-ACK check. No execution or payment is issued.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{
    admission::MAX_BYTES, paid_admission as admission, paid_attempts, paid_chain as chain,
    paid_continuation as model, paid_domain, paid_provenance as provenance,
};
use wire::Object;

const WIDTH: usize = 128;
const DOMAIN: &str = "081c0dac1e5f43d925f08c1f8874b61ea8bbe4d303293f5b38e4bc74ac3d49da";
const ORIGIN: &str = "09c3ad3c856ae46f2f2a0497d48242ca9434324239c6cbb5f9589c634bfb48fd";
const ATTEMPTS: &str = "d0e1ec844aedb62ad9ecc4d96f401f107fe78bc7d3d66f0dd40725aa901ba50e";

fn identity() -> Value {
    // Reproduce the existing admission identity so its registry stays intact.
    let digest = |context: &str, texts: &[&str]| {
        let mut h = blake3::Hasher::new_derive_key(context);
        for text in texts {
            h.update(&(text.len() as u64).to_le_bytes());
            h.update(text.as_bytes());
        }
        h.update(&(MAX_BYTES as u64).to_le_bytes());
        h.finalize().to_hex()
    };
    let admission = digest(
        "Verum pre-ACK admission checker v1",
        &[
            admission::PROFILE,
            include_str!("paid-admission.rs"),
            include_str!("credit_wire/mod.rs"),
            include_str!("../src/paid_admission.rs"),
            include_str!("../src/paid_attempts.rs"),
            include_str!("../src/paid_domain.rs"),
            include_str!("../src/paid_provenance.rs"),
            include_str!("../src/paid_prior.rs"),
            include_str!("../src/paid_readers.rs"),
            include_str!("../src/paid_suffix.rs"),
        ],
    );
    let checker = digest(
        "Verum paid continuation checker v1",
        &[
            model::PROFILE,
            admission.as_str(),
            include_str!("paid-continuation.rs"),
            include_str!("graph_replay/wire.rs"),
            include_str!("../src/paid_continuation.rs"),
            include_str!("../src/paid_chain.rs"),
        ],
    );
    json!({"profile":model::PROFILE,"checker":checker.as_str(),
        "admission_checker":admission.as_str(),"domain_checker":DOMAIN,
        "provenance_checker":ORIGIN,"attempts_checker":ATTEMPTS})
}

type Table<T> = Rows<Object<T>, WIDTH>;
macro_rules! record {
    ($name:ident { $($key:ident : $ty:ty),* $(,)? }) => {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct $name { $($key: $ty),* }
    };
}
record!(Prefix {
    profile: Name, checker: Name, plan: Object<Plan>, programs: Table<Program>,
    first: Object<Publication>, entry: Object<Entry>,
});
record!(Plan { session: Name, budget: u64, probes: Table<Probe>, worlds: Table<World> });
record!(World { id: Name, decision: Name, predictions: Rows<Option<Name>, WIDTH> });
record!(Program {
    id: Name,
    cue: Name,
    rule_json: Name
});
record!(Publication {
    session: Name, pin: Name, probe: Name, cost: u64, predictions: Table<Prediction>,
});
record!(Prediction {
    world: Name,
    observation: Name,
    decision: Name
});

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Probe {
    id: Name,
    cost: u64,
    #[serde(deserialize_with = "Option::deserialize")]
    available: Option<bool>,
}

// Plain optional fields would silently equate null and omission.
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    kind: Name,
    #[serde(default, deserialize_with = "present")]
    reply: Option<Name>,
    #[serde(default, deserialize_with = "present")]
    observed: Option<Name>,
    #[serde(default, deserialize_with = "present")]
    signal: Option<Name>,
    #[serde(default, deserialize_with = "present")]
    survivors: Option<Rows<usize, WIDTH>>,
}

impl Entry {
    fn view(&self) -> Result<chain::Entry<'_>> {
        let parts = (
            self.kind.as_ref(),
            self.reply.as_deref(),
            self.observed.as_deref(),
            self.signal.as_deref(),
            self.survivors.as_ref(),
        );
        Ok(match parts {
            ("interrupted", None, None, None, None) => chain::Entry::Interrupted,
            ("loss", None, Some(observed), None, None) => chain::Entry::Loss { observed },
            ("unmeasured", Some(reply), Some(observed), None, None) => {
                chain::Entry::Unmeasured { reply, observed }
            }
            ("measured", Some(reply), Some(observed), Some(signal), Some(rows)) => {
                chain::Entry::Measured {
                    reply,
                    observed,
                    signal,
                    survivors: rows.get()?,
                }
            }
            _ => return Err(Reject::Malformed),
        })
    }
}

// Never infer an original index merely from the row number of a failed
// publication. For a local source error look up the actual proposed ID
// in the independent prefix. Unknown or duplicate IDs remain unattributed.
fn original(domain: &[u8], plan: chain::Plan<'_>, local: usize) -> Option<usize> {
    #[derive(Deserialize)]
    struct Domain {
        predictions: Table<Id>,
    }
    #[derive(Deserialize)]
    struct Id {
        id: Name,
    }
    // Admission has already decoded the strict domain before origin replay.
    let Object(d): Object<Domain> = serde_json::from_slice(domain).ok()?;
    let id = &d.predictions.get().ok()?.get(local)?.0.id;
    let mut indices = plan
        .worlds
        .iter()
        .enumerate()
        .filter(|(_, w)| w.id == id.as_ref());
    let (i, _) = indices.next()?;
    indices.next().is_none().then_some(i)
}

fn reason(f: model::Failure, prefix: model::Prefix<'_>, d: &[u8], r: &mut Value) -> &'static str {
    use model::Failure as F;
    match f {
        F::Plan => "plan_mismatch",
        F::Roster => "program_roster_mismatch",
        F::Malformed => "malformed",
        F::Program { local, original } => {
            r["local"] = json!(local);
            r["original"] = json!(original);
            "program_mismatch"
        }
        F::Chain(error) => {
            use chain::Failure::*;
            r["stage"] = json!("chain");
            let (code, step) = match error {
                Limit => return "resource_exhausted",
                InvalidPlan => return "invalid_plan",
                Session(i) => ("session_mismatch", i),
                NoChoice(i) => ("no_choice", i),
                Selection(i) => ("selection_mismatch", i),
                Pin(i) => ("pin_mismatch", i),
                Roster(i) => ("roster_mismatch", i),
                Receipt(i) => ("receipt_mismatch", i),
                Survivors(i) => ("survivors_mismatch", i),
                InvalidSignal(i) => ("invalid_signal", i),
                InterruptedPrefix => ("interrupted_prefix", 0),
                ForecastRow { step, row } => {
                    r["local"] = json!(row);
                    r["original"] = if step == 0 {
                        json!(row)
                    } else {
                        json!(original(d, prefix.plan, row))
                    };
                    ("forecast_row_mismatch", step)
                }
            };
            r["step"] = json!(step);
            code
        }
        F::Admission(error) => {
            use admission::Failure::*;
            use provenance::Failure as P;
            r["stage"] = json!("admission");
            let mut at = |local: usize, code: &'static str| {
                r["local"] = json!(local);
                r["original"] = json!(original(d, prefix.plan, local));
                code
            };
            match error {
                Limit | Inventory(paid_attempts::Failure::Limit) | Origin(P::Limit) => {
                    "resource_exhausted"
                }
                Malformed => "malformed",
                Unsupported | Origin(P::Unsupported) => "unsupported",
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
                Target(i) => at(i, "target_mismatch"),
                Attempt(i) => {
                    r["attempt"] = json!(i);
                    "attempt_mismatch"
                }
                Inventory(paid_attempts::Failure::DuplicateKey(i)) => {
                    r["attempt"] = json!(i);
                    "duplicate_key"
                }
                Inventory(_) => "invalid_inventory",
                Origin(P::Roster) => "roster_mismatch",
                Origin(P::Cue(i)) => at(i, "cue_mismatch"),
                Origin(P::Uncovered(i)) => at(i, "uncovered"),
                Origin(P::Incomplete(i)) => at(i, "incomplete_paths"),
                Origin(P::Source(i)) | Origin(P::Domain(paid_domain::Failure::Support(i))) => {
                    at(i, "support_mismatch")
                }
                Origin(P::Domain(_)) => "invalid_domain",
            }
        }
    }
}

fn read(path: &OsStr) -> Result<Box<[u8]>> {
    Ok(frame(File::open(path).map_err(|_| Reject::Io)?, &mut None)?.into_boxed_slice())
}

fn pin(s: &OsStr) -> Result<[u8; 32]> {
    hash(s.to_str().ok_or(Reject::Malformed)?)
}

fn verify(args: &[OsString], r: &mut Value) -> Result<()> {
    let [src, sha, q, qs, d, ds, p, ps, rules, rs, g, gs, a, at] = args else {
        return Err(Reject::Malformed);
    };
    let expected = pin(sha)?;
    let pins = admission::Pins {
        request_sha256: pin(qs)?,
        d_blake3: pin(ds)?,
        p_blake3: pin(ps)?,
        rules_blake3: pin(rs)?,
        registry_blake3: pin(gs)?,
        attempts_blake3: pin(at)?,
    };
    let raw = read(src)?;
    let actual: [u8; 32] = Sha256::digest(&raw).into();
    if expected != actual {
        r["reason"] = json!("prefix_mismatch");
        return Ok(());
    }
    r["prefix_sha256"] = json!(sha.to_str().ok_or(Reject::Malformed)?);
    let Object(f): Object<Prefix> = serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
    if f.profile.as_ref() != model::PROFILE {
        return Err(Reject::ProfileMismatch);
    }
    if r["checker"].as_str() != Some(f.checker.as_ref()) {
        return Err(Reject::CheckerMismatch);
    }
    let plan = &f.plan.0;
    let probes = plan
        .probes
        .get()?
        .iter()
        .map(|Object(p)| chain::Probe {
            id: &p.id,
            cost: p.cost,
            available: p.available,
        })
        .collect::<Box<[_]>>();
    let worlds = plan.worlds.get()?;
    let signals = worlds
        .iter()
        .map(|Object(w)| {
            Ok(w.predictions
                .get()?
                .iter()
                .map(Option::as_deref)
                .collect::<Box<[_]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let worlds = worlds
        .iter()
        .zip(signals.iter())
        .map(|(Object(w), cells)| chain::World {
            id: &w.id,
            decision: &w.decision,
            predictions: cells,
        })
        .collect::<Box<[_]>>();
    let programs = f
        .programs
        .get()?
        .iter()
        .map(|Object(p)| provenance::Program {
            id: &p.id,
            cue: &p.cue,
            rule_json: &p.rule_json,
        })
        .collect::<Box<[_]>>();
    let first = &f.first.0;
    let predictions = first
        .predictions
        .get()?
        .iter()
        .map(|Object(w)| chain::Published {
            world: &w.world,
            observation: &w.observation,
            decision: &w.decision,
        })
        .collect::<Box<[_]>>();
    let prefix = model::Prefix {
        plan: chain::Plan {
            session: &plan.session,
            budget: plan.budget,
            probes: &probes,
            worlds: &worlds,
        },
        programs: &programs,
        first: chain::Forecast {
            session: &first.session,
            pin: &first.pin,
            probe: &first.probe,
            cost: first.cost,
            predictions: &predictions,
        },
        entry: f.entry.0.view()?,
    };
    r["stage"] = json!("continuation");
    let [q, d, p, rules, g, a] = [
        read(q)?,
        read(d)?,
        read(p)?,
        read(rules)?,
        read(g)?,
        read(a)?,
    ];
    let submitted = admission::Inputs {
        request: &q,
        d: &d,
        p: &p,
        rules: &rules,
        registry: &g,
        attempts: &a,
    };
    let checkers = admission::Checkers {
        admission: r["admission_checker"]
            .as_str()
            .ok_or(Reject::CheckerMismatch)?,
        domain: DOMAIN,
        provenance: ORIGIN,
        attempts: ATTEMPTS,
    };
    match model::freeze(prefix, checkers, pins, submitted) {
        Err(f) => {
            let code = reason(f, prefix, &d, r);
            r["reason"] = json!(code);
        }
        Ok(frozen) => {
            let admission = frozen.admission.receipt();
            let mut h = blake3::Hasher::new_derive_key(model::PROFILE);
            h.update(&actual);
            h.update(&admission);
            r["outcome"] = json!("frozen");
            r["admission_blake3"] = json!(blake3::Hash::from(admission).to_hex().as_str());
            r["continuation_blake3"] = json!(h.finalize().to_hex().as_str());
            r["original"] = json!(frozen.original);
            r["remaining_after_first"] = json!(frozen.remaining);
            r["selected"] = json!(frozen.admission.selected());
            r["publication_pin"] = json!(frozen.admission.publication().0);
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).take(16).collect();
    let mut r = identity();
    let status = match args.as_ref() {
        [mode] if mode == "--identity" => 0,
        [mode, args @ ..] if mode == "--freeze" => {
            r["outcome"] = json!("unknown");
            r["stage"] = json!("prefix");
            r["execution"] = json!("not_checked");
            r["delivery"] = json!("not_checked");
            r["payment"] = json!("not_checked");
            r["decision"] = Value::Null;
            if let Err(e) = verify(args, &mut r) {
                r["reason"] = json!(e);
            }
            if r["outcome"] == "frozen" { 0 } else { 2 }
        }
        _ => {
            r["outcome"] = json!("unknown");
            r["reason"] = json!("arguments");
            2
        }
    };
    if writeln!(io::stdout().lock(), "{r}").is_err() {
        return ExitCode::from(2);
    }
    ExitCode::from(status)
}
