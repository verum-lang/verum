//! one-loss-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json
//!
//! Independently pin the executable. --identity returns the profile and
//! structural checker ID only. The reviewer fixes the approval bytes,
//! including any final LF, before receiving evidence. Each file is a single
//! JSON object up to 1 MiB. BLAKE3 digests use lowercase hexadecimal.
//!
//! Approval contains profile, checker, coverage ("closed" or "open") and
//! goal. Evidence contains approval_blake3, its own input, worst_cost and
//! nodes. Goal and input each have scope (manifest and revision), session,
//! budget, probes [{id,cost,available}] and worlds [{id,decision,predictions}].
//! At most 128 probes and worlds. Decisions denote whole physical addresses.
//! An unknown forecast is a null entry in the ordered predictions array.
//!
//! Nodes form a forward tree rooted at 0. Use {"kind":"ask","probe":0,
//! "cost":1,"branches":[["signal",1]],"absent":2} or {"kind":"decide",
//! "decision":"D","worlds":["w0"]}. Child and probe indices start at zero.
//! Ask requires absent:null exactly after a loss. Prices and budgets are u64 JSON
//! integers, returned worst_cost is a decimal string.
//!
//! Exit 0 for finite_one_loss or identity, 1 unknown, 2 usage or output error.
//! A checked tree gives no minimum, universal theorem or channel guarantee.
#[allow(dead_code)]
mod credit_wire;
#[path = "graph_replay/wire.rs"]
#[allow(dead_code)]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, frame};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    one_loss::{self, Failure, Input, Node, Probe, World},
};
use wire::Object;

const PROFILE: &str = "verum-one-loss/1";

fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum finite one-loss replay v1");
    for text in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("../src/one_loss.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("one-loss-replay.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    for bound in [MAX_BYTES, MAX_NODES] {
        h.update(&(bound as u64).to_le_bytes());
    }
    h.finalize()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    profile: Name,
    checker: Name,
    coverage: Name,
    goal: Object<Model>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    approval_blake3: Name,
    input: Object<Model>,
    worst_cost: u64,
    nodes: Rows<Object<Step>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Model {
    scope: Name,
    session: Name,
    budget: u64,
    probes: Rows<Object<Column>, 128>,
    worlds: Rows<Object<Row>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Column {
    id: Name,
    cost: u64,
    #[serde(deserialize_with = "Option::deserialize")]
    available: Option<bool>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    id: Name,
    decision: Name,
    predictions: Rows<Option<Name>, 128>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Step {
    Ask {
        probe: usize,
        cost: u64,
        branches: Rows<(Name, usize), 128>,
        #[serde(deserialize_with = "Option::deserialize")]
        absent: Option<usize>,
    },
    Decide {
        decision: Name,
        worlds: Rows<Name, 128>,
    },
}

impl Model {
    fn with_input<T>(&self, run: impl FnOnce(Input<'_>) -> Result<T>) -> Result<T> {
        let probes: Box<[_]> = self
            .probes
            .get()?
            .iter()
            .map(|Object(p)| Probe {
                id: &p.id,
                cost: p.cost,
                available: p.available,
            })
            .collect();
        let rows = self.worlds.get()?;
        let signals = rows
            .iter()
            .map(|Object(w)| {
                Ok(w.predictions
                    .get()?
                    .iter()
                    .map(Option::as_deref)
                    .collect::<Box<[_]>>())
            })
            .collect::<Result<Box<[_]>>>()?;
        let worlds: Box<[_]> = rows
            .iter()
            .zip(signals.iter())
            .map(|(Object(w), predictions)| World {
                id: &w.id,
                decision: &w.decision,
                predictions,
            })
            .collect();
        run(Input {
            scope: &self.scope,
            session: &self.session,
            budget: self.budget,
            probes: &probes,
            worlds: &worlds,
        })
    }
}

type Labels<'a> = (Box<[(&'a str, usize)]>, Box<[&'a str]>);
impl Step {
    fn labels(&self) -> Result<Labels<'_>> {
        Ok(match self {
            Step::Ask { branches, .. } => (
                branches
                    .get()?
                    .iter()
                    .map(|(s, i)| (s.as_ref(), *i))
                    .collect(),
                Box::default(),
            ),
            Step::Decide { worlds, .. } => (
                Box::default(),
                worlds.get()?.iter().map(|w| w.as_ref()).collect(),
            ),
        })
    }
}

impl Evidence {
    fn check(&self, goal: Input<'_>, input: Input<'_>) -> Result<Value> {
        let steps = self.nodes.get()?;
        // Borrow decoded UTF-8 strings, including escaped JSON names. Only
        // the checker assigns live worlds, charges prices and follows edges.
        let data = steps
            .iter()
            .map(|Object(step)| step.labels())
            .collect::<Result<Box<[_]>>>()?;
        let nodes: Box<[_]> = steps
            .iter()
            .zip(data.iter())
            .map(|(Object(step), (branches, worlds))| match step {
                Step::Ask {
                    probe,
                    cost,
                    absent,
                    ..
                } => Node::Ask {
                    probe: *probe,
                    cost: *cost,
                    branches,
                    absent: *absent,
                },
                Step::Decide { decision, .. } => Node::Decide { decision, worlds },
            })
            .collect();
        let tree = one_loss::Evidence {
            input,
            nodes: &nodes,
            worst_cost: self.worst_cost,
        };
        Ok(
            match one_loss::replay(one_loss::Goal::Closed(goal), &tree) {
                Ok(checked) => json!({"outcome":"finite_one_loss","reason":null,"site":null,
                "worst_cost":checked.worst_cost().to_string(),"histories":checked.histories(),
                "nodes":checked.nodes().len()}),
                Err(failure) => refusal(failure),
            },
        )
    }
}

fn refusal(failure: Failure) -> Value {
    use Failure::*;
    let at = |i: usize| json!({"node":i});
    let (reason, site) = match failure {
        Open => ("open", Value::Null),
        Unsupported => ("unsupported", Value::Null),
        ResourceExhausted => ("resource_exhausted", Value::Null),
        InvalidScope => ("invalid_scope", Value::Null),
        InputMismatch => ("input_mismatch", Value::Null),
        Tree(i) => ("invalid_tree", at(i)),
        Decision(i) => ("wrong_decision", at(i)),
        Unavailable(i) => ("unavailable_probe", at(i)),
        Repeated(i) => ("repeated_probe", at(i)),
        Price(i) => ("price_mismatch", at(i)),
        OverBudget(i) => ("over_budget", at(i)),
        UnknownForecast { node, world } => ("unknown_forecast", json!({"node":node,"world":world})),
        Branches(i) => ("branch_coverage", at(i)),
        Loss(i) => ("loss_coverage", at(i)),
        WorstCost => ("worst_cost_mismatch", Value::Null),
    };
    json!({"outcome":"unknown","reason":reason,"site":site})
}

fn process(file: io::Result<impl Read>, pin: &str, submitted: impl Read) -> (u8, Value) {
    let checker = checker_identity().to_hex();
    let (mut approval_digest, mut evidence_digest) = (None, None);
    let check = (|| {
        let bytes = frame(file.map_err(|_| Reject::Io)?, &mut approval_digest)?;
        if approval_digest.as_deref() != Some(pin) {
            return Err(Reject::ApprovalMismatch);
        }
        let Object(a): Object<Approval> =
            serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
        drop(bytes);
        if a.profile.as_ref() != PROFILE {
            return Err(Reject::ProfileMismatch);
        }
        if a.checker.as_ref() != checker.as_str() {
            return Err(Reject::CheckerMismatch);
        }
        match a.coverage.as_ref() {
            "closed" => {}
            "open" => return Ok(refusal(Failure::Open)),
            _ => return Err(Reject::Unsupported),
        }
        a.goal.0.with_input(|goal| {
            let raw = frame(submitted, &mut evidence_digest)?;
            let Object(e): Object<Evidence> =
                serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
            drop(raw);
            if e.approval_blake3.as_ref() != pin {
                return Err(Reject::InputMismatch);
            }
            e.input.0.with_input(|input| e.check(goal, input))
        })
    })();
    let mut reply =
        check.unwrap_or_else(|reason| json!({"outcome":"unknown","reason":reason,"site":null}));
    reply["profile"] = json!(PROFILE);
    reply["checker"] = json!(checker.as_str());
    reply["approval_blake3"] = json!(approval_digest);
    reply["evidence_blake3"] = json!(evidence_digest);
    (u8::from(reply["outcome"] != "finite_one_loss"), reply)
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (code, reply) = match (args.next(), args.next(), args.next()) {
        (Some(flag), None, None) if flag == "--identity" => (
            0,
            json!({
                "profile":PROFILE,"checker":checker_identity().to_hex().as_str(),"outcome":"identity"
            }),
        ),
        (Some(path), Some(digest), None) => {
            let Some(pin) = digest.to_str() else {
                return ExitCode::from(2);
            };
            process(File::open(path), pin, io::stdin().lock())
        }
        _ => {
            eprintln!("usage: one-loss-replay --identity | APPROVAL.json APPROVAL_BLAKE3");
            return ExitCode::from(2);
        }
    };
    let mut out = io::stdout().lock();
    if writeln!(out, "{reply}").and_then(|_| out.flush()).is_err() {
        return ExitCode::from(2);
    }
    ExitCode::from(code)
}

#[cfg(test)]
#[path = "../tests/one_loss/client.rs"]
mod tests;
