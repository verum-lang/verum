//! Check the complete frame inventory and strategy before opening a journal.
//! one-loss-execution --plan APPROVAL A_HASH < TREE
//! one-loss-execution --replay APPROVAL A_HASH TREE T_HASH PLAN_HASH WORLD J_HASH < JOURNAL
//!
//! Each input is a separate bounded JSON object. Pin the executable and
//! approval independently. Retain *both* tree hashes and the trial world
//! before execution. Neither mode proves chronology or physical extraction.
#[allow(dead_code)]
mod credit_wire;
#[path = "graph_replay/wire.rs"]
#[allow(dead_code)]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    common_reply::{self as common, Inventory, Key, Kind, Reader, Support},
    one_loss::{self, Input, Node, Probe, World},
    one_loss_execution::{self as execution, Entry, Offer, Reason, Status},
};
use wire::Object;

const PROFILE: &str = "verum-one-loss-execution/1";

fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum finite one-loss execution client v1");
    for text in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("../src/common_reply.rs"),
        include_str!("../src/one_loss.rs"),
        include_str!("../src/one_loss_execution.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("one-loss-execution.rs"),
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
    goal: Object<Table>,
    inventory: Object<Roster>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Tree {
    approval_blake3: Name,
    input: Object<Table>,
    inventory: Object<Roster>,
    worst_cost: u64,
    nodes: Rows<Object<Step>>,
}

// Keep the table and node JSON shapes of the independently pinned v1
// client. Its private types cannot move without changing that checker ID.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Table {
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Roster {
    keys: Rows<Object<FineKey>, 128>,
    frames: Rows<Name, 128>,
    readers: Rows<Object<ReaderRow>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FineKey {
    form: Name,
    slot: u64,
    context: Name,
    #[serde(deserialize_with = "Option::deserialize")]
    frame: Option<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReaderRow {
    id: Name,
    kind: Name,
    menus: Rows<Option<Name>, 128>,
}

fn mask(s: &str) -> Result<u128> {
    if s.len() != 32 || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(Reject::Malformed);
    }
    u128::from_str_radix(s, 16).map_err(|_| Reject::Malformed)
}

// Both independently decoded inputs use this adapter. Retain the exact
// reader, key and column orders, even for unused probes and empty menus.
fn with_domain<T>(
    table: &Table,
    roster: &Roster,
    run: impl FnOnce(Input<'_>, Inventory<'_>) -> Result<T>,
) -> Result<T> {
    let probes: Box<[_]> = table
        .probes
        .get()?
        .iter()
        .map(|Object(p)| Probe {
            id: &p.id,
            cost: p.cost,
            available: p.available,
        })
        .collect();
    let rows = table.worlds.get()?;
    let predictions = rows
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
        .zip(predictions.iter())
        .map(|(Object(w), signals)| World {
            id: &w.id,
            decision: &w.decision,
            predictions: signals,
        })
        .collect();
    let keys: Box<[_]> = roster
        .keys
        .get()?
        .iter()
        .map(|Object(k)| Key {
            form: &k.form,
            slot: k.slot,
            context: &k.context,
            frame: k.frame,
        })
        .collect();
    let frames: Box<[_]> = roster.frames.get()?.iter().map(Name::as_ref).collect();
    let sources = roster.readers.get()?;
    let menus = sources
        .iter()
        .map(|Object(r)| {
            r.menus
                .get()?
                .iter()
                .map(|m| m.as_deref().map(mask).transpose())
                .collect::<Result<Box<[_]>>>()
        })
        .collect::<Result<Box<[_]>>>()?;
    let readers = sources
        .iter()
        .zip(menus.iter())
        .map(|(Object(r), cells)| {
            let kind = match r.kind.as_ref() {
                "fine" => Kind::Fine,
                "fixed" => Kind::Fixed,
                _ => return Err(Reject::Unsupported),
            };
            Ok(Reader {
                id: &r.id,
                kind,
                menus: cells,
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    run(
        Input {
            scope: &table.scope,
            session: &table.session,
            budget: table.budget,
            probes: &probes,
            worlds: &worlds,
        },
        Inventory {
            keys: &keys,
            frames: &frames,
            readers: &readers,
        },
    )
}

type Labels<'a> = (Box<[(&'a str, usize)]>, Box<[&'a str]>);

impl Step {
    fn labels(&self) -> Result<Labels<'_>> {
        Ok(match self {
            Self::Ask { branches, .. } => (
                branches
                    .get()?
                    .iter()
                    .map(|(s, i)| (s.as_ref(), *i))
                    .collect(),
                Box::default(),
            ),
            Self::Decide { worlds, .. } => (
                Box::default(),
                worlds.get()?.iter().map(Name::as_ref).collect(),
            ),
        })
    }
}

impl Tree {
    fn check(
        &self,
        goal: common::Goal<'_>,
        reply: &mut Value,
        trial: Option<Trial<'_>>,
        journal: impl Read,
    ) -> Result<()> {
        let steps = self.nodes.get()?;
        let labels = steps
            .iter()
            .map(|Object(s)| s.labels())
            .collect::<Result<Box<[_]>>>()?;
        let nodes: Box<[_]> = steps
            .iter()
            .zip(labels.iter())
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
        with_domain(&self.input.0, &self.inventory.0, |input, inventory| {
            let proposal = common::Evidence {
                inventory,
                strategy: one_loss::Evidence {
                    input,
                    nodes: &nodes,
                    worst_cost: self.worst_cost,
                },
            };
            match common::replay(goal, &proposal) {
                Err(f) => refuse(reply, f),
                Ok(checked) => {
                    reply["frames"] = json!("not_excluded");
                    reply["support"] = Value::Array(
                        checked
                            .support()
                            .iter()
                            .map(|s| match s {
                                Support::NotExcluded { keys } => {
                                    json!({"keys":format!("{keys:032x}")})
                                }
                                Support::Disjoint { first_empty } => {
                                    json!({"first_empty":first_empty})
                                }
                            })
                            .collect(),
                    );
                    let policy = checked.strategy();
                    reply["tree"] = json!("checked");
                    reply["worst_cost"] = json!(policy.worst_cost().to_string());
                    reply["histories"] = json!(policy.histories());
                    reply["nodes"] = json!(policy.nodes().len());
                    let plan = execution::plan_digest(policy);
                    reply["plan_blake3"] = json!(blake3::Hash::from_bytes(plan).to_hex().as_str());
                    if let Some(trial) = trial {
                        trial.check(policy, plan, journal, reply)?;
                    } else {
                        reply["outcome"] = json!("checked_plan");
                    }
                }
            }
            Ok(())
        })
    }
}

fn refuse(reply: &mut Value, failure: common::Failure) {
    use common::Failure as F;
    use one_loss::Failure as S;
    let at = |i: usize| json!({"node":i});
    let (reason, site) = match failure {
        F::Open => ("open", Value::Null),
        F::MissingFineKeys => ("missing_fine_keys", Value::Null),
        F::MissingProjection { key } => ("missing_projection", json!({"key":key})),
        F::Unsupported => ("unsupported", Value::Null),
        F::ResourceExhausted => ("resource_exhausted", Value::Null),
        F::InvalidScope => ("invalid_scope", Value::Null),
        F::InputMismatch => ("inventory_mismatch", Value::Null),
        F::Incompatible {
            node,
            probe,
            first_empty,
        } => {
            reply["frames"] = json!("incompatible");
            (
                "no_common_key",
                json!({"node":node,"probe":probe,"first_empty":first_empty}),
            )
        }
        F::Strategy(f) => {
            reply["tree"] = json!("unknown");
            if f != S::InputMismatch {
                reply["frames"] = json!("not_excluded");
            }
            match f {
                S::Open => ("open", Value::Null),
                S::Unsupported => ("unsupported", Value::Null),
                S::ResourceExhausted => ("resource_exhausted", Value::Null),
                S::InvalidScope => ("invalid_scope", Value::Null),
                S::InputMismatch => ("input_mismatch", Value::Null),
                S::Tree(i) => ("invalid_tree", at(i)),
                S::Decision(i) => ("wrong_decision", at(i)),
                S::Unavailable(i) => ("unavailable_probe", at(i)),
                S::Repeated(i) => ("repeated_probe", at(i)),
                S::Price(i) => ("price_mismatch", at(i)),
                S::OverBudget(i) => ("over_budget", at(i)),
                S::UnknownForecast { node, world } => {
                    ("unknown_forecast", json!({"node":node,"world":world}))
                }
                S::Branches(i) => ("branch_coverage", at(i)),
                S::Loss(i) => ("loss_coverage", at(i)),
                S::WorstCost => ("worst_cost_mismatch", Value::Null),
            }
        }
    };
    reply["reason"] = json!(reason);
    reply["site"] = site;
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Journal {
    approval_blake3: Name,
    tree_blake3: Name,
    plan_blake3: Name,
    world: Name,
    entries: Rows<Object<Event>, 129>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Event {
    plan_blake3: Name,
    node: usize,
    probe: Name,
    cost: u64,
    #[serde(deserialize_with = "Option::deserialize")]
    observed: Option<Name>,
}

struct Trial<'a> {
    tree_pin: &'a str,
    journal_pin: &'a str,
    plan: [u8; 32],
    world: &'a str,
}

impl Trial<'_> {
    fn check(
        &self,
        policy: &one_loss::Checked<'_>,
        actual: [u8; 32],
        journal: impl Read,
        reply: &mut Value,
    ) -> Result<()> {
        // Authentication of the external pins precedes *any* journal read.
        // The kernel separately binds the recorded world and every offer.
        if self.plan != actual {
            reply["reason"] = json!("plan_mismatch");
            return Ok(());
        }
        if !policy.input().worlds.iter().any(|w| w.id == self.world) {
            reply["reason"] = json!("world_mismatch");
            return Ok(());
        }
        reply["journal"] = json!("unknown");
        // The receipt covers the complete paid prefix including its last
        // observation. A compatible alternative history is not that receipt.
        let decoded = decode(
            journal,
            &mut reply["journal_blake3"],
            Some(self.journal_pin),
        );
        if reply["journal_blake3"].is_string() {
            if matches!(decoded, Err(Reject::ApprovalMismatch)) {
                reply["journal_comparison"] = json!("mismatch");
                reply["reason"] = json!("journal_mismatch");
                return Ok(());
            }
            reply["journal_comparison"] = json!("matched");
        }
        let log: Journal = decoded?;
        if reply["approval_blake3"] != log.approval_blake3.as_ref()
            || log.tree_blake3.as_ref() != self.tree_pin
            || hash(&log.plan_blake3)? != self.plan
        {
            return Err(Reject::InputMismatch);
        }
        let entries = log
            .entries
            .get()?
            .iter()
            .map(|Object(event)| {
                Ok(Entry {
                    issued: Offer {
                        plan: hash(&event.plan_blake3)?,
                        node: event.node,
                        probe: &event.probe,
                        cost: event.cost,
                    },
                    observed: event.observed.as_deref(),
                })
            })
            .collect::<Result<Box<[_]>>>()?;
        let approval = execution::Approval {
            plan: self.plan,
            world: self.world,
        };
        match execution::replay(approval, policy, &log.world, &entries) {
            Err(f) => {
                reply["reason"] = json!(match f.reason {
                    Reason::Plan => "offer_plan_mismatch",
                    Reason::World => "world_mismatch",
                    Reason::AfterDecision => "after_decision",
                    Reason::Prefix => "prefix_mismatch",
                    Reason::Probe => "probe_mismatch",
                    Reason::Price => "price_mismatch",
                    Reason::Observation => "observation_mismatch",
                    Reason::LossExceeded => "loss_exceeded",
                });
                reply["site"] = json!({"turn":f.at});
                reply["spent"] = json!(f.spent.to_string());
            }
            Ok(prefix) => {
                reply["spent"] = json!(prefix.spent().to_string());
                reply["remaining"] = json!(prefix.remaining().to_string());
                reply["live"] = json!(format!("{:032x}", prefix.live()));
                reply["used"] = json!(format!("{:032x}", prefix.used()));
                reply["loss_used"] = json!(prefix.loss_used());
                match prefix.status() {
                    Status::Determined(id) => {
                        reply["outcome"] = json!("determined");
                        reply["journal"] = json!("determined");
                        reply["decision"] = json!(id);
                    }
                    Status::Pending(offer) => {
                        reply["journal"] = json!("pending");
                        reply["reason"] = json!("pending");
                        reply["next"] = json!({"plan_blake3":blake3::Hash::from_bytes(offer.plan).to_hex().as_str(),
                            "node":offer.node,"probe":offer.probe,"cost":offer.cost});
                    }
                }
            }
        }
        Ok(())
    }
}

fn decode<T: DeserializeOwned>(
    reader: impl Read,
    digest: &mut Value,
    pin: Option<&str>,
) -> Result<T> {
    let mut actual = None;
    let bytes = frame(reader, &mut actual)?;
    *digest = json!(actual.as_deref());
    if pin.is_some() && actual.as_deref() != pin {
        return Err(Reject::ApprovalMismatch);
    }
    serde_json::from_slice::<Object<T>>(&bytes)
        .map(|Object(x)| x)
        .map_err(|_| Reject::Malformed)
}

fn process<R: Read>(
    file: io::Result<impl Read>,
    pin: &str,
    tree: impl FnOnce() -> io::Result<R>,
    pins: Option<(&str, &str, &str, &str)>,
    journal: impl Read,
) -> (u8, Value) {
    let checker = checker_identity().to_hex();
    let mut reply = json!({
        "profile":PROFILE,"checker":checker.as_str(),"outcome":"unknown","reason":null,"site":null,
        "approval_blake3":null,"tree_blake3":null,"plan_blake3":null,"journal_blake3":null,
        "frames":"not_reached","tree":"not_reached","journal":"not_reached",
        "journal_comparison":"not_reached"
    });
    let check = (|| {
        hash(pin)?;
        let trial = match pins {
            Some((tree_pin, plan_pin, world, journal_pin)) => {
                hash(tree_pin)?;
                hash(journal_pin)?;
                Some(Trial {
                    tree_pin,
                    journal_pin,
                    plan: hash(plan_pin)?,
                    world,
                })
            }
            None => None,
        };
        let a: Approval = decode(
            file.map_err(|_| Reject::Io)?,
            &mut reply["approval_blake3"],
            Some(pin),
        )?;
        if a.profile.as_ref() != PROFILE {
            return Err(Reject::ProfileMismatch);
        }
        if a.checker.as_ref() != checker.as_str() {
            return Err(Reject::CheckerMismatch);
        }
        reply["frames"] = json!("unknown");
        match a.coverage.as_ref() {
            "closed" => {}
            "open" => {
                reply["reason"] = json!("open");
                return Ok(());
            }
            _ => return Err(Reject::Unsupported),
        }
        with_domain(&a.goal.0, &a.inventory.0, |table, inventory| {
            let goal = common::Goal::Closed { table, inventory };
            let pin_tree = trial.as_ref().map(|t| t.tree_pin);
            let t: Tree = match decode(
                tree().map_err(|_| Reject::Io)?,
                &mut reply["tree_blake3"],
                pin_tree,
            ) {
                Err(Reject::ApprovalMismatch) => {
                    reply["reason"] = json!("tree_mismatch");
                    return Ok(());
                }
                result => result?,
            };
            if t.approval_blake3.as_ref() != pin {
                return Err(Reject::InputMismatch);
            }
            t.check(goal, &mut reply, trial, journal)
        })
    })();
    if let Err(error) = check {
        reply["reason"] = json!(error);
    }
    (u8::from(reply["outcome"] == "unknown"), reply)
}

fn run() -> Option<(u8, Value)> {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    match args.as_ref() {
        [flag] if flag == "--identity" => Some((
            0,
            json!({
                "profile":PROFILE,"checker":checker_identity().to_hex().as_str(),"outcome":"identity"
            }),
        )),
        [flag, file, pin] if flag == "--plan" => Some(process(
            File::open(file),
            pin.to_str()?,
            || Ok(io::stdin().lock()),
            None,
            io::empty(),
        )),
        [flag, file, pin, tree, tree_pin, plan, world, journal_pin] if flag == "--replay" => {
            let pins = (
                tree_pin.to_str()?,
                plan.to_str()?,
                world.to_str()?,
                journal_pin.to_str()?,
            );
            Some(process(
                File::open(file),
                pin.to_str()?,
                || File::open(tree),
                Some(pins),
                io::stdin().lock(),
            ))
        }
        _ => None,
    }
}

fn main() -> ExitCode {
    let Some((code, reply)) = run() else {
        eprintln!(
            "usage: one-loss-execution --identity | --plan APPROVAL A_HASH | --replay APPROVAL A_HASH TREE T_HASH PLAN_HASH WORLD J_HASH"
        );
        return ExitCode::from(2);
    };
    let mut out = io::stdout().lock();
    if writeln!(out, "{reply}").and_then(|_| out.flush()).is_err() {
        return ExitCode::from(2);
    }
    ExitCode::from(code)
}

#[cfg(test)]
#[path = "../tests/one_loss/execution_client.rs"]
mod tests;
