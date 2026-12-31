//! Source-bound replay of an existing one-loss-execution/1 trial.
//! Keep the independently approved binding digest outside the submission.
//! A,T,J use the existing execution wire format. Neither the old client nor
//! its identity changes. Run the projection and the original execution
//! checker on one immutable decoding of J, without launching a subprocess.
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
    common_reply::{self as common, Inventory, Key, Kind, Reader},
    one_loss::{self, Input, Node, Probe, World},
    one_loss_execution::{self as execution, Entry, Offer, Reason, Status},
    one_loss_source::{self as source, Location},
};
use wire::Object;

const EXECUTION: &str = "verum-one-loss-execution/1";

fn execution_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum finite one-loss execution client v1");
    for text in [
        EXECUTION,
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

const PROFILE: &str = "verum-one-loss-source/1";

fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum source-bound one-loss client v1");
    h.update(execution_identity().as_bytes());
    for text in [
        PROFILE,
        include_str!("../src/one_loss_source.rs"),
        include_str!("one-loss-source.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    h.finalize()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Bindings {
    profile: Name,
    checker: Name,
    approval_blake3: Name,
    tree_blake3: Name,
    plan_blake3: Name,
    world: Name,
    journal_blake3: Name,
    source_blake3: Name,
    rule: Name,
    locations: Locations,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claims {
    rule: Name,
    locations: Locations,
}

type Locations = Rows<Object<Address>, 128>;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Address {
    Reply { start: usize, end: usize },
    Loss {},
}

fn locations(rows: &Locations) -> Result<Box<[Location]>> {
    Ok(rows
        .get()?
        .iter()
        .map(|Object(row)| match *row {
            Address::Reply { start, end } => Location::Reply { start, end },
            Address::Loss {} => Location::Loss,
        })
        .collect())
}

// The v1 example hashes its own private decoder. Keep the same strict
// wire schema here without changing the bytes of that approved client.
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

impl Journal {
    fn entries(&self) -> Result<Box<[Entry<'_>]>> {
        self.entries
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
            .collect()
    }
}

impl Tree {
    fn check<T>(
        &self,
        goal: common::Goal<'_>,
        run: impl FnOnce(std::result::Result<common::Checked<'_>, common::Failure>) -> Result<T>,
    ) -> Result<T> {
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
            run(common::replay(goal, &proposal))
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

fn reject_projection(reply: &mut Value, failure: source::Failure) {
    use source::Failure::*;
    let (reason, turn) = match failure {
        ResourceExhausted => ("resource_exhausted", None),
        UnsupportedRule => ("unsupported_rule", None),
        RuleMismatch => ("rule_mismatch", None),
        SourceMismatch => ("source_mismatch", None),
        Coverage => ("coverage", None),
        LocationMismatch(i) => ("location_mismatch", Some(i)),
        InvalidSpan(i) => ("invalid_span", Some(i)),
        UnsupportedReply(i) => ("unsupported_reply", Some(i)),
        ObservationMismatch(i) => ("projection_mismatch", Some(i)),
    };
    reply["reason"] = json!(reason);
    reply["site"] = json!(turn.map(|i| json!({"turn":i})));
}

// A failed composite check never issues a new offer, settles a charge,
// or gives a decision. A valid pending prefix has a checked balance.
fn execute(
    reply: &mut Value,
    policy: &one_loss::Checked<'_>,
    approval: execution::Approval<'_>,
    recorded: &str,
    entries: &[Entry<'_>],
) {
    let prefix = match execution::replay(approval, policy, recorded, entries) {
        Err(f) => {
            reply["execution"] = json!("unknown");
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
            return;
        }
        Ok(result) => result,
    };
    reply["spent"] = json!(prefix.spent().to_string());
    reply["remaining"] = json!(prefix.remaining().to_string());
    reply["live"] = json!(format!("{:032x}", prefix.live()));
    reply["used"] = json!(format!("{:032x}", prefix.used()));
    reply["loss_used"] = json!(prefix.loss_used());
    match prefix.status() {
        Status::Determined(id) => {
            reply["execution"] = json!("determined");
            reply["outcome"] = json!("determined");
            reply["decision"] = json!(id);
        }
        Status::Pending(offer) => {
            reply["execution"] = json!("pending");
            reply["reason"] = json!("pending");
            reply["next"] = json!({"plan_blake3":blake3::Hash::from_bytes(offer.plan).to_hex().as_str(),
                "node":offer.node,"probe":offer.probe,"cost":offer.cost});
        }
    }
}

fn object<T: DeserializeOwned>(bytes: &[u8]) -> Result<T> {
    serde_json::from_slice::<Object<T>>(bytes)
        .map(|Object(x)| x)
        .map_err(|_| Reject::Malformed)
}

// The result records the actual bounded frame digest even on mismatch.
// The caller handles the separate reason codes of the five pinned files.
fn pinned(
    input: impl Read,
    pin: &str,
    report: &mut Value,
    field: &str,
    reason: &str,
) -> Result<Box<[u8]>> {
    let mut actual = None;
    let bytes = frame(input, &mut actual)?;
    report[field] = json!(actual.as_deref());
    if actual.as_deref() != Some(pin) {
        report["reason"] = json!(reason);
        return Err(Reject::ApprovalMismatch);
    }
    Ok(bytes.into_boxed_slice())
}

#[derive(Clone, Copy)]
enum Part {
    Approval,
    Tree,
    Journal,
    Source,
}

fn process<R: Read>(
    bindings: io::Result<impl Read>,
    pin: &str,
    open: impl Fn(Part) -> io::Result<R>,
    evidence: impl Read,
) -> (u8, Value) {
    let checker = checker_identity().to_hex();
    let mut reply = json!({
        "profile":PROFILE, "checker":checker.as_str(), "outcome":"unknown",
        "reason":null,"site":null, "bindings_blake3":null, "approval_blake3":null,
        "tree_blake3":null,"plan_blake3":null,"journal_blake3":null,"source_blake3":null,
        "evidence_blake3":null, "frames":"not_reached","tree":"not_reached",
        "projection":"not_reached", "execution":"not_reached"
    });
    let check = || -> Result<()> {
        hash(pin)?;
        let bind: Bindings = object(&pinned(
            bindings.map_err(|_| Reject::Io)?,
            pin,
            &mut reply,
            "bindings_blake3",
            "bindings_mismatch",
        )?)?;
        if bind.profile.as_ref() != PROFILE {
            return Err(Reject::ProfileMismatch);
        }
        if bind.checker.as_ref() != checker.as_str() {
            return Err(Reject::CheckerMismatch);
        }
        hash(&bind.approval_blake3)?;
        hash(&bind.tree_blake3)?;
        hash(&bind.journal_blake3)?;
        let plan = hash(&bind.plan_blake3)?;
        let source_blake3 = hash(&bind.source_blake3)?;
        let fixed = locations(&bind.locations)?;
        let open = |part| open(part).map_err(|_| Reject::Io);
        let a: Approval = object(&pinned(
            open(Part::Approval)?,
            &bind.approval_blake3,
            &mut reply,
            "approval_blake3",
            "approval_mismatch",
        )?)?;
        if a.profile.as_ref() != EXECUTION {
            return Err(Reject::ProfileMismatch);
        }
        if a.checker.as_ref() != execution_identity().to_hex().as_str() {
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
            let tree: Tree = object(&pinned(
                open(Part::Tree)?,
                &bind.tree_blake3,
                &mut reply,
                "tree_blake3",
                "tree_mismatch",
            )?)?;
            if tree.approval_blake3 != bind.approval_blake3 {
                return Err(Reject::InputMismatch);
            }
            tree.check(common::Goal::Closed { table, inventory }, |result| {
                let checked = match result {
                    Err(err) => {
                        refuse(&mut reply, err);
                        return Ok(());
                    }
                    Ok(checked) => checked,
                };
                reply["frames"] = json!("not_excluded");
                reply["tree"] = json!("checked");
                let strategy = checked.strategy();
                reply["nodes"] = json!(strategy.nodes().len());
                reply["histories"] = json!(strategy.histories());
                let actual = execution::plan_digest(strategy);
                reply["plan_blake3"] = json!(blake3::Hash::from_bytes(actual).to_hex().as_str());
                if actual != plan {
                    reply["reason"] = json!("plan_mismatch");
                    return Ok(());
                }
                if !strategy
                    .input()
                    .worlds
                    .iter()
                    .any(|w| w.id == bind.world.as_ref())
                {
                    reply["reason"] = json!("world_mismatch");
                    return Ok(());
                }
                let j: Journal = object(&pinned(
                    open(Part::Journal)?,
                    &bind.journal_blake3,
                    &mut reply,
                    "journal_blake3",
                    "journal_mismatch",
                )?)?;
                if j.approval_blake3 != bind.approval_blake3
                    || j.tree_blake3 != bind.tree_blake3
                    || hash(&j.plan_blake3)? != plan
                {
                    return Err(Reject::InputMismatch);
                }
                let entries = j.entries()?;
                if j.world != bind.world {
                    reply["site"] = json!({"turn":0});
                    reply["reason"] = json!("world_mismatch");
                    return Ok(());
                }
                reply["projection"] = json!("unknown");
                let raw = pinned(
                    open(Part::Source)?,
                    &bind.source_blake3,
                    &mut reply,
                    "source_blake3",
                    "source_mismatch",
                )?;
                let mut evidence_digest = None;
                let bytes = frame(evidence, &mut evidence_digest)?;
                reply["evidence_blake3"] = json!(evidence_digest);
                let claims: Claims = object(&bytes)?;
                let offered = locations(&claims.locations)?;
                let approval = source::Approval {
                    source_blake3,
                    rule: &bind.rule,
                    locations: &fixed,
                };
                let proposed = source::Evidence {
                    source: &raw,
                    rule: &claims.rule,
                    locations: &offered,
                };
                if let Err(f) = source::check(approval, proposed, &entries) {
                    reject_projection(&mut reply, f);
                    return Ok(());
                }
                reply["projection"] = json!("checked");
                execute(
                    &mut reply,
                    strategy,
                    execution::Approval {
                        plan,
                        world: &bind.world,
                    },
                    &j.world,
                    &entries,
                );
                Ok(())
            })
        })
    };
    if let Err(error) = check()
        && reply["reason"].is_null()
    {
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
                "profile":PROFILE,"checker":checker_identity().to_hex().as_str(),"outcome":"identity",
                "execution_profile":EXECUTION,"execution_checker":execution_identity().to_hex().as_str(),
                "rule":source::RULE
            }),
        )),
        [flag, b, pin, a, t, j, s] if flag == "--replay" => Some(process(
            File::open(b),
            pin.to_str()?,
            |part| {
                File::open(match part {
                    Part::Approval => a,
                    Part::Tree => t,
                    Part::Journal => j,
                    Part::Source => s,
                })
            },
            io::stdin().lock(),
        )),
        _ => None,
    }
}

fn main() -> ExitCode {
    let Some((code, reply)) = run() else {
        eprintln!(
            "usage: one-loss-source --identity | --replay BINDINGS B_HASH APPROVAL TREE JOURNAL SOURCE < EVIDENCE"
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
#[path = "../tests/one_loss/source_client.rs"]
mod tests;
