//! Closed ordered approvals, then one complete packet. One policy per roster.
//! The registrar binds opaque UTF-8 file bytes to each typed interpretation.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Rows, frame, hash};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    env,
    ffi::OsString,
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{
    paid_embedding as path,
    paid_embedding_anchor::Binding,
    paid_embedding_relation as relation, paid_embedding_scope as scope,
    paid_embedding_slots as slots, paid_embedding_transfer as transfer,
    paid_suffix::{self, Span},
};
use wire::Object;

const PROFILE: &str = "verum-ordered-embedding-roster/1";

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum ordered embedding roster checker v1");
    h.update(paid_suffix::checker_identity().as_bytes());
    for s in [
        PROFILE,
        relation::PROFILE,
        include_str!("paid-embedding-roster.rs"),
        include_str!("../src/paid_embedding.rs"),
        include_str!("../src/paid_embedding_scope.rs"),
        include_str!("../src/paid_embedding_slots.rs"),
        include_str!("../src/paid_embedding_relation.rs"),
        include_str!("../src/paid_embedding_transfer.rs"),
        include_str!("../src/paid_embedding_anchor.rs"),
        include_str!("../src/admission.rs"),
        include_str!("../src/limits.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
    ] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    json!({"profile":PROFILE,"checker":h.finalize().to_hex().as_str()})
}

#[derive(Serialize)]
#[serde(untagged)]
enum Error {
    Wire(Reject),
    Reason(&'static str),
}
impl From<Reject> for Error {
    fn from(e: Reject) -> Self {
        Self::Wire(e)
    }
}
type Result<T> = std::result::Result<T, Error>;

type Counts = Rows<(Name, usize, usize), 128>;
type Axis = (Name, Name, Rows<usize, 128>, Counts);
type Bound = (Rows<[usize; 4], 128>, Option<[usize; 2]>);

type Position = ([usize; 2], [usize; 2], [usize; 4]);

// Missing is allowed in the original modes. Explicit null is never allowed.
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Subset {
    closed: bool,
    bindings: Rows<Position, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    #[serde(default, deserialize_with = "present")]
    position: Option<Position>,
    #[serde(default, deserialize_with = "present")]
    subset: Option<Object<Subset>>,
    slot: (u64, usize, [Name; 2]),
    files: [Name; 2],
    questions: [Axis; 2],
    proposal: (Name, Rows<u8, 16384>),
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    profile: Name,
    checker: Name,
    closed: bool,
    mode: Name,
    entries: Rows<Object<Entry>, 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    profile: Name,
    checker: Name,
    closed: bool,
    registry_blake3: Name,
    paths: Rows<(u64, Name, [Bound; 2]), 128>,
}

fn header(out: &Value, profile: &str, checker: &str, closed: bool) -> Result<()> {
    if profile != PROFILE {
        return Err(Reject::ProfileMismatch.into());
    }
    if out["checker"] != checker {
        return Err(Reject::CheckerMismatch.into());
    }
    if !closed {
        return Err(Reject::Incomplete.into());
    }
    Ok(())
}

struct Input<'a> {
    entry: &'a Entry,
    slot: slots::Slot<'a>,
    cells: Box<[path::Cell]>,
    counts: [Box<[scope::Count<'a>]>; 2],
}

impl<'a> Input<'a> {
    fn decode(e: &'a Entry) -> Result<Self> {
        let [a, b] = &e.questions;
        if e.files.iter().any(|f| f.is_empty()) {
            return Err(Reject::Incomplete.into());
        }
        let (id, budget, pins) = &e.slot;
        let slot = slots::Slot {
            id: *id,
            budget: *budget,
            ppin: hash(&pins[0])?,
            spin: hash(&pins[1])?,
            root: hash(&e.proposal.0)?,
            masks: [a.2.get()?, b.2.get()?],
        };
        let cells = e
            .proposal
            .1
            .get()?
            .iter()
            .map(|v| match v {
                0 => Ok(path::Cell::Forbidden),
                1 => Ok(path::Cell::Allowed),
                2 => Ok(path::Cell::Unknown),
                _ => Err(Reject::Malformed),
            })
            .collect::<credit_wire::Result<Box<[_]>>>()?;
        fn counts(raw: &Counts) -> Result<Box<[scope::Count<'_>]>> {
            Ok(raw
                .get()?
                .iter()
                .map(|(word, n, m)| scope::Count {
                    word,
                    total: *n,
                    selected: *m,
                })
                .collect())
        }
        Ok(Self {
            entry: e,
            slot,
            cells,
            counts: [counts(&a.3)?, counts(&b.3)?],
        })
    }

    fn typed(&self) -> (path::Plan<'_>, [scope::Scope<'_>; 2]) {
        let [left, right] = self
            .entry
            .questions
            .each_ref()
            .map(|(owner, text, _, _)| path::Sequence { owner, text });
        let plan = path::Plan {
            left,
            right,
            relation: &self.cells,
            closed: true,
        };
        let scopes = std::array::from_fn(|i| scope::Scope {
            mask: self.slot.masks[i],
            counts: &self.counts[i],
            closed: true,
        });
        (plan, scopes)
    }

    fn registration(&self) -> slots::Registration<'_> {
        let (plan, scopes) = self.typed();
        slots::Registration {
            id: self.slot.id,
            plan_bytes: self.entry.files[0].as_bytes(),
            scope_bytes: self.entry.files[1].as_bytes(),
            plan,
            scopes,
        }
    }
}

fn admission_error(error: transfer::AdmissionError, out: &mut Value) -> Error {
    use slots::Failure as F;
    let (slot, error) = match error {
        transfer::AdmissionError::Binding(e) => {
            let (i, reason) = match e {
                F::Duplicate(i) => (i, "duplicate_id"),
                F::Conflict(i) => (i, "conflict"),
                F::PlanPin(i) | F::ScopePin(i) => (i, "file_mismatch"),
                F::Mask { slot, .. } => (slot, "mask_mismatch"),
                F::Limit => return Error::Reason("resource_exhausted"),
                F::Incomplete => return Reject::Incomplete.into(),
                _ => return Error::Reason("registry_mismatch"),
            };
            out["slot"] = json!(i);
            return Error::Reason(reason);
        }
        transfer::AdmissionError::Relation(i, e) => (i, e),
    };
    out["slot"] = json!(slot);
    use relation::Error as E;
    match error {
        E::Shape => Error::Reason("unsupported_shape"),
        E::Pair {
            left,
            right,
            expected,
        } => {
            out["pair"] = json!([left, right, u8::from(expected == path::Cell::Allowed)]);
            Error::Reason("pair_mismatch")
        }
        E::Scope(scope::Error::Mask(_)) | E::Mask(_) => Error::Reason("mask_mismatch"),
        E::Scope(scope::Error::Inventory(_)) => Error::Reason("inventory_mismatch"),
        E::Scope(scope::Error::Multiplicity { .. }) => Error::Reason("multiplicity_mismatch"),
        E::Plan(f) | E::Scope(scope::Error::Plan(f)) => path_error(f),
    }
}

fn path_error(f: path::Failure) -> Error {
    use path::{Direction, Failure::*};
    Error::Reason(match f {
        Limit => "resource_exhausted",
        Unsupported => "unsupported",
        Incomplete => "incomplete",
        ExtraCells => "extra_cells",
        Approval => "root_mismatch",
        Budget => "budget_exhausted",
        Mismatch(Direction::Earliest) => "earliest_mismatch",
        Mismatch(Direction::Latest) => "latest_mismatch",
    })
}

fn image([a, b, c, d]: [usize; 4]) -> path::Image {
    path::Image {
        left: Span { start: a, end: b },
        right: Span { start: c, end: d },
    }
}

fn binding((positions, mask_ranks, raw): Position) -> Binding {
    Binding {
        positions,
        mask_ranks,
        image: image(raw),
    }
}

fn position_error(error: transfer::PositionError, out: &mut Value) -> Error {
    use transfer::PositionError::*;
    let (slot, side, reason) = match error {
        Incomplete => return Reject::Incomplete.into(),
        Extra => return Error::Reason("extra"),
        Approval(i) => {
            out["slot"] = json!(i);
            return Error::Reason("registry_mismatch");
        }
        Mask { slot, side } => (slot, side, "position_mask_mismatch"),
        Span { slot, side } => (slot, side, "position_span_mismatch"),
    };
    out["slot"] = json!(slot);
    out["side"] = json!(side);
    Error::Reason(reason)
}

fn subset_error(error: transfer::SubsetError, out: &mut Value) -> Error {
    use transfer::SubsetError::*;
    let (slot, reason) = match error {
        Incomplete => return Reject::Incomplete.into(),
        Extra => return Error::Reason("extra"),
        Approval(i) => (i, "registry_mismatch"),
        Open(i) => (i, "open_subset"),
        Empty(i) => (i, "empty_subset"),
        Limit(i) => (i, "resource_exhausted"),
        Order { slot, pair, side } => {
            out["pair"] = json!(pair);
            out["side"] = json!(side);
            (slot, "subset_order")
        }
        Address { pair, error } => {
            out["pair"] = json!(pair);
            return position_error(error, out);
        }
    };
    out["slot"] = json!(slot);
    Error::Reason(reason)
}

struct Side(Box<[path::Image]>, Option<Span>);
impl Side {
    fn decode(b: &Bound) -> Result<Self> {
        Ok(Self(
            b.0.get()?.iter().copied().map(image).collect(),
            b.1.map(|[start, end]| Span { start, end }),
        ))
    }
    fn witness(&self) -> path::Witness<'_> {
        match self.1 {
            None => path::Witness::Full(&self.0),
            Some(at) => path::Witness::Blocked { path: &self.0, at },
        }
    }
}

fn direction_label(d: path::Direction) -> &'static str {
    match d {
        path::Direction::Earliest => "earliest",
        path::Direction::Latest => "latest",
    }
}

fn describe(c: &transfer::Checked<'_>, paths: &[Side; 2]) -> Value {
    use transfer::Outcome::*;
    let s = c.embedding.slot;
    let span = |x: Span| [x.start, x.end];
    let embedding = match c.embedding.result.outcome {
        path::Outcome::Impossible { forward, backward } => {
            json!(["impossible", span(forward), span(backward)])
        }
        path::Outcome::Unique => json!(["unique"]),
        path::Outcome::Ambiguous {
            at,
            earliest,
            latest,
        } => json!(["ambiguous", span(at), span(earliest), span(latest)]),
    };
    let transfer = match c.transfer {
        Universal => json!(["universal"]),
        DifferentSizes => json!(["different_sizes"]),
        EmptyMasks => json!(["empty_masks"]),
        NoEmbedding => json!(["no_embedding"]),
        Counterexample {
            direction,
            rank,
            image,
            actual,
            required,
        } => {
            let d = direction_label(direction);
            json!([
                "counterexample",
                d,
                rank,
                span(image.left),
                span(image.right),
                actual,
                required
            ])
        }
    };
    let selected = if c.transfer == NoEmbedding {
        Value::Null
    } else {
        json!(paths.each_ref().map(|side| {
            s.masks[0]
                .iter()
                .map(|&i| span(side.0[i].right))
                .collect::<Box<[_]>>()
        }))
    };
    json!({"id":s.id, "root":blake3::Hash::from_bytes(s.root).to_hex().as_str(),
        "steps":c.embedding.result.steps, "embedding":embedding, "transfer":transfer, "selected":selected})
}

fn encode(p: path::Image) -> [usize; 4] {
    [p.left.start, p.left.end, p.right.start, p.right.end]
}

fn claim(b: Binding) -> Position {
    (b.positions, b.mask_ranks, encode(b.image))
}

fn describe_position(c: &transfer::CheckedPosition<'_>, paths: &[Side; 2]) -> Value {
    use transfer::PositionOutcome::*;
    let outcome = match c.outcome {
        Universal => json!(["universal"]),
        NoEmbedding => json!(["no_embedding"]),
        Counterexample { direction, image } => {
            json!(["counterexample", direction_label(direction), encode(image)])
        }
    };
    let mut row = describe(&c.checked, paths);
    row["position"] = json!({
        "claim": claim(c.binding),
        "outcome": outcome,
    });
    row
}

fn describe_joint(c: &transfer::CheckedJoint<'_, '_>, paths: &[Side; 2]) -> Value {
    use transfer::{JointOutcome as J, SubsetOutcome as S};
    let images = |p: &[path::Image]| p.iter().copied().map(encode).collect::<Box<[_]>>();
    let outcome = match &c.outcome {
        J::All => json!(["all"]),
        J::SomeOnly { witness } => json!(["some_only", images(witness)]),
        J::Incompatible { prefix, at } => {
            json!(["incompatible", images(prefix), [at.start, at.end]])
        }
        J::NoEmbedding => json!(["no_embedding"]),
    };
    let exception = match c.selected.outcome {
        S::Universal | S::NoEmbedding => Value::Null,
        S::Counterexample {
            pair,
            direction,
            image,
        } => json!({
            "pair": pair, "direction": direction_label(direction), "image": encode(image),
        }),
    };
    let checked = &c.selected.checked;
    let mut row = describe(checked, paths);
    // 'steps' always includes every scan that this mode charged the slot.
    row["steps"] = json!(c.steps);
    row["joint"] = json!({
        "bindings": c.selected.subset.bindings.iter().copied().map(claim).collect::<Box<[_]>>(),
        "bounds_steps": checked.embedding.result.steps,
        "counterexample": exception,
        "outcome": outcome,
    });
    row
}

#[derive(Clone, Copy)]
enum Selection {
    Masks,
    Position,
    Joint,
}

enum Ready<'s, 'p, 'a> {
    Masks(transfer::Frozen<'s, 'p>),
    Positions(transfer::Bound<'s, 'p, 'a>),
    Joint(transfer::BoundSubsets<'s, 'p, 'a>),
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("registration");
    let pin = args[2].to_str().ok_or(Reject::Malformed)?;
    hash(pin)?;
    let mut digest = None;
    let raw = frame(File::open(&args[1]).map_err(|_| Reject::Io)?, &mut digest)?;
    if digest.as_deref() != Some(pin) {
        return Err(Reject::ApprovalMismatch.into());
    }
    let Object(reg): Object<Registry> =
        serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
    header(out, &reg.profile, &reg.checker, reg.closed)?;
    out["registry_blake3"] = json!(pin);
    let entries = reg.entries.get()?;
    if entries.is_empty() {
        return Err(Reject::Incomplete.into());
    }
    use transfer::Policy::{External, Relation};
    let mode = match reg.mode.as_ref() {
        "external" => Some((External, Selection::Masks)),
        "relation" => Some((Relation, Selection::Masks)),
        "external_position" => Some((External, Selection::Position)),
        "relation_position" => Some((Relation, Selection::Position)),
        "external_joint" => Some((External, Selection::Joint)),
        "relation_joint" => Some((Relation, Selection::Joint)),
        _ => None,
    };
    if entries.iter().any(|Object(e)| {
        (e.position.is_some() && !matches!(mode, Some((_, Selection::Position))))
            || (e.subset.is_some() && !matches!(mode, Some((_, Selection::Joint))))
    }) {
        return Err(Reject::Malformed.into());
    }
    let inputs = entries
        .iter()
        .enumerate()
        .map(|(i, Object(e))| {
            out["slot"] = json!(i);
            Input::decode(e)
        })
        .collect::<Result<Box<[_]>>>()?;
    let slots: Box<[_]> = inputs.iter().map(|x| x.slot).collect();
    out["slot"] = json!(0);
    let (policy, selection) = mode.ok_or(Reject::Unsupported)?;
    let registry = slots::Registry {
        closed: true,
        slots: &slots,
    };
    let entries: Box<[_]> = inputs.iter().map(Input::registration).collect();
    let frozen =
        transfer::freeze(registry, &entries, policy).map_err(|e| admission_error(e, out))?;
    // The approval covers the exact bytes of each complete entry, including
    // the slot ID and its complete claim. Evidence cannot amend it.
    let positions;
    let lists;
    let subsets;
    let ready = match selection {
        Selection::Masks => Ready::Masks(frozen),
        Selection::Position => {
            positions = inputs
                .iter()
                .enumerate()
                .map(|(i, input)| {
                    out["slot"] = json!(i);
                    Ok(transfer::Position {
                        policy,
                        slot: input.slot,
                        binding: binding(input.entry.position.ok_or(Reject::Incomplete)?),
                    })
                })
                .collect::<credit_wire::Result<Box<[_]>>>()?;
            Ready::Positions(
                frozen
                    .bind(&positions)
                    .map_err(|e| position_error(e, out))?,
            )
        }
        Selection::Joint => {
            lists = inputs
                .iter()
                .enumerate()
                .map(|(i, input)| {
                    out["slot"] = json!(i);
                    let Object(s) = input.entry.subset.as_ref().ok_or(Reject::Incomplete)?;
                    let pairs = s
                        .bindings
                        .get()?
                        .iter()
                        .copied()
                        .map(binding)
                        .collect::<Box<[_]>>();
                    Ok((s.closed, pairs))
                })
                .collect::<credit_wire::Result<Box<[_]>>>()?;
            subsets = inputs
                .iter()
                .zip(lists.iter())
                .map(|(input, (closed, bindings))| transfer::Subset {
                    slot: input.slot,
                    policy,
                    closed: *closed,
                    bindings,
                })
                .collect::<Box<[_]>>();
            Ready::Joint(
                frozen
                    .bind_subsets(&subsets)
                    .map_err(|e| subset_error(e, out))?,
            )
        }
    };
    if let Some(m) = out.as_object_mut() {
        m.remove("slot");
    }
    out["mode"] = json!(reg.mode);
    if args[0] == "--freeze" {
        out["outcome"] = json!("frozen");
        out["count"] = json!(slots.len());
        return Ok(());
    }
    out["stage"] = json!("evidence");
    let raw = frame(io::stdin().lock(), &mut digest)?;
    out["evidence_blake3"] = json!(digest);
    let Object(p): Object<Packet> = serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
    header(out, &p.profile, &p.checker, p.closed)?;
    if p.registry_blake3.as_ref() != pin {
        return Err(Reject::ApprovalMismatch.into());
    }
    let rows = p.paths.get()?;
    if rows.len() < slots.len() {
        return Err(Reject::Incomplete.into());
    }
    if rows.len() > slots.len() {
        return Err(Error::Reason("extra"));
    }
    let paths = rows
        .iter()
        .enumerate()
        .map(|(i, (id, root, [lo, hi]))| {
            out["slot"] = json!(i);
            if *id != slots[i].id {
                return Err(Error::Reason("order"));
            }
            let pin = hash(root)?;
            if pin != slots[i].root {
                return Err(Error::Reason("root_mismatch"));
            }
            Ok((*id, pin, [Side::decode(lo)?, Side::decode(hi)?]))
        })
        .collect::<Result<Box<[_]>>>()?;
    if let Some(m) = out.as_object_mut() {
        m.remove("slot");
    }
    let evidence: Box<[_]> = paths
        .iter()
        .map(|(id, pin, [lo, hi])| {
            (
                *id,
                path::Evidence {
                    pin: *pin,
                    earliest: lo.witness(),
                    latest: hi.witness(),
                },
            )
        })
        .collect();
    out["stage"] = json!("replay");
    let results = match ready {
        Ready::Masks(f) => f.replay(&evidence).map(|rows| {
            rows.iter()
                .zip(paths.iter())
                .map(|(row, (_, _, p))| describe(row, p))
                .collect()
        }),
        Ready::Positions(b) => b.replay(&evidence).map(|rows| {
            rows.iter()
                .zip(paths.iter())
                .map(|(row, (_, _, p))| describe_position(row, p))
                .collect()
        }),
        Ready::Joint(b) => b.replay_joint(&evidence).map(|rows| {
            rows.iter()
                .zip(paths.iter())
                .map(|(row, (_, _, p))| describe_joint(row, p))
                .collect()
        }),
    }
    .map_err(|e| match e {
        slots::Failure::Replay(i, f) => {
            out["slot"] = json!(i);
            path_error(f)
        }
        _ => Error::Reason("registry_mismatch"),
    })?;
    out["results"] = Value::Array(results);
    out["outcome"] = json!("checked");
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(4).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, _, _] if flag == "--freeze" || flag == "--replay" => match run(&args, &mut out) {
            Ok(()) => 0,
            Err(reason) => {
                out["outcome"] = json!("unknown");
                out["reason"] = json!(reason);
                1
            }
        },
        _ => {
            eprintln!(
                "usage: paid-embedding-roster --identity | --freeze REG RPIN | --replay REG RPIN < PACKET"
            );
            return ExitCode::from(2);
        }
    };
    let mut w = io::stdout().lock();
    if serde_json::to_writer(&mut w, &out).is_err()
        || w.write_all(b"\n").is_err()
        || w.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
