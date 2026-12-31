//! graph-observations-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json
//!
//! The reviewer pins the binary, graph checker, observation checker and
//! exact approval bytes separately. The full input is approved before stdin.
//! A witness repeats the input independently and supplies a path or cut.
//! Addresses are [observation, start, end]. Observation and edge ordinals
//! remain stable across withdrawals. This checks a finite external inventory,
//! with no assertion about extraction from source documents.
#[path = "graph_replay/wire.rs"]
#[allow(dead_code)] // Reuse the strict object decoder and combined byte limit.
mod wire;

use serde::{
    Deserialize, Deserializer, Serialize,
    de::{
        self, DeserializeOwned, IgnoredAny, MapAccess, SeqAccess, Visitor,
        value::MapAccessDeserializer,
    },
};
use serde_json::{Value, json};
use std::{
    env, fmt,
    fs::File,
    io::{self, Read, Write},
    marker::PhantomData,
    process::ExitCode,
};
use verum_proof::{
    admission::MAX_NODES,
    graph_observations as obs,
    graph_provenance::{self as graph, Failure, Outcome},
};
use wire::{INPUT_LIMIT, Object};

const FORMAT: &str = "verum-graph-observations/1";

// Budget nested address lists during deserialization, including all siblings.
// Keep the excess charge and drain the tail to expose broken JSON.
struct Rows<T>(Box<[T]>, usize);
trait Row: Sized {
    type Wire: DeserializeOwned;
    fn decode(wire: Self::Wire) -> (Self, usize);
}
impl<'de, T: Row> Deserialize<'de> for Rows<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct RowVisitor<T>(PhantomData<T>);
        impl<'de, T: Row> Visitor<'de> for RowVisitor<T> {
            type Value = Rows<T>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("array")
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Rows<T>, A::Error> {
                let mut rows = vec![];
                let mut used = 0usize;
                while let Some(raw) = seq.next_element::<T::Wire>()? {
                    let (row, cost) = T::decode(raw);
                    used = used.saturating_add(cost);
                    if used > MAX_NODES {
                        while seq.next_element::<IgnoredAny>()?.is_some() {}
                        return Ok(Rows(Box::new([]), MAX_NODES + 1));
                    }
                    rows.push(row);
                }
                Ok(Rows(rows.into_boxed_slice(), used))
            }
        }
        d.deserialize_seq(RowVisitor::<T>(PhantomData))
    }
}

macro_rules! scalar_rows {
    ($($t:ty),*) => {$(impl Row for $t {
        type Wire=Self;
        fn decode(value:Self)->(Self,usize){(value,1)}
    })*}
}
scalar_rows!(usize, Box<str>, [usize; 2]);

impl Row for obs::Address {
    type Wire = [usize; 3];
    fn decode([observation, start, end]: Self::Wire) -> (Self, usize) {
        (
            Self {
                observation,
                start,
                end,
            },
            1,
        )
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Edge {
    #[serde(deserialize_with = "kind")]
    kind: graph::Kind,
    from: usize,
    to: usize,
}

fn kind<'de, D: Deserializer<'de>>(d: D) -> Result<graph::Kind, D::Error> {
    match Box::<str>::deserialize(d)?.as_ref() {
        "owner" => Ok(graph::Kind::Owner),
        "copy" => Ok(graph::Kind::Copy),
        "context" => Ok(graph::Kind::Context),
        _ => Err(de::Error::custom("edge kind")),
    }
}
impl Row for graph::Edge {
    type Wire = Object<Edge>;
    fn decode(Object(e): Self::Wire) -> (Self, usize) {
        (
            Self {
                kind: e.kind,
                from: e.from,
                to: e.to,
            },
            1,
        )
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Observation {
    vertex: usize,
    field: Box<str>,
    text: Box<str>,
    #[serde(deserialize_with = "status")]
    status: obs::Status,
}
fn status<'de, D: Deserializer<'de>>(d: D) -> Result<obs::Status, D::Error> {
    match Box::<str>::deserialize(d)?.as_ref() {
        "available" => Ok(obs::Status::Available),
        "pending" => Ok(obs::Status::Pending),
        "revoked" => Ok(obs::Status::Revoked),
        _ => Err(de::Error::custom("observation status")),
    }
}
impl Row for Observation {
    type Wire = Object<Self>;
    fn decode(Object(o): Self::Wire) -> (Self, usize) {
        (o, 1)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Basis {
    edge: usize,
    from: Rows<obs::Address>,
    to: Rows<obs::Address>,
}
impl Row for Basis {
    type Wire = Object<Self>;
    fn decode(Object(b): Self::Wire) -> (Self, usize) {
        let cost = 1 + b.from.1 + b.to.1;
        (b, cost)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Graph {
    scope: Box<str>,
    revision: Box<str>,
    projection: Box<str>,
    units: Box<str>,
    vertices: Rows<Box<str>>,
    edges: Rows<graph::Edge>,
    start: usize,
    targets: Rows<usize>,
    #[serde(deserialize_with = "Option::deserialize")]
    revoked: Option<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    graph: Object<Graph>,
    representation_revision: Box<str>,
    coverage: Box<str>,
    observations: Rows<Observation>,
    bases: Rows<Basis>,
}

impl Input {
    fn borrow<T>(
        &self,
        proof_len: usize,
        f: impl FnOnce(obs::Input<'_>) -> Result<T, Reject>,
    ) -> Result<T, Reject> {
        let g = &self.graph.0;
        let cost = 1
            + g.vertices.1
            + g.edges.1
            + g.targets.1
            + self.observations.1
            + self.bases.1
            + proof_len;
        if cost > MAX_NODES {
            return Err(Reject::ResourceExhausted);
        }
        let coverage = match self.coverage.as_ref() {
            "closed" => obs::Coverage::Closed,
            "open" => obs::Coverage::Open,
            _ => return Err(Reject::Malformed),
        };
        let vertices: Box<[_]> = g.vertices.0.iter().map(AsRef::as_ref).collect();
        let observations: Box<[_]> = self
            .observations
            .0
            .iter()
            .map(|o| obs::Observation {
                vertex: o.vertex,
                field: &o.field,
                text: &o.text,
                status: o.status,
            })
            .collect();
        let bases: Box<[_]> = self
            .bases
            .0
            .iter()
            .map(|b| obs::Basis {
                edge: b.edge,
                from: &b.from.0,
                to: &b.to.0,
            })
            .collect();
        f(obs::Input {
            graph: graph::Input {
                scope: &g.scope,
                revision: &g.revision,
                projection: &g.projection,
                units: &g.units,
                vertices: &vertices,
                edges: &g.edges.0,
                start: g.start,
                targets: &g.targets.0,
                revoked: g.revoked,
            },
            coverage,
            representation_revision: &self.representation_revision,
            observations: &observations,
            bases: &bases,
        })
    }
}

enum Goal {
    Finite(Input),
    Unsupported,
}
impl<'de> Deserialize<'de> for Goal {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Decode;
        impl<'de> Visitor<'de> for Decode {
            type Value = Goal;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("finite goal")
            }
            fn visit_str<E: de::Error>(self, s: &str) -> Result<Goal, E> {
                match s {
                    "source_projection" | "all_graphs" => Ok(Goal::Unsupported),
                    _ => Err(E::custom("unknown goal")),
                }
            }
            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Goal, A::Error> {
                #[derive(Deserialize)]
                #[serde(deny_unknown_fields)]
                struct Finite {
                    finite: Object<Input>,
                }
                Ok(Goal::Finite(
                    Finite::deserialize(MapAccessDeserializer::new(map))?
                        .finite
                        .0,
                ))
            }
        }
        d.deserialize_any(Decode)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    profile: Box<str>,
    checker: Box<str>,
    observation_format: Box<str>,
    observation_checker: Box<str>,
    goal: Goal,
}
#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Proof {
    Path(Rows<[usize; 2]>),
    Cut(Rows<usize>),
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    input: Object<Input>,
    proof: Proof,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Reject {
    Malformed,
    ApprovalMismatch,
    ProfileMismatch,
    CheckerMismatch,
    ResourceExhausted,
    Io,
    Incomplete,
    #[serde(untagged)]
    Replay(Failure),
}
fn read(
    reader: impl Read,
    room: &mut u64,
    digest: &mut Option<Box<str>>,
) -> Result<Box<[u8]>, Reject> {
    let mut bytes = vec![];
    let count = reader
        .take(*room + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| Reject::Io)?;
    *room = room
        .checked_sub(count as u64)
        .ok_or(Reject::ResourceExhausted)?;
    *digest = Some(blake3::hash(&bytes).to_hex().as_str().into());
    Ok(bytes.into_boxed_slice())
}

fn process(approved: io::Result<impl Read>, expected: &str, submitted: impl Read) -> (u8, Value) {
    let checker = graph::checker_identity().to_hex();
    let observation_checker = obs::checker_identity().to_hex();
    let (mut approval_digest, mut evidence_digest) = (None, None);
    let mut room = INPUT_LIMIT;
    let result = (|| {
        let file = approved.map_err(|_| Reject::Io)?;
        let bytes = read(file, &mut room, &mut approval_digest)?;
        if approval_digest.as_deref() != Some(expected) {
            return Err(Reject::ApprovalMismatch);
        }
        let Object(a): Object<Approval> =
            serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
        drop(bytes);
        if a.profile.as_ref() != graph::PROFILE || a.observation_format.as_ref() != FORMAT {
            return Err(Reject::ProfileMismatch);
        }
        if a.checker.as_ref() != checker.as_str()
            || a.observation_checker.as_ref() != observation_checker.as_str()
        {
            return Err(Reject::CheckerMismatch);
        }
        let Goal::Finite(input) = a.goal else {
            return Err(Reject::Replay(Failure::Unsupported));
        };
        input.borrow(0, |fixed| {
            let approved = obs::approve(fixed).map_err(Reject::Replay)?;
            let bytes = read(submitted, &mut room, &mut evidence_digest)?;
            let Object(evidence): Object<Evidence> =
                serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
            drop(bytes);
            let (len, proof) = match &evidence.proof {
                Proof::Path(p) => (p.1, graph::Proof::Path(&p.0)),
                Proof::Cut(c) => (c.1, graph::Proof::Cut(&c.0)),
            };
            evidence.input.0.borrow(len, |supplied| {
                approved
                    .replay(supplied, proof)
                    .map(obs::Checked::outcome)
                    .map_err(|err| match err {
                        obs::Failure::Graph(why) => Reject::Replay(why),
                        obs::Failure::Incomplete => Reject::Incomplete,
                    })
            })
        })
    })();
    let (outcome, end, reason) = match result {
        Ok(Outcome::Reachable { end }) => ("reachable", Some(end), None),
        Ok(Outcome::Separated) => ("separated", None, None),
        Err(why) => ("unknown", None, Some(why)),
    };
    (
        u8::from(reason.is_some()),
        json!({
            "profile": graph::PROFILE,
            "checker": checker.as_str(),
            "observation_format": FORMAT,
            "observation_checker": observation_checker.as_str(),
            "approval_blake3": approval_digest,
            "evidence_blake3": evidence_digest,
            "outcome": outcome,
            "end": end,
            "reason": reason,
        }),
    )
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(path), Some(digest), None) = (args.next(), args.next(), args.next()) else {
        eprintln!("usage: graph-observations-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json");
        return ExitCode::from(2);
    };
    let Some(expected) = digest.to_str() else {
        return ExitCode::from(2);
    };
    let (code, response) = process(File::open(path), expected, io::stdin().lock());
    let mut output = io::stdout().lock();
    if writeln!(output, "{response}")
        .and_then(|_| output.flush())
        .is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(code)
}

#[cfg(test)]
#[path = "../tests/graph_protocol/observations.rs"]
mod tests;
