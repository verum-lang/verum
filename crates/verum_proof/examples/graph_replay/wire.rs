//! Decode the two graph descriptions independently. Keep field order free,
//! preserving every source ordinal and the distinction between absence and null.
use super::Reject;
use serde::{
    Deserialize, Deserializer,
    de::{self, IgnoredAny, MapAccess, SeqAccess, Visitor, value::MapAccessDeserializer},
};
use std::{fmt, marker::PhantomData};
use verum_proof::{admission::MAX_NODES, graph_provenance as graph};

// A derived struct also accepts a positional sequence. Force objects at
// every record boundary and pass the original map directly to the derive
// so duplicate keys (even differently escaped ones) remain observable.
struct Object<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Record<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for Record<T> {
            type Value = Object<T>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }
            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
                T::deserialize(MapAccessDeserializer::new(map)).map(Object)
            }
        }
        d.deserialize_map(Record::<T>(PhantomData))
    }
}

// Keep one excess item so replay's own bound rejects the whole request.
// Finishing the array also leaves trailing syntax and sibling fields visible.
fn bounded<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Vec<T>, D::Error> {
    struct Items<T>(PhantomData<T>);
    impl<'de, T: Deserialize<'de>> Visitor<'de> for Items<T> {
        type Value = Vec<T>;
        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a JSON array")
        }
        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Vec<T>, A::Error> {
            let mut items = Vec::new();
            while items.len() <= MAX_NODES {
                let Some(item) = seq.next_element()? else {
                    return Ok(items);
                };
                if items.len() == MAX_NODES {
                    // Avoid doubling a full buffer for the excess item.
                    items.reserve_exact(1);
                }
                items.push(item);
            }
            while seq.next_element::<IgnoredAny>()?.is_some() {}
            Ok(items)
        }
    }
    d.deserialize_seq(Items::<T>(PhantomData))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    profile: String,
    checker: String,
    goal: Goal,
    evidence: Object<Evidence>,
}

enum Goal {
    Finite(Input),
    SourceProjection,
    AllGraphs,
}

impl<'de> Deserialize<'de> for Goal {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct GoalVisitor;
        impl<'de> Visitor<'de> for GoalVisitor {
            type Value = Goal;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a finite goal object or a known goal name")
            }
            fn visit_str<E: de::Error>(self, name: &str) -> Result<Goal, E> {
                match name {
                    "source_projection" => Ok(Goal::SourceProjection),
                    "all_graphs" => Ok(Goal::AllGraphs),
                    _ => Err(E::custom("unknown goal")),
                }
            }
            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Goal, A::Error> {
                #[derive(Deserialize)]
                #[serde(deny_unknown_fields)]
                struct Finite {
                    finite: Object<Input>,
                }
                let goal = Finite::deserialize(MapAccessDeserializer::new(map))?;
                Ok(Goal::Finite(goal.finite.0))
            }
        }
        d.deserialize_any(GoalVisitor)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    scope: String,
    revision: String,
    projection: String,
    units: String,
    #[serde(deserialize_with = "bounded")]
    vertices: Vec<String>,
    #[serde(deserialize_with = "bounded")]
    edges: Vec<Object<Edge>>,
    start: usize,
    #[serde(deserialize_with = "bounded")]
    targets: Vec<usize>,
    // Explicit deserializer makes a missing key an error even for Option.
    #[serde(deserialize_with = "Option::deserialize")]
    revoked: Option<usize>,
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
    match String::deserialize(d)?.as_str() {
        "owner" => Ok(graph::Kind::Owner),
        "copy" => Ok(graph::Kind::Copy),
        "context" => Ok(graph::Kind::Context),
        _ => Err(de::Error::custom("unknown edge kind")),
    }
}

impl Input {
    fn with_input<T>(&self, use_input: impl FnOnce(graph::Input<'_>) -> T) -> T {
        let vertices: Vec<_> = self.vertices.iter().map(String::as_str).collect();
        let edges: Vec<_> = self
            .edges
            .iter()
            .map(|Object(edge)| graph::Edge {
                kind: edge.kind,
                from: edge.from,
                to: edge.to,
            })
            .collect();
        use_input(graph::Input {
            scope: &self.scope,
            revision: &self.revision,
            projection: &self.projection,
            units: &self.units,
            vertices: &vertices,
            edges: &edges,
            start: self.start,
            targets: &self.targets,
            revoked: self.revoked,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    input: Object<Input>,
    proof: Proof,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Proof {
    Path(#[serde(deserialize_with = "bounded")] Vec<[usize; 2]>),
    Cut(#[serde(deserialize_with = "bounded")] Vec<usize>),
}

pub(super) fn check(bytes: &[u8]) -> Result<graph::Outcome, Reject> {
    let Object(request): Object<Request> =
        serde_json::from_slice(bytes).map_err(|_| Reject::Malformed)?;
    if request.profile != graph::PROFILE {
        return Err(Reject::ProfileMismatch);
    }
    if request.checker != graph::checker_identity().to_hex().as_str() {
        return Err(Reject::CheckerMismatch);
    }
    let evidence = request.evidence.0;
    let proof = match &evidence.proof {
        Proof::Path(steps) => graph::Proof::Path(steps),
        Proof::Cut(side) => graph::Proof::Cut(side),
    };
    evidence.input.0.with_input(|input| {
        let evidence = graph::Evidence { input, proof };
        let replay = |goal: graph::Goal<'_>| {
            graph::replay(goal, &evidence)
                .map(|checked| checked.outcome())
                .map_err(Reject::Replay)
        };
        match request.goal {
            Goal::Finite(target) => target.with_input(|g| replay(graph::Goal::Finite(g))),
            Goal::SourceProjection => replay(graph::Goal::SourceProjection),
            Goal::AllGraphs => replay(graph::Goal::AllGraphs),
        }
    })
}
