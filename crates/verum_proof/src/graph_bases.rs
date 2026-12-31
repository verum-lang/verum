//! Check the physical addresses of every edge in a finite graph replay.
//!
//! The reviewer independently fixes the full graph, including the compact
//! JSON scope ["verum-graph-bases/1", original_scope, ordered_bases]. Original
//! vertex JSON strings remain byte-bound, including opaque metadata. Only
//! owner, text and optional question are interpreted here. Physical membership
//! does not establish tokenisation, normalisation, completeness of extraction,
//! or the truth of the indicated relation between two text fragments.
use crate::graph_provenance::{self as graph, Failure, Kind};
use serde::{Deserialize, Deserializer, Serialize};

pub const FORMAT: &str = "verum-graph-bases/1";

/// A separate identity for this stronger admission. The underlying finite
/// graph checker also accepts opaque scopes and keeps its own identity.
pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum finite graph physical bases v1");
    h.update(graph::checker_identity().as_bytes());
    h.update(include_bytes!("graph_bases.rs"));
    h.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checked<'a>(graph::CheckedFinite<'a>);

impl<'a> Checked<'a> {
    pub fn graph(self) -> graph::CheckedFinite<'a> {
        self.0
    }
}

// Decode each source field once. Repeated references to a long document,
// including parallel edges, then take constant time per interval boundary.
struct Field(Box<[u16]>);

impl<'de> Deserialize<'de> for Field {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let text = Box::<str>::deserialize(d)?;
        if text.is_empty() {
            return Err(serde::de::Error::custom("empty field"));
        }
        Ok(Self(text.encode_utf16().collect()))
    }
}

impl Field {
    fn contains(&self, span: &Interval, field: &str) -> bool {
        let Interval(name, start, end) = span;
        let boundary = |i: usize| !matches!(self.0.get(i).copied(), Some(0xdc00..=0xdfff));
        name.as_ref() == field
            && start < end
            && *end <= self.0.len()
            && boundary(*start)
            && boundary(*end)
    }
}

#[derive(Deserialize)]
struct Document {
    owner: Box<str>,
    text: Field,
    // Missing means the question is contained in text. Explicit null is
    // invalid, since falling back would silently switch coordinate systems.
    #[serde(default, deserialize_with = "question")]
    question: Option<Field>,
}

fn question<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Field>, D::Error> {
    Field::deserialize(d).map(Some)
}

impl Document {
    fn read(raw: &str) -> Result<Self, Failure> {
        if !raw.trim_start().starts_with('{') {
            return Err(Failure::InvalidScope);
        }
        let doc: Self = serde_json::from_str(raw).map_err(|_| Failure::InvalidScope)?;
        if doc.owner.is_empty() {
            return Err(Failure::InvalidScope);
        }
        Ok(doc)
    }
}

#[derive(Deserialize, Serialize)]
struct Interval(Box<str>, usize, usize);

// Field order is the lexicographic wire order. Re-encoding also rules out
// positional structs, explicit nulls and alternative spellings of a scope.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Side {
    #[serde(skip_serializing_if = "Option::is_none")]
    fact: Option<Interval>,
    #[serde(skip_serializing_if = "Option::is_none")]
    owner: Option<Box<str>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    question: Option<Interval>,
    #[serde(skip_serializing_if = "Option::is_none")]
    text: Option<Interval>,
    vertex: usize,
}

impl Side {
    fn valid(&self, vertex: usize, kind: Kind, docs: &[Document]) -> bool {
        if self.vertex != vertex {
            return false;
        }
        // Endpoints are already bounded by the checked graph.
        let doc = &docs[vertex];
        match (kind, &self.owner, &self.text, &self.fact, &self.question) {
            (Kind::Owner, Some(owner), None, None, None) => *owner == doc.owner,
            (Kind::Copy, None, Some(span), None, None) => {
                doc.text.contains(span, "text") && span.1 == 0 && span.2 == doc.text.0.len()
            }
            (Kind::Context, None, None, Some(fact), Some(question)) => {
                doc.text.contains(fact, "text")
                    && match &doc.question {
                        Some(field) => field.contains(question, "question"),
                        None => {
                            doc.text.contains(question, "text")
                                && (fact.2 <= question.1 || question.2 <= fact.1)
                        }
                    }
            }
            _ => false,
        }
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Basis {
    from: Side,
    id: usize,
    kind: Box<str>,
    to: Side,
}

impl Basis {
    fn valid(&self, id: usize, edge: &graph::Edge, docs: &[Document]) -> bool {
        self.id == id
            && matches!(
                (edge.kind, self.kind.as_ref()),
                (Kind::Owner, "owner") | (Kind::Copy, "copy") | (Kind::Context, "context")
            )
            && self.from.valid(edge.from, edge.kind, docs)
            && self.to.valid(edge.to, edge.kind, docs)
            && (edge.kind != Kind::Owner || self.from.owner == self.to.owner)
    }
}

/// Both inputs must fit the graph's structural limits and match exactly
/// before we decode the agreed scope once. Every physical edge, even a
/// revoked or unused one, requires its own record at the same index.
pub fn replay<'a>(
    goal: graph::Goal<'a>,
    evidence: &graph::Evidence<'_>,
) -> Result<Checked<'a>, Failure> {
    let checked = graph::replay(goal, evidence)?;
    let input = checked.input();
    if input.units != "UTF-16" {
        return Err(Failure::InvalidScope);
    }
    let scope: (Box<str>, Box<str>, Box<[Basis]>) =
        serde_json::from_str(input.scope).map_err(|_| Failure::InvalidScope)?;
    if scope.0.as_ref() != FORMAT
        || scope.1.is_empty()
        || scope.2.len() != input.edges.len()
        || serde_json::to_string(&scope).map_err(|_| Failure::InvalidScope)? != input.scope
    {
        return Err(Failure::InvalidScope);
    }
    let docs = input
        .vertices
        .iter()
        .map(|raw| Document::read(raw))
        .collect::<Result<Box<[_]>, _>>()?;
    for (id, (basis, edge)) in scope.2.iter().zip(input.edges).enumerate() {
        if !basis.valid(id, edge, &docs) {
            return Err(Failure::InvalidScope);
        }
    }
    Ok(Checked(checked))
}
