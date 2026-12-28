//! Strict frontend for one non-service case in GST's partial-event fixture.
//! Raw strings never become source text. Label allocation follows the
//! encounter order in check_partial_event.py::encode, including fresh IDs.
use crate::{
    Candidate, Error, Event, MAX_ATOMS, MAX_COMPARISONS, MAX_SEGMENTS, MAX_SLOTS, Plan, Result,
    nullable,
};
use serde::{Deserialize, Deserializer};
use verum_common::{List, Map, Maybe, Set, Text};
use verum_source_proof::sha256;

pub const MAX_CASE_BYTES: usize = 8 * 1024 * 1024;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Owner {
    id: Text,
    output: List<Text>,
}

fn present<'de, D: Deserializer<'de>>(de: D) -> std::result::Result<Maybe<Text>, D::Error> {
    Text::deserialize(de).map(Some)
}

// GST accepts the JSON integer -0 as coordinate zero. serde_json decodes it
// as a float on the u64 path. Request its integer-only i128 parser for each
// token so -0.0 and -0e0 remain invalid, then store only checked u64 values.
fn projection<'de, D: Deserializer<'de>>(de: D) -> std::result::Result<List<u64>, D::Error> {
    struct Positions;
    impl<'de> serde::de::Visitor<'de> for Positions {
        type Value = List<u64>;

        fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.write_str("an array of nonnegative integer coordinates")
        }

        fn visit_seq<A: serde::de::SeqAccess<'de>>(
            self,
            mut seq: A,
        ) -> std::result::Result<Self::Value, A::Error> {
            let mut positions = List::new();
            while let Some(i) = seq.next_element::<i128>()? {
                positions.push(u64::try_from(i).map_err(serde::de::Error::custom)?);
            }
            Ok(positions)
        }
    }
    de.deserialize_seq(Positions)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    id: Text,
    history: Text,
    source: Text,
    #[serde(default, deserialize_with = "present")]
    field: Maybe<Text>,
    #[serde(deserialize_with = "projection")]
    projection: List<u64>,
    #[serde(deserialize_with = "crate::wire::objects")]
    candidates: List<Owner>,
    #[serde(deserialize_with = "nullable")]
    observation: Maybe<List<Text>>,
    retained: List<Text>,
    #[serde(deserialize_with = "nullable")]
    decision: Maybe<List<Text>>,
}

fn label(table: &mut Map<Text, u64>, name: Text) -> u64 {
    let next = table.len() as u64;
    *table.entry(name).or_insert(next)
}

/// Use case.plan() to retain the input binding. The typed event view only
/// exposes numeric IDs and atoms. Forecast authentication is separate.
pub struct Case {
    event: Event,
    digest: Text,
}

impl Case {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        if bytes.len() > MAX_CASE_BYTES {
            return Err(Error::Exhausted("case_bytes".into()));
        }
        let raw: Input = crate::wire::parse(bytes).map_err(|_| Error::InvalidCase)?;
        if raw.candidates.len().max(raw.retained.len()) > MAX_SEGMENTS * MAX_SLOTS
            || raw.projection.len() > MAX_COMPARISONS
        {
            return Err(Error::Exhausted("event_size".into()));
        }
        let count = raw
            .candidates
            .iter()
            .map(|row| &row.output)
            .chain(raw.observation.iter())
            .chain(raw.decision.iter())
            .fold(0usize, |n, xs| n.saturating_add(xs.len()));
        if count > MAX_ATOMS {
            return Err(Error::Exhausted("atom_limit".into()));
        }
        let last = raw
            .projection
            .iter()
            .copied()
            .max()
            .ok_or(Error::InvalidCase)?;
        let mut seen = Set::new();
        let field_only = raw.field.is_some();
        let bad_width =
            |out: &List<Text>| out.len() as u64 <= last || (field_only && out.len() != 1);
        if raw.id.is_empty()
            || raw.history.is_empty()
            || raw.source.is_empty()
            || raw.candidates.is_empty()
            || raw.projection.iter().any(|&i| !seen.insert(i))
            || raw
                .field
                .as_ref()
                .is_some_and(|f| f.is_empty() || raw.projection.as_slice() != [0])
            || raw.observation.as_ref().is_some_and(bad_width)
            || raw.decision.as_ref().is_some_and(List::is_empty)
        {
            return Err(Error::InvalidCase);
        }
        let mut owners = Map::new();
        let mut atoms = Map::new();
        let mut output = |xs: List<Text>| xs.into_iter().map(|x| label(&mut atoms, x)).collect();
        let mut candidates = List::new();
        for row in raw.candidates {
            if row.id.is_empty() || owners.contains_key(&row.id) || bad_width(&row.output) {
                return Err(Error::InvalidCase);
            }
            candidates.push(Candidate {
                id: label(&mut owners, row.id),
                output: output(row.output),
            });
        }
        let mut seen_ids = Set::new();
        for id in raw.retained {
            if id.is_empty() || !seen_ids.insert(label(&mut owners, id)) {
                return Err(Error::InvalidCase);
            }
        }
        let retained = (0..owners.len() as u64)
            .filter(|i| seen_ids.contains(i))
            .collect();
        Ok(Self {
            event: Event {
                field_only,
                positions: raw.projection,
                candidates,
                observation: raw.observation.map(&mut output),
                retained,
                decision: raw.decision.map(output),
            },
            digest: sha256(bytes).into(),
        })
    }

    pub fn event(&self) -> &Event {
        &self.event
    }

    pub fn plan(&self) -> Result<Plan<'_>> {
        let mut plan = self.event.plan()?;
        plan.case_sha256 = Some(self.digest.clone());
        Ok(plan)
    }
}
