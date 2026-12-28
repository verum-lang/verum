//! Checked reduction of interned partial events over bounded finite judgments.
//! Each event binds one canonical owner order and both worker identities.
#![cfg(unix)]

mod case;
mod compose;
mod encode;
mod judgment;
mod reference;
mod rows;
mod wire;
mod workers;

pub use case::{Case, MAX_CASE_BYTES};
pub use compose::Composition;
pub use rows::{RowComposition, RowEvidence};
use serde::{Deserialize, Serialize};
use std::ops::Range;
use verum_common::{List, Maybe, Text};
use verum_proof::{admission, limits::WorkerReceipt};
use verum_source_proof::{SourceReport, SourceRequest, elaborator_identity, finite, sha256};
pub use workers::{Pair, Pin};

pub const SCHEMA: &str = "verum-gst-partial-event/1";
// Keep the amount of work bounded separately from each worker's own policy.
pub const MAX_SEGMENTS: usize = 1024;
pub const MAX_COMPARISONS: usize = 32;
pub const MAX_ATOMS: usize = 1 << 20;
pub const MAX_SLOTS: usize = 96;
const CELLS_PER_SEGMENT: usize = 128;

// A missing field is not interchangeable with a recorded null. In
// particular deleting a segment's counterexample must fail decoding.
fn nullable<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(
    de: D,
) -> std::result::Result<Maybe<T>, D::Error> {
    Maybe::<T>::deserialize(de)
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Candidate {
    pub id: u64,
    pub output: List<u64>,
}

/// Interned event, following GST.PartialEvent.Event. Positions are zero-based.
/// Both identifier lists must already be in strictly increasing order.
/// Unknown retained IDs remain in the domain. A missing coordinate is distinct
/// from every atom, including atom zero. None and Some([]) are distinct.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Event {
    pub field_only: bool,
    pub positions: List<u64>,
    pub candidates: List<Candidate>,
    #[serde(deserialize_with = "nullable")]
    pub observation: Maybe<List<u64>>,
    pub retained: List<u64>,
    #[serde(deserialize_with = "nullable")]
    pub decision: Maybe<List<u64>>,
}

/// None of these errors is a proof of invalidity. A refutation requires a
/// checked, concrete counterexample and a complete traversal of the manifest.
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidCase,
    NonCanonical,
    ToolchainMismatch,
    EvidenceMismatch,
    Exhausted(Text),
    Interrupted(Text),
}

type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Bounds {
    pub ordinal: usize,
    #[serde(deserialize_with = "wire::object")]
    pub slots: Range<usize>,
    #[serde(deserialize_with = "wire::object")]
    pub candidates: Range<usize>,
    #[serde(deserialize_with = "wire::object")]
    pub retained: Range<usize>,
    #[serde(deserialize_with = "nullable")]
    pub first_id: Maybe<u64>,
    #[serde(deserialize_with = "nullable")]
    pub last_id: Maybe<u64>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Segment {
    #[serde(deserialize_with = "wire::object")]
    pub bounds: Bounds,
    pub source_sha256: Text,
    pub request_sha256: Text,
    pub statement_sha256: Text,
    pub judgment_sha256: Text,
    /// Local constructor of an independently checked false instance.
    #[serde(deserialize_with = "nullable")]
    pub counterexample: Maybe<usize>,
}

/// Untrusted transport. Only a new replay with a separately pinned pair,
/// the original event, and identical bounds and judgments establishes a verdict.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema: Text,
    #[serde(deserialize_with = "nullable")]
    pub case_sha256: Maybe<Text>,
    pub event_sha256: Text,
    #[serde(deserialize_with = "wire::object")]
    pub pin: Pin,
    pub profile: Text,
    pub elaborator: Text,
    pub native_profile: Text,
    pub checker: Text,
    #[serde(deserialize_with = "wire::objects")]
    pub segments: List<Segment>,
}

impl Manifest {
    /// Decode the bounded interchange format. Admission still requires
    /// Plan::replay on the original data and the independently selected pair.
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        if bytes.len() > MAX_CASE_BYTES {
            return Err(Error::Exhausted("manifest_bytes".into()));
        }
        wire::parse(bytes).map_err(|_| Error::EvidenceMismatch)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Valid,
    Invalid {
        ordinal: usize,
        local: usize,
        id: Maybe<u64>,
    },
}

#[derive(Debug)]
pub struct Checked {
    manifest: Manifest,
    verdict: Verdict,
}

impl Checked {
    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    pub fn verdict(&self) -> &Verdict {
        &self.verdict
    }
}

/// Inspectable single-segment evidence, never a verdict about the whole event.
pub struct Evidence {
    pub request: SourceRequest,
    pub report: SourceReport,
    pub source_worker: WorkerReceipt,
    pub native: admission::Report,
    pub segment: Segment,
}

struct Slot<'a> {
    id: Maybe<u64>,
    output: Maybe<&'a [u64]>,
    retained: bool,
}

pub struct Plan<'a> {
    event: &'a Event,
    case_sha256: Maybe<Text>,
    digest: Text,
    slots: List<Slot<'a>>,
    segments: List<Bounds>,
    anchor: usize,
    full_width: usize,
}

fn digest(value: &impl Serialize) -> Result<Text> {
    let bytes = serde_json::to_vec(value).map_err(|_| Error::EvidenceMismatch)?;
    Ok(sha256(&bytes).into())
}

impl Event {
    /// Linear merge of both complete inputs. The host only assigns positions
    /// and encodes data. It never filters a candidate or resolves a decision.
    pub fn plan(&self) -> Result<Plan<'_>> {
        let ps = self.candidates.as_slice();
        let ids = self.retained.as_slice();
        if ps.len().max(ids.len()) > MAX_SEGMENTS * MAX_SLOTS
            || self.positions.len() > MAX_COMPARISONS
        {
            return Err(Error::Exhausted("event_size".into()));
        }
        if ps.windows(2).any(|w| w[0].id >= w[1].id) || ids.windows(2).any(|w| w[0] >= w[1]) {
            return Err(Error::NonCanonical);
        }
        let mut atoms = 0usize;
        let mut longest = 0;
        for output in ps.iter().map(|p| &p.output).chain(self.decision.iter()) {
            longest = longest.max(output.len());
            atoms = atoms.saturating_add(output.len());
        }
        if atoms.saturating_add(self.observation.as_ref().map_or(0, List::len)) > MAX_ATOMS {
            return Err(Error::Exhausted("atom_limit".into()));
        }
        // Padding with missing coordinates up to the longest complete output
        // detects both extra and truncated suffixes on either side.
        let full_width = if self.decision.is_some() { longest } else { 0 };
        let columns = full_width
            + if self.observation.is_some() {
                self.positions.len()
            } else {
                0
            };
        if columns > MAX_COMPARISONS {
            return Err(Error::Exhausted("column_limit".into()));
        }
        let width = MAX_SLOTS.min(CELLS_PER_SEGMENT / columns.max(1));
        let (mut p, mut i) = (0, 0);
        let mut slots = List::new();
        let mut segments = List::new();
        let mut anchor = None;
        loop {
            if segments.len() == MAX_SEGMENTS {
                return Err(Error::Exhausted("segment_limit".into()));
            }
            let (start, p0, i0) = (slots.len(), p, i);
            while slots.len() - start < width && (p < ps.len() || i < ids.len()) {
                let id = match (ps.get(p), ids.get(i)) {
                    (Some(q), Some(&j)) => q.id.min(j),
                    (Some(q), None) => q.id,
                    (None, Some(&j)) => j,
                    (None, None) => unreachable!(),
                };
                let row = ps.get(p).filter(|q| q.id == id);
                let retained = ids.get(i) == Some(&id);
                if retained {
                    anchor.get_or_insert(slots.len());
                    i += 1;
                }
                p += usize::from(row.is_some());
                slots.push(Slot {
                    id: Some(id),
                    output: row.map(|q| q.output.as_slice()),
                    retained,
                });
            }
            // With no owners a decision still needs a witness. One empty slot
            // keeps that check live without inventing a candidate.
            if slots.is_empty() {
                slots.push(Slot {
                    id: None,
                    output: None,
                    retained: false,
                });
            }
            segments.push(Bounds {
                ordinal: segments.len(),
                slots: start..slots.len(),
                candidates: p0..p,
                retained: i0..i,
                first_id: slots[start].id,
                last_id: slots[slots.len() - 1].id,
            });
            if p == ps.len() && i == ids.len() {
                break;
            }
        }
        let plan = Plan {
            event: self,
            case_sha256: None,
            digest: digest(self)?,
            slots,
            segments,
            // For a decision, test the first retained owner (or the first
            // slot if none was retained). Exact makes this choice complete.
            anchor: anchor.unwrap_or(0),
            full_width,
        };
        plan.check_partition()?;
        Ok(plan)
    }
}

impl Plan<'_> {
    pub fn bounds(&self) -> &[Bounds] {
        self.segments.as_slice()
    }

    pub fn review(&self, pair: &Pair) -> Result<Checked> {
        self.run(pair, None, |_| Ok(()))
    }

    pub fn replay(&self, pair: &Pair, expected: &Manifest) -> Result<Checked> {
        self.run(pair, Some(expected), |_| Ok(()))
    }

    fn run(
        &self,
        pair: &Pair,
        expected: Maybe<&Manifest>,
        mut collect: impl FnMut(&Evidence) -> Result<()>,
    ) -> Result<Checked> {
        let mut manifest = Manifest {
            schema: SCHEMA.into(),
            case_sha256: self.case_sha256.clone(),
            event_sha256: self.digest.clone(),
            pin: pair.pin().clone(),
            profile: finite::PROFILE.into(),
            elaborator: elaborator_identity().into(),
            checker: admission::checker_identity().into(),
            native_profile: admission::PROFILE.into(),
            segments: List::new(),
        };
        if let Some(stored) = expected {
            if stored.schema != manifest.schema
                || stored.case_sha256 != manifest.case_sha256
                || stored.event_sha256 != manifest.event_sha256
                || stored.profile != manifest.profile
                || stored.native_profile != manifest.native_profile
                || stored.pin != manifest.pin
                || stored.elaborator != manifest.elaborator
                || stored.checker != manifest.checker
                || stored.segments.len() != self.segments.len()
                || stored
                    .segments
                    .iter()
                    .zip(&self.segments)
                    .any(|(s, b)| &s.bounds != b)
            {
                return Err(Error::EvidenceMismatch);
            }
        }
        let mut verdict = Verdict::Valid;
        for (index, bounds) in self.segments.iter().enumerate() {
            let evidence = self.evidence(pair, index)?;
            if expected.is_some_and(|stored| stored.segments[index] != evidence.segment) {
                return Err(Error::EvidenceMismatch);
            }
            collect(&evidence)?;
            let segment = evidence.segment;
            if let Some(local) = segment.counterexample {
                if verdict == Verdict::Valid {
                    verdict = Verdict::Invalid {
                        ordinal: index,
                        local,
                        id: self.slots[bounds.slots.start + local].id,
                    };
                }
            }
            manifest.segments.push(segment);
        }
        Ok(Checked { manifest, verdict })
    }
}
