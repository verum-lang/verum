//! Replay one independently pinned GST suffix attempt. Evidence is a trace
//! of completed callbacks, not evidence of transport, persistence or payment.
//! The forecast pin is opaque. Authenticate its contents and the close marker
//! outside this checker before accepting an outcome.
use crate::{admission::MAX_BYTES, paid_suffix as suffix};

pub const PROFILE: &str = "verum-paid-lifecycle/1";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reply<'a> {
    pub pin: &'a str,
    pub probe: &'a str,
    /// None means a returned null. An absent Read has no event.
    pub raw: Option<&'a str>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event<'a> {
    Publish {
        pin: &'a str,
        probe: &'a str,
    },
    Ack {
        pin: &'a str,
    },
    Read(Reply<'a>),
    /// Only after the record callback has resolved successfully.
    Record(Reply<'a>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End {
    Closed,
    Interrupted,
    Open,
}

#[derive(Debug, Clone, Copy)]
pub struct Trace<'a> {
    pub events: &'a [Event<'a>],
    pub end: End,
}

#[derive(Debug, Clone, Copy)]
pub struct Approval<'a> {
    pub suffix: suffix::Approval<'a>,
    /// Retained by the reviewer, never inferred from submitted evidence.
    pub trace_blake3: [u8; 32],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// Externally closed attempt with no channel callbacks in its transcript.
    NoDelivery,
    /// A checked journal row. Inspect the inner result before using a signal.
    Recorded(suffix::Outcome),
}

/// Every rejection leaves the channel judgment unknown, including AfterRead.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    ResourceExhausted,
    TraceMismatch,
    Order(usize),
    Pin(usize),
    Probe(usize),
    ChangedReply,
    JournalMismatch,
    Source(suffix::Failure),
    BeforePublish,
    BeforeAck,
    BeforeRead,
    AfterRead,
    Open,
}

use Failure::*;

/// BLAKE3 over the source context and exact ordered events, including
/// the terminal marker. This encodes data only. It does not validate it.
pub fn trace_digest(a: suffix::Approval<'_>, trace: Trace<'_>) -> Result<[u8; 32], Failure> {
    fn text(h: &mut blake3::Hasher, s: &str) -> Result<(), Failure> {
        if s.len() > MAX_BYTES {
            return Err(ResourceExhausted);
        }
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
        Ok(())
    }
    if trace.events.len() > 4 {
        return Err(ResourceExhausted);
    }
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&a.source_blake3);
    let c = a.context;
    for s in [c.pin, c.probe, c.owner, c.fact, c.question] {
        text(&mut h, s)?;
    }
    h.update(&(c.question_start as u64).to_le_bytes());
    h.update(&[u8::from(c.synthesize), trace.events.len() as u8]);
    for &event in trace.events {
        match event {
            Event::Publish { pin, probe } => {
                h.update(&[1]);
                text(&mut h, pin)?;
                text(&mut h, probe)?;
            }
            Event::Ack { pin } => {
                h.update(&[2]);
                text(&mut h, pin)?;
            }
            Event::Read(r) | Event::Record(r) => {
                h.update(&[if matches!(event, Event::Read(_)) {
                    3
                } else {
                    4
                }]);
                text(&mut h, r.pin)?;
                text(&mut h, r.probe)?;
                h.update(&[u8::from(r.raw.is_some())]);
                if let Some(raw) = r.raw {
                    text(&mut h, raw)?;
                }
            }
        }
    }
    h.update(&[match trace.end {
        End::Closed => 0,
        End::Interrupted => 1,
        End::Open => 2,
    }]);
    Ok(*h.finalize().as_bytes())
}

/// Recheck order and identity even when the submitted trace matches the
/// independent digest. No interrupt before Record can create a receipt.
pub fn check(
    a: Approval<'_>,
    e: suffix::Evidence<'_>,
    trace: Trace<'_>,
) -> Result<Outcome, Failure> {
    if trace_digest(a.suffix, trace)? != a.trace_blake3 {
        return Err(TraceMismatch);
    }
    let c = a.suffix.context;
    let mut read = None;
    for (i, &event) in trace.events.iter().enumerate() {
        let (pin, probe) = match (i, event) {
            (0, Event::Publish { pin, probe }) => (pin, Some(probe)),
            (1, Event::Ack { pin }) => (pin, None),
            (2, Event::Read(r)) => {
                read = r.raw;
                (r.pin, Some(r.probe))
            }
            (3, Event::Record(r)) => {
                if read != r.raw {
                    return Err(ChangedReply);
                }
                (r.pin, Some(r.probe))
            }
            _ => return Err(Order(i)),
        };
        if pin != c.pin {
            return Err(Pin(i));
        }
        if probe.is_some_and(|p| p != c.probe) {
            return Err(Probe(i));
        }
    }
    let n = trace.events.len();
    match (n, e.record) {
        (4, suffix::Record::Loss) if read.is_none() => {}
        (4, suffix::Record::Received(value)) if read == Some(value) => {}
        (0..=3, suffix::Record::Missing) => {}
        _ => return Err(JournalMismatch),
    }
    let row = suffix::check(a.suffix, e).map_err(Source)?;
    match (n, trace.end) {
        (3, _) => Err(AfterRead),
        (_, End::Open) => Err(Open),
        (0, End::Closed) => Ok(Outcome::NoDelivery),
        (0, End::Interrupted) => Err(BeforePublish),
        (1, _) => Err(BeforeAck),
        (2, _) => Err(BeforeRead),
        // Cancellation after successful persistence does not erase a row.
        (4, _) => Ok(Outcome::Recorded(row)),
        _ => Err(ResourceExhausted),
    }
}
