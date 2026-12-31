//! Bind a single externally selected trial to the complete recorded document.
//! This checks byte provenance within that approval and a restricted final
//! ASCII word projection. It does not establish source authenticity, parse
//! prose, verify a GST policy, charge an attempt or issue a decision.
use crate::{
    admission::MAX_BYTES,
    one_loss_execution::{Entry, Offer},
    one_loss_source as source, one_loss_utf16 as utf16,
};
use sha2::{Digest, Sha256};
use std::io::{self, Write};

pub const PROFILE: &str = "verum-paid-suffix/1";

pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum checked paid suffix v1");
    for text in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("paid_suffix.rs"),
        include_str!("one_loss_source.rs"),
        include_str!("one_loss_utf16.rs"),
        include_str!("one_loss_execution.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    h.update(&(MAX_BYTES as u64).to_le_bytes());
    h.finalize()
}

/// Absolute half-open coordinates. Approval uses UTF-16, evidence uses bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context<'a> {
    pub owner: &'a str,
    pub probe: &'a str,
    /// The published offer ID, 64 lowercase hexadecimal digits.
    pub pin: &'a str,
    pub fact: &'a str,
    pub question: &'a str,
    /// Always in UTF-16 units, including in the submitted context.
    pub question_start: usize,
    pub synthesize: bool,
}

/// Exact bytes on either side of the single approved word, within the raw
/// suffix. Case conversion applies to the word alone, never this template.
#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    pub before: &'a str,
    pub after: &'a str,
}

#[derive(Clone, Copy, Debug)]
pub struct Approval<'a> {
    pub profile: &'a str,
    pub context: Context<'a>,
    pub source_blake3: [u8; 32],
    /// External SHA-256 receipts. Both absent exactly for a missing entry.
    pub observed: Option<[u8; 32]>,
    pub source_pin: Option<[u8; 32]>,
    pub rule: &'a str,
    pub raw: Span,
    pub frame: Option<Frame<'a>>,
    pub observation: Option<Span>,
    pub signal: Option<&'a str>,
}

#[derive(Clone, Copy, Debug)]
pub enum Record<'a> {
    Missing,
    Loss,
    Received(&'a str),
}

#[derive(Clone, Copy, Debug)]
pub struct Evidence<'a> {
    pub context: Context<'a>,
    pub source: &'a str,
    pub record: Record<'a>,
    pub raw_bytes: Span,
    pub observation_bytes: Option<Span>,
    pub signal: Option<&'a str>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Missing,
    Loss,
    Empty,
    Projected,
    Unmeasured,
}

/// Every error leaves the judgment unknown. None proves a negative decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    UnsupportedProfile,
    UnsupportedRule,
    ResourceExhausted,
    InvalidContext,
    OwnerMismatch,
    ProbeMismatch,
    PinMismatch,
    FactMismatch,
    QuestionMismatch,
    QuestionStartMismatch,
    SynthesisMismatch,
    SourceMismatch,
    ReceiptMismatch,
    SourcePinMismatch,
    InvalidBoundary,
    RawMismatch,
    IncompleteProjection,
    UnexpectedProjection,
    ObservationMismatch,
    FrameMismatch,
    PartialWord,
    UnsupportedProjection,
    SignalMismatch,
}

use Failure::*;

// ECMAScript WhiteSpace and LineTerminator. All are single UTF-16 units.
// Rust's is_whitespace would accept U+0085 and miss U+FEFF.
fn space(c: char) -> bool {
    matches!(
        c, '\t'..='\r' | ' ' | '\u{a0}' | '\u{1680}' | '\u{2000}'..='\u{200a}'
            | '\u{2028}' | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}' | '\u{feff}'
    )
}

fn context(a: Context<'_>, b: Context<'_>) -> Result<[u8; 32], Failure> {
    for (left, right, failure) in [
        (a.owner, b.owner, OwnerMismatch),
        (a.probe, b.probe, ProbeMismatch),
        (a.pin, b.pin, PinMismatch),
        (a.fact, b.fact, FactMismatch),
        (a.question, b.question, QuestionMismatch),
    ] {
        if left.len() > MAX_BYTES || right.len() > MAX_BYTES {
            return Err(ResourceExhausted);
        }
        if left != right {
            return Err(failure);
        }
        if left.chars().all(space) {
            return Err(InvalidContext);
        }
    }
    if a.question_start != b.question_start {
        return Err(QuestionStartMismatch);
    }
    if a.synthesize != b.synthesize {
        return Err(SynthesisMismatch);
    }
    if a.pin.len() != 64
        || !a
            .pin
            .bytes()
            .all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(InvalidContext);
    }
    let mut pin = [0; 32];
    for (i, byte) in pin.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&a.pin[2 * i..2 * i + 2], 16).map_err(|_| InvalidContext)?;
    }
    Ok(pin)
}

// Only the gap between the exact published fact and question may contain
// undeclared whitespace. The question owns all its trailing whitespace.
fn suffix<'a>(a: Approval<'_>, e: Evidence<'a>) -> Result<&'a str, Failure> {
    let c = a.context;
    let mut rest = e.source.strip_prefix(c.fact).ok_or(FactMismatch)?.chars();
    let gap = c
        .question_start
        .checked_sub(c.fact.encode_utf16().count())
        .filter(|&n| n <= rest.as_str().len())
        .ok_or(InvalidBoundary)?;
    for _ in 0..gap {
        if !rest.next().is_some_and(space) {
            return Err(InvalidBoundary);
        }
    }
    let answer = rest
        .as_str()
        .strip_prefix(c.question)
        .ok_or(QuestionMismatch)?;
    // All additions are bounded by the length of the checked UTF-8 source.
    let start = c.question_start + c.question.encode_utf16().count();
    let units = Span {
        start,
        end: start + answer.encode_utf16().count(),
    };
    let bytes = Span {
        start: e.source.len() - answer.len(),
        end: e.source.len(),
    };
    if a.raw != units || e.raw_bytes != bytes {
        return Err(RawMismatch);
    }
    Ok(answer)
}

// Stream exactly the compact JSON arrays used by the GST receipt protocol.
// These fixed tuples contain only valid Unicode strings, null, a bounded
// integer and a boolean. No floating point numbers or unordered objects.
fn receipt(value: impl serde::Serialize) -> Result<[u8; 32], Failure> {
    struct Sink(Sha256);
    impl Write for Sink {
        fn write(&mut self, input: &[u8]) -> io::Result<usize> {
            self.0.update(input);
            Ok(input.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut sink = Sink(Sha256::new());
    serde_json::to_writer(&mut sink, &value).map_err(|_| UnsupportedProjection)?;
    Ok(sink.0.finalize().into())
}

fn check_receipts(a: Approval<'_>, e: Evidence<'_>, reply: Option<&str>) -> Result<(), Failure> {
    let c = a.context;
    let observed = receipt((c.pin, c.probe, reply))?;
    if a.observed != Some(observed) {
        return Err(ReceiptMismatch);
    }
    let mut hex = [0u8; 64];
    const DIGITS: &[u8] = b"0123456789abcdef";
    for (pair, byte) in hex.chunks_exact_mut(2).zip(observed) {
        pair[0] = DIGITS[usize::from(byte >> 4)];
        pair[1] = DIGITS[usize::from(byte & 15)];
    }
    let id = std::str::from_utf8(&hex).map_err(|_| InvalidContext)?;
    let origin = receipt((
        "gst.paid-source/1",
        id,
        c.owner,
        e.source,
        c.question_start,
        c.synthesize,
    ))?;
    if a.source_pin != Some(origin) {
        return Err(SourcePinMismatch);
    }
    Ok(())
}

fn project(
    a: Approval<'_>,
    e: Evidence<'_>,
    pin: [u8; 32],
    full: &str,
) -> Result<Outcome, Failure> {
    let frame = a.frame.ok_or(IncompleteProjection)?;
    if frame.before.len() > MAX_BYTES || frame.after.len() > MAX_BYTES {
        return Err(ResourceExhausted);
    }
    // Only a template this profile can read may witness an unseen frame.
    // The successful projection path binds both strings to the exact source.
    let left = frame.before.chars().next_back();
    let right = frame.after.chars().next();
    if left.is_some_and(|c| c.is_ascii_alphanumeric())
        || right.is_some_and(|c| c.is_ascii_alphanumeric())
    {
        return Err(PartialWord);
    }
    let separator = |c| space(c) || matches!(c, '.' | '!' | '?' | ';');
    if left.is_some_and(|c| !separator(c)) || !frame.after.chars().all(separator) {
        return Err(UnsupportedProjection);
    }
    // A recorded reply outside this frame cannot authorize a projection.
    // No assertion is made about any other reader or the cost of the probe.
    if full
        .strip_prefix(frame.before)
        .and_then(|s| s.strip_suffix(frame.after))
        .is_none()
    {
        return if a.observation.is_none()
            && e.observation_bytes.is_none()
            && a.signal.is_none()
            && e.signal.is_none()
        {
            Ok(Outcome::Unmeasured)
        } else {
            Err(FrameMismatch)
        };
    }
    let (Some(u), Some(b), Some(expected), Some(signal)) =
        (a.observation, e.observation_bytes, a.signal, e.signal)
    else {
        return Err(IncompleteProjection);
    };
    if expected != signal {
        return Err(SignalMismatch);
    }
    if u.start < a.raw.start
        || u.end > a.raw.end
        || u.start >= u.end
        || b.start < e.raw_bytes.start
        || b.end > e.raw_bytes.end
        || b.start >= b.end
    {
        return Err(ObservationMismatch);
    }
    // Only observed is consumed by the projection API. The single-record
    // adapter carries the offer pin at ordinal zero with no spending authority.
    // It is never submitted to the one-loss execution checker.
    let entry = Entry {
        issued: Offer {
            plan: pin,
            node: 0,
            probe: a.context.probe,
            cost: 0,
        },
        observed: Some(signal),
    };
    let address = utf16::Address::Reply {
        start: u.start,
        end: u.end,
    };
    let location = source::Location::Reply {
        start: b.start,
        end: b.end,
    };
    utf16::check(
        utf16::Approval {
            schema: utf16::SCHEMA,
            source_blake3: a.source_blake3,
            rule: a.rule,
            addresses: &[address],
        },
        source::Evidence {
            source: e.source.as_bytes(),
            rule: a.rule,
            locations: &[location],
        },
        &[entry],
    )
    .map_err(|err| match err {
        utf16::Failure::Projection(source::Failure::ResourceExhausted) => ResourceExhausted,
        utf16::Failure::Projection(source::Failure::ObservationMismatch(_)) => SignalMismatch,
        utf16::Failure::Projection(source::Failure::UnsupportedReply(_)) => UnsupportedProjection,
        _ => ObservationMismatch,
    })?;
    // Having established both scalar boundaries, test only the surroundings.
    // No search for a plausible occurrence or inference of a reader's intent.
    let prefix = &e.source[e.raw_bytes.start..b.start];
    let tail = &e.source[b.end..];
    if prefix != frame.before || tail != frame.after {
        return Err(FrameMismatch);
    }
    Ok(Outcome::Projected)
}

/// Approve the source hash, all context fields, both receipts and the
/// absolute observation independently. A paid loss can coexist with an
/// original document whose reply never arrived. It proves no projection.
pub fn check(a: Approval<'_>, e: Evidence<'_>) -> Result<Outcome, Failure> {
    if a.profile != PROFILE {
        return Err(UnsupportedProfile);
    }
    if a.rule != source::RULE {
        return Err(UnsupportedRule);
    }
    let pin = context(a.context, e.context)?;
    let received = match e.record {
        Record::Received(raw) => Some(raw),
        _ => None,
    };
    if [Some(e.source), received, a.signal, e.signal]
        .into_iter()
        .flatten()
        .any(|s| s.len() > MAX_BYTES)
    {
        return Err(ResourceExhausted);
    }
    if blake3::hash(e.source.as_bytes()).as_bytes() != &a.source_blake3 {
        return Err(SourceMismatch);
    }
    let full = suffix(a, e)?;
    let outcome = match e.record {
        Record::Missing => {
            if a.observed.is_some() {
                return Err(ReceiptMismatch);
            }
            if a.source_pin.is_some() {
                return Err(SourcePinMismatch);
            }
            Outcome::Missing
        }
        Record::Loss => {
            check_receipts(a, e, None)?;
            Outcome::Loss
        }
        Record::Received(reply) => {
            check_receipts(a, e, Some(reply))?;
            if full != reply {
                return Err(RawMismatch);
            }
            if reply.is_empty() {
                Outcome::Empty
            } else if reply.chars().all(space) {
                return Err(UnsupportedProjection);
            } else {
                return project(a, e, pin, full);
            }
        }
    };
    if a.frame.is_some()
        || a.observation.is_some()
        || e.observation_bytes.is_some()
        || a.signal.is_some()
        || e.signal.is_some()
    {
        return Err(UnexpectedProjection);
    }
    Ok(outcome)
}
