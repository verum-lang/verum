//! Optional source binding for an independently authenticated ordered journal.
//! The reviewer fixes the whole source digest, the projection rule and a
//! position for each event, including explicit visible losses. Neither an
//! unreported event nor an invalid span can be converted to a paid loss.
//! This step establishes only the projection. Pass the same entries to
//! one_loss_execution::replay to check the offers, world, cost and strategy.
use crate::{admission::MAX_BYTES, one_loss_execution::Entry};

/// One nonempty ASCII letter sequence, lowercase, as a compact JSON
/// singleton string array. No trimming, segmentation or Unicode folding.
pub const RULE: &str = "ascii-lower-word-json/1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location {
    /// Half-open byte offsets in the complete approved source.
    Reply { start: usize, end: usize },
    /// An explicit lost reply has no bytes. A pending offer has no row.
    Loss,
}

#[derive(Clone, Copy, Debug)]
pub struct Approval<'a> {
    pub source_blake3: [u8; 32],
    pub rule: &'a str,
    pub locations: &'a [Location],
}

#[derive(Clone, Copy, Debug)]
pub struct Evidence<'a> {
    pub source: &'a [u8],
    pub rule: &'a str,
    pub locations: &'a [Location],
}

/// Every error leaves the composed judgment unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    ResourceExhausted,
    UnsupportedRule,
    RuleMismatch,
    SourceMismatch,
    Coverage,
    LocationMismatch(usize),
    InvalidSpan(usize),
    UnsupportedReply(usize),
    ObservationMismatch(usize),
}

/// The caller must approve all three fields externally, together with
/// the original journal identity, before admitting submitted evidence.
/// Time is linear in source size plus turn count. No projection allocation.
pub fn check(
    approval: Approval<'_>,
    evidence: Evidence<'_>,
    entries: &[Entry<'_>],
) -> Result<(), Failure> {
    use Failure::*;
    // No valid prefix consumes more than the 128 distinct probe slots.
    if evidence.source.len() > MAX_BYTES
        || [
            entries.len(),
            approval.locations.len(),
            evidence.locations.len(),
        ]
        .into_iter()
        .any(|n| n > u128::BITS as usize)
    {
        return Err(ResourceExhausted);
    }
    if approval.rule != RULE {
        return Err(UnsupportedRule);
    }
    if evidence.rule != approval.rule {
        return Err(RuleMismatch);
    }
    if blake3::hash(evidence.source).as_bytes() != &approval.source_blake3 {
        return Err(SourceMismatch);
    }
    if approval.locations.len() != entries.len() || evidence.locations.len() != entries.len() {
        return Err(Coverage);
    }
    // Check the *entire* address roster before reducing a single reply.
    // Gaps are allowed, but even bytes outside the spans are authenticated.
    let mut cursor = 0;
    for (at, &location) in approval.locations.iter().enumerate() {
        if evidence.locations[at] != location {
            return Err(LocationMismatch(at));
        }
        if let Location::Reply { start, end } = location {
            if start < cursor || end <= start || end > evidence.source.len() {
                return Err(InvalidSpan(at));
            }
            cursor = end;
        }
    }
    for (at, (location, entry)) in approval.locations.iter().zip(entries).enumerate() {
        match (*location, entry.observed) {
            (Location::Loss, None) => {}
            (Location::Reply { start, end }, Some(signal)) => {
                let raw = &evidence.source[start..end];
                if !raw.iter().all(u8::is_ascii_alphabetic) {
                    return Err(UnsupportedReply(at));
                }
                let bytes = signal.as_bytes();
                if bytes.len() != raw.len() + 4
                    || !bytes.starts_with(b"[\"")
                    || !bytes.ends_with(b"\"]")
                    || !bytes[2..bytes.len() - 2]
                        .iter()
                        .copied()
                        .eq(raw.iter().map(u8::to_ascii_lowercase))
                {
                    return Err(ObservationMismatch(at));
                }
            }
            _ => return Err(ObservationMismatch(at)),
        }
    }
    Ok(())
}
