//! An explicit bridge from reviewer-approved UTF-16 code-unit addresses
//! to a claimant's UTF-8 byte addresses on the very same source.
//! No normalization, unescaping, token selection or UTF-16 byte decoding.
//! Only the coordinate system changes. Signal reduction and the original
//! source pin are checked by one_loss_source on the original bytes.
use crate::{
    admission::MAX_BYTES,
    one_loss_execution::Entry,
    one_loss_source::{self as source, Location},
};

pub const SCHEMA: &str = "verum-one-loss-utf16/1";

/// A distinct type prevents passing UTF-16 offsets to the byte checker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Address {
    /// Half-open indices in UTF-16 code units from the beginning of the file.
    Reply {
        start: usize,
        end: usize,
    },
    Loss,
}

#[derive(Debug, Clone, Copy)]
pub struct Approval<'a> {
    pub schema: &'a str,
    pub source_blake3: [u8; 32],
    pub rule: &'a str,
    pub addresses: &'a [Address],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    UnsupportedSchema,
    InvalidUtf8,
    SplitSurrogate { turn: usize, unit: usize },
    Projection(source::Failure),
}

/// The caller approves the schema, pin, rule and all addresses externally.
/// The evidence still claims byte ranges. Return verified byte ranges only
/// after the complete source, locations and projected signals agree. As for
/// the byte profile, offers and payments require separate execution replay.
///
/// One forward cursor visits each scalar at most once. A code unit count
/// cannot exceed the bounded input byte length. No per-character index.
pub fn check(
    expected: Approval<'_>,
    evidence: source::Evidence<'_>,
    entries: &[Entry<'_>],
) -> Result<Box<[Location]>, Failure> {
    use Failure::Projection;
    if expected.schema != SCHEMA {
        return Err(Failure::UnsupportedSchema);
    }
    // Bound traversal and the address buffer before delegating to the
    // original projection checker, which also limits entries and evidence.
    if evidence.source.len() > MAX_BYTES || expected.addresses.len() > u128::BITS as usize {
        return Err(Projection(source::Failure::ResourceExhausted));
    }
    // Validate even unselected gaps and the suffix after the final reply.
    let text = std::str::from_utf8(evidence.source).map_err(|_| Failure::InvalidUtf8)?;
    let mut chars = text.chars();
    let mut units = 0usize;
    let invalid = |turn| Projection(source::Failure::InvalidSpan(turn));
    let mut boundary = |turn, target| {
        if target < units {
            return Err(invalid(turn));
        }
        while units < target {
            units += chars.next().ok_or_else(|| invalid(turn))?.len_utf16();
        }
        if units != target {
            return Err(Failure::SplitSurrogate { turn, unit: target });
        }
        Ok(text.len() - chars.as_str().len())
    };
    let mapped = expected
        .addresses
        .iter()
        .enumerate()
        .map(|(turn, &address)| match address {
            Address::Loss => Ok(Location::Loss),
            Address::Reply { start, end } if start < end => Ok(Location::Reply {
                start: boundary(turn, start)?,
                end: boundary(turn, end)?,
            }),
            Address::Reply { .. } => Err(invalid(turn)),
        })
        .collect::<Result<Box<[_]>, _>>()?;
    // Keep conversion private. The unverified mapping cannot be reused
    // against a different source, even if it would give identical signals.
    source::check(
        source::Approval {
            source_blake3: expected.source_blake3,
            rule: expected.rule,
            locations: &mapped,
        },
        evidence,
        entries,
    )
    .map_err(Projection)?;
    Ok(mapped)
}
