//! Canonical JSON transport for verum-int-difference-branch/1. This is
//! distinct from the native proof-term worker. Pin this reader independently.
//!
//! Use serde_json::to_vec on packet. Only the certificate comes from the
//! file. The caller must derive the expected request from its own approved
//! source, arguments and selection. No search and no serialized verdict.
use crate::{
    admission::{MAX_BYTES, MAX_DEPTH, MAX_NODES},
    difference::{Conclusion, Evidence, Step},
    difference_branch::{self as branch, Case, Request},
};
use serde::{Deserialize, Deserializer, Serialize, de::IgnoredAny};
use std::{
    io::{self, Write},
    sync::OnceLock,
};

pub fn reader_identity() -> blake3::Hash {
    let mut hash = blake3::Hasher::new_derive_key("Verum signed difference canonical JSON v1");
    hash.update(branch::checker_identity().as_bytes());
    hash.update(&(MAX_DEPTH as u64).to_le_bytes());
    hash.update(include_bytes!("difference_branch_load.rs"));
    hash.finalize()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    ResourceExhausted,
    Malformed,
    WrongProfile,
    WrongChecker,
    WrongInputOrEncoding,
    Replay(branch::Error),
}

#[derive(Serialize)]
struct Packet<'a> {
    profile: &'a str,
    checker: &'a str,
    submitted: Request<'a>,
    cases: &'a [Case<'a>],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Incoming<'a> {
    profile: &'a str,
    checker: &'a str,
    // Never accept a sender-selected request as authority. Its ENTIRE
    // serialized representation is compared below, including disabled rows.
    #[serde(rename = "submitted")]
    _untrusted: IgnoredAny,
    cases: Box<[Record]>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    index: usize,
    evidence: Proof,
}

#[derive(Deserialize)]
enum Proof {
    Model(Box<[i64]>),
    Cycle(#[serde(deserialize_with = "walk")] Box<[Step]>),
}

fn walk<'de, D: Deserializer<'de>>(d: D) -> Result<Box<[Step]>, D::Error> {
    #[derive(Deserialize)]
    enum Direction {
        Forward(usize),
        Reverse(usize),
    }
    let raw = Box::<[Direction]>::deserialize(d)?;
    Ok(raw
        .into_vec()
        .into_iter()
        .map(|x| match x {
            Direction::Forward(i) => Step::Forward(i),
            Direction::Reverse(i) => Step::Reverse(i),
        })
        .collect())
}

fn checker() -> &'static str {
    static CHECKER: OnceLock<Box<str>> = OnceLock::new();
    CHECKER.get_or_init(|| branch::checker_identity().to_hex().as_str().into())
}

/// Persist with serde_json::to_vec directly, without intermediate maps,
/// decoration or newline. Constructing a packet does not validate it.
pub fn packet<'a>(submitted: Request<'a>, cases: &'a [Case<'a>]) -> impl Serialize + 'a {
    Packet {
        profile: branch::PROFILE,
        checker: checker(),
        submitted,
        cases,
    }
}

// Compare incrementally, without decoding a second formula tree or
// allocating a second copy of the envelope for an untrusted request.
struct Compare<'a>(&'a [u8]);
impl Write for Compare<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0 = self
            .0
            .strip_prefix(bytes)
            .ok_or(io::ErrorKind::InvalidData)?;
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

// Guard allocations before deserialization. A valid packet has 32 manifest
// bytes, <=6 numeric operands per atom (charged 13 by branch), one index per
// branch and one number per model value or step. Quoted names do not count.
// Precise work and repeated label budgets remain in branch::replay.
fn preflight(bytes: &[u8]) -> Result<(), Error> {
    if bytes.len() > MAX_BYTES {
        return Err(Error::ResourceExhausted);
    }
    let (mut quoted, mut escaped, mut digits) = (false, false, false);
    let mut depth = 0usize;
    let mut remaining = MAX_NODES + 32;
    for &c in bytes {
        if quoted {
            if escaped {
                escaped = false;
            } else if c == b'\\' {
                escaped = true;
            } else if c == b'"' {
                quoted = false;
            }
            continue;
        }
        if c.is_ascii_digit() && !digits {
            remaining = remaining.checked_sub(1).ok_or(Error::ResourceExhausted)?;
        }
        digits = c.is_ascii_digit();
        match c {
            b'"' => quoted = true,
            b'{' | b'[' => {
                depth += 1;
                if depth > MAX_DEPTH {
                    return Err(Error::ResourceExhausted);
                }
            }
            b'}' | b']' => depth = depth.checked_sub(1).ok_or(Error::Malformed)?,
            _ => {}
        }
    }
    Ok(())
}

/// The exact canonical encoding is part of admission. Extra, duplicate,
/// reordered and unknown keys are rejected even in the opaque submitted
/// object. Different valid proofs of the identical request are allowed.
pub fn replay(approved: Request<'_>, bytes: &[u8]) -> Result<Conclusion, Error> {
    preflight(bytes)?;
    let incoming: Incoming<'_> = serde_json::from_slice(bytes).map_err(|_| Error::Malformed)?;
    if incoming.profile != branch::PROFILE {
        return Err(Error::WrongProfile);
    }
    if incoming.checker != checker() {
        return Err(Error::WrongChecker);
    }
    let cases: Box<[_]> = incoming
        .cases
        .iter()
        .map(|r| Case {
            index: r.index,
            evidence: match &r.evidence {
                Proof::Model(m) => Evidence::Model(m),
                Proof::Cycle(w) => Evidence::Cycle(w),
            },
        })
        .collect();
    // This is a lossless equality check on all bytes, not a digest test.
    // No parsed packet object can replace the receiver's approved request.
    let mut expected = Compare(bytes);
    if serde_json::to_writer(&mut expected, &packet(approved, &cases)).is_err()
        || !expected.0.is_empty()
    {
        return Err(Error::WrongInputOrEncoding);
    }
    // The submitted term is byte-identical to the independently approved one.
    branch::replay(approved, approved, &cases).map_err(|e| match e {
        branch::Error::ResourceExhausted => Error::ResourceExhausted,
        _ => Error::Replay(e),
    })
}
