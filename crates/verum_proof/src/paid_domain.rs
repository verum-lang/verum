//! Frozen physical copy domain of one externally approved single-word reader.
//! A forecast cites word witnesses in the OFFER, never target decision spans.
//! No authentication, induction of readers, or execution of prediction rules.
use crate::{
    admission::MAX_BYTES,
    paid_prior::{Outcome, Prediction},
    paid_readers::Candidate,
    paid_suffix::{self as suffix, Approval, Context, Evidence, Frame, Span},
};

pub const PROFILE: &str = "verum-paid-reader-domain/1";
const WIDTH: usize = 128;

#[derive(Clone, Copy)]
pub struct Support<'a> {
    pub id: &'a str,
    /// Explicit ordered witnesses for this prediction, not all equal words.
    pub sites: &'a [Span],
}

#[derive(Clone, Copy)]
pub struct Registration<'a> {
    pub context: Context<'a>,
    /// UTF-16 start of the first question row, or the length of the offer text.
    pub prefix_end: usize,
    pub expected: Frame<'a>,
    /// Complete in source order, excluding all the words of the question.
    pub copies: &'a [Candidate<'a>],
    pub predictions: &'a [Prediction<'a>],
    pub support: &'a [Support<'a>],
}

pub struct Frozen<'a>(Registration<'a>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Limit,
    Context,
    Boundary,
    Inventory,
    Roster,
    Support(usize),
    Frame,
    Source(suffix::Failure),
    NoProjection(suffix::Outcome),
}

use Failure::*;

fn word(signal: &str) -> Result<&str, Failure> {
    signal
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"))
        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase()))
        .ok_or(Inventory)
}

// One or more rows of ASCII words, each closed by exactly one punctuation
// mark. Reject unused text too. Byte and UTF-16 offsets coincide here.
pub(crate) fn rows(
    text: &str,
    mut visit: impl FnMut(usize, usize, u8) -> Result<(), Failure>,
) -> Result<(), Failure> {
    let mut begin = None;
    let mut words = 0;
    let mut count = 0;
    let mut inside = false;
    for (i, byte) in text.bytes().enumerate() {
        if byte.is_ascii_alphabetic() {
            if !inside {
                words += 1;
                if words > WIDTH {
                    return Err(Limit);
                }
                begin.get_or_insert(i);
            }
            inside = true;
            continue;
        }
        inside = false;
        if byte.is_ascii_whitespace() {
            continue;
        }
        if !matches!(byte, b'.' | b'!' | b'?' | b';') {
            return Err(Unsupported);
        }
        visit(begin.take().ok_or(Unsupported)?, i, byte)?;
        count += 1;
    }
    if count == 0 || begin.is_some() {
        return Err(Unsupported);
    }
    Ok(())
}

fn inventory(r: Registration<'_>) -> Result<(), Failure> {
    let fact = r.context.fact;
    let question = r.context.question;
    let mut query = None;
    rows(question, |start, end, mark| {
        if mark != b'?' || query.is_some() {
            return Err(Unsupported);
        }
        query = Some(&question[start..end]);
        Ok(())
    })?;
    let query = query.ok_or(Unsupported)?;
    let mut stop = None;
    let mut index = 0;
    rows(fact, |start, end, mark| {
        if mark == b'?' {
            stop.get_or_insert(start);
        }
        if stop.is_some() {
            return Ok(());
        }
        let mut rest = &fact[start..end];
        while !rest.is_empty() {
            let offset = end - rest.len();
            let n = rest.bytes().take_while(u8::is_ascii_alphabetic).count();
            let token = &rest[..n];
            rest = rest[n..].trim_ascii_start();
            if query
                .split_ascii_whitespace()
                .any(|q| token.eq_ignore_ascii_case(q))
            {
                continue;
            }
            let site = r.copies.get(index).ok_or(Inventory)?;
            if site.address.start != offset
                || site.address.end != offset + n
                || !word(site.signal)?.eq_ignore_ascii_case(token)
            {
                return Err(Inventory);
            }
            index += 1;
        }
        Ok(())
    })?;
    if r.prefix_end != stop.unwrap_or(fact.len()) {
        return Err(Boundary);
    }
    if index != r.copies.len() {
        return Err(Inventory);
    }
    Ok(())
}

// Each preceding response row must be fixed and contain no copy site.
// The only possible copy is the final single-word row.
fn frame(r: Registration<'_>) -> Result<(), Failure> {
    if !matches!(r.expected.after, "." | ";" | "!") {
        return Err(Unsupported);
    }
    let before = r.expected.before;
    if before.trim_ascii().is_empty() {
        return Ok(());
    }
    rows(before, |start, end, mark| {
        if mark == b'?' {
            return Err(Unsupported);
        }
        for token in before[start..end].split_ascii_whitespace() {
            for c in r.copies {
                if word(c.signal)?.eq_ignore_ascii_case(token) {
                    return Err(Unsupported);
                }
            }
        }
        Ok(())
    })
}

/// No response, source digest of the response, or measured value is an input.
pub fn freeze(r: Registration<'_>) -> Result<Frozen<'_>, Failure> {
    if r.copies.len() > WIDTH || r.predictions.len() > WIDTH || r.support.len() > WIDTH {
        return Err(Limit);
    }
    let c = r.context;
    let mut budget = MAX_BYTES;
    let mut charge = |s: &str| {
        budget = budget.checked_sub(s.len()).ok_or(Limit)?;
        Ok::<(), Failure>(())
    };
    for text in [
        c.owner,
        c.probe,
        c.pin,
        c.fact,
        c.question,
        r.expected.before,
        r.expected.after,
    ] {
        charge(text)?;
    }
    if c.owner.trim().is_empty()
        || c.probe.trim().is_empty()
        || c.pin.len() != 64
        || !c
            .pin
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        || c.question_start < c.fact.encode_utf16().count()
        || c.question_start > MAX_BYTES
    {
        return Err(Failure::Context);
    }
    for site in r.copies {
        charge(site.signal)?;
    }
    inventory(r)?;
    frame(r)?;
    if r.predictions.is_empty() || r.predictions.len() != r.support.len() {
        return Err(Roster);
    }
    for (i, (p, w)) in r.predictions.iter().zip(r.support).enumerate() {
        charge(p.id)?;
        charge(p.signal)?;
        charge(w.id)?;
        if p.id.trim().is_empty() || p.id != w.id || r.predictions[..i].iter().any(|v| v.id == p.id)
        {
            return Err(Roster);
        }
        if w.sites.len() > WIDTH {
            return Err(Limit);
        }
        if w.sites.is_empty() || w.sites.windows(2).any(|s| s[0].end > s[1].start) {
            return Err(Failure::Support(i));
        }
        for site in w.sites {
            let j = r
                .copies
                .binary_search_by_key(&site.start, |item| item.address.start)
                .map_err(|_| Failure::Support(i))?;
            if r.copies[j].address != *site || r.copies[j].signal != p.signal {
                return Err(Failure::Support(i));
            }
        }
    }
    Ok(Frozen(r))
}

impl Frozen<'_> {
    /// Bit positions in candidates and survivors belong to separate lists.
    pub fn classify(
        &self,
        approval: Approval<'_>,
        evidence: Evidence<'_>,
    ) -> Result<Outcome, Failure> {
        let fixed = self.0;
        if fixed.context != approval.context {
            return Err(Failure::Context);
        }
        match suffix::check(approval, evidence).map_err(Source)? {
            suffix::Outcome::Projected => {}
            other => return Err(NoProjection(other)),
        }
        let exact = approval.frame.ok_or(Failure::Frame)?;
        if fixed.expected.before != exact.before || fixed.expected.after != exact.after {
            return Err(Failure::Frame);
        }
        let observed = approval.signal.ok_or(Failure::Frame)?;
        let mut candidates = 0;
        for (i, site) in fixed.copies.iter().enumerate() {
            if site.signal == observed {
                candidates |= 1u128 << i;
            }
        }
        if candidates == 0 {
            return Ok(Outcome::NoCopy);
        }
        let mut survivors = 0;
        for (i, p) in fixed.predictions.iter().enumerate() {
            if p.signal == observed {
                survivors |= 1u128 << i;
            }
        }
        Ok(Outcome::Measured {
            candidates,
            survivors,
        })
    }
}
