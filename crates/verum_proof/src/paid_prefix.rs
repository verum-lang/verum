//! Structural prefix coverage only. No observations, predictions or charge.
//! Every row after the initial row is a registered physical window.
use crate::{admission::MAX_BYTES, paid_domain, paid_suffix::Span};

pub const PROFILE: &str = "verum-paid-ascii-first-stop/1";
const MAX_ROWS: usize = 128;

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub owner: &'a str,
    pub prefix: &'a str,
    /// Exclusive byte offset immediately after the published delimiter.
    pub boundary: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    /// Half-open span of words in the original prefix, excluding punctuation.
    pub query: Span,
    pub delimiter: usize,
    pub mark: u8,
    /// Absolute byte position of the earliest prior identical delimiter.
    pub first_stop: Option<usize>,
    /// Number of prior rows strictly before that stop, or all prior rows.
    pub available_rows: usize,
    /// First matching empty window, exact raw query and delimiter only.
    pub repeat_of: Option<Span>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Unsupported,
    Approval,
    Boundary,
    Open,
    Missing(usize),
    Extra(usize),
    Mismatch(usize),
    Owner,
    Prefix,
}
use Failure::*;

impl Plan<'_> {
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        if self.owner.len() > 1024 || self.prefix.len() > 4096 {
            return Err(Limit);
        }
        if self.owner.trim().is_empty() || !self.owner.is_ascii() || !self.prefix.is_ascii() {
            return Err(Unsupported);
        }
        if self.boundary != self.prefix.len()
            || !matches!(
                self.prefix.as_bytes().last().copied(),
                Some(b'.' | b'!' | b'?' | b';')
            )
        {
            return Err(Boundary);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        for text in [self.owner, self.prefix] {
            h.update(&(text.len() as u64).to_le_bytes());
            h.update(text.as_bytes());
        }
        h.update(&(self.boundary as u64).to_le_bytes());
        Ok(h.finalize().into())
    }
}

#[derive(Debug)]
pub struct Frozen<'a> {
    owner: &'a str,
    prefix: &'a str,
    count: usize,
    available: [u8; MAX_ROWS - 1],
}

impl Frozen<'_> {
    pub fn windows(&self) -> usize {
        self.count
    }

    /// Zero excludes every source copy, regardless of the future reply.
    /// A positive count is only a necessary condition for a copy. Out-of-
    /// scope indices remain unknown, including any later appended windows.
    pub fn source_rows(&self, index: usize) -> Option<usize> {
        self.available[..self.count]
            .get(index)
            .copied()
            .map(usize::from)
    }

    /// No assertion about the presence, completeness or meaning of the suffix.
    pub fn check_prefix(
        &self,
        owner: &str,
        document: &str,
        boundary: usize,
    ) -> Result<(), Failure> {
        if owner.len() > 1024 || document.len() > MAX_BYTES {
            return Err(Limit);
        }
        if owner != self.owner {
            return Err(Owner);
        }
        if boundary != self.prefix.len() || boundary > document.len() {
            return Err(Boundary);
        }
        if !document.starts_with(self.prefix) {
            return Err(Prefix);
        }
        Ok(())
    }
}

/// The caller independently commits the raw prefix before seeing any reply.
/// A complete claim must reconstruct all its windows, including idle repeats.
pub fn freeze<'a>(
    plan: Plan<'a>,
    approved: [u8; 32],
    closed: bool,
    windows: &[Window],
) -> Result<Frozen<'a>, Failure> {
    if plan.pin()? != approved {
        return Err(Approval);
    }
    if !closed {
        return Err(Open);
    }
    if windows.len() >= MAX_ROWS {
        return Err(Limit);
    }
    let mut rows = [(Span { start: 0, end: 0 }, 0, 0); MAX_ROWS];
    let mut count = 0;
    paid_domain::rows(plan.prefix, |start, delimiter, mark| {
        let end = plan.prefix[..delimiter].trim_ascii_end().len();
        *rows.get_mut(count).ok_or(paid_domain::Failure::Limit)? =
            (Span { start, end }, delimiter, mark);
        count += 1;
        Ok(())
    })
    .map_err(|e| {
        if e == paid_domain::Failure::Limit {
            Limit
        } else {
            Unsupported
        }
    })?;
    if count < 2 {
        return Err(Unsupported);
    }
    let mut available = [0; MAX_ROWS - 1];
    let mut first = [None; 128];
    first[usize::from(rows[0].2)] = Some(0);
    for i in 1..count {
        let (query, delimiter, mark) = rows[i];
        let stop = first[usize::from(mark)];
        first[usize::from(mark)].get_or_insert(i);
        let first_stop = stop.map(|k| rows[k].1);
        let available_rows = stop.unwrap_or(i);
        // Index zero is a fact, never a registered repeat. If the first
        // delimiter matches, every earlier window with this mark was empty.
        let repeat_of = if available_rows == 0 {
            rows[1..i].iter().find_map(|&(q, _, m)| {
                (m == mark && plan.prefix[q.start..q.end] == plan.prefix[query.start..query.end])
                    .then_some(q)
            })
        } else {
            None
        };
        available[i - 1] = u8::try_from(available_rows).map_err(|_| Limit)?;
        let expected = Window {
            query,
            delimiter,
            mark,
            first_stop,
            available_rows,
            repeat_of,
        };
        let claimed = windows.get(i - 1).ok_or(Missing(i - 1))?;
        if *claimed != expected {
            return Err(Mismatch(i - 1));
        }
    }
    if windows.len() != count - 1 {
        return Err(Extra(count - 1));
    }
    Ok(Frozen {
        owner: plan.owner,
        prefix: plan.prefix,
        count: count - 1,
        available,
    })
}
