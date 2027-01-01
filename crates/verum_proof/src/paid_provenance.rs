//! Restricted provenance of single-word GST contact predictions on an offer.
//! The complete plan, including programs and their association with world IDs,
//! is approved externally before any evidence. No induction or policy replay.
use crate::{
    admission::MAX_BYTES,
    paid_domain::{self as domain, Registration, Support},
    paid_prior::Prediction,
    paid_readers::Candidate,
    paid_suffix::{Context, Frame, Span},
};
use serde::Deserialize;

pub mod alignment;
pub mod orientation;
pub mod renaming;

pub const PROFILE: &str = "verum-paid-contact-provenance/1";
const WIDTH: usize = 128;

pub mod variable_interval;

#[derive(Clone, Copy)]
pub struct Program<'a> {
    pub id: &'a str,
    /// GST family.cue, compact JSON of the question mark, literal and arity.
    pub cue: &'a str,
    /// Original GST contact rule. Fields are decoded directly, never via Value.
    pub rule_json: &'a str,
}

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub context: Context<'a>,
    pub prefix_end: usize,
    pub expected: Frame<'a>,
    pub copies: &'a [Candidate<'a>],
    pub predictions: &'a [Prediction<'a>],
    pub programs: &'a [Program<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Limit,
    Roster,
    Cue(usize),
    Uncovered(usize),
    Incomplete(usize),
    Source(usize),
    Domain(domain::Failure),
}
use Failure::*;

// Missing edge selects relative mode. Explicit null must not select that mode.
fn edge<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<i16>, D::Error> {
    i16::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Direct {
    pivot: usize,
    offset: i16,
    width: usize,
    #[serde(rename = "via")]
    _via: (),
    #[serde(default, deserialize_with = "edge")]
    edge: Option<i16>,
}

impl Direct {
    fn parse(json: &str) -> Result<Self, Failure> {
        Self::parse_for(json, 1)
    }

    fn parse_for(json: &str, arity: usize) -> Result<Self, Failure> {
        if !json.trim_start().starts_with('{') {
            return Err(Unsupported);
        }
        let d: Self = serde_json::from_str(json).map_err(|_| Unsupported)?;
        if d.pivot >= arity || d.width != 1 || (d.edge.is_some() && d.offset != 0) {
            return Err(Unsupported);
        }
        Ok(d)
    }

    // Exactly one token, on the specified side of the same physical anchor.
    fn locate(&self, anchor: usize, n: usize) -> Option<usize> {
        match self.edge {
            None => anchor
                .checked_add_signed(isize::from(self.offset))
                .filter(|&i| i < n),
            Some(e) if e < 0 => n.checked_add_signed(isize::from(e)).filter(|&i| i > anchor),
            Some(e) => Some(e as usize).filter(|&i| i < anchor),
        }
    }
}

#[derive(Clone, Copy)]
struct Word<'a> {
    row: usize,
    text: &'a str,
    site: Span,
}

// Called only after paid_domain has established the complete ASCII grammar,
// prefix boundary, candidate inventory and the 128-word bound. Reconstruct
// token positions including question words, which are absent from copies.
fn words(text: &str) -> Box<[Word<'_>]> {
    let mut i = 0;
    let mut row = 0;
    std::iter::from_fn(|| {
        while let Some(&byte) = text.as_bytes().get(i) {
            if !byte.is_ascii_alphabetic() {
                row += usize::from(matches!(byte, b'.' | b'!' | b';' | b'?'));
                i += 1;
                continue;
            }
            let start = i;
            i += text.as_bytes()[start..]
                .iter()
                .take_while(|b| b.is_ascii_alphabetic())
                .count();
            return Some(Word {
                row,
                text: &text[start..i],
                site: Span { start, end: i },
            });
        }
        None
    })
    .collect()
}

fn replay(
    index: usize,
    rule: Direct,
    pivot: &str,
    facts: &[Word<'_>],
    query: &[Word<'_>],
    sites: &[Span],
) -> Result<(), Failure> {
    // At most one result per fact token. Edge rules can hit the same
    // physical source through several anchors in one row.
    let mut reached = [Span { start: 0, end: 0 }; WIDTH];
    let mut seen = 0;
    for row in facts.chunk_by(|a, b| a.row == b.row) {
        for (anchor, term) in row.iter().enumerate() {
            if !term.text.eq_ignore_ascii_case(pivot) {
                continue;
            }
            let i = rule.locate(anchor, row.len()).ok_or(Uncovered(index))?;
            let hit = row[i];
            if query.iter().any(|w| w.text.eq_ignore_ascii_case(hit.text)) {
                return Err(Uncovered(index));
            }
            // Direct offsets enumerate increasing positions. A fixed edge
            // is constant in a row. Verify every anchor before coalescing.
            if seen == 0 || reached[seen - 1] != hit.site {
                *reached.get_mut(seen).ok_or(Limit)? = hit.site;
                seen += 1;
            }
        }
    }
    if seen == 0 {
        return Err(Uncovered(index));
    }
    let expected = &reached[..seen];
    if sites.len() < seen && sites.iter().all(|site| expected.contains(site)) {
        return Err(Incomplete(index));
    }
    if expected != sites {
        return Err(Source(index));
    }
    Ok(())
}

/// Verify every submitted origin, in world and physical order. Only a
/// successful check returns a handle for the independent suffix classifier.
pub fn verify<'a>(
    plan: Plan<'a>,
    support: &'a [Support<'a>],
) -> Result<domain::Frozen<'a>, Failure> {
    if plan.programs.len() > WIDTH {
        return Err(Limit);
    }
    if plan.programs.len() != plan.predictions.len() {
        return Err(Roster);
    }
    let frozen = domain::freeze(Registration {
        context: plan.context,
        prefix_end: plan.prefix_end,
        expected: plan.expected,
        copies: plan.copies,
        predictions: plan.predictions,
        support,
    })
    .map_err(|e| match e {
        domain::Failure::Limit => Limit,
        domain::Failure::Unsupported => Unsupported,
        other => Domain(other),
    })?;
    let facts = words(&plan.context.fact[..plan.prefix_end]);
    let query = words(plan.context.question);
    if facts
        .iter()
        .chain(query.iter())
        .any(|w| w.text.len() > 1024)
    {
        return Err(Limit);
    }
    // eventProjection reindexes contacts by query occurrence. In this
    // restricted class exactly one query position occurs in the prefix.
    // A repeated query pivot or a second contact requires another profile.
    let mut contacts = query
        .iter()
        .filter(|w| facts.iter().any(|f| f.text.eq_ignore_ascii_case(w.text)));
    let pivot = contacts.next().ok_or(Unsupported)?.text;
    if contacts.next().is_some() {
        return Err(Unsupported);
    }
    let mut left = MAX_BYTES;
    for (i, program) in plan.programs.iter().enumerate() {
        for text in [program.id, program.rule_json, program.cue] {
            left = left.checked_sub(text.len()).ok_or(Limit)?;
        }
        if program.id != plan.predictions[i].id {
            return Err(Roster);
        }
        let rule = Direct::parse(program.rule_json)?;
        let literal = program
            .cue
            .strip_prefix("[\"?\",\"")
            .and_then(|s| s.strip_suffix("\",1]"))
            .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase()))
            .ok_or(Cue(i))?;
        if pivot.eq_ignore_ascii_case(literal)
            || !query.iter().any(|w| w.text.eq_ignore_ascii_case(literal))
        {
            return Err(Cue(i));
        }
        replay(i, rule, pivot, &facts, &query, support[i].sites)?;
    }
    Ok(frozen)
}
