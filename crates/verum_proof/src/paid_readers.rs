//! One ASCII fact row, one question and one already located reply word.
//! The reviewer supplies a complete candidate roster, an independent frame
//! policy and the signal menus of every live reader. No policy execution.
use crate::{admission::MAX_BYTES, paid_suffix as suffix};
use suffix::Span;

pub const PROFILE: &str = "verum-paid-readers/1";
const WIDTH: usize = u128::BITS as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Candidate<'a> {
    /// UTF-16 half-open address within the fact, which starts at source zero.
    pub address: Span,
    /// Exact singleton JSON array under the paid-suffix signal rule.
    pub signal: &'a str,
}

#[derive(Clone, Copy, Debug)]
pub struct Reader<'a> {
    pub id: &'a str,
    /// Strictly increasing canonical signals. An empty menu is known empty.
    pub allowed: Option<&'a [&'a str]>,
}

#[derive(Clone, Copy, Debug)]
pub enum Tail {
    Exact,
    OptionalAsciiSpace,
}

#[derive(Clone, Copy, Debug)]
pub struct Scope<'a> {
    /// Original unmodified source and raw frame approval.
    pub suffix: suffix::Approval<'a>,
    /// Fixed *before* observation, independent of the recorded frame.
    pub expected: suffix::Frame<'a>,
    pub tail: Tail,
    pub candidates: &'a [Candidate<'a>],
    /// Every live reader, in a fixed order, on the same physical reply site.
    pub readers: &'a [Reader<'a>],
}

#[derive(Clone, Copy, Debug)]
pub enum Goal<'a> {
    Closed(Scope<'a>),
    Open,
    Universal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Finding {
    NoCopy,
    FrameExcluded,
    ReaderExcluded(usize),
    Unique(Span),
    /// Bits refer to physical candidate ordinals, not to distinct strings.
    Ambiguous(u128),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Confirmed(Finding),
    /// Only the submitted exact finite classification was disproved.
    Refuted {
        actual: Finding,
    },
}

/// All failures leave the proposed classification unknown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Open,
    MissingMenu(usize),
    InvalidInventory,
    Unsupported,
    ResourceExhausted,
    Source(suffix::Failure),
    NoProjection(suffix::Outcome),
}
use Failure::*;

fn key(signal: &str) -> Result<&str, Failure> {
    signal
        .strip_prefix("[\"")
        .and_then(|x| x.strip_suffix("\"]"))
        .filter(|x| !x.is_empty() && x.bytes().all(|b| b.is_ascii_lowercase()))
        .ok_or(InvalidInventory)
}

// The restricted grammar makes byte and UTF-16 addresses identical in the
// fact. The full document and reply always go through the original checker.
fn line(text: &str, terminal: char) -> Result<&str, Failure> {
    let body = text
        .trim_ascii_end()
        .strip_suffix(terminal)
        .ok_or(Unsupported)?;
    if body.trim_ascii().is_empty()
        || !body
            .bytes()
            .all(|b| b.is_ascii_alphabetic() || b.is_ascii_whitespace())
    {
        return Err(Unsupported);
    }
    if body.split_ascii_whitespace().take(WIDTH + 1).count() > WIDTH {
        return Err(ResourceExhausted);
    }
    Ok(body)
}

fn inventory(scope: Scope<'_>, signal: &str) -> Result<u128, Failure> {
    let context = scope.suffix.context;
    let fact = line(context.fact, '.')?;
    let question = line(context.question, '?')?;
    let excluded: Box<[_]> = question.split_ascii_whitespace().collect();
    let mut cursor = fact.trim_ascii_start();
    let mut ordinal = 0usize;
    let mut hits = 0u128;
    while !cursor.is_empty() {
        let start = fact.len() - cursor.len();
        let width = cursor.bytes().take_while(u8::is_ascii_alphabetic).count();
        let word = &cursor[..width];
        cursor = cursor[width..].trim_ascii_start();
        if excluded.iter().any(|q| q.eq_ignore_ascii_case(word)) {
            continue;
        }
        let candidate = scope.candidates.get(ordinal).ok_or(InvalidInventory)?;
        if candidate.address
            != (Span {
                start,
                end: start + width,
            })
            || !word.eq_ignore_ascii_case(key(candidate.signal)?)
        {
            return Err(InvalidInventory);
        }
        if candidate.signal == signal {
            hits |= 1u128 << ordinal;
        }
        ordinal += 1;
    }
    if ordinal != scope.candidates.len() {
        return Err(InvalidInventory);
    }
    Ok(hits)
}

fn validate(scope: Scope<'_>, signal: &str) -> Result<Option<usize>, Failure> {
    if scope.candidates.len() > WIDTH || scope.readers.len() > WIDTH {
        return Err(ResourceExhausted);
    }
    if scope.readers.is_empty() {
        return Err(Open);
    }
    let mut remaining = MAX_BYTES;
    let mut debit = |s: &str| {
        remaining = remaining.checked_sub(s.len()).ok_or(ResourceExhausted)?;
        Ok::<(), Failure>(())
    };
    debit(scope.expected.before)?;
    debit(scope.expected.after)?;
    for candidate in scope.candidates {
        debit(candidate.signal)?;
    }
    let mut first_excluded = None;
    for (i, reader) in scope.readers.iter().enumerate() {
        debit(reader.id)?;
        if reader.id.trim().is_empty() || scope.readers[..i].iter().any(|r| r.id == reader.id) {
            return Err(InvalidInventory);
        }
        let menu = reader.allowed.ok_or(MissingMenu(i))?;
        if menu.len() > WIDTH {
            return Err(ResourceExhausted);
        }
        for &entry in menu {
            debit(entry)?;
            key(entry)?;
        }
        if menu.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(InvalidInventory);
        }
        if !menu.contains(&signal) {
            first_excluded.get_or_insert(i);
        }
    }
    Ok(first_excluded)
}

fn matches_policy(scope: Scope<'_>, recorded: suffix::Frame<'_>) -> Result<bool, Failure> {
    let expected = scope.expected;
    let delimiter = |b: u8| b.is_ascii_whitespace() || matches!(b, b'.' | b'!' | b';');
    if !matches!(expected.after, "." | "!" | ";")
        || expected
            .before
            .bytes()
            .any(|b| !delimiter(b) && !b.is_ascii_alphabetic())
        || expected
            .before
            .bytes()
            .next_back()
            .is_some_and(|b| !delimiter(b))
    {
        return Err(Unsupported);
    }
    if recorded.before != expected.before {
        return Ok(false);
    }
    let tail = recorded.after;
    Ok(tail == expected.after
        || (matches!(scope.tail, Tail::OptionalAsciiSpace)
            && tail.strip_suffix(' ') == Some(expected.after)))
}

/// A complete, externally selected finite scope is mandatory. The returned
/// finding cannot authorize payment, a decision or a change in GST history.
pub fn classify(goal: Goal<'_>, evidence: suffix::Evidence<'_>) -> Result<Finding, Failure> {
    let scope = match goal {
        Goal::Closed(s) => s,
        Goal::Open => return Err(Open),
        Goal::Universal => return Err(Unsupported),
    };
    match suffix::check(scope.suffix, evidence).map_err(Source)? {
        suffix::Outcome::Projected => {}
        other => return Err(NoProjection(other)),
    }
    let signal = scope.suffix.signal.ok_or(InvalidInventory)?;
    let recorded = scope.suffix.frame.ok_or(InvalidInventory)?;
    let denied = validate(scope, signal)?;
    let hits = inventory(scope, signal)?;
    if !matches_policy(scope, recorded)? {
        return Ok(Finding::FrameExcluded);
    }
    // An earlier copy site needs a real multi-site selector. Do not choose
    // the last occurrence just because it has an approved byte projection.
    let keys = scope
        .candidates
        .iter()
        .map(|c| key(c.signal))
        .collect::<Result<Box<[_]>, _>>()?;
    for (i, prior) in recorded
        .before
        .split(|c: char| !c.is_ascii_alphabetic())
        .filter(|s| !s.is_empty())
        .enumerate()
    {
        if i == WIDTH {
            return Err(ResourceExhausted);
        }
        if keys.iter().any(|k| prior.eq_ignore_ascii_case(k)) {
            return Err(Unsupported);
        }
    }
    Ok(match (hits.count_ones(), denied) {
        (0, _) => Finding::NoCopy,
        (_, Some(i)) => Finding::ReaderExcluded(i),
        (1, None) => Finding::Unique(scope.candidates[hits.trailing_zeros() as usize].address),
        _ => Finding::Ambiguous(hits),
    })
}

pub fn check(
    goal: Goal<'_>,
    evidence: suffix::Evidence<'_>,
    claim: Finding,
) -> Result<Verdict, Failure> {
    let actual = classify(goal, evidence)?;
    Ok(if actual == claim {
        Verdict::Confirmed(actual)
    } else {
        Verdict::Refuted { actual }
    })
}
