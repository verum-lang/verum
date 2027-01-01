//! Replay of externally chosen direct programs on an aligned ASCII question.
//! Every window is a separate byte string. The lessons end in one-word
//! answers. The final scene ends at the question. No search, uniqueness,
//! optimality, external authentication or paid execution is established.
use super::{Direct, MAX_BYTES, Program, Span, WIDTH, domain, words};

pub const PROFILE: &str = "verum-direct-ascii-alignment/1";
pub const STRICT_PROFILE: &str = "verum-direct-ascii-strict-alignment/1";
const MAX_BASES: usize = 4096;

#[derive(Clone, Copy)]
pub struct Window<'a> {
    pub text: &'a str,
    /// All zero-based question positions occurring in at least one fact.
    pub mask: &'a [usize],
}

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub lessons: &'a [Window<'a>],
    pub scene: Window<'a>,
    /// Strictly increasing nonempty subsequence of *each* full mask.
    pub slots: &'a [usize],
    pub programs: &'a [Program<'a>],
}

/// Absolute half-open byte intervals within window `window`. Row spans
/// start at the first letter and include the single closing punctuation.
/// These meanings of event and mention are specific to this profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Basis<'a> {
    pub window: usize,
    pub program: &'a str,
    pub slot: usize,
    pub query: Span,    // Complete question row.
    pub anchor: Span,   // Question word at slots[rule.pivot].
    pub event: Span,    // Complete fact row.
    pub mention: Span,  // Occurrence of the anchor inside that fact.
    pub source: Span,   // Word reached by the rule in the same fact.
    pub value: &'a str, // Lowercase ASCII copy of source.
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    /// Window order, then physical mention order, then program order.
    pub bases: &'a [Basis<'a>],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Limit,
    Approval,
    Roster,
    Slots,
    NoSmallLesson,
    NoReduction,
    Mask(usize),
    Uncovered { window: usize, program: usize },
    Lesson { window: usize, program: usize },
    Missing(usize),
    Mismatch(usize),
    Extra(usize),
}
use Failure::*;

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub bases: usize,
    pub scene_bases: usize,
}

fn number(h: &mut blake3::Hasher, n: usize) {
    h.update(&(n as u64).to_le_bytes());
}

fn bytes(h: &mut blake3::Hasher, text: &str, budget: &mut usize) -> Result<(), Failure> {
    *budget = budget.checked_sub(text.len()).ok_or(Limit)?;
    if !text.is_ascii() {
        return Err(Unsupported);
    }
    number(h, text.len());
    h.update(text.as_bytes());
    Ok(())
}

fn positions(h: &mut blake3::Hasher, mask: &[usize]) -> Result<(), Failure> {
    if mask.len() > WIDTH {
        return Err(Limit);
    }
    number(h, mask.len());
    for &i in mask {
        number(h, i);
    }
    Ok(())
}

impl Plan<'_> {
    /// Domain separation prevents using a plain projection as a strict one.
    pub fn strict_pin(self) -> Result<[u8; 32], Failure> {
        Ok(blake3::derive_key(STRICT_PROFILE, &self.pin()?))
    }

    /// For an independent registrar. Pinning bytes does not establish
    /// applicability. A receiver must obtain its pin outside the evidence.
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        if self.lessons.len() > WIDTH || self.programs.len() > WIDTH {
            return Err(Limit);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        let mut budget = MAX_BYTES;
        number(&mut h, self.lessons.len());
        for w in self.lessons.iter().chain([&self.scene]) {
            bytes(&mut h, w.text, &mut budget)?;
            positions(&mut h, w.mask)?;
        }
        positions(&mut h, self.slots)?;
        number(&mut h, self.programs.len());
        for p in self.programs {
            for text in [p.id, p.cue, p.rule_json] {
                bytes(&mut h, text, &mut budget)?;
            }
        }
        Ok(h.finalize().into())
    }
}

struct Rule<'a> {
    id: &'a str,
    literal: &'a str,
    slot: usize,
    direct: Direct,
}

fn rules<'a>(plan: Plan<'a>) -> Result<Box<[Rule<'a>]>, Failure> {
    if plan.lessons.is_empty() || plan.programs.is_empty() {
        return Err(Roster);
    }
    if plan.slots.is_empty() || plan.slots.windows(2).any(|p| p[0] >= p[1]) {
        return Err(Slots);
    }
    // Establish one ordered projection for every window before selecting
    // a rule. The full masks themselves are checked against the raw words.
    for w in plan.lessons.iter().chain([&plan.scene]) {
        let mut remaining = w.mask.iter();
        if !plan.slots.iter().all(|slot| remaining.any(|i| i == slot)) {
            return Err(Slots);
        }
    }
    plan.programs
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if p.id.len() > 1024 || p.cue.len() > 2048 {
                return Err(Limit);
            }
            if p.id.trim().is_empty() || plan.programs[..i].iter().any(|old| old.id == p.id) {
                return Err(Roster);
            }
            let (literal, n) = p
                .cue
                .strip_prefix("[\"?\",\"")
                .and_then(|s| s.strip_suffix(']'))
                .and_then(|s| s.split_once("\","))
                .ok_or(Unsupported)?;
            if literal.is_empty()
                || !literal.bytes().all(|b| b.is_ascii_lowercase())
                || !n.bytes().all(|b| b.is_ascii_digit())
                || n.starts_with('0')
                || n.parse::<usize>().ok() != Some(plan.slots.len())
            {
                return Err(Unsupported);
            }
            let direct =
                Direct::parse_for(p.rule_json, plan.slots.len()).map_err(|_| Unsupported)?;
            Ok(Rule {
                id: p.id,
                literal,
                slot: plan.slots[direct.pivot],
                direct,
            })
        })
        .collect()
}

// As in paid_domain, require the entire string to parse. A question or
// answer can never supply a fact-side mention, even if it repeats a word.
fn layout(text: &str, lesson: bool) -> Result<([Span; WIDTH], usize), Failure> {
    let mut rows = [Span { start: 0, end: 0 }; WIDTH];
    let mut count = 0;
    let mut query = None;
    domain::rows(text, |start, end, mark| {
        if mark == b'?' && query.replace(count).is_some() {
            return Err(domain::Failure::Unsupported);
        }
        *rows.get_mut(count).ok_or(domain::Failure::Limit)? = Span {
            start,
            end: end + 1,
        };
        count += 1;
        Ok(())
    })
    .map_err(|e| {
        if e == domain::Failure::Limit {
            Limit
        } else {
            Unsupported
        }
    })?;
    let index = query.ok_or(Unsupported)?;
    if index == 0 || count != index + 1 + usize::from(lesson) {
        return Err(Unsupported);
    }
    Ok((rows, index))
}

/// Check applicability independently of any supplied bases. No evidence
/// receipt is returned by this operation.
pub fn freeze_strict(plan: Plan<'_>, approved: [u8; 32]) -> Result<(), Failure> {
    walk(plan, approved, None, true).map(|_| ())
}

/// An observed lesson must supply the exact small mask. A different lesson
/// must lose at least one contact. The test scene cannot satisfy either role.
pub fn verify_strict(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Evidence<'_>,
) -> Result<Checked, Failure> {
    walk(plan, approved, Some(evidence), true)
}

/// Validate the complete projection. A mismatch, open path or exhausted
/// budget never yields a partial set of authorized candidates.
pub fn verify(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Evidence<'_>,
) -> Result<Checked, Failure> {
    walk(plan, approved, Some(evidence), false)
}

fn walk(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Option<Evidence<'_>>,
    strict: bool,
) -> Result<Checked, Failure> {
    let expected = if strict {
        plan.strict_pin()?
    } else {
        plan.pin()?
    };
    if expected != approved || evidence.is_some_and(|e| e.pin != approved) {
        return Err(Approval);
    }
    if evidence.is_some_and(|e| e.bases.len() > MAX_BASES) {
        return Err(Limit);
    }
    let rules = rules(plan)?;
    let mut expected_question = None;
    let mut total = 0;
    let mut scene_bases = 0;
    let mut mismatch = None;
    for (window, w) in plan.lessons.iter().chain([&plan.scene]).enumerate() {
        let lesson = window < plan.lessons.len();
        let (rows, q) = layout(w.text, lesson)?;
        let query = rows[q];
        let question = &w.text[query.start..query.end];
        if expected_question
            .replace(question)
            .is_some_and(|old| old != question)
        {
            return Err(Unsupported);
        }
        let tokens = words(w.text);
        if tokens.iter().any(|t| t.text.len() > 1024) {
            return Err(Limit);
        }
        let (facts, suffix) = tokens.split_at(tokens.partition_point(|t| t.row < q));
        let (asked, answer) = suffix.split_at(suffix.partition_point(|t| t.row == q));
        if answer.len() != usize::from(lesson) {
            return Err(Unsupported);
        }
        let contacts = asked.iter().enumerate().filter_map(|(i, word)| {
            facts
                .iter()
                .any(|f| f.text.eq_ignore_ascii_case(word.text))
                .then_some(i)
        });
        if !contacts.eq(w.mask.iter().copied()) {
            return Err(Mask(window));
        }
        for rule in rules.iter() {
            if !asked
                .iter()
                .any(|t| t.text.eq_ignore_ascii_case(rule.literal))
                || asked[rule.slot].text.eq_ignore_ascii_case(rule.literal)
            {
                return Err(Unsupported);
            }
        }
        // Sorted slots and full mask equality establish range and existence
        // of every anchor. Keep all hits, even when they share a copy site.
        for row in facts.chunk_by(|a, b| a.row == b.row) {
            for (position, word) in row.iter().enumerate() {
                for (program, rule) in rules.iter().enumerate() {
                    let anchor = asked[rule.slot];
                    if !word.text.eq_ignore_ascii_case(anchor.text) {
                        continue;
                    }
                    let index = rule
                        .direct
                        .locate(position, row.len())
                        .ok_or(Uncovered { window, program })?;
                    let copy = row[index];
                    if asked.iter().any(|t| t.text.eq_ignore_ascii_case(copy.text)) {
                        return Err(Uncovered { window, program });
                    }
                    if answer
                        .first()
                        .is_some_and(|a| !a.text.eq_ignore_ascii_case(copy.text))
                    {
                        return Err(Lesson { window, program });
                    }
                    if total == MAX_BASES {
                        return Err(Limit);
                    }
                    if let Some(evidence) = evidence
                        && mismatch.is_none()
                    {
                        mismatch = match evidence.bases.get(total) {
                            None => Some(Missing(total)),
                            Some(path) => {
                                let expected = Basis {
                                    window,
                                    program: rule.id,
                                    slot: rule.slot,
                                    query,
                                    anchor: anchor.site,
                                    event: rows[word.row],
                                    mention: word.site,
                                    source: copy.site,
                                    value: &copy.text.to_ascii_lowercase(),
                                };
                                (*path != expected).then_some(Mismatch(total))
                            }
                        };
                    }
                    total += 1;
                    scene_bases += usize::from(!lesson);
                }
            }
        }
    }
    // All masks have now been independently reconstructed and the declared
    // slots are a subsequence of each. Length alone suffices for strictness.
    if strict {
        if !plan.lessons.iter().any(|w| w.mask == plan.slots) {
            return Err(NoSmallLesson);
        }
        if !plan.lessons.iter().any(|w| w.mask.len() > plan.slots.len()) {
            return Err(NoReduction);
        }
    }
    if let Some(error) = mismatch {
        return Err(error);
    }
    if evidence.is_some_and(|e| e.bases.len() != total) {
        return Err(Extra(total));
    }
    Ok(Checked {
        pin: approved,
        bases: total,
        scene_bases,
    })
}
