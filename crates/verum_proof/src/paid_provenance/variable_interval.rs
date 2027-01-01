//! Closed direct ASCII interval programs. The two lessons include measured
//! whole answers. The held-out facts and question have NO reply field.
//! Checks the external roster only, not discovery, policy or delivery.
use super::{MAX_BYTES, Span, WIDTH, Word, domain, words};
use serde::Deserialize;

pub const PROFILE: &str = "verum-direct-ascii-variable-interval/1";
const MAX_PATHS: usize = 4096;

#[derive(Clone, Copy)]
pub struct Lesson<'a> {
    pub owner: &'a str,
    pub text: &'a str,
}

#[derive(Clone, Copy)]
pub struct Program<'a> {
    pub id: &'a str,
    pub rule_json: &'a str,
}

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub lessons: [Lesson<'a>; 2],
    pub owner: &'a str,
    pub facts: &'a str,
    pub question: &'a str,
    pub programs: &'a [Program<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opposite {
    Edge { at: usize },
    Contact { query: Span, anchor: Span },
    Literal { anchor: Span },
}

/// Half-open byte ranges, excluding punctuation. Lesson ranges address
/// the original lesson. For window 2, query ranges address the question
/// and every other range and edge addresses the facts.
#[derive(Clone, Copy)]
pub struct Path<'a> {
    pub window: usize,
    pub program: &'a str,
    pub query: Span,
    pub anchor: Span,
    pub event: Span,
    pub context: Span,
    pub opposite: Opposite,
    pub mention: Span,
    pub source: Span,
    pub value: &'a [&'a str],
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    /// Window, then program, then physical row order.
    pub paths: &'a [Path<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Agreement {
    SingleAddress,
    CompetingAddresses,
    ConflictingText,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub paths: usize,
    pub scene_paths: usize,
    /// Over the supplied roster only. No answer is issued.
    pub agreement: Agreement,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Approval,
    Limit,
    Unsupported,
    Roster,
    NoContrast,
    AmbiguousLesson(usize),
    LessonMismatch { window: usize, program: usize },
    Uncovered { window: usize, program: usize },
    Missing(usize),
    Extra(usize),
    Position(usize),
    OppositeMismatch(usize),
    CopyMismatch(usize),
}
use Failure::*;

impl Plan<'_> {
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        if self.programs.len() > WIDTH {
            return Err(Limit);
        }
        let mut budget = MAX_BYTES;
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        h.update(&(self.programs.len() as u64).to_le_bytes());
        for text in self
            .lessons
            .into_iter()
            .flat_map(|l| [l.owner, l.text])
            .chain([self.owner, self.facts, self.question])
            .chain(self.programs.iter().flat_map(|p| [p.id, p.rule_json]))
        {
            budget = budget.checked_sub(text.len()).ok_or(Limit)?;
            if !text.is_ascii() {
                return Err(Unsupported);
            }
            h.update(&(text.len() as u64).to_le_bytes());
            h.update(text.as_bytes());
        }
        Ok(h.finalize().into())
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Side {
    Left,
    Right,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Operand {
    Edge { inset: usize },
    Contact { slot: usize, inset: usize },
    Literal { word: Box<str> },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Bounds {
    side: Side,
    inset: usize,
    opposite: Operand,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    pivot: usize,
    #[serde(rename = "via")]
    _via: (),
    interval: Bounds,
}

impl Rule {
    fn parse(raw: &str) -> Result<Self, Failure> {
        if raw.len() > 8192 {
            return Err(Limit);
        }
        // In particular reject the positional encoding of a struct.
        if !raw.trim_start().starts_with('{') || raw.contains('[') {
            return Err(Unsupported);
        }
        let rule: Self = serde_json::from_str(raw).map_err(|_| Unsupported)?;
        let valid = match &rule.interval.opposite {
            Operand::Edge { inset } => *inset < WIDTH,
            // Only the canonical contact pair generated from the left pivot.
            Operand::Contact { slot, inset } => {
                matches!(rule.interval.side, Side::Left)
                    && *slot < WIDTH
                    && *slot != rule.pivot
                    && *inset < WIDTH
            }
            Operand::Literal { word } => {
                !word.is_empty()
                    && word.len() <= 1024
                    && word.bytes().all(|b| b.is_ascii_lowercase())
            }
        };
        if !valid || rule.pivot >= WIDTH || rule.interval.inset >= WIDTH {
            return Err(Unsupported);
        }
        Ok(rule)
    }
}

fn tokens(text: &str, mut visit: impl FnMut(usize, usize, u8)) -> Result<Box<[Word<'_>]>, Failure> {
    domain::rows(text, |start, end, mark| {
        visit(start, end, mark);
        Ok(())
    })
    .map_err(|err| {
        if err == domain::Failure::Limit {
            Limit
        } else {
            Unsupported
        }
    })?;
    let words = words(text);
    if words.iter().any(|t| t.text.len() > 1024) {
        return Err(Limit);
    }
    Ok(words)
}

fn same(a: &[Word<'_>], b: &[Word<'_>]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|(x, y)| x.text.eq_ignore_ascii_case(y.text))
}

fn span(row: &[Word<'_>]) -> Span {
    Span {
        start: row[0].site.start,
        end: row[row.len() - 1].site.end,
    }
}

fn single(row: &[Word<'_>], word: &str) -> Option<usize> {
    let mut hits = row
        .iter()
        .enumerate()
        .filter(|(_, w)| w.text.eq_ignore_ascii_case(word));
    let (index, _) = hits.next()?;
    hits.next().is_none().then_some(index)
}

struct Window<'a> {
    facts: Box<[Word<'a>]>,
    question: Box<[Word<'a>]>,
    reply: Box<[Word<'a>]>,
    sites: [bool; WIDTH],
    forbidden: [bool; WIDTH],
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Fixed,
    ReflectedPair,
}

impl<'a> Window<'a> {
    fn read(plan: Plan<'a>, index: usize) -> Result<Self, Failure> {
        let (facts, question, reply) = if let Some(lesson) = plan.lessons.get(index) {
            let mut q = None;
            let mut rows = 0;
            let mut valid = true;
            let all = tokens(lesson.text, |a, b, mark| {
                if mark == b'?' {
                    valid &= q.replace(rows).is_none()
                        && &lesson.text[a..=b] == plan.question.trim_ascii();
                }
                rows += 1;
            })?;
            let q = q.ok_or(Unsupported)?;
            if !valid || q == 0 || q + 2 != rows {
                return Err(Unsupported);
            }
            let i = all.partition_point(|w| w.row < q);
            let j = all.partition_point(|w| w.row <= q);
            (
                Box::from(&all[..i]),
                Box::from(&all[i..j]),
                Box::from(&all[j..]),
            )
        } else {
            let mut valid = true;
            let facts = tokens(plan.facts, |_, _, mark| valid &= mark != b'?')?;
            let question = tokens(plan.question, |_, _, mark| valid &= mark == b'?')?;
            if !valid || question.iter().any(|w| w.row != 0) {
                return Err(Unsupported);
            }
            if facts.len() + question.len() > WIDTH {
                return Err(Limit);
            }
            (facts, question, Box::<[Word<'a>]>::default())
        };
        // Describe the full query once. Every question word present in the
        // facts must occur with its full multiplicity in the SAME row.
        let mut sites = [true; WIDTH];
        let mut forbidden = [false; WIDTH];
        for w in question.iter() {
            let matches = |x: &Word<'_>| x.text.eq_ignore_ascii_case(w.text);
            let demand = question.iter().filter(|t| matches(t)).count();
            let mut counts = [0; WIDTH];
            for (i, token) in facts.iter().enumerate().filter(|(_, t)| matches(t)) {
                counts[token.row] += 1;
                forbidden[i] = true;
            }
            if counts.iter().any(|&n| n > 0) {
                for (eligible, n) in sites.iter_mut().zip(counts) {
                    *eligible &= n >= demand;
                }
            }
        }
        let window = Self {
            facts,
            question,
            reply,
            sites,
            forbidden,
        };
        if index < 2 {
            let mut rows = window
                .facts
                .chunk_by(|a, b| a.row == b.row)
                .filter(|r| sites[r[0].row]);
            let row = rows.next().ok_or(AmbiguousLesson(index))?;
            if rows.next().is_some()
                || window.reply.is_empty()
                || row
                    .windows(window.reply.len())
                    .filter(|x| same(x, &window.reply))
                    .count()
                    != 1
            {
                return Err(AmbiguousLesson(index));
            }
        }
        Ok(window)
    }

    fn resolve(
        &self,
        row: &[Word<'_>],
        rule: &Rule,
        mode: Mode,
    ) -> Option<(usize, Opposite, usize, usize)> {
        let at = single(row, self.question.get(rule.pivot)?.text)?;
        let left = matches!(rule.interval.side, Side::Left);
        let near = if left {
            at + 1 + rule.interval.inset
        } else {
            at.checked_sub(rule.interval.inset)?
        };
        let (far, opposite) = match &rule.interval.opposite {
            Operand::Edge { inset } => {
                let edge = if left {
                    row.last()?.site.end
                } else {
                    row.first()?.site.start
                };
                (
                    if left {
                        row.len().checked_sub(*inset)?
                    } else {
                        *inset
                    },
                    Opposite::Edge { at: edge },
                )
            }
            Operand::Contact { slot, inset } => {
                let q = self.question.get(*slot)?;
                let i = single(row, q.text)?;
                let contact = Opposite::Contact {
                    query: q.site,
                    anchor: row[i].site,
                };
                // The caller cannot choose a direction. The two unique physical
                // words fix it, and each inset stays with its own contact.
                if mode == Mode::ReflectedPair && i < at {
                    let lo = i + 1 + *inset;
                    let hi = at.checked_sub(rule.interval.inset)?;
                    return (lo < hi).then_some((at, contact, lo, hi));
                }
                (i.checked_sub(*inset)?, contact)
            }
            Operand::Literal { word } => {
                if self
                    .question
                    .iter()
                    .any(|w| w.text.eq_ignore_ascii_case(word))
                {
                    return None;
                }
                let i = single(row, word)?;
                (
                    if left { i } else { i + 1 },
                    Opposite::Literal {
                        anchor: row[i].site,
                    },
                )
            }
        };
        let (lo, hi) = if left { (near, far) } else { (far, near) };
        (lo < hi && hi <= row.len()).then_some((at, opposite, lo, hi))
    }
}

fn walk(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Option<Evidence<'_>>,
    mode: Mode,
) -> Result<Checked, Failure> {
    if plan.pin()? != approved || evidence.is_some_and(|e| e.pin != approved) {
        return Err(Approval);
    }
    if evidence.is_some_and(|e| e.paths.len() > MAX_PATHS) {
        return Err(Limit);
    }
    let owners = [plan.lessons[0].owner, plan.lessons[1].owner, plan.owner];
    if plan.programs.is_empty()
        || owners.iter().any(|o| o.trim().is_empty() || o.len() > 1024)
        || owners[0] == owners[1]
    {
        return Err(Roster);
    }
    let rules = plan
        .programs
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if p.id.len() > 1024 {
                return Err(Limit);
            }
            if p.id.trim().is_empty() || plan.programs[..i].iter().any(|r| r.id == p.id) {
                return Err(Roster);
            }
            Rule::parse(p.rule_json)
        })
        .collect::<Result<Box<[_]>, _>>()?;
    if mode == Mode::ReflectedPair
        && (rules.len() != 1
            || owners[..2].contains(&owners[2])
            || !matches!(&rules[0].interval.opposite, Operand::Contact { .. }))
    {
        return Err(Unsupported);
    }
    let mut total = 0;
    let mut scene_paths = 0;
    let mut agreement = Agreement::SingleAddress;
    let mut first_width = 0;
    for window in 0..3 {
        let w = Window::read(plan, window)?;
        if mode == Mode::ReflectedPair && window < 2 && w.facts.iter().any(|word| word.row != 0) {
            return Err(Unsupported);
        }
        if window == 0 {
            first_width = w.reply.len();
        } else if window == 1 && w.reply.len() == first_width {
            return Err(NoContrast);
        }
        let mut first: Option<&[Word<'_>]> = None;
        for (program, rule) in rules.iter().enumerate() {
            let mut base = 0;
            let mut found = false;
            for row in w.facts.chunk_by(|a, b| a.row == b.row) {
                let offset = base;
                base += row.len();
                // Exactly two contacts in every fact row. No unregistered
                // rows, partial demand, extra question words or aliases.
                if mode == Mode::ReflectedPair
                    && (!w.sites[row[0].row]
                        || w.forbidden[offset..base].iter().filter(|&&hit| hit).count() != 2)
                {
                    return Err(Uncovered { window, program });
                }
                if !w.sites[row[0].row] {
                    continue;
                }
                found = true;
                let (at, opposite, lo, hi) = w
                    .resolve(row, rule, mode)
                    .ok_or(Uncovered { window, program })?;
                if w.forbidden[offset + lo..offset + hi].contains(&true) {
                    return Err(Uncovered { window, program });
                }
                let copy = &row[lo..hi];
                let source = span(copy);
                if window < 2 {
                    if !same(copy, &w.reply) {
                        return Err(LessonMismatch { window, program });
                    }
                } else {
                    scene_paths += 1;
                    if let Some(previous) = first {
                        if !same(previous, copy) {
                            agreement = Agreement::ConflictingText;
                        } else if span(previous) != source && agreement == Agreement::SingleAddress
                        {
                            agreement = Agreement::CompetingAddresses;
                        }
                    } else {
                        first = Some(copy);
                    }
                }
                if total == MAX_PATHS {
                    return Err(Limit);
                }
                if let Some(e) = evidence {
                    let path = e.paths.get(total).ok_or(Missing(total))?;
                    if path.window != window
                        || path.program != plan.programs[program].id
                        || path.query != w.question[rule.pivot].site
                        || path.anchor != row[at].site
                        || path.event != span(row)
                        || path.context != path.event
                    {
                        return Err(Position(total));
                    }
                    if path.opposite != opposite {
                        return Err(OppositeMismatch(total));
                    }
                    if path.source != source
                        || path.mention != source
                        || path.value.len() != copy.len()
                        || !path.value.iter().zip(copy).all(|(s, w)| {
                            s.len() == w.text.len()
                                && s.bytes().eq(w.text.bytes().map(|b| b.to_ascii_lowercase()))
                        })
                    {
                        return Err(CopyMismatch(total));
                    }
                }
                total += 1;
            }
            if !found {
                return Err(Uncovered { window, program });
            }
        }
    }
    if evidence.is_some_and(|e| e.paths.len() != total) {
        return Err(Extra(total));
    }
    Ok(Checked {
        pin: approved,
        paths: total,
        scene_paths,
        agreement,
    })
}

/// Check lessons, both endpoints on each full site and complete execution
/// before reading any paths. A freeze issues no consensus or reply.
pub fn freeze(plan: Plan<'_>, approved: [u8; 32]) -> Result<(), Failure> {
    walk(plan, approved, None, Mode::Fixed).map(|_| ())
}

/// Require the exact path sequence, including conflicting or repeated copies.
pub fn verify(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Evidence<'_>,
) -> Result<Checked, Failure> {
    walk(plan, approved, Some(evidence), Mode::Fixed)
}

/// Opt-in signed application of one fixed, direct two-contact program.
/// Absolute question slots and the two independent insets retain their
/// meaning in either physical order. No orientation is learned from replies.
pub mod reflected {
    use super::{Agreement, Mode, Opposite, Path, walk};

    pub const PROFILE: &str = "verum-ascii-reflected-variable-interval/1";

    #[derive(Clone, Copy)]
    pub struct Plan<'a> {
        pub closed: bool,
        pub interval: super::Plan<'a>,
    }

    #[derive(Clone, Copy)]
    pub struct Evidence<'a> {
        pub closed: bool,
        pub pin: [u8; 32],
        pub paths: &'a [Path<'a>],
        /// One sign per path, including both lessons.
        pub signs: &'a [i8],
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum Failure {
        Open,
        Approval,
        Interval(super::Failure),
        MissingSign(usize),
        ExtraSign(usize),
        Sign(usize),
    }
    use Failure::*;

    #[derive(Debug, PartialEq, Eq)]
    pub struct Checked {
        pub pin: [u8; 32],
        pub scene_paths: usize,
        pub reflected_scene_paths: usize,
        pub agreement: Agreement,
    }

    impl Plan<'_> {
        fn bind(self) -> Result<([u8; 32], [u8; 32]), Failure> {
            if !self.closed {
                return Err(Open);
            }
            let root = self.interval.pin().map_err(Interval)?;
            Ok((blake3::derive_key(PROFILE, &root), root))
        }

        /// Commits the original literal program and all windows, not a path.
        pub fn pin(self) -> Result<[u8; 32], Failure> {
            self.bind().map(|(pin, _)| pin)
        }
    }

    pub struct Frozen<'a> {
        plan: super::Plan<'a>,
        pin: [u8; 32],
        root: [u8; 32],
    }

    pub fn freeze<'a>(plan: Plan<'a>, approved: [u8; 32]) -> Result<Frozen<'a>, Failure> {
        let (pin, root) = plan.bind()?;
        if approved != pin {
            return Err(Approval);
        }
        walk(plan.interval, root, None, Mode::ReflectedPair).map_err(Interval)?;
        Ok(Frozen {
            plan: plan.interval,
            pin,
            root,
        })
    }

    impl Frozen<'_> {
        pub fn verify(self, e: Evidence<'_>) -> Result<Checked, Failure> {
            if e.pin != self.pin {
                return Err(Approval);
            }
            if !e.closed {
                return Err(Open);
            }
            let paths = super::Evidence {
                pin: self.root,
                paths: e.paths,
            };
            let checked =
                walk(self.plan, self.root, Some(paths), Mode::ReflectedPair).map_err(Interval)?;
            // Only now are both contact addresses independently checked
            // against the same row. Signs never influence interval selection.
            let mut reflected_scene_paths = 0;
            for (i, path) in e.paths.iter().enumerate() {
                let Opposite::Contact { anchor, .. } = path.opposite else {
                    return Err(Interval(super::Failure::OppositeMismatch(i)));
                };
                let negative = anchor.start < path.anchor.start;
                if *e.signs.get(i).ok_or(MissingSign(i))? != if negative { -1 } else { 1 } {
                    return Err(Sign(i));
                }
                reflected_scene_paths += usize::from(negative && path.window == 2);
            }
            if e.signs.len() != checked.paths {
                return Err(ExtraSign(checked.paths));
            }
            Ok(Checked {
                pin: self.pin,
                scene_paths: checked.scene_paths,
                reflected_scene_paths,
                agreement: checked.agreement,
            })
        }
    }
}
