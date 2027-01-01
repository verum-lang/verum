//! Direct, signed ASCII intervals from two lessons and a held-out scene.
//! Lesson offsets refer to the whole lesson. Scene offsets are local to
//! either facts (event, anchor, source) or question (query). No reply input.
use super::{MAX_BYTES, Span, WIDTH, Word, domain, edge, words};
use serde::{Deserialize, Deserializer};

pub const PROFILE: &str = "verum-direct-ascii-orientation/1";
const MAX_PATHS: usize = 4096;

#[derive(Clone, Copy)]
pub struct Program<'a> {
    pub id: &'a str,
    pub rule_json: &'a str,
}

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub lessons: [&'a str; 2],
    pub facts: &'a str,
    pub question: &'a str,
    pub programs: &'a [Program<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reference {
    pub query: Span,
    pub anchor: Span,
}

#[derive(Clone, Copy)]
pub struct Path<'a> {
    pub window: usize,
    pub program: &'a str,
    pub query: Span,
    pub anchor: Span,
    pub event: Span,
    pub sign: i8,
    pub reference: Option<Reference>,
    pub mention: Span,
    pub source: Span,
    pub value: &'a [&'a str],
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    /// Window, then roster ordinal, then physical pivot occurrence.
    pub paths: &'a [Path<'a>],
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub paths: usize,
    pub scene_paths: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Approval,
    Limit,
    Unsupported,
    Roster,
    NoContrast(usize),
    AmbiguousLesson { window: usize, program: usize },
    Unoriented { window: usize, program: usize },
    Uncovered { window: usize, program: usize },
    Lesson { window: usize, program: usize },
    Missing(usize),
    Extra(usize),
    Position(usize),
    Sign(usize),
    SecondContact(usize),
    CopyMismatch(usize),
}
use Failure::*;

impl Plan<'_> {
    /// Raw byte strings, including rule spelling, are length framed before
    /// interpretation. The receiver supplies the approved pin independently.
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        if self.programs.len() > WIDTH {
            return Err(Limit);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        let mut budget = MAX_BYTES;
        h.update(&(self.programs.len() as u64).to_le_bytes());
        for s in self
            .lessons
            .into_iter()
            .chain([self.facts, self.question])
            .chain(self.programs.iter().flat_map(|p| [p.id, p.rule_json]))
        {
            budget = budget.checked_sub(s.len()).ok_or(Limit)?;
            if !s.is_ascii() {
                return Err(Unsupported);
            }
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        Ok(h.finalize().into())
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Axis {
    Contact(usize),
    Label(Box<str>),
}

fn slots<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Box<[usize]>>, D::Error> {
    Box::<[usize]>::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    pivot: usize,
    axis: Axis,
    width: usize,
    offset: i16,
    #[serde(rename = "via")]
    _via: (),
    #[serde(default, deserialize_with = "edge")]
    edge: Option<i16>,
    #[serde(default, deserialize_with = "slots")]
    slots: Option<Box<[usize]>>,
}

impl Rule {
    fn parse(json: &str) -> Result<Self, Failure> {
        if json.len() > 8192 {
            return Err(Limit);
        }
        if !json.trim_start().starts_with('{') {
            return Err(Unsupported);
        }
        let r: Self = serde_json::from_str(json).map_err(|_| Unsupported)?;
        if !(1..=WIDTH).contains(&r.width)
            || r.edge.is_some() && r.offset != 0
            || matches!(&r.axis, Axis::Label(s) if &**s != "boundary")
            || matches!(&r.axis, Axis::Contact(i) if *i == r.pivot)
            || r.slots.as_ref().is_some_and(|s| {
                s.is_empty() || s.len() > WIDTH || s.windows(2).any(|w| w[0] >= w[1])
            })
        {
            return Err(Unsupported);
        }
        Ok(r)
    }

    fn coordinate(&self, i: usize, n: usize) -> Result<usize, Failure> {
        let pos = match &self.slots {
            None => i,
            Some(slots) => *slots.get(i).ok_or(Unsupported)?,
        };
        (pos < n).then_some(pos).ok_or(Unsupported)
    }

    // Reflect the interval once. All indices are <= WIDTH, the raw
    // displacements are i16 and reflection is evaluated in i32.
    fn start(&self, at: usize, length: usize, sign: i8) -> Option<usize> {
        let (pivot, n, width) = (at as i32, length as i32, self.width as i32);
        let start = match self.edge {
            None => {
                let offset = i32::from(self.offset);
                pivot + if sign < 0 { 1 - width - offset } else { offset }
            }
            Some(edge) => {
                let e = i32::from(edge);
                let e = if sign < 0 { -e - width } else { e };
                if e < 0 {
                    (n + e > pivot).then_some(n + e)?
                } else {
                    (e + width <= pivot).then_some(e)?
                }
            }
        };
        (start >= 0 && start + width <= n).then_some(start as usize)
    }
}

fn rows(text: &str, mut visit: impl FnMut(Span, u8)) -> Result<Box<[Word<'_>]>, Failure> {
    domain::rows(text, |start, end, mark| {
        visit(
            Span {
                start,
                end: end + 1,
            },
            mark,
        );
        Ok(())
    })
    .map_err(|e| {
        if e == domain::Failure::Limit {
            Limit
        } else {
            Unsupported
        }
    })?;
    let tokens = words(text);
    if tokens.iter().any(|t| t.text.len() > 1024) {
        return Err(Limit);
    }
    Ok(tokens)
}

struct Window<'a> {
    facts: Box<[Word<'a>]>,
    asked: Box<[Word<'a>]>,
    answer: Box<[Word<'a>]>,
    // Only the question vocabulary is needed. WIDTH denotes a non-query word.
    query_key: [usize; WIDTH],
    fact_key: [usize; WIDTH],
    present: [bool; WIDTH],
}

impl<'a> Window<'a> {
    fn read(plan: Plan<'a>, index: usize) -> Result<Self, Failure> {
        let (facts, asked, answer) = if let Some(&text) = plan.lessons.get(index) {
            let mut count = 0;
            let mut questions = 0;
            let mut q = 0;
            let mut raw = "";
            let tokens = rows(text, |span, mark| {
                if mark == b'?' {
                    questions += 1;
                    q = count;
                    raw = &text[span.start..span.end];
                }
                count += 1;
            })?;
            if questions != 1 || q == 0 || count != q + 2 || raw != plan.question.trim_ascii() {
                return Err(Unsupported);
            }
            let i = tokens.partition_point(|w| w.row < q);
            let j = tokens.partition_point(|w| w.row <= q);
            (
                Box::from(&tokens[..i]),
                Box::from(&tokens[i..j]),
                Box::from(&tokens[j..]),
            )
        } else {
            let mut valid = true;
            let facts = rows(plan.facts, |_, mark| valid &= mark != b'?')?;
            let asked = rows(plan.question, |_, mark| valid &= mark == b'?')?;
            if !valid || asked.iter().any(|w| w.row != 0) {
                return Err(Unsupported);
            }
            if facts.len() + asked.len() > WIDTH {
                return Err(Limit);
            }
            (facts, asked, Box::<[Word<'a>]>::default())
        };
        let mut query_key = [WIDTH; WIDTH];
        let mut fact_key = [WIDTH; WIDTH];
        let mut present = [false; WIDTH];
        let key = |s: &str| asked.iter().position(|w| w.text.eq_ignore_ascii_case(s));
        for (i, w) in asked.iter().enumerate() {
            query_key[i] = key(w.text).ok_or(Unsupported)?;
        }
        for (i, w) in facts.iter().enumerate() {
            if let Some(k) = key(w.text) {
                fact_key[i] = k;
                present[k] = true;
            }
        }
        Ok(Self {
            facts,
            asked,
            answer,
            query_key,
            fact_key,
            present,
        })
    }

    // A projected question has its own demand. Never stitch one site's
    // contacts from multiple fact rows. Explicit slots must all be present.
    fn demand(&self, rule: &Rule) -> Result<[usize; WIDTH], Failure> {
        let mut required = [0; WIDTH];
        if let Some(slots) = &rule.slots {
            for &i in slots.iter() {
                if i >= self.asked.len() || !self.present[self.query_key[i]] {
                    return Err(Unsupported);
                }
                required[self.query_key[i]] += 1;
            }
        } else {
            for &k in &self.query_key[..self.asked.len()] {
                required[k] += usize::from(self.present[k]);
            }
        }
        Ok(required)
    }

    fn direction(
        &self,
        row: &[Word<'_>],
        keys: &[usize],
        pivot: usize,
        axis: Option<usize>,
    ) -> Option<(i8, Option<Reference>)> {
        let Some(slot) = axis else {
            return match (pivot, row.len()) {
                (0, 2..) => Some((1, None)),
                (p, n) if n >= 2 && p + 1 == n => Some((-1, None)),
                _ => None,
            };
        };
        let mut hits = keys
            .iter()
            .enumerate()
            .filter(|(_, k)| **k == self.query_key[slot]);
        let (i, _) = hits.next()?;
        if hits.next().is_some() || i == pivot {
            return None;
        }
        let reference = Reference {
            query: self.asked[slot].site,
            anchor: row[i].site,
        };
        Some((if i > pivot { 1 } else { -1 }, Some(reference)))
    }
}

fn interval(words: &[Word<'_>]) -> Span {
    Span {
        start: words[0].site.start,
        end: words[words.len() - 1].site.end,
    }
}

struct Audit<'a> {
    evidence: Option<Evidence<'a>>,
    mismatch: Option<Failure>,
    total: usize,
    scene: usize,
}

impl Audit<'_> {
    fn compare(
        &mut self,
        window: usize,
        id: &str,
        contact: Reference,
        event: Span,
        direction: (i8, Option<Reference>),
        copy: &[Word<'_>],
    ) -> Result<(), Failure> {
        let i = self.total;
        if i == MAX_PATHS {
            return Err(Limit);
        }
        self.total += 1;
        self.scene += usize::from(window == 2);
        if let Some(e) = self.evidence
            && self.mismatch.is_none()
        {
            let site = interval(copy);
            self.mismatch = match e.paths.get(i) {
                None => Some(Missing(i)),
                Some(p)
                    if p.window != window
                        || p.program != id
                        || p.query != contact.query
                        || p.anchor != contact.anchor
                        || p.event != event =>
                {
                    Some(Position(i))
                }
                Some(p) if p.sign != direction.0 => Some(Sign(i)),
                Some(p) if p.reference != direction.1 => Some(SecondContact(i)),
                Some(p)
                    if p.mention != site
                        || p.source != site
                        || p.value.len() != copy.len()
                        || !p.value.iter().zip(copy).all(|(s, w)| {
                            s.len() == w.text.len()
                                && s.bytes().eq(w.text.bytes().map(|b| b.to_ascii_lowercase()))
                        }) =>
                {
                    Some(CopyMismatch(i))
                }
                _ => None,
            };
        }
        Ok(())
    }

    fn apply(
        &mut self,
        w: &Window<'_>,
        window: usize,
        program: usize,
        id: &str,
        rule: &Rule,
    ) -> Result<i8, Failure> {
        let required = w.demand(rule)?;
        let pivot = rule.coordinate(rule.pivot, w.asked.len())?;
        let axis = match rule.axis {
            Axis::Contact(i) => Some(rule.coordinate(i, w.asked.len())?),
            Axis::Label(_) => None,
        };
        let mut start = 0;
        let mut sign = 0;
        for row in w.facts.chunk_by(|a, b| a.row == b.row) {
            let keys = &w.fact_key[start..start + row.len()];
            start += row.len();
            let mut counts = [0; WIDTH];
            for &k in keys {
                if k < WIDTH {
                    counts[k] += 1;
                }
            }
            if required.iter().zip(counts).any(|(&need, got)| need > got) {
                continue;
            }
            for (at, word) in row.iter().enumerate() {
                if keys[at] != w.query_key[pivot] {
                    continue;
                }
                if window < 2 && sign != 0 {
                    return Err(AmbiguousLesson { window, program });
                }
                let direction = w
                    .direction(row, keys, at, axis)
                    .ok_or(Unoriented { window, program })?;
                sign = direction.0;
                let pos = rule
                    .start(at, row.len(), sign)
                    .ok_or(Uncovered { window, program })?;
                let end = pos + rule.width;
                if keys[pos..end].iter().any(|&k| k != WIDTH) {
                    return Err(Uncovered { window, program });
                }
                let copy = &row[pos..end];
                if window < 2
                    && (copy.len() != w.answer.len()
                        || !copy
                            .iter()
                            .zip(w.answer.iter())
                            .all(|(a, b)| a.text.eq_ignore_ascii_case(b.text)))
                {
                    return Err(Lesson { window, program });
                }
                self.compare(
                    window,
                    id,
                    Reference {
                        query: w.asked[pivot].site,
                        anchor: word.site,
                    },
                    interval(row),
                    direction,
                    copy,
                )?;
            }
        }
        if sign == 0 {
            return Err(Uncovered { window, program });
        }
        Ok(sign)
    }
}

fn walk(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Option<Evidence<'_>>,
) -> Result<Checked, Failure> {
    if plan.pin()? != approved || evidence.is_some_and(|e| e.pin != approved) {
        return Err(Approval);
    }
    if plan.programs.is_empty() {
        return Err(Roster);
    }
    if evidence.is_some_and(|e| e.paths.len() > MAX_PATHS) {
        return Err(Limit);
    }
    let rules = plan
        .programs
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if p.id.len() > 1024 {
                return Err(Limit);
            }
            if p.id.trim().is_empty() || plan.programs[..i].iter().any(|other| other.id == p.id) {
                return Err(Roster);
            }
            Rule::parse(p.rule_json)
        })
        .collect::<Result<Box<[_]>, _>>()?;
    let mut audit = Audit {
        evidence,
        mismatch: None,
        total: 0,
        scene: 0,
    };
    let mut first = [0; WIDTH];
    for window in 0..3 {
        let w = Window::read(plan, window)?;
        for (program, rule) in rules.iter().enumerate() {
            let sign = audit.apply(&w, window, program, plan.programs[program].id, rule)?;
            if window == 0 {
                first[program] = sign;
            } else if window == 1 && sign == first[program] {
                return Err(NoContrast(program));
            }
        }
    }
    if let Some(reason) = audit.mismatch {
        return Err(reason);
    }
    if evidence.is_some_and(|e| e.paths.len() != audit.total) {
        return Err(Extra(audit.total));
    }
    Ok(Checked {
        pin: approved,
        paths: audit.total,
        scene_paths: audit.scene,
    })
}

/// Establish applicability without any predicted paths or held-out response.
pub fn freeze(plan: Plan<'_>, approved: [u8; 32]) -> Result<(), Failure> {
    walk(plan, approved, None).map(|_| ())
}

/// Require every occurrence on every full-demand site in approved order.
/// Does not establish policy choice, authentic delivery or uniqueness.
pub fn verify(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Evidence<'_>,
) -> Result<Checked, Failure> {
    walk(plan, approved, Some(evidence))
}
