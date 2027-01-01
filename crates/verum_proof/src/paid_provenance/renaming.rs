//! Pre-target registration of a two-lesson contact substitution. Direct
//! single-word ASCII programs, whole questions and one independent check.
//! Replay certifies the supplied roster only. It does not learn or search.
use super::{Direct, Span, WIDTH, Word, domain, words};

pub const PROFILE: &str = "verum-ascii-contact-renaming/1";
const MAX_RECORDS: usize = 4096;

#[derive(Clone, Copy)]
pub enum Atom<'a> {
    Literal(&'a str),
    /// Absolute position in the complete question.
    Variable(usize),
}

#[derive(Clone, Copy)]
pub struct Lesson<'a> {
    pub owner: &'a str,
    pub text: &'a str,
    pub mask: &'a [usize],
}

#[derive(Clone, Copy)]
pub struct Program<'a> {
    pub id: &'a str,
    pub rule_json: &'a str,
}

#[derive(Clone, Copy)]
pub struct Pair<'a> {
    pub lessons: [Lesson<'a>; 2],
    pub slots: &'a [usize],
    pub pattern: &'a [Atom<'a>],
    pub programs: &'a [Program<'a>],
}

#[derive(Clone, Copy)]
pub struct Scene<'a> {
    pub owner: &'a str,
    pub facts: &'a str,
    pub question: &'a str,
    pub mask: &'a [usize],
}

#[derive(Clone, Copy)]
pub struct Trial<'a> {
    pub target: Scene<'a>,
    pub control: Scene<'a>,
}

/// Window 0,1: lesson byte offsets. Window 2,3: query in question,
/// every other range in facts. All ranges exclude punctuation.
/// Every physical row, then every contact (question order, then fact
/// order), then every widened copy (program order, then occurrence).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Record<'a> {
    Row {
        window: usize,
        row: usize,
        event: Span,
    },
    Contact {
        slot: usize,
        query: Span,
        anchor: Span,
    },
    Copy {
        program: &'a str,
        slot: usize,
        query: Span,
        anchor: Span,
        source: Span,
        value: &'a str,
    },
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    pub closed: bool,
    pub records: &'a [Record<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Unsupported,
    Approval,
    Open,
    Roster,
    NoReduction,
    Pattern(usize),
    Equality(usize),
    Mask(usize),
    Split(usize),
    AmbiguousLesson(usize),
    LessonMismatch(usize),
    Uncovered {
        window: usize,
        program: usize,
    },
    Missing(usize),
    Extra(usize),
    Mismatch(usize),
    CompetingAddresses(usize),
    ConflictingText(usize),
    UnverifiedContact {
        window: usize,
        row: usize,
        omitted: Span,
        seeds: [Span; 2],
        query: Span,
        anchor: Span,
        source: Span,
    },
    ControlMismatch,
}
use Failure::*;

struct Pin(blake3::Hasher);
impl Pin {
    fn number(&mut self, x: usize) {
        self.0.update(&(x as u64).to_le_bytes());
    }
    fn text(&mut self, s: &str, cap: usize) -> Result<(), Failure> {
        if s.len() > cap {
            return Err(Limit);
        }
        if !s.is_ascii() {
            return Err(Unsupported);
        }
        self.number(s.len());
        self.0.update(s.as_bytes());
        Ok(())
    }
    fn positions(&mut self, items: &[usize]) -> Result<(), Failure> {
        if items.len() > WIDTH {
            return Err(Limit);
        }
        self.number(items.len());
        for &i in items {
            self.number(i);
        }
        Ok(())
    }
}

impl Pair<'_> {
    /// No target, control or later reply contributes to this commitment.
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        if self.programs.len() > WIDTH || self.pattern.len() > WIDTH {
            return Err(Limit);
        }
        let mut h = Pin(blake3::Hasher::new_derive_key(PROFILE));
        h.number(0);
        for l in self.lessons {
            h.text(l.owner, 1024)?;
            h.text(l.text, 4096)?;
            h.positions(l.mask)?;
        }
        h.positions(self.slots)?;
        h.number(self.pattern.len());
        for atom in self.pattern {
            match *atom {
                Atom::Literal(s) => {
                    h.number(0);
                    h.text(s, 1024)?;
                }
                Atom::Variable(i) => {
                    h.number(1);
                    h.number(i);
                }
            }
        }
        h.number(self.programs.len());
        for p in self.programs {
            h.text(p.id, 1024)?;
            h.text(p.rule_json, 1024)?;
        }
        Ok(h.0.finalize().into())
    }
}

impl Trial<'_> {
    pub fn pin(self, pair: [u8; 32]) -> Result<[u8; 32], Failure> {
        let mut h = Pin(blake3::Hasher::new_derive_key(PROFILE));
        h.number(1);
        h.0.update(&pair);
        for s in [self.target, self.control] {
            h.text(s.owner, 1024)?;
            h.text(s.facts, 4096)?;
            h.text(s.question, 4096)?;
            h.positions(s.mask)?;
        }
        Ok(h.0.finalize().into())
    }
}

struct Ledger<'a> {
    records: &'a [Record<'a>],
    index: usize,
    refusal: Option<Failure>,
}
impl<'a> Ledger<'a> {
    fn new(e: Evidence<'a>, pin: [u8; 32]) -> Result<Self, Failure> {
        if e.pin != pin {
            return Err(Approval);
        }
        if !e.closed {
            return Err(Open);
        }
        if e.records.len() > MAX_RECORDS {
            return Err(Limit);
        }
        Ok(Self {
            records: e.records,
            index: 0,
            refusal: None,
        })
    }
    fn next(&mut self, r: Record<'_>) -> Result<(), Failure> {
        if self.index == MAX_RECORDS {
            return Err(Limit);
        }
        let expected = self.records.get(self.index).ok_or(Missing(self.index))?;
        if *expected != r {
            return Err(Mismatch(self.index));
        }
        self.index += 1;
        Ok(())
    }
    fn end(&self) -> Result<(), Failure> {
        if self.index != self.records.len() {
            return Err(Extra(self.index));
        }
        if let Some(why) = self.refusal {
            return Err(why);
        }
        Ok(())
    }
}

struct Input<'a> {
    facts: Box<[Word<'a>]>,
    q: Box<[Word<'a>]>,
    answer: Option<&'a str>,
    mask: &'a [usize],
}

fn parse(text: &str, kind: u8) -> Result<(Box<[Word<'_>]>, usize), Failure> {
    let mut count = 0;
    let mut question = None;
    domain::rows(text, |_, _, mark| {
        if mark == b'?' && question.replace(count).is_some() {
            return Err(domain::Failure::Unsupported);
        }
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
    match kind {
        0 if question.is_none() => {}
        1 if question == Some(0) && count == 1 => {}
        2 if count >= 3 && question == Some(count - 2) => {}
        _ => return Err(Unsupported),
    }
    Ok((words(text), question.unwrap_or(count)))
}

impl<'a> Input<'a> {
    fn lesson(l: Lesson<'a>) -> Result<Self, Failure> {
        let (all, q) = parse(l.text, 2)?;
        let i = all.partition_point(|w| w.row < q);
        let j = all.partition_point(|w| w.row <= q);
        if all.len() != j + 1 {
            return Err(Unsupported);
        }
        Ok(Self {
            facts: Box::from(&all[..i]),
            q: Box::from(&all[i..j]),
            answer: Some(all[j].text),
            mask: l.mask,
        })
    }
    fn scene(s: Scene<'a>) -> Result<Self, Failure> {
        let (facts, _) = parse(s.facts, 0)?;
        let (q, _) = parse(s.question, 1)?;
        if facts.len() + q.len() > WIDTH {
            return Err(Limit);
        }
        Ok(Self {
            facts,
            q,
            answer: None,
            mask: s.mask,
        })
    }
    fn validate(&self, index: usize, p: Pair<'_>, first: &Self) -> Result<(), Failure> {
        if self.q.len() != p.pattern.len() || self.q.len() != first.q.len() {
            return Err(Unsupported);
        }
        let actual = self
            .q
            .iter()
            .enumerate()
            .filter_map(|(k, w)| self.facts.iter().any(|f| same(*f, *w)).then_some(k));
        if !actual.eq(self.mask.iter().copied()) || !p.slots.iter().all(|s| self.mask.contains(s)) {
            return Err(Mask(index));
        }
        for (i, atom) in p.pattern.iter().enumerate() {
            match *atom {
                Atom::Literal(lit) if lit == self.q[i].text.to_ascii_lowercase() => {}
                Atom::Variable(k)
                    if k == i
                        && p.slots.contains(&i)
                        && (index != 1 || !same(self.q[i], first.q[i])) => {}
                _ => return Err(Pattern(i)),
            }
            if (0..i).any(|j| same(self.q[i], self.q[j]) != same(first.q[i], first.q[j])) {
                return Err(Equality(i));
            }
        }
        Ok(())
    }
}
fn same(a: Word<'_>, b: Word<'_>) -> bool {
    a.text.eq_ignore_ascii_case(b.text)
}

struct Rule<'a> {
    id: &'a str,
    slot: usize,
    direct: Direct,
}

pub struct Frozen<'a> {
    pin: [u8; 32],
    pair: Pair<'a>,
    lessons: [Input<'a>; 2],
    rules: Box<[Rule<'a>]>,
}

#[derive(Clone, Copy)]
struct CopySite<'a> {
    source: Span,
    word: &'a str,
}

impl Frozen<'_> {
    fn walk<'b>(
        &self,
        w: &Input<'b>,
        window: usize,
        ledger: &mut Ledger<'_>,
    ) -> Result<CopySite<'b>, Failure> {
        self.walk_projected(w, window, ledger, None)
    }

    // Only the cross-width verifier selects one rule. Its total, increasing
    // image maps every original position to a position in the physical scene.
    fn walk_projected<'b>(
        &self,
        w: &Input<'b>,
        window: usize,
        ledger: &mut Ledger<'_>,
        selected: Option<(usize, &[usize])>,
    ) -> Result<CopySite<'b>, Failure> {
        let position = |i: usize| selected.map_or(i, |(_, image)| image[i]);
        let mut first: Option<CopySite<'b>> = None;
        let mut multiple = false;
        let mut conflict = false;
        let mut complete = false;
        let mut challenge = None;
        let mut anchors = 0;
        // Group equal words by their first question position. Counts give
        // an injective placement iff each group meets its multiplicity.
        let key = |word: Word<'_>| w.q.iter().position(|q| same(word, *q)).unwrap_or(WIDTH);
        let mut group = [0; WIDTH];
        let mut full = [0; WIDTH];
        let mut variable = [0; WIDTH];
        for &i in w.mask {
            let k = key(w.q[i]);
            group[i] = k;
            full[k] += 1;
            // Insertions participate in contact counts but are never variables.
            let original = match selected {
                None => i,
                Some((_, image)) => match image.binary_search(&i) {
                    Ok(j) => j,
                    Err(_) => continue,
                },
            };
            if matches!(self.pair.pattern[original], Atom::Variable(_)) {
                variable[k] += 1;
            }
        }
        for row in w.facts.chunk_by(|a, b| a.row == b.row) {
            let number = row[0].row;
            let event = Span {
                start: row[0].site.start,
                end: row[row.len() - 1].site.end,
            };
            ledger.next(Record::Row {
                window,
                row: number,
                event,
            })?;
            let mut counts = [0; WIDTH];
            let mut ids = [WIDTH; WIDTH];
            for (i, word) in row.iter().enumerate() {
                ids[i] = key(*word);
                if ids[i] < WIDTH {
                    counts[ids[i]] += 1;
                }
            }
            for &slot in w.mask {
                for (i, word) in row.iter().enumerate() {
                    if ids[i] == group[slot] {
                        ledger.next(Record::Contact {
                            slot,
                            query: w.q[slot].site,
                            anchor: word.site,
                        })?;
                    }
                }
            }
            let covers = |demand: &[usize]| demand.iter().zip(counts.iter()).all(|(n, c)| n <= c);
            complete |= covers(&full);
            if !covers(&variable) {
                continue;
            }
            anchors += 1;
            // For a repeated literal, name the first missing occurrence
            // after assigning available copies in question order.
            let mut used = [0; WIDTH];
            let omitted = self.pair.slots.iter().copied().find(|&j| {
                let k = group[position(j)];
                used[k] += 1;
                used[k] > counts[k]
            });
            for (program, rule) in self.rules.iter().enumerate() {
                if selected.is_some_and(|(i, _)| i != program) {
                    continue;
                }
                let slot = position(rule.slot);
                let query = w.q[slot].site;
                for (at, word) in row.iter().enumerate() {
                    if ids[at] != group[slot] {
                        continue;
                    }
                    let k = rule
                        .direct
                        .locate(at, row.len())
                        .filter(|&k| ids[k] == WIDTH)
                        .ok_or(Uncovered { window, program })?;
                    let copy = row[k];
                    let source = copy.site;
                    ledger.next(Record::Copy {
                        program: rule.id,
                        slot,
                        query,
                        anchor: word.site,
                        source,
                        value: &copy.text.to_ascii_lowercase(),
                    })?;
                    if let Some(j) = omitted {
                        challenge.get_or_insert_with(|| UnverifiedContact {
                            window,
                            row: number,
                            omitted: w.q[position(j)].site,
                            seeds: [self.lessons[0].q[j].site, self.lessons[1].q[j].site],
                            query,
                            anchor: word.site,
                            source,
                        });
                    }
                    if let Some(old) = first {
                        multiple |= source != old.source;
                        conflict |= !copy.text.eq_ignore_ascii_case(old.word);
                    } else {
                        first = Some(CopySite {
                            source,
                            word: copy.text,
                        });
                    }
                }
            }
        }
        let copy = first.ok_or(Split(window))?;
        // Reconstruct all available rows, including control rows, before a
        // semantic refusal. Incomplete evidence cannot certify a conflict.
        let refusal = if !complete {
            Some(Split(window))
        } else if challenge.is_some() {
            challenge
        } else if w.answer.is_some() && (anchors != 1 || multiple) {
            Some(AmbiguousLesson(window))
        } else if conflict {
            Some(ConflictingText(window))
        } else if multiple {
            Some(CompetingAddresses(window))
        } else if w.answer.is_some_and(|a| !a.eq_ignore_ascii_case(copy.word)) {
            Some(LessonMismatch(window))
        } else {
            None
        };
        if ledger.refusal.is_none() {
            ledger.refusal = refusal;
        }
        Ok(copy)
    }

    // Caller has already checked both full masks, image, and retained
    // literal/variable classes via the joint and equal-width replays.
    // Keep local index bounds independent of that semantic precondition.
    pub(crate) fn replay_selected(
        &self,
        program: usize,
        scenes: [Scene<'_>; 2],
        image: &[usize],
        approved: [u8; 32],
        evidence: Evidence<'_>,
    ) -> Result<(), Failure> {
        if program >= self.rules.len() {
            return Err(Roster);
        }
        let mut ledger = Ledger::new(evidence, approved)?;
        let n = self.pair.pattern.len();
        let identity: [usize; WIDTH] = std::array::from_fn(|i| i);
        for (side, (scene, map)) in scenes.into_iter().zip([&identity[..n], image]).enumerate() {
            let input = Input::scene(scene)?;
            if map.len() != n
                || map.windows(2).any(|p| p[0] >= p[1])
                || map.iter().any(|&i| i >= input.q.len())
                || input.mask.len() > WIDTH
                || input.mask.iter().any(|&i| i >= input.q.len())
            {
                return Err(Unsupported);
            }
            if side == 0 {
                input.validate(2, self.pair, &self.lessons[0])?;
            }
            self.walk_projected(&input, side + 2, &mut ledger, Some((program, map)))?;
        }
        ledger.end()
    }
}

/// Require an observed strictly smaller mask and two independent lesson
/// identifiers. No trial text is accepted at this stage.
pub fn freeze<'a>(p: Pair<'a>, approved: [u8; 32], e: Evidence<'_>) -> Result<Frozen<'a>, Failure> {
    if p.pin()? != approved {
        return Err(Approval);
    }
    let mut ledger = Ledger::new(e, approved)?;
    let [a, b] = p.lessons;
    if a.owner == b.owner
        || a.owner.trim().is_empty()
        || b.owner.trim().is_empty()
        || p.programs.is_empty()
    {
        return Err(Roster);
    }
    if p.slots.is_empty()
        || p.slots.windows(2).any(|s| s[0] >= s[1])
        || !(a.mask == p.slots && b.mask.len() > p.slots.len()
            || b.mask == p.slots && a.mask.len() > p.slots.len())
    {
        return Err(NoReduction);
    }
    let lessons = [Input::lesson(a)?, Input::lesson(b)?];
    for (i, w) in lessons.iter().enumerate() {
        w.validate(i, p, &lessons[0])?;
    }
    let rules = p
        .programs
        .iter()
        .enumerate()
        .map(|(i, r)| {
            if r.id.trim().is_empty() || p.programs[..i].iter().any(|old| old.id == r.id) {
                return Err(Roster);
            }
            let direct = Direct::parse_for(r.rule_json, p.slots.len()).map_err(|_| Unsupported)?;
            let slot = p.slots[direct.pivot];
            if !matches!(p.pattern[slot], Atom::Variable(_)) {
                return Err(Unsupported);
            }
            Ok(Rule {
                id: r.id,
                slot,
                direct,
            })
        })
        .collect::<Result<Box<[_]>, _>>()?;
    let frozen = Frozen {
        pin: approved,
        pair: p,
        lessons,
        rules,
    };
    for (index, w) in frozen.lessons.iter().enumerate() {
        frozen.walk(w, index, &mut ledger)?;
    }
    ledger.end()?;
    Ok(frozen)
}

/// No target answer until a distinct physical control has a matching copy.
pub struct Ready<'a> {
    owner: &'a str,
    control: &'a str,
    target: CopySite<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Confirmed<'a> {
    pub source: Span,
    pub word: &'a str,
}

impl<'a> Ready<'a> {
    /// Exact one-word response frame: one space, raw ASCII word, full stop.
    pub fn observe(self, owner: &str, response: &str) -> Result<Confirmed<'a>, Failure> {
        if owner.len() > 1024 || response.len() > 4098 {
            return Err(Limit);
        }
        let word = response
            .strip_prefix(' ')
            .and_then(|s| s.strip_suffix('.'))
            .ok_or(Unsupported)?;
        if word.is_empty() || !word.bytes().all(|b| b.is_ascii_alphabetic()) {
            return Err(Unsupported);
        }
        if owner != self.owner || !word.eq_ignore_ascii_case(self.control) {
            return Err(ControlMismatch);
        }
        Ok(Confirmed {
            source: self.target.source,
            word: self.target.word,
        })
    }
}

pub fn verify<'a>(
    pair: &Frozen<'_>,
    trial: Trial<'a>,
    approved: [u8; 32],
    e: Evidence<'_>,
) -> Result<Ready<'a>, Failure> {
    if trial.pin(pair.pin)? != approved {
        return Err(Approval);
    }
    let mut ledger = Ledger::new(e, approved)?;
    if trial.target.owner == trial.control.owner {
        return Err(Roster);
    }
    for s in [trial.target, trial.control] {
        if s.owner.trim().is_empty() || pair.pair.lessons.iter().any(|l| l.owner == s.owner) {
            return Err(Roster);
        }
    }
    let t = Input::scene(trial.target)?;
    let c = Input::scene(trial.control)?;
    t.validate(2, pair.pair, &pair.lessons[0])?;
    c.validate(3, pair.pair, &pair.lessons[0])?;
    let target = pair.walk(&t, 2, &mut ledger)?;
    let control = pair.walk(&c, 3, &mut ledger)?;
    ledger.end()?;
    Ok(Ready {
        owner: trial.control.owner,
        control: control.word,
        target,
    })
}
