//! Two consecutive publications under GST's single policy, SHA-256 binding.
//! The caller authenticates plan, raw records and local observation judgments.
//! This module checks their composition, not who paid or when a callback ran.
use crate::admission::MAX_BYTES;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::io::{self, Write};

pub const PROFILE: &str = "verum-paid-chain/1";
const MAX_SAFE: u64 = (1 << 53) - 1;
const WIDTH: usize = 128;

// Field order is part of the GST wire contract. Do not use a JSON map here.
#[derive(Clone, Copy, Serialize)]
pub struct Probe<'a> {
    pub id: &'a str,
    pub cost: u64,
    pub available: Option<bool>,
}

#[derive(Clone, Copy, Serialize)]
pub struct World<'a> {
    pub id: &'a str,
    pub decision: &'a str,
    pub predictions: &'a [Option<&'a str>],
}

#[derive(Clone, Copy, Serialize)]
pub struct Plan<'a> {
    pub session: &'a str,
    pub budget: u64,
    pub probes: &'a [Probe<'a>],
    pub worlds: &'a [World<'a>],
}

#[derive(Clone, Copy)]
pub struct Published<'a> {
    pub world: &'a str,
    pub observation: &'a str,
    pub decision: &'a str,
}

#[derive(Clone, Copy)]
pub struct Forecast<'a> {
    pub session: &'a str,
    pub pin: &'a str,
    pub probe: &'a str,
    pub cost: u64,
    pub predictions: &'a [Published<'a>],
}

/// Raw record and the independently replayed local step. The indices in a
/// measurement refer to that publication, not to the original plan.
#[derive(Clone, Copy)]
pub enum Entry<'a> {
    Interrupted,
    Loss {
        observed: &'a str,
    },
    Unmeasured {
        reply: &'a str,
        observed: &'a str,
    },
    Measured {
        reply: &'a str,
        observed: &'a str,
        signal: &'a str,
        survivors: &'a [usize],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Interrupted,
    Absent,
    Observed,
    Refuted,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Transition {
    /// Maps each second-publication index to an original plan index.
    pub first_active: Box<[usize]>,
    /// Original plan indices surviving the second recorded step.
    pub active: Box<[usize]>,
    /// Budget and entry count of the verified journal prefix only.
    pub remaining: u64,
    pub recorded: usize,
    pub status: Status,
}

/// Both steps and row positions are zero-based. Errors are inconclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Limit,
    InvalidPlan,
    Session(usize),
    NoChoice(usize),
    Selection(usize),
    Pin(usize),
    Roster(usize),
    ForecastRow { step: usize, row: usize },
    Receipt(usize),
    Survivors(usize),
    InvalidSignal(usize),
    InterruptedPrefix,
}

fn hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn validate(plan: Plan<'_>) -> Result<(), Failure> {
    if plan.probes.len() > WIDTH || plan.worlds.len() > WIDTH {
        return Err(Failure::Limit);
    }
    if plan.budget > MAX_SAFE || !hex(plan.session) {
        return Err(Failure::InvalidPlan);
    }
    let mut remaining = MAX_BYTES;
    let mut charge = |s: &str| {
        remaining = remaining.checked_sub(s.len()).ok_or(Failure::Limit)?;
        Ok::<_, Failure>(())
    };
    for (i, p) in plan.probes.iter().enumerate() {
        charge(p.id)?;
        if p.id.is_empty() || p.cost > MAX_SAFE || plan.probes[..i].iter().any(|q| q.id == p.id) {
            return Err(Failure::InvalidPlan);
        }
    }
    for (i, w) in plan.worlds.iter().enumerate() {
        charge(w.id)?;
        charge(w.decision)?;
        if w.id.is_empty()
            || w.decision.is_empty()
            || w.predictions.len() != plan.probes.len()
            || plan.worlds[..i].iter().any(|v| v.id == w.id)
        {
            return Err(Failure::InvalidPlan);
        }
        for s in w.predictions.iter().flatten() {
            charge(s)?;
        }
    }
    Ok(())
}

/// Minimize the maximum number of DISTINCT physical decisions surviving
/// a signal. Ties break by cost and then Unicode scalar order of probe IDs.
fn choose(
    plan: Plan<'_>,
    active: &[usize],
    used: Option<usize>,
    remaining: u64,
    step: usize,
) -> Result<(usize, usize), Failure> {
    let n = active.len();
    let mut ranked = [("", 0usize); WIDTH];
    for (i, &global) in active.iter().enumerate() {
        let w = &plan.worlds[global];
        ranked[i] = (w.decision, i);
    }
    ranked[..n].sort_unstable();
    let mut decisions = 0;
    let mut rank = [0usize; WIDTH];
    for i in 0..n {
        if i == 0 || ranked[i - 1].0 != ranked[i].0 {
            decisions += 1;
        }
        rank[ranked[i].1] = decisions;
    }
    if decisions < 2 {
        return Err(Failure::NoChoice(step));
    }
    let mut best = None;
    'probe: for (j, p) in plan.probes.iter().enumerate() {
        if Some(j) == used || p.available != Some(true) || p.cost > remaining {
            continue;
        }
        for (i, &global) in active.iter().enumerate() {
            let w = &plan.worlds[global];
            let Some(s) = w.predictions[j] else {
                continue 'probe;
            };
            ranked[i] = (s, rank[i]);
        }
        ranked[..n].sort_unstable();
        let mut worst = 0usize;
        for cell in ranked[..n].chunk_by(|a, b| a.0 == b.0) {
            worst = worst.max(cell.chunk_by(|a, b| a.1 == b.1).count());
        }
        let order = (worst, p.cost, p.id, j);
        if worst < decisions && best.is_none_or(|old| order < old) {
            best = Some(order);
        }
    }
    best.map(|(worst, _, _, j)| (j, worst))
        .ok_or(Failure::NoChoice(step))
}

// GST binds JSON.stringify([commitment, observed]), where commitment itself is a
// compact JSON STRING. A serialized JSON document has no raw C0 bytes, so
// the outer string escapes only backslash and quote. No unbounded buffer.
struct Sink {
    sha: Sha256,
    left: usize,
    quote: bool,
}

impl Write for Sink {
    fn write(&mut self, input: &[u8]) -> io::Result<usize> {
        if !self.quote {
            self.consume(input)?;
            return Ok(input.len());
        }
        let mut first = 0;
        for (i, byte) in input.iter().enumerate() {
            if matches!(*byte, b'"' | b'\\') {
                self.consume(&input[first..i])?;
                self.consume(b"\\")?;
                first = i;
            }
        }
        self.consume(&input[first..])?;
        Ok(input.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Sink {
    fn consume(&mut self, part: &[u8]) -> io::Result<()> {
        self.left = self
            .left
            .checked_sub(part.len())
            .ok_or(io::ErrorKind::InvalidData)?;
        self.sha.update(part);
        Ok(())
    }
}

impl Sink {
    fn new() -> Self {
        Self {
            sha: Sha256::new(),
            left: MAX_BYTES,
            quote: false,
        }
    }

    fn json(&mut self, value: impl Serialize) -> Result<(), Failure> {
        serde_json::to_writer(self, &value).map_err(|_| Failure::Limit)
    }

    fn matches(self, expected: &str) -> bool {
        let nibble = |c: u8| if c <= b'9' { c - b'0' } else { c - b'a' + 10 };
        hex(expected)
            && self
                .sha
                .finalize()
                .iter()
                .zip(expected.as_bytes().chunks_exact(2))
                .all(|(byte, d)| *byte == ((nibble(d[0]) << 4) | nibble(d[1])))
    }
}

struct Recorded<'a> {
    column: usize,
    signal: Option<&'a str>,
    observed: &'a str,
    active: Box<[usize]>,
    remaining: u64,
    status: Status,
}

fn publication(
    plan: Plan<'_>,
    prior: Option<&Recorded<'_>>,
    active: &[usize],
    remaining: u64,
    forecast: Forecast<'_>,
) -> Result<usize, Failure> {
    let step = usize::from(prior.is_some());
    if forecast.session != plan.session {
        return Err(Failure::Session(step));
    }
    let (column, worst) = choose(plan, active, prior.map(|p| p.column), remaining, step)?;
    let selected = plan.probes[column];
    if selected.id != forecast.probe || forecast.cost != selected.cost {
        return Err(Failure::Selection(step));
    }
    // The original table is never narrowed inside the commitment. The signal
    // enters the decision prefix. The raw receipt enters the outer array.
    let prefix = prior.map(|p| (plan.probes[p.column].id, p.signal));
    let receipts = prior.map(|p| p.observed);
    let decision = (prefix.as_slice(), selected.id, selected.cost, worst);
    let mut sink = Sink::new();
    sink.consume(b"[\"").map_err(|_| Failure::Limit)?;
    sink.quote = true;
    sink.json((plan, decision))?;
    sink.quote = false;
    sink.consume(b"\",").map_err(|_| Failure::Limit)?;
    sink.json(receipts.as_slice())?;
    sink.consume(b"]").map_err(|_| Failure::Limit)?;
    if !sink.matches(forecast.pin) {
        return Err(Failure::Pin(step));
    }
    if forecast.predictions.len() != active.len() {
        return Err(Failure::Roster(step));
    }
    for (row, &global) in active.iter().enumerate() {
        let w = plan.worlds[global];
        let shown = forecast.predictions[row];
        if shown.world != w.id
            || shown.decision != w.decision
            || Some(shown.observation) != w.predictions[column]
        {
            return Err(Failure::ForecastRow { step, row });
        }
    }
    Ok(column)
}

fn record<'a>(
    step: usize,
    column: usize,
    active: &[usize],
    remaining: u64,
    forecast: Forecast<'_>,
    entry: Entry<'a>,
) -> Result<Recorded<'a>, Failure> {
    let (reply, observed, signal) = match entry {
        Entry::Interrupted => return Err(Failure::InterruptedPrefix),
        Entry::Loss { observed } => (None, observed, None),
        Entry::Unmeasured { reply, observed } => (Some(reply), observed, None),
        Entry::Measured {
            reply,
            observed,
            signal,
            survivors,
        } => {
            if reply.is_empty() || signal.is_empty() {
                return Err(Failure::InvalidSignal(step));
            }
            if survivors.len() > WIDTH || signal.len() > MAX_BYTES {
                return Err(Failure::Limit);
            }
            (Some(reply), observed, Some(signal))
        }
    };
    if reply.is_some_and(|raw| raw.len() > MAX_BYTES) {
        return Err(Failure::Limit);
    }
    let mut sink = Sink::new();
    sink.json((forecast.pin, forecast.probe, reply))?;
    if !sink.matches(observed) {
        return Err(Failure::Receipt(step));
    }
    // Retain every occurrence in published order, even identical decisions.
    let local = forecast
        .predictions
        .iter()
        .enumerate()
        .filter_map(|(i, row)| {
            signal
                .is_none_or(|seen| seen == row.observation)
                .then_some(i)
        });
    if let Entry::Measured { survivors, .. } = entry {
        if !local.clone().eq(survivors.iter().copied()) {
            return Err(Failure::Survivors(step));
        }
    }
    let live = local.map(|i| active[i]).collect::<Box<[_]>>();
    let status = if signal.is_none() {
        Status::Absent
    } else if live.is_empty() {
        Status::Refuted
    } else {
        Status::Observed
    };
    Ok(Recorded {
        column,
        observed,
        signal,
        status,
        active: live,
        remaining: remaining
            .checked_sub(forecast.cost)
            .ok_or(Failure::Selection(step))?,
    })
}

/// Validate both choices against the complete externally approved plan.
/// A second interruption reports only the confirmed first-record balance.
/// A missing first record cannot justify any second publication.
pub fn verify(
    plan: Plan<'_>,
    first: Forecast<'_>,
    one: Entry<'_>,
    second: Forecast<'_>,
    two: Entry<'_>,
) -> Result<Transition, Failure> {
    validate(plan)?;
    let all = (0..plan.worlds.len()).collect::<Box<[_]>>();
    let first_column = publication(plan, None, &all, plan.budget, first)?;
    let prior = record(0, first_column, &all, plan.budget, first, one)?;
    let column = publication(plan, Some(&prior), &prior.active, prior.remaining, second)?;
    if matches!(two, Entry::Interrupted) {
        return Ok(Transition {
            active: prior.active.clone(),
            first_active: prior.active,
            remaining: prior.remaining,
            recorded: 1,
            status: Status::Interrupted,
        });
    }
    let next = record(1, column, &prior.active, prior.remaining, second, two)?;
    Ok(Transition {
        first_active: prior.active,
        active: next.active,
        remaining: next.remaining,
        recorded: 2,
        status: next.status,
    })
}
