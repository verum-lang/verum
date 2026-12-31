//! External sender inventory plus independent ordered commit ledger.
//! A publication pin, equal bytes or equal cost cannot identify an occurrence.
//! Only closed, contiguous, serial attempts are supported. No payment authority.
use crate::{admission::MAX_BYTES, paid_lifecycle as life, paid_suffix as suffix};

pub const PROFILE: &str = "verum-paid-attempts/1";
const LIMIT: usize = 128;
const ID_MAX: usize = 256;
const EVENTS: usize = 5;
const JS_MAX: u64 = (1u64 << 53) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run<'a> {
    pub sender: &'a str,
    pub instance: &'a str,
}

#[derive(Clone, Copy)]
pub struct Attempt<'a> {
    /// Independently issued by the sender before execution.
    pub key: &'a str,
    pub context: suffix::Context<'a>,
    pub cost: u64,
}

pub struct Frozen<'a> {
    run: Run<'a>,
    attempts: &'a [Attempt<'a>],
}

/// One ledger row supplied independently after successful persistence.
/// The ordered lifecycle digest covers the four exact callbacks and source.
/// Event offsets are one-based in the entire run, not local to one attempt.
#[derive(Clone, Copy)]
pub struct Committed<'a> {
    pub key: &'a str,
    pub id: &'a str,
    pub cost: u64,
    pub read_at: usize,
    pub committed_at: usize,
    pub approval: life::Approval<'a>,
}

#[derive(Clone, Copy)]
pub struct Journal<'a> {
    pub run: Run<'a>,
    pub rows: &'a [Committed<'a>],
    /// Inclusive trusted event horizon. None means completeness is unknown.
    pub closed_at: Option<usize>,
}

#[derive(Clone, Copy)]
pub enum Action<'a> {
    Callback(life::Event<'a>),
    /// Explicit external persistence mark, independent of a callback return.
    Commit {
        id: &'a str,
        cost: u64,
        observed: [u8; 32],
        source_pin: [u8; 32],
    },
}

#[derive(Clone, Copy)]
pub struct Event<'a> {
    pub ordinal: usize,
    pub key: &'a str,
    pub action: Action<'a>,
}

/// The post-commit consumer must carry the exact key AND the commit ID.
/// This prevents reordering equal packets while retaining the event list.
#[derive(Clone, Copy)]
pub struct Claim<'a> {
    pub key: &'a str,
    pub commit: &'a str,
    pub evidence: suffix::Evidence<'a>,
}

#[derive(Clone, Copy)]
pub struct Submitted<'a> {
    pub run: Run<'a>,
    pub events: &'a [Event<'a>],
    pub claims: &'a [Claim<'a>],
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    pub run: Run<'a>,
    pub closed_at: usize,
    /// References into the independent inventory. No issue or spending grant.
    pub rows: Box<[Recorded<'a>]>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Recorded<'a> {
    pub key: &'a str,
    pub commit: &'a str,
    pub result: suffix::Outcome,
}

/// Every failure leaves the complete-run judgment unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Open,
    RunMismatch,
    InvalidInventory,
    DuplicateKey(usize),
    DuplicateCommit(usize),
    Incomplete,
    Horizon,
    Instance(usize),
    Cost(usize),
    Context(usize),
    Order(usize),
    BeforeCommit(usize),
    Commit(usize),
    Claim(usize),
    Lifecycle(usize, life::Failure),
}
use Failure::*;

fn nonblank(value: &str) -> bool {
    value.chars().any(|c| !c.is_whitespace() && c != '\u{feff}')
}

fn valid(value: &str) -> bool {
    value.len() <= ID_MAX && nonblank(value)
}

pub fn freeze<'a>(run: Run<'a>, attempts: &'a [Attempt<'a>]) -> Result<Frozen<'a>, Failure> {
    if attempts.len() > LIMIT {
        return Err(Limit);
    }
    if !valid(run.sender) || !valid(run.instance) || attempts.is_empty() {
        return Err(InvalidInventory);
    }
    let mut left = MAX_BYTES;
    for (i, item) in attempts.iter().enumerate() {
        let c = item.context;
        for s in [c.owner, c.probe, c.pin, c.fact, c.question] {
            left = left.checked_sub(s.len()).ok_or(Limit)?;
        }
        if !valid(item.key) || item.cost > JS_MAX {
            return Err(InvalidInventory);
        }
        // Check the whole published context before accepting a reservation.
        // Boundaries are in UTF-16 code units, but the source budget is in
        // bytes. Each unobserved gap unit requires at least one UTF-8 byte.
        let preceding = c.fact.encode_utf16().count();
        if ![c.owner, c.probe, c.fact, c.question]
            .into_iter()
            .all(nonblank)
            || c.pin.len() != 64
            || !c
                .pin
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            || c.question_start < preceding
        {
            return Err(Context(i));
        }
        let gap = c.question_start - preceding;
        left = left.checked_sub(gap).ok_or(Limit)?;
        if attempts[..i].iter().any(|earlier| earlier.key == item.key) {
            return Err(DuplicateKey(i));
        }
    }
    Ok(Frozen { run, attempts })
}

impl<'a> Frozen<'a> {
    /// Keep the externally retained ledger separate from the submitted proof.
    /// A matching closed horizon is required even when all rows look valid.
    pub fn verify<'b>(
        &self,
        journal: Journal<'b>,
        submitted: Submitted<'_>,
    ) -> Result<Checked<'b>, Failure> {
        let horizon = journal.closed_at.ok_or(Open)?;
        if self.run != journal.run || journal.run != submitted.run {
            return Err(RunMismatch);
        }
        let n = self.attempts.len();
        if journal.rows.len() > LIMIT
            || submitted.claims.len() > LIMIT
            || submitted.events.len() > LIMIT * EVENTS
        {
            return Err(Limit);
        }
        if journal.rows.len() != n {
            return Err(Incomplete);
        }
        if horizon != n * EVENTS {
            return Err(Horizon);
        }
        if submitted.events.len() < horizon {
            return Err(BeforeCommit(submitted.events.len() / EVENTS));
        }
        if submitted.events.len() != horizon || submitted.claims.len() != n {
            return Err(Incomplete);
        }

        let mut left = MAX_BYTES;
        let rows = journal
            .rows
            .iter()
            .enumerate()
            .map(|(i, ledger)| {
                let approved = self.attempts[i];
                let claim = submitted.claims[i];
                let suffix = ledger.approval.suffix;
                if ledger.key != approved.key {
                    return Err(Instance(i));
                }
                if ledger.cost != approved.cost {
                    return Err(Cost(i));
                }
                if suffix.context != approved.context {
                    return Err(Context(i));
                }
                if !valid(ledger.id) {
                    return Err(Commit(i));
                }
                if journal.rows[..i].iter().any(|row| row.id == ledger.id) {
                    return Err(DuplicateCommit(i));
                }
                if claim.key != approved.key || claim.commit != ledger.id {
                    return Err(Claim(i));
                }
                let start = i * EVENTS;
                if ledger.read_at != start + 3 || ledger.committed_at != start + EVENTS {
                    return Err(Horizon);
                }
                let mut callbacks = [life::Event::Ack { pin: "" }; 4];
                for (j, event) in submitted.events[start..start + EVENTS].iter().enumerate() {
                    if event.ordinal != start + j + 1 {
                        return Err(Order(start + j));
                    }
                    if event.key != approved.key {
                        return Err(Instance(i));
                    }
                    match (j, event.action) {
                        (0..=3, Action::Callback(action)) => {
                            if let life::Event::Read(r) | life::Event::Record(r) = action {
                                left = left.checked_sub(r.raw.map_or(0, str::len)).ok_or(Limit)?;
                            }
                            callbacks[j] = action;
                        }
                        (
                            4,
                            Action::Commit {
                                id,
                                cost,
                                observed,
                                source_pin,
                            },
                        ) => {
                            if cost != approved.cost {
                                return Err(Cost(i));
                            }
                            if id != ledger.id
                                || Some(observed) != suffix.observed
                                || Some(source_pin) != suffix.source_pin
                            {
                                return Err(Commit(i));
                            }
                        }
                        (4, _) => return Err(BeforeCommit(i)),
                        _ => return Err(Order(start + j)),
                    }
                }
                left = left.checked_sub(claim.evidence.source.len()).ok_or(Limit)?;
                let trace = life::Trace {
                    events: &callbacks,
                    end: life::End::Closed,
                };
                let outcome = life::check(ledger.approval, claim.evidence, trace)
                    .map_err(|e| Lifecycle(i, e))?;
                let life::Outcome::Recorded(result) = outcome else {
                    return Err(Incomplete);
                };
                Ok(Recorded {
                    key: ledger.key,
                    commit: ledger.id,
                    result,
                })
            })
            .collect::<Result<Box<[_]>, Failure>>()?;
        Ok(Checked {
            run: journal.run,
            closed_at: horizon,
            rows,
        })
    }
}
