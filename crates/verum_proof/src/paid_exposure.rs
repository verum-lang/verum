//! Occurrence binding over an independently closed GST source log.
//! A ledger row cannot stand in for a delivery. A repeated delivery must
//! name the same source execution. This check grants no spending authority.
//! The caller authenticates the entire prior, independent receipts and close.
//! Supply raw strings and byte arrays. Do not reorder by destination.
use crate::admission::MAX_BYTES;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::io::{self, Write};

pub const PROFILE: &str = "verum-paid-exposure/1";
pub const REDELIVERY_PROFILE: &str = "verum-paid-redelivery/1";
pub const MAX_SLOTS: usize = 128;
pub const MAX_EVENTS: usize = 4096;
const SAFE: u64 = (1u64 << 53) - 1;

// Member order is the order used by GST JSON.stringify.
// Properties absent in the upstream event stay absent.
#[derive(Clone, Copy, Serialize)]
pub struct Slot<'a> {
    pub id: &'a str,
    pub attempt: &'a str,
    pub ticket: &'a str,
    pub initial: &'a [u8],
}
#[derive(Clone, Copy)]
pub struct Prior<'a> {
    pub root: &'a str,
    pub slots: &'a [Slot<'a>],
    pub operation: &'a str,
    pub cost: u64,
    pub sensor: &'a str,
}

#[derive(Clone, Copy)]
pub struct Receipt<'a> {
    pub key: &'a str,
    pub ticket: &'a str,
    pub publication: &'a str,
    pub offered: &'a str,
    pub charged: u64,
    pub account: &'a str,
    pub audit: &'a str,
    pub message: &'a str,
    pub effect: &'a str,
    pub observed: &'a [&'a str],
    pub source_pin: &'a str,
    pub commit: &'a str,
}

#[derive(Clone, Copy, Serialize)]
pub struct Tap<'a> {
    pub key: &'a str,
    pub kind: &'a str,
    pub sensor: &'a str,
    pub bytes: &'a [u8],
}
#[derive(Clone, Copy, Serialize)]
pub struct Execution<'a> {
    pub key: &'a str,
    pub stage: &'a str,
    pub span: [usize; 2],
    pub operation: &'a str,
    pub before: &'a str,
    pub after: &'a str,
}
#[derive(Clone, Copy)]
pub struct Submitted<'a> {
    pub key: &'a str,
    pub tap: Tap<'a>,
    pub execution: Execution<'a>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Ack,
    Charged,
    Start,
    Done,
    Tap,
    Delivery,
    Report,
    Commit,
}
#[derive(Clone, Copy, Serialize)]
pub struct Event<'a> {
    pub sequence: usize,
    pub key: &'a str,
    pub kind: Kind,
    pub value: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exec: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub destination: Option<&'a str>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub executions: usize,
    pub deliveries: usize,
    pub events: usize,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Limit,
    InvalidPrior,
    Incomplete,
    Open,
    CloseMismatch,
    // Indexed by slot.
    ReceiptMismatch(usize),
    SubmittedMismatch(usize),
    // Indexed by event.
    Order(usize),
    Origin(usize),
    ExecutionId(usize),
    WrongExecution(usize),
    DuplicateExecution(usize),
    DeliveryUnfixed(usize),
    WrongDelivery(usize),
}
use Failure::*;
type Result<T> = std::result::Result<T, Failure>;

// Stream exactly compact JSON (no objects with dynamic keys, no floats).
// Charge serialized bytes, including escaping, against one call budget.
fn digest(value: impl Serialize, left: &mut usize) -> Result<Box<str>> {
    struct Sink<'a> {
        state: Sha256,
        left: &'a mut usize,
    }
    impl Write for Sink<'_> {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            *self.left = self
                .left
                .checked_sub(buf.len())
                .ok_or(io::ErrorKind::InvalidData)?;
            self.state.update(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut sink = Sink {
        state: Sha256::new(),
        left,
    };
    serde_json::to_writer(&mut sink, &value).map_err(|_| Limit)?;
    let hex = b"0123456789abcdef";
    Ok(sink
        .state
        .finalize()
        .iter()
        .flat_map(|&b| {
            [
                char::from(hex[(b >> 4) as usize]),
                char::from(hex[(b & 15) as usize]),
            ]
        })
        .collect())
}
fn valid_pin(v: &str) -> bool {
    v.len() == 64
        && v.bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}
fn id(s: &str) -> bool {
    s.len() <= 256 && !s.trim().is_empty()
}

// JS emits the exact object insertion order. The source schema is selected
// before comparing any receipt. Never try a second codec on mismatch.
#[derive(Clone, Copy)]
enum Layout {
    StageFirst,
    OperationFirst,
}

pub struct Frozen<'a> {
    layout: Layout,
    prior: Prior<'a>,
    keys: Box<[Box<str>]>,
    by_key: Box<[usize]>,
}
pub fn freeze(p: Prior<'_>) -> Result<Frozen<'_>> {
    register(p, Layout::StageFirst)
}

/// GST paid-redelivery uses key,operation,stage,span,before,after for the
/// execution and key,sensor,kind,bytes for the independent observation.
pub fn freeze_redelivery(p: Prior<'_>) -> Result<Frozen<'_>> {
    register(p, Layout::OperationFirst)
}

fn register(p: Prior<'_>, layout: Layout) -> Result<Frozen<'_>> {
    if p.slots.len() > MAX_SLOTS || p.operation.len() > MAX_BYTES {
        return Err(Limit);
    }
    if !valid_pin(p.root)
        || p.slots.is_empty()
        || p.operation.trim().is_empty()
        || !id(p.sensor)
        || !(1..=SAFE).contains(&p.cost)
    {
        return Err(InvalidPrior);
    }
    let mut left = MAX_BYTES;
    let keys = p
        .slots
        .iter()
        .enumerate()
        .map(|(i, s)| {
            if !id(s.id)
                || !id(s.ticket)
                || !id(s.attempt)
                || s.initial.is_empty()
                || p.slots[..i]
                    .iter()
                    .any(|a| a.id == s.id || a.ticket == s.ticket || a.attempt == s.attempt)
            {
                return Err(InvalidPrior);
            }
            digest((p.root, i, s), &mut left)
        })
        .collect::<Result<Box<[_]>>>()?;
    let mut by_key = (0..keys.len()).collect::<Box<[_]>>();
    by_key.sort_unstable_by(|&i, &j| keys[i].cmp(&keys[j]));
    if by_key.windows(2).any(|w| keys[w[0]] == keys[w[1]]) {
        return Err(InvalidPrior);
    }
    Ok(Frozen {
        layout,
        prior: p,
        keys,
        by_key,
    })
}

/// This serializer is for independent capture. Never use a digest regenerated
/// from the submission as the approved close.
pub fn log_pin(root: &str, events: &[Event<'_>]) -> Result<Box<str>> {
    if events.len() > MAX_EVENTS {
        return Err(Limit);
    }
    if !valid_pin(root) {
        return Err(InvalidPrior);
    }
    let mut left = MAX_BYTES;
    digest((root, "closed", events), &mut left)
}

// The independent registrar owns the publication, offer, message and their
// ordered receipt digests. The tap and execution are supplied separately.
impl Frozen<'_> {
    pub fn keys(&self) -> &[Box<str>] {
        &self.keys
    }
    fn matches_origin(
        &self,
        key: &str,
        x: Execution<'_>,
        t: Tap<'_>,
        a: Receipt<'_>,
        left: &mut usize,
    ) -> Result<bool> {
        #[derive(Serialize)]
        struct Operation<'a> {
            key: &'a str,
            operation: &'a str,
            stage: &'a str,
            span: [usize; 2],
            before: &'a str,
            after: &'a str,
        }
        #[derive(Serialize)]
        struct Readback<'a> {
            key: &'a str,
            sensor: &'a str,
            kind: &'a str,
            bytes: &'a [u8],
        }
        let (audit, effect) = match self.layout {
            Layout::StageFirst => (
                digest((key, "execution", x), left)?,
                digest((key, "raw", t), left)?,
            ),
            Layout::OperationFirst => {
                let op = Operation {
                    key,
                    operation: x.operation,
                    stage: x.stage,
                    span: x.span,
                    before: x.before,
                    after: x.after,
                };
                let raw = Readback {
                    key,
                    sensor: t.sensor,
                    kind: t.kind,
                    bytes: t.bytes,
                };
                (
                    digest((key, "execution", op), left)?,
                    digest((key, "raw", raw), left)?,
                )
            }
        };
        Ok(audit.as_ref() == a.audit && effect.as_ref() == a.effect)
    }
    fn registered(
        &self,
        i: usize,
        a: Receipt<'_>,
        r: Submitted<'_>,
        left: &mut usize,
    ) -> Result<()> {
        let key = self.keys[i].as_ref();
        let slot = self.prior.slots[i];
        if a.key != key
            || a.ticket != slot.ticket
            || a.charged != self.prior.cost
            || a.observed.len() != 1
            || ![
                a.publication,
                a.offered,
                a.account,
                a.audit,
                a.message,
                a.effect,
                a.observed[0],
                a.source_pin,
                a.commit,
            ]
            .iter()
            .all(|x| valid_pin(x))
            || digest((key, "debit", (a.ticket, a.charged)), left)?.as_ref() != a.account
            || digest(
                (
                    key,
                    "committed",
                    (
                        a.publication,
                        a.offered,
                        a.account,
                        a.audit,
                        a.message,
                        a.effect,
                        a.observed,
                        a.source_pin,
                    ),
                ),
                left,
            )?
            .as_ref()
                != a.commit
        {
            return Err(ReceiptMismatch(i));
        }
        let x = r.execution;
        let t = r.tap;
        if r.key != key
            || x.key != key
            || t.key != key
            || t.kind != "observed"
            || x.stage != "executed"
            || t.sensor != self.prior.sensor
            || x.operation != self.prior.operation
            || t.bytes.len() != slot.initial.len()
            || x.span[0] >= x.span[1]
            || x.span[1] > t.bytes.len()
            || digest(slot.initial, left)?.as_ref() != x.before
            || digest(t.bytes, left)?.as_ref() != x.after
            || !self.matches_origin(key, x, t, a, left)?
        {
            return Err(SubmittedMismatch(i));
        }
        Ok(())
    }

    /// Authenticate the entire log before reading its decisions. There is
    /// no early success at the last expected commit. Later starts count.
    pub fn check(
        &self,
        receipts: &[Receipt<'_>],
        submitted: &[Submitted<'_>],
        events: &[Event<'_>],
        close_pin: Option<&str>,
    ) -> Result<Checked> {
        let approved = close_pin.ok_or(Open)?;
        if !valid_pin(approved) || log_pin(self.prior.root, events)?.as_ref() != approved {
            return Err(CloseMismatch);
        }
        let n = self.keys.len();
        if receipts.len() != n || submitted.len() != n {
            return Err(Incomplete);
        }
        let mut left = MAX_BYTES;
        for i in 0..n {
            self.registered(i, receipts[i], submitted[i], &mut left)?;
        }
        #[derive(Clone, Copy, Default)]
        struct State<'a> {
            stage: usize,
            exec: Option<&'a str>,
            delivered: bool,
        }
        let mut slots = [State::default(); MAX_SLOTS];
        let mut deliveries = 0usize;
        use Kind::*;
        let order = [Ack, Charged, Start, Done, Tap, Report, Commit];
        for (index, e) in events.iter().enumerate() {
            if e.sequence != index || !valid_pin(e.key) {
                return Err(Order(index));
            }
            let pos = self
                .by_key
                .binary_search_by(|&i| self.keys[i].as_ref().cmp(e.key))
                .map_err(|_| Order(index))?;
            let i = self.by_key[pos];
            let a = receipts[i];
            let state = slots[i];
            if e.kind == Delivery {
                if e.exec.is_none() || e.destination.is_none() {
                    return Err(DeliveryUnfixed(index));
                }
                if state.stage < 5 || e.exec != state.exec || e.value != a.effect {
                    return Err(WrongDelivery(index));
                }
                if e.destination != Some(e.key) {
                    return Err(WrongDelivery(index));
                }
                slots[i].delivered = true;
                deliveries += 1;
                continue;
            }
            if e.destination.is_some() {
                return Err(Order(index));
            }
            if e.kind == Start && state.exec.is_some() {
                return Err(DuplicateExecution(index));
            }
            if order.get(state.stage) != Some(&e.kind) {
                return Err(Order(index));
            }
            if e.kind == Start {
                let exec = e.exec.filter(|s| id(s)).ok_or(ExecutionId(index))?;
                if slots[..n].iter().any(|s| s.exec == Some(exec)) {
                    return Err(ExecutionId(index));
                }
                slots[i].exec = Some(exec);
            }
            if e.exec != slots[i].exec {
                return Err(WrongExecution(index));
            }
            if e.kind == Report && !state.delivered {
                return Err(DeliveryUnfixed(index));
            }
            let expected = [
                a.publication,
                a.account,
                self.prior.operation,
                a.audit,
                a.effect,
                a.message,
                a.commit,
            ][state.stage];
            if e.value != expected {
                return Err(Origin(index));
            }
            slots[i].stage += 1;
        }
        if slots[..n].iter().any(|s| s.stage != order.len()) {
            return Err(Incomplete);
        }
        Ok(Checked {
            executions: n,
            deliveries,
            events: events.len(),
        })
    }
}
