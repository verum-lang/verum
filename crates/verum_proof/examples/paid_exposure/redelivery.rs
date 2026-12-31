//! GST redelivery. Exact receiver P/E are separate from the independently
//! retained source ledger. The receiver is never credited with proving the
//! number of executions, and a close pin cannot be inferred from its rows.
use super::{
    Event, Evidence, MAX_EVENTS, MAX_SLOTS, Name, Object, Receipt, Reject, Result, Rows, Slot,
    Submitted, check, check_identity, decode, failure, frame, model, nullable, object, pin,
};
use serde::{Deserialize, Serialize, de::IgnoredAny};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{ffi::OsStr, fs::File, io};
use verum_proof::{paid_attempts as attempts, paid_lifecycle as life, paid_suffix as suffix};

fn attempts_id() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum paid attempts checker v1");
    h.update(suffix::checker_identity().as_bytes());
    for item in [
        attempts::PROFILE,
        life::PROFILE,
        include_str!("../paid-attempts.rs"),
        include_str!("../credit_wire/mod.rs"),
        include_str!("../graph_replay/wire.rs"),
        include_str!("../../src/paid_attempts.rs"),
        include_str!("../../src/paid_lifecycle.rs"),
    ] {
        h.update(&(item.len() as u64).to_le_bytes());
        h.update(item.as_bytes());
    }
    h.finalize()
}
pub(super) fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum GST source redelivery v1");
    h.update(attempts_id().as_bytes());
    for item in [
        model::REDELIVERY_PROFILE,
        include_str!("redelivery.rs"),
        include_str!("../paid-exposure.rs"),
        include_str!("../../src/paid_exposure.rs"),
    ] {
        h.update(&(item.len() as u64).to_le_bytes());
        h.update(item.as_bytes());
    }
    json!({"profile":model::REDELIVERY_PROFILE,"checker":h.finalize().to_hex().as_str()})
}
fn sha(bytes: &[u8]) -> Box<str> {
    Sha256::digest(bytes)
        .iter()
        .flat_map(|&n| {
            let h = b"0123456789abcdef";
            [
                char::from(h[(n >> 4) as usize]),
                char::from(h[(n & 15) as usize]),
            ]
        })
        .collect()
}
fn id(v: impl Serialize) -> Result<Box<str>> {
    Ok(sha(&serde_json::to_vec(&v).map_err(|_| Reject::Malformed)?))
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    slots: Rows<Object<Slot>, MAX_SLOTS>,
    operation: Name,
    publication: Object<Publication>,
    // Pinned as part of exact plan bytes. This profile does not re-run
    // the learner, verify its cuts, or authorize an offer or a charge.
    request: Object<Request>,
    #[serde(rename = "training")]
    _training: IgnoredAny,
    prefix: Object<Prefix>,
    #[serde(rename = "questionStart")]
    question_start: usize,
    #[serde(rename = "priorPin")]
    _prior_pin: Name,
    #[serde(rename = "outcomeSensor")]
    sensor: Name,
    #[serde(rename = "attemptPrior")]
    attempt_prior: Name,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prefix {
    owner: Name,
    text: Name,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Publication {
    session: Name,
    pin: Name,
    probe: Name,
    cost: u64,
    predictions: Rows<Object<Prediction>, 4096>,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Prediction {
    world: Name,
    observation: Name,
    decision: Name,
}
#[derive(Serialize)]
struct Published<'a> {
    session: &'a str,
    pin: &'a str,
    probe: &'a str,
    cost: u64,
    predictions: &'a [&'a Prediction],
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    #[serde(rename = "history")]
    _history: IgnoredAny,
    #[serde(rename = "target")]
    _target: IgnoredAny,
    session: Object<Session>,
    synthesize: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Session {
    offers: Rows<Object<Offer>, 4096>,
    budget: u64,
    journal: Rows<IgnoredAny, 1>,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Offer {
    id: Name,
    owner: Name,
    text: Name,
    question: Name,
    cost: u64,
    available: bool,
}
impl Plan {
    fn offer(&self) -> Result<&Offer> {
        let session = &self.request.0.session.0;
        let p = &self.publication.0;
        let mut offers = session
            .offers
            .get()?
            .iter()
            .map(|x| &x.0)
            .filter(|o| o.id == p.probe);
        let offer = offers.next().ok_or(Reject::InputMismatch)?;
        if offers.next().is_some()
            || !session.journal.get()?.is_empty()
            || offer.owner == self.sensor
            || !offer.available
            || offer.cost != p.cost
            || p.cost > session.budget
            || session.budget > 9_007_199_254_740_991
            || p.predictions.get()?.is_empty()
            || p.session.trim().is_empty()
        {
            return Err(Reject::InputMismatch);
        }
        Ok(offer)
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prior {
    profile: Name,
    checker: Name,
    run: Object<Run>,
    attempts: Rows<Object<Attempt>, MAX_SLOTS>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Run {
    sender: Name,
    instance: Name,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Attempt {
    key: Name,
    cost: u64,
    context: Object<Context>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Context {
    pin: Name,
    probe: Name,
    owner: Name,
    fact: Name,
    question: Name,
    question_start: usize,
    synthesize: bool,
}
impl Context {
    fn fields(&self) -> suffix::Context<'_> {
        suffix::Context {
            owner: &self.owner,
            probe: &self.probe,
            pin: &self.pin,
            fact: &self.fact,
            question: &self.question,
            question_start: self.question_start,
            synthesize: self.synthesize,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Ledger {
    profile: Name,
    checker: Name,
    root: Name,
    prior_blake3: Name,
    receiver_sha256: Name,
    receipts: Rows<Object<Receipt>, MAX_SLOTS>,
    submitted: Rows<Object<Submitted>, MAX_SLOTS>,
    events: Rows<Object<Event>, MAX_EVENTS>,
    #[serde(deserialize_with = "nullable")]
    closed_pin: Option<Name>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receiver {
    run: Object<Run>,
    events: Rows<Object<Callback>, 640>,
    claims: Rows<Object<Claim>, MAX_SLOTS>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Callback {
    ordinal: usize,
    key: Name,
    action: Object<Action>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "snake_case")]
enum Action {
    Publish {
        pin: Name,
        probe: Name,
    },
    Ack {
        pin: Name,
    },
    Read {
        pin: Name,
        probe: Name,
        reply: Name,
    },
    Record {
        pin: Name,
        probe: Name,
        reply: Name,
    },
    Commit {
        id: Name,
        cost: u64,
        observed_sha256: Name,
        source_pin_sha256: Name,
    },
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    key: Name,
    commit: Name,
    source: Name,
    row: Object<Row>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    context: Object<Context>,
    record: Object<Received>,
    // Bound by the independently retained SHA-256 of the receiver.
    // The projection itself belongs to paid-attempts.
    #[serde(rename = "raw_bytes")]
    _raw: IgnoredAny,
    #[serde(rename = "observation_bytes")]
    _observation: IgnoredAny,
    #[serde(rename = "signal")]
    _signal: IgnoredAny,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Received {
    kind: Name,
    reply: Name,
}

// Exact JSON.stringify order from the source. No object key sorting.
#[derive(Serialize)]
struct Entry<'a> {
    pin: &'a str,
    probe: &'a str,
    reply: &'a str,
}
#[derive(Serialize)]
struct Origin<'a> {
    owner: &'a str,
    text: &'a str,
    #[serde(rename = "questionStart")]
    question_start: usize,
}
#[derive(Serialize)]
struct Paid<'a> {
    key: &'a str,
    entry: Entry<'a>,
    observed: &'a str,
    #[serde(rename = "sourcePin")]
    source_pin: &'a str,
    origin: Origin<'a>,
}

// Map receiver attempts to the original plan in order. The source event ID
// and the receiver callback index are deliberately unrelated namespaces.
fn receiver(plan: &Plan, prior: &Prior, ledger: &Ledger, actual: &Receiver) -> Result<bool> {
    let rows = ledger.receipts.get()?;
    let claims = actual.claims.get()?;
    let events = actual.events.get()?;
    let slots = plan.slots.get()?;
    let offer = plan.offer()?;
    let publication = &plan.publication.0;
    let predictions = publication
        .predictions
        .get()?
        .iter()
        .map(|x| &x.0)
        .collect::<Box<[_]>>();
    let published = Published {
        session: &publication.session,
        pin: &publication.pin,
        probe: &publication.probe,
        cost: publication.cost,
        predictions: &predictions,
    };
    let payload = serde_json::to_vec(&(&published, offer)).map_err(|_| Reject::Malformed)?;
    if payload.len().saturating_mul(slots.len()) > super::MAX_BYTES {
        return Err(Reject::ResourceExhausted);
    }
    if actual.run.0.sender != prior.run.0.sender
        || actual.run.0.instance != prior.run.0.instance
        || slots.len() != rows.len()
        || claims.len() != slots.len()
        || events.len() != 5 * slots.len()
    {
        return Ok(false);
    }
    for (i, Object(a)) in prior.attempts.get()?.iter().enumerate() {
        let c = a.context.0.fields();
        let claim = &claims[i].0;
        let row = &claim.row.0;
        let s = &slots[i].0;
        let receipt = &rows[i].0;
        let raw = &row.record.0.reply;
        let ack = &events[5 * i..5 * i + 5];
        if claim.key != a.key
            || claim.commit != s.id
            || c != row.context.0.fields()
            || row.record.0.kind.as_ref() != "received"
            || claim.source.strip_prefix(plan.prefix.0.text.as_ref()) != Some(raw.as_ref())
            || ack
                .iter()
                .enumerate()
                .any(|(j, Object(t))| t.ordinal != i * 5 + j + 1 || t.key != a.key)
        {
            return Ok(false);
        }
        let observed = id((c.pin, c.probe, raw))?;
        let source_pin = id((
            "gst.paid-source/1",
            &observed,
            c.owner,
            &claim.source,
            c.question_start,
            c.synthesize,
        ))?;
        let paid = Paid {
            key: &receipt.key,
            entry: Entry {
                pin: c.pin,
                probe: c.probe,
                reply: raw,
            },
            observed: &observed,
            source_pin: &source_pin,
            origin: Origin {
                owner: c.owner,
                text: &claim.source,
                question_start: c.question_start,
            },
        };
        if receipt.publication != id((&receipt.key, "publish", &published))?
            || receipt.offered != id((&receipt.key, "read", offer))?
            || receipt.observed[0] != observed
            || receipt.source_pin != source_pin
            || receipt.message != id((&receipt.key, "reply", paid))?
        {
            return Ok(false);
        }
        for (j, Object(t)) in ack.iter().enumerate() {
            let good = match (j, &t.action.0) {
                (0, Action::Publish { pin, probe }) => {
                    pin.as_ref() == c.pin && probe.as_ref() == c.probe
                }
                (1, Action::Ack { pin }) => pin.as_ref() == c.pin,
                (2, Action::Read { pin, probe, reply })
                | (3, Action::Record { pin, probe, reply }) => {
                    pin.as_ref() == c.pin && probe.as_ref() == c.probe && reply == raw
                }
                (
                    4,
                    Action::Commit {
                        id,
                        cost,
                        observed_sha256,
                        source_pin_sha256,
                    },
                ) => {
                    id == &s.id
                        && *cost == a.cost
                        && observed_sha256 == &observed
                        && source_pin_sha256 == &source_pin
                }
                _ => false,
            };
            if !good {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub(super) fn run(
    path: &OsStr,
    root: &OsStr,
    p: &OsStr,
    pp: &OsStr,
    after: Option<(&OsStr, &OsStr)>,
    r: &mut Value,
) -> Result<()> {
    r["stage"] = json!("plan");
    let root = pin(root)?;
    let raw = frame(File::open(path).map_err(|_| Reject::Io)?, &mut None)?;
    let actual = sha(&raw);
    r["root"] = json!(actual);
    if actual.as_ref() != root {
        return Err(Reject::ApprovalMismatch);
    }
    let plan: Plan = object(&raw)?;
    let ppin = pin(pp)?;
    r["stage"] = json!("prior");
    let mut digest = None;
    let raw = frame(File::open(p).map_err(|_| Reject::Io)?, &mut digest)?;
    r["prior_blake3"] = json!(digest);
    r["prior_sha256"] = json!(sha(&raw));
    if digest.as_deref() != Some(ppin) || r["prior_sha256"] != plan.attempt_prior.as_ref() {
        return Err(Reject::ApprovalMismatch);
    }
    let prior: Prior = object(&raw)?;
    if prior.profile.as_ref() != attempts::PROFILE {
        return Err(Reject::ProfileMismatch);
    }
    if prior.checker.as_ref() != attempts_id().to_hex().as_str() {
        return Err(Reject::CheckerMismatch);
    }
    let slots = plan
        .slots
        .get()?
        .iter()
        .map(|Object(s)| {
            Ok(model::Slot {
                id: &s.id,
                attempt: &s.attempt,
                ticket: &s.ticket,
                initial: s.initial.get()?,
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    let pubn = &plan.publication.0;
    let offer = plan.offer()?;
    let attempts = prior
        .attempts
        .get()?
        .iter()
        .map(|Object(a)| attempts::Attempt {
            key: &a.key,
            cost: a.cost,
            context: a.context.0.fields(),
        })
        .collect::<Box<[_]>>();
    let session = attempts::Run {
        sender: &prior.run.0.sender,
        instance: &prior.run.0.instance,
    };
    if attempts.len() != slots.len() || attempts::freeze(session, &attempts).is_err() {
        r["reason"] = json!("prior_mismatch");
        return Ok(());
    }
    for (a, s) in attempts.iter().zip(slots.iter()) {
        let c = a.context;
        if a.key != s.attempt
            || a.cost != pubn.cost
            || c.pin != pubn.pin.as_ref()
            || c.probe != pubn.probe.as_ref()
            || c.owner != plan.prefix.0.owner.as_ref()
            || c.owner != offer.owner.as_ref()
            || c.fact != offer.text.as_ref()
            || c.question != offer.question.as_ref()
            || c.synthesize != plan.request.0.synthesize
            || c.question_start != plan.question_start
            || c.question_start != c.fact.encode_utf16().count() + 1
            || plan
                .prefix
                .0
                .text
                .strip_prefix(c.fact)
                .and_then(|s| s.strip_prefix(' '))
                != Some(c.question)
        {
            r["reason"] = json!("prior_mismatch");
            return Ok(());
        }
    }
    let frozen = match model::freeze_redelivery(model::Prior {
        root,
        operation: &plan.operation,
        cost: pubn.cost,
        sensor: &plan.sensor,
        slots: &slots,
    }) {
        Ok(x) => x,
        Err(f) => {
            failure(r, f);
            return Ok(());
        }
    };
    let Some((j, jpin)) = after else {
        r["outcome"] = json!("frozen");
        r["keys"] = json!(frozen.keys());
        return Ok(());
    };
    r["stage"] = json!("journal");
    let j: Ledger = decode(
        File::open(j).map_err(|_| Reject::Io)?,
        Some(pin(jpin)?),
        &mut r["journal_blake3"],
    )?;
    check_identity(&j.profile, &j.checker, r)?;
    if j.root.as_ref() != root || j.prior_blake3.as_ref() != ppin {
        r["reason"] = json!("prior_mismatch");
        return Ok(());
    }
    r["stage"] = json!("receiver");
    let raw = frame(io::stdin().lock(), &mut None)?;
    r["receiver_sha256"] = json!(sha(&raw));
    if r["receiver_sha256"] != j.receiver_sha256.as_ref() {
        r["reason"] = json!("receiver_mismatch");
        return Ok(());
    }
    let evidence: Receiver = object(&raw)?;
    if !receiver(&plan, &prior, &j, &evidence)? {
        r["reason"] = json!("receiver_mismatch");
        return Ok(());
    }
    check(
        &frozen,
        j.receipts.get()?,
        Evidence {
            submitted: j.submitted,
            events: j.events,
        },
        j.closed_pin.as_deref(),
        r,
    )
}
