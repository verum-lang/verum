use super::{Name, Object, Reject, Result, Rows, Submission, core, nullable, reason};
use serde::Deserialize;
use serde_json::{Value, json};
use verum_proof::paid_lifecycle as life;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Goal {
    pub(super) trace_blake3: Name,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Transcript {
    row: Object<Submission>,
    end: Name,
    events: Rows<Object<Callback>, 4>,
}
// Every Read and every committed Record requires the reply key. Absence
// must not deserialize as a null reply. No charge or decision field exists.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "snake_case")]
enum Callback {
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
        #[serde(deserialize_with = "nullable")]
        reply: Option<Name>,
    },
    Record {
        pin: Name,
        probe: Name,
        #[serde(deserialize_with = "nullable")]
        reply: Option<Name>,
    },
}

impl Callback {
    fn event(&self) -> life::Event<'_> {
        match self {
            Self::Publish { pin, probe } => life::Event::Publish { pin, probe },
            Self::Ack { pin } => life::Event::Ack { pin },
            Self::Read { pin, probe, reply } => life::Event::Read(life::Reply {
                pin,
                probe,
                raw: reply.as_deref(),
            }),
            Self::Record { pin, probe, reply } => life::Event::Record(life::Reply {
                pin,
                probe,
                raw: reply.as_deref(),
            }),
        }
    }
}

pub(super) fn replay(
    digest: [u8; 32],
    suffix: core::Approval<'_>,
    source: &str,
    t: Transcript,
    reply: &mut Value,
) -> Result<()> {
    let end = match t.end.as_ref() {
        "closed" => life::End::Closed,
        "interrupted" => life::End::Interrupted,
        "open" => life::End::Open,
        _ => return Err(Reject::Malformed),
    };
    let events: Box<[_]> = t.events.get()?.iter().map(|item| item.0.event()).collect();
    let approval = life::Approval {
        suffix,
        trace_blake3: digest,
    };
    let trace = life::Trace {
        events: &events,
        end,
    };
    use life::{Failure::*, Outcome};
    match life::check(approval, t.row.0.evidence(source), trace) {
        Ok(Outcome::NoDelivery) => {
            reply["outcome"] = json!("closed_empty");
            reply["record"] = json!("missing");
        }
        Ok(Outcome::Recorded(row)) => {
            reply["journal"] = json!("recorded");
            reply["record"] = json!(match row {
                core::Outcome::Loss => "loss",
                core::Outcome::Empty => "empty",
                core::Outcome::Projected => "projected",
                core::Outcome::Unmeasured => "received_unmeasured",
                core::Outcome::Missing => return Err(Reject::Incomplete),
            });
            if row == core::Outcome::Unmeasured {
                reply["reason"] = json!("unseen_frame");
            } else {
                reply["outcome"] = json!("recorded");
            }
        }
        Err(err) => {
            reply["reason"] = json!(match err {
                Order(i) | Pin(i) | Probe(i) => {
                    reply["event"] = json!(i);
                    match err {
                        Order(_) => "event_order",
                        Pin(_) => "event_pin",
                        _ => "event_probe",
                    }
                }
                Source(failure) => reason(failure),
                ResourceExhausted => "resource_exhausted",
                TraceMismatch => "trace_mismatch",
                ChangedReply => "changed_reply",
                JournalMismatch => "journal_mismatch",
                BeforePublish => "before_publish",
                BeforeAck => "before_ack",
                BeforeRead => "before_read",
                AfterRead => "after_read",
                Open => "open",
            });
        }
    }
    Ok(())
}
