//! Finite reader-specific scope for paid-replay. Source receipt verification
//! and the strict framing of approval and evidence belong to the parent.
use super::{Frame, Name, Object, Reject, Result, Rows, Span, core, nullable, reason};
use serde::Deserialize;
use serde_json::{Value, json};
use verum_proof::paid_readers::{self as readers, Finding, Verdict};

const WIDTH: usize = u128::BITS as usize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Candidate {
    address: Object<Span>,
    signal: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reader {
    id: Name,
    #[serde(deserialize_with = "nullable")]
    allowed: Option<Rows<Name, WIDTH>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "snake_case")]
enum Claim {
    NoCopy {},
    Unique { address: Object<Span> },
    Ambiguous { indices: Rows<usize, WIDTH> },
    ReaderExcluded { reader: usize },
    FrameExcluded {},
}

impl Claim {
    fn finding(&self, candidates: &[Object<Candidate>], readers: usize) -> Result<Finding> {
        match self {
            Self::NoCopy {} => Ok(Finding::NoCopy),
            Self::FrameExcluded {} => Ok(Finding::FrameExcluded),
            Self::ReaderExcluded { reader } if *reader < readers => {
                Ok(Finding::ReaderExcluded(*reader))
            }
            Self::Unique { address } => {
                let span = address.0.range();
                if !candidates.iter().any(|c| c.0.address.0.range() == span) {
                    return Err(Reject::InvalidScope);
                }
                Ok(Finding::Unique(span))
            }
            Self::Ambiguous { indices } => {
                let list = indices.get()?;
                if list.len() < 2
                    || list.windows(2).any(|pair| pair[0] >= pair[1])
                    || list.iter().any(|&i| i >= candidates.len())
                {
                    return Err(Reject::InvalidScope);
                }
                Ok(Finding::Ambiguous(
                    list.iter().fold(0u128, |m, &i| m | (1u128 << i)),
                ))
            }
            _ => Err(Reject::InvalidScope),
        }
    }
}

impl Reader {
    fn signals(&self) -> Result<Option<Box<[&str]>>> {
        match &self.allowed {
            None => Ok(None),
            Some(items) => Ok(Some(items.get()?.iter().map(|s| s.as_ref()).collect())),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Goal {
    scope: Name,
    expected: Object<Frame>,
    tail: Name,
    candidates: Rows<Object<Candidate>, WIDTH>,
    readers: Rows<Object<Reader>, WIDTH>,
    #[serde(deserialize_with = "nullable")]
    claim: Option<Object<Claim>>,
}

impl Goal {
    fn tail(&self) -> Result<readers::Tail> {
        match self.tail.as_ref() {
            "exact" => Ok(readers::Tail::Exact),
            "optional_ascii_space" => Ok(readers::Tail::OptionalAsciiSpace),
            _ => Err(Reject::Unsupported),
        }
    }

    pub(super) fn claim(&self) -> Result<Option<Finding>> {
        let candidates = self.candidates.get()?;
        let n = self.readers.get()?.len();
        self.claim
            .as_ref()
            .map(|c| c.0.finding(candidates, n))
            .transpose()
    }

    /// Validate the bounded wire and claim before the caller consumes stdin.
    /// The library still owns semantic validation and all classification.
    pub(super) fn validate(&self) -> Result<()> {
        if !matches!(self.scope.as_ref(), "closed" | "open" | "universal") {
            return Err(Reject::Malformed);
        }
        self.tail()?;
        let _ = self.claim()?;
        for reader in self.readers.get()? {
            if let Some(menu) = &reader.0.allowed {
                menu.get()?;
            }
        }
        Ok(())
    }
}

pub(super) fn failure(reply: &mut Value, why: readers::Failure) {
    use readers::Failure::*;
    let code = match why {
        Open => "open",
        MissingMenu(i) => {
            reply["reader"] = json!(i);
            "missing_menu"
        }
        InvalidInventory => "invalid_inventory",
        Unsupported => "unsupported",
        ResourceExhausted => "resource_exhausted",
        Source(error) => reason(error),
        NoProjection(row) => {
            reply["source_binding"] = json!("checked");
            reply["projection"] = json!("not_applicable");
            let record = match row {
                core::Outcome::Unmeasured => {
                    reply["projection"] = json!("unmeasured");
                    "received_unmeasured"
                }
                core::Outcome::Missing => "missing",
                core::Outcome::Loss => "loss",
                core::Outcome::Empty => "empty",
                core::Outcome::Projected => "projected",
            };
            reply["record"] = json!(record);
            if row == core::Outcome::Unmeasured {
                "unseen_frame"
            } else {
                "no_projection"
            }
        }
    };
    reply["reason"] = json!(code);
}

fn report(reply: &mut Value, actual: Finding, refuted: bool) {
    let status = match actual {
        Finding::NoCopy => "no_copy",
        Finding::Unique(span) => {
            reply["address"] = json!({"start":span.start,"end":span.end});
            "unique"
        }
        Finding::Ambiguous(mask) => {
            let indices: Box<[_]> = (0..WIDTH).filter(|&i| mask & (1u128 << i) != 0).collect();
            reply["indices"] = json!(indices);
            "ambiguous"
        }
        Finding::ReaderExcluded(i) => {
            reply["reader"] = json!(i);
            "reader_excluded"
        }
        Finding::FrameExcluded => "frame_excluded",
    };
    reply["source_binding"] = json!("checked");
    reply["record"] = json!("projected");
    reply["projection"] = json!("checked");
    reply["actual"] = json!(status);
    reply["outcome"] = json!(if refuted { "refuted" } else { status });
}

pub(super) fn with_scope(
    goal: &Goal,
    approval: core::Approval<'_>,
    run: impl FnOnce(readers::Goal<'_>),
) -> Result<()> {
    let candidates: Box<[_]> = goal
        .candidates
        .get()?
        .iter()
        .map(|c| readers::Candidate {
            address: c.0.address.0.range(),
            signal: &c.0.signal,
        })
        .collect();
    let roster = goal.readers.get()?;
    let menus = roster
        .iter()
        .map(|r| r.0.signals())
        .collect::<Result<Box<[_]>>>()?;
    let live: Box<[_]> = roster
        .iter()
        .zip(menus.iter())
        .map(|(r, menu)| readers::Reader {
            id: &r.0.id,
            allowed: menu.as_deref(),
        })
        .collect();
    let fixed = match goal.scope.as_ref() {
        "closed" => readers::Goal::Closed(readers::Scope {
            suffix: approval,
            expected: core::Frame {
                before: &goal.expected.0.before,
                after: &goal.expected.0.after,
            },
            tail: goal.tail()?,
            candidates: &candidates,
            readers: &live,
        }),
        "open" => readers::Goal::Open,
        "universal" => readers::Goal::Universal,
        _ => return Err(Reject::Malformed),
    };
    run(fixed);
    Ok(())
}

pub(super) fn replay(
    goal: &Goal,
    approval: core::Approval<'_>,
    evidence: core::Evidence<'_>,
    reply: &mut Value,
) -> Result<()> {
    reply["outcome"] = json!("unknown");
    reply["decision"] = Value::Null;
    goal.validate()?;
    let claim = goal.claim()?;
    with_scope(goal, approval, |fixed| match claim {
        None => match readers::classify(fixed, evidence) {
            Ok(actual) => report(reply, actual, false),
            Err(why) => failure(reply, why),
        },
        Some(claim) => match readers::check(fixed, evidence, claim) {
            Ok(Verdict::Confirmed(actual)) => report(reply, actual, false),
            Ok(Verdict::Refuted { actual }) => report(reply, actual, true),
            Err(why) => failure(reply, why),
        },
    })
}
