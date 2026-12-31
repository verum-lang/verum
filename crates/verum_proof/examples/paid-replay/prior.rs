//! A pre-observation roster and its predictions have their own external pin.
//! A later approval selects the precise suffix and cites the intact roster.
use super::{
    Approved, Context, Name, Object, Reject, Result, Rows, core, hash, object, read_frame, readers,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{ffi::OsStr, fs::File};
use verum_proof::{
    paid_prior::{self, Failure, Outcome},
    paid_readers,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Link {
    prior_blake3: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Forecast {
    id: Name,
    signal: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Prior {
    profile: Name,
    checker: Name,
    context: Object<Context>,
    goal: Object<readers::Goal>,
    predictions: Rows<Object<Forecast>, 128>,
}

pub(super) fn load(path: &OsStr, pin: &OsStr, reply: &mut Value) -> Result<Option<Prior>> {
    let pin = pin.to_str().ok_or(Reject::Malformed)?;
    hash(pin)?;
    let bytes = read_frame(
        File::open(path).map_err(|_| Reject::Io)?,
        reply,
        "prior_blake3",
    )?;
    if reply["prior_blake3"] != pin {
        reply["reason"] = json!("prior_mismatch");
        return Ok(None);
    }
    let p: Prior = object(&bytes)?;
    if reply["profile"] != p.profile.as_ref() {
        return Err(Reject::ProfileMismatch);
    }
    if reply["checker"] != p.checker.as_ref() {
        return Err(Reject::CheckerMismatch);
    }
    p.goal.0.validate()?;
    if p.goal.0.claim()?.is_some() {
        return Err(Reject::InvalidScope);
    }
    p.predictions.get()?;
    Ok(Some(p))
}

impl Prior {
    pub(super) fn bind(&self, a: &Approved, link: &Link, reply: &mut Value) -> Result<bool> {
        hash(&link.prior_blake3)?;
        if reply["prior_blake3"] != link.prior_blake3.as_ref() {
            reply["reason"] = json!("prior_link_mismatch");
        } else if self.context.0.fields() != a.context.0.fields() {
            reply["reason"] = json!("prior_context_mismatch");
        } else {
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn replay(
        &self,
        approval: core::Approval<'_>,
        evidence: core::Evidence<'_>,
        reply: &mut Value,
    ) -> Result<()> {
        let predictions: Box<[_]> = self
            .predictions
            .get()?
            .iter()
            .map(|p| paid_prior::Prediction {
                id: &p.0.id,
                signal: &p.0.signal,
            })
            .collect();
        readers::with_scope(&self.goal.0, approval, |goal| {
            let outcome = match paid_prior::classify(goal, &predictions, evidence) {
                Err(error) => return reject(reply, error),
                Ok(outcome) => outcome,
            };
            reply["source_binding"] = json!("checked");
            reply["projection"] = json!("checked");
            match outcome {
                Outcome::Measured {
                    candidates,
                    survivors,
                } => {
                    let paid_readers::Goal::Closed(scope) = goal else {
                        reply["reason"] = json!("open");
                        return;
                    };
                    let sites:Box<[_]>=scope.candidates.iter().enumerate().filter(|(i,_)|candidates & (1u128 << i)!=0)
                        .map(|(index,c)|json!({"index":index,"start":c.address.start,"end":c.address.end})).collect();
                    let kept: Box<[_]> = predictions
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| survivors & (1u128 << i) != 0)
                        .map(|(i, _)| i)
                        .collect();
                    reply["outcome"] = json!("measured");
                    reply["signal"] = json!(approval.signal);
                    reply["sites"] = json!(sites);
                    reply["prediction_status"] = json!(if kept.is_empty() {
                        "all_refuted"
                    } else {
                        "consistent"
                    });
                    reply["survivors"] = json!(kept);
                }
                Outcome::NoCopy | Outcome::FrameExcluded => {
                    reply["outcome"] = json!("unmeasured");
                    reply["basis"] = json!(if outcome == Outcome::NoCopy {
                        "no_copy"
                    } else {
                        "frame_excluded"
                    });
                    reply["prediction_status"] = json!("unchanged");
                }
            }
        })
    }
}

fn reject(reply: &mut Value, err: Failure) {
    let (reason, reader) = match err {
        Failure::Readers(err) => return readers::failure(reply, err),
        Failure::IncompleteDomain(i) => ("incomplete_domain", Some(i)),
        Failure::InvalidDomain(i) => ("invalid_domain", Some(i)),
        Failure::PredictionId(i) => ("prediction_id", Some(i)),
        Failure::PredictionCount => ("prediction_count", None),
        Failure::InvalidPrediction(i) => ("invalid_prediction", Some(i)),
    };
    if let Some(reader) = reader {
        reply["reader"] = json!(reader);
    }
    reply["reason"] = json!(reason);
}
