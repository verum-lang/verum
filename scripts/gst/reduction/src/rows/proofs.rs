//! The inputs here are reviewed, closed source declarations. Pin the
//! complete statement independently of any term supplied by a worker.
use crate::{Error, Pair, Result, digest};
use verum_proof::admission::{Judgment, ReplayOutcome};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleInput, ModuleRequest},
    sha256,
};

pub(super) struct Rules {
    pub live: Judgment,
    pub positive: Judgment,
    pub negative: Judgment,
}

impl Rules {
    pub fn load(pair: &Pair) -> Result<Self> {
        Ok(Self {
            live: rule(
                pair,
                "live_iff",
                include_str!("live_iff.vr"),
                "c9111345bc44da6e5f3f424cd779fa3c9fffdf8a4140430f1269dc333c9f4938",
            )?,
            positive: rule(
                pair,
                "true_row",
                include_str!(
                    "../../../../../crates/verum_source_proof/tests/gst_merged/true_row.vr"
                ),
                "968684b2a4036c5e7e37fdb407c089eb06cc97103c4fdf7270cbd287fa08999a",
            )?,
            negative: rule(
                pair,
                "false_row",
                include_str!(
                    "../../../../../crates/verum_source_proof/tests/gst_merged/false_row.vr"
                ),
                "ccd43577876b4524f54dd93e67e300efc08dbb716954b58fd8c6a3beb8c25c3f",
            )?,
        })
    }
}

fn rule(pair: &Pair, name: &str, source: &str, statement_sha256: &str) -> Result<Judgment> {
    let module = "gst.rule";
    let request = ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: module.into(),
        modules: [ModuleInput {
            name: module.into(),
            source: source.into(),
        }]
        .into_iter()
        .collect(),
    };
    let input = serde_json::to_vec(&request).map_err(|_| Error::EvidenceMismatch)?;
    let review = modules::review(&pair.source_worker(), &input).map_err(|failure| {
        let code = failure.diagnostic.code.into();
        if failure.outcome == ReplayOutcome::ResourceExhausted {
            Error::Exhausted(code)
        } else {
            Error::Interrupted(code)
        }
    })?;
    let mut nodes = review.evidence.into_iter();
    let node = nodes.next().ok_or(Error::EvidenceMismatch)?;
    let proof = node.judgment;
    if nodes.next().is_some()
        || !node.imports.is_empty()
        || node.name.as_str() != module
        || node.source.declaration.as_str() != name
        || node.source.sha256 != sha256(source.as_bytes())
        || proof.statement != proof.certificate.claimed_type
        || digest(&proof.statement)?.as_str() != statement_sha256
    {
        return Err(Error::EvidenceMismatch);
    }
    pair.admit(&serde_json::to_vec(&proof).map_err(|_| Error::EvidenceMismatch)?)?;
    Ok(proof)
}
