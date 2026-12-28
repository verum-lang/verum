//! Specialize the logical row rules to the same owner, recorded table
//! reads and finite proof as the manifest. No host evaluation of a
//! predicate supplies evidence of either truth or falsity.
mod proofs;
mod terms;
pub use terms::RowComposition;

use crate::{Checked, Error, Evidence, Manifest, Pair, Plan, Result, Segment};
use proofs::Rules;
use verum_proof::admission::{self, Judgment, Report};

/// One additional closed judgment. The original segment binds the source
/// and its finite proof. A counterexample entails a local refutation only.
#[derive(Debug)]
pub struct RowEvidence<'a> {
    pub segment: &'a Segment,
    pub finite: &'a Judgment,
    pub judgment: Judgment,
    pub native: Report,
}

impl Plan<'_> {
    /// Check a complete existing manifest and derive a proposition for
    /// every segment using its actual finite proof. On success an observer
    /// has seen each segment exactly once. A prefix seen before an error
    /// never authorizes a global verdict. No proof is retained across
    /// segments except the three fixed source rules.
    ///
    /// `max_judgment_bytes` may lower the transport limit for each logical
    /// judgment. The kernel's byte, node and depth limits always apply.
    pub fn replay_rows(
        &self,
        pair: &Pair,
        expected: &Manifest,
        max_judgment_bytes: usize,
        mut inspect: impl FnMut(&RowEvidence<'_>) -> Result<()>,
    ) -> Result<Checked> {
        let limit = max_judgment_bytes.min(admission::MAX_BYTES);
        let mut rules = None;
        self.run(pair, Some(expected), |e| {
            if rules.is_none() {
                rules = Some(Rules::load(pair)?);
            }
            let finite = match e.segment.counterexample {
                None => e.report.judgment.as_ref(),
                Some(_) => e.report.counterexample.as_ref().map(|c| &c.judgment),
            }
            .ok_or(Error::EvidenceMismatch)?;
            let judgment =
                self.close_row(rules.as_ref().ok_or(Error::EvidenceMismatch)?, e, finite)?;
            let bytes = serde_json::to_vec(&judgment).map_err(|_| Error::EvidenceMismatch)?;
            if bytes.len() > limit {
                return Err(Error::Exhausted("row_bytes".into()));
            }
            inspect(&RowEvidence {
                segment: &e.segment,
                finite,
                judgment,
                native: pair.admit(&bytes)?,
            })
        })
    }

    fn close_row(&self, rules: &Rules, e: &Evidence, proof: &Judgment) -> Result<Judgment> {
        let local = e.segment.counterexample;
        // Reconstruct the nominal carrier and tables from the event, not
        // from the proof term or an implementation chosen by the producer.
        let goal = self.reference_goal(e.segment.bounds.ordinal, &e.request, local)?;
        if proof.statement != goal.statement || proof.certificate.claimed_type != goal.statement {
            return Err(Error::EvidenceMismatch);
        }
        terms::specialize(rules, self.event, &goal.function, proof, local)
    }
}
