//! One preselected cross-width program with a separate long-scene control.
//! The registrar authenticates the choice before the scenes, the publication
//! before the reply and the complete transcript afterwards. This checker
//! proves consistency with those inputs, not timestamps or physical delivery.
use crate::{
    paid_embedding_cross as cross, paid_embedding_slots::Submission, paid_lifecycle as life,
    paid_provenance::renaming::Record, paid_suffix as suffix,
};

pub const PROFILE: &str = "verum-ascii-embedding-cross-control/1";

#[derive(Clone, Copy)]
pub struct Registration<'a> {
    pub choice: [u8; 32],
    pub joint: [u8; 32],
    /// Exact external publication pin. No claim that the offer ID on its
    /// own commits to the program or the long scene.
    pub offer: &'a str,
    pub probe: &'a str,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported,
    Limit,
    Approval,
    Cross(cross::Error),
    History,
    Context,
    Trace(life::Failure),
    Interrupted,
    NoSignal(life::Outcome),
    Frame,
    ControlMismatch,
}

impl Registration<'_> {
    /// A commitment, without a control reply or a caller-proposed answer.
    pub fn pin(self) -> Result<[u8; 32], Error> {
        if self.probe.len() > 1024 {
            return Err(Error::Limit);
        }
        if self.offer.len() != 64
            || !self
                .offer
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            || self.probe.trim_ascii().is_empty()
            || !self.probe.is_ascii()
        {
            return Err(Error::Unsupported);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        h.update(&[0]);
        h.update(&cross::pin(self.choice, self.joint));
        h.update(self.offer.as_bytes());
        h.update(&(self.probe.len() as u64).to_le_bytes());
        h.update(self.probe.as_bytes());
        Ok(h.finalize().into())
    }
}

/// Bind the independently registered transcript to its particular
/// pre-reply selection, even if two rules shared an external offer ID.
pub fn receipt(approved: [u8; 32], trace: [u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&[1]);
    h.update(&approved);
    h.update(&trace);
    h.finalize().into()
}

/// Private fields prevent a caller-created Checked or a later alternate
/// program from entering observe. One token authorizes one local comparison.
pub struct Frozen<'a> {
    approved: [u8; 32],
    context: suffix::Context<'a>,
    control: &'a str,
    target: Record<'a>,
}

/// No response, suffix projection or transcript enters this stage.
pub fn freeze<'a>(
    approved: [u8; 32],
    registered: Registration<'a>,
    goal: cross::Goal<'a>,
    item: Submission<'a>,
    evidence: cross::Evidence<'a>,
) -> Result<Frozen<'a>, Error> {
    let (mut replay, row) = cross::single(goal, item, evidence);
    freeze_in(approved, registered, &mut replay, row)
}

pub(crate) fn freeze_in<'a>(
    approved: [u8; 32],
    registered: Registration<'a>,
    replay: &mut cross::Replay<'a>,
    row: cross::Row<'a, 'a>,
) -> Result<Frozen<'a>, Error> {
    if approved != registered.pin()? {
        return Err(Error::Approval);
    }
    let bp = cross::pin(registered.choice, registered.joint);
    let source = row.prior.sources[1];
    let checked = cross::verify_in(bp, replay, row).map_err(Error::Cross)?;
    let [target, Record::Copy { value: control, .. }] = checked.copies else {
        return Err(Error::Unsupported);
    };
    // Joint admission validated the ASCII fact and question fields. This
    // fixed profile prescribes exactly one intervening space and no synthesis.
    let context = suffix::Context {
        owner: source.owner,
        pin: registered.offer,
        probe: registered.probe,
        fact: source.facts,
        question: replay.question(),
        question_start: source.facts.len() + 1,
        synthesize: false,
    };
    Ok(Frozen {
        approved,
        context,
        control,
        target,
    })
}

impl<'a> Frozen<'a> {
    /// On success return exactly the checked short-side copy. A persisted
    /// null, interruption or receipt outside the fixed frame has no target.
    pub fn observe(
        self,
        registered_receipt: [u8; 32],
        approval: life::Approval<'_>,
        evidence: suffix::Evidence<'_>,
        trace: life::Trace<'_>,
    ) -> Result<Record<'a>, Error> {
        if registered_receipt != receipt(self.approved, approval.trace_blake3) {
            return Err(Error::History);
        }
        let actual = approval.suffix.context;
        let prior = self.context;
        if actual.owner != prior.owner
            || actual.probe != prior.probe
            || actual.pin != prior.pin
            || actual.fact != prior.fact
            || actual.question != prior.question
            || actual.question_start != prior.question_start
            || actual.synthesize != prior.synthesize
        {
            return Err(Error::Context);
        }
        let got = life::check(approval, evidence, trace).map_err(Error::Trace)?;
        if trace.end != life::End::Closed {
            return Err(Error::Interrupted);
        }
        if evidence.source.as_bytes().get(prior.fact.len()) != Some(&b' ') {
            return Err(Error::Context);
        }
        if got != life::Outcome::Recorded(suffix::Outcome::Projected) {
            return Err(Error::NoSignal(got));
        }
        let Some(suffix::Frame {
            before: " ",
            after: ".",
        }) = approval.suffix.frame
        else {
            return Err(Error::Frame);
        };
        let suffix::Record::Received(raw) = evidence.record else {
            return Err(Error::Frame);
        };
        // Projected established a single nonempty ASCII word at this exact
        // address in both coordinate systems, with the correct lower-case signal.
        let word = raw
            .strip_prefix(' ')
            .and_then(|s| s.strip_suffix('.'))
            .ok_or(Error::Frame)?;
        if !word.eq_ignore_ascii_case(self.control) {
            return Err(Error::ControlMismatch);
        }
        Ok(self.target)
    }
}
