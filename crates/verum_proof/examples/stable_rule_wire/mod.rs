//! One independently sealed rule ledger. The rule approval precedes
//! observation. The file digest binds the subsequent exact capture.
//! Neither establishes that execution or delivery took place.
use super::{
    credit_wire::{Name, Reject, Result, hash},
    renaming_wire as rw,
};
use serde::Deserialize;
use std::io::Read;
use verum_proof::{paid_embedding_stable_rule as rule, paid_provenance::renaming as model};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Ledger {
    profile: Name,
    rule_pin: Name,
    closed: bool,
    records: rw::Records,
}

/// Call after rule::freeze succeeds. A decode only provides evidence.
/// Keep all record borrows local to the native replay in consume.
pub(super) fn with_ledger<T>(
    input: impl Read,
    approved: [u8; 32],
    file_pin: [u8; 32],
    consume: impl FnOnce(model::Evidence<'_>) -> T,
) -> Result<T> {
    let expected = blake3::Hash::from_bytes(file_pin).to_hex();
    let mut actual = serde_json::Value::Null;
    let ledger: Ledger = rw::decode(input, &mut actual, Some(expected.as_str()))?;
    if ledger.profile.as_ref() != rule::PROFILE {
        return Err(Reject::ProfileMismatch);
    }
    let pin = hash(&ledger.rule_pin)?;
    if pin != approved {
        return Err(Reject::ApprovalMismatch);
    }
    if !ledger.closed {
        return Err(Reject::Incomplete);
    }
    let records = rw::decode_records(&ledger.records)?;
    Ok(consume(model::Evidence {
        pin,
        closed: ledger.closed,
        records: &records,
    }))
}

#[derive(Debug)]
pub(super) enum PairError {
    Ledger(Reject),
    ReceiptIo,
    Receipt(rule::receipt::Error),
}

/// Pre-approved typed goal and its ordinary path and joint evidence.
/// Only a native freeze can supply the token. The adapter does not
/// derive either the rule approval or the file digest from the input.
pub(super) struct Replay<'a> {
    pub(super) frozen: rule::Frozen<'a>,
    pub(super) approved: [u8; 32],
    pub(super) item: verum_proof::paid_embedding_slots::Submission<'a>,
    pub(super) proof: verum_proof::paid_embedding_stable_joint::Evidence<'a>,
}

impl Replay<'_> {
    /// Release the checked projection only after both complete streams.
    /// The receipt has one canonical representation, including its LF.
    pub(super) fn confirm<T>(
        self,
        input: impl Read,
        file_pin: [u8; 32],
        received: impl Read,
        consume: impl FnOnce(rule::Checked<'_>) -> T,
    ) -> std::result::Result<T, PairError> {
        with_ledger(input, self.approved, file_pin, |ledger| {
            let local = self
                .frozen
                .verify_with_receipt(self.item, self.proof, ledger)
                .map_err(PairError::Receipt)?;
            let mut bytes = Default::default();
            received
                .take(rule::receipt::MAX_BYTES as u64 + 1)
                .read_to_end(&mut bytes)
                .map_err(|_| PairError::ReceiptIo)?;
            // confirm enforces the size limit before comparing exact bytes.
            local
                .confirm(&bytes)
                .map(consume)
                .map_err(PairError::Receipt)
        })
        .map_err(PairError::Ledger)?
    }
}
