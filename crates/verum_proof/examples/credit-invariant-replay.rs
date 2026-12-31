//! # credit-invariant-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json
//!
//! Pin the executable and the receiver's exact approval bytes (including LF)
//! independently. Each file contains one JSON object <= 1 MiB. The approval
//! binds profile, checker and model. Evidence supplies approval_blake3, its
//! own model and invariant [[left_state,right_state,minimum_residual],...]
//! in strictly increasing lexicographic order by state names, with no duplicates.
//!
//! Model: source_manifest_sha256, revision, credit (u64), coverage
//! ["closed","closed"], states [left_names,right_names], inputs
//! [[history,question,action],...], replies [[label,symbol_or_null],...]
//! and tables [left,right]. Each complete state-major matrix uses the same
//! owner, session, unit, initial, cells format as horn-credit-replay.
//! Indices are zero based. Cell null = explicit absence; a transition
//! [reply,cost,next] with a null reply is defined and must match.
//!
//! Checks every left-enabled transition at every invariant pair. Left absence
//! imposes no matching obligation. An empty initial left domain of successful
//! steps is declined for lack of a nonempty witness. Source completeness is an
//! external assumption. A rejected proposal never establishes a counterexample.
//! Exit 0 all_finite_continuations; 1 unknown; 2 usage or output error.
#[allow(dead_code)]
mod credit_wire;
#[path = "graph_replay/wire.rs"]
#[allow(dead_code)]
mod wire;

use credit_wire::{Machine, Name, Reject, Result, Rows, frame, hash};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{
    credit_invariant::{self as credit, Bound, Coverage, Failure, PROFILE, Statement},
    transition_table::{Answer, Input},
};
use wire::Object;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Model {
    source_manifest_sha256: Name,
    revision: Name,
    coverage: [Name; 2],
    credit: u64,
    states: [Rows<Name>; 2],
    inputs: Rows<(Name, Name, Name)>,
    replies: Rows<(Name, Option<Name>)>,
    tables: [Object<Machine>; 2],
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    profile: Name,
    checker: Name,
    model: Object<Model>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    approval_blake3: Name,
    model: Object<Model>,
    invariant: Rows<(Name, Name, u64)>,
}

impl Model {
    fn with_statement<T>(&self, run: impl FnOnce(Statement<'_>) -> Result<T>) -> Result<T> {
        if self.coverage.iter().any(|value| value.as_ref() != "closed") {
            return Err(Reject::Incomplete);
        }
        if self.revision.is_empty() {
            return Err(Reject::InvalidScope);
        }
        let source_manifest_sha256 = hash(&self.source_manifest_sha256)?;
        let inputs = self.inputs.get()?;
        let [Object(l), Object(r)] = &self.tables;
        fn names(rows: &Rows<Name>) -> Result<Box<[&str]>> {
            Ok(rows.get()?.iter().map(|s| s.as_ref()).collect())
        }
        let (left, right) = (names(&self.states[0])?, names(&self.states[1])?);
        l.check_size(left.len(), inputs.len())?;
        r.check_size(right.len(), inputs.len())?;
        let keys: Box<[_]> = inputs
            .iter()
            .map(|(h, q, a)| Input {
                history: h,
                question: q,
                action: a,
            })
            .collect();
        let replies: Box<[_]> = self
            .replies
            .get()?
            .iter()
            .map(|(k, v)| {
                (
                    k.as_ref(),
                    v.as_deref().map_or(Answer::Null, Answer::Symbol),
                )
            })
            .collect();
        // Each decoded answer identifies its original slot uniquely.
        let mut order: Box<[_]> = (0..replies.len()).collect();
        order.sort_unstable_by_key(|&i| replies[i].0);
        if order.windows(2).any(|p| replies[p[0]].0 == replies[p[1]].0) {
            return Err(Reject::InvalidScope);
        }
        order.sort_unstable_by_key(|&i| replies[i].1);
        if order.windows(2).any(|p| replies[p[0]].1 == replies[p[1]].1) {
            return Err(Reject::InvalidScope);
        }
        let m = l.expand(&left, &keys, &replies)?;
        let n = r.expand(&right, &keys, &replies)?;
        run(Statement {
            source_manifest_sha256,
            revision: &self.revision,
            credit: self.credit,
            coverage: [Coverage::Closed; 2],
            tables: [l.table(&left, &keys, &m)?, r.table(&right, &keys, &n)?],
        })
    }
}

// Proposal failures are distinct from inventory/transport failures. All
// have unknown theorem status. There is no refutation rule in this profile.
fn review(approved: Statement<'_>, sent: Statement<'_>, bounds: &[Bound<'_>]) -> Result<Value> {
    use Failure::*;
    let (reason, site) = match credit::replay(approved, sent, bounds) {
        Ok(checked) => {
            let first = checked.first();
            return Ok(
                json!({"outcome":"all_finite_continuations","proposal":"accepted","reason":null,
                "credit":checked.statement().credit,"transitions":checked.transitions(),
                "first":{"input":first.input,"answer":first.answer,"after":first.after,
                        "residual":first.residual.to_string()}}),
            );
        }
        Err(ResourceExhausted) => return Err(Reject::ResourceExhausted),
        Err(OpenInventory) => return Err(Reject::Incomplete),
        Err(ScopeMismatch | Tables(_)) => return Err(Reject::InputMismatch),
        Err(NoInitialStep) => return Err(Reject::NoInitialStep),
        Err(UnorderedOrDuplicate) => ("unordered_or_duplicate", None),
        Err(UnknownPair(pair)) => ("unknown_pair", Some(json!({"pair":pair}))),
        Err(NoInitialPair) => ("no_initial_pair", None),
        Err(InitialCredit) => ("initial_credit", None),
        Err(Missing { pair, input }) => ("missing", Some(json!({"pair":pair,"input":input}))),
        Err(Changed { pair, input }) => ("changed", Some(json!({"pair":pair,"input":input}))),
        Err(NotClosed { pair, input }) => ("not_closed", Some(json!({"pair":pair,"input":input}))),
        Err(Insufficient { pair, input }) => {
            ("insufficient", Some(json!({"pair":pair,"input":input})))
        }
    };
    Ok(json!({"outcome":"unknown","proposal":"rejected","reason":reason,"site":site}))
}

fn process(file: io::Result<impl Read>, pin: &str, evidence: impl Read) -> (u8, Value) {
    let checker = credit::checker_identity().to_hex();
    let (mut approval_digest, mut evidence_digest) = (None, None);
    let check = (|| {
        let bytes = frame(file.map_err(|_| Reject::Io)?, &mut approval_digest)?;
        if approval_digest.as_deref() != Some(pin) {
            return Err(Reject::ApprovalMismatch);
        }
        let Object(approval): Object<Approval> =
            serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
        drop(bytes);
        if approval.profile.as_ref() != PROFILE {
            return Err(Reject::ProfileMismatch);
        }
        if approval.checker.as_ref() != checker.as_str() {
            return Err(Reject::CheckerMismatch);
        }
        let expected = &approval.model.0;
        expected.with_statement(|approved| {
            let bytes = frame(evidence, &mut evidence_digest)?;
            let Object(e): Object<Evidence> =
                serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
            drop(bytes);
            let model = &e.model.0;
            // Bind the entire reply dictionary, including unused slots.
            if e.approval_blake3.as_ref() != pin
                || model.replies.get()? != expected.replies.get()?
            {
                return Err(Reject::InputMismatch);
            }
            let bounds: Box<[_]> = e
                .invariant
                .get()?
                .iter()
                .map(|(s, t, r)| Bound {
                    pair: [s.as_ref(), t.as_ref()],
                    minimum: *r,
                })
                .collect();
            model.with_statement(|candidate| review(approved, candidate, &bounds))
        })
    })();
    let mut reply =
        check.unwrap_or_else(|reason| json!({"outcome":"unknown","proposal":null,"reason":reason}));
    reply["profile"] = json!(PROFILE);
    reply["checker"] = json!(checker.as_str());
    reply["approval_blake3"] = json!(approval_digest);
    reply["evidence_blake3"] = json!(evidence_digest);
    (
        u8::from(reply["outcome"] != "all_finite_continuations"),
        reply,
    )
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(path), Some(digest), None) = (args.next(), args.next(), args.next()) else {
        eprintln!("usage: credit-invariant-replay APPROVAL.json APPROVAL_BLAKE3");
        return ExitCode::from(2);
    };
    let Some(pin) = digest.to_str() else {
        return ExitCode::from(2);
    };
    let (code, reply) = process(File::open(path), pin, io::stdin().lock());
    let mut out = io::stdout().lock();
    if writeln!(out, "{reply}").and_then(|_| out.flush()).is_err() {
        return ExitCode::from(2);
    }
    ExitCode::from(code)
}

#[cfg(test)]
#[path = "../tests/transition_table/invariant_client.rs"]
mod tests;
