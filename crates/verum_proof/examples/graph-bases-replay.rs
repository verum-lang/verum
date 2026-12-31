//! graph-bases-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json
//!
//! The reviewer supplies both arguments and independently pins the binary.
//! Approval is the original graph envelope without evidence, plus basis_format
//! and basis_checker. Only the standalone evidence object comes from stdin.
//! A successful result covers physical addresses and the finite graph only.
//! Check both input digests and checker identities on the returned receipt.
#[path = "graph_replay/wire.rs"]
mod wire;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{
    graph_bases as bases,
    graph_provenance::{self as graph, Failure, Outcome},
};
use wire::{INPUT_LIMIT, Object};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    profile: Box<str>,
    checker: Box<str>,
    basis_format: Box<str>,
    basis_checker: Box<str>,
    goal: wire::Goal,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Reject {
    Malformed,
    ApprovalMismatch,
    ProfileMismatch,
    CheckerMismatch,
    ResourceExhausted,
    Io,
    #[serde(untagged)]
    Replay(Failure),
}

fn read(reader: impl Read, room: &mut u64, digest: &mut Option<String>) -> Result<Vec<u8>, Reject> {
    let mut bytes = Vec::new();
    let count = reader
        .take(*room + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| Reject::Io)?;
    *room = room
        .checked_sub(count as u64)
        .ok_or(Reject::ResourceExhausted)?;
    *digest = Some(blake3::hash(&bytes).to_hex().to_string());
    Ok(bytes)
}

fn process(approved: io::Result<impl Read>, expected: &str, submitted: impl Read) -> (u8, Value) {
    let checker = graph::checker_identity().to_hex();
    let basis_checker = bases::checker_identity().to_hex();
    let (mut approval_digest, mut evidence_digest) = (None, None);
    let mut room = INPUT_LIMIT;
    let result = (|| {
        let file = approved.map_err(|_| Reject::Io)?;
        let bytes = read(file, &mut room, &mut approval_digest)?;
        if approval_digest.as_deref() != Some(expected) {
            return Err(Reject::ApprovalMismatch);
        }
        let Object(a): Object<Approval> =
            serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
        drop(bytes);
        if a.profile.as_ref() != graph::PROFILE || a.basis_format.as_ref() != bases::FORMAT {
            return Err(Reject::ProfileMismatch);
        }
        if a.checker.as_ref() != checker.as_str()
            || a.basis_checker.as_ref() != basis_checker.as_str()
        {
            return Err(Reject::CheckerMismatch);
        }
        if !matches!(&a.goal, wire::Goal::Finite(_)) {
            return Err(Reject::Replay(Failure::Unsupported));
        }
        // No byte of the sender's input is used to select the goal or mode.
        let bytes = read(submitted, &mut room, &mut evidence_digest)?;
        let Object(evidence): Object<wire::Evidence> =
            serde_json::from_slice(&bytes).map_err(|_| Reject::Malformed)?;
        drop(bytes);
        wire::with_query(a.goal, evidence, |goal, evidence| {
            bases::replay(goal, evidence)
                .map(|checked| checked.graph().outcome())
                .map_err(Reject::Replay)
        })
    })();
    let (outcome, end, reason) = match result {
        Ok(Outcome::Reachable { end }) => ("reachable", Some(end), None),
        Ok(Outcome::Separated) => ("separated", None, None),
        Err(why) => ("unknown", None, Some(why)),
    };
    (
        u8::from(reason.is_some()),
        json!({
            "profile": graph::PROFILE,
            "checker": checker.as_str(),
            "basis_format": bases::FORMAT,
            "basis_checker": basis_checker.as_str(),
            "approval_blake3": approval_digest,
            "evidence_blake3": evidence_digest,
            "outcome": outcome,
            "end": end,
            "reason": reason,
        }),
    )
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(path), Some(digest), None) = (args.next(), args.next(), args.next()) else {
        eprintln!("usage: graph-bases-replay APPROVAL.json APPROVAL_BLAKE3 < EVIDENCE.json");
        return ExitCode::from(2);
    };
    let Some(expected) = digest.to_str() else {
        return ExitCode::from(2);
    };
    let (code, response) = process(File::open(path), expected, io::stdin().lock());
    let mut output = io::stdout().lock();
    if writeln!(output, "{response}")
        .and_then(|_| output.flush())
        .is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(code)
}

#[cfg(test)]
#[path = "../tests/graph_protocol/bases.rs"]
mod tests;
