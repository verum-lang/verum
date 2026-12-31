//! Single-request transport for verum-finite-graph/1. The reviewer constructs
//! the envelope with its own goal and pins. Only evidence comes from the
//! producer. The request digest covers the entire original UTF-8 frame.
#[path = "graph_replay/wire.rs"]
mod wire;

use serde::Serialize;
use serde_json::{Value, json};
use std::{
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::graph_provenance::{Failure, Outcome, PROFILE, checker_identity};

// Allow two independently encoded descriptions of the graph plus evidence.
// Each decoded input is also subject to the checker's node and byte limits.
const INPUT_LIMIT: u64 = 8 * 1024 * 1024;

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Reject {
    Malformed,
    ProfileMismatch,
    CheckerMismatch,
    ResourceExhausted,
    Io,
    #[serde(untagged)]
    Replay(Failure),
}

fn process(reader: impl Read) -> (u8, Value) {
    let mut frame = Vec::new();
    let mut digest = None;
    let result = match reader.take(INPUT_LIMIT + 1).read_to_end(&mut frame) {
        Err(_) => Err(Reject::Io),
        Ok(size) if size as u64 > INPUT_LIMIT => Err(Reject::ResourceExhausted),
        Ok(_) => {
            digest = Some(blake3::hash(&frame).to_hex().to_string());
            wire::check(&frame)
        }
    };
    let (outcome, end, reason) = match result {
        Ok(Outcome::Reachable { end }) => ("reachable", Some(end), None),
        Ok(Outcome::Separated) => ("separated", None, None),
        Err(why) => ("unknown", None, Some(why)),
    };
    (
        u8::from(reason.is_some()),
        json!({
            "profile": PROFILE,
            "checker": checker_identity().to_hex().as_str(),
            "request_blake3": digest,
            "outcome": outcome,
            "end": end,
            "reason": reason,
        }),
    )
}

fn main() -> ExitCode {
    let (status, response) = process(io::stdin().lock());
    let mut output = io::stdout().lock();
    if writeln!(output, "{response}")
        .and_then(|_| output.flush())
        .is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(status)
}

#[cfg(test)]
#[path = "../tests/graph_protocol/cases.rs"]
mod tests;
