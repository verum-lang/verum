//! Minimal trusted host for exchanging module proposals and checking an
//! independently approved pin. Executable paths are host configuration.
use std::{
    fs::File,
    io::{self, Read},
    path::Path,
    process::ExitCode,
};
use verum_common::List;
use verum_proof::admission::{MAX_BYTES, ReplayOutcome};
use verum_source_proof::modules;

fn bounded(reader: impl Read) -> io::Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut reader.take(MAX_BYTES as u64 + 1), &mut bytes)?;
    Ok(bytes)
}

fn main() -> io::Result<ExitCode> {
    let args: List<_> = std::env::args_os().skip(1).collect();
    let ok = match args.as_slice() {
        [mode, source] if mode == "review" => {
            let candidate = modules::review(Path::new(source), &bounded(io::stdin().lock())?);
            // The external Result tag is deliberate. No success flag here
            // has the semantics of an accepted replay.
            serde_json::to_writer(io::stdout().lock(), &candidate)?;
            candidate.is_ok()
        }
        [mode, source, native, approved] if mode == "replay" => {
            let metadata = bounded(File::open(approved)?)?;
            if metadata.len() > MAX_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Oversized approval",
                ));
            }
            let goal = serde_json::from_slice(&metadata)?;
            let receipt = modules::replay(
                Path::new(source),
                Path::new(native),
                &bounded(io::stdin().lock())?,
                &goal,
            );
            serde_json::to_writer(io::stdout().lock(), &receipt)?;
            receipt.outcome() == ReplayOutcome::Accepted
        }
        _ => {
            eprintln!(
                "usage: module_replay (review SOURCE | replay SOURCE NATIVE APPROVED_GOAL) < request.json"
            );
            return Ok(ExitCode::from(2));
        }
    };
    Ok(if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}
