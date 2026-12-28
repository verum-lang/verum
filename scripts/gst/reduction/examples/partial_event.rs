//! Read one GST event object on stdin. Produce a replayable manifest, or
//! compare the entire supplied manifest with a fresh pair of live replays.
//! Both composition modes write only the checked, closed native judgment.
//! Exit 0 = Valid, 1 = checked counterexample, 2 = no verdict.
use std::{
    env,
    fs::File,
    io::{self, Read},
    path::PathBuf,
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_gst_reduction::{Case, Error, MAX_CASE_BYTES, Manifest, Pair, Pin, Verdict};

fn interrupted(_: io::Error) -> Error {
    Error::Interrupted("io".into())
}

fn read(input: impl Read) -> Result<List<u8>, Error> {
    let mut data = Default::default();
    input
        .take(MAX_CASE_BYTES as u64 + 1)
        .read_to_end(&mut data)
        .map_err(interrupted)?;
    if data.len() > MAX_CASE_BYTES {
        return Err(Error::Exhausted("input_bytes".into()));
    }
    Ok(data.into())
}

fn run() -> Result<ExitCode, Error> {
    let mut args = env::args_os().skip(1);
    let command = args
        .next()
        .ok_or_else(|| Error::Interrupted("missing command".into()))?;
    let supplied = match (command.to_str(), args.next(), args.next()) {
        (Some("review"), None, None) => None,
        (Some("replay" | "compose" | "compose-rows"), Some(path), None) => {
            let bytes = read(File::open(path).map_err(interrupted)?)?;
            Some(Manifest::parse(bytes.as_slice())?)
        }
        _ => {
            return Err(Error::Interrupted(
                "expected review or {replay|compose|compose-rows} MANIFEST".into(),
            ));
        }
    };
    let case = Case::parse(read(io::stdin().lock())?.as_slice())?;
    let plan = case.plan()?;
    let path = |name| {
        env::var_os(name)
            .map(PathBuf::from)
            .ok_or(Error::ToolchainMismatch)
    };
    let hash = |name| {
        env::var(name)
            .map(Text::from)
            .map_err(|_| Error::ToolchainMismatch)
    };
    let pair = Pair::open(
        &path("VERUM_SOURCE_REPLAY")?,
        &path("VERUM_NATIVE_WORKER")?,
        Pin {
            source_sha256: hash("VERUM_SOURCE_SHA256")?,
            native_sha256: hash("VERUM_NATIVE_SHA256")?,
        },
    )?;
    match supplied {
        None => {
            let checked = plan.review(&pair)?;
            emit(checked.manifest(), checked.verdict())
        }
        Some(manifest) if command == "compose" => {
            let result = plan.compose(&pair, &manifest)?;
            emit(result.judgment(), result.checked().verdict())
        }
        Some(manifest) if command == "compose-rows" => {
            let result = plan.compose_rows(&pair, &manifest, verum_proof::admission::MAX_BYTES)?;
            emit(result.judgment(), result.composition().checked().verdict())
        }
        Some(manifest) => {
            let checked = plan.replay(&pair, &manifest)?;
            emit(checked.manifest(), checked.verdict())
        }
    }
}

fn emit(value: &impl serde::Serialize, verdict: &Verdict) -> Result<ExitCode, Error> {
    use std::io::Write;
    let mut output = io::stdout().lock();
    serde_json::to_writer(&mut output, value).map_err(|_| Error::Interrupted("output".into()))?;
    output.flush().map_err(interrupted)?;
    eprintln!("{verdict:?}");
    Ok(match verdict {
        Verdict::Valid => ExitCode::SUCCESS,
        Verdict::Invalid { .. } => ExitCode::FAILURE,
    })
}

fn main() -> ExitCode {
    run().unwrap_or_else(|e| {
        eprintln!("No verdict ({e:?})");
        ExitCode::from(2)
    })
}
