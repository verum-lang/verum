//! One affine declaration over mathematical integers. Read source on stdin.
//!
//! affine-entailment --statement-all NAME P
//! affine-entailment --replay-all NAME P S FILE
//! affine-entailment --statement-if NAME P
//! affine-entailment --replay-if NAME P S FILE
//! affine-entailment --statement-paths NAME P
//! affine-entailment --replay-paths NAME P S FILE
//!
//! The explicit if profile checks both arms of a single comparison for every
//! component. The paths profile accepts nested selections, up to eight
//! comparisons per path and 32 leaves. Each path needs a proof or model
//! for every component. Domain and path conditions come from the source.
//!
//! P pins the complete output of int_plan NAME. Approve the statement before
//! obtaining evidence. S pins that statement. Both pins are lowercase SHA-256
//! of compact JSON including the final LF. Pin the client separately.
//! Exit 0 means inspection or proved, 1 means refuted, 2 gives no conclusion.
//! A projection does not establish machine arithmetic or full-source execution.
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::MAX_BYTES, difference_branch as branch, difference_branch_load as wire,
};
use verum_source_proof::{
    guard_intent::{
        Primitive,
        plan::{
            Plan,
            difference::{affine::entailment, symbolic::Selector},
            file::{FilePlan, Scope},
        },
    },
    sha256,
};

#[path = "symbolic_int/diagnostics.rs"]
#[allow(dead_code)]
mod diagnostics;
use diagnostics::{Diagnostic, invalid, projection, unsupported};
type Result<T> = std::result::Result<T, Diagnostic>;

fn refusal(entailment::Refusal(code): entailment::Refusal) -> Diagnostic {
    if code == "unsupported" || code.starts_with("unsupported_") {
        unsupported(code)
    } else {
        invalid(code)
    }
}

fn bounded(input: impl Read) -> Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(MAX_BYTES as u64 + 1), &mut bytes)?;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte_limit"));
    }
    Ok(bytes)
}

fn line(value: &impl Serialize) -> Result<List<u8>> {
    let mut bytes = serde_json::to_vec(value)?;
    bytes.push(b'\n');
    if bytes.len() > MAX_BYTES {
        return Err(invalid("report_limit"));
    }
    Ok(bytes.into())
}

fn run(
    args: &[&str],
    source: &str,
    load: impl FnOnce(&str) -> Result<List<u8>>,
) -> Result<(u8, List<u8>)> {
    let (name, pin, evidence) = match args {
        [
            "--statement-all" | "--statement-if" | "--statement-paths",
            name,
            pin,
        ] => (*name, *pin, None),
        [
            "--replay-all" | "--replay-if" | "--replay-paths",
            name,
            pin,
            expected,
            path,
        ] if !path.is_empty() => (*name, *pin, Some((*expected, *path))),
        _ => return Err(invalid("invalid_arguments")),
    };
    if name.is_empty() || name.starts_with('-') {
        return Err(invalid("invalid_arguments"));
    }
    let file = FilePlan::prepare(source, Scope::Only(&[name])).map_err(projection)?;
    let mut selections = file.selections();
    let selection = selections
        .next()
        .ok_or_else(|| invalid("missing_declaration"))?;
    if selections.next().is_some() {
        return Err(invalid("duplicate"));
    }
    // A single NAME in int_plan serializes Plan, not the --only envelope.
    let plan = selection.plan();
    if plan.context.result_type != Primitive::Int {
        return Err(invalid("wrong_type"));
    }
    if sha256(line(plan)?.as_slice()) != pin {
        return Err(invalid("plan_mismatch"));
    }
    let goal = match args[0] {
        "--statement-if" | "--replay-if" => entailment::branches::statement(selection),
        "--statement-paths" | "--replay-paths" => entailment::branches::path_statement(selection),
        _ => entailment::statement(selection),
    }
    .map_err(refusal)?;
    if goal.get("plan_sha256").and_then(Value::as_str) != Some(pin) {
        return Err(invalid("plan_mismatch"));
    }
    let statement = line(&goal)?;
    let Some((expected, path)) = evidence else {
        return Ok((0, statement));
    };
    if sha256(statement.as_slice()) != expected {
        return Err(invalid("statement_mismatch"));
    }
    let input = load(path)?;
    let result = match args[0] {
        "--replay-if" => entailment::branches::replay(selection, input.as_slice()),
        "--replay-paths" => entailment::branches::replay_paths(selection, input.as_slice()),
        _ => entailment::replay(selection, input.as_slice()),
    }
    .map_err(refusal)?;
    let code = match result.get("outcome").and_then(Value::as_str) {
        Some("proved") => 0,
        Some("refuted") => 1,
        _ => return Err(invalid("invalid_outcome")),
    };
    Ok((code, line(&result)?))
}

fn command() -> Result<ExitCode> {
    let mut args = List::<Text>::new();
    for arg in env::args_os().skip(1) {
        if args.len() == 5 {
            return Err(invalid("too_many_arguments"));
        }
        args.push(
            arg.to_str()
                .ok_or_else(|| invalid("non_utf8_argument"))?
                .into(),
        );
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let input = bounded(io::stdin().lock())?;
    let source = std::str::from_utf8(input.as_slice()).map_err(|_| invalid("non_utf8_source"))?;
    let (code, out) = run(args.as_slice(), source, |path| bounded(File::open(path)?))?;
    let mut stdout = io::stdout().lock();
    stdout.write_all(out.as_slice())?;
    stdout.flush()?;
    Ok(ExitCode::from(code))
}

fn main() -> ExitCode {
    command().unwrap_or_else(|error| {
        eprintln!("{}", error.response());
        ExitCode::from(2)
    })
}

#[cfg(test)]
#[path = "../tests/affine_entailment/cases.rs"]
mod tests;
