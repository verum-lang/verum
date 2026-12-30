//! Inspect source obligations before verification.
//! Run with `cargo run -p verum_source_proof --example int_plan -- NAME < source.vr`.
//! NAME expects an Int result. Use `--whole-file` or `--only NAME ...` for
//! a mixed Bool/Int file. A selection never asserts whole-file coverage.
//! Success reports a source inventory only. No solver or proof worker runs.
use std::io::{self, Read, Write};
use verum_common::{List, Text};
use verum_proof::admission::{MAX_BYTES, MAX_NODES};
use verum_source_proof::guard_intent::plan::{
    build_integer,
    file::{FilePlan, Scope},
};

fn invalid_args() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "expected NAME, --whole-file or --only NAME ...",
    )
}

fn main() -> io::Result<()> {
    let mut args = List::<Text>::new();
    for arg in std::env::args_os().skip(1) {
        if args.len() > MAX_NODES {
            return Err(invalid_args());
        }
        args.push(arg.to_str().ok_or_else(invalid_args)?.into());
    }
    let (name, rest) = args.as_slice().split_first().ok_or_else(invalid_args)?;
    let names: List<_> = rest.iter().map(Text::as_str).collect();
    let scope = match name.as_str() {
        "--whole-file" if names.is_empty() => Some(Scope::WholeFile),
        "--only" if !names.is_empty() => Some(Scope::Only(names.as_slice())),
        single if names.is_empty() && !single.starts_with('-') => None,
        _ => return Err(invalid_args()),
    };
    let mut bytes = List::new();
    let mut input = io::stdin().lock().take(MAX_BYTES as u64 + 1);
    io::copy(&mut input, &mut bytes)?;
    if bytes.len() > MAX_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "source exceeds admission limit",
        ));
    }
    let source = std::str::from_utf8(bytes.as_slice())
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;
    let invalid = |err| io::Error::new(io::ErrorKind::InvalidData, format!("{err:?}"));
    let mut output = io::stdout().lock();
    if let Some(scope) = scope {
        let plan = FilePlan::prepare(source, scope).map_err(invalid)?;
        serde_json::to_writer(&mut output, &plan)?;
    } else {
        let plan = build_integer(source, name.as_str()).map_err(invalid)?;
        serde_json::to_writer(&mut output, &plan)?;
    }
    writeln!(output)
}
