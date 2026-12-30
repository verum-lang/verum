//! Inspect the source obligations of an Int function before verification.
//! Run with `cargo run -p verum_source_proof --example int_plan -- NAME < source.vr`.
//! Success reports a source inventory only. No solver or proof worker runs.
use std::io::{self, Read, Write};
use verum_proof::admission::MAX_BYTES;
use verum_source_proof::guard_intent::plan::build_integer;

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let (Some(name), None) = (args.next(), args.next()) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a declaration name",
        ));
    };
    let mut bytes = verum_common::List::new();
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
    let plan = build_integer(source, &name)
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("{err:?}")))?;
    let mut output = io::stdout().lock();
    serde_json::to_writer(&mut output, &plan)?;
    writeln!(output)
}
