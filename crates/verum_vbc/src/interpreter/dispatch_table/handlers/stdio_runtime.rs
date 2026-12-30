//! Host output support for standard streams. Input uses the source stdio
//! declarations so line reads and raw reads consume the same descriptor.

use super::super::super::error::InterpreterResult;
use super::heap_helpers::extract_text_arg;
use crate::interpreter::state::InterpreterState;
use crate::value::Value;
use verum_common::Maybe;

enum Output {
    Write(Stream, bool),
    EmptyLine,
}

fn resolve_call(func_name: &str, arg_count: u8) -> Maybe<Output> {
    // Direct Call uses the bare selector for both core.io.stdio and
    // core.text.format exports, independently of the module prefix.
    let bare = func_name.rsplit('.').next().unwrap_or(func_name);
    Some(match (bare, arg_count) {
        ("print", 1) => Output::Write(Stream::Stdout, false),
        ("println", 1) => Output::Write(Stream::Stdout, true),
        ("eprint", 1) => Output::Write(Stream::Stderr, false),
        ("eprintln", 1) => Output::Write(Stream::Stderr, true),
        ("println_empty", 0) => Output::EmptyLine,
        _ => return None,
    })
}

pub(super) fn accepts_call(func_name: &str, arg_count: u8) -> bool {
    resolve_call(func_name, arg_count).is_some()
}

pub(in super::super) fn try_intercept_stdio_runtime(
    state: &mut InterpreterState,
    func_name: &str,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    match resolve_call(func_name, arg_count) {
        Some(Output::Write(stream, newline)) => {
            intercept_write(state, args_start_reg, caller_base, stream, newline)
        }
        Some(Output::EmptyLine) => intercept_println_empty(state),
        None => Ok(None),
    }
}

#[derive(Copy, Clone)]
enum Stream {
    Stdout,
    Stderr,
}

/// Write `s` to stdout/stderr, optionally appending `\n`, then flush.
/// The stdlib `print`/`println`/`eprint`/`eprintln` returns `()` so we
/// store `Value::unit()` into the destination register; ignore the
/// `std::io::Write` result to match the stdlib's `let _ = sys_write`
/// contract.
fn intercept_write(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
    stream: Stream,
    with_newline: bool,
) -> InterpreterResult<Option<Value>> {
    use std::io::Write;
    let s = extract_text_arg(state, args_start_reg, caller_base)?;
    match stream {
        Stream::Stdout => {
            let mut out = std::io::stdout().lock();
            let _ = out.write_all(s.as_bytes());
            if with_newline {
                let _ = out.write_all(b"\n");
            }
            let _ = out.flush();
        }
        Stream::Stderr => {
            let mut err = std::io::stderr().lock();
            let _ = err.write_all(s.as_bytes());
            if with_newline {
                let _ = err.write_all(b"\n");
            }
            let _ = err.flush();
        }
    }
    Ok(Some(Value::unit()))
}

fn intercept_println_empty(_state: &mut InterpreterState) -> InterpreterResult<Option<Value>> {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(b"\n");
    let _ = out.flush();
    Ok(Some(Value::unit()))
}
