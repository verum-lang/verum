//! One monotonic epoch, explicitly installed by the CLI. No clock, allocation
//! or I/O on the disabled path. Keep probes out of the instruction loop.
//! Measurements include tracing overhead and exclude the OS loader before main.

use std::io::Write;
use std::sync::OnceLock;
use std::time::Instant;

static START: OnceLock<Instant> = OnceLock::new();

pub fn begin() {
    if std::env::var_os("VERUM_TRACE_PHASES").as_deref() == Some("startup".as_ref()) {
        START.get_or_init(Instant::now);
        mark("main");
    }
}

#[inline]
pub fn mark(boundary: &'static str) {
    if let Some(start) = START.get() {
        emit(boundary, start.elapsed().as_nanos());
    }
}

#[cold]
fn emit(boundary: &str, elapsed_ns: u128) {
    let _ = writeln!(std::io::stderr().lock(), "[startup] {boundary} {elapsed_ns}");
}
