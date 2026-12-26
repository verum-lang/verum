//! Isolated diagnostics for a single archive owner wave. No authority over the
//! retained set. Files are admitted offline only with their terminal record.
use std::cell::RefCell;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicU64, Ordering};
use verum_common::Maybe;

#[derive(Clone, Copy, serde::Serialize)]
pub(super) enum Node<'a> {
    Root,
    F(usize, u32),
    Surface(usize, u32),
    Life(usize, u32),
    Tls(usize),
    Method(usize, u32, usize),
    Static(usize, u32, u32, Maybe<u32>),
    Open(&'a str),
}

struct Sink {
    file: BufWriter<std::fs::File>,
    remaining: u64,
    written: u64,
}

impl Write for Sink {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if buf.len() as u64 > self.remaining {
            return Err(std::io::Error::other("wave exceeded diagnostic quota"));
        }
        self.file.write_all(buf)?;
        self.remaining -= buf.len() as u64;
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.file.flush()
    }
}

pub(super) struct Probe {
    sink: RefCell<Maybe<Sink>>,
    wave: u64,
    phase: &'static str,
}

fn warn(error: impl std::fmt::Display) {
    let _ = writeln!(
        std::io::stderr().lock(),
        "[retention trace incomplete] {error}"
    );
}

impl Probe {
    pub(super) fn from_env(phase: &'static str) -> Maybe<Self> {
        let dir = std::env::var_os("VERUM_RETENTION_TRACE_DIR").filter(|dir| !dir.is_empty())?;
        Self::open(std::path::Path::new(&dir), phase)
            .map_err(warn)
            .ok()
    }

    pub(super) fn open(dir: &std::path::Path, phase: &'static str) -> std::io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let pid = std::process::id();
        let wave = NEXT.fetch_add(1, Ordering::Relaxed);
        let dest = dir.join(format!("keep-{pid}-{wave}.jsonl"));
        let mut open = std::fs::OpenOptions::new();
        open.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            open.mode(0o600);
        }
        let sink = Sink {
            file: BufWriter::with_capacity(64 * 1024, open.open(dest)?),
            remaining: 128 * 1024 * 1024,
            written: 0,
        };
        Ok(Self {
            sink: RefCell::new(Some(sink)),
            wave,
            phase,
        })
    }

    pub(super) fn header(&self, primary: usize, keep_all: bool, entries: usize) {
        self.emit((
            "keep/1",
            std::process::id(),
            self.wave,
            primary,
            keep_all,
            entries,
            self.phase,
        ));
    }

    #[cold]
    #[inline(never)]
    pub(super) fn emit(&self, event: impl serde::Serialize) {
        let mut writer = self.sink.borrow_mut();
        let Some(sink) = writer.as_mut() else { return };
        if let Err(error) = serde_json::to_writer(&mut *sink, &event)
            .map_err(std::io::Error::other)
            .and_then(|_| sink.write_all(b"\n"))
        {
            warn(error);
            *writer = None;
        } else {
            sink.written += 1;
        }
    }
    pub(super) fn finish(&self, kept: usize) {
        let count = self.sink.borrow().as_ref().map_or(0, |s| s.written);
        self.emit(("end", count, kept));
        if let Some(mut sink) = self.sink.take()
            && let Err(e) = sink.flush()
        {
            warn(e);
        }
    }
}
