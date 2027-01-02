//! T6838. All processes doing test work own an OS lock for its duration.
//! A dispatcher holds a separate reservation only, so a file worker survives
//! the loss of its parent without either losing or reacquiring its slot.
//! Every suite uses the same private state directory, never a project cache.
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::path::Path;
use std::time::{Duration, Instant};

// Independent of a root's --test-threads. All participating binaries must
// agree on the same slot namespace and capacity.
pub(super) const SLOTS: usize = 2;
const POLL: Duration = Duration::from_millis(50);

#[derive(Debug)]
#[must_use = "keep the lease alive while dispatching and joining workers"]
pub(crate) struct SharedBudget {
    // Dropping the handles releases the locks. Never unlink a marker: a
    // waiter may have opened its inode before the current holder exits.
    held: [Option<File>; SLOTS],
}

/// Reservations bound outstanding child processes. Only execution locks
/// authorize compilation. A command-line role never substitutes for one.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Role {
    Local,
    Dispatcher,
    Worker,
}

#[derive(Debug)]
#[must_use = "hold the admission through the last test and retry"]
pub(crate) struct Admission {
    _reservation: Option<SharedBudget>,
    _execution: Option<SharedBudget>,
    workers: usize,
}

impl Admission {
    pub(crate) fn workers(&self) -> usize {
        self.workers
    }

    pub(crate) fn acquire(
        dir: &Path,
        requested: usize,
        timeout: Duration,
        role: Role,
    ) -> io::Result<Self> {
        let start = Instant::now();
        let mut reservation = match role {
            Role::Worker => None,
            _ => Some(SharedBudget::acquire(
                &dir.join("dispatch"),
                requested,
                timeout,
            )?),
        };
        let limit = reservation.as_ref().map_or(1, SharedBudget::workers);
        // Include live orphans and directly invoked workers in the effective
        // width. Roots always acquire in the same order. Children need only
        // the execution lock, so cannot deadlock on the dispatch reservation.
        let execution = SharedBudget::acquire(dir, limit, timeout.saturating_sub(start.elapsed()))?;
        let workers = execution.workers();
        if let Some(outer) = &mut reservation {
            // Return any excess reservation after receiving a partial grant.
            for file in outer
                .held
                .iter_mut()
                .filter(|file| file.is_some())
                .skip(workers)
            {
                *file = None;
            }
        }
        Ok(Self {
            _reservation: reservation,
            // An isolated dispatcher never compiles. Each worker (including
            // a crash retry) must acquire its own execution slot instead.
            _execution: (!matches!(role, Role::Dispatcher)).then_some(execution),
            workers,
        })
    }
}

impl SharedBudget {
    pub(crate) fn workers(&self) -> usize {
        self.held.iter().flatten().count()
    }

    /// Timeout limits waiting for another root. A zero timeout still probes
    /// the slots once. A blocking filesystem operation cannot be cancelled.
    pub(crate) fn acquire(dir: &Path, requested: usize, timeout: Duration) -> io::Result<Self> {
        if requested == 0 || !dir.is_absolute() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "test workers require a positive count and an absolute lock directory",
            ));
        }
        fs::create_dir_all(dir).map_err(|e| context("create", dir, e))?;
        let mut waiting: [Option<File>; SLOTS] = [const { None }; SLOTS];
        let mut lease = Self {
            held: [const { None }; SLOTS],
        };
        let start = Instant::now();
        let interval = POLL.min((timeout / 4).max(Duration::from_millis(1)));
        loop {
            // Keep already opened handles across retries. Try all slots
            // even for a one-worker root if the first slot is occupied.
            for (index, slot) in waiting.iter_mut().enumerate() {
                let file = match slot {
                    Some(file) => file,
                    None => {
                        let path = dir.join(format!("worker-{index}.lock"));
                        let file = OpenOptions::new()
                            .read(true)
                            .write(true)
                            .create(true)
                            .truncate(false)
                            .open(&path)
                            .map_err(|e| context("open", &path, e))?;
                        slot.insert(file)
                    }
                };
                match file.try_lock() {
                    Ok(()) => {
                        lease.held[index] = slot.take();
                        if lease.workers() == requested {
                            return Ok(lease);
                        }
                    }
                    Err(TryLockError::WouldBlock) => continue,
                    Err(TryLockError::Error(e)) => {
                        return Err(context(
                            "lock",
                            &dir.join(format!("worker-{index}.lock")),
                            e,
                        ));
                    }
                }
            }
            if lease.workers() > 0 {
                return Ok(lease);
            }
            let remaining = timeout.saturating_sub(start.elapsed());
            if !remaining.is_zero() {
                std::thread::sleep(interval.min(remaining));
            }
            if start.elapsed() >= timeout {
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    format!(
                        "all {SLOTS} test worker slots busy in {} for {timeout:?}",
                        dir.display()
                    ),
                ));
            }
        }
    }
}

fn context(action: &str, path: &Path, source: io::Error) -> io::Error {
    io::Error::new(
        source.kind(),
        format!("{action} {}: {source}", path.display()),
    )
}
