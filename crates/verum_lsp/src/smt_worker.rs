//! Thread-isolated SMT worker for the LSP server.
//!
//! # Why this exists
//!
//! `verum_smt::RefinementVerifier` transitively holds a Z3 context
//! (`Rc<z3::ContextInternal>` plus `NonNull<_Z3_pattern>`) that is neither
//! `Send` nor `Sync`. The LSP server's custom `verum/*` methods are
//! registered with tower-lsp's `.custom_method`, whose trait bound
//! `for<'a> Method<&'a S, P, R>` in turn requires the returned future to be
//! `Send`. An `async fn` method on `Backend` that ever touches the verifier
//! captures that `!Send` state across an `.await` point, and the whole
//! future becomes non-Send — so the method can't be registered.
//!
//! The fix is to isolate all Z3 work behind a dedicated OS thread:
//!
//! - [`SmtWorker`] owns the verifier and runs a loop on a thread it
//!  spawns at startup. The verifier never leaves that thread.
//! - [`SmtWorkerHandle`] is the `Send + Sync + Clone` handle the rest of
//!  the LSP server talks to. It sends typed requests over a synchronous
//!  channel and awaits the response through a `tokio::sync::oneshot`.
//! - The request / response payloads only carry `Send` types (AST
//!  `Type` / `Expr`, `VerifyMode`, enums), so every step of the
//!  round-trip is `Send`.
//!
//! After the async handler awaits the oneshot, the resulting future
//! captures only Send types — tower-lsp's router accepts it.
//!
//! # Scope
//!
//! The worker is a compatibility shim today: one request type
//! (`VerifyRefinement`) covers the validate / promote / infer flows that
//! were previously inlined in `SmtRefinementChecker`. New SMT-backed
//! methods should extend [`SmtRequest`] rather than create a second
//! thread — a single Z3 context is enough for an interactive LSP workload,
//! and a single worker keeps ordering deterministic.

use std::sync::{Arc, OnceLock};
use std::sync::mpsc::{self, SyncSender};
use std::thread;
use std::time::Duration;

use tokio::sync::oneshot;
use verum_ast::{Expr, Type};
use verum_smt::{RefinementVerifier, VerificationError, VerifyMode};

/// Outcome of a single SMT refinement check.
///
/// Canonical home for the SMT-running surface AND the in-crate
/// refinement validator (which re-exports this type rather than
/// defining its own — pre-collapse the two were structural
/// duplicates kept in sync only by convention).
#[derive(Debug, Clone)]
pub enum SmtCheckResult {
    /// SMT proved the refinement holds.
    Valid,
    /// SMT found a counterexample; the raw model text is returned for
    /// diagnostic extraction.
    Invalid { model: String },
    /// SMT could not conclude — timeout, solver panic, unsupported
    /// theory, etc. Callers usually map this to a "soft" diagnostic.
    Unknown,
}

/// Discriminator for [`SmtCheckResult`] — zero-sized projection
/// used by metrics consumers that classify outcomes without
/// cloning the counterexample model string.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SmtCheckResultKind {
    Valid,
    Invalid,
    Unknown,
}

/// Static fact-pack for a [`SmtCheckResultKind`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SmtCheckResultKindMeta {
    /// Lower-snake-case wire form — used in telemetry surfaces.
    pub name: &'static str,
    /// SMT returned a *definite* verdict (Valid or Invalid).
    /// Inverse: `Unknown` is the unique non-definite kind.
    pub is_definite: bool,
    /// SMT returned the *positive* verdict (refinement holds).
    /// Singleton — only `Valid` flips this.
    pub is_positive: bool,
    /// Whether the variant carries a counterexample-model
    /// payload — pinned so downstream code that reaches into
    /// `Invalid.model` is decoupled from the per-variant match.
    pub carries_model: bool,
}

impl SmtCheckResultKind {
    /// All variants in declaration order.
    pub const ALL: &'static [SmtCheckResultKind] = &[
        SmtCheckResultKind::Valid,
        SmtCheckResultKind::Invalid,
        SmtCheckResultKind::Unknown,
    ];

    /// Static fact-pack.
    pub const fn meta(self) -> SmtCheckResultKindMeta {
        match self {
            SmtCheckResultKind::Valid => SmtCheckResultKindMeta {
                name: "valid",
                is_definite: true,
                is_positive: true,
                carries_model: false,
            },
            SmtCheckResultKind::Invalid => SmtCheckResultKindMeta {
                name: "invalid",
                is_definite: true,
                is_positive: false,
                carries_model: true,
            },
            SmtCheckResultKind::Unknown => SmtCheckResultKindMeta {
                name: "unknown",
                is_definite: false,
                is_positive: false,
                carries_model: false,
            },
        }
    }
}

impl SmtCheckResult {
    /// Discriminator projection — strip the model payload, keep
    /// the tag.
    pub const fn kind(&self) -> SmtCheckResultKind {
        match self {
            SmtCheckResult::Valid => SmtCheckResultKind::Valid,
            SmtCheckResult::Invalid { .. } => SmtCheckResultKind::Invalid,
            SmtCheckResult::Unknown => SmtCheckResultKind::Unknown,
        }
    }
}

/// Requests the worker understands. Each variant carries a
/// `oneshot::Sender` for the reply so the caller can `await` it.
enum SmtRequest {
    VerifyRefinement {
        ty: Type,
        context_expr: Option<Expr>,
        mode: VerifyMode,
        reply: oneshot::Sender<SmtCheckResult>,
    },
    /// Sentinel — drops the verifier and exits the worker thread cleanly.
    /// Sent automatically from `Drop` on the handle's last clone.
    Shutdown,
}

/// Handle to the SMT worker thread. Clone freely — all clones talk to
/// the same worker. `Send + Sync`.
///
/// Internal channel is a `SyncSender` with a small bound so a runaway
/// flood of validation requests applies back-pressure on the UI thread
/// rather than growing memory.
#[derive(Clone)]
pub struct SmtWorkerHandle {
    tx: Arc<OnceLock<SyncSender<SmtRequest>>>,
}

impl SmtWorkerHandle {
    /// Create a lazy worker handle that spawns the background verification
    /// thread on the first refinement check rather than on server startup
    /// (T5584 / M4A Stage 3).
    pub fn lazy() -> Self {
        Self {
            tx: Arc::new(OnceLock::new()),
        }
    }

    /// True once the background verification worker thread has been spawned.
    pub fn is_spawned(&self) -> bool {
        self.tx.get().is_some()
    }

    /// Spawn a dedicated OS thread that owns a `RefinementVerifier` and
    /// services `SmtRequest`s from the returned handle.
    ///
    /// The thread is named `verum-smt-worker` for visibility in profiler
    /// / `ps` output. It panics only if `std::thread::spawn` fails (OOM);
    /// the worker loop itself swallows verifier panics and returns
    /// [`SmtCheckResult::Unknown`] so a bad goal can't topple the server.
    pub fn spawn() -> Self {
        let handle = Self::lazy();
        let _ = handle.sender();
        handle
    }

    fn sender(&self) -> &SyncSender<SmtRequest> {
        self.tx.get_or_init(|| {
            // Bound of 32: enough to absorb a burst of saves across a
            // workspace without letting an unresponsive verifier queue up
            // unbounded work.
            let (tx, rx) = mpsc::sync_channel::<SmtRequest>(32);

            thread::Builder::new()
                .name("verum-smt-worker".into())
                .spawn(move || worker_loop(rx))
                .expect("failed to spawn verum-smt-worker");

            tx
        })
    }

    /// Run a refinement verification check against the worker.
    ///
    /// Returns [`SmtCheckResult::Unknown`] when the worker is gone
    /// (shutdown, panic) — the LSP server stays alive even if verification dies.
    pub async fn verify_refinement(
        &self,
        ty: Type,
        context_expr: Option<Expr>,
        mode: VerifyMode,
    ) -> SmtCheckResult {
        let (reply, wait) = oneshot::channel();
        let request = SmtRequest::VerifyRefinement {
            ty,
            context_expr,
            mode,
            reply,
        };
        if self.sender().send(request).is_err() {
            tracing::warn!("verification worker disappeared — returning Unknown");
            return SmtCheckResult::Unknown;
        }
        match wait.await {
            Ok(res) => res,
            Err(_canceled) => SmtCheckResult::Unknown,
        }
    }

    /// Run an SMT refinement check with an outer timeout.
    ///
    /// Distinct from the solver's own `smt_timeout`: this bounds the
    /// round-trip including queueing, so an unresponsive solver can't
    /// block `on-type` validation.
    pub async fn verify_refinement_with_timeout(
        &self,
        ty: Type,
        context_expr: Option<Expr>,
        mode: VerifyMode,
        timeout: Duration,
    ) -> SmtCheckResult {
        match tokio::time::timeout(timeout, self.verify_refinement(ty, context_expr, mode)).await {
            Ok(r) => r,
            Err(_) => SmtCheckResult::Unknown,
        }
    }
}

/// Worker-thread entry point. Owns the verifier for its lifetime and recycles
/// it periodically so solver arenas stay memory-bounded over multi-hour LSP
/// sessions (T0752).
fn worker_loop(rx: mpsc::Receiver<SmtRequest>) {
    const MAX_QUERIES_PER_VERIFIER: u64 = 512;
    let mut verifier = RefinementVerifier::new();
    let mut queries_since_reset: u64 = 0;

    for request in rx {
        match request {
            SmtRequest::Shutdown => break,
            SmtRequest::VerifyRefinement {
                ty,
                context_expr,
                mode,
                reply,
            } => {
                if queries_since_reset >= MAX_QUERIES_PER_VERIFIER {
                    verifier = RefinementVerifier::new();
                    queries_since_reset = 0;
                }
                queries_since_reset += 1;
                let ce_ref = context_expr.as_ref();
                // Catch panics from the verifier backend so a single broken
                // query can't take the whole worker down. A panic bubbles
                // up to the caller as `Unknown`.
                let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    verifier.verify_refinement(&ty, ce_ref, Some(mode))
                }));

                let result = match outcome {
                    Err(_panic) => {
                        tracing::error!("SMT verifier panicked — resetting verifier and returning Unknown");
                        verifier = RefinementVerifier::new();
                        queries_since_reset = 0;
                        SmtCheckResult::Unknown
                    }
                    Ok(Ok(_proof)) => SmtCheckResult::Valid,
                    Ok(Err(VerificationError::CannotProve {
                        counterexample: Some(ce),
                        ..
                    })) => SmtCheckResult::Invalid {
                        model: format!("{:?}", ce),
                    },
                    Ok(Err(VerificationError::CannotProve {
                        counterexample: None,
                        ..
                    }))
                    | Ok(Err(VerificationError::Timeout { .. }))
                    | Ok(Err(VerificationError::Unknown(_))) => SmtCheckResult::Unknown,
                    Ok(Err(_other)) => SmtCheckResult::Unknown,
                };

                // Reply best-effort: if the caller cancelled we drop.
                let _ = reply.send(result);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The handle must be `Send + Sync` — that is the whole point of
    /// this module. A compile-time assertion keeps future refactors
    /// honest.
    #[test]
    fn handle_is_send_and_sync() {
        fn assert_send<T: Send>() {}
        fn assert_sync<T: Sync>() {}
        assert_send::<SmtWorkerHandle>();
        assert_sync::<SmtWorkerHandle>();
    }

    /// Spawning a worker does not deadlock when no requests are sent.
    /// This guards against a regression where the worker loop would
    /// block before reading the channel.
    #[test]
    fn spawn_without_requests_is_fine() {
        let h = SmtWorkerHandle::spawn();
        assert!(h.is_spawned());
        // Drop the handle — the channel closes, the worker loop exits.
    }

    /// Lazy handle creation must not spawn any background thread until a
    /// verification request is actually issued (T5584 / M4A Stage 3).
    #[test]
    fn lazy_handle_defers_thread_spawn() {
        let h = SmtWorkerHandle::lazy();
        assert!(!h.is_spawned());
        let cloned = h.clone();
        assert!(!cloned.is_spawned());
    }

    /// Drift-pin: `SmtCheckResultKind` is the discriminator
    /// projection.  The canonical home for the type is here in
    /// `smt_worker`; `refinement_validation` re-exports it.
    /// Pins variant count, name partition, and the
    /// definite/positive/carries-model classifier flags.
    #[test]
    fn meta_pin_smt_check_result_kind_round_trip_and_partitions() {
        // 1. Variant count.
        assert_eq!(SmtCheckResultKind::ALL.len(), 3);

        // 2. Names + uniqueness.
        let mut seen = std::collections::HashSet::new();
        for k in SmtCheckResultKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case: {}",
                k,
                m.name
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
        }

        // 3. Definite-verdict partition — Valid + Invalid.
        //    Unknown is the unique non-definite kind.
        let definite: Vec<_> = SmtCheckResultKind::ALL
            .iter()
            .filter(|k| k.meta().is_definite)
            .copied()
            .collect();
        assert_eq!(
            definite,
            vec![SmtCheckResultKind::Valid, SmtCheckResultKind::Invalid],
        );

        // 4. Positive-verdict partition — Valid singleton.
        let positive: Vec<_> = SmtCheckResultKind::ALL
            .iter()
            .filter(|k| k.meta().is_positive)
            .copied()
            .collect();
        assert_eq!(positive, vec![SmtCheckResultKind::Valid]);

        // 5. carries_model partition — Invalid singleton (the
        //    counterexample-payload variant).
        let with_model: Vec<_> = SmtCheckResultKind::ALL
            .iter()
            .filter(|k| k.meta().carries_model)
            .copied()
            .collect();
        assert_eq!(with_model, vec![SmtCheckResultKind::Invalid]);

        // 6. Cross-cutting: positive ⇒ definite (a positive
        //    verdict means the SMT solver concluded).
        for k in SmtCheckResultKind::ALL {
            let m = k.meta();
            assert!(
                !m.is_positive || m.is_definite,
                "{:?}: positive ⇒ definite invariant",
                k
            );
        }

        // 7. Live-payload kind() projection.
        assert_eq!(SmtCheckResult::Valid.kind(), SmtCheckResultKind::Valid);
        assert_eq!(
            SmtCheckResult::Invalid {
                model: "(model …)".into()
            }
            .kind(),
            SmtCheckResultKind::Invalid,
        );
        assert_eq!(SmtCheckResult::Unknown.kind(), SmtCheckResultKind::Unknown);
    }

    /// Alias contract: `refinement_validation::SmtCheckResult` is
    /// a `pub use` re-export of `smt_worker::SmtCheckResult` —
    /// asserts the two paths refer to the same type.
    #[test]
    fn smt_check_result_alias_contract() {
        // Compile-time alias check.
        let v: crate::refinement_validation::SmtCheckResult =
            SmtCheckResult::Valid;
        assert!(matches!(v, SmtCheckResult::Valid));

        let i: SmtCheckResult = crate::refinement_validation::SmtCheckResult::Invalid {
            model: "x".into(),
        };
        assert_eq!(i.kind(), SmtCheckResultKind::Invalid);
    }
}
