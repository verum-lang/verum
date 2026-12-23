//! Theorem / lemma / corollary proof verification orchestration.
//!
//! Extracted from `pipeline.rs` (#106 Phase 2) so the proof-verification
//! orchestration is independently reviewable. The single public entry
//! `verify_theorem_proofs` walks every `theorem` / `lemma` / `corollary`
//! in the module and dispatches to the appropriate proof-verification
//! strategy:
//!
//!  * Tactic proofs → ProofSearchEngine (automated tactic application).
//!  * Term proofs → Z3 formula translation + satisfiability check.
//!  * Structured → weakest-precondition calculus.
//!  * Method proofs → induction / cases via WP engine.
//!
//! The closure-cache fast path (#79 / #88) keys each verdict on a
//! blake3 hash of the theorem signature + proof body + sorted+deduped
//! `@framework(...)` citations. Cache hits skip the SMT round entirely.

use std::time::{Duration, Instant};

use anyhow::Result;
use tracing::{debug, info, warn};

use verum_ast::Module;
use verum_smt::Context as SmtContext;

use super::CompilationPipeline;

impl<'s> CompilationPipeline<'s> {
    /// Process all `theorem`, `lemma`, and `corollary` declarations in
    /// the module.
    pub(super) fn verify_theorem_proofs(&self, module: &Module) -> Result<()> {
        use crate::phases::contract_verification_diagnostics::ContractVerificationDiagnostic;
        use crate::phases::proof_verification::{
            ProofVariants, ProofVerificationPolicy, ProofVerificationResult, build_refinement_alias_map,
            check_theorem_honesty_with_policy, has_draft_admit_attribute,
            verify_proof_body_with_policy,
        };
        use verum_diagnostics::Severity;
        use verum_smt::proof_search::{HintsDatabase, ProofSearchEngine};
        use verum_verification::contract_honesty::{HonestyRule, check_axiom_honesty};

        let opts = self.session.options();
        let is_strict_verification = opts.is_release()
            || matches!(
                opts.verify_strategy,
                crate::options::VerifyStrategy::Thorough
                    | crate::options::VerifyStrategy::Certified
            );
        let session_draft_mode = opts
            .cfg_features
            .iter()
            .any(|f| matches!(f.as_str(), "draft" | "allow_admits"))
            || opts
                .cfg_custom
                .iter()
                .any(|(k, v)| k.as_str() == "proof_mode" && v.as_str() == "draft")
            || has_draft_admit_attribute(module.attributes.as_slice());

        // Flatten every nominal refinement alias in this module so
        // downstream `verify_proof_body_with_aliases` can materialise
        // hypotheses for parameters typed as aliases (e.g.
        // `n: FanoDim` → `n == 7`).
        let alias_map = build_refinement_alias_map(module);

        let mut theorem_count = 0u32;
        let mut verified_count = 0u32;
        let mut failed_count = 0u32;
        let mut axiom_count = 0u32;
        let mut cache_hits = 0u32;
        let mut cache_misses = 0u32;

        // Optional closure-cache wiring (#79 / #88). When enabled,
        // each theorem proof's verdict is keyed on a blake3 closure
        // hash of its signature + proof body + sorted+deduped
        // citations (+ kernel version). Cache hits skip the SMT /
        // kernel re-check entirely.
        let closure_cache: Option<verum_verification::closure_cache::FilesystemCacheStore> =
            if self.session.options().closure_cache_enabled {
                let root = match &self.session.options().closure_cache_root {
                    Some(p) => p.clone(),
                    None => {
                        let parent = self
                            .session
                            .options()
                            .input
                            .parent()
                            .map(|p| p.to_path_buf())
                            .unwrap_or_else(|| std::path::PathBuf::from("."));
                        parent
                            .join("target")
                            .join(".verum_cache")
                            .join("closure-hashes")
                    }
                };
                match verum_verification::closure_cache::FilesystemCacheStore::new(&root) {
                    Ok(s) => {
                        debug!(
                            "Closure cache enabled at {} (kernel={})",
                            root.display(),
                            verum_verification::closure_cache::KERNEL_VERSION.as_str()
                        );
                        Some(s)
                    }
                    Err(e) => {
                        warn!(
                            "Closure cache requested but could not open at {}: {} \
                             — proceeding without cache",
                            root.display(),
                            e
                        );
                        None
                    }
                }
            } else {
                None
            };

        let timeout_ms = self.session.options().smt_timeout_secs * 1000;
        let timeout = Duration::from_millis(timeout_ms);

        use crate::phases::proof_dependencies;
        let ordered = proof_dependencies::ordered(module, None);
        if ordered.is_empty() {
            return Ok(());
        }
        let empty = super::MountedProofTypes::new();
        let bindings = self.mounted_proof_types.get(&module.file_id).unwrap_or(&empty);
        let mounted = crate::phases::proof_verification::mounted_types(bindings);
        let variant_facts = ProofVariants::collect(module, &mounted);
        let variants = variant_facts.types.iter()
            .filter(|(_, names)| !names.is_empty())
            .map(|(name, names)| (name.clone(), names.clone().into()))
            .collect();
        let mut hints_db = HintsDatabase::with_core();
        proof_dependencies::seed_assumptions(&mut hints_db, &ordered, &alias_map, &variants);
        let mut hint_digest = blake3::Hasher::new();
        let mut proof_engine = ProofSearchEngine::with_hints(hints_db);
        variant_facts.register_theorems(&mut proof_engine);

        // Refinement reflection: scan the module for pure,
        // single-expression functions and translate their bodies to
        // SMT-LIB via the Expr→SMT-LIB translator. Successfully
        // translated definitions are registered as axioms in the
        // proof engine so `proof by auto` can unfold user function
        // calls through Z3.
        //

        // Conservative: functions that can't be translated (multi-
        // statement bodies, unsupported operators, closures, etc.)
        // yield no axiom. A DECLARED-`pure` one still yields its
        // SIGNATURE, so the name exists as an uninterpreted symbol and
        // a goal mentioning it fails on its merits instead of on
        // well-formedness; anything not declared `pure` is skipped
        // entirely (T0905). No incorrect axiom is ever emitted either
        // way.
        //
        // NOTE for whoever tightens this next: the loop below passes
        // EVERY function, so the "pure" in the paragraph above is a
        // property of the reflection gates, not of this filter. The
        // definitional path has no purity gate at all — impure
        // functions are excluded only INCIDENTALLY, by their bodies
        // failing to translate.
        {
            use verum_smt::expr_to_smtlib::{ReflectionTypeEnv, try_reflect_function_with_env};
            use verum_smt::refinement_reflection::RefinementReflectionRegistry;

            // Module type facts (record fields, protocol/impl method
            // signatures) let predicate bodies over record witnesses
            // and protocol receivers reflect as projection symbols
            // instead of being refused outright (T0843).
            let mut reflection_env = ReflectionTypeEnv::from_module(module);
            reflection_env.bind_mounted_types(&mounted);
            let mut registry = RefinementReflectionRegistry::new();
            variant_facts.register_reflection(&mut registry);
            for item in &module.items {
                if let verum_ast::ItemKind::Function(func_decl) = &item.kind {
                    if let Some(rf) = try_reflect_function_with_env(func_decl, &reflection_env) {
                        let _ = registry.register(rf);
                    }
                }
            }
            // T0489 soundness gate: an entry whose body names an
            // undeclared symbol poisons the entire SMT-LIB block. The
            // registry now closes itself under the call graph and omits
            // such entries; report each omission loudly so it is never
            // silent.
            for skip in registry.open_entry_drops() {
                tracing::warn!(
                    "refinement reflection: skipping `{}` — its body references `{}`, \
                     which is neither a parameter nor another reflected function; \
                     reflecting it would invalidate the module's entire SMT block. \
                     Other reflections are unaffected.",
                    skip.name.as_str(),
                    skip.missing_symbol.as_str(),
                );
            }
            if !registry.is_empty() {
                tracing::debug!(
                    "Refinement reflection: {} function(s) reflected as SMT axioms",
                    registry.len()
                );
                proof_engine.set_reflection_registry(registry);
            }
        }

        let smt_config = verum_smt::context::ContextConfig {
            timeout: Some(timeout),
            ..Default::default()
        };
        let smt_ctx = SmtContext::with_config(smt_config);

        // #188 / #318 — pre-build the workspace ApplyGraph so any
        // kernel-bridge discharge failure can list downstream theorems
        // that transitively depend on the failing axiom. The graph is
        // built once per `verify_theorem_proofs` call from the current
        // module's items, plus optional sibling modules cached in the
        // session. Performance: O(N + E) AST walk; sub-millisecond on
        // a 50-theorem corpus, and only the failure path consumes it.
        let apply_graph = build_apply_graph_for_session(self, module);

        // Helper implementations and record declarations participate in the
        // source judgment. Hash the actual elaboration input once per module.
        let closure_cache = closure_cache
            .map(|store| {
                let mut hash = blake3::Hasher::new();
                // Mounted constructor lists affect proof search even when
                // the theorem source itself is byte-for-byte unchanged.
                // A provider can change without changing the importer. Include
                // both identity and shape in deterministic source-name order.
                let mut imports: verum_common::List<_> = bindings.iter()
                    .map(|(name, (owner, index))| (name, owner.path.to_string(), &owner.ast.items[*index]))
                    .collect();
                imports.sort_unstable_by(|a, b| a.0.cmp(b.0));
                serde_json::to_writer(&mut hash, &(module, &variant_facts.types, imports))
                    .map(|()| (store, hash.finalize()))
            })
            .transpose()?;

        for item in ordered {
            if let verum_ast::ItemKind::Axiom(axiom) = &item.kind {
                // Kernel-discharged bridge axioms carry their soundness proof in
                // `verum_kernel::dispatch_intrinsic`, not in syntactic clauses.
                let is_kernel_bridge = axiom
                    .attributes
                    .iter()
                    .any(|a| a.is_named("kernel_discharge") || a.is_named("audit_anchor"));
                if !is_kernel_bridge {
                    for violation in check_axiom_honesty(axiom) {
                        let severity = match violation.rule {
                            HonestyRule::AssumptionEchoing if !is_strict_verification => {
                                Severity::Warning
                            }
                            _ => Severity::Error,
                        };
                        if matches!(severity, Severity::Error) {
                            failed_count += 1;
                        }
                        self.session.emit_diagnostic(
                            ContractVerificationDiagnostic::honesty_violation(
                                "axiom",
                                axiom.name.name.as_str(),
                                &violation,
                                axiom.span,
                                severity,
                            ),
                        );
                    }
                }
                continue;
            }

            let (thm, kind_name) = match &item.kind {
                verum_ast::ItemKind::Theorem(t) => (t, "theorem"),
                verum_ast::ItemKind::Lemma(t) => (t, "lemma"),
                verum_ast::ItemKind::Corollary(t) => (t, "corollary"),
                _ => continue,
            };
            theorem_count += 1;

            let item_draft =
                session_draft_mode || has_draft_admit_attribute(thm.attributes.as_slice());
            let policy = if is_strict_verification && !item_draft {
                ProofVerificationPolicy::strict()
            } else if is_strict_verification && item_draft {
                ProofVerificationPolicy {
                    allow_admits: true,
                    ..ProofVerificationPolicy::strict()
                }
            } else {
                ProofVerificationPolicy::draft()
            };

            let has_unsafe_admit = thm
                .proof
                .as_ref()
                .is_some_and(|body| body.contains_unsafe());

            if thm.proof.is_none() {
                axiom_count += 1;
                let (hard_violations, warn_violations) =
                    check_theorem_honesty_with_policy(thm, policy);
                for v in &warn_violations {
                    self.session.emit_diagnostic(
                        ContractVerificationDiagnostic::honesty_violation(
                            kind_name,
                            thm.name.name.as_str(),
                            v,
                            thm.span,
                            Severity::Warning,
                        ),
                    );
                }
                for v in &hard_violations {
                    failed_count += 1;
                    self.session.emit_diagnostic(
                        ContractVerificationDiagnostic::honesty_violation(
                            kind_name,
                            thm.name.name.as_str(),
                            v,
                            thm.span,
                            Severity::Error,
                        ),
                    );
                }
                debug!(
                    "{} '{}' accepted as axiom (no proof body)",
                    kind_name, thm.name.name
                );
                continue;
            }

            // Anti-reward-hacking contract honesty gate (`ARH-001..004`) runs
            // before proof search / cache lookup so vacuous specifications
            // cannot pass or poison the closure cache.
            if !(has_unsafe_admit && policy.allow_admits) {
                let (hard_violations, warn_violations) =
                    check_theorem_honesty_with_policy(thm, policy);
                for v in &warn_violations {
                    self.session.emit_diagnostic(
                        ContractVerificationDiagnostic::honesty_violation(
                            kind_name,
                            thm.name.name.as_str(),
                            v,
                            thm.span,
                            Severity::Warning,
                        ),
                    );
                }
                if !hard_violations.is_empty() {
                    failed_count += 1;
                    for v in &hard_violations {
                        self.session.emit_diagnostic(
                            ContractVerificationDiagnostic::honesty_violation(
                                kind_name,
                                thm.name.name.as_str(),
                                v,
                                thm.span,
                                Severity::Error,
                            ),
                        );
                    }
                    continue;
                }
            }

            debug!(
                "Verifying {} '{}' ({} requires, {} ensures)",
                kind_name,
                thm.name.name,
                thm.requires.len(),
                thm.ensures.len()
            );

            // Closure-cache fast path (#79 / #88). Compute fingerprint
            // and probe the cache before invoking the SMT engine. On
            // hit we serve the cached verdict; on miss we run the
            // engine and persist the new verdict. No-op when
            // closure_cache is None.
            let cache_outcome = closure_cache.as_ref().map(|(store, module_digest)| {
                use verum_verification::closure_cache::{
                    CachedVerdict, ClosureFingerprint, cached_check,
                };
                // The module digest also binds the theorem to the source definitions
                // visible during local reflection and word verification, plus the
                // active verification policy so draft admits cannot poison strict builds.
                let signature_payload = format!(
                    "module={}|hints={}|policy={}/{}/{}/{}|{}|requires={:?}|ensures={:?}|prop={:?}",
                    module_digest,
                    hint_digest.finalize(),
                    policy.allow_admits as u8,
                    policy.enforce_contract_honesty as u8,
                    policy.reject_assumption_echoing as u8,
                    policy.reject_ground_arithmetic_vacuity as u8,
                    thm.name.name.as_str(),
                    thm.requires,
                    thm.ensures,
                    thm.proposition,
                );
                // Body payload: proof body rendering.
                let body_payload = format!("{:?}", thm.proof);
                // Citations: every @framework("name", "citation") on
                // this declaration. Sorted+deduped inside `compute`.
                let mut citations: Vec<String> = Vec::new();
                for a in &thm.attributes {
                    if a.is_named("framework") {
                        citations.push(format!("{:?}", a));
                    }
                }
                let cite_refs: Vec<&str> = citations.iter().map(String::as_str).collect();
                let fp = ClosureFingerprint::compute(
                    verum_verification::closure_cache::KERNEL_VERSION.as_str(),
                    signature_payload.as_bytes(),
                    body_payload.as_bytes(),
                    &cite_refs,
                );

                cached_check(store, thm.name.name.as_str(), &fp, || {
                    // The verify closure: runs the actual SMT engine
                    // and projects its verdict onto CachedVerdict.
                    let verify_start = Instant::now();
                    match verify_proof_body_with_policy(
                        &mut proof_engine,
                        &smt_ctx,
                        thm,
                        &alias_map,
                        Some(&apply_graph),
                        Some(module),
                        &mounted,
                        policy,
                    ) {
                        ProofVerificationResult::Verified(cert) => {
                            let elapsed = verify_start.elapsed().as_millis() as u64;
                            verified_count += 1;
                            info!(
                                "✓ {} '{}' verified ({} steps, {:.1}ms)",
                                kind_name,
                                thm.name.name,
                                cert.steps.len(),
                                cert.total_duration.as_secs_f64() * 1000.0
                            );
                            if cert.has_incomplete_steps() {
                                self.emit_admitted_proof_warning(thm, kind_name);
                            }
                            CachedVerdict::Ok {
                                elapsed_ms: elapsed,
                                admitted: cert.has_incomplete_steps(),
                            }
                        }
                        ProofVerificationResult::Failed { unproved, .. } => {
                            failed_count += 1;
                            warn!(
                                "✗ {} '{}' verification failed ({} unproved goal(s))",
                                kind_name,
                                thm.name.name,
                                unproved.len()
                            );
                            for goal in &unproved {
                                debug!("  unproved: {:?}", goal.goal);
                                for s in &goal.suggestions {
                                    debug!("    hint: {}", s);
                                }
                            }
                            self.emit_theorem_proof_failure(thm, kind_name, &unproved);
                            CachedVerdict::Failed {
                                reason: verum_common::Text::from(format!(
                                    "{} unproved goal(s)",
                                    unproved.len()
                                )),
                            }
                        }
                    }
                })
            });

            let mut publish = false;
            match cache_outcome {
                Some(outcome) => {
                    use verum_verification::closure_cache::{CachedCheckOutcome, CachedVerdict};
                    publish = matches!(outcome.verdict(), CachedVerdict::Ok { admitted: false, .. });
                    if let CachedCheckOutcome::Hit { cached, .. } = &outcome {
                        cache_hits += 1;
                        verified_count += 1; // Cached Ok counts as verified.
                        // An admitted proof stays loud on every
                        // compilation — the cache carries the flag so
                        // hits re-emit the warning without SMT work.
                        if let verum_verification::closure_cache::CachedVerdict::Ok {
                            admitted: true,
                            ..
                        } = &cached.verdict
                        {
                            self.emit_admitted_proof_warning(thm, kind_name);
                        }
                        debug!(
                            "✓ {} '{}' cached (hit, recorded_at={})",
                            kind_name, thm.name.name, cached.recorded_at,
                        );
                    } else {
                        cache_misses += 1;
                    }
                }
                None => {
                    // No cache configured — run the engine directly.
                    match verify_proof_body_with_policy(
                        &mut proof_engine,
                        &smt_ctx,
                        thm,
                        &alias_map,
                        Some(&apply_graph),
                        Some(module),
                        &mounted,
                        policy,
                    ) {
                        ProofVerificationResult::Verified(cert) => {
                            publish = !cert.has_incomplete_steps();
                            verified_count += 1;
                            info!(
                                "✓ {} '{}' verified ({} steps, {:.1}ms)",
                                kind_name,
                                thm.name.name,
                                cert.steps.len(),
                                cert.total_duration.as_secs_f64() * 1000.0
                            );
                            if cert.has_incomplete_steps() {
                                self.emit_admitted_proof_warning(thm, kind_name);
                            }
                        }
                        ProofVerificationResult::Failed { unproved, .. } => {
                            failed_count += 1;
                            warn!(
                                "✗ {} '{}' verification failed ({} unproved goal(s))",
                                kind_name,
                                thm.name.name,
                                unproved.len()
                            );
                            for goal in &unproved {
                                debug!("  unproved: {:?}", goal.goal);
                                for s in &goal.suggestions {
                                    debug!("    hint: {}", s);
                                }
                            }
                            self.emit_theorem_proof_failure(thm, kind_name, &unproved);
                        }
                    }
                }
            }
            if publish {
                proof_dependencies::insert_theorem(
                    proof_engine.hints_mut(),
                    thm,
                    &alias_map,
                    &variants,
                );
                let name = thm.name.as_str().as_bytes();
                hint_digest.update(&(name.len() as u64).to_le_bytes());
                hint_digest.update(name);
            }
        }

        if theorem_count > 0 {
            let stats = proof_engine.stats();
            info!(
                "Theorem verification: {}/{} verified, {} failed, {} axioms \
                 (search: {} attempts, {} hits)",
                verified_count,
                theorem_count - axiom_count,
                failed_count,
                axiom_count,
                stats.total_attempts,
                stats.successes
            );
            if closure_cache.is_some() {
                let total_decisions = cache_hits + cache_misses;
                let ratio = if total_decisions == 0 {
                    0.0
                } else {
                    cache_hits as f64 / total_decisions as f64
                };
                info!(
                    "Closure cache: {} hit(s), {} miss(es), {:.1}% hit-ratio",
                    cache_hits,
                    cache_misses,
                    ratio * 100.0,
                );
            }
        }

        Ok(())
    }

    /// E0319 — a written proof that does not discharge is a compile
    /// error, exactly like a type error (PROOF-TACTIC-ACCEPT-1 /
    /// T0105). Before this gate the outcome was a `tracing` warn —
    /// invisible at default log levels — and the build proceeded, so
    /// invalid proofs passed silently. The in-language escape hatches
    /// stay available and explicit: drop the proof body (axiom) or
    /// admit it (`proof by admit` → W0319 warning).
    fn emit_theorem_proof_failure(
        &self,
        thm: &verum_ast::decl::TheoremDecl,
        kind_name: &str,
        unproved: &verum_common::List<crate::phases::proof_verification::UnprovedSubgoal>,
    ) {
        let mut message = format!(
            "{} '{}' proof failed verification: {} unproved goal(s)",
            kind_name,
            thm.name.name,
            unproved.len()
        );
        for goal in unproved.iter().take(3) {
            message.push_str(&format!("\n  unproved: {}", goal.goal));
            if let Some(hint) = goal.suggestions.iter().next() {
                message.push_str(&format!("\n    hint: {}", hint));
            }
        }
        if unproved.len() > 3 {
            message.push_str(&format!("\n  … and {} more", unproved.len() - 3));
        }
        self.session
            .emit_diagnostic(verum_diagnostics::Diagnostic::new_error(
                message,
                self.session.convert_span(thm.span),
                "E0319",
            ));
    }

    /// W0319 — an admitted proof (`admit` / `sorry` anywhere in the
    /// proof body) compiles but stays loud on EVERY compilation,
    /// including closure-cache hits: the proposition is unverified
    /// and downstream reasoning must not trust it.
    fn emit_admitted_proof_warning(&self, thm: &verum_ast::decl::TheoremDecl, kind_name: &str) {
        self.session
            .emit_diagnostic(verum_diagnostics::Diagnostic::new_warning(
                format!(
                    "{} '{}' proof is admitted (admit/sorry) — the proposition is UNVERIFIED",
                    kind_name, thm.name.name
                ),
                self.session.convert_span(thm.span),
                "W0319",
            ));
    }
}

/// Build a workspace-wide [`ApplyGraph`](verum_kernel::soundness::apply_graph::ApplyGraph)
/// for the current verification run. Walks the current module plus
/// every other module already cached in the [`Session`] so the graph
/// covers the full corpus visible to this compilation.
///
/// **Why per-call rebuild** (#188 / #318): the graph is small (< 1000
/// edges on the MSFS corpus, sub-millisecond construction) and its
/// only consumer is the bridge-discharge failure path. Per-call
/// rebuild keeps the API zero-state — no cache invalidation, no
/// stale data when the session adds modules between calls.
///
/// **Single-module fallback**: when the session hasn't cached any
/// other modules (single-file `verum check`), the graph contains
/// only the current module's symbols. The dependent-theorems lookup
/// silently returns an empty list in that case — the dispatcher
/// reason still surfaces via `e.reason`, so the diagnostic
/// degrades gracefully.
fn build_apply_graph_for_session<'s>(
    pipeline: &CompilationPipeline<'s>,
    current_module: &Module,
) -> verum_kernel::soundness::apply_graph::ApplyGraph {
    use verum_kernel::soundness::apply_graph::build_apply_graph_from_modules;

    // Collect cached sibling modules from the session, plus the
    // current module that's not yet cached (compilation pipeline
    // caches AFTER verification runs).
    let cached: Vec<verum_common::Shared<Module>> = pipeline
        .session
        .iter_cached_modules()
        .into_iter()
        .collect();
    let mut module_refs: Vec<&Module> = cached.iter().map(|m| m.as_ref()).collect();
    module_refs.push(current_module);
    build_apply_graph_from_modules(&module_refs)
}
