//! SMT-based verification pass.
//!
//! Generates verification conditions for each function and
//! discharges them through the Z3 SMT backend. Includes a kernel-
//! recheck preamble (#186) that runs the K-rules before SMT — a
//! K-rule rejection short-circuits the SMT round because no SMT
//! proof can recover from a kernel formation error.

use std::time::Instant;

use verum_ast::{FunctionDecl, Module};
use verum_common::{List, Maybe, Text};
use verum_smt::context::Context as SmtContext;

use crate::context::VerificationContext;
use crate::integration::HoareZ3Verifier;
use crate::kernel_recheck::KernelRecheck;
use crate::level::VerificationLevel;
use crate::protocol_axioms::{
    ProtocolAxiomOutcome, ProtocolAxiomStatus, verify_module_protocol_axioms,
};
use crate::vcgen::VCGenerator;

use super::{VerificationError, VerificationPass, VerificationResult};

/// SMT-based verification pass that uses Z3 to verify generated VCs.
///
/// 1. Generates verification conditions for each function.
/// 2. Sends VCs to Z3 for automated theorem proving.
/// 3. Collects results including counterexamples for failures.
#[derive(Debug)]
pub struct SmtVerificationPass {
    /// Verification timeout in milliseconds
    timeout_ms: u32,
    /// Enable proof generation for certification
    generate_proofs: bool,
    /// `@verify(thorough)` contract: termination obligations are
    /// mandatory — a loop with no `decreases` measure yields a
    /// failing Termination VC. Threaded into every [`VCGenerator`]
    /// this pass constructs; per-function `@verify(thorough)` /
    /// `@verify(certified)` attributes force it regardless. (T0671)
    mandatory_termination: bool,
    /// Whether `admit`/`sorry` tactics are allowed in protocol axiom proofs
    /// (fail-closed `false` by default).
    allow_admits: bool,
    /// Verification results
    results: List<SmtVerificationResult>,
    /// Protocol axiom obligation outcomes collected across `implement` blocks (`T0989`).
    protocol_axiom_outcomes: List<ProtocolAxiomOutcome>,
    /// Statistics
    stats: SmtVerificationStats,
}

/// Result of SMT verification for a single function.
#[derive(Debug, Clone)]
pub struct SmtVerificationResult {
    /// Function name
    pub function_name: Text,
    /// Total number of VCs generated
    pub vc_count: usize,
    /// Number of VCs proven valid
    pub proven_count: usize,
    /// Number of VCs that failed (counterexample found)
    pub failed_count: usize,
    /// Number of VCs with unknown result (timeout)
    pub unknown_count: usize,
    /// Detailed results for each VC
    pub vc_results: List<VCVerificationResult>,
    /// Verification time in milliseconds
    pub time_ms: u64,
}

/// Result of verifying a single VC.
#[derive(Debug, Clone)]
pub struct VCVerificationResult {
    /// VC description
    pub description: Text,
    /// Verification status
    pub status: VCStatus,
    /// Counterexample if status is Invalid
    pub counterexample: Maybe<Text>,
    /// Verification time in milliseconds
    pub time_ms: u64,
}

/// Status of a verification condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VCStatus {
    /// VC is valid (proven by SMT solver)
    Valid,
    /// VC is invalid (counterexample found)
    Invalid,
    /// Unknown result (timeout or complexity limit)
    Unknown,
    /// Skipped (runtime-only verification)
    Skipped,
}

/// Statistics for SMT verification.
#[derive(Debug, Clone, Default)]
pub struct SmtVerificationStats {
    /// Total VCs generated
    pub total_vcs: usize,
    /// VCs proven valid
    pub proven: usize,
    /// VCs with counterexamples
    pub failed: usize,
    /// VCs with unknown result
    pub unknown: usize,
    /// VCs skipped
    pub skipped: usize,
    /// Total verification time in milliseconds
    pub total_time_ms: u64,
}

impl SmtVerificationStats {
    /// Get success rate (proven / (proven + failed)).
    pub fn success_rate(&self) -> f64 {
        let attempted = self.proven + self.failed;
        if attempted == 0 {
            1.0
        } else {
            self.proven as f64 / attempted as f64
        }
    }

    /// Get completion rate (non-unknown / total).
    pub fn completion_rate(&self) -> f64 {
        let non_unknown = self.proven + self.failed + self.skipped;
        if self.total_vcs == 0 {
            1.0
        } else {
            non_unknown as f64 / self.total_vcs as f64
        }
    }
}

impl SmtVerificationPass {
    /// Create a new SMT verification pass with default settings.
    pub fn new() -> Self {
        Self {
            timeout_ms: 30000, // 30 second default timeout
            generate_proofs: false,
            mandatory_termination: false,
            allow_admits: false,
            results: List::new(),
            protocol_axiom_outcomes: List::new(),
            stats: SmtVerificationStats::default(),
        }
    }

    /// Configure whether `admit`/`sorry` tactics are permitted during protocol
    /// axiom verification (fail-closed `false` by default).
    pub fn with_allow_admits(mut self, allow: bool) -> Self {
        self.allow_admits = allow;
        self
    }

    /// Protocol axiom outcomes from the most recent pass run (`T0989`).
    pub fn protocol_axiom_outcomes(&self) -> &List<ProtocolAxiomOutcome> {
        &self.protocol_axiom_outcomes
    }

    /// Set verification timeout in milliseconds.
    pub fn with_timeout(mut self, timeout_ms: u32) -> Self {
        self.timeout_ms = timeout_ms;
        self
    }

    /// Make termination obligations mandatory (`@verify(thorough)`
    /// semantics) for every function this pass verifies. (T0671)
    pub fn with_mandatory_termination(mut self, on: bool) -> Self {
        self.mandatory_termination = on;
        self
    }

    /// Enable proof generation.
    pub fn with_proofs(mut self) -> Self {
        self.generate_proofs = true;
        self
    }

    /// Get verification results.
    pub fn results(&self) -> &List<SmtVerificationResult> {
        &self.results
    }

    /// Get verification statistics.
    pub fn stats(&self) -> &SmtVerificationStats {
        &self.stats
    }

    /// Verify a single function.
    fn verify_function(
        &self,
        func: &FunctionDecl,
        ctx: &VerificationContext,
        smt_context: &SmtContext,
        contract_table: &crate::vcgen::SymbolTable,
    ) -> SmtVerificationResult {
        let start = Instant::now();
        let func_name = Text::from(func.name.as_str());

        // Check if this function should be verified
        // Use current scope level since we don't track per-function levels
        let level = ctx.current_level();
        if level == VerificationLevel::Runtime {
            // Skip SMT verification for runtime-only functions
            return SmtVerificationResult {
                function_name: func_name,
                vc_count: 0,
                proven_count: 0,
                failed_count: 0,
                unknown_count: 0,
                vc_results: List::new(),
                time_ms: start.elapsed().as_millis() as u64,
            };
        }

        // V3 (#186) — kernel-recheck preamble. Walk every
        // refinement type appearing in the function's parameters /
        // return type and run K-Refine-omega before SMT. A failed
        // K-rule surfaces as an Invalid VC with the kernel
        // diagnostic in the description; this is strictly *cheaper*
        // than SMT (linear in term size, no solver call) and a
        // K-rule failure is a hard formation error that no SMT
        // proof can recover, so it's correct to short-circuit
        // before VC generation.
        let kernel_outcomes = KernelRecheck::recheck_function(func);
        let mut preamble_results: List<VCVerificationResult> = List::new();
        let mut preamble_failures = 0usize;
        for (label, outcome) in kernel_outcomes.iter() {
            match outcome {
                Ok(()) => {
                    preamble_results.push(VCVerificationResult {
                        description: label.clone(),
                        status: VCStatus::Valid,
                        counterexample: None,
                        time_ms: 0,
                    });
                }
                Err(err) => {
                    preamble_failures += 1;
                    preamble_results.push(VCVerificationResult {
                        description: label.clone(),
                        status: VCStatus::Invalid,
                        counterexample: Some(Text::from(format!("{}", err))),
                        time_ms: 0,
                    });
                }
            }
        }
        if preamble_failures > 0 {
            // K-rule rejection is a hard error — skip SMT entirely.
            return SmtVerificationResult {
                function_name: func_name,
                vc_count: preamble_results.len(),
                proven_count: 0,
                failed_count: preamble_failures,
                unknown_count: 0,
                vc_results: preamble_results,
                time_ms: start.elapsed().as_millis() as u64,
            };
        }

        // Generate verification conditions. The module contract
        // table makes call sites yield precondition obligations —
        // an empty-table generator silently skips every one
        // (T0657).
        let mut vc_gen = VCGenerator::new()
            .with_mandatory_termination(self.mandatory_termination)
            .with_symbol_table(contract_table.clone());
        let vcs = vc_gen.generate_vcs(func);

        // Create Z3 verifier
        let verifier = HoareZ3Verifier::new(smt_context).with_timeout(self.timeout_ms);

        let mut vc_results = List::new();
        let mut proven_count = 0;
        let mut failed_count = 0;
        let mut unknown_count = 0;

        // Verify each VC
        for vc in vcs.iter() {
            let vc_start = Instant::now();

            // Convert VC formula to Hoare logic formula and verify
            let formula = vc.to_formula();
            let result = verifier.verify_formula(&formula);

            let (status, counterexample) = match result {
                Ok(hoare_result) if hoare_result.valid => {
                    proven_count += 1;
                    (VCStatus::Valid, None)
                }
                Ok(hoare_result) => {
                    failed_count += 1;
                    let ce = hoare_result
                        .counterexample
                        .map(|ce| {
                            let parts: Vec<String> =
                                ce.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
                            Text::from(parts.join(", "))
                        })
                        .unwrap_or_else(|| Text::from("no counterexample available"));
                    (VCStatus::Invalid, Some(ce))
                }
                Err(_) => {
                    unknown_count += 1;
                    (VCStatus::Unknown, None)
                }
            };

            vc_results.push(VCVerificationResult {
                description: vc.description.clone(),
                status,
                counterexample,
                time_ms: vc_start.elapsed().as_millis() as u64,
            });
        }

        SmtVerificationResult {
            function_name: func_name,
            vc_count: vcs.len(),
            proven_count,
            failed_count,
            unknown_count,
            vc_results,
            time_ms: start.elapsed().as_millis() as u64,
        }
    }

    fn record_function_result(&mut self, result: SmtVerificationResult) {
        self.stats.total_vcs += result.vc_count;
        self.stats.proven += result.proven_count;
        self.stats.failed += result.failed_count;
        self.stats.unknown += result.unknown_count;
        self.stats.total_time_ms += result.time_ms;
        self.results.push(result);
    }
}

impl Default for SmtVerificationPass {
    fn default() -> Self {
        Self::new()
    }
}

impl VerificationPass for SmtVerificationPass {
    fn run(
        &mut self,
        module: &Module,
        ctx: &mut VerificationContext,
    ) -> Result<VerificationResult, VerificationError> {
        let start = Instant::now();

        // Create Z3 context for verification
        let smt_context = SmtContext::new();

        // Reset results
        self.results = List::new();
        self.protocol_axiom_outcomes = List::new();
        self.stats = SmtVerificationStats::default();

        // Every sibling's contract, so call-site precondition obligations fire
        // inside each function body. Postconditions remain unverified until
        // each callee independently discharges in topological order (T6049).
        let mut contract_table = VCGenerator::build_module_contract_table(module);

        // Verify top-level functions in callee-before-caller order.
        for (item, _) in VCGenerator::ordered_top_level_functions(module, None) {
            if let verum_ast::decl::ItemKind::Function(func) = &item.kind {
                let result = self.verify_function(func, ctx, &smt_context, &contract_table);
                let discharged = func.body.is_some()
                    && ctx.current_level() != VerificationLevel::Runtime
                    && result.proven_count > 0
                    && result.failed_count == 0
                    && result.unknown_count == 0;
                if discharged {
                    contract_table.mark_postcondition_verified(func.name.as_str());
                }
                self.record_function_result(result);
            }
        }
        // Verify impl methods using the established top-level contracts.
        for item in module.items.iter() {
            if let verum_ast::decl::ItemKind::Impl(impl_decl) = &item.kind {
                for impl_item in impl_decl.items.iter() {
                    if let verum_ast::decl::ImplItemKind::Function(func) = &impl_item.kind {
                        let result =
                            self.verify_function(func, ctx, &smt_context, &contract_table);
                        self.record_function_result(result);
                    }
                }
            }
        }

        // Verify protocol axiom obligations at every `implement P for T` site (T0989).
        // Protocol axioms are static model-theoretic laws (never runtime-checked), so
        // they are always discharged whenever `SmtVerificationPass` runs.
        let proto_report = verify_module_protocol_axioms(module, self.timeout_ms, self.allow_admits);
        for outcome in proto_report.outcomes.iter() {
            let label = Text::from(format!(
                "implement {} for {} :: axiom {}",
                outcome.protocol_name.as_str(),
                outcome.for_type_name.as_str(),
                outcome.axiom_name.as_str()
            ));
            let (status, counterexample) = match &outcome.status {
                ProtocolAxiomStatus::Discharged { .. } => (VCStatus::Valid, None),
                ProtocolAxiomStatus::Refuted { reason } => (VCStatus::Invalid, Some(reason.clone())),
                ProtocolAxiomStatus::DisallowedAdmit { tactic } => (
                    VCStatus::Invalid,
                    Some(Text::from(format!(
                        "protocol axiom proof uses `{}` while allow_admits = false",
                        tactic.as_str()
                    ))),
                ),
                ProtocolAxiomStatus::UnknownProofClause => (
                    VCStatus::Invalid,
                    Some(Text::from(format!(
                        "`proof {}` names no axiom of protocol `{}`",
                        outcome.axiom_name.as_str(),
                        outcome.protocol_name.as_str()
                    ))),
                ),
            };
            let proven_count = usize::from(status == VCStatus::Valid);
            let failed_count = usize::from(status == VCStatus::Invalid);
            let mut vc_results = List::new();
            vc_results.push(VCVerificationResult {
                description: label.clone(),
                status,
                counterexample,
                time_ms: 0,
            });
            self.record_function_result(SmtVerificationResult {
                function_name: label,
                vc_count: 1,
                proven_count,
                failed_count,
                unknown_count: 0,
                vc_results,
                time_ms: 0,
            });
        }
        self.protocol_axiom_outcomes = proto_report.outcomes;

        let duration = start.elapsed();

        // Determine overall verification level and pass verdict (fail-closed on any failed VC/axiom)
        let level = if self.stats.failed > 0 {
            VerificationLevel::Runtime // Some proofs failed
        } else if self.stats.unknown > 0 {
            VerificationLevel::Static // Some proofs unknown
        } else {
            VerificationLevel::Proof // All proofs succeeded
        };

        let mut result = if self.stats.failed > 0 {
            VerificationResult::failure(level, duration)
        } else {
            VerificationResult::success(level, duration, List::new())
        };
        result.functions_verified = self.results.len();
        result.obligations_generated = self.stats.total_vcs;

        Ok(result)
    }

    fn name(&self) -> &str {
        "smt_verification"
    }
}
