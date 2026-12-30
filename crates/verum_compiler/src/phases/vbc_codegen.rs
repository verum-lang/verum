//! VBC Code Generation Phase
//!
//! This phase compiles typed AST to VBC bytecode with tier-aware instructions.
//! It runs CBGR tier analysis before codegen to determine optimal reference tiers.
//!
//! # Architecture
//!
//! ```text
//! Typed AST (from Phase 4)
//!  │
//!  ▼
//! ┌─────────────────────────────────────────┐
//! │ VBC CODEGEN PHASE │
//! │ │
//! │ 1. Build CFG for tier analysis │
//! │ 2. Run escape analysis (verum_cbgr) │
//! │ 3. Convert TierDecision → TierContext │
//! │ 4. Run VBC codegen with tier context │
//! │ 5. Output VbcModule with tier stats │
//! └─────────────────────────────────────────┘
//!  │
//!  ▼
//! VbcModuleData (bytecode + tier stats)
//! ```
//!
//! # Tier Analysis Integration
//!
//! The phase uses `verum_cbgr::tier_analysis` to determine which references
//! can be promoted from Tier 0 (runtime checked) to Tier 1 (zero-overhead).
//!
//! - Tier 0: ~15ns overhead per dereference (CBGR validation)
//! - Tier 1: 0ns overhead (compiler proven safe)
//! - Tier 2: 0ns overhead (manual unsafe)
//!
//! VBC codegen with CBGR: TypedAST to VBC bytecode with CBGR safety checks.

use std::time::{Duration, Instant};

use super::cfg_constructor::{CfgConstructor, ModuleCfg};
use super::{
    CompilationPhase, PhaseData, PhaseInput, PhaseMetrics, PhaseOutput, VbcModuleData, VbcTierStats,
};
use verum_ast::Module;
use verum_cbgr::tier_analysis::{TierAnalysisConfig, TierAnalyzer};
use verum_common::{List, Text};
use verum_diagnostics::Diagnostic;
use verum_vbc::codegen::{CodegenConfig, TierContext, VbcCodegen};

/// VBC code generation phase.
///
/// Compiles typed AST modules to VBC bytecode with tier-aware instructions.
pub struct VbcCodegenPhase {
    /// Configuration for tier analysis.
    tier_config: TierAnalysisConfig,

    /// Configuration for VBC codegen.
    codegen_config: CodegenConfig,

    /// Performance metrics.
    metrics: VbcCodegenMetrics,
}

/// Metrics collected during VBC codegen.
#[derive(Debug, Clone, Default)]
struct VbcCodegenMetrics {
    /// Time spent in tier analysis.
    tier_analysis_time: Duration,
    /// Time spent in VBC codegen.
    codegen_time: Duration,
    /// Number of modules processed.
    modules_processed: usize,
    /// Total tier stats across all modules.
    total_tier_stats: VbcTierStats,
}

impl VbcCodegenPhase {
    /// Creates a new VBC codegen phase with default configuration.
    pub fn new() -> Self {
        Self {
            tier_config: TierAnalysisConfig::default(),
            codegen_config: CodegenConfig::default(),
            metrics: VbcCodegenMetrics::default(),
        }
    }

    /// Creates a new VBC codegen phase with custom configuration.
    pub fn with_config(tier_config: TierAnalysisConfig, codegen_config: CodegenConfig) -> Self {
        Self {
            tier_config,
            codegen_config,
            metrics: VbcCodegenMetrics::default(),
        }
    }

    /// Sets the module name for codegen.
    pub fn with_module_name(mut self, name: impl Into<String>) -> Self {
        self.codegen_config.module_name = name.into();
        self
    }

    /// Enables debug info generation.
    pub fn with_debug_info(mut self) -> Self {
        self.codegen_config.debug_info = true;
        self
    }

    /// Sets optimization level (0-3).
    pub fn with_optimization_level(mut self, level: u8) -> Self {
        self.codegen_config.optimization_level = level.min(3);
        self
    }

    /// Compiles a single AST module to VBC.
    fn compile_module(&mut self, module: &Module) -> Result<VbcModuleData, List<Diagnostic>> {
        // Step 1: Build CFG for tier analysis
        let tier_start = Instant::now();
        let tier_context = analyze_source_tiers(module, &self.tier_config, false);
        self.metrics.tier_analysis_time += tier_start.elapsed();

        // Step 2: Run VBC codegen with tier context
        let codegen_start = Instant::now();
        let mut codegen = VbcCodegen::with_config(self.codegen_config.clone());
        codegen.set_tier_context(tier_context);

        let vbc_module = codegen.compile_module(module).map_err(|e| {
            // Structured codegen errors carry their own diagnostic code
            // (E0702 = context call outside `using` scope,
            // CTX-HIJACK-TRIPWIRE-1 / T0240); everything else stays
            // under the generic E0701 wrapper.
            let diagnostic = verum_diagnostics::DiagnosticBuilder::error()
                .code(e.code().unwrap_or(verum_diagnostics::codes::E0701))
                .message(format!("VBC codegen error: {}", e))
                .build();
            {
                let mut list = List::new();
                list.push(diagnostic);
                list
            }
        })?;

        self.metrics.codegen_time += codegen_start.elapsed();

        // Step 3: Collect tier statistics
        let (tier0, tier1, tier2) = codegen.tier_stats();
        let total = tier0 + tier1 + tier2;
        let promotion_rate = if total > 0 {
            tier1 as f64 / total as f64
        } else {
            0.0
        };

        let tier_stats = VbcTierStats {
            tier0_refs: tier0,
            tier1_refs: tier1,
            tier2_refs: tier2,
            promotion_rate,
        };

        // Update total metrics
        self.metrics.total_tier_stats.tier0_refs += tier0;
        self.metrics.total_tier_stats.tier1_refs += tier1;
        self.metrics.total_tier_stats.tier2_refs += tier2;
        self.metrics.modules_processed += 1;

        Ok(VbcModuleData {
            module: vbc_module,
            tier_stats,
        })
    }
}

/// Bind producer/consumer identities only after every CFG has contributed.
pub(crate) fn analyze_source_tiers(
    module: &Module,
    config: &TierAnalysisConfig,
    parallel: bool,
) -> TierContext {
    let (graphs, reads) = CfgConstructor::for_codegen(module);
    analyze_module_tiers(graphs, config, parallel).with_direct_reads(reads)
}

/// Consume each CFG once. The decision merge is order-independent, so
/// neither hash iteration nor worker completion can resolve a collision.
/// Session retains its separate source-level report.
pub(crate) fn analyze_module_tiers(
    module: ModuleCfg,
    config: &TierAnalysisConfig,
    parallel: bool,
) -> TierContext {
    use rayon::prelude::*;

    let functions = module.functions;
    // Only the per-function spans are used for code generation.
    drop((module.span_to_ref, module.ref_to_span));
    let width = if parallel && functions.len() > 1 {
        rayon::current_num_threads().min(functions.len())
    } else {
        1
    };
    let mut graphs = functions.into_values().map(|f| f.cfg);
    let analyze = |cfg| TierAnalyzer::with_config(&cfg, config.clone()).analyze();
    let mut context = TierContext::new();
    context.enabled = true;
    if width == 1 {
        for graph in graphs {
            context.merge_analysis_result(&analyze(graph));
        }
    } else {
        // Reuse the buffers and bound the number of outstanding reports by
        // the pool width. No clone of a graph or per-function tier map.
        let mut inputs = List::with_capacity(width);
        let mut results = Default::default();
        loop {
            inputs.extend(graphs.by_ref().take(width).map(Some));
            if inputs.is_empty() {
                break;
            }
            inputs
                .as_mut_slice()
                .par_iter_mut()
                .map(|slot| analyze(slot.take().expect("one graph per worker slot")))
                .collect_into_vec(&mut results);
            inputs.clear();
            for result in results.drain(..) {
                context.merge_analysis_result(&result);
            }
        }
    }
    context
}

#[cfg(test)]
#[path = "../../tests/unit/owned_tier_merge.rs"]
mod owned_tier_merge;

#[cfg(test)]
#[path = "../../tests/unit/source_tier_identity.rs"]
mod source_tier_identity;

impl Default for VbcCodegenPhase {
    fn default() -> Self {
        Self::new()
    }
}

impl CompilationPhase for VbcCodegenPhase {
    fn name(&self) -> &str {
        "VBC Codegen"
    }

    fn description(&self) -> &str {
        "Compiles typed AST to VBC bytecode with tier-aware instructions"
    }

    fn execute(&self, input: PhaseInput) -> Result<PhaseOutput, List<Diagnostic>> {
        // Extract AST modules from input
        let modules = match input.data {
            PhaseData::AstModules(modules) => modules,
            PhaseData::AstModulesWithContracts { modules, .. } => modules,
            _ => {
                let diagnostic = verum_diagnostics::DiagnosticBuilder::error()
                    .code("E0700")
                    .message("VBC codegen phase requires AST modules as input")
                    .build();
                return Err({
                    let mut list = List::new();
                    list.push(diagnostic);
                    list
                });
            }
        };

        // Compile each module
        let mut phase = Self::with_config(self.tier_config.clone(), self.codegen_config.clone());
        let mut vbc_modules = List::new();

        for module in modules.iter() {
            let vbc_data = phase.compile_module(module)?;
            vbc_modules.push(vbc_data);
        }

        // Calculate overall promotion rate
        let total = phase.metrics.total_tier_stats.tier0_refs
            + phase.metrics.total_tier_stats.tier1_refs
            + phase.metrics.total_tier_stats.tier2_refs;
        if total > 0 {
            phase.metrics.total_tier_stats.promotion_rate =
                phase.metrics.total_tier_stats.tier1_refs as f64 / total as f64;
        }

        // Log statistics
        tracing::info!(
            "VBC codegen complete: {} modules, {} refs (T0: {}, T1: {}, T2: {}), {:.1}% promoted",
            phase.metrics.modules_processed,
            total,
            phase.metrics.total_tier_stats.tier0_refs,
            phase.metrics.total_tier_stats.tier1_refs,
            phase.metrics.total_tier_stats.tier2_refs,
            phase.metrics.total_tier_stats.promotion_rate * 100.0
        );

        Ok(PhaseOutput {
            data: PhaseData::Vbc(vbc_modules),
            warnings: List::new(),
            metrics: self.metrics(),
        })
    }

    fn can_parallelize(&self) -> bool {
        // VBC codegen can be parallelized per module
        true
    }

    fn metrics(&self) -> PhaseMetrics {
        let mut custom_metrics = List::new();
        custom_metrics.push((
            Text::from("tier0_refs"),
            Text::from(self.metrics.total_tier_stats.tier0_refs.to_string()),
        ));
        custom_metrics.push((
            Text::from("tier1_refs"),
            Text::from(self.metrics.total_tier_stats.tier1_refs.to_string()),
        ));
        custom_metrics.push((
            Text::from("tier2_refs"),
            Text::from(self.metrics.total_tier_stats.tier2_refs.to_string()),
        ));
        custom_metrics.push((
            Text::from("promotion_rate"),
            Text::from(format!(
                "{:.1}%",
                self.metrics.total_tier_stats.promotion_rate * 100.0
            )),
        ));

        PhaseMetrics {
            phase_name: Text::from("VBC Codegen"),
            duration: self.metrics.tier_analysis_time + self.metrics.codegen_time,
            items_processed: self.metrics.modules_processed,
            memory_allocated: 0,
            custom_metrics,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vbc_codegen_phase_creation() {
        let phase = VbcCodegenPhase::new();
        assert_eq!(phase.name(), "VBC Codegen");
    }

    #[test]
    fn test_vbc_codegen_phase_with_config() {
        let phase = VbcCodegenPhase::new()
            .with_module_name("test_module")
            .with_debug_info()
            .with_optimization_level(2);

        assert_eq!(phase.codegen_config.module_name, "test_module");
        assert!(phase.codegen_config.debug_info);
        assert_eq!(phase.codegen_config.optimization_level, 2);
    }

    #[test]
    fn test_tier_stats_default() {
        let stats = VbcTierStats::default();
        assert_eq!(stats.tier0_refs, 0);
        assert_eq!(stats.tier1_refs, 0);
        assert_eq!(stats.tier2_refs, 0);
        assert_eq!(stats.promotion_rate, 0.0);
    }
}
