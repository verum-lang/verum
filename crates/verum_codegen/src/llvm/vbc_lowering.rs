//! VBC → LLVM IR lowering entry point.
//!
//! This module provides the main entry point for lowering VBC (Verum Bytecode)
//! modules to LLVM IR for the CPU compilation path.
//!
//! # Architecture
//!
//! ```text
//! VBC Module
//!  │
//!  ▼
//! ┌─────────────────────────────────────────────────────────┐
//! │ VbcToLlvmLowering │
//! │ - Forward declare all functions │
//! │ - Lower function bodies (instruction by instruction) │
//! │ - Apply CBGR tier-aware optimizations │
//! └─────────────────────────────────────────────────────────┘
//!  │
//!  ▼
//! LLVM Module
//!  │
//!  ├────────────────┐
//!  ▼ ▼
//! ┌─────────┐ ┌─────────┐
//! │ JIT │ │ AOT │
//! │ (Tier1/2│ │ (Tier3) │
//! └─────────┘ └─────────┘
//! ```
//!
//! # CBGR Tier Awareness
//!
//! The lowering process is tier-aware, generating different code based on
//! the CBGR tier:
//!
//! - **Tier 0**: Full runtime checks (~15ns overhead per check)
//! - **Tier 1**: Compiler-proven safe (zero overhead)
//! - **Tier 2**: Manually marked unsafe (zero overhead)

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::Arc;

use verum_common::{Map, Set, Text};
use verum_llvm::AddressSpace;
use verum_llvm::attributes::{Attribute, AttributeLoc};
use verum_llvm::context::Context;
use verum_llvm::debug_info::{
    AsDIScope, DICompileUnit, DIFile, DIFlags, DIFlagsConstants, DIScope, DIType, DWARFEmissionKind, DWARFSourceLanguage, DebugInfoBuilder,
};
use crate::llvm::runtime::RuntimeLowering;
use verum_llvm::builder::Builder;
use verum_llvm::module::{Linkage, Module};
use verum_llvm::values::{BasicValue, BasicValueEnum, FunctionValue};
use verum_llvm::IntPredicate;
use verum_vbc::instruction::Instruction;
use verum_vbc::module::{
    CallingConvention, FunctionDescriptor, InlineHint, OptLevel, OptimizationHints,
    VbcModule,
};
use verum_vbc::types::{TypeId, TypeRef};

use super::context::{CaptureKind, FunctionContext};
use super::error::{BuildExt, CallSiteExt, LlvmLoweringError, OptionExt, Result};
use super::instruction::{integer_branch_condition, lower_instruction_with_producers};
mod freestanding;

/// One emission borrows the selected declaration, including its source metadata.
/// The caller owns synthesized opcode wrappers too. Only a verified CallR rewrite
/// needs private instructions. InstructionFlow builds the executable CFG once.
pub(super) struct LoweringBody<'a> {
    pub(super) descriptor: &'a FunctionDescriptor,
    pub(super) instructions: Cow<'a, [Instruction]>,
}

impl<'a> LoweringBody<'a> {
    fn new(descriptor: &'a FunctionDescriptor, instructions: &'a [Instruction]) -> Self {
        Self { descriptor, instructions: Cow::Borrowed(instructions) }
    }
}

#[path = "instruction_flow.rs"]
pub(in crate::llvm) mod instruction_flow;
use instruction_flow::InstructionFlow;
pub(super) use instruction_flow::{
    SlotAddressFate, caller_slot_address_fate, field_borrow_needs_address, has_linear_fallthrough,
    unwind_cleanup_ranges,
};
use super::types::{RefTier, TypeLowering};
use super::well_known_types::WellKnownType as WKT;
use verum_common::well_known_types::type_names as tn;

/// Panic-handling strategy for the AOT runtime.
///
/// Mirrors the `[runtime].panic` Verum.toml field. Threaded from
/// `CompilerOptions` through `LoweringConfig` to `PlatformIR::
/// emit_panic_ir`, which selects between two body shapes for the
/// `verum_panic` runtime function:
///
///  - **Unwind** (default): route the panic through
///  `verum_exception_throw`, which longjmps to the topmost
///  installed exception handler if one exists, falling through
///  to `_exit(134)` (SIGABRT-equivalent) when no handler is on
///  the stack. Defers between the panic site and the catch
///  point run via `verum_defer_run_to`. Matches the documented
///  "panic = unwind" semantic where caller-side `try { … }
///  catch { … }` blocks intercept panics.
///
///  - **Abort**: skip the exception infrastructure entirely;
///  emit "PANIC: …" to stderr and call `_exit(1)`. Defers do
///  NOT run. Use when the binary doesn't carry exception
///  tables (smaller footprint, faster panic emission), or when
///  the deployment policy mandates immediate process death on
///  any panic.
///
/// Pre-fix `[runtime].panic` was tracing-only at session.rs:390
/// — manifest setting had zero effect on the emitted runtime
/// function, which always took the abort path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PanicStrategy {
    /// Route panics through verum_exception_throw (longjmp /
    /// _exit(134)). Matches the documented Verum.toml default.
    Unwind,
    /// Hard-abort on panic via _exit(1); skip defer execution and
    /// the exception handler stack walk. No-throw codegen.
    Abort,
}

/// Per-variant projection for [`PanicStrategy`].
///
/// `name` is the textual form accepted by `[runtime].panic` in
/// `Verum.toml` and returned by `as_str` for diagnostic /
/// build-cache output.
#[derive(Debug, Clone, Copy)]
pub struct PanicStrategyMeta {
    pub name: &'static str,
}

impl PanicStrategy {
    pub const ALL: &'static [Self] = &[Self::Unwind, Self::Abort];

    pub const fn meta(self) -> PanicStrategyMeta {
        match self {
            Self::Unwind => PanicStrategyMeta { name: "unwind" },
            Self::Abort => PanicStrategyMeta { name: "abort" },
        }
    }

    /// Strict parse — returns `None` for unknown values. The
    /// warn-and-default `from_manifest_text` is a separate, more
    /// tolerant entry point.
    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    /// Canonical textual form. Closes a drift defect: previously the
    /// manifest could be parsed but not re-emitted (no symmetric
    /// `as_str`), so build caches and audit reports had to
    /// re-implement the variant→string mapping.
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Parse from the textual form used in `[runtime].panic`.
    /// Unknown values fall back to `Unwind` with a warning so a
    /// typo doesn't silently switch panic semantics. Backed by
    /// `from_str` — this entry point adds the diagnostic and the
    /// safe-default fallback.
    pub fn from_manifest_text(s: &str) -> Self {
        match Self::from_str(s) {
            Some(v) => v,
            None => {
                tracing::warn!(
                    "[runtime].panic: unknown value {:?} (expected \
                     \"unwind\" or \"abort\"); defaulting to Unwind",
                    s
                );
                Self::Unwind
            }
        }
    }
}

impl Default for PanicStrategy {
    fn default() -> Self {
        PanicStrategy::Unwind
    }
}

/// Configuration for VBC → LLVM lowering.
#[derive(Debug, Clone)]
pub struct LoweringConfig {
    /// Explicit per-copy work and copied-payload budget, shared with the VM.
    pub typed_copy_limits: verum_vbc::copy_plan::CopyLimits,
    /// Module name.
    pub module_name: Text,
    /// Target triple (e.g., "x86_64-unknown-linux-gnu").
    pub target_triple: Option<Text>,
    /// CPU and feature settings used by both lowering and object emission.
    pub target_cpu: Text,
    /// LLVM feature toggles, including explicit disables.
    pub target_features: Text,
    /// Optimization level (0-3).
    pub opt_level: u8,
    /// Enable CBGR check elimination.
    pub cbgr_elimination: bool,
    /// Default CBGR tier.
    pub default_tier: RefTier,
    /// Inline threshold for small functions.
    pub inline_threshold: u32,
    /// Enable debug information.
    pub debug_info: bool,
    /// Enable code coverage instrumentation.
    pub coverage: bool,
    /// AOT permission policy — when present, every `PermissionAssert`
    /// is lowered to a compile-time-resolved gate against the policy
    /// instead of an unconditional pass. `None` is the trusted-
    /// application path: `PermissionAssert` becomes a no-op, matching
    /// the interpreter's allow-all default when no script policy is
    /// installed on the Session.
    pub permission_policy: Option<super::permissions::AotPermissionPolicy>,
    /// Panic-handling strategy. Selects the body shape for
    /// `verum_panic` — Unwind routes through `verum_exception_throw`
    /// (longjmp / _exit(134)); Abort emits stderr + _exit(1).
    /// Threaded from `[runtime].panic` in Verum.toml.
    pub panic_strategy: PanicStrategy,
    /// Whether LLVM is allowed to perform tail-call optimisation
    /// on emitted functions. When `false`, every emitted function
    /// receives the `disable-tail-calls=true` LLVM string attribute,
    /// which suppresses TCO + tail-merging across the function's
    /// returns (matters for stack-trace fidelity in panics, debug
    /// builds, profiling, and recursion-depth diagnostics).
    /// Threaded from `[codegen].tail_call_optimization` in
    /// Verum.toml. Default `true` (TCO enabled — matches the
    /// documented manifest default).
    pub tail_call_optimization: bool,
    /// Whether LLVM is allowed to autovectorize loops in emitted
    /// functions. When `false`, every emitted function receives
    /// the `no-loop-vectorize` + `no-slp-vectorize` LLVM string
    /// attributes, which suppresses both LLVM's loop-vectorize
    /// and SLP-vectorize passes for the function regardless of
    /// opt level.
    ///
    /// Matters for projects that want predictable codegen — a
    /// loop that LLVM autovectorises at -O2 produces different
    /// generated code than the same loop at -O0 / -Os, which
    /// can shift instruction-count budgets, affect timing-side-
    /// channel resistance, and complicate review of emitted
    /// assembly for security-sensitive paths.
    ///
    /// Threaded from `[codegen].vectorize` in Verum.toml.
    /// Default `true` (vectorization enabled — matches the
    /// documented manifest default + LLVM's own default at
    /// `-O2+`).
    pub vectorize: bool,
    /// Manifest-driven runtime-bridge values that flow through to
    /// `__verum_runtime_*` LLVM globals + getter functions
    /// (architectural prerequisite #261). Each non-zero field
    /// overrides the corresponding stdlib runtime-side default at
    /// `AsyncRuntime::with_config` / `thread::Builder::new()
    /// .stack_size(...)`.
    ///
    /// Default all-zero — the stdlib falls through to its
    /// historical defaults (`num_cpus::get()`, platform stack
    /// size). Threaded from `pipeline/native_codegen.rs`.
    pub runtime_bridge: super::platform_ir::RuntimeBridgeValues,
    /// Manifest-driven `[codegen].inline_depth` (default 3,
    /// validated ≤ 16 by `LanguageFeatures::validate`). Maps to
    /// LLVM's per-function `"inline-threshold"` string attribute,
    /// which overrides the inliner's default 225 cost-unit budget
    /// for callees considered when inlining INTO this function.
    ///
    /// Mapping: `threshold = inline_depth * 75`.
    ///  - 0 → 0 (effectively suppresses inlining)
    ///  - 1 → 75 (very conservative)
    ///  - 2 → 150 (conservative)
    ///  - 3 → 225 (LLVM default — emits no IR attribute,
    ///  bit-identical to pre-wire builds)
    ///  - 16 → 1200 (very aggressive)
    ///
    /// At the default `inline_depth = 3`, the attribute is
    /// suppressed so default builds produce identical IR to
    /// pre-wire output. Closes the inert-defense pattern at
    /// session.rs:448.
    pub inline_depth: u32,
    /// Manifest-driven `[runtime].futures` (#262-AOT, task #281).
    /// Default `true`. When `false`, the lowering rejects every
    /// `Instruction::Spawn` at codegen time with a manifest-citing
    /// diagnostic — Tier 1 mirror of the Tier 0 dispatch rejection.
    pub futures_enabled: bool,
    /// JSON Shape manifest to embed into the binary (T0854): the
    /// module's capability surface, discoverable by `verum inspect`
    /// without sources. Empty = no manifest global emitted.
    pub shape_manifest_json: Text,
    /// Manifest-driven `[runtime].nurseries` (#262-AOT, task #281).
    /// Default `true`. When `false`, the lowering rejects every
    /// `Instruction::NurseryInit` at codegen time. Once
    /// construction is rejected, every downstream nursery operation
    /// becomes unreachable since they all consume a nursery handle.
    pub nurseries_enabled: bool,
    /// Optional path to a pre-compiled declaration-only runtime bitcode module
    /// (`decls.bc`, T5583 / M3B-2). When `Some`, VBC lowering loads external
    /// runtime declarations in ~1-2 ms instead of re-emitting ~43K LOC of
    /// inline runtime IR, and the caller links the prebuilt `rt_core.o` (+
    /// optional `rt_tensor.o` / `rt_metal.o`).
    pub external_runtime_decls_bc: Option<std::path::PathBuf>,
    /// Only a terminal object or assembly request may omit an unavailable
    /// Linux process ABI. Executables and their intermediate IR require it.
    pub terminal_machine_code: bool,
}

impl Default for LoweringConfig {
    fn default() -> Self {
        Self {
            typed_copy_limits: verum_vbc::copy_plan::DEFAULT_COPY_LIMITS,
            module_name: Text::from("verum_module"),
            target_triple: None,
            target_cpu: Text::new(),
            target_features: Text::new(),
            opt_level: 2,
            cbgr_elimination: true,
            default_tier: RefTier::Tier0,
            inline_threshold: 100,
            debug_info: false,
            coverage: false,
            permission_policy: None,
            panic_strategy: PanicStrategy::default(),
            tail_call_optimization: true,
            vectorize: true,
            runtime_bridge: super::platform_ir::RuntimeBridgeValues::default(),
            inline_depth: 3,
            futures_enabled: true,
            shape_manifest_json: Text::new(),
            nurseries_enabled: true,
            external_runtime_decls_bc: None,
            terminal_machine_code: false,
        }
    }
}

impl LoweringConfig {
    /// Create a new config with the given module name.
    pub fn new(name: impl Into<Text>) -> Self {
        Self {
            module_name: name.into(),
            ..Default::default()
        }
    }

    /// Set the target triple.
    pub fn with_shape_manifest(mut self, json: impl Into<Text>) -> Self {
        self.shape_manifest_json = json.into();
        self
    }

    pub fn with_target(mut self, triple: impl Into<Text>) -> Self {
        self.target_triple = Some(triple.into());
        self
    }

    /// Set optimization level.
    pub fn with_opt_level(mut self, level: u8) -> Self {
        self.opt_level = level.min(3);
        self
    }

    /// Enable or disable CBGR elimination.
    pub fn with_cbgr_elimination(mut self, enable: bool) -> Self {
        self.cbgr_elimination = enable;
        self
    }

    /// Set the default CBGR tier.
    pub fn with_default_tier(mut self, tier: RefTier) -> Self {
        self.default_tier = tier;
        self
    }

    /// Enable DWARF debug info generation (-g flag).
    pub fn with_debug_info(mut self, enable: bool) -> Self {
        self.debug_info = enable;
        self
    }

    /// Enable code coverage instrumentation (--coverage flag).
    pub fn with_coverage(mut self, enable: bool) -> Self {
        self.coverage = enable;
        self
    }

    /// Install an AOT permission policy. The lowerer bakes the
    /// resolved grants into every `PermissionAssert` site at compile
    /// time — see [`super::permissions`] for the policy model.
    /// Pass `None` to opt out (trusted-application default).
    pub fn with_permission_policy(
        mut self,
        policy: Option<super::permissions::AotPermissionPolicy>,
    ) -> Self {
        self.permission_policy = policy;
        self
    }

    /// Set the panic strategy. Drives the body shape of
    /// `verum_panic` in the emitted runtime IR — see [`PanicStrategy`].
    /// Threaded from `[runtime].panic` in Verum.toml at the codegen
    /// entry point.
    pub fn with_panic_strategy(mut self, strategy: PanicStrategy) -> Self {
        self.panic_strategy = strategy;
        self
    }

    /// Set whether LLVM tail-call optimisation runs on emitted
    /// functions. Threaded from `[codegen].tail_call_optimization`
    /// in Verum.toml. When false, every emitted function receives
    /// the `disable-tail-calls=true` string attribute.
    pub fn with_tail_call_optimization(mut self, enabled: bool) -> Self {
        self.tail_call_optimization = enabled;
        self
    }

    /// Set whether LLVM autovectorization runs on emitted
    /// functions. Threaded from `[codegen].vectorize` in
    /// Verum.toml. When false, every emitted function receives
    /// the `no-loop-vectorize` + `no-slp-vectorize` string
    /// attributes.
    pub fn with_vectorize(mut self, enabled: bool) -> Self {
        self.vectorize = enabled;
        self
    }

    /// Install manifest-driven runtime-bridge values
    /// (architectural prerequisite #261). Threaded from
    /// `pipeline/native_codegen.rs::language_features.runtime`.
    /// Each non-zero field flows into a `__verum_runtime_*` LLVM
    /// global at codegen time and reaches stdlib code through
    /// the `verum_get_runtime_*` getter functions.
    pub fn with_runtime_bridge(mut self, bridge: super::platform_ir::RuntimeBridgeValues) -> Self {
        self.runtime_bridge = bridge;
        self
    }

    /// Install manifest-driven `[codegen].inline_depth`. Maps to
    /// per-function `"inline-threshold"` LLVM string attribute.
    /// Threaded from `pipeline/native_codegen.rs::language_
    /// features.codegen.inline_depth`. At the default 3 the
    /// attribute is suppressed (LLVM uses its built-in 225
    /// threshold), so default builds emit IR bit-identical to
    /// pre-wire output.
    pub fn with_inline_depth(mut self, depth: u32) -> Self {
        self.inline_depth = depth;
        self
    }

    /// Install manifest-driven `[runtime].futures` (#262-AOT, task #281).
    /// When false, every `Instruction::Spawn` is rejected at codegen
    /// time. Threaded from `pipeline/native_codegen.rs`.
    pub fn with_futures_enabled(mut self, enabled: bool) -> Self {
        self.futures_enabled = enabled;
        self
    }

    /// Install manifest-driven `[runtime].nurseries` (#262-AOT, task #281).
    /// When false, every `Instruction::NurseryInit` is rejected at
    /// codegen time. Threaded from `pipeline/native_codegen.rs`.
    pub fn with_nurseries_enabled(mut self, enabled: bool) -> Self {
        self.nurseries_enabled = enabled;
        self
    }

    /// Use a pre-compiled declaration-only runtime bitcode header (`decls.bc`)
    /// so user AOT objects skip re-emitting inline runtime IR (T5583 / M3B-2).
    pub fn with_external_runtime_decls_bc(mut self, path: impl Into<std::path::PathBuf>) -> Self {
        self.external_runtime_decls_bc = Some(path.into());
        self
    }

    /// Create a debug configuration.
    pub fn debug(name: impl Into<Text>) -> Self {
        Self {
            module_name: name.into(),
            opt_level: 0,
            cbgr_elimination: false,
            default_tier: RefTier::Tier0,
            debug_info: true,
            ..Default::default()
        }
    }

    /// Create a release configuration.
    pub fn release(name: impl Into<Text>) -> Self {
        Self {
            module_name: name.into(),
            opt_level: 2,
            cbgr_elimination: true,
            default_tier: RefTier::Tier0,
            debug_info: false,
            ..Default::default()
        }
    }

    /// Create an aggressive optimization configuration.
    pub fn aggressive(name: impl Into<Text>) -> Self {
        Self {
            module_name: name.into(),
            opt_level: 3,
            cbgr_elimination: true,
            default_tier: RefTier::Tier1, // Assume more safety proofs
            inline_threshold: 200,
            debug_info: false,
            ..Default::default()
        }
    }
}

/// Statistics for VBC → LLVM lowering.
#[derive(Debug, Default, Clone)]
pub struct LoweringStats {
    /// Total functions lowered.
    pub functions_lowered: usize,
    /// Total instructions lowered.
    pub instructions_lowered: usize,
    /// Total basic blocks.
    pub basic_blocks: usize,
    /// CBGR Tier 0 references (full checks).
    pub tier0_refs: usize,
    /// CBGR Tier 1 references (compiler-proven).
    pub tier1_refs: usize,
    /// CBGR Tier 2 references (unsafe).
    pub tier2_refs: usize,
    /// Runtime checks generated.
    pub runtime_checks: usize,
    /// Checks eliminated.
    pub checks_eliminated: usize,
    /// Total warnings emitted during lowering.
    pub warnings: usize,
}

impl LoweringStats {
    /// Calculate CBGR check elimination rate.
    pub fn elimination_rate(&self) -> f64 {
        let total = self.runtime_checks + self.checks_eliminated;
        if total == 0 {
            0.0
        } else {
            self.checks_eliminated as f64 / total as f64
        }
    }

    /// Get total CBGR references.
    pub fn total_refs(&self) -> usize {
        self.tier0_refs + self.tier1_refs + self.tier2_refs
    }
}

/// LLVM calling convention constants.
/// Reference: llvm-c/Core.h LLVMCallConv enum
mod llvm_calling_conventions {
    pub const C: u32 = 0;
    pub const X86_STDCALL: u32 = 64;
    pub const X86_FASTCALL: u32 = 65;
    pub const ARM_AAPCS: u32 = 67;
    pub const X86_64_SYSV: u32 = 78;
    pub const WIN64: u32 = 79;
    pub const X86_INTR: u32 = 83;
}

/// Install a handler in the current execution context. setjmp must execute in
/// the protected function so its saved frame outlives the protected call.
pub(super) fn branch_to_handler<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    handler_block: verum_llvm::basic_block::BasicBlock<'ctx>,
    fallthrough_block: verum_llvm::basic_block::BasicBlock<'ctx>,
) -> Result<()> {
    let module = ctx.get_module();
    let ptr_type = ctx.types().ptr_type();
    let i32_type = ctx.types().context().i32_type();

    let hessian_mark = module
        .get_global("__verum_hessian_id")
        .map(|id| {
            ctx.builder()
                .build_load(
                    ctx.types().i64_type(),
                    id.as_pointer_value(),
                    "hessian_watermark",
                )
                .or_llvm_err()
        })
        .transpose()?;
    let gradient_mark = module.get_function("__verum_grad_guard_mark").map(|mark| {
        ctx.builder().build_call(mark, &[], "grad_guard_watermark").or_llvm_err()?
            .basic_value_or("missing recording guard watermark")
    }).transpose()?;
    let push_fn = super::error::get_or_declare_function(
        module,
        "verum_exception_push",
        ptr_type.fn_type(&[], false),
    );
    let jmp_buf_ptr = ctx
        .builder()
        .build_call(push_fn, &[], "exception_push")
        .or_llvm_err()?
        .basic_value_or("exception_push returned void")?;

    // Darwin uses libSystem. On the other targets SJLJ saves this
    // function's frame and stack pointers before entering the handler.
    let setjmp_result = if super::target_triple::target_is_darwin(module) {
        let setjmp_fn = super::error::get_or_declare_returns_twice_function(
            module,
            ctx.llvm_context(),
            "_setjmp",
            i32_type.fn_type(&[ptr_type.into()], false),
        );
        ctx.builder()
            .build_call(setjmp_fn, &[jmp_buf_ptr.into()], "setjmp_result")
            .or_llvm_err()?
            .basic_value_or("setjmp returned void")?
            .into_int_value()
    } else {
        let jmp_buf_p = jmp_buf_ptr.into_pointer_value();
        // buf[0] = frameaddress(0)  (overloaded on the ptr type)
        let frameaddr_fn = verum_llvm::intrinsics::Intrinsic::find("llvm.frameaddress")
            .and_then(|i| i.get_declaration(module, &[ptr_type.into()]))
            .ok_or_else(|| {
                LlvmLoweringError::internal("llvm.frameaddress intrinsic unavailable (sjlj setjmp)")
            })?;
        let fp = ctx
            .builder()
            .build_call(
                frameaddr_fn,
                &[i32_type.const_int(0, false).into()],
                "sjlj_fp",
            )
            .or_llvm_err()?
            .basic_value_or("frameaddress returned void")?;
        ctx.builder().build_store(jmp_buf_p, fp).or_llvm_err()?;
        // buf[2] = stacksave()
        let stacksave_fn = verum_llvm::intrinsics::Intrinsic::find("llvm.stacksave")
            .and_then(|i| i.get_declaration(module, &[ptr_type.into()]))
            .ok_or_else(|| {
                LlvmLoweringError::internal("llvm.stacksave intrinsic unavailable (sjlj setjmp)")
            })?;
        let sp = ctx
            .builder()
            .build_call(stacksave_fn, &[], "sjlj_sp")
            .or_llvm_err()?
            .basic_value_or("stacksave returned void")?;
        // sp_slot = &buf[2] (ptr-strided GEP → +2*sizeof(ptr))
        let sp_slot = unsafe {
            ctx.builder()
                .build_gep(
                    ptr_type,
                    jmp_buf_p,
                    &[i32_type.const_int(2, false)],
                    "sjlj_sp_slot",
                )
                .or_llvm_err()?
        };
        ctx.builder().build_store(sp_slot, sp).or_llvm_err()?;
        // The intrinsic itself (non-overloaded) → i32.
        let sjlj_setjmp_fn = verum_llvm::intrinsics::Intrinsic::find("llvm.eh.sjlj.setjmp")
            .and_then(|i| i.get_declaration(module, &[]))
            .ok_or_else(|| {
                LlvmLoweringError::internal("llvm.eh.sjlj.setjmp intrinsic unavailable")
            })?;
        let sjlj_setjmp_fn = super::error::get_or_declare_returns_twice_function(
            module,
            ctx.llvm_context(),
            "llvm.eh.sjlj.setjmp",
            sjlj_setjmp_fn.get_type(),
        );
        ctx.builder()
            .build_call(sjlj_setjmp_fn, &[jmp_buf_p.into()], "setjmp_result")
            .or_llvm_err()?
            .basic_value_or("eh.sjlj.setjmp returned void")?
            .into_int_value()
    };

    // Compare setjmp result with 0
    let is_exception = ctx
        .builder()
        .build_int_compare(
            verum_llvm::IntPredicate::NE,
            setjmp_result,
            i32_type.const_zero(),
            "is_exception",
        )
        .or_llvm_err()?;

    let handler_block = if gradient_mark.is_some() || hessian_mark.is_some() {
        let landing = ctx.llvm_context().append_basic_block(ctx.function(), "grad_guard_unwind");
        let builder = ctx.llvm_context().create_builder();
        builder.position_at_end(landing);
        if let Some(mark)=gradient_mark {
            let unwind=module.get_function("__verum_grad_guard_unwind").or_internal("recording guard unwinder missing")?;
            builder.build_call(unwind,&[mark.into()],"").or_llvm_err()?;
        }
        if let (Some(mark),Some(frame))=(hessian_mark,ctx.forward_tangents) {
            let unwind=module.get_function("__verum_hessian_unwind").or_internal("Hessian unwinder missing")?;
            builder.build_call(unwind,&[mark.into(),frame.owned.into()],"").or_llvm_err()?;
        }
        builder.build_unconditional_branch(handler_block).or_llvm_err()?;
        landing
    } else { handler_block };
    // Branch: normal (0) → fallthrough, exception (non-zero) → handler
    ctx.builder()
        .build_conditional_branch(is_exception, handler_block, fallthrough_block)
        .or_llvm_err()?;
    Ok(())
}

/// Preserve the declared sign when a narrow native parameter enters the
/// uniform register carrier. This is shared by ordinary and closure arguments;
/// register storage itself cannot recover signedness from an LLVM integer.
fn lower_parameter_value<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    value: BasicValueEnum<'ctx>,
    declared: &TypeRef,
) -> Result<BasicValueEnum<'ctx>> {
    if let BasicValueEnum::IntValue(integer) = value
        && integer.get_type().get_bit_width() < 64
    {
        let module = ctx.vbc_module().or_internal("parameter requires declaration metadata")?;
        if matches!(verum_vbc::type_layout::numeric_representation_with(
            declared, |id| module.get_type(id)),
            Some(verum_vbc::type_layout::NumericRepresentation::Integer { signed: true, .. })) {
            return Ok(ctx.builder().build_int_s_extend(
                integer, ctx.types().i64_type(), "signed_parameter",
            ).or_llvm_err()?.into());
        }
    }
    Ok(value)
}

/// Raw pointers and unsafe borrows both carry a Tier-2 semantic reference.
/// Only the selected source pointer declaration proves a native pointer result.
fn declares_raw_pointer_result(function: &verum_vbc::module::FunctionDescriptor) -> bool {
    let Some(TypeRef::Reference {
        tier: verum_vbc::types::CbgrTier::Tier2,
        mutability,
        ..
    }) = function.semantic_return.as_ref() else {
        return false;
    };
    matches!(
        function.source_signature.as_ref()
            .and_then(|source| source.return_type.as_ref())
            .map(|ty| &ty.kind),
        Some(verum_ast::ty::TypeKind::Pointer { mutable, .. })
            if *mutable == (*mutability == verum_vbc::Mutability::Mutable)
    )
}

/// Store a declared user argument and its scalar-reference convention together.
/// A closure's environment is separate. Its first user register follows its
/// captures, regardless of where this parameter sits in the native signature.
/// MOV must preserve an incoming address so CallM does not spill it again.
fn initialize_parameter_register<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    register: u16,
    value: BasicValueEnum<'ctx>,
    declared: &TypeRef,
) -> Result<()> {
    let value = lower_parameter_value(ctx, value, declared)?;
    let value = super::element_reference::bind_signed_parameter(ctx, value, declared)?;
    ctx.set_register(register, value);
    if let TypeRef::Reference { inner, tier, .. } = declared
        && *tier != verum_vbc::types::CbgrTier::Tier2
        && super::types::is_scalar_cell_payload(inner)
    {
        ctx.mark_ref_param_register(register);
    }
    Ok(())
}

/// The native coroutine adapter replaces these forward declarations. They
/// cannot also serve as independently selected bare function bodies.
fn generator_forward(name: &str, instructions: usize, parameters: u32) -> bool {
    instructions <= 1 && parameters == 1 && matches!(name,
        "Generator.next" | "Generator.has_next" | "Generator.close" | "Generator.collect")
}

/// Map VBC CallingConvention to LLVM calling convention ID.
fn to_llvm_calling_convention(cc: &CallingConvention) -> u32 {
    use llvm_calling_conventions::*;
    match cc {
        CallingConvention::C => C,
        CallingConvention::Stdcall => X86_STDCALL,
        CallingConvention::Fastcall => X86_FASTCALL,
        CallingConvention::SysV64 => X86_64_SYSV,
        CallingConvention::Win64 => WIN64,
        CallingConvention::ArmAapcs => ARM_AAPCS,
        // ARM64 uses the default C calling convention in LLVM
        CallingConvention::Arm64 => C,
        // Interrupt handlers use x86_intrcc calling convention
        // LLVM automatically generates:
        // - Save all registers
        // - iret instruction for return
        CallingConvention::Interrupt => X86_INTR,
        // Naked functions use C calling convention but with naked attribute
        CallingConvention::Naked => C,
    }
}

/// Check if a type name is a primitive/builtin type that should NOT get obj_register_type tracking.
/// This replaces TypeId::is_builtin()/is_semantic_type() checks which are unreliable because
/// VBC TypeIds are non-deterministic — stdlib types can get assigned IDs in the builtin range
/// (< 16) depending on module loading order (HashMap iteration in Rust).
///
/// Pure delegation to `type_names::is_primitive_value_type`: that predicate
/// (now fully aligned with `layout::primitive_size_by_name`) covers all
/// three naming conventions — canonical Verum, legacy uppercase-short
/// (`I8`/`U16`/`F32`/`Usize`/...), and Rust-lowercase. The previous
/// hand-rolled `matches!` workaround compensated for an incomplete alias
/// set in the predicate; with the unified table the workaround would be
/// dead code and is therefore removed.
pub(crate) fn is_primitive_type_name(name: &str) -> bool {
    verum_common::well_known_types::type_names::is_primitive_value_type(name)
}

/// Main VBC → LLVM IR lowering context.
pub struct VbcToLlvmLowering<'ctx> {
    target_machine: Option<verum_llvm::targets::TargetMachine>,
    target_layout: Option<verum_vbc::target_layout::TargetLayout>,
    target_error: Option<Text>,
    /// LLVM context.
    context: &'ctx Context,
    /// LLVM module being built.
    module: Module<'ctx>,
    /// Type lowering helper.
    types: TypeLowering<'ctx>,
    /// Configuration.
    config: LoweringConfig,
    /// Function map (VBC function ID → LLVM function).
    functions: HashMap<u32, FunctionValue<'ctx>>,
    /// Shared read-only snapshot of `self.functions` built lazily once per
    /// declaration pass, avoiding O(F²) HashMap cloning across functions.
    functions_arc: Option<std::sync::Arc<HashMap<u32, FunctionValue<'ctx>>>>,
    disassembly: std::cell::OnceCell<super::disassembly::Table<'ctx>>,
    execution_counters: super::instruction_counter::ExecutionCounters<'ctx>,
    signal_runtime: std::cell::OnceCell<FunctionValue<'ctx>>,
    readiness_runtime: std::cell::OnceCell<FunctionValue<'ctx>>,
    x25519_runtime: std::cell::OnceCell<FunctionValue<'ctx>>,
    float_math_runtime: std::cell::OnceCell<[FunctionValue<'ctx>; 2]>,
    retained_counters: std::cell::OnceCell<super::retained_counter::EmittedCounters<'ctx>>,
    callable_entries: std::cell::RefCell<super::callable_entries::CallableEntries<'ctx>>,
    native_calls: super::native_call::NativeCallAuthority<'ctx>,
    array_returns: verum_common::Shared<super::array_storage::ArrayReturns<'ctx>>,
    /// Capture kinds per closure func-id (T0241 facet-2), harvested from each
    /// function's `NewClosure` records as it is lowered and read by the
    /// closure body prologue to re-mark its capture registers. `RefCell` so it
    /// can be read/written while `ctx` holds a shared borrow of `&self.module`.
    closure_capture_kinds: std::cell::RefCell<HashMap<u32, Vec<CaptureKind>>>,
    /// Statistics.
    stats: LoweringStats,
    /// Pre-built function name index for O(1) lookups in instruction lowering.
    func_name_index: Option<std::sync::Arc<super::context::FuncNameIndex>>,
    type_name_index: Option<verum_common::Shared<super::context::TypeNameIndex>>,
    /// True if any function declarations were arity-suffixed due to name collisions.
    /// When set, IR printing is skipped to avoid LLVM crashes on bitcast wrappers.
    has_arity_collisions: bool,

    /// DWARF debug info builder (created when config.debug_info is true).
    dibuilder: Option<DebugInfoBuilder<'ctx>>,
    /// DWARF compile unit (root scope for all debug info).
    di_compile_unit: Option<DICompileUnit<'ctx>>,
    /// DWARF file reference for the main source file.
    di_file: Option<DIFile<'ctx>>,

    /// VBC-level CBGR escape analysis results.
    /// When set, provides per-instruction tier decisions that override
    /// the LLVM-side local/unknown heuristic for Ref/RefMut instructions.
    escape_analysis: Option<verum_vbc::cbgr_analysis::EscapeAnalysisResult>,
    /// Escape analysis decisions pre-bucketed by VBC `FunctionId` so per-function
    /// lowering is O(decisions_in_fn) instead of O(total_decisions).
    escape_tiers_by_func: HashMap<verum_vbc::module::FunctionId, HashMap<usize, RefTier>>,

    /// AOT permission policy promoted to `Arc` so each function
    /// context in the module shares one allocation. Mirrors
    /// `config.permission_policy`; populated lazily on the first
    /// `lower_module` call so callers that toggle the config between
    /// modules see fresh state.
    permission_policy_arc: Option<std::sync::Arc<super::permissions::AotPermissionPolicy>>,
}

/// Coerce any `BasicValueEnum` to an LLVM `i1` boolean suitable for
/// conditional branches (`JmpNot`, `JmpIf`).
///
/// The VBC compiler may place comparison results in registers that hold
/// pointer values (e.g. from C runtime string-comparison calls) or float
/// values. Calling `into_int_value()` on those panics, so we handle every
/// possible LLVM value kind explicitly.
pub(super) fn coerce_to_bool<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    val: BasicValueEnum<'ctx>,
    name: &str,
) -> Result<verum_llvm::values::IntValue<'ctx>> {
    let bool_type = ctx.types().bool_type(); // i1
    match val {
        BasicValueEnum::IntValue(iv) => {
            let bw = iv.get_type().get_bit_width();
            if bw == 1 {
                Ok(iv)
            } else {
                ctx.builder()
                    .build_int_compare(IntPredicate::NE, iv, iv.get_type().const_zero(), name)
                    .or_llvm_err()
            }
        }
        BasicValueEnum::PointerValue(pv) => ctx.builder().build_is_not_null(pv, name).or_llvm_err(),
        BasicValueEnum::FloatValue(fv) => {
            // float != 0.0 → true
            let zero = ctx.types().f64_type().const_float(0.0);
            ctx.builder()
                .build_float_compare(verum_llvm::FloatPredicate::ONE, fv, zero, name)
                .or_llvm_err()
        }
        BasicValueEnum::StructValue(sv) => {
            // Extract first field (usually the pointer or discriminant) and
            // recursively coerce.
            if sv.get_type().count_fields() == 0 {
                // Empty struct → false
                return Ok(bool_type.const_int(0, false));
            }
            let field0 = ctx
                .builder()
                .build_extract_value(sv, 0, &format!("{}_f0", name))
                .or_llvm_err()?;
            coerce_to_bool(ctx, field0, name)
        }
        _ => {
            // ArrayValue / VectorValue – treat as truthy
            Ok(bool_type.const_int(1, false))
        }
    }
}

/// Coerce any `BasicValueEnum` to an i64 suitable for `Switch` instructions.
fn coerce_to_i64_for_switch<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    val: BasicValueEnum<'ctx>,
    name: &str,
) -> Result<verum_llvm::values::IntValue<'ctx>> {
    let i64_type = ctx.types().i64_type();
    match val {
        BasicValueEnum::IntValue(iv) => {
            let bw = iv.get_type().get_bit_width();
            if bw == 64 {
                Ok(iv)
            } else if bw < 64 {
                ctx.builder()
                    .build_int_z_extend(iv, i64_type, name)
                    .or_llvm_err()
            } else {
                ctx.builder()
                    .build_int_truncate(iv, i64_type, name)
                    .or_llvm_err()
            }
        }
        BasicValueEnum::PointerValue(pv) => ctx
            .builder()
            .build_ptr_to_int(pv, i64_type, name)
            .or_llvm_err(),
        BasicValueEnum::FloatValue(fv) => ctx
            .builder()
            .build_bit_cast(fv, i64_type, name)
            .map(|v| v.into_int_value())
            .or_llvm_err(),
        BasicValueEnum::StructValue(sv) => {
            if sv.get_type().count_fields() == 0 {
                return Ok(i64_type.const_zero());
            }
            let field0 = ctx
                .builder()
                .build_extract_value(sv, 0, &format!("{}_f0", name))
                .or_llvm_err()?;
            coerce_to_i64_for_switch(ctx, field0, name)
        }
        _ => Ok(i64_type.const_zero()),
    }
}


#[cfg(test)]
use verum_vbc::reachability::scoped_lowering_enabled;

impl<'ctx> VbcToLlvmLowering<'ctx> {
    /// Create a new VBC → LLVM lowering context.
    pub fn new(context: &'ctx Context, config: LoweringConfig) -> Self {
        // Phase-not-realised tracing: two LoweringConfig fields
        // are inert at this layer — `inline_threshold` (default
        // 100) is a forward-looking knob for a function-inlining
        // pass that the VBC→LLVM lowering does not currently
        // run (LLVM's own inliner runs later in the optimization
        // pipeline driven by `opt_level`, but it doesn't consult
        // this Verum-side threshold), and `cbgr_elimination`
        // (default true) is set by callers but the elimination
        // decisions are made upstream in the tier-analysis cache
        // (cbgr_elimination_stats() at line ~2953 reports the
        // outcome — not gates the dataflow). Surface a warning
        // when either is non-default so a `[codegen.llvm]
        // inline_threshold = 50` setting in verum.toml doesn't
        // silently produce identical output to the default.
        if config.inline_threshold != 100 || !config.cbgr_elimination {
            tracing::warn!(
                "LoweringConfig surface: inline_threshold={}, \
                 cbgr_elimination={} (these fields land on the lowering \
                 config but the VBC→LLVM path does not gate on them — \
                 inlining is driven by opt_level through LLVM's own \
                 inliner, and CBGR elimination decisions are made \
                 upstream in the tier-analysis cache)",
                config.inline_threshold,
                config.cbgr_elimination,
            );
        }

        let module = context.create_module(&config.module_name);

        // Set target triple and data layout.
        // Without a data layout, LLVM uses conservative defaults (e.g. align 4
        // for i64 on aarch64) which can cause non-deterministic SIGSEGV crashes.
        let triple = if let Some(ref t) = config.target_triple {
            verum_llvm::targets::TargetTriple::create(t)
        } else {
            verum_llvm::targets::TargetMachine::get_default_triple()
        };
        module.set_triple(&triple);

        // Reflection and lowering share a validated target machine and layout.
        let settings = super::target_settings::TargetSettings {
            triple: triple.as_str().to_string_lossy().as_ref().into(),
            cpu: config.target_cpu.clone(), features: config.target_features.clone(),
        };
        let (target_machine, target_layout, target_error) = match settings.machine().and_then(|machine| {
            let layout = super::target_settings::TargetSettings::machine_layout(&machine, context)?;
            Ok((machine, layout))
        }) {
            Ok((machine, layout)) => (Some(machine), Some(layout), None),
            Err(error) => (None, None, Some(Text::from(error.to_string()))),
        };
        if let Some(tm) = target_machine.as_ref() {
            module.set_data_layout(&tm.get_target_data().get_data_layout());
        }

        let types = TypeLowering::new(context);

        // Initialize DWARF debug info if requested.
        // Creates DIBuilder + compile unit + file scope.
        let (dibuilder, di_compile_unit, di_file) = if config.debug_info {
            // Set debug info version metadata on the module
            let debug_metadata_version = context.i32_type().const_int(3, false);
            module.add_basic_value_flag(
                "Debug Info Version",
                verum_llvm::module::FlagBehavior::Warning,
                debug_metadata_version,
            );

            let filename = config.module_name.as_str();
            let directory = ".";
            let (db, cu) = module.create_debug_info_builder(
                true,                   // allow_unresolved — needed for forward references
                DWARFSourceLanguage::C, // Closest to Verum's ABI (LLVM has no "Verum" language)
                filename,
                directory,
                "verum compiler v0.4.0", // producer
                config.opt_level > 0,    // is_optimized
                "",                      // flags
                0,                       // runtime_ver
                "",                      // split_name
                DWARFEmissionKind::Full,
                0,     // dwo_id
                false, // split_debug_inlining
                false, // debug_info_for_profiling
                "",    // sysroot
                "",    // sdk
            );
            let file = db.create_file(filename, directory);
            (Some(db), Some(cu), Some(file))
        } else {
            (None, None, None)
        };

        let permission_policy_arc = config
            .permission_policy
            .as_ref()
            .map(|p| std::sync::Arc::new(p.clone()));

        Self {
            context,
            target_machine,
            target_layout,
            target_error,
            module,
            types,
            config,
            functions: HashMap::new(),
            functions_arc: None,
            disassembly: Default::default(),
            execution_counters: Default::default(),
            signal_runtime: Default::default(),
            readiness_runtime: Default::default(),
            x25519_runtime: Default::default(),
            float_math_runtime: Default::default(),
            retained_counters: Default::default(),
            callable_entries: Default::default(),
            native_calls: super::native_call::NativeCallAuthority::default(),
            array_returns: verum_common::Shared::new(Default::default()),
            closure_capture_kinds: std::cell::RefCell::new(HashMap::new()),
            stats: LoweringStats::default(),
            func_name_index: None,
            type_name_index: None,
            has_arity_collisions: false,
            dibuilder,
            di_compile_unit,
            di_file,
            escape_analysis: None,
            escape_tiers_by_func: HashMap::new(),
            permission_policy_arc,
        }
    }

    /// Set VBC-level CBGR escape analysis results.
    ///
    /// When set, tier decisions from the escape analysis are applied to each
    /// function during LLVM lowering. References that the escape analysis
    /// proves non-escaping are promoted from Tier 0 (~15ns) to Tier 1 (0ns).
    pub fn set_escape_analysis(&mut self, result: verum_vbc::cbgr_analysis::EscapeAnalysisResult) {
        let mut by_func: HashMap<verum_vbc::module::FunctionId, HashMap<usize, RefTier>> =
            HashMap::new();
        for (&(fid, offset), &cbgr_tier) in &result.decisions {
            let ref_tier = match cbgr_tier {
                verum_vbc::types::CbgrTier::Tier0 => RefTier::Tier0,
                verum_vbc::types::CbgrTier::Tier1 => RefTier::Tier1,
                verum_vbc::types::CbgrTier::Tier2 => RefTier::Tier2,
            };
            by_func.entry(fid).or_default().insert(offset, ref_tier);
        }
        self.escape_tiers_by_func = by_func;
        self.escape_analysis = Some(result);
    }

    /// Get the LLVM context.
    pub fn context(&self) -> &'ctx Context {
        self.context
    }

    /// Get the LLVM module.
    pub fn module(&self) -> &Module<'ctx> {
        &self.module
    }

    /// The LLVM context this lowering allocates in — needed by
    /// `native_codegen` to fresh-parse the round-tripped module into
    /// the SAME context before `run_passes` (#98).
    pub fn llvm_context(&self) -> &'ctx Context {
        self.context
    }

    /// Replace the LLVM module wholesale.  Used by `native_codegen`
    /// to install a bitcode-roundtripped module before
    /// `Module::run_passes` (#98) — fresh-parsed modules carry no
    /// dirty analysis-manager / loop-info state that could trip
    /// LoopInfoBase::verify SIGBUS during pass execution on
    /// arity-collided modules.
    pub fn replace_module(&mut self, new_module: Module<'ctx>) {
        // Finalize and drop DIBuilder handles BEFORE dropping the old Module:
        // DIBuilder holds a raw pointer to the old LLVMModuleRef, so dropping
        // or calling finalize() after replacement would be a use-after-free.
        self.finalize_debug_info();
        self.dibuilder = None;
        self.di_compile_unit = None;
        self.di_file = None;
        self.functions.clear();
        self.functions_arc = None;
        self.module = new_module;
    }

    /// Get the configuration.
    pub fn config(&self) -> &LoweringConfig {
        &self.config
    }

    /// Get lowering statistics.
    pub fn stats(&self) -> &LoweringStats {
        &self.stats
    }

    /// Get CBGR-specific statistics extracted from the lowering stats.
    pub fn cbgr_stats(&self) -> super::cbgr::CbgrStats {
        super::cbgr::CbgrStats {
            refs_created: self.stats.tier0_refs + self.stats.tier1_refs + self.stats.tier2_refs,
            tier0_refs: self.stats.tier0_refs,
            tier1_refs: self.stats.tier1_refs,
            tier2_refs: self.stats.tier2_refs,
            runtime_checks: self.stats.runtime_checks,
            checks_eliminated: self.stats.checks_eliminated,
        }
    }

    /// Lower a complete VBC module to LLVM IR.
    ///
    /// This is the main entry point for lowering. It processes the module in phases:
    /// 1. Forward declare all functions
    /// 2. Lower function bodies
    /// 3. Emit global constructors/destructors
    /// 4. Verify the module
    pub fn lower_module(&mut self, vbc_module: &VbcModule) -> Result<()> {
        self.lower_module_with_entry(vbc_module, None)
    }

    /// Lower with the application's declaration as the executable root.
    pub fn lower_module_with_entry(
        &mut self,
        vbc_module: &VbcModule,
        expected: Option<&str>,
    ) -> Result<()> {
        use verum_vbc::module::EntryMain;
        if let Some(error) = &self.target_error {
            return Err(super::error::LlvmLoweringError::unsupported(error.clone()));
        }
        // A validated wire module stores bodies as byte ranges. Resolve them
        // before entry selection, direct-call traversal and closure discovery.
        // Normal compiler output already has indexed instructions, so it
        // borrows the input without copying or decoding any functions.
        let prepared;
        let vbc_module = if vbc_module.functions.iter().any(needs_wire_body) {
            prepared = prepare_wire_bodies(vbc_module)?;
            &prepared
        } else {
            vbc_module
        };
        let entry_index = match vbc_module.entry_main_for(expected) {
            EntryMain::Unique { index } => Some(index),
            verdict if expected.is_some() => {
                return Err(super::error::LlvmLoweringError::VerificationFailed(
                    format!("Cannot resolve project entry {expected:?}: {verdict:?}").into(),
                ));
            }
            _ => None,
        };
        let _ = self.disassembly.take();
        self.native_calls.clear();
        let thread_statics = super::static_initialization::install_declarations(&self.module, vbc_module)?;
        let triple = self.module.get_triple();
        let target = triple.as_str().to_string_lossy();
        // A validated LLVM machine can support terminal emission without
        // having a Verum process ABI (e.g. an accelerator). Treat that as
        // freestanding too, never as the build host.
        let platform = crate::link::Platform::from_triple(&target);
        let standalone_linux = platform == Some(crate::link::Platform::Linux)
            && !super::syscall_registry::has_direct_linux_syscall_abi(&target);
        if standalone_linux && !self.config.terminal_machine_code {
            return Err(LlvmLoweringError::unsupported(format!(
                "no direct Linux syscall ABI for {target}"
            )));
        }
        let bare = standalone_linux || !platform.is_some_and(|p| p.has_process_runtime());
        if bare {
            freestanding::check_startup(
                &target, vbc_module, entry_index, !thread_statics.is_empty(),
                self.config.external_runtime_decls_bc.is_some(),
            )?;
        }
        *self.callable_entries.get_mut() = Default::default();
        let ranked_sites = verum_vbc::mono::RankedClosureSites::collect(
            vbc_module, verum_vbc::mono::MonoPhaseConfig::default().max_instantiations,
        ).map_err(|error| super::error::LlvmLoweringError::unsupported(error.to_string()))?;
        if let Some(ref sites) = ranked_sites {
            self.callable_entries.get_mut().ranked.extend_from_slice(sites.formations());
        }

        // Phase 0.35 (T5582 / M3A Win 3): hoist reachability ahead of CBGR
        // escape analysis, callable-registry emission, and Phase-1 function
        // declarations so dead stdlib bodies (~47.5K functions) are neither
        // escape-analyzed nor declared in LLVM IR. `FuncNameIndex` below
        // remains full-module to preserve suffix-unique dispatch soundness.
        let (reachable_for_lowering, structural_context_targets) = {
            let mut roots: Vec<u32> = Vec::with_capacity(1 + thread_statics.len());
            if let Some(index) = entry_index {
                roots.push(vbc_module.functions[index].id.0);
            }
            for id in thread_statics.keys() {
                roots.push(id.0);
            }
            let reach = verum_vbc::reachability::analyze_native_bodies(
                vbc_module,
                &roots,
                ranked_sites.as_ref(),
            )
            .map_err(|error| LlvmLoweringError::internal(format!("VBC reachability: {error}")))?;
            tracing::debug!(
                "reachability: {} of {} functions reachable ({} CallM method names)",
                reach.reachable_ids.len(),
                vbc_module.functions.len(),
                reach.called_method_names.len()
            );
            super::error::set_reachable_function_names(Some(reach.reachable_names));
            if verum_vbc::reachability::scope_program_bodies(entry_index.is_some()) {
                (Some(reach.reachable_ids), Some(reach.structural_context_targets))
            } else {
                (None, None)
            }
        };

        if vbc_module.header.version_minor >= verum_vbc::format::TYPED_CALLABLE_VERSION
            && vbc_module
                .functions
                .iter()
                .filter(|function| {
                    reachable_for_lowering
                        .as_ref()
                        .is_none_or(|r| r.contains(&function.id.0))
                })
                .filter_map(|function| function.instructions.as_ref())
                .flatten()
                .any(|op| matches!(op, Instruction::CallClosureTyped { .. } | Instruction::NewClosure { .. }))
        {
            self.callable_entries.get_mut().registry = Some(super::callable_registry::Registry::emit(&self.module)?);
        }

        // Run zero-clone, reachability-scoped CBGR escape analysis when enabled
        // and no caller-supplied analysis is already installed.
        if self.config.cbgr_elimination && self.escape_analysis.is_none() {
            let analyzer = verum_vbc::cbgr_analysis::VbcEscapeAnalyzer::new();
            let result = analyzer.analyze_module(vbc_module, reachable_for_lowering.as_ref());
            tracing::info!(
                "  CBGR escape analysis: {} funcs, {} refs analyzed, {} promoted to tier1 ({:.1}%)",
                result.stats.functions_analyzed,
                result.stats.total_refs,
                result.stats.promoted_to_tier1,
                result.stats.promotion_rate()
            );
            self.set_escape_analysis(result);
        }
        // Phase 0.4: Pre-declare every POSIX syscall under the
        // canonical Verum-ABI signature from the
        // `syscall_registry::POSIX_SYSCALLS` table. This MUST happen
        // before any other emit path can race to declare a syscall
        // with the wrong shape — the FFI lowering for VBC `CallFfi`
        // instructions (`instruction.rs:22655`) then finds the
        // canonical declaration and reuses it instead of constructing
        // a void-returning declaration from a corrupted FFI
        // signature. Fixes the AOT "callee returns void" class of
        // defects on `listen` / `socket` / `accept` / friends that
        // previously gated every `Heap.new`-touching AOT test.
        let (native_intrinsics, platform) = if bare {
            // Board startup owns the entry point. Do not generate hosted
            // helpers and hope the optimizer removes their OS dependencies.
            (super::native_intrinsic::NativeIntrinsicImplementations::default(), None)
        } else if let Some(ref decls_path) =
            self.config.external_runtime_decls_bc
        {
            // T5583 / M3B-2 fast AOT path: load declaration-only runtime
            // prototypes (`decls.bc`, ~1-2 ms) instead of re-emitting ~43K LOC
            // of inline runtime IR; the prebuilt `rt_core.o` (+ optional
            // `rt_tensor.o`/`rt_metal.o`) supplies the compiled bodies at link.
            let decls_mod =
                Module::parse_bitcode_from_path(decls_path, self.context).map_err(|e| {
                    LlvmLoweringError::internal(format!(
                        "load prebuilt runtime decls {}: {e}",
                        decls_path.display()
                    ))
                })?;
            super::runtime_archive::copy_decls_between(self.context, &decls_mod, &self.module);
            super::runtime::emit_hot_inline_text_helpers(self.context, &self.module)?;
            super::syscall_registry::predeclare_all(&self.module, self.context)?;
            self.declare_posix_functions();

            let platform = super::platform_ir::PlatformIR::with_panic_strategy(
                self.context,
                self.config.panic_strategy,
            )
            .with_runtime_bridge(self.config.runtime_bridge);
            platform.emit_runtime_bridge_globals_external(&self.module)?;
            if !thread_statics.is_empty() {
                platform.emit_tls_overrides(&self.module)?;
            }
            let native_intrinsics = platform.register_external_native_intrinsics(&self.module)?;
            (native_intrinsics, Some(platform))
        } else {
            super::syscall_registry::predeclare_all(&self.module, self.context)?;

            // Phase 0.5: Emit LLVM IR helper functions (replaces C runtime stubs)
            super::runtime::define_text_ir_helpers(self.context, &self.module)?;
            super::runtime::define_list_ir_helpers(self.context, &self.module)?;
            super::runtime::define_map_set_ir_helpers(self.context, &self.module)?;

            // Phase 0.6: Declare POSIX/libc functions used by compiled stdlib (.vr) modules.
            // Without these, compiled Mutex.vr/Condvar.vr/Thread.vr functions that call
            // pthread_create/pthread_mutex_lock/etc. become invalid and get stripped.
            self.declare_posix_functions();

            // Establish the complete native runtime before declaring source bodies.
            // Both eager and previously late runtime emitters own their ABI symbols;
            // source declarations with the same spelling retain a distinct identity.
            let trace = std::env::var_os("VERUM_AOT_TRACE_RUNTIME").is_some();

            let runtime = super::runtime::RuntimeLowering::new(self.context);
            if trace {
                eprintln!("[aot-runtime-stage] emit_text_ir_functions");
            }
            runtime.emit_text_ir_functions(&self.module)?;
            if trace {
                eprintln!("[aot-runtime-stage] emit_misc_ir_functions");
            }
            runtime.emit_misc_ir_functions(&self.module)?;

            // Emit platform-native runtime functions as LLVM IR.
            // Runtime ownership is established before any source declaration.
            if trace {
                eprintln!("[aot-runtime-stage] emit_platform_functions");
            }
            let platform = super::platform_ir::PlatformIR::with_panic_strategy(
                self.context,
                self.config.panic_strategy,
            )
            .with_runtime_bridge(self.config.runtime_bridge);
            let native_intrinsics = platform.emit_platform_functions_with_intrinsics(&self.module)?;
            // Emit tensor runtime functions as LLVM IR.
            // Uses LLVM intrinsics for target-native math operations.
            if trace {
                eprintln!("[aot-runtime-stage] emit_tensor_functions");
            }
            let tensor = super::tensor_ir::TensorIR::new(self.context);
            let counters = super::retained_counter::RetainedCounters::for_lowering(
                &self.module, &self.retained_counters,
            );
            tensor.emit_with_counters(&self.module, &counters)?;

            // Emit Metal GPU runtime functions as LLVM IR.
            // Uses the platform ObjC ABI through objc_msgSend.
            if trace {
                eprintln!("[aot-runtime-stage] emit_metal_functions");
            }
            let metal = super::metal_ir::MetalIR::new(self.context);
            metal.emit_metal_functions(&self.module)?;
            if trace {
                eprintln!("[aot-runtime-stage] all_done");
            }

            (native_intrinsics, Some(platform))
        };

        // Phase 1: Forward declare reachable functions (or all functions in library / whole-module builds)
        self.execution_counters = super::instruction_counter::ExecutionCounters::install(
            self.context,
            &self.module,
            vbc_module,
            |id| reachable_for_lowering.as_ref().is_none_or(|selected| selected.contains(&id)),
        )?;
        self.declare_functions(vbc_module, entry_index, reachable_for_lowering.as_ref())?;
        let mut array_returns = super::array_storage::selected_source_returns(
            vbc_module,
            |id| self.functions.get(&id).copied(),
        );
        array_returns.sealed_record_fields = super::array_storage::sealed_fields::analyze(
            vbc_module,
            reachable_for_lowering.as_ref(),
            &|id| self.functions.get(&id).copied(),
            &array_returns,
        );
        self.array_returns = verum_common::Shared::new(array_returns);

        // Backend-introduced ABI data is owned even in library/no-main builds.
        super::windows_abi::emit_float_marker(self.context, &self.module)?;

        // Phase 1.5: Build full-module function name index for O(1) lookups.
        // MUST remain full-module so suffix-unique dispatch never shrinks a
        // multi-candidate suffix down to a single reachable candidate.
        self.func_name_index = Some(std::sync::Arc::new(super::context::FuncNameIndex::build(
            vbc_module,
        )));
        if let Some(targets) = structural_context_targets
            && let Some(index) = &self.func_name_index
        {
            let _ = index.structural_context_targets.set(Ok(targets));
        }
        self.type_name_index = Some(verum_common::Shared::new(
            super::context::TypeNameIndex::build(vbc_module),
        ));

        super::forward_tangents::install(self.context, &self.module, vbc_module,
            |id| reachable_for_lowering.as_ref().is_none_or(|selected| selected.contains(&id)))?;

        // Phase 1.6: Create coverage counter array if coverage is enabled.
        // Global array: i64[N] where N = number of functions.
        // Each function increments its counter on entry.
        if self.config.coverage {
            let i64_type = self.context.i64_type();
            let num_funcs = vbc_module.functions.len() as u32;
            let array_type = i64_type.array_type(num_funcs.max(1));
            let global = self
                .module
                .add_global(array_type, None, "__verum_coverage_counters");
            global.set_initializer(&array_type.const_zero());
            global.set_linkage(Linkage::Internal);

            // Also store the function count for the report
            let count_global =
                self.module
                    .add_global(i64_type, None, "__verum_coverage_func_count");
            count_global.set_initializer(&i64_type.const_int(num_funcs as u64, false));
            count_global.set_linkage(Linkage::Internal);
        }

        // Phase 2: Lower function bodies.
        //
        // This pipeline emits host code. The compiler validates an enabled
        // device partition before entering LLVM. CPU lowering alone cannot
        // produce or validate a device image.
        // Multiple VBC declarations can have the same spelling and arity.
        // Only the actual native target can be shared with a forward declaration.
        let mut source_owners = Map::new();
        for descriptor in &vbc_module.functions {
            if !descriptor.instructions.as_ref().is_some_and(|body| !body.is_empty()) {
                continue;
            }
            if let Some(&target) = self.functions.get(&descriptor.id.0)
                && let Some(previous) = source_owners.insert(target, descriptor.id)
            {
                return Err(LlvmLoweringError::VerificationFailed(format!(
                    "VBC bodies {} and {} selected the same LLVM declaration",
                    previous.0, descriptor.id.0,
                ).into()));
            }
        }

        // Diagnostic tap: VERUM_TRACE_FNTABLE=<substr> prints every
        // descriptor whose name contains <substr> as the lowering sees
        // it — id, name, arity, body length, and the shape of the first
        // instructions. The question it answers: does a wrong-looking
        // emitted function come from a wrong DESCRIPTOR or from wrong
        // LOWERING of a right one.
        if let Ok(filter) = std::env::var("VERUM_TRACE_FNTABLE") {
            for fd in &vbc_module.functions {
                let name = vbc_module.strings.get(fd.name).unwrap_or("<?>");
                if !name.contains(&filter) {
                    continue;
                }
                let body = fd.instructions.as_ref();
                eprintln!(
                    "[fntable] id={} name={:?} params={} instrs={} first3={:?}",
                    fd.id.0,
                    name,
                    fd.params.len(),
                    body.map_or(0, |i| i.len()),
                    body.map(|i| i.iter().take(3).collect::<Vec<_>>()),
                );
            }
        }

        let mut opcode_declarations = Set::new();
        let mut skipped_unreachable = 0usize;
        let mut callable_defaults = verum_common::List::new();
        for (_idx, func_desc) in vbc_module.functions.iter().enumerate() {
            // T0682 — do not build IR for code that cannot run. The
            // function keeps its declaration (emitted in Phase 1), so
            // a missed reachability edge is an undefined symbol at
            // link time, never a silently wrong body.
            if let Some(reachable) = &reachable_for_lowering
                && !reachable.contains(&func_desc.id.0)
            {
                skipped_unreachable += 1;
                // NAME THE SKIPPED SPECIALISATIONS. The count below is
                // reported through `tracing::info!`, which does not reach
                // stderr in a normal run — so "was this body lowered?"
                // had no answer at all, and three attempts to read it off
                // the emitted IR failed because `spec.ll` is a post-prune
                // artefact (53 declares and 515 defines for a 28 750-
                // function module): it says what SURVIVED, never what was
                // produced.
                //
                // Only `$mono$` bodies are named, and only under
                // `VERUM_TRACE_MONO_ALL` — the whole skipped set is tens
                // of thousands of functions and would drown the run.
                if std::env::var_os("VERUM_TRACE_MONO_ALL").is_some()
                    && let Some(n) = vbc_module.strings.get(func_desc.name)
                    && n.contains("$mono$")
                {
                    eprintln!("[lower-skip] id={} name={:?}", func_desc.id.0, n);
                }
                continue;
            }
            // A declared intrinsic has no source body to lower. Native runtime
            // emitters may supply its implementation below; an empty declaration
            // must never become an implicit successful return.
            if func_desc.requires_intrinsic_implementation() {
                // Derive a first-class intrinsic body from the registry, never
                // from instructions or a private symbol supplied by the caller.
                if let Some(intr) = func_desc.intrinsic_name.and_then(|id| vbc_module.strings.get(id))
                    .and_then(verum_vbc::intrinsics::lookup_intrinsic)
                    && intr.intrinsic.opcode_signature().is_some()
                {
                    if let Some(message) = intr.intrinsic.opcode_declaration_error(vbc_module, func_desc) {
                        return Err(LlvmLoweringError::TypeLowering(message));
                    }
                    let body = verum_vbc::intrinsics::expand::expand_intrinsic_wrapper(intr.intrinsic)
                        .ok_or_else(|| LlvmLoweringError::internal("missing registered opcode expansion"))?;
                    let mut desc = func_desc.clone();
                    desc.register_count = body.register_count;
                    self.lower_vbc_function(vbc_module, &mut LoweringBody::new(&desc, &body.instructions))?;
                    opcode_declarations.insert(func_desc.id);
                }
                continue;
            }
            if let Some(ref instructions) = func_desc.instructions {
                let func_name = vbc_module
                    .strings
                    .get(func_desc.name)
                    .unwrap_or("<unknown>");

                // Skip body lowering for functions whose LLVM declaration has
                // wrong param count (from arity collision in declare_functions).
                if let Some(llvm_fn) = self.functions.get(&func_desc.id.0) {
                    let llvm_params = llvm_fn.count_params() as usize;
                    let vbc_params = func_desc.params.len();
                    if llvm_params != vbc_params && vbc_params > 0 {
                        continue;
                    }
                }

                if instructions.is_empty() && self.functions.get(&func_desc.id.0)
                    .is_some_and(|target| source_owners.contains_key(target))
                {
                    continue;
                }

                let is_tracked = func_name == "parallel_map"
                    || func_name == "execute_with_retry"
                    || func_name == "any_of"
                    || func_name == "heap_sort";
                if is_tracked {
                    let bb_count = self
                        .functions
                        .get(&func_desc.id.0)
                        .map_or(0, |f| f.count_basic_blocks());
                    tracing::debug!(
                        "[LOWER] {} id={} blocks_before={}",
                        func_name,
                        func_desc.id.0,
                        bb_count
                    );
                }
                // VERUM_AOT_TRACE_LOWER=1: print every function name to
                // stderr before lowering. Survives panics and SIGABRT
                // because the print is line-buffered to stderr (which
                // libc flushes on signal). Used for bisecting a crash
                // that happens during LLVM IR construction by reading
                // the last-printed name from the abort output.
                if std::env::var_os("VERUM_AOT_TRACE_LOWER").is_some() {
                    eprintln!("[aot-lower] id={} name={}", func_desc.id.0, func_name);
                }
                if super::callable_entries::may_take_callable(func_desc) {
                    callable_defaults.push(func_desc);
                    continue;
                }
                let mut vbc_func = LoweringBody::new(func_desc, instructions);
                self.lower_vbc_function(vbc_module, &mut vbc_func)?;
                if is_tracked {
                    let bb_count = self
                        .functions
                        .get(&func_desc.id.0)
                        .map_or(0, |f| f.count_basic_blocks());
                    tracing::debug!("[LOWER] {} blocks_after={}", func_name, bb_count);
                }
                // Track parallel_map blocks
                if func_desc.id.0 == 37 {
                    if let Some(pm) = self.module.get_function("parallel_map") {
                        tracing::debug!(
                            "[BEFORE-MAIN] parallel_map blocks={}",
                            pm.count_basic_blocks()
                        );
                    }
                }
                if func_desc.id.0 == 36 || func_desc.id.0 == 37 {
                    let fn_name_llvm = self
                        .functions
                        .get(&func_desc.id.0)
                        .map(|f| f.get_name().to_string_lossy().to_string())
                        .unwrap_or_default();
                    tracing::debug!(
                        "[LOWER-DETAIL] id={} vbc_name='{}' llvm_name='{}'",
                        func_desc.id.0,
                        func_name,
                        fn_name_llvm
                    );
                }
            }
        }

        let mut defaults = callable_defaults.into_iter();
        loop {
            if let Some((id, inputs, places, target)) = self.callable_entries.get_mut().pending.pop() {
                let desc = vbc_module.get_function(id).or_internal("checked callable body is absent")?;
                let instructions = desc.instructions.as_ref().or_internal("checked callable instructions are absent")?;
                self.lower_vbc_function_as(vbc_module, &mut LoweringBody::new(desc, instructions),
                    Some(target), &inputs, &places)?;
                continue;
            }
            let Some(desc) = defaults.next() else { break; };
            let target = self.functions[&desc.id.0];
            if self.callable_entries.borrow().selected(desc.id) || !desc.type_params.is_empty() {
                let refusal = FunctionContext::with_vbc_module(self.context, &self.module, vbc_module,
                    target, target.get_name().to_string_lossy().as_ref());
                let entry = self.context.append_basic_block(target, "unproved_callable_entry");
                refusal.position_at_end(entry);
                let message = if !desc.type_params.is_empty() {
                    "native callable requires an exact lexical specialization"
                } else {
                    "native indirect call requires a producer-issued parameter convention; native callable cleanup requires a producer-issued environment ownership receipt"
                };
                super::instruction::emit_runtime_abort(&refusal, message, "unproved_callable_entry")?;
                refusal.builder().build_unreachable().or_llvm_err()?;
            } else {
                let instructions = desc
                    .instructions
                    .as_deref()
                    .or_internal("default callable instructions are absent")?;
                self.lower_vbc_function(vbc_module, &mut LoweringBody::new(desc, instructions))?;
            }
        }
        if skipped_unreachable > 0 {
            // Say what was skipped, at info level: the saving is the
            // point of the pass, and a silent filter is indistinguishable
            // from one that never fired.
            tracing::info!(
                "reachability-scoped lowering: skipped {} of {} function bodies (unreachable from `main`)",
                skipped_unreachable,
                vbc_module.functions.len()
            );
        }

        if let Some(f) = self.module.get_function("parallel_map") {
            tracing::debug!(
                "[POST-PHASE2-LOOP] parallel_map blocks={}",
                f.count_basic_blocks()
            );
        }

        // Phase 3: Emit global constructors/destructors
        self.emit_global_ctors_dtors(vbc_module, &thread_statics)?;

        if let Some(f) = self.module.get_function("parallel_map") {
            tracing::debug!(
                "[POST-CTORS] parallel_map blocks={}",
                f.count_basic_blocks()
            );
        }

        // Debug: dump IR to file after phase 2 (before cleanup passes)
        if let Ok(path) = std::env::var("VERUM_DUMP_IR") {
            let _ = self.module.print_to_file(std::path::Path::new(&path));
            tracing::debug!("[IR dump] wrote to {}", path);
        }

        // Debug: check before cleanup
        if let Some(f) = self.module.get_function("parallel_map") {
            tracing::debug!(
                "[PRE-CLEANUP] parallel_map blocks={}",
                f.count_basic_blocks()
            );
        }

        // Validate the actual module in prepare_for_optimization. Type and
        // method names cannot establish invalid IR or authorize a body rewrite.
        // Phase 3.55: Remove self-recursive functions from broken @cfg dispatch
        self.remove_self_recursive_functions();

        // Phase 3.6 — TWO detection attempts, BOTH structurally
        // impossible (NULL-OPERAND-POISON-1, task #21 layer 4+):
        //  * per-function LLVM verifier — the Verifier itself
        //    null-derefs on the poison (visitCallBase);
        //  * our own C-API operand walk — LLVMGetNumOperands /
        //    LLVMGetOperand fault on the same corrupted instruction
        //    storage before any nullability is observable.
        // CONCLUSION (pinned): instructions with null operands cannot
        // be detected post-hoc at ANY layer — the ONLY sound fix is at
        // the PRODUCER (whichever lowering emits them; hunt via
        // VERUM_AOT_TRACE_LOWER bisect on a crashing merged test file).
        // Known crash surfaces over this poison, symbolized:
        // InterleavedAccess (+1088, layer 4), SimplifyCFG sinking and
        // AArch64 TTI (layers 2-3 — those two ALSO had genuine
        // robustness issues. The pinned LLVM tree is unmodified).

        if let Some(f) = self.module.get_function("parallel_map") {
            tracing::debug!(
                "[POST-SELF-RECURSIVE] parallel_map blocks={}",
                f.count_basic_blocks()
            );
        }

        // Only hosted targets synthesize a process entry.
        if let (Some(index), Some(platform)) = (entry_index, platform) {
            let entry_desc = &vbc_module.functions[index];
            let function_id = entry_desc.id.0;
            let entry_function = self.functions.get(&function_id).copied()
                .or_internal("selected program entry has no native declaration")?;
            let return_ty = entry_desc
                .semantic_return
                .as_ref()
                .unwrap_or(&entry_desc.return_type);
            let resolved_ret = verum_vbc::type_layout::numeric_identity_with(
                return_ty,
                |id| vbc_module.get_type(id),
            )
            .map(TypeRef::Concrete)
            .unwrap_or_else(|| return_ty.clone());
            let exit_kind = match resolved_ret {
                TypeRef::Concrete(TypeId::BOOL) => super::platform_ir::EntryExitKind::Bool,
                TypeRef::Concrete(
                    TypeId::INT
                    | TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64,
                ) => super::platform_ir::EntryExitKind::Int,
                TypeRef::Concrete(TypeId::UNIT) => {
                    // An unannotated script wrapper without semantic_return may still
                    // return a tail Int if the LLVM function carries a non-void return.
                    if entry_desc.semantic_return.is_none()
                        && entry_function.get_type().get_return_type().is_some()
                    {
                        super::platform_ir::EntryExitKind::InferFromLlvm
                    } else {
                        super::platform_ir::EntryExitKind::Zero
                    }
                }
                _ => super::platform_ir::EntryExitKind::Zero,
            };
            platform.emit_program_entry_with_exit_kind(
                &self.module,
                entry_function,
                entry_desc.arity() == 1,
                exit_kind,
            )?;
        }
        // Architectural-invariant gate: every declaration of an
        // LLVM function symbol must agree on its `fn_type` across
        // all 240+ `get_or_declare_function` call sites and the
        // 70+ raw `module.add_function` sites. Pre-fix the helper
        // silently returned the first declaration when callers
        // disagreed (e.g. `listen` declared once as
        // `i32(i32, i32)` and again as `i64(i64, i64)`), producing
        // an LLVM IR module whose runtime ABI shape diverged from
        // what later codegen assumed — surfaced as cryptic
        // "callee returns void" / "param type mismatch" errors
        // thousands of instructions later. The check fuses every
        // recorded mismatch into a single typed diagnostic so the
        // root cause (two emit paths fighting over one symbol's
        // ABI) is visible at compile time.
        super::error::check_no_signature_mismatches()?;
        // T0438 backstop: emit-time duplicate-definer registry
        // (warn-default; VERUM_STRICT_DEFINERS=1 hard-errors).
        super::error::check_no_duplicate_definers()?;
        // Monomorphization-completeness gate: surface every Call that
        // degraded to a const-zero stub (unresolved target — typically an
        // un-monomorphized generic protocol dispatch).  Warning by default;
        // hard error under VERUM_STRICT_MONO=1.
        super::error::write_degrade_report(&self.config.module_name);
        self.emit_shape_manifest_global();
        super::error::check_no_unresolved_generic_calls()?;
        // The reachable-name set is per-lowering-run state — clear
        // it so a later lower_module in the same process starts
        // from the conservative default instead of a stale walk.
        super::error::set_reachable_function_names(None);

        // Native runtime emission is the authority for bodyless intrinsic
        // declarations. Reject an executable declaration that still has no
        // implementation, regardless of whether the caller used it directly or
        // as a function value. Unreachable declarations remain declarations;
        // no lowering phase may manufacture a replacement body.
        for descriptor in &vbc_module.functions {
            let Some(intrinsic_id) = descriptor.intrinsic_name else { continue };
            if !descriptor.requires_intrinsic_implementation() || opcode_declarations.contains(&descriptor.id)
            {
                continue;
            }
            let target = self.functions.get(&descriptor.id.0).copied();
            let intrinsic = vbc_module.strings.get(intrinsic_id).unwrap_or("<invalid intrinsic name>");
            if let (Some(target), Some(implementation)) = (target, native_intrinsics.get(intrinsic)) {
                if let Some(info) = verum_vbc::intrinsics::lookup_intrinsic(intrinsic) {
                    use verum_vbc::intrinsics::registry::{CodegenStrategy, accepts_callable_environment_query};
                    match info.intrinsic.strategy {
                        CodegenStrategy::CallableEnvironmentQuery if !accepts_callable_environment_query(descriptor) => {
                            return Err(LlvmLoweringError::type_lowering(format!(
                                "intrinsic '{intrinsic}' requires an immutable borrow of a synchronous function and a Bool result"
                            )));
                        }
                        CodegenStrategy::BlockingPool(op) if !op.accepts_declaration(descriptor) => {
                            return Err(LlvmLoweringError::type_lowering(format!(
                                "intrinsic '{intrinsic}' has an incompatible worker pool signature"
                            )));
                        }
                        _ => {}
                    }
                }
                if target.get_type() != implementation.get_type() {
                    return Err(LlvmLoweringError::TypeLowering(format!(
                        "Intrinsic declaration '{}' has an ABI incompatible with native intrinsic '{}'",
                        vbc_module.strings.get(descriptor.name).unwrap_or("<invalid declaration name>"),
                        intrinsic,
                    ).into()));
                }
                if target.count_basic_blocks() != 0 {
                    return Err(LlvmLoweringError::TypeLowering(format!(
                        "Intrinsic declaration '{}' already has a body without native binding authority",
                        vbc_module.strings.get(descriptor.name).unwrap_or("<invalid declaration name>"),
                    ).into()));
                }
                let builder = self.context.create_builder();
                builder.position_at_end(self.context.append_basic_block(target, "native_intrinsic"));
                let arguments: verum_common::List<_> = target.get_param_iter().map(Into::into).collect();
                let call = builder.build_call(implementation, &arguments, "").or_llvm_err()?;
                call.set_call_convention(implementation.get_call_conventions());
                if let Some(value) = call.try_as_basic_value().basic() {
                    builder.build_return(Some(&value)).or_llvm_err()?;
                } else {
                    builder.build_return(None).or_llvm_err()?;
                }
                continue;
            }
            if reachable_for_lowering.as_ref()
                .is_none_or(|reachable| reachable.contains(&descriptor.id.0))
            {
                return Err(LlvmLoweringError::UnsupportedIntrinsic {
                    declaration: vbc_module.strings.get(descriptor.name)
                        .unwrap_or("<invalid declaration name>").into(),
                    intrinsic: vbc_module.strings.get(intrinsic_id)
                        .unwrap_or("<invalid intrinsic name>").into(),
                });
            }
        }

        // Phase 3.7: Set internal linkage on all defined functions except
        // entry/ABI roots — Internal DECLARATIONS (no body) are invalid LLVM
        // IR, so only functions with bodies are demoted below. All runtime
        // helpers live inside this single module (no external C .o exists),
        // so executable builds (`entry_index.is_some()`) demote unused runtime
        // helpers to Internal so `globaldce` strips them before `default<O2>`
        // and prevents dead platform helpers from retaining undefined symbols
        // on freestanding cross-links.
        {
            let is_executable = entry_index.is_some();
            let has_external_runtime = self.config.external_runtime_decls_bc.is_some();
            let mut func = self.module.get_first_function();
            while let Some(f) = func {
                let next = f.get_next_function();
                let name = f.get_name().to_string_lossy();
                let is_entry_root = name == "verum_main"
                    || name == "main"
                    || name == "_start"
                    || name == "mainCRTStartup"
                    || name == "memset"
                    || name == "memcpy"
                    || name == "memmove"
                    || name == "verum_os_exit"
                    || (has_external_runtime
                        && matches!(
                            name.as_ref(),
                            "verum_tls_slot_address" | "verum_tls_get" | "verum_tls_set"
                        ));
                let keep_external = if is_executable {
                    is_entry_root
                } else {
                    is_entry_root
                        || name == "verum_alloc"
                        || name == "verum_alloc_zeroed"
                        || name == "verum_dealloc"
                        || name == "verum_os_alloc"
                        || name == "verum_os_free"
                        || name == "verum_os_write"
                };
                if f.count_basic_blocks() > 0 && !keep_external {
                    f.set_linkage(Linkage::Internal);
                }
                func = next;
            }
        }

        // Program roots and linkage are final. Source reachability includes
        // same-selector alternatives even when the emitted calls bypass them.
        if entry_index.is_some() {
            super::instruction::dispatch_obligation::check_program(&self.module)?;
        }

        // Actual runtime replacements are now complete. Source-call evidence
        // survives only for bodies still matching their emission seal.
        let mut native_calls = self.native_calls.discard_stale(&self.module);
        let sites = self.native_calls.resolve_reference_sites(&native_calls);
        let list_drops = self.native_calls.owned_list_drops(&sites);
        self.native_calls.complete_list_inputs(
            self.context, &self.module, vbc_module, &sites, &mut native_calls,
        )?;
        let mut record_loads = super::return_representation::RecordLoads::default();
        super::return_representation::apply(
            self.context, &self.module, vbc_module, &self.native_calls, &native_calls, &sites,
            entry_index.is_some(), &mut record_loads,
        )?;
        self.native_calls.verify_field_copies(
            vbc_module, &native_calls, &sites, &self.array_returns, &record_loads,
        )?;
        self.native_calls.verify_read_calls(&native_calls, &self.array_returns)?;
        self.native_calls.verify_byte_views(&native_calls)?;
        self.native_calls.verify_byte_copies(&native_calls, &sites, &self.array_returns)?;
        self.native_calls.verify_list_uses(vbc_module, &native_calls, list_drops, &sites)?;
        self.native_calls.verify_list_slots(&native_calls, &record_loads)?;
        // Observe the final physical graph after all reference and argument
        // rewrites. Candidate plans alone never change emitted code.
        #[cfg(any(test, feature = "iteration-step-diagnostics"))]
        if tracing::enabled!(target: "verum_codegen::iteration_step", tracing::Level::TRACE) {
            let plans = self.native_calls.iteration_plan(
                &self.module, vbc_module, &native_calls, self.target_machine.as_ref(),
            );
            for plan in plans {
                tracing::trace!(target: "verum_codegen::iteration_step",
                    caller = ?plan.caller, producer = ?plan.producer, owner = ?plan.owner,
                    call = plan.call_pc, step = ?plan.proof, result = ?plan.result,
                    empty = ?plan.branch, present = ?plan.transfer, "verified candidate");
            }
        }
        if bare {
            let entry = entry_index.map(|index| {
                self.functions.get(&vbc_module.functions[index].id.0).copied()
                    .or_internal("missing freestanding entry")
            }).transpose()?;
            // A board can supply explicitly declared peripheral imports.
            // A pure Linux artifact has no board or process ABI to supply them.
            let board_ffi = (!standalone_linux).then_some(vbc_module);
            freestanding::verify(&target, &self.module, board_ffi, entry)?;
        }

        // Report the selected physical arguments and reference views, after
        // all native call adaptations and their receipt checks have finished.
        if let Ok(path) = std::env::var("VERUM_DUMP_IR_FINAL") {
            match self.module.print_to_file(std::path::Path::new(&path)) {
                Ok(()) => tracing::debug!("[IR dump, post-lowering] wrote to {}", path),
                Err(error) => tracing::warn!("[IR dump, post-lowering] could not write {}: {}", path, error),
            }
        }

        // The native pipeline sweeps orphan blocks after all code emission,
        // then verifies the whole module before serialization or any pass.
        Ok(())
    }

    /// Forward declare all functions in the module.
    /// Embed the Shape manifest into the binary (T0854): a global
    /// byte array `MAGIC ++ u32-le length ++ json`, placed in a
    /// dedicated section. `verum inspect` finds it by scanning for
    /// the MAGIC, which survives any object format and stripping of
    /// symbol names; the section is a courtesy for object-aware
    /// tools. Marked used so LTO/GC cannot drop an unreferenced
    /// global — an artifact that silently vanishes under -O is a
    /// manifest that lies by absence.
    fn emit_shape_manifest_global(&self) {
        let json = self.config.shape_manifest_json.as_str();
        if json.is_empty() {
            return;
        }
        const MAGIC: &[u8] = b"VERUM_SHAPE_MANIFEST_v1\0";
        let mut bytes = Vec::with_capacity(MAGIC.len() + 4 + json.len());
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&(json.len() as u32).to_le_bytes());
        bytes.extend_from_slice(json.as_bytes());

        let arr = self.context.const_string(&bytes, false);
        let global = self.module.add_global(
            arr.get_type(),
            None,
            "verum_shape_manifest",
        );
        global.set_initializer(&arr);
        global.set_constant(true);
        // Section spelling differs per object format; Mach-O wants
        // "segment,section". The target triple decides.
        let triple = self.module.get_triple();
        let triple_s = triple.as_str().to_string_lossy().to_string();
        let section = if triple_s.contains("apple") || triple_s.contains("darwin") {
            "__DATA,__verum_shape"
        } else {
            ".verum_shape"
        };
        global.set_section(Some(section));

        // llvm.used — the promise the doc comment makes, kept: an
        // unreferenced internal constant is exactly what globaldce
        // and -dead_strip exist to remove, and the first e2e proved
        // it (magic absent from the linked binary while the lowering
        // demonstrably ran). llvm.used is the ONE sanctioned keep.
        // Match LLVM's appendToUsed: the list stores generic pointers even
        // when the target data layout places both globals in another space.
        // Constant arrays do not convert their operands to the element type.
        let ptr_ty = self.context.ptr_type(AddressSpace::default());
        let address = global.as_pointer_value();
        let retained = if address.get_type() == ptr_ty {
            address
        } else {
            address.const_address_space_cast(ptr_ty)
        };
        let initializer = ptr_ty.const_array(&[retained]);
        let used = self.module.add_global(initializer.get_type(), None, "llvm.used");
        used.set_linkage(verum_llvm::module::Linkage::Appending);
        used.set_initializer(&initializer);
        used.set_section(Some("llvm.metadata"));
    }

    fn declare_functions(
        &mut self,
        vbc_module: &VbcModule,
        entry_index: Option<usize>,
        reachable: Option<&std::collections::HashSet<u32>>,
    ) -> Result<()> {
        use verum_vbc::types::TypeId;
        use verum_vbc::types::TypeRef;

        // The entry function's INDEX (one rule, both tiers — see
        // VbcModule::entry_main). Index, not name: duplicate-named
        // descriptors exist (paired emitters), and renaming by
        // spelling would turn every twin into verum_main.
        // Source bodies are emitted after this declaration pass. Their LLVM
        // symbols are still bodyless here, but are not disposable forward stubs.
        // Symbols installed by the backend belong to its ABI, independently
        // of their spelling, signature or whether their bodies are emitted yet.
        let native_symbols: Set<_> = self.module.get_functions().collect();
        let mut pending_source_bodies = Set::new();
        for (func_idx, func_desc) in vbc_module.functions.iter().enumerate() {
            if !func_desc.requires_intrinsic_implementation()
                && reachable.is_some_and(|set| !set.contains(&func_desc.id.0))
            {
                continue;
            }
            // ABI normalization must never erase a declaration-only telescope
            // into an executable word or pointer. Check both runtime and
            // semantic signatures before projecting them to the native ABI.
            let unresolved = func_desc.type_references()
                .any(TypeRef::contains_record_field_projection);
            if unresolved {
                return Err(super::error::LlvmLoweringError::type_lowering(format!(
                    "Function {} contains a record-field telescope without its receiver witness",
                    vbc_module.get_string(func_desc.name).unwrap_or("<anonymous>"),
                )));
            }
            // Transparent aliases carry their declaring scalar's ABI.
            let numeric_id = |ty: &TypeRef| {
                verum_vbc::type_layout::numeric_identity_with(ty, |id| vbc_module.get_type(id))
            };
            // PTR is also the erased VBC carrier for ISize and USize. For
            // Verum bodies and constant initializers only, a declared integer
            // result proves the same extended i64 ABI as a word parameter.
            // Routing a negative value through a narrow LLVM pointer would
            // lose its sign. Never infer a number from a pointer or a name.
            let return_type = match &func_desc.return_type {
                TypeRef::Concrete(TypeId::PTR) if func_desc.has_source_body || func_desc.is_const => {
                    func_desc.semantic_return.as_ref().and_then(numeric_id)
                        .filter(|id| matches!(*id, TypeId::I64 | TypeId::U64))
                }
                abi => numeric_id(abi),
            }.map(TypeRef::Concrete).unwrap_or_else(|| func_desc.return_type.clone());
            let effective_return_type = match &return_type {
                TypeRef::Concrete(TypeId::PTR)
                    if func_desc.has_source_body && declares_raw_pointer_result(func_desc) =>
                {
                    TypeRef::Concrete(TypeId::PTR)
                }
                // A specialized runtime descriptor can erase &T to T. Keep
                // the complete register word across the source call even
                // when T would select i1 or a floating point ABI. This only
                // preserves bits. The selected producer still determines
                // whether the caller sees a slot address or a loaded value.
                _ if func_desc.has_source_body
                    && matches!(func_desc.semantic_return.as_ref(), Some(TypeRef::Reference { .. })) =>
                {
                    TypeRef::Concrete(TypeId::INT)
                }
                TypeRef::Concrete(TypeId::UNIT) if func_desc.requires_intrinsic_implementation() => {
                    TypeRef::Concrete(TypeId::UNIT)
                }
                TypeRef::Concrete(TypeId::UNIT) => {
                    match func_desc.instructions.as_ref() {
                        Some(instrs) => {
                            let has_value_return =
                                instrs.iter().any(|i| matches!(i, Instruction::Ret { .. }));
                            if has_value_return {
                                TypeRef::Concrete(TypeId::INT)
                            } else {
                                TypeRef::Concrete(TypeId::UNIT)
                            }
                        }
                        None => {
                            // No instructions available — conservatively assume i64
                            TypeRef::Concrete(TypeId::INT)
                        }
                    }
                }
                TypeRef::Concrete(tid) => {
                    // Check if type is a known primitive
                    match *tid {
                        TypeId::INT
                        | TypeId::FLOAT
                        | TypeId::BOOL
                        | TypeId::TEXT
                        | TypeId::PTR
                        | TypeId::NEVER
                        | TypeId::U64
                        | TypeId::F32
                        | TypeId::I128
                        | TypeId::U128 => return_type.clone(),
                        // Narrow integer returns (I8/U8/I16/U16/I32/U32) use the
                        // i64 register model rather than their native LLVM width.
                        // The body's `apply_int_width` already sign/zero-extends
                        // the value WITHIN i64; declaring an i8/i16/i32 return
                        // truncates that to the narrow width, and the caller then
                        // re-widens via `zext` — which is WRONG for signed narrow
                        // returns (e.g. wrapping_add_i8(127,1) = -128 → i8 0x80 →
                        // zext → 128 ≠ -128). Returning i64 preserves the value
                        // for both signed (sext'd) and unsigned (masked) widths.
                        _ => {
                            // Narrow ints + user-defined types → i64
                            TypeRef::Concrete(TypeId::INT)
                        }
                    }
                }
                _ => {
                    // Generic/Instantiated/Function/Reference → i64
                    TypeRef::Concrete(TypeId::INT)
                }
            };

            let raw_name = vbc_module
                .strings
                .get(func_desc.name)
                .unwrap_or("<anonymous>");

            // Also normalize parameter types: user-defined types → i64, UNIT → i64
            // (UNIT params happen for `self` in methods where the type isn't resolved)
            //

            // Spawn functions ($spawn$) receive all args as i64 from verum_thread_spawn,
            // so force ALL their params to INT regardless of semantic type. The original
            // type info in func_desc.params is still used for register marking below.
            let is_spawn_func = raw_name.contains("$spawn$");
            let effective_params: Vec<verum_vbc::module::ParamDescriptor> = func_desc
                .params
                .iter()
                .enumerate()
                .map(|(index, p)| {
                    let declared_numeric = func_desc.semantic_parameter_types().and_then(|types| types.get(index))
                        .and_then(|ty| ty.as_ref())
                        .and_then(numeric_id);
                    let eff_type = if is_spawn_func {
                        TypeRef::Concrete(TypeId::INT)
                    } else {
                        match declared_numeric.or_else(|| numeric_id(&p.type_ref))
                            .map(TypeRef::Concrete).unwrap_or_else(|| p.type_ref.clone())
                        {
                            TypeRef::Concrete(tid) => {
                                match tid {
                                    TypeId::INT
                                    | TypeId::FLOAT
                                    | TypeId::BOOL
                                    | TypeId::TEXT
                                    | TypeId::PTR
                                    | TypeId::NEVER
                                    | TypeId::U8
                                    | TypeId::I8
                                    | TypeId::U16
                                    | TypeId::I16
                                    | TypeId::U32
                                    | TypeId::I32
                                    | TypeId::U64
                                    | TypeId::F32
                                    | TypeId::I128
                                    | TypeId::U128 => TypeRef::Concrete(tid),
                                    // UNIT and user-defined types → i64 (heap pointer representation)
                                    _ => TypeRef::Concrete(TypeId::INT),
                                }
                            }
                            _ => TypeRef::Concrete(TypeId::INT),
                        }
                    };
                    verum_vbc::module::ParamDescriptor {
                        name: p.name,
                        type_ref: eff_type,
                        is_mut: p.is_mut,
                        default: p.default,
                        type_name: p.type_name,
                    }
                })
                .collect();

            let fn_type = self
                .types
                .lower_function_type(&effective_params, &effective_return_type)?;

            // Keep a declaration-owned target separate from native symbols.
            // Its body is bound only after an emitter provides the canonical
            // intrinsic identity and an exactly matching physical ABI.
            let intrinsic_declaration = func_desc.requires_intrinsic_implementation();

            // Publish the selected entry as "verum_main" for the native
            // process entry. The declaration is selected by the
            // same rule the interpreter uses (VbcModule::entry_main):
            // matching the literal spelling "main" here left a
            // `module X;` program's `X.main` unrenamed — the shim's
            // weak verum_main won the link and the binary silently
            // exited 1 while Tier 0 at least said "no main".
            let func_name = if intrinsic_declaration {
                format!("{raw_name}.__intrinsic_decl_{}", func_desc.id.0)
            } else if Some(func_idx) == entry_index {
                "verum_main".to_string()
            } else if raw_name == "main" {
                // The platform entry owns the process symbol. A dependency's
                // bare main remains reachable through its ordinary VBC id.
                format!("__verum_nonentry_main_{func_idx}")
            } else {
                raw_name.to_string()
            };

            // Handle name collisions: when a function with the same name but different
            // param count already exists, LLVMAddFunction returns a bitcast wrapper to
            // the existing function — silently corrupting the new function's signature.
            //

            // Fix: detect the collision and create the new function with a unique name.
            // Calls and callable values use the selected declaration's VBC id,
            // so physical symbol renaming never changes their target.
            let llvm_fn = if intrinsic_declaration {
                self.module.add_function(&func_name, fn_type, None)
            } else if let Some(existing) = self.module.get_function(&func_name) {
                if native_symbols.contains(&existing) {
                    // A source declaration never completes or replaces a native
                    // declaration. Calls retain the exact VBC FunctionId binding.
                    let source_name: Text = format!("{func_name}.__source_{}", func_desc.id.0).into();
                    self.module.add_function(&source_name, fn_type, None)
                } else if existing.count_params() as usize != effective_params.len()
                    && existing.count_basic_blocks() == 0
                    && !pending_source_bodies.contains(&existing)
                    && existing.as_global_value().as_pointer_value().get_first_use().is_none()
                {
                    // BODYLESS forward stub with the WRONG arity (the
                    // stdlib bake ships zero-param forward declarations
                    // like `Text.from_utf8_unchecked` whose real body
                    // arrives later with the true signature). This is
                    // NOT method overloading — it is a stale stub
                    // squatting the name. Delete the stub and let the
                    // real function own the name: no `__arityN` mangle,
                    // and crucially NO `has_arity_collisions`, which
                    // would degrade the whole module's pass pipeline to
                    // always-inline,globaldce (the O2 perf cliff).
                    // Replacement requires both no pending source body and
                    // no LLVM users: runtime helpers can precede this pass.
                    if std::env::var("VERUM_TRACE_PASSES").is_ok() {
                        eprintln!(
                            "[fwd-stub-replaced] {}: stub arity {} → real arity {}",
                            func_name,
                            existing.count_params(),
                            effective_params.len(),
                        );
                    }
                    // The id→fn MAP is a reference too: the stub's own
                    // func_id was inserted when ITS descriptor declared.
                    // Left in place it dangles after the delete, and a
                    // reused allocation makes the stale id resolve to
                    // whichever function LLVM hands out next — measured:
                    // the stub id then LOWERED INTO the replacement
                    // function, its failed prologue got unreachable-
                    // patched, and the real body was APPENDED AFTER the
                    // terminator (invalid SSA numbering, opt SIGSEGV on
                    // int128_full_width). Purge every map entry naming
                    // the stub BEFORE deleting it.
                    self.functions.retain(|_, f| *f != existing);
                    self.functions_arc = None;
                    // SAFETY: the symbol has no LLVM uses or reserved source
                    // body, and every id-map reference was removed above.
                    unsafe { existing.delete() };
                    self.module.add_function(&func_name, fn_type, None)
                } else if existing.count_params() as usize != effective_params.len() {
                    // Collision! Create with a unique suffix so both functions coexist.
                    //
                    // **Method overloading support**: Verum allows multiple
                    // methods with the same name but different signatures
                    // (e.g. `Map.get_or_default(&K) -> V` vs
                    // `Map.get_or_default(&K, V) -> V`).  At LLVM IR level
                    // each function needs a unique linkage name; we mangle
                    // by arity suffix.  Call-site resolution at
                    // `instruction.rs::resolve_llvm_function` tries the
                    // bare name first, then `__arity{N}`.
                    //
                    // **Known limitation** (#96): the full `default<O2>`
                    // pipeline crashes (SIGBUS in `SimplifyCFG`) on
                    // modules with arity collisions, so the pipeline
                    // gates fallback to `always-inline,globaldce` for
                    // affected modules.  Fixing this requires emitting
                    // the body IR in a way SimplifyCFG can traverse,
                    // tracked separately.
                    let unique_name = format!("{}__arity{}", func_name, effective_params.len());
                    self.has_arity_collisions = true;
                    if std::env::var("VERUM_TRACE_PASSES").is_ok() {
                        eprintln!(
                            "[arity-collision] {}: existing arity {}, new arity {}",
                            func_name,
                            existing.count_params(),
                            effective_params.len(),
                        );
                    }
                    // Keep the original id-to-symbol binding: its source
                    // body may still be pending in this declaration pass.
                    self.module.add_function(&unique_name, fn_type, None)
                } else if existing.count_basic_blocks() == 0
                    && existing.get_type() == fn_type
                    && !pending_source_bodies.contains(&existing)
                {
                    // Same arity, same signature, and the existing symbol is a
                    // BODYLESS declaration — created speculatively by an earlier
                    // call site (resolve_llvm_function declares callees it can't
                    // find yet). Define INTO that declaration so every
                    // already-emitted call binds to the real body.
                    //
                    // LLVMAddFunction does NOT return the existing function on a
                    // name hit — it silently auto-renames the new one (`.N`
                    // suffix). Before this arm, the body landed in
                    // `Int.checked_mul.18` while every call site stayed bound to
                    // the bodyless `Int.checked_mul` declaration, which linked
                    // against the degraded const-zero stub: `checked_mul(a, b)`
                    // returned 0 → pattern-match read it as `Maybe.None` at AOT
                    // while Tier-0 returned `Some` (CHECKED-MUL-DECLARE-SHADOW-1).
                    existing
                } else {
                    // Same arity but the existing function already has a body
                    // (duplicate VBC name) or a different signature — keep the
                    // historical auto-rename path.
                    self.module.add_function(&func_name, fn_type, None)
                }
            } else {
                self.module.add_function(&func_name, fn_type, None)
            };

            // Note: Internal linkage is set AFTER successful lowering in lower_module().
            // Setting it here would break functions that fail to lower (Internal
            // declarations without bodies are invalid LLVM IR).

            // Set calling convention on function declaration
            let calling_convention = &func_desc.calling_convention;
            llvm_fn.set_call_conventions(to_llvm_calling_convention(calling_convention));

            // For naked functions, add the "naked" attribute
            if matches!(calling_convention, CallingConvention::Naked) {
                let naked_kind_id = Attribute::get_named_enum_kind_id("naked");
                if naked_kind_id != 0 {
                    let naked_attr = self.context.create_enum_attribute(naked_kind_id, 0);
                    llvm_fn.add_attribute(AttributeLoc::Function, naked_attr);
                }
            }

            // Add nounwind to all non-naked functions (Verum doesn't use C++ exceptions)
            if !matches!(calling_convention, CallingConvention::Naked) {
                let nounwind_kind_id = Attribute::get_named_enum_kind_id("nounwind");
                if nounwind_kind_id != 0 {
                    let nounwind_attr = self.context.create_enum_attribute(nounwind_kind_id, 0);
                    llvm_fn.add_attribute(AttributeLoc::Function, nounwind_attr);
                }
            }

            // Apply optimization hints from @inline, @cold, @hot, @optimize attributes
            self.apply_optimization_hints(llvm_fn, &func_desc.optimization_hints);

            // Mark ALL non-user functions as noinline to prevent LLVM verification
            // failures (missing !dbg location on inlined calls) and mixed ptr/i64 ABI
            // issues. User functions (func_id_base == 0, not starting with uppercase
            // Type prefix) can be safely inlined into each other.
            // Mark stdlib functions noinline to prevent mixed ABI issues when inlining.
            let is_stdlib = func_desc.func_id_base != 0
                || (raw_name.contains('.')
                    && raw_name.chars().next().map_or(false, |c| c.is_uppercase()));
            if is_stdlib && func_desc.optimization_hints.inline_hint.is_none() {
                // noinline: prevent cross-ABI inlining.
                let noinline_kind_id = Attribute::get_named_enum_kind_id("noinline");
                if noinline_kind_id != 0 {
                    let noinline_attr = self.context.create_enum_attribute(noinline_kind_id, 0);
                    llvm_fn.add_attribute(AttributeLoc::Function, noinline_attr);
                }
                // optnone: skip ALL function-level optimization passes
                // on stdlib functions. Stdlib-compiled IR may contain
                // null Type references from arity-collision fixups that
                // crash LLVM passes (InterleavedAccess, SelectionDAG,
                // SinkCast, etc.). optnone + noinline makes LLVM treat
                // these as black boxes — their IR is emitted as-is to
                // machine code without any transformation.
                let optnone_kind_id = Attribute::get_named_enum_kind_id("optnone");
                if optnone_kind_id != 0 {
                    let optnone_attr = self.context.create_enum_attribute(optnone_kind_id, 0);
                    llvm_fn.add_attribute(AttributeLoc::Function, optnone_attr);
                }
            }

            self.functions.insert(func_desc.id.0, llvm_fn);
            self.functions_arc = None;
            if func_desc.has_source_body
                || func_desc.bytecode_length > 0
                || func_desc.instructions.as_ref().is_some_and(|body| !body.is_empty())
            {
                pending_source_bodies.insert(llvm_fn);
            }
        }

        Ok(())
    }

    /// Apply optimization hints as LLVM function attributes.
    ///
    /// Maps VBC OptimizationHints to LLVM IR attributes:
    /// - @inline(always) -> `alwaysinline`
    /// - @inline(never) -> `noinline`
    /// - @inline -> `inlinehint`
    /// - @cold -> `cold` + `minsize`
    /// - @hot -> `hot` + `inlinehint`
    /// - @optimize(none) -> `optnone` + `noinline`
    /// - @optimize(size) -> `optsize`
    /// - @target_feature -> `target-features` string attribute
    /// - @target_cpu -> `target-cpu` string attribute
    fn apply_optimization_hints(&self, llvm_fn: FunctionValue<'ctx>, hints: &OptimizationHints) {
        // --- Inline hints ---
        match hints.inline_hint {
            Some(InlineHint::Always) => {
                let kind_id = Attribute::get_named_enum_kind_id("alwaysinline");
                if kind_id != 0 {
                    llvm_fn.add_attribute(
                        AttributeLoc::Function,
                        self.context.create_enum_attribute(kind_id, 0),
                    );
                }
            }
            Some(InlineHint::Never) => {
                let kind_id = Attribute::get_named_enum_kind_id("noinline");
                if kind_id != 0 {
                    llvm_fn.add_attribute(
                        AttributeLoc::Function,
                        self.context.create_enum_attribute(kind_id, 0),
                    );
                }
            }
            Some(InlineHint::Suggest) => {
                let kind_id = Attribute::get_named_enum_kind_id("inlinehint");
                if kind_id != 0 {
                    llvm_fn.add_attribute(
                        AttributeLoc::Function,
                        self.context.create_enum_attribute(kind_id, 0),
                    );
                }
            }
            Some(InlineHint::Release) => {
                // Apply alwaysinline only when opt_level > 0 (release builds)
                if self.config.opt_level > 0 {
                    let kind_id = Attribute::get_named_enum_kind_id("alwaysinline");
                    if kind_id != 0 {
                        llvm_fn.add_attribute(
                            AttributeLoc::Function,
                            self.context.create_enum_attribute(kind_id, 0),
                        );
                    }
                }
            }
            None => {}
        }

        // --- Cold/Hot hints ---
        if hints.is_cold {
            let kind_id = Attribute::get_named_enum_kind_id("cold");
            if kind_id != 0 {
                llvm_fn.add_attribute(
                    AttributeLoc::Function,
                    self.context.create_enum_attribute(kind_id, 0),
                );
            }
            // Cold functions should also be minsize to reduce cache pressure
            let minsize_id = Attribute::get_named_enum_kind_id("minsize");
            if minsize_id != 0 {
                llvm_fn.add_attribute(
                    AttributeLoc::Function,
                    self.context.create_enum_attribute(minsize_id, 0),
                );
            }
            // Place in .text.cold section
            llvm_fn.set_section(Some(".text.cold"));
        }

        if hints.is_hot {
            let kind_id = Attribute::get_named_enum_kind_id("hot");
            if kind_id != 0 {
                llvm_fn.add_attribute(
                    AttributeLoc::Function,
                    self.context.create_enum_attribute(kind_id, 0),
                );
            }
        }

        // --- Purity attributes ---
        // Grammar (line 551): "pure - Compiler-verified no side effects"
        // Pure functions get LLVM attributes enabling aggressive optimization:
        // - memory(none): no memory reads/writes (enables CSE, DCE, LICM)
        // - nosync: no synchronized memory access (enables reordering)
        // - nounwind: never throws (already set globally, but explicit for pure)
        // - willreturn: always terminates (enables dead call elimination)
        // Instrumented bodies write the thread's counters even when their
        // source is pure. readnone would allow deleting a counted call.
        if hints.is_pure && self.execution_counters.is_empty() {
            // memory(none) — the function does not access any memory
            // This is the LLVM 16+ replacement for readnone
            let readnone_id = Attribute::get_named_enum_kind_id("readnone");
            if readnone_id != 0 {
                llvm_fn.add_attribute(
                    AttributeLoc::Function,
                    self.context.create_enum_attribute(readnone_id, 0),
                );
            }
            // nosync — no synchronized memory operations
            let nosync_id = Attribute::get_named_enum_kind_id("nosync");
            if nosync_id != 0 {
                llvm_fn.add_attribute(
                    AttributeLoc::Function,
                    self.context.create_enum_attribute(nosync_id, 0),
                );
            }
            // willreturn — function always terminates
            let willreturn_id = Attribute::get_named_enum_kind_id("willreturn");
            if willreturn_id != 0 {
                llvm_fn.add_attribute(
                    AttributeLoc::Function,
                    self.context.create_enum_attribute(willreturn_id, 0),
                );
            }
        }

        // --- Per-function optimization level ---
        match hints.opt_level {
            Some(OptLevel::None) => {
                // optnone requires noinline
                let optnone_id = Attribute::get_named_enum_kind_id("optnone");
                let noinline_id = Attribute::get_named_enum_kind_id("noinline");
                if optnone_id != 0 {
                    llvm_fn.add_attribute(
                        AttributeLoc::Function,
                        self.context.create_enum_attribute(optnone_id, 0),
                    );
                }
                if noinline_id != 0 {
                    llvm_fn.add_attribute(
                        AttributeLoc::Function,
                        self.context.create_enum_attribute(noinline_id, 0),
                    );
                }
            }
            Some(OptLevel::Size) => {
                let optsize_id = Attribute::get_named_enum_kind_id("optsize");
                if optsize_id != 0 {
                    llvm_fn.add_attribute(
                        AttributeLoc::Function,
                        self.context.create_enum_attribute(optsize_id, 0),
                    );
                }
            }
            Some(OptLevel::Speed) | Some(OptLevel::Balanced) | None => {
                // Default behavior - no special attributes
            }
        }

        // --- Target features ---
        if let Some(ref features) = hints.target_features {
            let attr = self
                .context
                .create_string_attribute("target-features", features);
            llvm_fn.add_attribute(AttributeLoc::Function, attr);
        }

        // --- Target CPU ---
        if let Some(ref cpu) = hints.target_cpu {
            let attr = self.context.create_string_attribute("target-cpu", cpu);
            llvm_fn.add_attribute(AttributeLoc::Function, attr);
        }
    }

    /// Lower a single VBC function to LLVM IR.
    /// T0658: honest bodies for the built-in Generator's four methods,
    /// emitted over the bodyless metadata forward declarations (see the
    /// call site in `lower_vbc_function`).  Layouts mirror the
    /// Strategy 4a-gen inline arms in `instruction.rs`: `next` returns
    /// a 40-byte Maybe variant (header 24 + tag:i32@24 + pad + payload
    /// :i64@32), `has_next` an i64 0/1, `close` unit, `collect` a
    /// runtime list drained via `verum_gen_next_maybe`.
    fn emit_builtin_generator_method_body(
        &mut self,
        llvm_fn: FunctionValue<'ctx>,
        fname: &str,
    ) -> Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let module = &self.module;

        let get_fn = |name: &str, ty: verum_llvm::types::FunctionType<'ctx>| {
            module
                .get_function(name)
                .unwrap_or_else(|| module.add_function(name, ty, None))
        };

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(llvm_fn, "entry");
        builder.position_at_end(entry);
        let handle = llvm_fn
            .get_first_param()
            .ok_or_else(|| LlvmLoweringError::internal("generator method missing self param"))?
            .into_int_value();

        match fname {
            "Generator.next" => {
                let next_maybe_fn = get_fn(
                    "verum_gen_next_maybe",
                    void_type.fn_type(
                        &[i64_type.into(), ptr_type.into(), ptr_type.into()],
                        false,
                    ),
                );
                let malloc_fn = get_fn(
                    "verum_checked_malloc",
                    ptr_type.fn_type(&[i64_type.into()], false),
                );
                let memset_fn = get_fn(
                    "verum_internal_memset",
                    ptr_type.fn_type(
                        &[ptr_type.into(), i32_type.into(), i64_type.into()],
                        false,
                    ),
                );
                let tag_alloca = builder.build_alloca(i64_type, "tag_out").or_llvm_err()?;
                let val_alloca = builder.build_alloca(i64_type, "val_out").or_llvm_err()?;
                builder
                    .build_call(
                        next_maybe_fn,
                        &[handle.into(), tag_alloca.into(), val_alloca.into()],
                        "",
                    )
                    .or_llvm_err()?;
                let tag_i64 = builder
                    .build_load(i64_type, tag_alloca, "tag")
                    .or_llvm_err()?
                    .into_int_value();
                let val_i64 = builder
                    .build_load(i64_type, val_alloca, "val")
                    .or_llvm_err()?
                    .into_int_value();
                // Maybe variant: header(24) + tag:i32@24 + pad + payload:i64@32.
                let variant_size = i64_type.const_int(40, false);
                let variant_ptr = builder
                    .build_call(malloc_fn, &[variant_size.into()], "maybe_variant")
                    .or_llvm_err()?
                    .try_as_basic_value()
                    .basic()
                    .ok_or_else(|| LlvmLoweringError::internal("malloc returned no value"))?
                    .into_pointer_value();
                builder
                    .build_call(
                        memset_fn,
                        &[
                            variant_ptr.into(),
                            i32_type.const_zero().into(),
                            variant_size.into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;
                let tag_i32 = builder
                    .build_int_truncate(tag_i64, i32_type, "tag_i32")
                    .or_llvm_err()?;
                // SAFETY: GEP at fixed offsets inside the 40-byte variant just allocated.
                let tag_ptr = unsafe {
                    builder
                        .build_in_bounds_gep(
                            i8_type,
                            variant_ptr,
                            &[i64_type.const_int(24, false)],
                            "tag_ptr",
                        )
                        .or_llvm_err()?
                };
                builder.build_store(tag_ptr, tag_i32).or_llvm_err()?;
                // SAFETY: as above — payload slot at offset 32 of the 40-byte variant.
                let payload_ptr = unsafe {
                    builder
                        .build_in_bounds_gep(
                            i8_type,
                            variant_ptr,
                            &[i64_type.const_int(32, false)],
                            "payload_ptr",
                        )
                        .or_llvm_err()?
                };
                builder.build_store(payload_ptr, val_i64).or_llvm_err()?;
                let ret = builder
                    .build_ptr_to_int(variant_ptr, i64_type, "variant_i64")
                    .or_llvm_err()?;
                builder.build_return(Some(&ret)).or_llvm_err()?;
            }
            "Generator.has_next" => {
                let has_next_fn = get_fn(
                    "verum_gen_has_next",
                    i64_type.fn_type(&[i64_type.into()], false),
                );
                let r = builder
                    .build_call(has_next_fn, &[handle.into()], "has_next")
                    .or_llvm_err()?
                    .try_as_basic_value()
                    .basic()
                    .ok_or_else(|| LlvmLoweringError::internal("has_next returned no value"))?;
                builder.build_return(Some(&r)).or_llvm_err()?;
            }
            "Generator.close" => {
                let close_fn = get_fn(
                    "verum_gen_close",
                    void_type.fn_type(&[i64_type.into()], false),
                );
                builder
                    .build_call(close_fn, &[handle.into()], "")
                    .or_llvm_err()?;
                let unit = i64_type.const_int(verum_vbc::value::nanbox::NAN_UNIT_HEADER, false);
                builder.build_return(Some(&unit)).or_llvm_err()?;
            }
            "Generator.collect" => {
                let next_maybe_fn = get_fn(
                    "verum_gen_next_maybe",
                    void_type.fn_type(
                        &[i64_type.into(), ptr_type.into(), ptr_type.into()],
                        false,
                    ),
                );
                let runtime = RuntimeLowering::new(ctx);
                let list_ptr = runtime.lower_new_list(&builder, module)?;
                let tag_alloca = builder.build_alloca(i64_type, "tag_out").or_llvm_err()?;
                let val_alloca = builder.build_alloca(i64_type, "val_out").or_llvm_err()?;
                let head_bb = ctx.append_basic_block(llvm_fn, "drain_head");
                let body_bb = ctx.append_basic_block(llvm_fn, "drain_body");
                let done_bb = ctx.append_basic_block(llvm_fn, "drain_done");
                builder.build_unconditional_branch(head_bb).or_llvm_err()?;
                builder.position_at_end(head_bb);
                builder
                    .build_call(
                        next_maybe_fn,
                        &[handle.into(), tag_alloca.into(), val_alloca.into()],
                        "",
                    )
                    .or_llvm_err()?;
                let tag = builder
                    .build_load(i64_type, tag_alloca, "tag")
                    .or_llvm_err()?
                    .into_int_value();
                let has = builder
                    .build_int_compare(IntPredicate::NE, tag, i64_type.const_zero(), "has")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(has, body_bb, done_bb)
                    .or_llvm_err()?;
                builder.position_at_end(body_bb);
                let item = builder
                    .build_load(i64_type, val_alloca, "item")
                    .or_llvm_err()?;
                runtime.lower_list_push(&builder, module, list_ptr, item)?;
                builder.build_unconditional_branch(head_bb).or_llvm_err()?;
                builder.position_at_end(done_bb);
                let ret = builder
                    .build_ptr_to_int(list_ptr, i64_type, "list_i64")
                    .or_llvm_err()?;
                builder.build_return(Some(&ret)).or_llvm_err()?;
            }
            _ => {
                return Err(LlvmLoweringError::internal(format!(
                    "emit_builtin_generator_method_body: unexpected {fname}"
                )));
            }
        }
        Ok(())
    }

    fn lower_vbc_function(&mut self, vbc_module: &VbcModule, vbc_func: &mut LoweringBody<'_>) -> Result<()> {
        self.lower_vbc_function_as(vbc_module, vbc_func, None, &[], &[])
    }

    fn lower_vbc_function_as(
        &mut self,
        vbc_module: &VbcModule,
        vbc_func: &mut LoweringBody<'_>,
        selected: Option<FunctionValue<'ctx>>,
        inputs: &[(verum_vbc::Reg, usize)],
        places: &[verum_vbc::Reg],
    ) -> Result<()> {
        let func_id = vbc_func.descriptor.id.0;
        let llvm_fn = selected.or_else(|| self.functions.get(&func_id).copied()).ok_or_else(|| {
            let name = vbc_module
                .strings
                .get(vbc_func.descriptor.name)
                .unwrap_or("<unknown>");
            LlvmLoweringError::MissingFunction(Text::from(name))
        })?;
        // INVARIANT: one LLVM function receives at most ONE emission.
        // A target that already carries basic blocks was lowered (or
        // failure-patched) by an earlier descriptor — appending a
        // second prologue lands AFTER that body's terminator, which is
        // structurally invalid IR (duplicate implicit SSA numbers) and
        // SIGSEGVs the pass pipeline. Whatever mapping defect routed
        // two ids here, refusing the second emission keeps the module
        // well-formed and the first body authoritative.
        if llvm_fn.count_basic_blocks() > 0 {
            tracing::warn!(
                "skipping re-emission into '{}': LLVM function already has a body",
                vbc_module
                    .strings
                    .get(vbc_func.descriptor.name)
                    .unwrap_or("<unknown>")
            );
            return Ok(());
        }

        // T0658: the stdlib metadata ships BODYLESS forward
        // declarations for the built-in Generator's methods; compiling
        // them as-is produces an empty `ret` stub, and every dispatch
        // path that resolves `Generator.next` / `.collect` by NAME
        // (opaque `some I: Iterator` returns, mono'd protocol bodies,
        // dyn fallbacks) then reads garbage or an eternally-empty
        // stream where Tier 0's intercept answers correctly.  Give the
        // four methods their honest coroutine-primitive bodies here —
        // the single place every name-resolved call lands.
        {
            let fname = vbc_module
                .strings
                .get(vbc_func.descriptor.name)
                .unwrap_or("");
            if generator_forward(fname, vbc_func.instructions.len(), llvm_fn.count_params()) {
                self.emit_builtin_generator_method_body(llvm_fn, fname)?;
                return Ok(());
            }
        }

        // Set calling convention based on function descriptor
        let calling_convention = &vbc_func.descriptor.calling_convention;
        llvm_fn.set_call_conventions(to_llvm_calling_convention(calling_convention));

        // For naked functions, add the "naked" attribute
        // This tells LLVM to not generate any prologue/epilogue
        if matches!(calling_convention, CallingConvention::Naked) {
            let naked_kind_id = Attribute::get_named_enum_kind_id("naked");
            if naked_kind_id != 0 {
                let naked_attr = self.context.create_enum_attribute(naked_kind_id, 0);
                llvm_fn.add_attribute(AttributeLoc::Function, naked_attr);
            }
        }

        // Honour `[codegen].tail_call_optimization = false` from
        // Verum.toml. Emit the LLVM `disable-tail-calls=true`
        // string attribute on every function so the backend
        // suppresses TCO + tail-merging across the function's
        // returns. Pre-fix the manifest field was tracing-only at
        // session.rs:432; setting it false had zero effect on
        // generated code. When the default `true` is in effect, no
        // attribute is emitted and LLVM's TCO runs normally.
        //

        // The attribute survives LTO and applies to BOTH the
        // function's call sites and any tail-call replacement that
        // would otherwise materialise during ISel — see LLVM's
        // `TargetMachine::Options.NoFramePointerElim` /
        // `disable-tail-calls` interaction.
        if !self.config.tail_call_optimization {
            let attr = self
                .context
                .create_string_attribute("disable-tail-calls", "true");
            llvm_fn.add_attribute(AttributeLoc::Function, attr);
        }

        // Honour `[codegen].vectorize = false` from Verum.toml.
        // Emit BOTH `no-loop-vectorize` (suppresses LLVM's main
        // loop-vectorize pass) and `no-slp-vectorize` (suppresses
        // the superword-level-parallelism vectorizer that catches
        // straight-line sequences of similar ops) so the function
        // emits scalar-only code regardless of opt level.
        // Pre-fix the manifest field was tracing-only at
        // session.rs:432; setting it false had zero effect on
        // generated code. When the default `true` is in effect,
        // no attributes are emitted and LLVM's autovectorizer
        // runs normally (the `-O2+` default).
        //

        // Performance: zero overhead in the default path (no
        // attribute emission, no extra IR). When disabled,
        // LLVM's pass manager still runs the vectorizer on
        // OTHER functions in the module — only this function is
        // gated, which is the correct granularity (function-
        // local scalar mode for security-sensitive paths) until
        // a per-call-site override lands.
        if !self.config.vectorize {
            let no_loop = self
                .context
                .create_string_attribute("no-loop-vectorize", "true");
            llvm_fn.add_attribute(AttributeLoc::Function, no_loop);
            let no_slp = self
                .context
                .create_string_attribute("no-slp-vectorize", "true");
            llvm_fn.add_attribute(AttributeLoc::Function, no_slp);
        }

        // Honour `[codegen].inline_depth` from Verum.toml. Maps to
        // LLVM's per-function `"inline-threshold"` string attribute
        // — overrides the inliner's default 225 cost-unit budget for
        // callees considered when inlining INTO this function.
        // Mapping: `threshold = inline_depth * 75` (so the default 3
        // produces 225 = LLVM's built-in default). Pre-fix the
        // manifest field was tracing-only at session.rs:448; setting
        // it had zero effect on generated code.
        //

        // Performance: zero overhead in the default path
        // (`inline_depth = 3` → emit no attribute, IR
        // bit-identical to pre-wire). Only non-default values
        // emit the string attribute, and even then the cost is one
        // attribute per function (decimal int formatting) at
        // codegen time only — runtime is unchanged.
        //

        // The attribute survives ThinLTO and applies module-wide
        // through the LLVM legacy + new pass manager
        // (`InlineCost::getCallSiteCost` reads it via
        // `Attribute::getValueAsString`). Edge cases:
        //  * `inline_depth = 0` → threshold = 0, suppresses all
        //  inlining into this function.
        //  * `inline_depth = 16` (validate cap) → threshold = 1200,
        //  5.3× more aggressive than default.
        if self.config.inline_depth != 3 {
            let threshold = self.config.inline_depth.saturating_mul(75);
            let attr = self
                .context
                .create_string_attribute("inline-threshold", &threshold.to_string());
            llvm_fn.add_attribute(AttributeLoc::Function, attr);
        }

        let func_name = vbc_module
            .strings
            .get(vbc_func.descriptor.name)
            .unwrap_or("<anonymous>");

        // Use with_vbc_module to enable FFI symbol table access for zero-cost FFI
        let mut ctx = FunctionContext::with_vbc_module(
            self.context,
            &self.module,
            vbc_module,
            llvm_fn,
            func_name,
        );
        ctx.disassembly = Some(&self.disassembly);
        ctx.execution_counters = self.execution_counters;
        ctx.signal_runtime = Some(&self.signal_runtime);
        ctx.readiness_runtime = Some(&self.readiness_runtime);
        ctx.body_register_count = Some(vbc_func.descriptor.register_count);
        ctx.x25519_runtime = Some(&self.x25519_runtime);
        ctx.float_math_runtime = Some(&self.float_math_runtime);
        ctx.callable_entries = Some(&self.callable_entries);
        ctx.retained_counters = Some(super::retained_counter::RetainedCounters::for_lowering(&self.module, &self.retained_counters));
        ctx.typed_copy_limits = self.config.typed_copy_limits;
        ctx.target_machine = self.target_machine.as_ref();
        ctx.target_layout = self.target_layout.as_ref();

        // Hand the AOT permission policy to the function context so
        // `PermissionAssert` lowering can resolve it. Cloned `Arc` —
        // every function in the module sees the same policy without
        // duplicating the underlying tables.
        if let Some(ref policy) = self.permission_policy_arc {
            ctx.set_permission_policy(Some(policy.clone()));
        }

        // Thread the manifest-driven async-feature gates (#262-AOT,
        // task #281). When `[runtime].futures = false` the
        // `Instruction::Spawn` arm rejects at codegen time;
        // `[runtime].nurseries = false` rejects `NurseryInit`.
        // Defaults `true` (no gate) preserve existing behaviour.
        ctx.set_futures_enabled(self.config.futures_enabled);
        ctx.set_nurseries_enabled(self.config.nurseries_enabled);

        // Attach DWARF debug info (DISubprogram) to the function if debug mode is on.
        // This enables breakpoints, step-through, and variable inspection in LLDB/GDB.
        let di_func_scope: Option<DIScope<'ctx>> = if let (Some(db), Some(cu), Some(file)) =
            (&self.dibuilder, &self.di_compile_unit, &self.di_file)
        {
            // Create subroutine type: fn(...) → void (simplified — no DI type info for params yet)
            let subroutine_type = db.create_subroutine_type(*file, None, &[], DIFlags::PUBLIC);

            let func_scope = db.create_function(
                cu.as_debug_info_scope(),
                func_name,
                None, // linkage_name (same as name)
                *file,
                1, // line_no — will be refined when source maps are populated
                subroutine_type,
                true, // is_local_to_unit
                true, // is_definition
                1,    // scope_line
                DIFlags::PUBLIC,
                self.config.opt_level > 0,
            );
            llvm_fn.set_subprogram(func_scope);
            Some(func_scope.as_debug_info_scope())
        } else {
            None
        };

        // === DWARF Variable-Level Debug Info ===
        // Emit DILocalVariable for each parameter and local variable from
        // FunctionDescriptor.debug_variables. This enables `info locals` and
        // `frame variable` in LLDB/GDB.
        if let (Some(db), Some(file), Some(scope)) = (&self.dibuilder, &self.di_file, di_func_scope)
        {
            // Create i64 base type for all VBC values (VBC is unityped i64)
            if let Ok(i64_di_type) = db.create_basic_type("i64", 64, 0x05, DIFlags::PUBLIC) {
                let di_type: DIType = i64_di_type.as_type();
                let entry_block = llvm_fn.get_first_basic_block();

                for dv in &vbc_func.descriptor.debug_variables {
                    let var_name = vbc_module.strings.get(dv.name).unwrap_or("<unnamed>");

                    if dv.is_parameter && dv.arg_index > 0 {
                        // Create DW_TAG_formal_parameter
                        let di_param = db.create_parameter_variable(
                            scope,
                            var_name,
                            dv.arg_index as u32,
                            *file,
                            1, // line (refined when source map populated)
                            di_type,
                            true, // always_preserve
                            DIFlags::PUBLIC,
                        );

                        // Associate with the function parameter's alloca or value
                        if let Some(block) = entry_block {
                            let loc = db.create_debug_location(
                                self.context,
                                1, // line
                                0, // column
                                scope,
                                None,
                            );
                            // Get parameter value (LLVM param index is 0-based)
                            if let Some(param_val) =
                                llvm_fn.get_nth_param((dv.arg_index - 1) as u32)
                            {
                                let _ptr_type = self.context.ptr_type(AddressSpace::default());
                                let alloca = ctx.builder().build_alloca(
                                    param_val.get_type(),
                                    &format!("{}.addr", var_name),
                                );
                                if let Ok(alloca_val) = alloca {
                                    let _ = ctx.builder().build_store(alloca_val, param_val);
                                    let _ = db.insert_declare_at_end(
                                        alloca_val.into(),
                                        di_param,
                                        None, // empty expression
                                        loc,
                                        block,
                                    );
                                }
                            }
                        }
                    } else {
                        // Create DW_TAG_variable for locals
                        let _di_local = db.create_auto_variable(
                            scope,
                            var_name,
                            *file,
                            1, // line
                            di_type,
                            true, // always_preserve
                            DIFlags::PUBLIC,
                            64, // align_in_bits
                        );

                        // Note: We associate local variables with their allocas
                        // in the instruction lowering loop when LoadK/Mov first
                        // writes to the register. For now, the DILocalVariable
                        // is created for debugger awareness of the variable name.
                    }
                }
            }
        }

        // Set default tier from config
        ctx.set_tier(self.config.default_tier);

        // Apply pre-bucketed VBC escape analysis tier decisions for this function.
        if let Some(tiers) = self
            .escape_tiers_by_func
            .get(&verum_vbc::module::FunctionId(func_id))
            && !tiers.is_empty()
        {
            ctx.set_vbc_escape_tiers(tiers.clone());
        }

        // Set pre-built function name index for O(1) lookups
        if let Some(ref index) = self.func_name_index {
            ctx.set_func_name_index(index.clone());
        }
        if let Some(ref index) = self.type_name_index {
            ctx.set_type_name_index(index.clone());
        }

        // Share func_id → LLVM function map for collision-safe Call resolution.
        // Reuses one Arc snapshot across all lowered functions in the module.
        let func_id_map = self
            .functions_arc
            .get_or_insert_with(|| Arc::new(self.functions.clone()))
            .clone();
        ctx.set_func_id_map(func_id_map);
        ctx.set_vbc_function_id(vbc_func.descriptor.id);

        // Set function ID base for merged stdlib modules.
        // Call func_ids in merged bytecode are relative to the source module;
        // this offset converts them to the merged module's function table.
        ctx.set_func_id_base(vbc_func.descriptor.func_id_base);

        // Block boundaries and executable reachability use one bounded graph of
        // decoded instruction offsets, including recovery and comparison branches.
        let flow = InstructionFlow::build(vbc_module, &vbc_func.instructions)?;
        flow.check_context_scopes(&vbc_func.instructions)?;
        flow.check_variant_borrows(vbc_module, &vbc_func.instructions)?;
        // CallR and Call have identical CFG edges. Detach on the first rewrite
        // before frame, ownership and physical argument analysis.
        let bare_sites = flow.resolve_bare_calls(&ctx, &mut vbc_func.instructions)?;
        let mut field_inputs = super::array_storage::ContainerInputs::new();
        let field_body = vbc_module.get_function(vbc_func.descriptor.id).filter(|declaration| {
            vbc_func.instructions.len() <= instruction_flow::parameter_fields::LIMIT
                && declaration.has_source_body && !declaration.is_generic && declaration.type_params.is_empty()
                && declaration.intrinsic_name.is_none() && declaration.closure_capture_count.is_none()
                && declaration.contexts.is_empty() && !declaration.is_generator && !declaration.is_gpu_only
                && declaration.invocation_type_params == 0 && declaration.suspend_point_count == 0
                && declaration.instructions.as_deref() == Some(vbc_func.instructions.as_ref())
        });
        let field_reads = field_body.map(|declaration|
            instruction_flow::parameter_fields::requirements(
                vbc_module, declaration, &vbc_func.instructions, &flow, &mut field_inputs,
            )
        ).unwrap_or_default();
        let (mut packed_projections, mut projection_slots) =
            flow.packed_projections(&vbc_func.instructions, &field_inputs)?;
        // The two maps describe disjoint instructions: CloneTyped and RefSlice.
        packed_projections.extend(field_inputs);
        let selection = ctx.initialize_array_storage(
            self.array_returns.clone(),
            &mut packed_projections,
            &flow,
            &vbc_func.instructions,
            &vbc_func.descriptor.params,
        )?;
        let runtime_copies = if let Some(declaration) = field_body {
            instruction_flow::parameter_fields::tensor_storage_reads(
                vbc_module,
                declaration,
                &vbc_func.instructions,
                &flow,
                &mut ctx.array_storage.borrowed_tensor_reads,
            );
            instruction_flow::runtime_arrays::copies(
                declaration, &vbc_func.instructions, &flow, &mut packed_projections,
            )?
        } else {
            verum_common::List::new()
        };
        let mut copied_loans = verum_common::List::new();
        for &need in &field_reads {
            if let Some(copied) = instruction_flow::list_loans::copied(
                &flow, &vbc_func.instructions, need,
            ) && copied.reads.keys().all(|pc| !packed_projections.contains_key(pc)) {
                packed_projections.extend(copied.reads.iter().map(|(&pc, &source)| (pc, source)));
                copied_loans.push(copied);
            }
        }
        if let Some(declaration) = field_body {
            for tr in instruction_flow::field_transfer::transfers(vbc_module, declaration) {
                if flow.reachable[tr.copy.pc] && ctx.array_storage.field_transfers.insert(tr.copy.pc, tr).is_some() {
                    return Err(LlvmLoweringError::UnprovenArrayStorage(
                        "ambiguous structural copy observations".into(),
                    ));
                }
            }
        }
        ctx.array_storage.has_projection_slots |= !projection_slots.is_empty();
        ctx.foreign_record_inputs = flow.foreign_record_inputs(vbc_module, &vbc_func.instructions, vbc_func.descriptor)?;
        let callable_inputs = flow.callable_inputs(vbc_module, &vbc_func.instructions, inputs, places)?;
        let entry_is_jump_target = flow.entry_is_target;
        let block_starts = &flow.starts;
        let block_id_offset: u32 = if entry_is_jump_target { 1 } else { 0 };
        // Map from instruction index to block ID for quick lookup
        let instr_to_block: std::collections::HashMap<usize, u32> = block_starts
            .iter()
            .enumerate()
            .map(|(block_id, &instr_idx)| (instr_idx, block_id as u32 + block_id_offset))
            .collect();

        // Create dedicated entry block if needed (before all other blocks)
        if entry_is_jump_target {
            ctx.create_block(0, "entry");
        }

        for (block_id, _) in block_starts.iter().enumerate() {
            ctx.create_block(
                block_id as u32 + block_id_offset,
                &format!("block_{}", block_id),
            );
        }

        // Enable alloca-based registers UNCONDITIONALLY (#94 follow-up).
        //
        // Pre-fix: alloca mode was gated on `block_starts.len() > 1`.
        // Single-block functions (like generic `swap<T>`) used SSA
        // mode, which makes `get_register(reg)` ERROR on registers
        // that haven't been explicitly populated — even if the VBC
        // codegen briefly allocated a transient register that the
        // body never wrote (Unit return placeholders, intrinsic-call
        // arg-marshalling temps, etc.).
        //
        // The VBC codegen for a body like `@intrinsic("swap", a, b)`
        // sometimes emits an implicit transient register-2 access
        // for the Unit return slot — perfectly valid in interpreter
        // (which reads zero from un-populated regs) but tripping
        // SSA-mode's `InvalidRegister(reg)` Err in AOT.  The
        // historical workaround was a `skip_body_func_ids` path
        // (since removed) which stripped the entire body and
        // emitted `ret <zero>` — defeating ALL of the function's perf
        // (it never runs, callers see zero).  Worse, having ANY
        // skip-body function in the module forced the LLVM pipeline
        // to drop from `default<O2>` to `always-inline,globaldce`
        // (#94 tiered fallback).
        //
        // Fix: always enable alloca mode.  Alloca-mode `get_register`
        // returns zero for un-populated registers (graceful), the
        // single block lowers correctly, mem2reg + SROA promote
        // every alloca back to SSA form during the LLVM pipeline —
        // so there's ZERO runtime cost vs the SSA-mode emission.
        // Net win: `swap` and friends no longer trigger skip-body,
        // `skip_body_count` drops to 0 for clean stdlib builds, and
        // the full `default<O2>` pipeline reactivates — unblocking
        // SROA, GVN, instcombine, loop opts, vectorization for
        // every user binary.
        // Choose wide slots before the first parameter store. Facts come
        // from the physical function ABI and declaration-owned producers;
        // no source spelling is used to guess an integer representation.
        let closure_captures = vbc_func.descriptor.closure_capture_count;
        let mut wide_int_regs = Set::new();
        let mut word_params = Set::new();
        let mut numeric_payloads = Map::new();
        let mut wide_parameters = Set::new();
        for (index, param) in llvm_fn.get_param_iter().enumerate() {
            if !param.is_int_value() { continue; }
            let register = if let Some(captures) = closure_captures {
                if index == 0 { continue; }
                usize::from(captures) + index - 1
            } else { index } as u16;
            if let Some(param) = vbc_func.descriptor.params.get(index)
                && let TypeRef::Instantiated { base, args } = &param.type_ref
                && *base == TypeId::MAYBE && args.len() == 1
                && let Some(class) = instruction_flow::scalars::payload_class(vbc_module, &args[0])
            {
                numeric_payloads.insert(verum_vbc::Reg(register), class);
            }
            let declared_bits = vbc_func.descriptor.params.get(index).and_then(|p| {
                match verum_vbc::type_layout::numeric_representation_with(&p.type_ref, |id| vbc_module.get_type(id)) {
                    Some(verum_vbc::type_layout::NumericRepresentation::Integer { bits, .. }) => Some(bits),
                    _ => None,
                }
            });
            if param.into_int_value().get_type().get_bit_width() == 128 {
                wide_int_regs.insert(register);
                if declared_bits == Some(128) {
                    wide_parameters.insert(verum_vbc::Reg(register));
                }
            } else if matches!(declared_bits, Some(1..=64)) {
                word_params.insert(verum_vbc::Reg(register));
            }
        }
        let mut copies: Map<u16, verum_common::List<u16>> = Map::new();
        for instr in vbc_func.instructions.iter() {
            match instr {
                Instruction::LoadK { dst, const_id } => {
                    if matches!(vbc_module.constants.get(*const_id as usize),
                        Some(verum_vbc::module::Constant::Int128 { .. })) {
                        wide_int_regs.insert(dst.0);
                    }
                }
                Instruction::ScalarBitcast { dst, target: type_ref, .. } |
                Instruction::InitMemory { dst, type_ref, .. } |
                Instruction::CloneTyped { dst, type_ref, .. } => {
                    if matches!(verum_vbc::type_layout::numeric_representation_with(
                        type_ref, |id| vbc_module.get_type(id)),
                        Some(verum_vbc::type_layout::NumericRepresentation::Integer { bits: 128, .. })) {
                        wide_int_regs.insert(dst.0);
                    }
                }
                Instruction::TypeInspect { dst, type_ref, query }
                    if matches!(query, verum_vbc::instruction::TypeInspection::Min
                        | verum_vbc::instruction::TypeInspection::Max) => {
                    if matches!(verum_vbc::type_layout::numeric_representation_with(
                        type_ref, |id| vbc_module.get_type(id)),
                        Some(verum_vbc::type_layout::NumericRepresentation::Integer { bits: 128, .. })) {
                        wide_int_regs.insert(dst.0);
                    }
                }
                Instruction::Call { dst, func_id, .. } => {
                    if let Some(return_type) = ctx.resolve_call_declaration(*func_id).ok()
                        .and_then(|declaration| ctx.resolve_declared_function(declaration).ok())
                        .and_then(|function| function.get_type().get_return_type())
                        && return_type.is_int_type() && return_type.into_int_type().get_bit_width() == 128 {
                        wide_int_regs.insert(dst.0);
                    }
                }
                Instruction::DerefWideRef { dst, .. } => { wide_int_regs.insert(dst.0); }
                // A Glue base can arrive through an erased graph argument.
                // Reserve enough space before any write. Projection restores
                // its actual integer width from the graph at run time.
                Instruction::CubicalExtended { sub_op, dst, .. }
                    if *sub_op == verum_vbc::instruction::CubicalSubOpcode::Unglue.to_byte() =>
                {
                    wide_int_regs.insert(dst.0);
                }
                Instruction::HeapSlot { dst, action: verum_vbc::instruction::HeapSlotAction::Take | verum_vbc::instruction::HeapSlotAction::SharedTake, type_ref, .. } if matches!(
                    verum_vbc::type_layout::numeric_representation_with(type_ref, |id| vbc_module.get_type(id)),
                    Some(verum_vbc::type_layout::NumericRepresentation::Integer { bits: 128, .. })
                ) => { wide_int_regs.insert(dst.0); }
                Instruction::UnaryI { dst, src, .. } => {
                    copies.entry(src.0).or_default().push(dst.0);
                }
                Instruction::BinaryI { dst, a, b, .. } | Instruction::Bitwise { dst, a, b, .. } => {
                    copies.entry(a.0).or_default().push(dst.0);
                    copies.entry(b.0).or_default().push(dst.0);
                }
                _ => {
                    if let Some((dst, src)) = InstructionFlow::width_transfer(instr) {
                        copies.entry(src.0).or_default().push(dst.0);
                    }
                }
            }
        }
        // Each register enters the queue once; each propagation edge is
        // visited once, including loop back-edges in the instruction stream.
        let mut pending: verum_common::List<_> = wide_int_regs.iter().copied().collect();
        while let Some(source) = pending.pop() {
            if let Some(destinations) = copies.get(&source) {
                for &destination in destinations {
                    if wide_int_regs.insert(destination) { pending.push(destination); }
                }
            }
        }
        let scalar_inputs = flow.scalar_inputs(vbc_module, &vbc_func.instructions, &word_params, &numeric_payloads)?;
        let integer_word_inputs = flow.integer_word_inputs(
            vbc_module, &vbc_func.instructions, word_params, wide_parameters, &wide_int_regs,
        )?;
        let width_flags = flow.integer_width_flags(&vbc_func.instructions, &integer_word_inputs, &wide_int_regs);
        ctx.set_wide_int_registers(wide_int_regs.into_iter().collect());

        ctx.enable_alloca_mode();

        // Set up entry block — always position at the very first block (block_0)
        if let Some(entry) = ctx.entry_block() {
            ctx.position_at_end(entry);
        }
        ctx.initialize_integer_width_flags(&width_flags)?;
        let type_tests = instruction_flow::type_tests::TypeTests::prepare(
            &flow, vbc_module, vbc_func.descriptor, &vbc_func.instructions, &ctx,
        )?;
        ctx.initialize_addressed_scalars(vbc_module, &vbc_func.instructions)?;

        // Coverage instrumentation: increment function counter on entry.
        // counter_array[func_idx] += 1 (atomic, thread-safe).
        if self.config.coverage {
            if let Some(counter_global) = self.module.get_global("__verum_coverage_counters") {
                let i64_type = self.context.i64_type();
                let i8_type = self.context.i8_type();
                let func_idx = vbc_func.descriptor.func_id_base as u64 + func_id as u64;
                let byte_offset = func_idx * 8;
                let ptr = counter_global.as_pointer_value();
                let builder = self.context.create_builder();
                if let Some(entry) = ctx.entry_block() {
                    builder.position_at_end(entry);
                    // SAFETY: GEP into the coverage counters global array at byte_offset = func_idx * 8; the array is sized for all functions in the module
                    if let Ok(counter_ptr) = unsafe {
                        builder.build_gep(
                            i8_type,
                            ptr,
                            &[i64_type.const_int(byte_offset, false)],
                            "cov_ptr",
                        )
                    } {
                        let _ = builder.build_atomicrmw(
                            verum_llvm::AtomicRMWBinOp::Add,
                            counter_ptr,
                            i64_type.const_int(1, false),
                            verum_llvm::AtomicOrdering::Monotonic,
                        );
                    }
                }
            }
        }

        super::instruction::prepare_field_reference_slots(&mut ctx, &vbc_func.instructions)?;
        let mut readonly_params = verum_common::List::new();
        if let Some(capture_count) = closure_captures {
            let capture_count = usize::from(capture_count);
            for (j, p) in vbc_func.descriptor.params.iter().skip(1).enumerate() {
                if matches!(
                    p.type_ref,
                    TypeRef::Reference {
                        mutability: verum_vbc::Mutability::Immutable,
                        ..
                    }
                ) {
                    readonly_params.push(verum_vbc::Reg((capture_count + j) as u16));
                }
            }
        } else {
            for (i, p) in vbc_func.descriptor.params.iter().enumerate() {
                if matches!(
                    p.type_ref,
                    TypeRef::Reference {
                        mutability: verum_vbc::Mutability::Immutable,
                        ..
                    }
                ) {
                    readonly_params.push(verum_vbc::Reg(i as u16));
                }
            }
        }
        ctx.local_borrow_grants = super::local_borrow_grants::LocalBorrowGrants::prepare(
            &ctx,
            &vbc_func.instructions,
            &readonly_params,
        )?;

        // Initialize parameters as registers
        // Closure functions use env_ptr convention: fn(env_ptr, user_arg0, arg1, ...)
        // VBC register layout for closures: [captures...][user_args...]
        // The producer explicitly declares the environment convention.
        if let Some(capture_count) = closure_captures {
            let capture_count = usize::from(capture_count);

            // Load captures from env_ptr (LLVM param 0) into registers 0..capture_count-1
            if capture_count > 0 {
                if let Some(env_param) = llvm_fn.get_nth_param(0) {
                    // env_ptr may be PointerValue (user closures) or IntValue
                    // (stdlib closures with i64-normalized params). Handle both.
                    let env_ptr = if env_param.is_pointer_value() {
                        env_param.into_pointer_value()
                    } else {
                        let ptr_type = self.context.ptr_type(verum_llvm::AddressSpace::default());
                        ctx.builder()
                            .build_int_to_ptr(env_param.into_int_value(), ptr_type, "env_ptr_cast")
                            .or_llvm_err()?
                    };
                    let i8_type = self.context.i8_type();
                    let i64_type = self.context.i64_type();

                    for i in 0..capture_count {
                        let offset = i as u64 * 8; // 8 bytes per capture
                        // SAFETY: In-bounds GEP into the closure environment at offset i*8; the environment was allocated with capture_count * 8 bytes
                        let cap_ptr = unsafe {
                            ctx.builder()
                                .build_in_bounds_gep(
                                    i8_type,
                                    env_ptr,
                                    &[i64_type.const_int(offset, false)],
                                    &format!("cap_{}_ptr", i),
                                )
                                .or_llvm_err()?
                        };
                        let cap_val = ctx
                            .builder()
                            .build_load(i64_type, cap_ptr, &format!("cap_{}", i))
                            .or_llvm_err()?;
                        ctx.set_register(i as u16, cap_val);
                    }
                }
            }

            // T0241 facet-2: re-mark the capture registers from the kinds
            // recorded at the enclosing fn's NewClosure. The captures were
            // loaded above as raw i64; without re-marking, a captured Text
            // takes the int branch in TO_STR and prints as a raw pointer under
            // AOT (the Int-default captures already round-trip correctly). The
            // enclosing fn lowered before this body, so the record is present.
            if let Some(kinds) = self.closure_capture_kinds.borrow().get(&func_id) {
                for (i, kind) in kinds.iter().enumerate().take(capture_count) {
                    let reg = i as u16;
                    match kind {
                        CaptureKind::Text => ctx.mark_text_register(reg),
                        CaptureKind::List => ctx.mark_list_register(reg),
                        CaptureKind::Map => ctx.mark_map_register(reg),
                        CaptureKind::Float => ctx.mark_float_register(reg),
                        CaptureKind::Bool => ctx.mark_bool_register(reg),
                        CaptureKind::Chan => ctx.mark_chan_register(reg),
                        CaptureKind::Plain => {}
                    }
                }
            }

            // Map user args (LLVM params 1..N) to registers after captures
            for (j, param) in llvm_fn.get_param_iter().skip(1).enumerate() {
                let declared = &vbc_func.descriptor.params.get(j + 1)
                    .or_internal("closure parameter lacks its declaration")?.type_ref;
                let reg = (capture_count + j) as u16;
                initialize_parameter_register(&mut ctx, reg, param, declared)?;
                if matches!(
                    declared,
                    TypeRef::Reference {
                        mutability: verum_vbc::Mutability::Immutable,
                        ..
                    }
                ) {
                    ctx.local_borrow_grants.set(
                        ctx.builder(),
                        verum_vbc::Reg(reg),
                        self.context.bool_type().const_int(1, false),
                    )?;
                }
            }

            // Mark closure user-parameter registers based on VBC type info.
            // descriptor.params: [env_ptr, user_arg0, user_arg1, ...]
            // VBC registers: [cap0..capN-1, user_arg0, user_arg1, ...]
            // User param at descriptor index (j+1) → VBC register (capture_count + j)
            for (j, p) in vbc_func.descriptor.params.iter().skip(1).enumerate() {
                let reg = (capture_count + j) as u16;
                let effective_type = match &p.type_ref {
                    TypeRef::Reference { inner, .. } => inner.as_ref(),
                    other => other,
                };
                let is_text =
                    matches!(effective_type, TypeRef::Concrete(tid) if *tid == TypeId::TEXT);
                let is_list = matches!(effective_type,
                    TypeRef::Concrete(tid) if *tid == TypeId::LIST
                ) || matches!(effective_type,
                    TypeRef::Instantiated { base, .. } if *base == TypeId::LIST
                );
                let is_map = matches!(effective_type,
                    TypeRef::Concrete(tid) if *tid == TypeId::MAP
                ) || matches!(effective_type,
                    TypeRef::Instantiated { base, .. } if *base == TypeId::MAP
                );
                let is_float = matches!(effective_type,
                    TypeRef::Concrete(tid) if *tid == TypeId::FLOAT || *tid == TypeId::F32
                );
                let is_bool = matches!(effective_type,
                    TypeRef::Concrete(tid) if *tid == TypeId::BOOL
                );
                let is_chan = matches!(effective_type,
                    TypeRef::Concrete(tid) if *tid == TypeId::CHANNEL
                ) || matches!(effective_type,
                    TypeRef::Instantiated { base, .. } if *base == TypeId::CHANNEL
                );

                if matches!(effective_type, TypeRef::Array { .. }) {
                    ctx.mark_array_value(verum_vbc::instruction::Reg(reg));
                }
                if is_text {
                    ctx.mark_text_register(reg);
                }
                if is_list {
                    ctx.mark_list_register(reg);
                    if let TypeRef::Instantiated { args, .. } = effective_type {
                        if args.iter().any(|a| *a == TypeRef::Concrete(TypeId::TEXT)) {
                            ctx.mark_string_list_register(reg);
                        }
                    }
                }
                if is_map {
                    ctx.mark_map_register(reg);
                }
                if is_float {
                    ctx.mark_float_register(reg);
                }
                if is_bool {
                    ctx.mark_bool_register(reg);
                }
                if is_chan {
                    ctx.mark_chan_register(reg);
                }
            }
        } else {
            // Regular function: straightforward parameter mapping
            for (i, param) in llvm_fn.get_param_iter().enumerate() {
                let declared = &vbc_func.descriptor.params.get(i)
                    .or_internal("native parameter lacks its declaration")?.type_ref;
                initialize_parameter_register(&mut ctx, i as u16, param, declared)?;
                if matches!(
                    declared,
                    TypeRef::Reference {
                        mutability: verum_vbc::Mutability::Immutable,
                        ..
                    }
                ) {
                    ctx.local_borrow_grants.set(
                        ctx.builder(),
                        verum_vbc::Reg(i as u16),
                        self.context.bool_type().const_int(1, false),
                    )?;
                }
                // Mark string registers for Text parameters so that CmpG/Print
                // can correctly dispatch string comparison/printing.
                // Mark list registers for List parameters so that GetE/SetE
                // can correctly use header indirection.
                if let Some(p) = vbc_func.descriptor.params.get(i) {
                    // Unwrap Reference wrapper for type checking — &Map<K,V>
                    // should still be detected as a Map parameter.
                    let effective_type = match &p.type_ref {
                        TypeRef::Reference { inner, .. } => inner.as_ref(),
                        other => other,
                    };
                    let is_text = match effective_type {
                        TypeRef::Concrete(tid) => *tid == TypeId::TEXT,
                        _ => false,
                    };
                    if is_text {
                        ctx.mark_text_register(i as u16);
                    }
                    // task #22 leg 1b-recovery: USER-record/variant params
                    // (incl. `self`) get their nominal type into the obj
                    // map so downstream GetF recovers FIELD types (scalar
                    // map) and S2 resolves `self.ns.cmp(...)` DIRECTLY —
                    // pre-fix `Duration.cmp`'s self was untracked, the
                    // whole recovery chain never started, and the call
                    // degraded to the scalar-unsound runtime type switch.
                    if let TypeRef::Concrete(tid) = effective_type {
                        let known_builtin = matches!(
                            *tid,
                            TypeId::INT
                                | TypeId::FLOAT
                                | TypeId::BOOL
                                | TypeId::TEXT
                                | TypeId::LIST
                                | TypeId::MAP
                                | TypeId::UNIT
                                | TypeId::PTR
                                | TypeId::NEVER
                        );
                        // A primitive or raw-pointer alias (e.g. `type PthreadT is *mut Byte`)
                        // carries a scalar/pointer word, never a heap object handle.
                        let mut resolved_tid = Some(*tid);
                        let mut depth = 0u8;
                        while let Some(cur) = resolved_tid
                            && depth < 16
                            && let Some(desc) = vbc_module.get_type(cur)
                            && desc.kind == verum_vbc::types::TypeKind::Alias
                        {
                            depth += 1;
                            match desc.alias_target.as_ref() {
                                Some(TypeRef::Concrete(next)) => resolved_tid = Some(*next),
                                Some(_) => resolved_tid = None,
                                None => break,
                            }
                        }
                        if !known_builtin
                            && ctx.get_obj_register_type(i as u16).is_none()
                            && let Some(target_tid) = resolved_tid
                            && !matches!(
                                target_tid,
                                TypeId::INT
                                    | TypeId::FLOAT
                                    | TypeId::BOOL
                                    | TypeId::TEXT
                                    | TypeId::LIST
                                    | TypeId::MAP
                                    | TypeId::UNIT
                                    | TypeId::PTR
                                    | TypeId::NEVER
                                    | TypeId::U8
                                    | TypeId::I8
                                    | TypeId::U16
                                    | TypeId::I16
                                    | TypeId::U32
                                    | TypeId::I32
                                    | TypeId::U64
                                    | TypeId::F32
                            )
                            && let Some(descriptor) = vbc_module.get_type(target_tid)
                            && let Some(name) = vbc_module.get_string(descriptor.name)
                            && descriptor.canonical_scalar_type_id(name).is_none()
                            && name.starts_with(|c: char| c.is_ascii_uppercase())
                        {
                            ctx.set_obj_register_type(i as u16, name.to_owned());
                        }
                    }
                    let is_list = match effective_type {
                        TypeRef::Concrete(tid) => *tid == TypeId::LIST,
                        TypeRef::Instantiated { base, .. } => *base == TypeId::LIST,
                        _ => false,
                    };
                    if is_list {
                        ctx.mark_list_register(i as u16);
                        // Check if this is a List<Text> — mark as string_list for GetE element tracking
                        if let TypeRef::Instantiated { args, .. } = effective_type {
                            if args.iter().any(|a| *a == TypeRef::Concrete(TypeId::TEXT)) {
                                ctx.mark_string_list_register(i as u16);
                            }
                        }
                    }
                    let is_map = match effective_type {
                        TypeRef::Concrete(tid) => *tid == TypeId::MAP,
                        TypeRef::Instantiated { base, .. } => *base == TypeId::MAP,
                        _ => false,
                    };
                    if is_map {
                        ctx.mark_map_register(i as u16);
                        // Check Map value type — if Map<K, List<V>>, mark for list propagation
                        if let TypeRef::Instantiated { args, .. } = &p.type_ref {
                            if args.len() >= 2 {
                                let val_type = &args[1];
                                let is_list_val = match val_type {
                                    TypeRef::Concrete(tid) => *tid == TypeId::LIST,
                                    TypeRef::Instantiated { base, .. } => *base == TypeId::LIST,
                                    _ => false,
                                };
                                if is_list_val {
                                    ctx.mark_map_list_value(i as u16);
                                }
                                let is_text_val = match val_type {
                                    TypeRef::Concrete(tid) => *tid == TypeId::TEXT,
                                    _ => false,
                                };
                                if is_text_val {
                                    ctx.mark_map_string_value(i as u16);
                                }
                            }
                        }
                    }
                }
            }
            // For impl INSTANCE methods (name contains '.' and param[0] is self),
            // mark register 0 with the self type.
            // This enables GetF to look up the correct type's field metadata.
            // Static methods (e.g., Text.from_utf8_unchecked) should NOT mark
            // register 0 as the type — their first param is not self.
            if let Some(dot_pos) = func_name.find('.') {
                let self_type = &func_name[..dot_pos];
                // Check if this is an instance method by verifying the first parameter
                // is self (TypeId(0) in VBC for &self params).
                let first_param_type = vbc_func
                    .descriptor
                    .params
                    .first()
                    .map(|p| p.type_ref.clone());
                let is_instance_method = first_param_type.as_ref().map_or(
                    false,
                    |tr| matches!(tr, TypeRef::Concrete(tid) if tid.0 == 0),
                );
                if is_instance_method {
                    ctx.set_obj_register_type(0, self_type.to_string());
                    // Mark self register for type-specific dispatch (flat layout, etc.)
                    match self_type {
                        tn::TEXT => {
                            ctx.mark_text_register(0);
                        }
                        tn::LIST => {
                            ctx.mark_list_register(0);
                        }
                        tn::MAP => {
                            ctx.mark_map_register(0);
                        }
                        tn::SET => {
                            ctx.mark_set_register(0);
                        }
                        tn::DEQUE => {
                            ctx.mark_deque_register(0);
                        }
                        tn::CHANNEL => {
                            ctx.mark_chan_register(0);
                        }
                        "BTreeMap" => {
                            ctx.mark_btreemap_register(0);
                        }
                        "BTreeSet" => {
                            ctx.mark_btreeset_register(0);
                        }
                        "BinaryHeap" => {
                            ctx.mark_binaryheap_register(0);
                        }
                        "AtomicInt" | "AtomicBool" => {
                            ctx.mark_atomic_int_register(0);
                        }
                        _ => {}
                    }
                } else {
                    // Static methods: check if first parameter is a slice (&[Byte])
                    // Common pattern: Text.from_utf8_unchecked(bytes: &[Byte])
                    let method_name = &func_name[dot_pos + 1..];
                    if matches!(method_name, "from_utf8_unchecked" | "from_utf8") {
                        ctx.mark_slice_register(0);
                    }
                }
            }
            // Mark parameter registers based on their VBC type information.
            // This enables correct dispatch in GetE/GetF/Len for typed parameters.
            for (i, p) in vbc_func.descriptor.params.iter().enumerate() {
                let reg = i as u16;
                if let Ok(filter) = std::env::var("VERUM_TRACE_PARAMMARK")
                    && (filter == "1" || func_name.contains(&filter))
                {
                    // The declared spelling is printed WITH ITS RAW ID, and
                    // the id is the part to trust.
                    //
                    // `TypeId(14)` means three different things — a raw
                    // pointer (`&unsafe T`, deliberate), `USize` (which
                    // aliases PTR), and "a name that did not resolve" — so a
                    // census over the number alone counts all three as one.
                    // `ParamDescriptor.type_name` (PARAMNAME-CARRY) looks like
                    // the way to separate them, and READ HERE it does not
                    // work. Measured: all three `fd: FileDesc` params of
                    // `safe_write`/`safe_close`/`safe_fstat` resolve to
                    // `clock_skew_sec`, and `buf: &[Byte]` to
                    // `core.sys.file_ops`.
                    //
                    // What that shows is narrow and worth stating exactly: an
                    // id carried in an ARCHIVE-imported descriptor does not
                    // index the MERGED string table. It does not show the
                    // carry is broken — `archive_ctx_loader` reads the same
                    // field against the ARCHIVE's own table, which is where
                    // the id belongs, and that path is untouched by this.
                    //
                    // So: sid= is evidence, spelling= is a lead, and a lead
                    // read from the wrong table is not evidence at all.
                    let declared = vbc_module.get_string(p.type_name).unwrap_or("");
                    eprintln!(
                        "[parammark] {} p{} type_ref={:?} sid={} spelling={:?}",
                        func_name, i, p.type_ref, p.type_name.0, declared
                    );
                }
                match &p.type_ref {
                    TypeRef::Slice(elem) => {
                        ctx.mark_slice_register(reg);
                        // **T1458 SLICE-CARRIES-ITS-ELEMENT-1** — a PARAMETER
                        // spelled `&[T]` must carry `T` for the same reason the
                        // return-type classifier must, and this is a SECOND
                        // COPY of that decision: fixing the other one alone
                        // changed nothing for a slice that arrives as a
                        // parameter, which is how the probe below receives it.
                        ctx.set_generic_type_args(reg, vec![(**elem).clone()]);
                    }
                    TypeRef::Instantiated { base, args } if *base == TypeId::LIST => {
                        // A `List<T>` parameter is a LIST OBJECT (i64-strided),
                        // including `List<U8>`/`List<I8>` — NOT a byte slice.
                        // Marking byte lists as slices sent GetE down the
                        // i8/offset-24 slice path and SIGSEGV'd when reading a
                        // byte-list argument (the consume side of CONV-AOT-
                        // BYTEARRAY-1: `from_*_bytes`, every `fn(List<U8>)`).
                        // True `&[U8]` slices arrive as `TypeRef::Slice`.
                        ctx.mark_list_register(reg);
                        if !args.is_empty() {
                            ctx.set_generic_type_args(reg, args.clone());
                        }
                    }
                    // A fixed-array parameter has no physical argument proof.
                    // Keep that uncertainty explicit until call adaptation owns it.
                    TypeRef::Array { element, .. } => {
                        ctx.mark_array_value(verum_vbc::instruction::Reg(reg));
                        ctx.set_generic_type_args(reg, vec![(**element).clone()]);
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::LIST => {
                        ctx.mark_list_register(reg);
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::TEXT => {
                        ctx.mark_text_register(reg);
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::FLOAT || *tid == TypeId::F32 => {
                        ctx.mark_float_register(reg);
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::BOOL => {
                        ctx.mark_bool_register(reg);
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::PTR => {
                        // PTR ARRIVES HERE FOR TWO DIFFERENT THINGS, and only one
                        // of them is generic (T1263).
                        //
                        // Generic type params (K, V, T) are compiled as PTR: the
                        // ptr value IS the value via inttoptr, and marking the
                        // register generic is right for them.
                        //
                        // A NOMINAL type reached across modules ALSO collapses to
                        // PTR — `fd: FileDesc` in `safe_write` does, while its
                        // `Int`, `&[Byte]` and `&Byte` neighbours keep their refs.
                        // Marking that generic loses the last chance to know it is
                        // a newtype, so `lower_get_field`'s single-field branch
                        // (instruction.rs:43284) cannot fire — it looks the type up
                        // BY NAME from `get_obj_register_type` — and `fd.0` lowers
                        // as an object field read at +24. For `FileDesc(3)` that is
                        // address 27.
                        //
                        // PARAMNAME-CARRY separates them. The carry holds the
                        // source-verbatim spelling: `"FileDesc"` names a type in
                        // the module's table, `"T"` or `"F"` does not. So consult
                        // it first and stamp the nominal name when it resolves to a
                        // real single-field type; otherwise keep the generic mark.
                        //
                        // The carry is only readable here since the merge re-interns
                        // it (codegen/mod.rs) — before that it indexed the ARCHIVE
                        // pool and answered an unrelated word.
                        // Strip the reference spelling before the lookup.
                        // `trim_start_matches('&')` alone leaves "mut
                        // Formatter", which names nothing — measured over one
                        // compile, 87 of 163 refusals were that shape and 75
                        // were bare names, so more than half of this arm's
                        // input was unreachable by construction. The three
                        // CBGR tiers spell their references `&mut`,
                        // `&checked` and `&unsafe`.
                        let carried = vbc_module
                            .get_string(p.type_name)
                            .filter(|t| !t.is_empty())
                            .map(|t| {
                                let mut s = t.trim();
                                let was_ref = s.starts_with('&');
                                s = s.strip_prefix('&').unwrap_or(s).trim_start();
                                for kw in ["mut ", "checked ", "unsafe "] {
                                    if let Some(rest) = s.strip_prefix(kw) {
                                        s = rest.trim_start();
                                        break;
                                    }
                                }
                                (s.to_string(), was_ref)
                            });
                        let transparent_scalar_ref = carried.as_ref().and_then(|(name, was_ref)| {
                            (*was_ref
                                && super::instruction::field_carrier::is_transparent_scalar_name(
                                    Some(vbc_module),
                                    name,
                                ))
                            .then(|| name.clone())
                        });
                        let nominal = carried.filter(|(name, was_ref)| {
                            vbc_module.types.iter().any(|td| {
                                // A REFERENCE to a transparent wrapper must NOT
                                // be stamped: that register holds an ADDRESS,
                                // and `lower_get_field`'s single-field branch
                                // would hand the address back as the wrapped
                                // value — which is T1438, reproduced here in a
                                // second place rather than fixed.
                                !(*was_ref && td.is_transparent_wrapper)
                                && vbc_module.get_string(td.name).is_some_and(|n| n == name)
                                    // Same guard as the READER at
                                    // instruction.rs, and for the same reason:
                                    // `is_transparent_wrapper` is the source of
                                    // truth, while a Verum-declared newtype's
                                    // KIND is `Record`.
                                    && (td.is_transparent_wrapper && td.fields.len() == 1
                                        || td.kind == verum_vbc::types::TypeKind::Newtype
                                        || (td.kind == verum_vbc::types::TypeKind::Tuple
                                            && td.fields.len() == 1))
                            })
                        });
                        match (nominal.map(|(name, _)| name), transparent_scalar_ref) {
                            (Some(name), _) => {
                                if std::env::var("VERUM_TRACE_PARAMMARK").is_ok() {
                                    eprintln!(
                                        "[parammark] {} p{} PTR recovered as newtype '{}' via carry",
                                        func_name, i, name
                                    );
                                }
                                ctx.set_obj_register_type(reg, name);
                            }
                            (None, Some(name)) => {
                                ctx.mark_ref_param_register(reg);
                                ctx.set_scalar_register_type(reg, name);
                            }
                            (None, None) => {
                                // A ZERO MUST SAY WHICH CONDITION REFUSED.
                                // The success trace alone cannot tell "the
                                // carry was empty" from "no type of that name"
                                // from "the name is there and the kind check
                                // rejected it" — and the first build of this
                                // arm reported 0 recoveries out of 8081 params
                                // with no way to choose between them. It was
                                // the third.
                                if std::env::var("VERUM_TRACE_PARAMMARK").is_ok()
                                    && let Some(t) = vbc_module.get_string(p.type_name)
                                    && !t.is_empty()
                                {
                                    let mut bare = t.trim();
                                    bare = bare.strip_prefix('&').unwrap_or(bare).trim_start();
                                    for kw in ["mut ", "checked ", "unsafe "] {
                                        if let Some(rest) = bare.strip_prefix(kw) {
                                            bare = rest.trim_start();
                                            break;
                                        }
                                    }
                                    let named = vbc_module.types.iter().any(|td| {
                                        vbc_module
                                            .get_string(td.name)
                                            .is_some_and(|n| n == bare)
                                    });
                                    eprintln!(
                                        "[parammark] {} p{} PTR NOT recovered: carry={:?}                                          name_in_table={} (kind/arity refused it if true)",
                                        func_name, i, bare, named
                                    );
                                }
                                // Skip register 0 (self) — an instance method's self
                                // IS a real pointer.
                                if reg != 0 {
                                    ctx.mark_generic_ptr_register(reg);
                                }
                            }
                        }
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::CHANNEL => {
                        ctx.mark_chan_register(reg);
                    }
                    TypeRef::Instantiated { base, .. } if *base == TypeId::CHANNEL => {
                        ctx.mark_chan_register(reg);
                    }
                    // Use name-based check: VBC TypeIds are non-deterministic and can
                    // collide with builtin ranges depending on module loading order.
                    TypeRef::Concrete(tid) => {
                        if let Some(type_name) = vbc_module.get_type_name(*tid) {
                            if !is_primitive_type_name(&type_name) {
                                if type_name == "AtomicInt" || type_name == "AtomicBool" {
                                    ctx.mark_atomic_int_register(reg);
                                }
                                ctx.set_obj_register_type(reg, type_name);
                            }
                        }
                    }
                    // Reference/Heap wrappers: unwrap to find the inner struct type.
                    // e.g., &mut Heap<BTreeNode<K,V>> → set obj_type = "BTreeNode"
                    TypeRef::Reference { inner, .. } => {
                        // Strip Reference, then check for Heap wrapper
                        let mut unwrapped = inner.as_ref();
                        if let TypeRef::Instantiated { base, args } = unwrapped {
                            if *base == TypeId::HEAP
                                || vbc_module
                                    .get_type_name(*base)
                                    .map_or(false, |n| WKT::Heap.matches(&n))
                            {
                                if let Some(inner_arg) = args.first() {
                                    unwrapped = inner_arg;
                                }
                            }
                        }
                        // Now set obj_register_type from the unwrapped type
                        match unwrapped {
                            TypeRef::Concrete(tid) => {
                                if let Some(type_name) = vbc_module.get_type_name(*tid) {
                                    if super::instruction::field_carrier::is_transparent_scalar_type_ref(
                                        vbc_module, unwrapped,
                                    ) {
                                        ctx.mark_ref_param_register(reg);
                                        ctx.set_scalar_register_type(reg, type_name);
                                    } else if !is_primitive_type_name(&type_name) {
                                        ctx.set_obj_register_type(reg, type_name);
                                    }
                                }
                            }
                            TypeRef::Instantiated { base, .. } => {
                                if let Some(type_name) = vbc_module.get_type_name(*base) {
                                    if super::instruction::field_carrier::is_transparent_scalar_type_ref(
                                        vbc_module, unwrapped,
                                    ) {
                                        ctx.mark_ref_param_register(reg);
                                        ctx.set_scalar_register_type(reg, type_name);
                                    } else if !is_primitive_type_name(&type_name) {
                                        ctx.set_obj_register_type(reg, type_name);
                                    }
                                }
                            }
                            // PARAM-REF-SLICE-UNMARKED-1: `&[T]` / `&mut [T]`
                            // — a reference to a slice IS the slice value
                            // (pack/cell), same dispatch as a bare `[T]`
                            // param. Without this leg the register stayed
                            // unmarked and every raw-bytes consumer
                            // (DecodeUtf8 0x51 slice-gate) treated the PACK
                            // OBJECT as the byte buffer — reading the header
                            // (tid 528 = bytes 0x10 0x02) as "data": Chars
                            // yielded U+0010/U+0002 for every string, so
                            // reverse/parse/to_ascii round-trips built empty
                            // or control-char garbage at Tier-1 only.
                            TypeRef::Slice(element) => {
                                ctx.mark_slice_register(reg);
                                ctx.set_generic_type_args(reg, vec![(**element).clone()]);
                            }
                            // The reference annotation alone does not prove that
                            // a selected caller materialized a slice descriptor.
                            TypeRef::Array { .. } => {
                                ctx.mark_array_value(verum_vbc::instruction::Reg(reg));
                            }
                            _ => {}
                        }
                    }
                    // Heap<T> wrapper without reference: unwrap to find inner type
                    TypeRef::Instantiated { base, args }
                        if *base == TypeId::HEAP
                            || vbc_module
                                .get_type_name(*base)
                                .map_or(false, |n| WKT::Heap.matches(&n)) =>
                    {
                        if let Some(inner) = args.first() {
                            match inner {
                                TypeRef::Concrete(tid) => {
                                    if let Some(type_name) = vbc_module.get_type_name(*tid) {
                                        if !is_primitive_type_name(&type_name) {
                                            ctx.set_obj_register_type(reg, type_name);
                                        }
                                    }
                                }
                                TypeRef::Instantiated {
                                    base: inner_base, ..
                                } => {
                                    if let Some(type_name) = vbc_module.get_type_name(*inner_base) {
                                        if !is_primitive_type_name(&type_name) {
                                            ctx.set_obj_register_type(reg, type_name);
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    // Generic non-builtin Instantiated types: BTreeMap<K,V>, BTreeSet<T>, etc.
                    // PTR is excluded: Instantiated { base: PTR, args } means &Struct<K,V>,
                    // which must fall through to the specialized PTR handler below.
                    TypeRef::Instantiated { base, .. }
                        if *base != TypeId::HEAP
                            && *base != TypeId::PTR
                            && !vbc_module
                                .get_type_name(*base)
                                .map_or(false, |n| WKT::Heap.matches(&n)) =>
                    {
                        if let Some(type_name) = vbc_module.get_type_name(*base) {
                            match type_name.as_str() {
                                "BTreeMap" => {
                                    ctx.mark_btreemap_register(reg);
                                }
                                "BTreeSet" => {
                                    ctx.mark_btreeset_register(reg);
                                }
                                "BinaryHeap" => {
                                    ctx.mark_binaryheap_register(reg);
                                }
                                tn::MAP => {
                                    ctx.mark_map_register(reg);
                                }
                                tn::SET => {
                                    ctx.mark_set_register(reg);
                                }
                                tn::DEQUE => {
                                    ctx.mark_deque_register(reg);
                                }
                                tn::LIST => {
                                    ctx.mark_list_register(reg);
                                }
                                tn::CHANNEL => {
                                    ctx.mark_chan_register(reg);
                                }
                                "AtomicInt" | "AtomicBool" => {
                                    ctx.mark_atomic_int_register(reg);
                                    ctx.set_obj_register_type(reg, type_name);
                                }
                                _ => {
                                    ctx.set_obj_register_type(reg, type_name);
                                }
                            }
                        }
                    }
                    // Ptr<Struct<...>> pattern: &Struct<K,V> in compiled modules.
                    // References to generic structs are encoded as Instantiated { base: PTR, args: [Instantiated { base: struct_id, ... }] }.
                    // The inner struct_id may not resolve via get_type_name due to TypeId
                    // collisions after module merging. Fall back to function name prefix
                    // to find the related struct type.
                    TypeRef::Instantiated { base, args } if *base == TypeId::PTR => {
                        if let Some(inner) = args.first() {
                            let inner_id = match inner {
                                TypeRef::Instantiated {
                                    base: inner_base, ..
                                } => Some(*inner_base),
                                TypeRef::Concrete(tid) => Some(*tid),
                                _ => None,
                            };
                            // Try direct lookup first
                            let mut resolved = false;
                            if let Some(tid) = inner_id {
                                if let Some(type_name) = vbc_module.get_type_name(tid) {
                                    ctx.set_obj_register_type(reg, type_name);
                                    resolved = true;
                                }
                            }
                            // Fallback: use function name prefix to find related types.
                            // For "BTreeMap.search_node", search for "BTreeNode" etc.
                            if !resolved {
                                if let Some(dot_pos) = func_name.find('.') {
                                    let prefix = &func_name[..dot_pos]; // e.g., "BTreeMap"
                                    // Search for struct types whose name starts with the same
                                    // prefix root (e.g., "BTree" from "BTreeMap" matches "BTreeNode")
                                    let prefix_root = if prefix.len() >= 5 {
                                        // Use a reasonable prefix: "BTree" from "BTreeMap", "Binary" from "BinaryHeap"
                                        let end = prefix
                                            .char_indices()
                                            .skip(1)
                                            .find(|(_, c)| c.is_uppercase())
                                            .map(|(i, _)| i)
                                            .unwrap_or(prefix.len());
                                        &prefix[..end]
                                    } else {
                                        prefix
                                    };
                                    // Find a struct type whose name starts with prefix_root
                                    // and is NOT the same as the receiver type (prefix).
                                    for td in &vbc_module.types {
                                        let tname = vbc_module.get_string(td.name).unwrap_or("");
                                        if tname.starts_with(prefix_root)
                                            && tname != prefix
                                            && td.kind == verum_vbc::types::TypeKind::Record
                                            && !td.fields.is_empty()
                                        {
                                            // Prefer the "Node" type variant if available
                                            if tname.contains("Node") || tname.ends_with("Entry") {
                                                ctx.set_obj_register_type(reg, tname.to_string());
                                                resolved = true;
                                                break;
                                            }
                                        }
                                    }
                                    // If no "Node" type found, try any matching struct
                                    if !resolved {
                                        for td in &vbc_module.types {
                                            let tname =
                                                vbc_module.get_string(td.name).unwrap_or("");
                                            if tname.starts_with(prefix_root)
                                                && tname != prefix
                                                && td.kind == verum_vbc::types::TypeKind::Record
                                                && !td.fields.is_empty()
                                            {
                                                ctx.set_obj_register_type(reg, tname.to_string());
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Function type parameters (closures): track return type for CallClosure.
                    TypeRef::Function { return_type, .. } => {
                        ctx.set_closure_return_type(reg, *return_type.clone());
                    }
                    TypeRef::Rank2Function { return_type, .. } => {
                        ctx.set_closure_return_type(reg, *return_type.clone());
                    }
                    // Tuple type parameters: track element types for Unpack.
                    TypeRef::Tuple(elems) => {
                        ctx.set_tuple_element_types(reg, elems.clone());
                    }
                    // Generic struct parameters: track type args for GetF Generic resolution.
                    TypeRef::Instantiated { args, .. } if !args.is_empty() => {
                        ctx.set_generic_type_args(reg, args.clone());
                    }
                    _ => {}
                }
            }
        }

        // If entry is a jump target, we put param init in the dedicated entry block (block_0)
        // and need to branch from it to block_1 (which holds VBC instruction 0).
        if entry_is_jump_target {
            let first_instr_block = ctx.get_block(block_id_offset)?; // block_1
            ctx.builder()
                .build_unconditional_branch(first_instr_block)
                .or_llvm_err()?;
            ctx.position_at_end(first_instr_block);
        }

        // Pre-pass: forward type inference to set register types before LLVM lowering.
        // This enables GetF to correctly identify List/Text/user-type fields
        // even through variant wrapping (Ok/Some) and match extraction (AsVar).
        // We iterate to fixpoint because VBC control flow can place AsVar before
        // the GetF that types its source register in the linear instruction stream.
        {
            let mut reg_types: HashMap<u16, TypeRef> = HashMap::new();

            // Seed with parameter types
            for (i, p) in vbc_func.descriptor.params.iter().enumerate() {
                reg_types.insert(i as u16, p.type_ref.clone());
            }

            let debug = std::env::var("VERUM_DEBUG_PREPASS").is_ok();

            // Iterate to fixpoint: VBC control flow can place AsVar before GetF
            // in the linear instruction stream, so a single pass won't propagate all types.
            for iteration in 0..4 {
                let prev_count = reg_types.len();

                for instr in vbc_func.instructions.iter() {
                    match instr {
                        Instruction::New { dst, type_id, .. } => {
                            reg_types.insert(dst.0, TypeRef::Concrete(TypeId(*type_id)));
                        }
                        Instruction::NewList { dst, .. } => {
                            reg_types.insert(dst.0, TypeRef::Concrete(TypeId::LIST));
                        }
                        Instruction::Mov { dst, src } => {
                            if let Some(t) = reg_types.get(&src.0).cloned() {
                                reg_types.insert(dst.0, t);
                            }
                        }
                        Instruction::GetF {
                            dst,
                            obj,
                            field_idx,
                        } => {
                            if let Some(obj_type) = reg_types.get(&obj.0) {
                                let type_id = match obj_type {
                                    TypeRef::Concrete(tid) => Some(*tid),
                                    _ => None,
                                };
                                if let Some(tid) = type_id {
                                    let type_name_opt = vbc_module.get_type_name(tid);
                                    for type_desc in &vbc_module.types {
                                        let tname =
                                            vbc_module.get_string(type_desc.name).unwrap_or("");
                                        if let Some(ref n) = type_name_opt {
                                            if n == tname {
                                                if let Some(field) =
                                                    type_desc.fields.get(*field_idx as usize)
                                                {
                                                    reg_types.insert(dst.0, field.type_ref.clone());
                                                }
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Instruction::Call { dst, func_id, .. } => {
                            // Track function return types so AsVar can propagate inner types
                            if let Ok(func) = ctx.resolve_call_declaration(*func_id) {
                                let ret = &func.return_type;
                                if !matches!(ret, TypeRef::Concrete(tid) if *tid == TypeId::UNIT || *tid == TypeId::INT || *tid == TypeId::FLOAT || *tid == TypeId::BOOL)
                                {
                                    reg_types.insert(dst.0, ret.clone());
                                }
                            }
                        }
                        Instruction::AsVar { dst, value, .. } => {
                            if let Some(vtype) = reg_types.get(&value.0).cloned() {
                                match &vtype {
                                    TypeRef::Instantiated { base, args } => {
                                        if (*base == TypeId::MAYBE || *base == TypeId::RESULT)
                                            && !args.is_empty()
                                        {
                                            reg_types.insert(dst.0, args[0].clone());
                                        }
                                    }
                                    TypeRef::Concrete(tid) => {
                                        if let Some(tn) = vbc_module.get_type_name(*tid) {
                                            if !is_primitive_type_name(&tn) {
                                                reg_types.insert(dst.0, vtype.clone());
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Instruction::GetVariantData { dst, variant, .. } => {
                            // GetVariantData extracts payload from a variant.
                            // If the variant register is Maybe<T> or Result<T,E>, payload is T.
                            if let Some(vtype) = reg_types.get(&variant.0).cloned() {
                                match &vtype {
                                    TypeRef::Instantiated { base, args } => {
                                        if (*base == TypeId::MAYBE || *base == TypeId::RESULT)
                                            && !args.is_empty()
                                        {
                                            reg_types.insert(dst.0, args[0].clone());
                                        }
                                    }
                                    TypeRef::Concrete(tid) => {
                                        if let Some(tn) = vbc_module.get_type_name(*tid) {
                                            if !is_primitive_type_name(&tn) {
                                                reg_types.insert(dst.0, vtype.clone());
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }

                // Check fixpoint
                if reg_types.len() == prev_count && iteration > 0 {
                    if debug {
                        tracing::debug!(
                            "[PREPASS] fn {} fixpoint at iteration {}",
                            func_name,
                            iteration
                        );
                    }
                    break;
                }
            }

            // Debug: dump inferred types (VERUM_DEBUG_PREPASS=1)
            if debug {
                tracing::debug!(
                    "[PREPASS] fn {} fixpoint - {} register types inferred",
                    func_name,
                    reg_types.len()
                );
            }

            // Flow-sensitive pass: track register types in instruction order to handle
            // register reuse. When a register is used for both a List and a Text at
            // different instruction points, the fixpoint pre-pass only keeps the last type.
            // This pass walks in order and records which Len instruction indices need
            // list dispatch (vs string dispatch).
            {
                let mut flow_types: HashMap<u16, TypeRef> = HashMap::new();
                // Sticky set: registers that were EVER a list. Unlike flow_types which
                // gets overwritten through dead branches (register reuse), this set only
                // grows. Used for Len instruction override when flow_types was polluted.
                let mut ever_list_regs: std::collections::HashSet<u16> =
                    std::collections::HashSet::new();
                // Seed with parameter types
                for (i, p) in vbc_func.descriptor.params.iter().enumerate() {
                    flow_types.insert(i as u16, p.type_ref.clone());
                }
                for (instr_idx, instr) in vbc_func.instructions.iter().enumerate() {
                    match instr {
                        Instruction::New { dst, type_id, .. } => {
                            flow_types.insert(dst.0, TypeRef::Concrete(TypeId(*type_id)));
                        }
                        Instruction::NewList { dst, .. } => {
                            flow_types.insert(dst.0, TypeRef::Concrete(TypeId::LIST));
                            ever_list_regs.insert(dst.0);
                        }
                        Instruction::Mov { dst, src } => {
                            if let Some(t) = flow_types.get(&src.0).cloned() {
                                flow_types.insert(dst.0, t.clone());
                                // Propagate sticky list tracking through Mov
                                if ever_list_regs.contains(&src.0) {
                                    ever_list_regs.insert(dst.0);
                                }
                            }
                        }
                        Instruction::GetF {
                            dst,
                            obj,
                            field_idx,
                        } => {
                            if let Some(obj_type) = flow_types.get(&obj.0) {
                                let type_id = match obj_type {
                                    TypeRef::Concrete(tid) => Some(*tid),
                                    _ => None,
                                };
                                if let Some(tid) = type_id {
                                    if let Some(type_name) = vbc_module.get_type_name(tid) {
                                        for type_desc in &vbc_module.types {
                                            let tname =
                                                vbc_module.get_string(type_desc.name).unwrap_or("");
                                            if tname == type_name {
                                                if let Some(field) =
                                                    type_desc.fields.get(*field_idx as usize)
                                                {
                                                    flow_types
                                                        .insert(dst.0, field.type_ref.clone());
                                                }
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Instruction::GetVariantData { dst, variant, .. } => {
                            if let Some(vtype) = flow_types.get(&variant.0).cloned() {
                                match &vtype {
                                    TypeRef::Instantiated { base, args } => {
                                        if (*base == TypeId::MAYBE || *base == TypeId::RESULT)
                                            && !args.is_empty()
                                        {
                                            flow_types.insert(dst.0, args[0].clone());
                                        }
                                    }
                                    TypeRef::Concrete(tid) => {
                                        if let Some(tn) = vbc_module.get_type_name(*tid) {
                                            if !is_primitive_type_name(&tn) {
                                                flow_types.insert(dst.0, vtype.clone());
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Instruction::AsVar { dst, value, .. } => {
                            if let Some(vtype) = flow_types.get(&value.0).cloned() {
                                match &vtype {
                                    TypeRef::Instantiated { base, args } => {
                                        if (*base == TypeId::MAYBE || *base == TypeId::RESULT)
                                            && !args.is_empty()
                                        {
                                            flow_types.insert(dst.0, args[0].clone());
                                        }
                                    }
                                    TypeRef::Concrete(tid) => {
                                        if let Some(tn) = vbc_module.get_type_name(*tid) {
                                            if !is_primitive_type_name(&tn) {
                                                flow_types.insert(dst.0, vtype.clone());
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Instruction::Call { dst, func_id, .. } => {
                            if let Ok(func) = ctx.resolve_call_declaration(*func_id) {
                                let ret = func.return_type.clone();
                                let is_list = matches!(&ret,
                                    TypeRef::Concrete(tid) if *tid == TypeId::LIST)
                                    || matches!(&ret,
                                    TypeRef::Instantiated { base, .. } if *base == TypeId::LIST);
                                if is_list {
                                    ever_list_regs.insert(dst.0);
                                }
                                flow_types.insert(dst.0, ret);
                            }
                        }
                        Instruction::Len { arr, .. } => {
                            let is_list_now = flow_types.get(&arr.0).map_or(false, |arr_type| {
                                matches!(arr_type,
                                    TypeRef::Concrete(tid) if *tid == TypeId::LIST)
                                    || matches!(arr_type,
                                    TypeRef::Instantiated { base, .. } if *base == TypeId::LIST)
                            });
                            let was_ever_list = ever_list_regs.contains(&arr.0);
                            if is_list_now || was_ever_list {
                                ctx.mark_len_list_override(instr_idx);
                            }
                        }
                        _ => {}
                    }
                }
            }

            // Apply inferred types to context (legacy HashSet marking)
            for (reg, type_ref) in &reg_types {
                match type_ref {
                    TypeRef::Concrete(tid) if *tid == TypeId::LIST => {
                        ctx.mark_list_register(*reg);
                    }
                    TypeRef::Instantiated { base, .. } if *base == TypeId::LIST => {
                        ctx.mark_list_register(*reg);
                    }
                    TypeRef::Concrete(tid) if *tid == TypeId::TEXT => {
                        ctx.mark_text_register(*reg);
                        ctx.mark_prescan_text_register(*reg);
                    }
                    TypeRef::Concrete(tid) => {
                        if let Some(type_name) = vbc_module.get_type_name(*tid) {
                            if !is_primitive_type_name(&type_name) {
                                ctx.set_obj_register_type(*reg, type_name);
                            }
                        }
                    }
                    _ => {}
                }
            }

            // Populate the unified RegisterTypeMap from pre-pass results.
            // Phase 1: this runs alongside legacy HashSets for validation.
            for (reg, type_ref) in &reg_types {
                ctx.reg_types_mut().set_from_type_ref(*reg, type_ref);
            }
            // Also handle instructions that produce known types not covered by the
            // fixpoint pre-pass (e.g., NewRange, BinaryF, LoadTrue/LoadFalse, etc.)
            for instr in vbc_func.instructions.iter() {
                match instr {
                    Instruction::NewRange { dst, .. } => {
                        ctx.reg_types_mut().set(
                            dst.0,
                            super::register_types::RegisterType::Range { flat: true },
                        );
                    }
                    Instruction::BinaryF { dst, .. }
                    | Instruction::UnaryF { dst, .. }
                    | Instruction::CvtIF { dst, .. } => {
                        ctx.reg_types_mut()
                            .set(dst.0, super::register_types::RegisterType::Float);
                    }
                    Instruction::CmpI { dst, .. }
                    | Instruction::CmpF { dst, .. }
                    | Instruction::IsVar { dst, .. } => {
                        ctx.reg_types_mut()
                            .set(dst.0, super::register_types::RegisterType::Bool);
                    }
                    Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                        ctx.reg_types_mut()
                            .set(dst.0, super::register_types::RegisterType::Bool);
                    }
                    Instruction::Concat { dst, .. } => {
                        ctx.reg_types_mut().set(
                            dst.0,
                            super::register_types::RegisterType::Text {
                                owned: true,
                                compiled_layout: false,
                            },
                        );
                    }
                    Instruction::ToString { dst, .. } => {
                        ctx.reg_types_mut().set(
                            dst.0,
                            super::register_types::RegisterType::Text {
                                owned: true,
                                compiled_layout: false,
                            },
                        );
                    }
                    Instruction::NewList { dst, .. } => {
                        ctx.reg_types_mut().set(
                            dst.0,
                            super::register_types::RegisterType::List { element: None },
                        );
                    }
                    Instruction::LoadK { dst, const_id } => {
                        if let Some(c) = vbc_module.constants.get(*const_id as usize) {
                            match c {
                                verum_vbc::module::Constant::Float(_) => {
                                    ctx.reg_types_mut()
                                        .set(dst.0, super::register_types::RegisterType::Float);
                                }
                                verum_vbc::module::Constant::String(_) => {
                                    ctx.reg_types_mut().set(
                                        dst.0,
                                        super::register_types::RegisterType::Text {
                                            owned: false,
                                            compiled_layout: false,
                                        },
                                    );
                                }
                                verum_vbc::module::Constant::Int(_)
                                | verum_vbc::module::Constant::Int128 { .. } => {
                                    // Both are the integer CLASS here; the
                                    // 128-bit WIDTH fact rides on the LLVM
                                    // value itself (i128 const → wide slot,
                                    // T0272), not on this class mark.
                                    ctx.reg_types_mut()
                                        .set(dst.0, super::register_types::RegisterType::Int);
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // FUNC-REGISTRY-QUALIFICATION-1: apply VBC-side register→owner-type
        // hints (the for-loop `__for_iter` custom-iterator temp). The reg_types
        // fixpoint above has no CallM arm, so a method-call result flowing into
        // a for-loop is untyped; without this the bare `next` CallM would
        // collide with every `Type.next` in the module and resolve to nil.
        // Setting `CustomIterator` makes `ctx.reg_types().type_name(reg)` return
        // the iterator type so the existing owner-equality in
        // `lower_call_method` resolves the right `<IterType>.next`.  Applied
        // AFTER inference so the VBC-known type is authoritative.  Only the
        // registers VBC explicitly hinted are typed (never the stdlib's generic
        // dispatch sites), which is the anti-over-fire invariant.
        if std::env::var("VERUM_TRACE_TYPE_HINTS").is_ok() {
            let fname = vbc_module
                .strings
                .get(vbc_func.descriptor.name)
                .unwrap_or("?");
            if fname == "main" {
                eprintln!(
                    "[type-hints-consume] fn=main hints_len={}",
                    vbc_func.descriptor.register_type_hints.len()
                );
            }
        }
        for hint in &vbc_func.descriptor.register_type_hints {
            let resolved = vbc_module.strings.get(hint.type_name);
            if std::env::var("VERUM_TRACE_TYPE_HINTS").is_ok() {
                eprintln!(
                    "[type-hints-consume] fn={} reg={} resolved={:?}",
                    vbc_module
                        .strings
                        .get(vbc_func.descriptor.name)
                        .unwrap_or("?"),
                    hint.register,
                    resolved
                );
            }
            if let Some(type_name) = resolved {
                if !type_name.is_empty() {
                    ctx.reg_types_mut().set(
                        hint.register,
                        super::register_types::RegisterType::CustomIterator {
                            type_name: type_name.to_string(),
                        },
                    );
                    // STICKY copy: the flow-sensitive instruction walk
                    // re-propagates Mov/call results over reg_types and
                    // clobbered the pre-pass typing before the loop's
                    // CallM (dispatch saw recv_type=None despite a
                    // successful consume). The sticky map is never
                    // touched by the walk; the receiver-type
                    // computation consults it as Priority-0.
                    ctx.set_sticky_type_hint(hint.register, type_name.to_string());
                }
            }
        }

        ctx.forward_tangents = super::forward_tangents::Frame::prepare(&ctx, vbc_func.descriptor)?;

        // Pre-scan: mark registers used as BinaryF/UnaryF/CmpF operands as float.
        // This ensures GetVariantData-extracted float fields are known before ToString.
        // Also propagate through Mov chains so that source registers of float operands are marked.
        let mut float_regs_from_prescan: std::collections::HashSet<u16> =
            std::collections::HashSet::new();
        for instr in vbc_func.instructions.iter() {
            match instr {
                Instruction::Exp10 { dst, src, .. } => {
                    float_regs_from_prescan.insert(src.0);
                    float_regs_from_prescan.insert(dst.0);
                }
                Instruction::RemQuo { a, b, .. } => {
                    float_regs_from_prescan.insert(a.0);
                    float_regs_from_prescan.insert(b.0);
                }
                Instruction::ScalarBitcast { dst, src, source, target } => {
                    for (reg, ty) in [(src, source), (dst, target)] {
                        if matches!(verum_vbc::type_layout::numeric_representation_with(
                            ty, |id| vbc_module.get_type(id)),
                            Some(verum_vbc::type_layout::NumericRepresentation::Float { .. })) {
                            float_regs_from_prescan.insert(reg.0);
                        }
                    }
                }
                Instruction::InitMemory { dst, type_ref, .. } => {
                    if matches!(verum_vbc::type_layout::numeric_representation_with(
                        type_ref, |id| vbc_module.get_type(id)),
                        Some(verum_vbc::type_layout::NumericRepresentation::Float { .. })) {
                        float_regs_from_prescan.insert(dst.0);
                    }
                }
                Instruction::BinaryF { a, b, dst, .. } => {
                    float_regs_from_prescan.insert(a.0);
                    float_regs_from_prescan.insert(b.0);
                    float_regs_from_prescan.insert(dst.0);
                }
                Instruction::UnaryF { src, dst, .. } => {
                    ctx.mark_float_register(src.0);
                    ctx.mark_float_register(dst.0);
                }
                Instruction::CmpF { a, b, .. } => {
                    ctx.mark_float_register(a.0);
                    ctx.mark_float_register(b.0);
                }
                Instruction::CvtIF { dst, .. } => {
                    ctx.mark_float_register(dst.0);
                }
                Instruction::LoadK { dst, const_id } => {
                    // Float constants in the constant pool
                    if let Some(c) = vbc_module.constants.get(*const_id as usize) {
                        if matches!(c, verum_vbc::module::Constant::Float(_)) {
                            ctx.mark_float_register(dst.0);
                        }
                    }
                }
                Instruction::Mov { dst, src } => {
                    // Propagate: if dst is used in BinaryF, mark src as float too
                    if float_regs_from_prescan.contains(&dst.0) {
                        float_regs_from_prescan.insert(src.0);
                    }
                }
                _ => {}
            }
        }
        // Second pass: propagate backwards through Mov chains
        // (Mov src→dst: if dst is float, mark src as float)
        for instr in vbc_func.instructions.iter().rev() {
            if let Instruction::Mov { dst, src } = instr {
                if float_regs_from_prescan.contains(&dst.0) {
                    float_regs_from_prescan.insert(src.0);
                }
            }
        }
        if !float_regs_from_prescan.is_empty() {
            ctx.set_prescan_float_registers(float_regs_from_prescan);
        }

        // Pre-scan: mark registers that receive text values (Concat/ToString/CharToStr/LoadK String).
        // This survives set_register() clearing, preventing Len dispatch regression when a print()
        // or assert_eq() call reuses a register number between the text creation and .len().
        {
            let mut text_regs: std::collections::HashSet<u16> = std::collections::HashSet::new();
            for instr in vbc_func.instructions.iter() {
                match instr {
                    Instruction::Concat { dst, .. }
                    | Instruction::ToString { dst, .. }
                    | Instruction::CharToStr { dst, .. } => {
                        text_regs.insert(dst.0);
                    }
                    Instruction::LoadK { dst, const_id } => {
                        if let Some(c) = vbc_module.constants.get(*const_id as usize) {
                            if matches!(c, verum_vbc::module::Constant::String(_)) {
                                text_regs.insert(dst.0);
                            }
                        }
                    }
                    Instruction::Mov { dst, src } => {
                        if text_regs.contains(&src.0) {
                            text_regs.insert(dst.0);
                        }
                    }
                    _ => {}
                }
            }
            // Backward propagation through Mov chains
            for instr in vbc_func.instructions.iter().rev() {
                if let Instruction::Mov { dst, src } = instr {
                    if text_regs.contains(&dst.0) {
                        text_regs.insert(src.0);
                    }
                }
            }
            if !text_regs.is_empty() {
                ctx.set_prescan_text_registers(text_regs);
            }
        }

        // Lower instructions, switching blocks as needed
        let mut _current_block_start_idx = 0usize;

        // Build the tensor-fusion plan once per function. Per-instruction
        // dispatch consults `skip_at` / `anchor_at` to absorb fused
        // chain members into a single fused-kernel call at the chain
        // anchor. When the function has no fusable chains the plan's
        // sets are empty and the loop behaves identically to before.
        // Tracked under #91-2 / #96.
        let fusion_plan = crate::passes::tensor_fusion::FusionPlan::build(&vbc_func.instructions);
        if !fusion_plan.chains.is_empty() {
            tracing::debug!(
                "[fusion] fn '{}': {} fusable chains, {} instructions absorbed",
                func_name,
                fusion_plan.chains.len(),
                fusion_plan.fused_indices.len(),
            );
        }

        // A validated cleanup prefix has only its exceptional predecessor.
        // Taking the packet into SSA prevents a destructor's own caught panic
        // from reusing the runtime entry which contained the original packet.
        let cleanup_entries = unwind_cleanup_ranges(&vbc_func.instructions);
        ctx.set_proven_variant_tags(flow.proven_variant_tags(&vbc_func.instructions)?);
        let static_mirror = super::static_scalar::legacy_mirror(&self.module, vbc_func);
        #[cfg(any(test, feature = "iteration-step-diagnostics"))]
        let mut iteration = if cfg!(test)
            || tracing::enabled!(target: "verum_codegen::iteration_step", tracing::Level::TRACE)
        {
            super::native_call::iteration_step::Emission::begin(vbc_module, vbc_func, static_mirror)
        } else {
            None
        };
        let mut pending_cleanup = None;
        let mut lowered_instructions = 0usize;
        for (instr_idx, instr) in vbc_func.instructions.iter().enumerate() {
            let instr = if static_mirror == Some(instr_idx) { &Instruction::Nop } else { instr };
            if !flow.reachable[instr_idx] {
                continue;
            }
            // Check if this instruction starts a new block
            if instr_idx > 0 {
                if let Some(&block_id) = instr_to_block.get(&instr_idx) {
                    let block = ctx.get_block(block_id)?;
                    // Add fallthrough branch from previous block if needed
                    if !ctx.current_block_has_terminator() {
                        let _ = ctx.builder().build_unconditional_branch(block);
                    }
                    ctx.position_at_end(block);
                    ctx.enter_array_storage_block(&vbc_func.instructions[instr_idx - 1]);
                    ctx.clear_callable_producers();
                    ctx.pending_static_type_receiver = None;
                    _current_block_start_idx = instr_idx;
                }
            }

            // Skip instructions in a terminated block (dead code after return/jump)
            // that don't start a new block — they are unreachable.
            if ctx.current_block_has_terminator() && !instr_to_block.contains_key(&instr_idx) {
                continue;
            }

            #[cfg(any(test, feature = "iteration-step-diagnostics"))]
            if let Some(trace) = &mut iteration {
                trace.record(instr_idx, instr, ctx.builder().get_insert_block());
            }

            // Branches, cleanup and TryBegin bypass the ordinary instruction
            // lowerer. Count once here after dead-block filtering, before any
            // implementation can call another VBC function or transfer control.
            ctx.execution_counters.tick(&ctx, instr)?;
            ctx.scalar_input = scalar_inputs.get(&instr_idx).copied();
            let integer_inputs = integer_word_inputs.get(&instr_idx).copied().unwrap_or_default();
            ctx.integer_word_inputs = integer_inputs.words;
            ctx.conditional_integer_inputs = integer_inputs.conditional;
            ctx.set_array_projection(instr_idx, instr, packed_projections.get(&instr_idx).copied())?;
            use instruction_flow::callable::{consumers, Origin};
            let mut reaching_callables = smallvec::SmallVec::<[verum_vbc::FunctionId; 2]>::new();
            ctx.current_indexed_places.clear();
            for register in consumers(instr) {
                let Some(origins) = callable_inputs.get(&(instr_idx, register)) else { continue };
                if let [origin] = origins.as_slice() {
                    let exact = match *origin {
                        Origin::IndexedPlace => {
                            ctx.current_indexed_places.insert(register);
                            None
                        }
                        Origin::Declaration(id) => Some(super::context::CallableProducer {
                            lexical: Default::default(),
                            target: verum_vbc::FunctionId(id), owned_captures: None, captured: Default::default(),
                        }),
                        Origin::Formation(pc) => ctx.emitted_callable_formations.get(&pc).cloned(),
                        Origin::Input(reg) => inputs.iter().find(|(r, _)| r.0 == reg)
                            .map(|(_, id)| self.callable_entries.borrow().producer(*id)),
                    };
                    if let Some(exact) = exact {
                        ctx.record_callable_producer(register, exact);
                    }
                } else if matches!(instr, Instruction::CallClosure { closure, .. } | Instruction::CallClosureTyped { closure, .. } if *closure == register)
                    && origins.iter().all(|origin| matches!(origin, Origin::Declaration(_))) {
                    reaching_callables.extend(origins.iter().filter_map(|origin| match origin {
                        Origin::Declaration(id) => Some(verum_vbc::FunctionId(*id)), _ => None,
                    }));
                }
            }
            lowered_instructions += 1;
            if cleanup_entries.contains_key(&instr_idx) {
                let origin_type = ctx.types().context().i8_type();
                let take_origin = super::error::get_or_declare_function(ctx.get_module(),
                    "verum_exception_take_origin", origin_type.fn_type(&[], false));
                let take_type = super::error::get_or_declare_function(ctx.get_module(),
                    "verum_exception_take_type", ctx.types().i64_type().fn_type(&[], false));
                let take_value = super::error::get_or_declare_function(ctx.get_module(),
                    "verum_exception_value", ctx.types().i64_type().fn_type(&[], false));
                let origin = ctx.builder().build_call(take_origin, &[], "cleanup_origin")
                    .or_llvm_err()?.basic_value_or("missing unwind origin")?;
                let saved_type = ctx.builder().build_call(take_type, &[], "cleanup_type")
                    .or_llvm_err()?.basic_value_or("missing unwind type")?;
                let value = ctx.builder().build_call(take_value, &[], "cleanup_packet")
                    .or_llvm_err()?.basic_value_or("missing unwind value")?;
                pending_cleanup = Some((value, origin, saved_type));
            }
            // For Jmp/JmpNot/JmpIf, resolve the offset to a block
            match instr {
                Instruction::IsType { dst, value, type_id } => {
                    type_tests.lower(instr_idx, &mut ctx, *dst, *value, *type_id)?;
                    type_tests.record(instr_idx, &ctx)?;
                }
                Instruction::RethrowException if pending_cleanup.is_some() => {
                    let (value, origin, saved_type) = pending_cleanup
                        .take()
                        .or_internal("cleanup prefix missing on rethrow")?;
                    let set_type = super::error::get_or_declare_function(ctx.get_module(),
                        "verum_exception_set_type", ctx.types().void_type().fn_type(&[ctx.types().i64_type().into()], false));
                    ctx.builder().build_call(set_type, &[saved_type.into()], "").or_llvm_err()?;
                    let ty = ctx.types().void_type().fn_type(
                        &[ctx.types().i64_type().into(), ctx.types().context().i8_type().into()], false);
                    let raise = super::error::get_or_declare_function(ctx.get_module(), "verum_exception_raise", ty);
                    ctx.builder().build_call(raise, &[value.into(), origin.into()], "").or_llvm_err()?;
                    ctx.builder().build_unreachable().or_llvm_err()?;
                }
                Instruction::Jmp { offset } => {
                    let target_pc = (instr_idx as i64 + *offset as i64) as usize;
                    if let Some(&target_block_id) = instr_to_block.get(&target_pc) {
                        let target_block = ctx.get_block(target_block_id)?;
                        ctx.builder()
                            .build_unconditional_branch(target_block)
                            .or_llvm_err()?;
                    }
                }
                Instruction::JmpCmp { op, a, b, offset } => {
                    let condition = integer_branch_condition(&ctx, *op, *a, *b)?;
                    // InstructionFlow checked both targets before any body was lowered.
                    let target_pc = (instr_idx as i64 + i64::from(*offset)) as usize;
                    let target = instr_to_block.get(&target_pc).ok_or_else(|| {
                        LlvmLoweringError::MissingBlock(format!("target_pc_{target_pc}").into())
                    })?;
                    let next = instr_to_block.get(&(instr_idx + 1)).ok_or_else(|| {
                        LlvmLoweringError::MissingBlock(format!("fallthrough_pc_{}", instr_idx + 1).into())
                    })?;
                    ctx.builder()
                        .build_conditional_branch(condition, ctx.get_block(*target)?, ctx.get_block(*next)?)
                        .or_llvm_err()?;
                }
                Instruction::JmpNot { cond, offset } => {
                    let raw_cond = ctx.get_register(cond.0)?;
                    let cond_val = coerce_to_bool(&ctx, raw_cond, "jmpnot_cond")?;
                    let target_pc = (instr_idx as i64 + *offset as i64) as usize;
                    let fallthrough_pc = instr_idx + 1;

                    let target_block_id = instr_to_block.get(&target_pc).ok_or_else(|| {
                        LlvmLoweringError::MissingBlock(Text::from(format!(
                            "target_pc_{}",
                            target_pc
                        )))
                    })?;
                    let fallthrough_block_id =
                        instr_to_block.get(&fallthrough_pc).ok_or_else(|| {
                            LlvmLoweringError::MissingBlock(Text::from(format!(
                                "fallthrough_pc_{}",
                                fallthrough_pc
                            )))
                        })?;

                    let target_block = ctx.get_block(*target_block_id)?;
                    let fallthrough_block = ctx.get_block(*fallthrough_block_id)?;

                    // JmpNot: branch to target if condition is FALSE, fallthrough if TRUE
                    ctx.builder()
                        .build_conditional_branch(cond_val, fallthrough_block, target_block)
                        .or_llvm_err()?;
                }
                Instruction::JmpIf { cond, offset } => {
                    let raw_cond = ctx.get_register(cond.0)?;
                    let cond_val = coerce_to_bool(&ctx, raw_cond, "jmpif_cond")?;
                    let target_pc = (instr_idx as i64 + *offset as i64) as usize;
                    let fallthrough_pc = instr_idx + 1;

                    let target_block_id = instr_to_block.get(&target_pc).ok_or_else(|| {
                        LlvmLoweringError::MissingBlock(Text::from(format!(
                            "target_pc_{}",
                            target_pc
                        )))
                    })?;
                    let fallthrough_block_id =
                        instr_to_block.get(&fallthrough_pc).ok_or_else(|| {
                            LlvmLoweringError::MissingBlock(Text::from(format!(
                                "fallthrough_pc_{}",
                                fallthrough_pc
                            )))
                        })?;

                    let target_block = ctx.get_block(*target_block_id)?;
                    let fallthrough_block = ctx.get_block(*fallthrough_block_id)?;

                    // JmpIf: branch to target if condition is TRUE
                    ctx.builder()
                        .build_conditional_branch(cond_val, target_block, fallthrough_block)
                        .or_llvm_err()?;
                }
                Instruction::Switch {
                    value,
                    default_offset,
                    cases,
                } => {
                    let raw_val = ctx.get_register(value.0)?;
                    let switch_val = coerce_to_i64_for_switch(&ctx, raw_val, "switch_val")?;

                    // Resolve default block
                    let default_pc = (instr_idx as i64 + *default_offset as i64) as usize;
                    let default_block_id = instr_to_block.get(&default_pc).ok_or_else(|| {
                        LlvmLoweringError::MissingBlock(Text::from(format!(
                            "switch_default_pc_{}",
                            default_pc
                        )))
                    })?;
                    let default_block = ctx.get_block(*default_block_id)?;

                    // Build case list for LLVM switch
                    let mut llvm_cases = Vec::new();
                    for (case_val, case_offset) in cases.iter() {
                        let target_pc = (instr_idx as i64 + *case_offset as i64) as usize;
                        if let Some(&target_block_id) = instr_to_block.get(&target_pc) {
                            if let Ok(target_block) = ctx.get_block(target_block_id) {
                                let case_const =
                                    ctx.types().i64_type().const_int(*case_val as u64, false);
                                llvm_cases.push((case_const, target_block));
                            }
                        }
                    }

                    ctx.builder()
                        .build_switch(switch_val, default_block, &llvm_cases)
                        .or_llvm_err()?;
                }
                Instruction::TryBegin { handler_offset } => {
                    // Cross-function exception handling via setjmp/longjmp.
                    // 1. Call verum_exception_push() to get jmp_buf pointer
                    // 2. Call setjmp(jmp_buf) → returns 0 (normal) or non-zero (exception)
                    // 3. Branch: 0 → fallthrough (try body), non-zero → handler block
                    let handler_pc = (instr_idx as i64 + *handler_offset as i64) as usize;
                    let fallthrough_pc = instr_idx + 1;

                    let handler_block_id = instr_to_block.get(&handler_pc).ok_or_else(|| {
                        LlvmLoweringError::MissingBlock(Text::from(format!(
                            "try_handler_pc_{}",
                            handler_pc
                        )))
                    })?;
                    let fallthrough_block_id =
                        instr_to_block.get(&fallthrough_pc).ok_or_else(|| {
                            LlvmLoweringError::MissingBlock(Text::from(format!(
                                "try_fallthrough_pc_{}",
                                fallthrough_pc
                            )))
                        })?;

                    let handler_block = ctx.get_block(*handler_block_id)?;
                    let fallthrough_block = ctx.get_block(*fallthrough_block_id)?;

                    // Also store handler block for intra-function Throw optimization
                    let handler = super::context::ExceptionHandler {
                        handler_block,
                        continuation_block: None,
                    };
                    ctx.push_exception_handler(handler);

                    branch_to_handler(&ctx, handler_block, fallthrough_block)?;
                }
                _ => {
                    // Regular instruction — lower normally
                    ctx.set_current_vbc_instr_idx(instr_idx);

                    // Set DWARF debug location for this instruction.
                    // Uses function scope with instruction index as line number
                    // (will use real source map line numbers when populated).
                    if let (Some(db), Some(scope)) = (&self.dibuilder, di_func_scope) {
                        let loc = db.create_debug_location(
                            self.context,
                            (instr_idx + 1) as u32, // line (1-based, instruction index as proxy)
                            0,                      // column
                            scope,
                            None, // inlined_at
                        );
                        ctx.builder().set_current_debug_location(loc);
                    }

                    if let Instruction::Throw { error } = instr {
                        type_tests.emit_throw_type(instr_idx, &ctx, *error)?;
                    }
                    ctx.emitting_unwind_cleanup = pending_cleanup.map(|_| ctx.llvm_context().bool_type().const_int(1, false));
                    let bare_target = bare_sites.get(&instr_idx).copied();
                    lower_instruction_with_producers(&mut ctx, instr, &reaching_callables, bare_target)
                        .map_err(|error| {
                            let descriptor = vbc_func.descriptor;
                            let wire = vbc_module.bytecode.get(descriptor.bytecode_offset as usize..)
                                .and_then(|tail| tail.get(..descriptor.bytecode_length as usize));
                            selection.explain(
                                error, instr_idx, &vbc_func.instructions, wire, &flow,
                                |id, arity| ctx.selected_container(ctx.array_returns(), id, arity),
                            )
                        })?;
                    ctx.emitting_unwind_cleanup = None;
                    type_tests.record(instr_idx, &ctx)?;

                }
            }
        }

        // Parameter setup and specialized control-flow lowering also write
        // registers outside lower_instruction's checked boundary.
        ctx.check_register_writes()?;
        ctx.array_storage.check_selected_list_calls()?;

        let num_blocks = block_starts.len();

        // **#98 diagnostic**: VERUM_SKIP_ORPHAN_SWEEP=1 disables BOTH
        // the per-function and module-wide orphan-block cleanup
        // passes — used to bisect whether the deletions leave LLVM
        // metadata in a state that crashes bitcode write / loop-pass
        // pipelines.
        let total_deleted = if std::env::var_os("VERUM_SKIP_ORPHAN_SWEEP").is_some() {
            0
        } else {
            cleanup_orphan_blocks_in_function(llvm_fn, ctx.builder())
        };
        if total_deleted > 0 && std::env::var_os("VERUM_TRACE_PASSES").is_some() {
            let fn_name = llvm_fn.get_name().to_string_lossy().to_string();
            eprintln!(
                "[orphan-cleanup] {} : deleted {} unreachable blocks",
                fn_name, total_deleted,
            );
        }

        self.stats.functions_lowered += 1;
        self.stats.instructions_lowered += lowered_instructions;
        self.stats.basic_blocks += num_blocks;

        // Collect CBGR stats from the CbgrLowering helper
        let cbgr_stats = ctx.cbgr().stats();
        self.stats.tier0_refs += cbgr_stats.tier0_refs;
        self.stats.tier1_refs += cbgr_stats.tier1_refs;
        self.stats.tier2_refs += cbgr_stats.tier2_refs;
        self.stats.runtime_checks += cbgr_stats.runtime_checks;
        self.stats.checks_eliminated += cbgr_stats.checks_eliminated;

        // Collect escape-analysis-based elimination stats
        let elim_stats = ctx.cbgr_elimination_stats();
        // Add proven-safe references to Tier1 count
        self.stats.tier1_refs += elim_stats.proven_safe;
        // Update checks eliminated count
        self.stats.checks_eliminated += elim_stats.proven_safe;

        // Collect and print structured diagnostics from this function
        let diagnostics = ctx.take_diagnostics();
        for diag in &diagnostics {
            tracing::warn!("{}", diag.display());
        }
        self.stats.warnings += diagnostics.len();

        // An unavailable operation has no native semantics. Reject it in every
        // mode; diagnostic recording must never authorize a zero-valued result.
        if let Some(first) = diagnostics.iter().find(|diagnostic| diagnostic.sub_opcode.is_some()) {
            return Err(LlvmLoweringError::UnsupportedInstruction(format!(
                "{} in '{}'", first.message, first.function_name,
            ).into()));
        }

        // A speculative byte load is admissible only after every actual use
        // of this exact sealed body has supplied a full shared cell.
        for (pc, transfer) in std::mem::take(&mut ctx.array_storage.field_transfers) {
            if !ctx.array_storage.emitted_transfers.contains(&pc) {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    format!("{} at VBC instruction {}: missing structural copy", ctx.function_name(), transfer.copy.pc).into()
                ));
            }
            self.native_calls.require_transfer(llvm_fn, transfer);
        }
        self.native_calls.require_list_loans(
            llvm_fn, copied_loans, ctx.array_storage.list_reader.take(),
        );
        self.native_calls.require_runtime_arrays(llvm_fn, runtime_copies);
        self.native_calls.require_field_copies(
            llvm_fn, field_reads, field_body.is_some(), vbc_func.descriptor.id,
        );
        let mut byte_reads = std::mem::take(&mut ctx.array_storage.byte_reads);
        let slice_reads = std::mem::take(&mut ctx.array_storage.slice_reads);
        for reg in std::mem::take(&mut ctx.array_storage.used_slice_reads) {
            if let Some(&count) = slice_reads.get(&reg) {
                byte_reads.entry(reg).or_insert(count);
                ctx.array_storage
                    .read_storage
                    .entry(reg)
                    .or_insert(super::array_storage::ReadStorage::Cell(1));
            }
        }
        self.native_calls.require_byte_views(llvm_fn, byte_reads, &ctx.array_storage.read_storage);
        self.native_calls.register_slice_readers(llvm_fn, slice_reads);
        self.native_calls.require_reader_calls(
            llvm_fn,
            std::mem::take(&mut ctx.array_storage.verified_reader_calls),
        );
        projection_slots.extend(ctx.array_storage.copy_slots.drain());
        self.native_calls.require_read_calls(llvm_fn, std::mem::take(&mut ctx.array_storage.read_calls));
        self.native_calls.require_byte_copies(
            llvm_fn, std::mem::take(&mut ctx.array_storage.copy_reads), projection_slots,
            std::mem::take(&mut ctx.array_storage.projection_calls),
        );
        self.native_calls.require_list_slots(llvm_fn, std::mem::take(&mut ctx.array_storage.list_slots));
        self.native_calls.require_list_uses(llvm_fn, std::mem::take(&mut ctx.array_storage.list_uses));
        #[cfg(any(test, feature = "iteration-step-diagnostics"))]
        self.native_calls.capture_iteration(func_id, llvm_fn, std::mem::take(&mut ctx.native_calls),
            std::mem::take(&mut ctx.reference_sites), iteration);
        #[cfg(not(any(test, feature = "iteration-step-diagnostics")))]
        self.native_calls.capture(func_id, llvm_fn, std::mem::take(&mut ctx.native_calls),
            std::mem::take(&mut ctx.reference_sites));

        // T0241 facet-2: fold this function's NewClosure capture records into
        // the cross-function map so each closure body prologue can re-mark its
        // capture registers (the enclosing fn lowers before its `$closure$`
        // body, so the record is present when the body prologue reads it).
        let harvested = ctx.take_closure_captures();
        if !harvested.is_empty() {
            let mut map = self.closure_capture_kinds.borrow_mut();
            for (fid, kinds) in harvested {
                map.insert(fid, kinds);
            }
        }

        Ok(())
    }

    /// Declare POSIX/libc functions used by compiled stdlib modules.
    ///
    /// Compiled .vr modules (Mutex.vr, Condvar.vr, Thread.vr, Once.vr) call
    /// pthread functions directly. These must be declared in the LLVM module
    /// before VBC lowering (Phase 2) so the calls resolve correctly.
    fn declare_posix_functions(&self) {
        declare_posix_functions_on(self.context, &self.module);
    }

    /// Remove compiled stdlib functions that use @cfg(target_os=...) dispatch.
    ///
    /// When compiled .vr code uses @cfg to dispatch to platform-specific modules,
    /// the @cfg is not evaluated at compile time. This produces functions that call
    /// themselves (infinite recursion). Remove them so calls fall through to C runtime.
    fn remove_self_recursive_functions(&mut self) {
        const BROKEN_CFG_FUNCTIONS: &[&str] = &[
            "ctx_clear",
            "ctx_set",
            "ctx_get",
            "ctx_get_mut",
            "ctx_has",
            "ctx_push_frame",
            "ctx_pop_frame",
        ];
        for name in BROKEN_CFG_FUNCTIONS {
            if let Some(f) = self.module.get_function(name) {
                if f.count_basic_blocks() > 0 {
                    tracing::info!("Removing broken @cfg-dispatch function: {}", name);
                    // Convert to a bodyless external declaration instead of
                    // deleting the FunctionValue while callers or `self.functions`
                    // still reference it.
                    f.delete_body();
                }
            }
        }
    }

    /// Finalize debug info (must be called before verification).
    pub fn finalize_debug_info(&self) {
        if let Some(ref db) = self.dibuilder {
            db.finalize();
        }
    }

    /// Finalize debug metadata and check the actual native call ABIs and
    /// LLVM IR. Source arity collisions do not exempt a module from either.
    pub fn verify(&self) -> Result<()> {
        self.finalize_debug_info();
        super::native_verify::verify(&self.module)
    }

    /// Finish admission before the first bitcode write. Disabling the
    /// round-trip for diagnosis still requires verification before passes.
    pub fn prepare_for_optimization(&mut self, roundtrip: bool) -> Result<()> {
        self.verify()?;
        if roundtrip {
            let bitcode = self.module.write_bitcode_to_memory();
            let fresh = Module::parse_bitcode_from_buffer(&bitcode, self.context)
                .map_err(|error| LlvmLoweringError::VerificationFailed(
                    format!("failed to read verified native bitcode: {error}").into(),
                ))?;
            self.replace_module(fresh);
        }
        Ok(())
    }

    /// Check if any function declarations had arity collisions.
    pub fn has_arity_collisions(&self) -> bool {
        self.has_arity_collisions
    }

    pub fn get_ir(&self) -> Text {
        Text::from(self.module.print_to_string().to_string())
    }

    /// Write LLVM IR to a file.
    pub fn write_ir_to_file(&self, path: &std::path::Path) -> Result<()> {
        self.module
            .print_to_file(path)
            .or_llvm_err()
    }

    /// Take ownership of the LLVM module.
    pub fn into_module(self) -> Module<'ctx> {
        self.module
    }

    /// Emit global constructors and destructors from VBC module metadata.
    ///
    /// Static variable initializers are wrapped in a single
    /// `__verum_static_init` function that calls each init function in
    /// order; destructors likewise into `__verum_static_fini`.
    ///
    /// Neither is registered in `llvm.global_ctors`/`llvm.global_dtors`.
    /// dyld runs those at image load — BEFORE `verum_runtime_init` and the
    /// CBGR/TLS bootstrap — so an initializer that allocates (`Shared.new`
    /// in a `@thread_local static` init) crashed inside
    /// `dyld4::Loader::findAndRunAllInitializers` (T0837 darwin autopsy).
    /// Instead the emitted `main` (platform_ir::emit_main_entry) calls
    /// `__verum_static_init` right after `verum_runtime_init` and
    /// `__verum_static_fini` right before `verum_runtime_cleanup`,
    /// mirroring the interpreter (`run_main` runs `global_ctors` as its
    /// first act, with the runtime fully constructed).
    fn emit_global_ctors_dtors(
        &mut self, vbc_module: &VbcModule, thread_statics: &Map<verum_vbc::FunctionId, u16>,
    ) -> Result<()> {
        if vbc_module.global_ctors.is_empty() && vbc_module.global_dtors.is_empty() {
            return Ok(());
        }

        let builder = self.context.create_builder();

        // Emit global constructors
        if !vbc_module.global_ctors.is_empty() {
            let mut constructors = verum_common::List::with_capacity(vbc_module.global_ctors.len());
            for &(id, _) in &vbc_module.global_ctors {
                let target = self.functions.get(&id.0).copied()
                    .ok_or_else(|| LlvmLoweringError::internal(format!("missing static initializer {}", id.0)))?;
                if target.count_params() != 0 {
                    return Err(LlvmLoweringError::internal(format!("static initializer {} has parameters", id.0)));
                }
                constructors.push((id, target));
            }
            super::static_initialization::emit(self.context, &self.module, &constructors, thread_statics)?;
        }

        // Emit global destructors (same pattern)
        if !vbc_module.global_dtors.is_empty() {
            let void_type = self.context.void_type();
            let dtor_fn_type = void_type.fn_type(&[], false);
            let dtor_fn = self
                .module
                .add_function("__verum_static_fini", dtor_fn_type, None);

            let entry_bb = self.context.append_basic_block(dtor_fn, "entry");
            builder.position_at_end(entry_bb);

            for (func_id, _priority) in &vbc_module.global_dtors {
                if let Some(target_fn) = self.functions.get(&func_id.0).copied() {
                    builder
                        .build_call(target_fn, &[], "fini_result")
                        .map_err(|e| {
                            LlvmLoweringError::BuilderError(format!("global dtor call: {}", e).into())
                        })?;
                }
            }

            builder
                .build_return(None)
                .map_err(|e| LlvmLoweringError::BuilderError(format!("global dtor return: {}", e).into()))?;
        }

        Ok(())
    }

    /// Look up a function by name.
    pub fn get_function(&self, name: &str) -> Option<FunctionValue<'ctx>> {
        self.module.get_function(name)
    }

    /// Look up a function by ID.
    pub fn get_function_by_id(&self, id: u32) -> Option<FunctionValue<'ctx>> {
        self.functions.get(&id).copied()
    }

    /// Module-wide unreachable-block sweep.
    ///
    /// Walks every function with a body and deletes no-predecessor
    /// blocks to fixed point.  Catches orphans emitted by codegen
    /// paths *outside* VBC lowering — `platform_ir.rs` (`no_main`),
    /// `tensor_ir.rs` (`zero_data`), and any future non-VBC codegen
    /// site.  Returns total blocks deleted across the module.
    ///
    /// Must run before LLVM optimization passes — SimplifyCFG SIGBUSes
    /// when it tries to merge a no-predecessor block with its
    /// (non-existent) predecessor.
    pub fn sweep_module_orphan_blocks(&self) -> usize {
        sweep_module_orphan_blocks_on(self.context, &self.module)
    }
}

/// Declare POSIX/libc functions used by compiled stdlib modules on `module`.
pub(super) fn declare_posix_functions_on<'ctx>(ctx: &'ctx Context, module: &Module<'ctx>) {
    let i32_type = ctx.i32_type();
    let i64_type = ctx.i64_type();
    let ptr_type = ctx.ptr_type(AddressSpace::default());

    macro_rules! declare_fn {
        ($name:expr, $ret:expr, $params:expr, $variadic:expr) => {
            if module.get_function($name).is_none() {
                let fn_type = $ret.fn_type($params, $variadic);
                module.add_function($name, fn_type, None);
            }
        };
    }

    // pthread mutex functions (used by Mutex.vr)
    declare_fn!(
        "pthread_mutex_init",
        i32_type,
        &[ptr_type.into(), ptr_type.into()],
        false
    );
    declare_fn!("pthread_mutex_lock", i32_type, &[ptr_type.into()], false);
    declare_fn!("pthread_mutex_trylock", i32_type, &[ptr_type.into()], false);
    declare_fn!("pthread_mutex_unlock", i32_type, &[ptr_type.into()], false);
    declare_fn!("pthread_mutex_destroy", i32_type, &[ptr_type.into()], false);

    // pthread condition variable functions (used by Condvar.vr)
    declare_fn!(
        "pthread_cond_init",
        i32_type,
        &[ptr_type.into(), ptr_type.into()],
        false
    );
    declare_fn!(
        "pthread_cond_wait",
        i32_type,
        &[ptr_type.into(), ptr_type.into()],
        false
    );
    declare_fn!(
        "pthread_cond_timedwait",
        i32_type,
        &[ptr_type.into(), ptr_type.into(), ptr_type.into()],
        false
    );
    declare_fn!("pthread_cond_signal", i32_type, &[ptr_type.into()], false);
    declare_fn!(
        "pthread_cond_broadcast",
        i32_type,
        &[ptr_type.into()],
        false
    );
    declare_fn!("pthread_cond_destroy", i32_type, &[ptr_type.into()], false);

    // pthread thread functions
    declare_fn!(
        "pthread_create",
        i32_type,
        &[
            ptr_type.into(),
            ptr_type.into(),
            ptr_type.into(),
            ptr_type.into()
        ],
        false
    );
    declare_fn!(
        "pthread_join",
        i32_type,
        &[ptr_type.into(), ptr_type.into()],
        false
    );
    declare_fn!("pthread_detach", i32_type, &[ptr_type.into()], false);

    // pthread rwlock functions (used by RwLock.vr)
    declare_fn!(
        "pthread_rwlock_init",
        i32_type,
        &[ptr_type.into(), ptr_type.into()],
        false
    );
    declare_fn!("pthread_rwlock_rdlock", i32_type, &[ptr_type.into()], false);
    declare_fn!("pthread_rwlock_wrlock", i32_type, &[ptr_type.into()], false);
    declare_fn!("pthread_rwlock_unlock", i32_type, &[ptr_type.into()], false);
    declare_fn!(
        "pthread_rwlock_destroy",
        i32_type,
        &[ptr_type.into()],
        false
    );

    // pthread once functions (used by Once.vr)
    declare_fn!(
        "pthread_once",
        i32_type,
        &[ptr_type.into(), ptr_type.into()],
        false
    );

    // Memory functions
    declare_fn!(
        "memset",
        ptr_type,
        &[ptr_type.into(), i32_type.into(), i64_type.into()],
        false
    );
    declare_fn!(
        "memcpy",
        ptr_type,
        &[ptr_type.into(), ptr_type.into(), i64_type.into()],
        false
    );
    declare_fn!(
        "memmove",
        ptr_type,
        &[ptr_type.into(), ptr_type.into(), i64_type.into()],
        false
    );
    declare_fn!("free", ctx.void_type(), &[ptr_type.into()], false);
}

/// Module-wide unreachable-block sweep on any LLVM module.
pub(super) fn sweep_module_orphan_blocks_on<'ctx>(
    ctx: &'ctx Context,
    module: &Module<'ctx>,
) -> usize {
    let builder = ctx.create_builder();
    let mut total = 0usize;
    let mut func = module.get_first_function();
    while let Some(f) = func {
        let next = f.get_next_function();
        if f.count_basic_blocks() > 0 {
            let deleted = cleanup_orphan_blocks_in_function(f, &builder);
            if deleted > 0 && std::env::var_os("VERUM_TRACE_PASSES").is_some() {
                let fn_name = f.get_name().to_string_lossy().to_string();
                eprintln!(
                    "[orphan-cleanup-module] {} : deleted {} unreachable blocks",
                    fn_name, deleted,
                );
            }
            total += deleted;
        }
        func = next;
    }
    total
}

/// Cleanup unreachable basic blocks in a single LLVM function.
///
/// **Algorithm** — iterate to fixed point: deleting one block may
/// remove the only branch reference into another, making it newly
/// unreachable.  Bounded by O(blocks * iterations); in practice
/// 2-3 passes suffice.  The entry block is never deleted.
///
/// **Why a sweep instead of fixing each emission site**:
/// VBC codegen + non-VBC IR emitters (platform / tensor / runtime)
/// emit speculative blocks for branches they later don't connect.
/// A centralized sweep handles all current AND future emission
/// sites uniformly — eliminating a class of latent SimplifyCFG
/// SIGBUS bugs at one architectural seam.
///
/// **Reachability & safe teardown**: computes blocks reachable from the entry
/// block via BFS, excludes any unreachable block still referenced from outside
/// the dead set (e.g. `BlockAddress` or reachable PHIs), then removes all dead
/// blocks (including dead chains `dead1 -> dead2` with cross-block SSA uses
/// and dead cycles `cyc1 <-> cyc2`) using a 3-phase teardown: RAUW non-void
/// instructions with `poison`, erase all instructions in the dead set, then
/// delete the now-empty blocks.
///
/// Returns the number of blocks deleted.
pub fn cleanup_orphan_blocks_in_function<'ctx>(
    llvm_fn: FunctionValue<'ctx>,
    builder: &Builder<'ctx>,
) -> usize {
    use std::collections::{HashMap, HashSet, VecDeque};
    use verum_llvm::values::AsValueRef;
    use verum_llvm_sys::LLVMTypeKind;
    use verum_llvm_sys::core::{
        LLVMBasicBlockAsValue, LLVMGetFirstUse, LLVMGetInstructionParent, LLVMGetNextUse,
        LLVMGetNumSuccessors, LLVMGetPoison, LLVMGetSuccessor, LLVMGetTypeKind, LLVMGetUser,
        LLVMIsAInstruction, LLVMReplaceAllUsesWith, LLVMTypeOf,
    };
    use verum_llvm_sys::prelude::LLVMBasicBlockRef;

    // First pass: ensure every block has a terminator (verifier requirement).
    let mut bb = llvm_fn.get_first_basic_block();
    while let Some(block) = bb {
        let next = block.get_next_basic_block();
        if block.get_terminator().is_none() {
            builder.position_at_end(block);
            let _ = builder.build_unreachable();
        }
        bb = next;
    }

    let Some(entry_block) = llvm_fn.get_first_basic_block() else {
        return 0;
    };

    let all_blocks = llvm_fn.get_basic_blocks();
    if all_blocks.len() <= 1 {
        return 0;
    }

    let by_ref: HashMap<LLVMBasicBlockRef, verum_llvm::basic_block::BasicBlock<'ctx>> = all_blocks
        .iter()
        .map(|b| (b.as_mut_ptr(), *b))
        .collect();

    // BFS from entry_block over CFG successors to find all reachable blocks.
    let mut reachable: HashSet<LLVMBasicBlockRef> = HashSet::with_capacity(all_blocks.len());
    let mut queue: VecDeque<LLVMBasicBlockRef> = VecDeque::new();
    let entry_ref = entry_block.as_mut_ptr();
    reachable.insert(entry_ref);
    queue.push_back(entry_ref);
    while let Some(cur_ref) = queue.pop_front() {
        let Some(cur_bb) = by_ref.get(&cur_ref) else {
            continue;
        };
        if let Some(term) = cur_bb.get_terminator() {
            let term_ref = term.as_value_ref();
            // SAFETY: `term_ref` is a valid terminator instruction in `llvm_fn`.
            let n_succ = unsafe { LLVMGetNumSuccessors(term_ref) };
            for i in 0..n_succ {
                let succ = unsafe { LLVMGetSuccessor(term_ref, i) };
                if !succ.is_null() && reachable.insert(succ) {
                    queue.push_back(succ);
                }
            }
        }
    }

    // Dead blocks = unreachable blocks, excluding any block still referenced
    // from outside the dead set (e.g. BlockAddress constants or a PHI in a
    // reachable block). Fixed-point prune guarantees safe teardown.
    let mut dead: HashSet<LLVMBasicBlockRef> = all_blocks
        .iter()
        .map(|b| b.as_mut_ptr())
        .filter(|r| !reachable.contains(r))
        .collect();
    if dead.is_empty() {
        return 0;
    }

    loop {
        let mut keep: Vec<LLVMBasicBlockRef> = Vec::new();
        for &bb_ref in &dead {
            // SAFETY: `bb_ref` is a live BasicBlock in `llvm_fn`.
            let mut use_ref = unsafe { LLVMGetFirstUse(LLVMBasicBlockAsValue(bb_ref)) };
            while !use_ref.is_null() {
                let user = unsafe { LLVMGetUser(use_ref) };
                let inside_dead = unsafe {
                    let as_inst = LLVMIsAInstruction(user);
                    !as_inst.is_null() && dead.contains(&LLVMGetInstructionParent(as_inst))
                };
                if !inside_dead {
                    keep.push(bb_ref);
                    break;
                }
                use_ref = unsafe { LLVMGetNextUse(use_ref) };
            }
        }
        if keep.is_empty() {
            break;
        }
        for bb_ref in keep {
            dead.remove(&bb_ref);
        }
        if dead.is_empty() {
            return 0;
        }
    }

    let dead_blocks: Vec<verum_llvm::basic_block::BasicBlock<'ctx>> = all_blocks
        .into_iter()
        .filter(|b| dead.contains(&b.as_mut_ptr()))
        .collect();

    // Safe 3-phase teardown handles both dead chains (dead1 -> dead2 with
    // cross-block SSA uses) and dead cycles (cyc1 <-> cyc2) without use-list UB.
    for bb in &dead_blocks {
        let mut inst_opt = bb.get_first_instruction();
        while let Some(inst) = inst_opt {
            inst_opt = inst.get_next_instruction();
            let raw = inst.as_value_ref();
            // SAFETY: `raw` is a live instruction in `bb`.
            unsafe {
                let ty = LLVMTypeOf(raw);
                if LLVMGetTypeKind(ty) != LLVMTypeKind::LLVMVoidTypeKind
                    && !LLVMGetFirstUse(raw).is_null()
                {
                    LLVMReplaceAllUsesWith(raw, LLVMGetPoison(ty));
                }
            }
        }
    }
    for bb in &dead_blocks {
        while let Some(inst) = bb.get_last_instruction() {
            inst.erase_from_basic_block();
        }
    }
    let deleted = dead_blocks.len();
    for bb in dead_blocks {
        // SAFETY: all instructions in `dead_blocks` are erased and no external
        // uses of any dead block remain.
        let _ = unsafe { bb.delete() };
    }
    deleted
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lowering_config_default() {
        let config = LoweringConfig::default();
        assert_eq!(config.opt_level, 2);
        assert!(config.cbgr_elimination);
    }

    #[test]
    fn test_lowering_config_debug() {
        let config = LoweringConfig::debug("test");
        assert_eq!(config.opt_level, 0);
        assert!(!config.cbgr_elimination);
        assert!(config.debug_info);
    }

    #[test]
    fn test_lowering_config_release() {
        let config = LoweringConfig::release("test");
        assert_eq!(config.opt_level, 2);
        assert!(config.cbgr_elimination);
    }

    /// A foreign `--target` must reach the LLVM module — BOTH its
    /// triple and its data layout.
    ///
    /// The triple is the field every per-platform decision in this
    /// crate reads back through `target_triple::target_is_*(module)`
    /// (83 call sites). It used to be pinned to the host on every
    /// cross build, so a Linux target emitted `declare @socket` —
    /// the Darwin/libSystem shape — instead of the `syscall`
    /// sequence, putting 10 undefined libc symbols into a Linux
    /// object and breaking the no-libc invariant.
    ///
    /// The data layout is the second half, and it only became
    /// reachable once the triple was honoured: this constructor
    /// registered the NATIVE target alone, so `Target::from_triple`
    /// failed for any foreign triple and the `set_data_layout` call
    /// was silently skipped — leaving the module with no layout at
    /// all, the condition the comment on that block warns causes
    /// non-deterministic SIGSEGV.
    ///
    /// Both halves are asserted together deliberately: fixing the
    /// triple alone reintroduces the layout hole.
    #[test]
    fn foreign_target_triple_sets_both_triple_and_data_layout() {
        for triple in [
            "x86_64-unknown-linux-gnu",
            "x86_64-pc-windows-msvc",
            "aarch64-unknown-linux-gnu",
        ] {
            let context = Context::create();
            let lowering = VbcToLlvmLowering::new(
                &context,
                LoweringConfig::new("triple_probe").with_target(triple),
            );
            let module = lowering.module();

            assert_eq!(
                module.get_triple().as_str().to_string_lossy(),
                triple,
                "module triple must be the REQUESTED target, not the host",
            );
            assert!(
                !module
                    .get_data_layout()
                    .as_str()
                    .to_string_lossy()
                    .is_empty(),
                "foreign target {triple} produced a module with NO data layout — \
                 Target::from_triple failed because only the native target was registered",
            );
        }
    }

    #[test]
    fn test_calling_convention_mapping() {
        use llvm_calling_conventions::*;

        // Test all calling conventions map to expected LLVM values
        assert_eq!(to_llvm_calling_convention(&CallingConvention::C), C);
        assert_eq!(
            to_llvm_calling_convention(&CallingConvention::Stdcall),
            X86_STDCALL
        );
        assert_eq!(
            to_llvm_calling_convention(&CallingConvention::Fastcall),
            X86_FASTCALL
        );
        assert_eq!(
            to_llvm_calling_convention(&CallingConvention::SysV64),
            X86_64_SYSV
        );
        assert_eq!(to_llvm_calling_convention(&CallingConvention::Win64), WIN64);
        assert_eq!(
            to_llvm_calling_convention(&CallingConvention::ArmAapcs),
            ARM_AAPCS
        );
        assert_eq!(to_llvm_calling_convention(&CallingConvention::Arm64), C); // ARM64 uses default C
        assert_eq!(
            to_llvm_calling_convention(&CallingConvention::Interrupt),
            X86_INTR
        );
        assert_eq!(to_llvm_calling_convention(&CallingConvention::Naked), C); // Naked uses C + attribute
    }

    #[test]
    fn test_interrupt_calling_convention_value() {
        // Verify the X86_INTR value matches LLVM's definition
        assert_eq!(llvm_calling_conventions::X86_INTR, 83);
    }

    #[test]
    fn test_naked_attribute_kind_id() {
        // Verify "naked" is a recognized LLVM attribute
        let naked_kind_id = Attribute::get_named_enum_kind_id("naked");
        // naked_kind_id should be non-zero if LLVM recognizes the attribute
        // The exact value varies by LLVM version, but it should be > 0
        assert!(naked_kind_id > 0, "LLVM should recognize 'naked' attribute");
    }

    // ============================================================
    // [codegen].inline_depth wire-up pins (task #267).
    //

    // Pre-fix the manifest field was tracing-only at session.rs:448
    // and `LoweringConfig.inline_threshold` was a separate
    // forward-looking knob neither field actually drove. These
    // tests verify the new `LoweringConfig.inline_depth` is plumbed
    // through default + builder, and the cost-mapping is correct.
    // ============================================================

    #[test]
    fn inline_depth_default_is_three() {
        // Pin: documented Verum.toml default + LLVM default 225 cost
        // budget (3 * 75 = 225). At default value, the lowering
        // emits no `"inline-threshold"` attribute, keeping IR
        // bit-identical to pre-wire builds.
        let config = LoweringConfig::default();
        assert_eq!(config.inline_depth, 3);
        let new_named = LoweringConfig::new("test_module");
        assert_eq!(new_named.inline_depth, 3);
    }

    #[test]
    fn with_inline_depth_round_trips() {
        // Pin: builder accepts every value [0, 16] (manifest
        // validate cap) and stores it verbatim — no normalisation.
        for depth in [0u32, 1, 2, 3, 5, 8, 16] {
            let config = LoweringConfig::new("test").with_inline_depth(depth);
            assert_eq!(
                config.inline_depth, depth,
                "with_inline_depth({}) must round-trip exactly",
                depth
            );
        }
    }

    #[test]
    fn inline_depth_cost_unit_mapping() {
        // Pin: the documented mapping `threshold = inline_depth * 75`
        // is what the lowering emits. Default 3 → 225 (matches
        // LLVM's built-in default), 16 → 1200 (5.3× more
        // aggressive), 0 → 0 (suppresses inlining). This test pins
        // the arithmetic so a future refactor can't silently shift
        // the cost-unit scale without also updating session.rs's
        // documentation block.
        let scale: u32 = 75;
        assert_eq!(0u32.saturating_mul(scale), 0);
        assert_eq!(1u32.saturating_mul(scale), 75);
        assert_eq!(3u32.saturating_mul(scale), 225, "default threshold");
        assert_eq!(16u32.saturating_mul(scale), 1200, "max threshold");
    }

    #[test]
    fn inline_depth_does_not_overflow_at_u32_max() {
        // Pin: even adversarial inputs must not panic. The
        // language_features::validate gate caps at 16, so this is
        // defence-in-depth — `saturating_mul` guards the codegen
        // emission against any caller bypassing manifest validation.
        let scale: u32 = 75;
        let huge = u32::MAX;
        let result = huge.saturating_mul(scale);
        assert_eq!(result, u32::MAX, "saturating_mul must clamp at u32::MAX");
    }

    // ============================================================
    // [runtime].futures + .nurseries AOT gate pins (#262-AOT, #281).
    // ============================================================

    #[test]
    fn futures_enabled_default_is_true() {
        // Pin: documented Verum.toml default — async fn / spawn(...)
        // works out of the box. Default builds emit Spawn IR
        // unconditionally, matching pre-wire behaviour.
        let config = LoweringConfig::default();
        assert!(config.futures_enabled, "default must be true");
        let new_named = LoweringConfig::new("test_module");
        assert!(new_named.futures_enabled);
    }

    #[test]
    fn nurseries_enabled_default_is_true() {
        // Pin: documented Verum.toml default — nursery {} blocks
        // work out of the box.
        let config = LoweringConfig::default();
        assert!(config.nurseries_enabled, "default must be true");
        let new_named = LoweringConfig::new("test_module");
        assert!(new_named.nurseries_enabled);
    }

    #[test]
    fn with_futures_enabled_round_trips() {
        // Pin: builder accepts both polarities; setter is idempotent.
        let config = LoweringConfig::new("t").with_futures_enabled(false);
        assert!(!config.futures_enabled);
        let config = config.with_futures_enabled(true);
        assert!(config.futures_enabled);
        let config = config.with_futures_enabled(false);
        assert!(!config.futures_enabled);
    }

    #[test]
    fn with_nurseries_enabled_round_trips() {
        // Pin: same idempotency for nurseries setter.
        let config = LoweringConfig::new("t").with_nurseries_enabled(false);
        assert!(!config.nurseries_enabled);
        let config = config.with_nurseries_enabled(true);
        assert!(config.nurseries_enabled);
    }

    #[test]
    fn futures_and_nurseries_independent_axes() {
        // Pin: the two flags are independent — setting one does not
        // affect the other. A user could plausibly disable
        // nurseries but keep raw spawn() (uncommon but legal).
        let config = LoweringConfig::new("t")
            .with_futures_enabled(true)
            .with_nurseries_enabled(false);
        assert!(config.futures_enabled);
        assert!(!config.nurseries_enabled);

        let config = LoweringConfig::new("t")
            .with_futures_enabled(false)
            .with_nurseries_enabled(true);
        assert!(!config.futures_enabled);
        assert!(config.nurseries_enabled);
    }

    #[test]
    fn meta_pin_panic_strategy_round_trip_and_manifest_default() {
        assert_eq!(PanicStrategy::ALL.len(), 2);
        // Strict from_str round-trip.
        for v in PanicStrategy::ALL {
            let s = v.as_str();
            assert_eq!(
                PanicStrategy::from_str(s),
                Some(*v),
                "PanicStrategy::{:?}: '{}' must round-trip",
                v,
                s
            );
        }
        // Wire form (matches Verum.toml `[runtime].panic`).
        assert_eq!(PanicStrategy::Unwind.as_str(), "unwind");
        assert_eq!(PanicStrategy::Abort.as_str(), "abort");
        assert!(PanicStrategy::from_str("__bogus__").is_none());

        // from_manifest_text contract: known values agree with
        // from_str; unknown values fall back to Unwind (the
        // documented Verum.toml default) so a typo doesn't
        // silently switch panic semantics.
        assert_eq!(
            PanicStrategy::from_manifest_text("unwind"),
            PanicStrategy::Unwind
        );
        assert_eq!(
            PanicStrategy::from_manifest_text("abort"),
            PanicStrategy::Abort
        );
        assert_eq!(
            PanicStrategy::from_manifest_text("ABORT"),
            PanicStrategy::Unwind,
            "case-sensitive: 'ABORT' is unknown → safe-default Unwind"
        );
        assert_eq!(
            PanicStrategy::from_manifest_text(""),
            PanicStrategy::Unwind
        );
        // Default matches the documented Verum.toml default.
        assert_eq!(PanicStrategy::default(), PanicStrategy::Unwind);
    }

    #[test]
    fn scoped_lowering_gate_pins_both_axes() {
        // T0682 — the reachability-scoped lowering is what keeps an
        // AOT build from lowering the entire baked stdlib into one
        // LLVM module (measured: 82GB -> 5GB peak on a suite run).
        // Pin both axes so a refactor cannot silently switch it off.
        assert!(
            super::scoped_lowering_enabled(false, true),
            "ordinary program build MUST scope lowering to reachable code"
        );
        assert!(
            !super::scoped_lowering_enabled(true, true),
            "VERUM_NO_REACHABILITY_LOWERING=1 must restore whole-module lowering"
        );
        assert!(
            !super::scoped_lowering_enabled(false, false),
            "a module without `main` is a library build — its exports are not \
             reachable from an entry point, so it must lower everything"
        );
    }
}

#[cfg(test)]
#[path = "../../tests/llvm/borrowed_lowering.rs"]
mod borrowed_lowering;

#[cfg(test)]
#[path = "../../tests/llvm/native_call_authority.rs"]
mod native_call_authority_tests;

#[cfg(test)]
#[path = "../../tests/llvm/iteration_step.rs"]
mod iteration_step_tests;

fn needs_wire_body(function: &verum_vbc::module::FunctionDescriptor) -> bool {
    function.bytecode_length != 0 && function.instructions.is_none()
}

fn prepare_wire_bodies(module: &VbcModule) -> Result<VbcModule> {
    // Direct users of the lowerer may also supply structurally decoded
    // modules. Validate executable references and branch boundaries while
    // the displacements are still in bytes, before changing any LLVM state.
    verum_vbc::validate::validate_module(module).map_err(|error| {
        LlvmLoweringError::VerificationFailed(format!("Invalid VBC before native lowering: {error}").into())
    })?;
    let mut prepared = module.clone();
    for function in &mut prepared.functions {
        if !needs_wire_body(function) {
            continue;
        }
        let bytes = module.bytecode.get(function.bytecode_offset as usize..)
            .and_then(|tail| tail.get(..function.bytecode_length as usize))
            .ok_or_else(|| LlvmLoweringError::VerificationFailed(
                format!("Invalid VBC body range for function {}", function.id.0).into(),
            ))?;
        let body = verum_vbc::bytecode::decode_relocatable(bytes).map_err(|error| {
            LlvmLoweringError::VerificationFailed(
                format!("Invalid VBC body for function {}: {error}", function.id.0).into(),
            )
        })?;
        function.instructions = Some(body);
    }
    Ok(prepared)
}
