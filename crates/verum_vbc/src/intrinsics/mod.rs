//! # Industrial-Grade Intrinsic System
//!
//! This module implements a zero-overhead intrinsic system for Verum that:
//!
//! - Maps intrinsic names to optimal VBC instruction sequences
//! - Provides compile-time constant folding for pure intrinsics
//! - Enables MLIR/LLVM lowering with full optimization pass compatibility
//! - Maximizes interpreter performance through direct dispatch
//!
//! ## Design Principles
//!
//! 1. **Explicit Dispatch**: Opcode intrinsics inline; runtime intrinsics retain
//!    their declared call target and ABI
//! 2. **LLVM Transparent**: MLIR lowering produces operations LLVM can fully optimize
//! 3. **Interpreter Fast Path**: Hot intrinsics use dedicated dispatch handlers
//! 4. **Compile-Time Evaluation**: Pure intrinsics fold to constants when possible
//!
//! ## Intrinsic Categories
//!
//! | Category | VBC Mapping | Example |
//! |----------|-------------|---------|
//! | Arithmetic | Direct opcode | `add_i64` → AddI |
//! | Math | Inline sequence | `sqrt_f64` → SqrtF |
//! | Atomic | V-LLSI opcode | `atomic_load_u64` → AtomicLoad |
//! | Memory | Inline sequence | `memcpy` → optimized copy loop |
//! | System | Syscall opcode | `syscall0` → SyscallLinux |
//!
//! ## Performance Targets
//!
//! | Operation | VBC Interpreter | AOT/LLVM |
//! |-----------|-----------------|----------|
//! | add_i64 | 1 cycle | 1 cycle |
//! | sqrt_f64 | 15 cycles | 3 cycles |
//! | atomic_load | 5 cycles | 3 cycles |
//! | memcpy(64) | 20 cycles | 8 cycles |

// The registry (pure static data over crate::instruction types) is
// available in EVERY build: the bytecode decoder derives the
// TensorExtended carrier gate from it (T0219 — one authority, no
// hand-table drift). The MLIR lowering stays codegen-gated.
pub mod expand;
#[cfg(feature = "codegen")]
pub mod lowering;
pub mod registry;
pub mod source;

#[cfg(feature = "codegen")]
pub use lowering::IntrinsicLowering;
pub use registry::{
    INTRINSIC_REGISTRY, Intrinsic, IntrinsicCategory, IntrinsicHint, IntrinsicRegistry,
    IntrinsicResult,
};
// A `signatures` module (1046 lines, its own `IntrinsicSignature` table
// keyed by the same names as the registry) used to be re-exported here.
// Its lookup fn had no callers anywhere in the workspace, so the table
// was a THIRD unverified description of every intrinsic's contract —
// drift in it was unreadable by construction. Deleted under T0846; the
// registry's `param_count`/strategy plus the `.vr` declarations are the
// two surfaces that remain, and
// `tests/intrinsic_key_resolution_gate.rs` pins them to each other.

use crate::instruction::Opcode;

/// A bodyless runtime call has no lowered Verum frame. Keep explicit managed
/// borrows in its parameter contract. Raw addresses retain their word ABI.
pub(crate) fn runtime_forward_borrow(
    param: &verum_ast::FunctionParam,
) -> Option<(crate::types::CbgrTier, crate::types::Mutability)> {
    use crate::types::{CbgrTier, Mutability};
    use verum_ast::{FunctionParamKind, TypeKind};

    let FunctionParamKind::Regular { ty, .. } = &param.kind else {
        return None;
    };
    let (tier, mutable) = match &ty.kind {
        TypeKind::Reference { mutable, .. } => (CbgrTier::Tier0, *mutable),
        TypeKind::CheckedReference { mutable, .. } => (CbgrTier::Tier1, *mutable),
        _ => return None,
    };
    Some((tier, if mutable { Mutability::Mutable } else { Mutability::Immutable }))
}

/// Result of intrinsic lookup.
#[derive(Debug, Clone)]
pub struct IntrinsicInfo {
    /// The intrinsic definition.
    pub intrinsic: &'static Intrinsic,
    /// Primary VBC opcode (if direct mapping exists).
    pub primary_opcode: Option<Opcode>,
    /// Whether this intrinsic is pure (no side effects).
    pub is_pure: bool,
    /// Whether this intrinsic can be evaluated at compile time.
    pub is_const_eval: bool,
}

impl IntrinsicInfo {
    /// This intrinsic must retain its declaration-owned runtime call.
    pub fn is_runtime_call(&self) -> bool {
        use registry::CodegenStrategy;
        matches!(self.intrinsic.strategy, CodegenStrategy::RuntimeCall
            | CodegenStrategy::BlockingPool(_) | CodegenStrategy::CallableEnvironmentQuery)
    }
}

/// Intrinsics whose NAME carries an operand-width suffix (`_f32` / `_f64`)
/// but whose RESULT is a `Bool`, not a float.
///
/// The suffix describes the ARGUMENT width. Codegen's return-type-kind
/// inference used to read it as the RETURN type, so every call site of
/// these was typed `Float`: the `Bool` result was decoded as a double and
/// rendered `NaN`. That broke them silently AND took their callers with
/// them — `core/math/hyperbolic.vr` opens `sinh`/`cosh` with
/// `if is_nan(x) { return NAN; }`, so a `NaN`-valued predicate sent every
/// call down the NaN branch: `sinh(1.0)` returned the NaN sentinel and
/// `cosh(1.0)` aborted on its own `-> Float{>= 1.0}` return refinement —
/// the refinement was RIGHT, it caught a genuinely bad value.
///
/// Same class as the `exp` prefix capturing `expect`
/// (CONTROL-EXPECT-GENERIC-ARITH #30, noted in `codegen/expressions.rs`):
/// a name-shaped guess about a type.
///
/// ONE authority: the inference consults this list rather than re-deriving
/// the answer from spelling. The real fix is a declared return type on
/// `Intrinsic` itself — it carries `param_count` and `return_count` but no
/// return TYPE, which is why a name heuristic exists at all. That is 933
/// entries and belongs in its own change; until then this list is the
/// exhaustive exception set, and it is colocated with the alias table that
/// creates the `_f64` spellings so the two stay in step.
pub const BOOL_RESULT_WIDTH_SUFFIXED_INTRINSICS: &[&str] = &[
    "is_nan_f32",
    "is_nan_f64",
    "is_infinite_f32",
    "is_infinite_f64",
    "is_finite_f32",
    "is_finite_f64",
    "is_subnormal_f64",
    "is_sign_negative_f64",
    "is_sign_positive_f64",
];

/// Lookup an intrinsic by name.
///
/// Returns None if the intrinsic is not registered.
#[inline]
pub fn lookup_intrinsic(name: &str) -> Option<IntrinsicInfo> {
    // Try direct lookup first, then resolve LLVM-style aliases from @intrinsic declarations
    let resolved = INTRINSIC_REGISTRY.lookup(name).or_else(|| {
        let alias = match name {
            // SIGNED checked arithmetic written as its raw LLVM
            // name. `core/math/checked.vr` declares checked_add/sub/mul
            // as `@intrinsic("llvm.sadd.with.overflow.i64", a, b)`, a
            // name verum_codegen knows at Tier-1 but the interpreter had
            // no dispatch for — so the call produced nothing and
            // `checked_add(100, 200)` reported SUCCESS carrying a zero.
            // Silently wrong arithmetic in the module whose whole purpose
            // is arithmetic you can trust.
            //
            // The operation already exists here under its own identity
            // (`checked_add_i64` -> InlineSequenceId::CheckedAdd ->
            // ArithSubOpcode::CheckedAddI); only the name was missing.
            //
            // ONLY THE SIGNED i64 FORMS are aliased. The `_u64` registry
            // entries route to the SAME signed interpreter sub-opcode and
            // differ only in their `mlir_op` string, so aliasing
            // `llvm.uadd.with.overflow.*` would trade a loud failure for a
            // quiet wrong answer at the unsigned boundary; the i32 forms
            // have no width-correct entry at all. Both stay unmapped
            // until the interpreter grows genuinely unsigned / width-aware
            // checked ops — the measurement that says so is the paragraph
            // above, not a ticket.
            "llvm.sadd.with.overflow.i64" => "checked_add_i64",
            "llvm.ssub.with.overflow.i64" => "checked_sub_i64",
            "llvm.smul.with.overflow.i64" => "checked_mul_i64",
            // Type conversion intrinsics
            "sitofp" | "uitofp" => "int_to_float",
            "fptosi" | "fptoui" => "float_to_int",
            // Integer/float width conversions resolve to the dedicated
            // width-typed registry entries.  The generic `sext`/`zext`/…
            // names previously aliased to themselves — names with NO registry
            // entry — so `lookup_intrinsic` returned None and the wrappers
            // lowered to `nil`.  At the i64/f64 runtime these are no-op `Mov`s
            // (widening preserves the value); the width in the target entry's
            // name is irrelevant to the emitted sequence.
            "fpext" => "f32_to_f64",
            "fptrunc" => "f64_to_f32",
            "sext" => "i32_to_i64",
            "zext" => "u32_to_u64",
            "trunc" => "i64_to_i32",
            "bitcast" => "bitcast",
            "to_le_bytes" | "to_ne_bytes" => "to_le_bytes",
            "to_be_bytes" => "to_be_bytes",
            "from_le_bytes" | "from_ne_bytes" => "from_le_bytes",
            "from_be_bytes" => "from_be_bytes",
            // Endianness conversions return T (NOT a byte array — the prior
            // alias to `to_le_bytes` was a defect).  On a little-endian target
            // `to_le`/`from_le` are no-ops (identity `Mov`, reusing the
            // value-preserving `u32_to_u64` zero-extend sequence) and
            // `to_be`/`from_be` are a byte swap.
            "to_le" | "from_le" => "u32_to_u64",
            "to_be" | "from_be" => "bswap",
            // Float math intrinsics (generic → f64 default)
            "sqrt" => "sqrt_f64",
            "cbrt" => "cbrt_f64",
            "exp" => "exp_f64",
            "exp2" => "exp2_f64",
            "expm1" => "expm1_f64",
            "log" => "log_f64",
            "log2" => "log2_f64",
            "log10" => "log10_f64",
            "log1p" => "log1p_f64",
            "pow" => "pow_f64",
            "powi" => "powi_f64",
            "sin" => "sin_f64",
            "cos" => "cos_f64",
            "tan" => "tan_f64",
            "asin" => "asin_f64",
            "acos" => "acos_f64",
            "atan" => "atan_f64",
            "atan2" => "atan2_f64",
            "sinh" => "sinh_f64",
            "cosh" => "cosh_f64",
            "tanh" => "tanh_f64",
            "asinh" => "asinh_f64",
            "acosh" => "acosh_f64",
            "atanh" => "atanh_f64",
            "hypot" => "hypot_f64",
            "fma" => "fma_f64",
            "floor" => "floor_f64",
            "ceil" => "ceil_f64",
            "round" => "round_f64",
            // IEEE 754 min/max — `minimum`/`maximum` had no entry (→ nil).
            // Route to the existing min_f64/max_f64 (MinnumF64/MaxnumF64
            // opcodes + interp handlers). (FLOAT-MINMAX-1)
            "minimum" => "min_f64",
            "maximum" => "max_f64",
            // Round-ties-to-even family — all three are ties-to-even in the
            // default rounding mode; route to the new roundeven_f64
            // (RoundEvenF64 opcode). (FLOAT-ROUNDMODES-1)
            "roundeven" => "roundeven_f64",
            "rint" => "roundeven_f64",
            "nearbyint" => "roundeven_f64",
            "fabs" => "abs_f64",
            "abs" => "abs_signed",
            // Float negation routes to the polymorphic `neg` (ArithSubOpcode
            // PolyNeg dispatches int-vs-float by operand type), so `fneg` and
            // the `fms = fma(a, b, -c)` helper that calls it negate floats
            // correctly.  `"fneg"` had no registry entry → nil.
            "fneg" => "neg",
            "copysign" => "copysign_f64",
            "fmod" => "fmod_f64",
            "minnum" => "minnum_f64",
            "maxnum" => "maxnum_f64",
            // LLVM-style intrinsic names (from @intrinsic("llvm.xxx.f64") declarations)
            "llvm.sqrt.f64" => "sqrt_f64",
            "llvm.sqrt.f32" => "sqrt_f32",
            "llvm.sin.f64" => "sin_f64",
            "llvm.sin.f32" => "sin_f32",
            "llvm.cos.f64" => "cos_f64",
            "llvm.cos.f32" => "cos_f32",
            "llvm.exp.f64" => "exp_f64",
            "llvm.exp.f32" => "exp_f32",
            "llvm.exp2.f64" => "exp2_f64",
            "llvm.exp2.f32" => "exp2_f32",
            "llvm.log.f64" => "log_f64",
            "llvm.log.f32" => "log_f32",
            "llvm.log2.f64" => "log2_f64",
            "llvm.log2.f32" => "log2_f32",
            "llvm.log10.f64" => "log10_f64",
            "llvm.log10.f32" => "log10_f32",
            "llvm.pow.f64" => "pow_f64",
            "llvm.pow.f32" => "pow_f32",
            "llvm.powi.f64" => "powi_f64",
            "llvm.powi.f32" => "powi_f32",
            "llvm.floor.f64" => "floor_f64",
            "llvm.floor.f32" => "floor_f32",
            "llvm.ceil.f64" => "ceil_f64",
            "llvm.ceil.f32" => "ceil_f32",
            "llvm.round.f64" => "round_f64",
            "llvm.round.f32" => "round_f32",
            "llvm.trunc.f64" => "trunc_f64",
            "llvm.trunc.f32" => "trunc_f32",
            "llvm.fabs.f64" => "abs_f64",
            "llvm.fabs.f32" => "abs_f32",
            "llvm.copysign.f64" => "copysign_f64",
            "llvm.copysign.f32" => "copysign_f32",
            "llvm.fma.f64" => "fma_f64",
            "llvm.fma.f32" => "fma_f32",
            "llvm.minnum.f64" => "minnum_f64",
            "llvm.minnum.f32" => "minnum_f32",
            "llvm.maxnum.f64" => "maxnum_f64",
            "llvm.maxnum.f32" => "maxnum_f32",
            // Float classification intrinsics
            "is_nan" => "is_nan_f64",
            "is_inf" | "is_infinite" => "is_infinite_f64",
            "is_finite" => "is_finite_f64",
            // is_normal doesn't have a dedicated entry - use is_finite as approximation
            "is_normal" => "is_finite_f64",
            // FLOAT-CLASSIFY-1 — subnormal + sign predicates (were nil).
            "is_subnormal" => "is_subnormal_f64",
            "is_sign_negative" => "is_sign_negative_f64",
            "is_sign_positive" => "is_sign_positive_f64",
            // Float special values (these exist in registry)
            "f64_infinity" | "infinity" => "f64_infinity",
            "f64_neg_infinity" => "f64_neg_infinity",
            "f64_nan" | "nan" => "f64_nan",
            // RMW names are direct registry entries. Only the original
            // load, store and compare-exchange aliases use machine words.
            "atomic_load" => "atomic_load_u64",
            "atomic_store" => "atomic_store_u64",
            "cmpxchg" | "cmpxchg_weak" => "atomic_cas_u64",
            // LLVM-canonical names for bit-manipulation intrinsics.
            //
            // `core/intrinsics/bitwise.vr` declares the public surface
            // (`clz<T>`, `clz_u32`, `clz_u64`, etc.) with bodies that call
            // `@intrinsic("ctlz", x)` — the LLVM-style name.  Without these
            // aliases, the lookup fails and `compile_intrinsic_call` emits
            // `LoadNil`, silently returning `nil` to the caller.  The
            // resulting bytecode then propagates the nil through the rest
            // of the calling expression, producing nonsense bit-arithmetic
            // (e.g. `clz_u64(1791) = nil` → `63 - 0 = 63` → wrong bsr →
            // `size_to_bin_large` mis-classifies every allocation above
            // 1024 bytes).  Discovered via
            // `core-tests/mem/size_class/property_test::law_round_trip_full_table_exhaustive`.
            //
            // Width is irrelevant for these inline-sequence intrinsics —
            // the interpreter dispatches `ArithSubOpcode::Clz / Ctz /
            // Popcnt / Bswap / BitReverse` against the 64-bit canonical
            // form regardless of the caller's declared parameter width.
            // Callers that need narrower-width semantics either bit-mask
            // before / after, or — for the typed-suffix surface (clz_u32,
            // popcnt_u32, etc.) — route through their own registry
            // entries above (lines 2948-2998).
            "ctlz" => "clz",
            "cttz" => "ctz",
            "ctpop" => "popcnt",
            // LLVM canonical i64/i32 spellings — `core/math/bits.vr`
            // declares bodyless wrappers tagged
            // `@intrinsic("llvm.ctlz.i64")` / `llvm.cttz.i64` /
            // `llvm.ctpop.i64` / `llvm.bswap.i64` (and i32 siblings).
            // Without these aliases, the user-side `compile_call`
            // intercept at `expressions.rs:4592` resolved the
            // intrinsic-name lookup to None and fell through to a
            // raw `Call` to the bodyless function → executed an
            // empty body → returned `Value::default() = Unit`,
            // surfacing as `clz(1 as UInt64) = ()` instead of 63.
            // The sister `popcnt` only worked because
            // `core/base/primitives.vr` provides a LOCAL bodied
            // wrapper `fn popcnt<T>(x: T) -> T { @intrinsic("ctpop",
            // x) }` whose `"ctpop"` alias was already wired above —
            // an asymmetry between `mount`-imported vs locally-
            // defined intrinsic wrappers that the symmetric alias
            // map below now closes.  Task #25 [E3] CLOSED.
            "llvm.x86.rdtscp" => "rdtscp",
            "llvm.ctlz.i64" | "llvm.ctlz.i32" => "clz",
            "llvm.cttz.i64" | "llvm.cttz.i32" => "ctz",
            "llvm.ctpop.i64" | "llvm.ctpop.i32" => "popcnt",
            "llvm.bswap.i64" | "llvm.bswap.i32" | "llvm.bswap.i16" => "bswap",
            "llvm.bitreverse.i64" | "llvm.bitreverse.i32" => "bitreverse",
            // Funnel shifts — `fshl(a, b, c)` and `fshr(a, b, c)` are
            // 3-operand: concatenate `a:b` into a 128-bit value, shift
            // left/right by `c`, return the appropriate half.
            //
            // Pre-fix this dispatched through `rotate_left` / `rotate_right`
            // (2-operand) — silently wrong because emit_arith_extended_binary
            // takes args[0]/args[1] only, DROPPING the third argument.
            // For `rotl<T>(x, n) = @intrinsic("fshl", x, x, n)` callers
            // this meant the amount-of-rotation was passed AS the
            // rotation-amount-input (args[1] = x, args[2] = n was dropped).
            //
            // The fix is twofold:
            //   1. The Tier-0 interpreter gained a dedicated `Fshl` /
            //      `Fshr` ArithSubOpcode (3-operand `hi, lo, amount`).
            //   2. `core/intrinsics/bitwise.vr::rotl` / `rotr` rewritten
            //      to use the canonical 2-arg `@intrinsic("rotate_left",
            //      x, n)` directly — avoiding the funnel-shift detour
            //      for the degenerate case.
            //   3. `core/intrinsics/bitwise.vr::fshl<T>(a, b, c)` and
            //      `fshr` route to the new 3-operand opcode via
            //      `InlineSequenceId::Fshl` / `Fshr` registered below.
            //
            // The aliases below stay for backward-compat in case any
            // external caller used the LLVM-canonical names, now
            // routing through the CORRECT 3-operand registry entries.
            "fshl" => "fshl_u64",
            "fshr" => "fshr_u64",
            // LLVM-canonical 3-arg funnel-shift width variants — closes
            // the bodyless-decl alias gap so any future
            // `@intrinsic("llvm.fshl.iW")` annotation on a 3-arg fn
            // resolves to the dedicated `fshl_u64` / `fshr_u64` registry
            // entry (3-operand `ArithSubOpcode::FunnelShift{Left,Right}`,
            // 0x57 / 0x58 — the correct opcodes that preserve all three
            // operands).  Arity-mismatched 2-arg declarations should
            // instead use `rotate_left` / `rotate_right` per the rule
            // pinned in `core/math/bits.vr::rotl`.
            "llvm.fshl.i64" | "llvm.fshl.i32" | "llvm.fshl.i16" => "fshl_u64",
            "llvm.fshr.i64" | "llvm.fshr.i32" | "llvm.fshr.i16" => "fshr_u64",
            _ => {
                // Strip common prefixes used in import aliases
                // e.g., intrinsic_memcpy → memcpy, intrinsic_slice_from_raw_parts_mut → slice_from_raw_parts_mut
                if let Some(stripped) = name.strip_prefix("intrinsic_")
                    && let Some(found) = INTRINSIC_REGISTRY.lookup(stripped)
                {
                    return Some(found);
                }
                // Generic fallback: try UPPER_CASE version of the name
                // This handles tensor_new → TENSOR_NEW, gpu_malloc → GPU_MALLOC, etc.
                let upper = name.to_uppercase();
                return INTRINSIC_REGISTRY.lookup(&upper);
            }
        };
        INTRINSIC_REGISTRY.lookup(alias)
    });
    resolved.map(|intrinsic| IntrinsicInfo {
        intrinsic,
        primary_opcode: intrinsic.primary_opcode(),
        is_pure: intrinsic.hints.contains(&IntrinsicHint::Pure),
        is_const_eval: intrinsic.hints.contains(&IntrinsicHint::ConstEval),
    })
}

/// Check if a name is a registered intrinsic.
#[inline]
pub fn is_intrinsic(name: &str) -> bool {
    INTRINSIC_REGISTRY.contains(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_intrinsic_lookup() {
        let info = lookup_intrinsic("add_i64").unwrap();
        assert_eq!(info.primary_opcode, Some(Opcode::AddI));
        assert!(info.is_pure);
    }

    #[test]
    fn test_atomic_intrinsic() {
        let info = lookup_intrinsic("atomic_load_u64").unwrap();
        assert_eq!(info.primary_opcode, Some(Opcode::AtomicLoad));
        assert!(!info.is_pure); // Atomics have side effects
    }

    /// T0184 — the MlExtended (0xFD) carrier is reachable from the registry,
    /// not only from the `verum_*` extern-name path in the expression codegen.
    ///
    /// Until `CodegenStrategy::MlExtendedOpcode` existed, nothing here could
    /// name a 0xFD sub-op, so `@vbc(SAMPLE_TOP_K, …)` missed this lookup — and
    /// a miss is answered by emitting `LoadNil` and returning `Ok`. The call
    /// compiled cleanly, produced nil at runtime, and reported nothing
    /// anywhere. This pins the route rather than the symptom: the sub-op each
    /// name resolves to is the one its interpreter handler reads, and the
    /// parameter count is the number of registers that handler consumes after
    /// the destination.
    #[test]
    fn ml_serving_intrinsics_route_to_their_handler_sub_opcodes() {
        use crate::instruction::MlSubOpcode;
        use crate::intrinsics::registry::CodegenStrategy;

        for (name, sub_op, params) in [
            ("SAMPLE_TOP_K", MlSubOpcode::SampleTopK, 2usize),
            ("SAMPLE_TOP_K_TOP_P", MlSubOpcode::SampleTopKTopP, 3),
            ("REPETITION_PENALTY", MlSubOpcode::RepetitionPenalty, 3),
        ] {
            let info = lookup_intrinsic(name).unwrap_or_else(|| {
                panic!("{name} is unregistered — `@vbc` would emit a silent LoadNil")
            });
            assert!(
                matches!(
                    info.intrinsic.strategy,
                    CodegenStrategy::MlExtendedOpcode(s) if s as u8 == sub_op as u8
                ),
                "{name} must target the 0xFD sub-op its handler reads, got {:?}",
                info.intrinsic.strategy
            );
            assert_eq!(
                info.intrinsic.param_count as usize, params,
                "{name} param count must match the registers its handler reads after dst"
            );
            assert_eq!(
                info.intrinsic.return_count, 1,
                "{name} produces exactly one value"
            );
        }
    }

    #[test]
    fn test_unknown_intrinsic() {
        assert!(lookup_intrinsic("nonexistent").is_none());
    }

    /// **The naming contract the Float classifier rests on** (T0718).
    ///
    /// `infer_expr_type_kind` decides that an intrinsic call yields a Float
    /// from the canonical name's `_f64` / `_f32` WIDTH SUFFIX.  That test used
    /// to be padded with 26 `starts_with` prefixes for the scalar-math
    /// families; a census over all 936 canonical names showed they captured
    /// exactly ONE entry between them — `single_thread_block_on`, an Async
    /// intrinsic caught by `starts_with("sin")` and typed Float for it — and
    /// no true positive at all, because every float-result math intrinsic
    /// already carries the suffix.  They were removed.
    ///
    /// Removing them is only safe while that stays true, and a suffix-less
    /// float intrinsic added later would be mistyped SILENTLY at a site with
    /// no test of its own.  So the contract is pinned HERE, beside the
    /// registry that must satisfy it: a Math-category entry either carries a
    /// width suffix or is one of the named constants.  Adding
    /// `fn sqrt(...)` without `_f64` fails this test, not a user's f-string.
    #[test]
    fn intrinsic_math_names_carry_a_width_suffix() {
        // Constants and the two operations with a declaration-owned width
        // have exact classifiers. RemQuo produces a tuple, never a float.
        const NAMED_EXACTLY: &[&str] = &[
            "exp10",
            "remquo",
            "f64_infinity",
            "f64_neg_infinity",
            "f64_nan",
            "f64_epsilon",
            "f32_infinity",
            "f32_neg_infinity",
            "f32_nan",
            "f32_epsilon",
        ];
        let offenders: Vec<&str> = INTRINSIC_REGISTRY
            .by_category(registry::IntrinsicCategory::Math)
            .iter()
            .copied()
            .filter(|n| {
                !n.ends_with("_f64") && !n.ends_with("_f32") && !NAMED_EXACTLY.contains(n)
            })
            .collect();
        assert!(
            offenders.is_empty(),
            "Math intrinsics with neither a width suffix nor an exact classifier \
             entry: {offenders:?}. Either name it `<op>_f64` / `<op>_f32`, or add \
             it to BOTH this list and the Float arm of `infer_expr_type_kind` \
             (verum_vbc/src/codegen/expressions.rs) — a suffix-less float \
             intrinsic is typed as unknown and renders through the tag-driven \
             path instead of the float one.",
        );
    }

    /// The false positive that motivated the census: `starts_with("sin")`
    /// captured `single_thread_block_on`, an Async intrinsic, and typed it
    /// Float.
    ///
    /// This pins the two facts the prefix removal rests on, NOT the
    /// classifier's verdict — `infer_expr_type_kind` is a method needing a
    /// built `Expr` and a codegen context, so reaching it from here would
    /// cost more setup than it proves.  What is checked: the name still
    /// begins with `sin` (so a re-added prefix would capture it again, and
    /// this test would then be guarding a live hazard rather than a
    /// historical one), and it carries no width suffix (so the rule that
    /// SURVIVED does not capture it).
    #[test]
    fn async_intrinsic_is_not_captured_by_a_math_prefix() {
        let info = lookup_intrinsic("single_thread_block_on").expect("registered");
        assert!(
            info.intrinsic.name.starts_with("sin"),
            "the capture this guards depends on the name still starting with `sin`",
        );
        assert!(
            !info.intrinsic.name.ends_with("_f64") && !info.intrinsic.name.ends_with("_f32"),
            "an Async intrinsic must not carry a float width suffix",
        );
    }
}
