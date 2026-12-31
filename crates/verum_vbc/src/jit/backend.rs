#![allow(missing_docs)]
//! Target-neutral backend contract, shared analyses, and pure-Rust IEEE-754
//! helpers for Verum-owned baseline JIT backends (`aarch64`, `x86_64`) (T6607).
//!
//! Zero external compiler/JIT dependencies and zero authored C/C++ shims.
//! Every backend emits machine code matching the exact same `JitEntryFn` ABI,
//! exit status codes, PC map layout, and deterministic Tier-0 parity semantics.

use super::verify::{
    decode_pure_unary_math_f64, ArrayElemKind, ScalarSlotKind, VerifiedInstruction,
    VerifiedScalarRegion,
};
use crate::instruction::{BitwiseOp, Instruction, MathSubOpcode};
use verum_common::List;

/// Native baseline JIT exit status codes shared by all target backends.
pub const STATUS_NORMAL_RETURN: u32 = 0;
pub const STATUS_FUEL_EXHAUSTED: u32 = 1;
pub const STATUS_DIVISION_BY_ZERO: u32 = 2;
pub const STATUS_DEOPT_TO_TIER0: u32 = 3;

/// Supported native baseline JIT CPU architectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeArch {
    AArch64,
    X86_64,
}

impl NativeArch {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AArch64 => "aarch64",
            Self::X86_64 => "x86_64",
        }
    }
}

/// Native calling convention for x86_64 code generation.
/// Exposed explicitly so both SysV AMD64 (Linux, macOS, FreeBSD) and Win64
/// (Windows) emitters can be verified from any host platform.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86CallingConv {
    /// System V AMD64 ABI (Linux, macOS, FreeBSD).
    SysV,
    /// Microsoft x64 ABI (Windows).
    Win64,
}

impl X86CallingConv {
    /// Calling convention of the current compilation target.
    #[inline]
    pub const fn host() -> Self {
        #[cfg(target_os = "windows")]
        {
            Self::Win64
        }
        #[cfg(not(target_os = "windows"))]
        {
            Self::SysV
        }
    }
}

/// Returns the native baseline JIT architecture of the current host, if any.
#[inline]
pub const fn host_native_arch() -> Option<NativeArch> {
    #[cfg(target_arch = "aarch64")]
    {
        Some(NativeArch::AArch64)
    }
    #[cfg(target_arch = "x86_64")]
    {
        Some(NativeArch::X86_64)
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        None
    }
}

/// Returns `true` when the current host `(arch, os)` has both a Verum-owned
/// native code emitter and a verified W^X executable-memory backend.
#[inline]
pub const fn host_supports_native_jit() -> bool {
    #[cfg(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows",
        )
    ))]
    {
        true
    }
    #[cfg(not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows",
        )
    )))]
    {
        false
    }
}

/// One entry mapping a VBC bytecode PC to its emitted native code byte offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PcMapEntry {
    pub vbc_pc: u32,
    pub native_offset: u32,
}

/// Target-neutral output of a baseline native code emitter before W^X mapping.
#[derive(Debug, Clone)]
pub struct EmittedCode {
    pub code: List<u8>,
    pub pc_map: List<PcMapEntry>,
    /// Exact VBC byte PCs for which a deopt stub was emitted (backedge fuel,
    /// division-by-zero, cold deopt op, or callee deopt check). Only these PCs
    /// require retained flow-sensitive `ScalarSlotKind` snapshots in `JitCache`.
    pub deopt_pcs: List<u32>,
    /// Optional byte offset within `code` of a zero-frame register-only fast
    /// leaf entry when the region is pure, deopt-free, loop-free, call-free,
    /// and fits in caller-saved registers.
    pub fast_entry_offset: Option<usize>,
}

/// Pure-Rust IEEE-754 `f64::exp` trampoline invoked by native baseline JIT
/// regions for `MathSubOpcode::ExpF64` (exact parity with Tier-0, zero C/C++).
pub(crate) extern "C" fn jit_math_exp_f64(x: f64) -> f64 {
    x.exp()
}

/// Pure-Rust IEEE-754 `f64::ln` trampoline invoked by native baseline JIT
/// regions for `MathSubOpcode::LogF64` (exact parity with Tier-0, zero C/C++).
pub(crate) extern "C" fn jit_math_ln_f64(x: f64) -> f64 {
    x.ln()
}

/// Pure-Rust saturating `f64 -> i64` truncation (`x.trunc() as i64`), matching
/// Tier-0 (`data_movement.rs`) and AArch64 `fcvtzs` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_trunc(x: f64) -> i64 {
    x.trunc() as i64
}

/// Pure-Rust saturating `f64 -> i64` floor (`x.floor() as i64`), matching Tier-0
/// and AArch64 `fcvtms` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_floor(x: f64) -> i64 {
    x.floor() as i64
}

/// Pure-Rust saturating `f64 -> i64` ceil (`x.ceil() as i64`), matching Tier-0
/// and AArch64 `fcvtps` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_ceil(x: f64) -> i64 {
    x.ceil() as i64
}

/// Pure-Rust saturating `f64 -> i64` round-half-away-from-zero (`x.round() as i64`),
/// matching Tier-0 and AArch64 `fcvtas` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_round(x: f64) -> i64 {
    x.round() as i64
}

/// Returns `true` when `region` contains an active (non-deopt) unary `ExpF64`
/// or `LogF64` instruction requiring a helper call.
pub(crate) fn has_math_helper_calls(region: &VerifiedScalarRegion) -> bool {
    region.instructions.iter().any(|item| {
        !item.deopt_to_tier0
            && matches!(
                &item.instr,
                Instruction::MathExtended { sub_op, operands }
                    if matches!(
                        decode_pure_unary_math_f64(*sub_op, operands),
                        Some((MathSubOpcode::ExpF64 | MathSubOpcode::LogF64, _, _))
                    )
            )
    })
}

/// True when signed `a / d` and `a % d` can be strength-reduced without
/// division-by-zero (`d == 0`), `i64::MIN / -1` overflow (`d == -1`), or
/// `|d|` overflow (`d == i64::MIN`).
#[inline]
pub(crate) fn can_strength_reduce_div_const(d: i64) -> bool {
    d != 0 && d != -1 && d != i64::MIN
}

/// Hacker's Delight (2nd ed., §10-4) 64-bit signed division magic multiplier
/// `(magic, shift)` computed in `u128` for overflow-free exactness across all
/// `d` with `|d| >= 2` and `d != i64::MIN`.
pub(crate) fn signed_div_magic(d: i64) -> (i64, u32) {
    debug_assert!(d.unsigned_abs() >= 2 && d != i64::MIN);
    let ad = u128::from(d.unsigned_abs());
    let two63: u128 = 1u128 << 63;
    let t: u128 = two63 + u128::from(d < 0);
    let anc: u128 = t - 1 - (t % ad);
    let mut p: u32 = 63;
    let mut q1: u128 = two63 / anc;
    let mut r1: u128 = two63 - q1 * anc;
    let mut q2: u128 = two63 / ad;
    let mut r2: u128 = two63 - q2 * ad;
    loop {
        p += 1;
        q1 <<= 1;
        r1 <<= 1;
        if r1 >= anc {
            q1 += 1;
            r1 -= anc;
        }
        q2 <<= 1;
        r2 <<= 1;
        if r2 >= ad {
            q2 += 1;
            r2 -= ad;
        }
        let delta = ad - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let mut mag = (q2 + 1) as u64 as i64;
    if d < 0 {
        mag = mag.wrapping_neg();
    }
    (mag, p - 64)
}

/// Count how many instructions in `region` branch to each instruction index.
/// `pred_counts[i] > 0` iff `i` is a branch target; `pred_counts[join] == 1`
/// lets a converted diamond preserve register cache across its eliminated join.
pub(crate) fn compute_branch_pred_counts(region: &VerifiedScalarRegion) -> List<u32> {
    let mut counts = List::with_capacity(region.instructions.len());
    counts.resize(region.instructions.len(), 0u32);
    for item in region.instructions.iter() {
        if let Some((target_idx, _, _)) = item.branch_target
            && target_idx < counts.len()
        {
            counts[target_idx] = counts[target_idx].saturating_add(1);
        }
    }
    counts
}

/// Exact region-wide backward register liveness bitset shared across backends.
pub(crate) struct RegionLiveness {
    words_per_instr: usize,
    live_in: List<u64>,
}

impl RegionLiveness {
    #[inline]
    pub(crate) fn is_live_in(&self, instr_idx: usize, reg: u16) -> bool {
        let w = usize::from(reg) / 64;
        if w >= self.words_per_instr {
            return true;
        }
        let bit = 1u64 << (usize::from(reg) & 63);
        (self.live_in[instr_idx * self.words_per_instr + w] & bit) != 0
    }
}

pub(crate) fn instr_uses_defs(
    item: &VerifiedInstruction,
    reg_count: u16,
    mut on_use: impl FnMut(u16),
    mut on_def: impl FnMut(u16),
) {
    if item.deopt_to_tier0 {
        for r in 0..reg_count {
            on_use(r);
        }
        return;
    }
    match &item.instr {
        Instruction::Nop
        | Instruction::DropTyped { .. }
        | Instruction::Jmp { .. }
        | Instruction::RetV => {}
        Instruction::Mov { dst, src }
        | Instruction::CloneTyped { dst, src, .. }
        | Instruction::Not { dst, src }
        | Instruction::CvtIF { dst, src }
        | Instruction::CvtBI { dst, src }
        | Instruction::CvtFI { dst, src, .. }
        | Instruction::CvtToF { dst, src }
        | Instruction::CvtToI { dst, src }
        | Instruction::UnaryI { dst, src, .. }
        | Instruction::UnaryF { dst, src, .. } => {
            on_use(src.0);
            on_def(dst.0);
        }
        Instruction::MathExtended { sub_op, operands } => {
            if let Some((_, dst, src)) = decode_pure_unary_math_f64(*sub_op, operands) {
                on_use(src.0);
                on_def(dst.0);
            } else {
                for r in 0..reg_count {
                    on_use(r);
                }
            }
        }
        Instruction::LoadI { dst, .. }
        | Instruction::LoadSmallI { dst, .. }
        | Instruction::LoadF { dst, .. }
        | Instruction::LoadK { dst, .. }
        | Instruction::LoadUnit { dst }
        | Instruction::LoadTrue { dst }
        | Instruction::LoadFalse { dst } => {
            on_def(dst.0);
        }
        Instruction::BinaryI { dst, a, b, .. }
        | Instruction::BinaryF { dst, a, b, .. }
        | Instruction::CmpI { dst, a, b, .. }
        | Instruction::CmpF { dst, a, b, .. } => {
            on_use(a.0);
            on_use(b.0);
            on_def(dst.0);
        }
        Instruction::Bitwise { op, dst, a, b } => {
            on_use(a.0);
            if *op != BitwiseOp::Not {
                on_use(b.0);
            }
            on_def(dst.0);
        }
        Instruction::Len { dst, arr, .. } => {
            on_use(arr.0);
            on_def(dst.0);
        }
        Instruction::GetE { dst, arr, idx } => {
            on_use(arr.0);
            on_use(idx.0);
            on_def(dst.0);
        }
        Instruction::SetE { arr, idx, value } => {
            on_use(arr.0);
            on_use(idx.0);
            on_use(value.0);
        }
        Instruction::GetF { dst, obj, .. } => {
            on_use(obj.0);
            on_def(dst.0);
        }
        Instruction::SetF { obj, value, .. } => {
            on_use(obj.0);
            on_use(value.0);
        }
        Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
            on_use(cond.0);
        }
        Instruction::JmpCmp { a, b, .. } => {
            on_use(a.0);
            on_use(b.0);
        }
        Instruction::Call { dst, args, .. } => {
            for k in 0..u16::from(args.count) {
                on_use(args.start.0 + k);
            }
            on_def(dst.0);
        }
        Instruction::Ret { value } => {
            on_use(value.0);
        }
        _ => {
            for r in 0..reg_count {
                on_use(r);
            }
        }
    }
}

pub(crate) fn compute_region_liveness(region: &VerifiedScalarRegion) -> RegionLiveness {
    let n = region.instructions.len();
    let reg_count = region.register_count.max(1);
    let words = usize::from(reg_count).div_ceil(64).max(1);
    let mut uses = List::with_capacity(n * words);
    uses.resize(n * words, 0u64);
    let mut defs = List::with_capacity(n * words);
    defs.resize(n * words, 0u64);
    for (i, item) in region.instructions.iter().enumerate() {
        let base = i * words;
        instr_uses_defs(
            item,
            reg_count,
            |r| {
                let w = usize::from(r) / 64;
                if w < words {
                    uses[base + w] |= 1u64 << (usize::from(r) & 63);
                }
            },
            |r| {
                let w = usize::from(r) / 64;
                if w < words {
                    defs[base + w] |= 1u64 << (usize::from(r) & 63);
                }
            },
        );
    }
    let mut live_in = List::with_capacity(n * words);
    live_in.resize(n * words, 0u64);
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let item = &region.instructions[i];
            let base = i * words;
            let (s0, s1) = match &item.instr {
                Instruction::Ret { .. } | Instruction::RetV => (None, None),
                Instruction::Jmp { .. } => (
                    item.branch_target.map(|(t, _, _)| t).filter(|&t| t < n),
                    None,
                ),
                Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. } => (
                    item.branch_target.map(|(t, _, _)| t).filter(|&t| t < n),
                    (i + 1 < n).then_some(i + 1),
                ),
                _ => ((i + 1 < n).then_some(i + 1), None),
            };
            for w in 0..words {
                let mut out_w = 0u64;
                if let Some(t) = s0 {
                    out_w |= live_in[t * words + w];
                }
                if let Some(t) = s1 {
                    out_w |= live_in[t * words + w];
                }
                let in_w = uses[base + w] | (out_w & !defs[base + w]);
                if in_w != live_in[base + w] {
                    live_in[base + w] = in_w;
                    changed = true;
                }
            }
        }
    }
    RegionLiveness {
        words_per_instr: words,
        live_in,
    }
}

/// Returns `true` when `region` contains an active `CvtFI` or Float `CvtToI`
/// instruction that may invoke a host C-ABI helper call on x86_64.
pub(crate) fn has_x86_cvt_fi_calls(region: &VerifiedScalarRegion) -> bool {
    region.instructions.iter().any(|item| {
        !item.deopt_to_tier0
            && match &item.instr {
                Instruction::CvtFI { .. } => true,
                Instruction::CvtToI { src, .. } => {
                    item.in_slot_kinds.get(usize::from(src.0)).copied()
                        == Some(ScalarSlotKind::Float)
                }
                _ => false,
            }
    })
}

/// One loop-invariant GPR allocation chosen by [`compute_loop_reg_plan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoopGprAlloc {
    /// Whole-region monomorphic `Int`/`Bool` register promoted to a callee-saved GPR.
    PromotedInt(u16),
    /// Loop-invariant `JitArrayView.data` pointer for `view_idx`.
    ViewData(u8),
    /// Loop-invariant `JitArrayView.len` value for `view_idx`.
    ViewLen(u8),
}

/// Target-neutral loop register promotion and view-pinning plan for a single
/// [`VerifiedScalarRegion`].
#[derive(Debug, Clone, Default)]
pub(crate) struct LoopRegPlan {
    pub gprs: List<LoopGprAlloc>,
    pub promoted_floats: List<u16>,
}

/// Compute loop-nest-weighted callee-saved GPR/FP register promotions and
/// loop-invariant view (`data`/`len`) pinnings for a region containing at
/// least one backedge (`region.has_backedge`).
///
/// Soundness invariants guaranteed by this planner:
/// 1. Every promoted Int/Bool or Float register is strictly monomorphic across
///    the entire region: every live read has the exact matching `ScalarSlotKind`
///    and every write enters the corresponding typed emitter path.
/// 2. No `view_params` register or `Unit`/`ArrayView`/`RecordView`/`Unknown`
///    register is ever promoted.
/// 3. Inner loops dominate outer loops exponentially (`8^depth`), and registers
///    live across a backedge header are prioritized over short-lived temps.
pub(crate) fn compute_loop_reg_plan(
    region: &VerifiedScalarRegion,
    liveness: Option<&RegionLiveness>,
    max_gprs: usize,
    max_floats: usize,
) -> LoopRegPlan {
    if !region.has_backedge || (max_gprs == 0 && max_floats == 0) {
        return LoopRegPlan::default();
    }
    let n = region.instructions.len();
    let reg_count = usize::from(region.register_count).min(4096);
    if n == 0 || reg_count == 0 {
        return LoopRegPlan::default();
    }

    // 1. Exponential loop-nest instruction weighting (1 outside loops; 8, 64, 512... inside).
    let mut weights: List<u32> = List::with_capacity(n);
    weights.resize(n, 1u32);
    let mut backedge_targets: List<usize> = List::new();
    for (idx, item) in region.instructions.iter().enumerate() {
        if let Some((target_idx, _, true)) = item.branch_target
            && target_idx < n
        {
            if !backedge_targets.contains(&target_idx) {
                backedge_targets.push(target_idx);
            }
            let lo = target_idx.min(idx);
            let hi = idx.min(n - 1);
            for k in lo..=hi {
                weights[k] = weights[k].saturating_mul(8).min(4096);
            }
        }
    }
    if backedge_targets.is_empty() {
        return LoopRegPlan::default();
    }

    let owned_liveness;
    let liv = match liveness {
        Some(l) => l,
        None => {
            owned_liveness = compute_region_liveness(region);
            &owned_liveness
        }
    };

    let mut live_at_header: List<bool> = List::with_capacity(reg_count);
    live_at_header.resize(reg_count, false);
    for &t in backedge_targets.iter() {
        for r in 0..reg_count {
            if liv.is_live_in(t, r as u16) {
                live_at_header[r] = true;
            }
        }
    }

    // 2. Strict whole-region monomorphism analysis + loop-weighted use/def scoring.
    let mut int_ok: List<bool> = List::with_capacity(reg_count);
    int_ok.resize(reg_count, true);
    let mut float_ok: List<bool> = List::with_capacity(reg_count);
    float_ok.resize(reg_count, true);
    let mut int_use: List<u32> = List::with_capacity(reg_count);
    int_use.resize(reg_count, 0);
    let mut int_def: List<u32> = List::with_capacity(reg_count);
    int_def.resize(reg_count, 0);
    let mut int_non_small_const_def: List<bool> = List::with_capacity(reg_count);
    int_non_small_const_def.resize(reg_count, false);
    let mut float_use: List<u32> = List::with_capacity(reg_count);
    float_use.resize(reg_count, 0);
    let mut float_def: List<u32> = List::with_capacity(reg_count);
    float_def.resize(reg_count, 0);

    for vp in region.view_params.iter() {
        let r = usize::from(vp.param_idx);
        if r < reg_count {
            int_ok[r] = false;
            float_ok[r] = false;
        }
    }

    let num_views = region.view_params.len();
    let mut view_data_score: List<u32> = List::with_capacity(num_views);
    view_data_score.resize(num_views, 0);
    let mut view_len_score: List<u32> = List::with_capacity(num_views);
    view_len_score.resize(num_views, 0);

    let disqualify_all = |iok: &mut List<bool>, fok: &mut List<bool>| {
        for r in 0..reg_count {
            iok[r] = false;
            fok[r] = false;
        }
    };

    for (idx, item) in region.instructions.iter().enumerate() {
        let w = weights[idx];
        let in_loop = w >= 8;

        for (r, &k) in item.in_slot_kinds.iter().enumerate().take(reg_count) {
            match k {
                ScalarSlotKind::Float => int_ok[r] = false,
                ScalarSlotKind::Int | ScalarSlotKind::Bool => float_ok[r] = false,
                ScalarSlotKind::Unit
                | ScalarSlotKind::ArrayView { .. }
                | ScalarSlotKind::RecordView { .. } => {
                    int_ok[r] = false;
                    float_ok[r] = false;
                }
                ScalarSlotKind::Unknown | ScalarSlotKind::Dead => {}
            }
        }

        if item.deopt_to_tier0 {
            continue;
        }

        let kind_of = |r: u16| -> ScalarSlotKind {
            item.in_slot_kinds
                .get(usize::from(r))
                .copied()
                .unwrap_or(ScalarSlotKind::Unknown)
        };
        let next_kind_of = |r: u16| -> ScalarSlotKind {
            region
                .instructions
                .get(idx + 1)
                .and_then(|next| next.in_slot_kinds.get(usize::from(r)).copied())
                .unwrap_or(ScalarSlotKind::Unknown)
        };

        macro_rules! use_int {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    float_ok[r] = false;
                    if !matches!(kind_of($reg), ScalarSlotKind::Int | ScalarSlotKind::Bool) {
                        int_ok[r] = false;
                    } else if in_loop {
                        int_use[r] = int_use[r].saturating_add(w);
                    }
                }
            }};
        }
        macro_rules! use_float {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    int_ok[r] = false;
                    if kind_of($reg) != ScalarSlotKind::Float {
                        float_ok[r] = false;
                    } else if in_loop {
                        float_use[r] = float_use[r].saturating_add(w);
                    }
                }
            }};
        }
        macro_rules! def_int {
            ($reg:expr, $non_small_const:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    float_ok[r] = false;
                    if $non_small_const {
                        int_non_small_const_def[r] = true;
                    }
                    if in_loop {
                        int_def[r] = int_def[r].saturating_add(w);
                    }
                }
            }};
        }
        macro_rules! def_float {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    int_ok[r] = false;
                    if in_loop {
                        float_def[r] = float_def[r].saturating_add(w);
                    }
                }
            }};
        }
        macro_rules! disq {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    int_ok[r] = false;
                    float_ok[r] = false;
                }
            }};
        }

        match &item.instr {
            Instruction::Nop
            | Instruction::DropTyped { .. }
            | Instruction::Jmp { .. }
            | Instruction::RetV => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if dst != src {
                    match kind_of(src.0) {
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => {
                            use_int!(src.0);
                            def_int!(dst.0, true);
                        }
                        ScalarSlotKind::Float => {
                            use_float!(src.0);
                            def_float!(dst.0);
                        }
                        _ => {
                            disq!(src.0);
                            disq!(dst.0);
                        }
                    }
                }
            }
            Instruction::LoadI { dst, value } => {
                def_int!(dst.0, !(0..4096).contains(value));
            }
            Instruction::LoadSmallI { dst, value } => {
                def_int!(dst.0, *value < 0);
            }
            Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                def_int!(dst.0, false);
            }
            Instruction::LoadF { dst, .. } => {
                def_float!(dst.0);
            }
            Instruction::LoadK { dst, .. } => match next_kind_of(dst.0) {
                ScalarSlotKind::Float => def_float!(dst.0),
                ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                _ => disq!(dst.0),
            },
            Instruction::LoadUnit { dst } => {
                disq!(dst.0);
            }
            Instruction::Not { dst, src }
            | Instruction::CvtBI { dst, src }
            | Instruction::UnaryI { dst, src, .. } => {
                use_int!(src.0);
                def_int!(dst.0, true);
            }
            Instruction::CvtIF { dst, src } => {
                use_int!(src.0);
                def_float!(dst.0);
            }
            Instruction::CvtFI { dst, src, .. } => {
                use_float!(src.0);
                def_int!(dst.0, true);
            }
            Instruction::CvtToF { dst, src } => match kind_of(src.0) {
                ScalarSlotKind::Int | ScalarSlotKind::Bool => {
                    use_int!(src.0);
                    def_float!(dst.0);
                }
                ScalarSlotKind::Float => {
                    if dst != src {
                        use_float!(src.0);
                        def_float!(dst.0);
                    }
                }
                _ => {
                    disq!(src.0);
                    disq!(dst.0);
                }
            },
            Instruction::CvtToI { dst, src } => match kind_of(src.0) {
                ScalarSlotKind::Int => {
                    if dst != src {
                        use_int!(src.0);
                        def_int!(dst.0, true);
                    }
                }
                ScalarSlotKind::Bool => {
                    use_int!(src.0);
                    def_int!(dst.0, true);
                }
                ScalarSlotKind::Float => {
                    use_float!(src.0);
                    def_int!(dst.0, true);
                }
                _ => {
                    disq!(src.0);
                    disq!(dst.0);
                }
            },
            Instruction::BinaryI { dst, a, b, .. } | Instruction::CmpI { dst, a, b, .. } => {
                use_int!(a.0);
                use_int!(b.0);
                def_int!(dst.0, true);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                use_int!(a.0);
                if *op != BitwiseOp::Not {
                    use_int!(b.0);
                }
                def_int!(dst.0, true);
            }
            Instruction::BinaryF { dst, a, b, .. } => {
                use_float!(a.0);
                use_float!(b.0);
                def_float!(dst.0);
            }
            Instruction::UnaryF { dst, src, .. } => {
                use_float!(src.0);
                def_float!(dst.0);
            }
            Instruction::MathExtended { sub_op, operands } => {
                if let Some((_, dst, src)) = decode_pure_unary_math_f64(*sub_op, operands) {
                    use_float!(src.0);
                    def_float!(dst.0);
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::CmpF { dst, a, b, .. } => {
                use_float!(a.0);
                use_float!(b.0);
                def_int!(dst.0, true);
            }
            Instruction::Len { dst, arr, .. } => {
                if let ScalarSlotKind::ArrayView { view_idx, .. } = kind_of(arr.0)
                    && in_loop
                    && usize::from(view_idx) < num_views
                {
                    view_len_score[usize::from(view_idx)] =
                        view_len_score[usize::from(view_idx)].saturating_add(w);
                }
                disq!(arr.0);
                def_int!(dst.0, true);
            }
            Instruction::GetE { dst, arr, idx: idx_reg } => {
                disq!(arr.0);
                use_int!(idx_reg.0);
                if let ScalarSlotKind::ArrayView { view_idx, elem, .. } = kind_of(arr.0) {
                    if in_loop && usize::from(view_idx) < num_views {
                        let vi = usize::from(view_idx);
                        view_data_score[vi] = view_data_score[vi].saturating_add(w);
                        view_len_score[vi] = view_len_score[vi].saturating_add(w);
                    }
                    match elem {
                        ArrayElemKind::Float => def_float!(dst.0),
                        ArrayElemKind::Int => def_int!(dst.0, true),
                    }
                } else {
                    disq!(dst.0);
                }
            }
            Instruction::SetE { arr, idx: idx_reg, value } => {
                disq!(arr.0);
                use_int!(idx_reg.0);
                if let ScalarSlotKind::ArrayView { view_idx, elem, .. } = kind_of(arr.0) {
                    if in_loop && usize::from(view_idx) < num_views {
                        let vi = usize::from(view_idx);
                        view_data_score[vi] = view_data_score[vi].saturating_add(w);
                        view_len_score[vi] = view_len_score[vi].saturating_add(w);
                    }
                    match elem {
                        ArrayElemKind::Float => use_float!(value.0),
                        ArrayElemKind::Int => use_int!(value.0),
                    }
                } else {
                    disq!(value.0);
                }
            }
            Instruction::GetF { dst, obj, .. } => {
                disq!(obj.0);
                if let ScalarSlotKind::RecordView { view_idx, .. } = kind_of(obj.0) {
                    let vi = usize::from(view_idx);
                    match item.resolved_field_kind {
                        Some(ScalarSlotKind::Float) => {
                            if in_loop && vi < num_views {
                                view_data_score[vi] = view_data_score[vi].saturating_add(w);
                            }
                            def_float!(dst.0);
                        }
                        Some(ScalarSlotKind::Int | ScalarSlotKind::Bool) => {
                            if in_loop && vi < num_views {
                                view_data_score[vi] = view_data_score[vi].saturating_add(w);
                            }
                            def_int!(dst.0, true);
                        }
                        _ => disq!(dst.0),
                    }
                } else {
                    disq!(dst.0);
                }
            }
            Instruction::SetF { obj, value, .. } => {
                disq!(obj.0);
                if let ScalarSlotKind::RecordView { view_idx, .. } = kind_of(obj.0) {
                    let vi = usize::from(view_idx);
                    if in_loop && vi < num_views {
                        view_data_score[vi] = view_data_score[vi].saturating_add(w);
                    }
                    match item.resolved_field_kind {
                        Some(ScalarSlotKind::Float) => use_float!(value.0),
                        Some(ScalarSlotKind::Int | ScalarSlotKind::Bool) => use_int!(value.0),
                        _ => disq!(value.0),
                    }
                } else {
                    disq!(value.0);
                }
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                use_int!(cond.0);
            }
            Instruction::JmpCmp { a, b, .. } => {
                use_int!(a.0);
                use_int!(b.0);
            }
            Instruction::Call { dst, args, .. } => {
                if item.native_callee.is_none() && item.const_bits.is_some() {
                    match next_kind_of(dst.0) {
                        ScalarSlotKind::Float => def_float!(dst.0),
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                        _ => disq!(dst.0),
                    }
                } else if let Some(nc) = item.native_callee {
                    for k in 0..u16::from(args.count) {
                        let ar = args.start.0 + k;
                        match kind_of(ar) {
                            ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(ar),
                            ScalarSlotKind::Float => use_float!(ar),
                            _ => disq!(ar),
                        }
                    }
                    if nc.fast_entry_ptr.is_some()
                        || matches!(
                            nc.callee_return_kind,
                            ScalarSlotKind::Int | ScalarSlotKind::Bool
                        )
                    {
                        def_int!(dst.0, true);
                    } else if nc.callee_return_kind == ScalarSlotKind::Float {
                        def_float!(dst.0);
                    } else {
                        disq!(dst.0);
                    }
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::Ret { value } => match kind_of(value.0) {
                ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(value.0),
                ScalarSlotKind::Float => use_float!(value.0),
                _ => disq!(value.0),
            },
            _ => {
                disqualify_all(&mut int_ok, &mut float_ok);
            }
        }
    }

    // 3. Rank GPR candidates (promoted monomorphic Ints + pinned view data/len).
    let mut plan = LoopRegPlan::default();
    if max_gprs > 0 {
        let mut gpr_cands: List<(u32, u8, u16, LoopGprAlloc)> = List::new();
        for r in 0..reg_count {
            if !int_ok[r] {
                continue;
            }
            let base = int_use[r].saturating_add(int_def[r].saturating_mul(2));
            if base < 8 {
                continue;
            }
            // Don't spend a precious callee-saved GPR on a short-lived small
            // constant temp that basic-block `known_const` already folds.
            if !live_at_header[r] && !int_non_small_const_def[r] {
                continue;
            }
            let score = if live_at_header[r] {
                base.saturating_add(16)
            } else {
                base / 2
            };
            if score >= 8 {
                gpr_cands.push((score, 0, r as u16, LoopGprAlloc::PromotedInt(r as u16)));
            }
        }
        for v in 0..num_views {
            if view_data_score[v] >= 8 {
                let score = view_data_score[v].saturating_mul(2);
                gpr_cands.push((score, 1, v as u16, LoopGprAlloc::ViewData(v as u8)));
            }
            if view_len_score[v] >= 8 {
                let score = view_len_score[v].saturating_mul(2);
                gpr_cands.push((score, 2, v as u16, LoopGprAlloc::ViewLen(v as u8)));
            }
        }
        gpr_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
        for &(_, _, _, alloc) in gpr_cands.iter().take(max_gprs) {
            plan.gprs.push(alloc);
        }
    }

    // 4. Rank Float candidates (monomorphic Floats promoted to D8..D15 / XMM10..XMM15).
    if max_floats > 0 {
        let mut fp_cands: List<(u32, u16)> = List::new();
        for r in 0..reg_count {
            if !float_ok[r] {
                continue;
            }
            let base = float_use[r].saturating_add(float_def[r].saturating_mul(2));
            if base < 8 {
                continue;
            }
            let score = if live_at_header[r] {
                base.saturating_add(64)
            } else {
                base
            };
            fp_cands.push((score, r as u16));
        }
        fp_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for &(_, r) in fp_cands.iter().take(max_floats) {
            plan.promoted_floats.push(r);
        }
    }

    plan
}
