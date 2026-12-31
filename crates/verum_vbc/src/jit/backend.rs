#![allow(missing_docs)]
//! Target-neutral backend contract, shared analyses, and pure-Rust IEEE-754
//! helpers for Verum-owned baseline JIT backends (`aarch64`, `x86_64`) (T6607).
//!
//! Zero external compiler/JIT dependencies and zero authored C/C++ shims.
//! Every backend emits machine code matching the exact same `JitEntryFn` ABI,
//! exit status codes, PC map layout, and deterministic Tier-0 parity semantics.

use super::verify::{decode_pure_unary_math_f64, VerifiedInstruction, VerifiedScalarRegion};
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
