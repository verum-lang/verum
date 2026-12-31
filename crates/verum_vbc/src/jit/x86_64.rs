#![allow(missing_docs)]
//! Compact, Verum-owned x86_64 baseline machine-code emitter (T6607).
//!
//! Zero external compiler/JIT crates (no Cranelift, no LLVM) and zero authored
//! C/C++ shims. Emits verified x86_64 + SSE2 instructions directly from a
//! [`VerifiedScalarRegion`] for BOTH:
//! - **System V AMD64 ABI** (Linux, macOS Intel/Rosetta 2, FreeBSD), and
//! - **Microsoft x64 ABI** (Windows),
//!
//! with 100% behavioral parity against Tier-0 and `aarch64.rs`:
//! - Exact `JitEntryFn` ABI and `STATUS_*` codes,
//! - Basic-block write-through GPR + XMM register caches,
//! - Signed 64-bit constant division/remainder strength reduction (Hacker's
//!   Delight §10-4) plus `i64::MIN / -1` safe wrapping (zero `#DE` SIGFPE),
//! - NaN-exact IEEE-754 `ucomisd` comparisons with fused `Cmp+JmpIf`/`JmpNot`,
//! - Pure-SSE2 saturating `CvtFI` matching Tier-0 & AArch64 on NaN/±Inf/overflow,
//! - Flag-preserving `lea r14, [r14 + steps]` metered retirement,
//! - Bounds- & tag-checked `List`/`FixedArray`/`Record` `JitArrayView` ops,
//! - Direct native `Call` (scalar, view-forwarding, constant getter, fast leaf),
//! - Mid-function OSR loops, cold-deopt barriers, and exact `PcMapEntry` tables.

use super::backend::{
    can_strength_reduce_div_const, compute_branch_pred_counts, compute_loop_reg_plan,
    has_math_helper_calls, has_x86_cvt_fi_calls, jit_f64_to_i64_ceil, jit_f64_to_i64_floor,
    jit_f64_to_i64_round, jit_f64_to_i64_trunc, jit_math_exp_f64, jit_math_ln_f64,
    signed_div_magic, EmittedCode, LoopGprAlloc, PcMapEntry, X86CallingConv, STATUS_DEOPT_TO_TIER0,
    STATUS_DIVISION_BY_ZERO, STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN,
};
use super::verify::{
    decode_pure_unary_math_f64, ArrayElemKind, ScalarSlotKind, VerifiedScalarRegion,
};
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode, Instruction, MathSubOpcode,
    UnaryFloatOp, UnaryIntOp,
};
use crate::typed_facts::ValueRep;
use verum_common::List;

pub type EmittedX86_64 = EmittedCode;

// Hardware GPR encodings (0..15):
const RAX: u8 = 0; // scratch / return / idiv lo
const RCX: u8 = 1; // scratch / shift count (cl) / Win64 arg1
const RDX: u8 = 2; // scratch / idiv hi / Win64 arg2
const RBX: u8 = 3; // callee-saved: regs (*mut i64)
const RSP: u8 = 4; // stack pointer
const RBP: u8 = 5; // callee-saved: frame pointer
const RSI: u8 = 6; // GPR cache (saved in Win64 prologue)
const RDI: u8 = 7; // GPR cache (saved in Win64 prologue)
const R8: u8 = 8; // GPR cache / arg
const R9: u8 = 9; // GPR cache / arg
const R10: u8 = 10; // scratch A (volatile on SysV + Win64)
const R11: u8 = 11; // scratch B (volatile on SysV + Win64)
const R12: u8 = 12; // callee-saved: views (*const JitArrayView)
const R13: u8 = 13; // callee-saved: rem_fuel (u64)
const R14: u8 = 14; // callee-saved: retired step accumulator (u64)
const R15: u8 = 15; // callee-saved: GPR cache slot

// Basic-block write-through GPR cache: never overlaps scratch (RAX/RCX/RDX/R10/R11)
// or pinned frame regs (RBX/RSP/RBP/R12/R13/R14). When `R15` is reserved for a
// loop-pinned view field or promoted Int register, `CACHE_GPRS_NO_R15` is used.
const CACHE_GPRS_FULL: [u8; 5] = [RSI, RDI, R8, R9, R15];
const CACHE_GPRS_NO_R15: [u8; 4] = [RSI, RDI, R8, R9];

// Internal fast-leaf calling convention (all 4 regs volatile on BOTH SysV & Win64):
const FAST_LEAF_ARG_REGS: [u8; 4] = [RCX, RDX, R8, R9];

// XMM encodings (0..15):
// XMM0 & XMM1 are scratch; XMM2..XMM5 are volatile on BOTH SysV & Win64,
// XMM6..XMM9 are additionally volatile on SysV, and XMM10..XMM15 are reserved
// for whole-region loop Float promotion on call-free SysV loops (zero spill cost).
const XMM0: u8 = 0;
const XMM1: u8 = 1;
const FP_CACHE_SYSV: [u8; 8] = [2, 3, 4, 5, 6, 7, 8, 9];
const FP_CACHE_WIN64: [u8; 4] = [2, 3, 4, 5];
const LOOP_FP_SYSV: [u8; 6] = [10, 11, 12, 13, 14, 15];

// x86_64 condition codes (`0F 80+cc` / `0F 90+cc` / `0F 40+cc`):
const CC_AE: u8 = 0x3; // unsigned >= (CF=0)
const CC_E: u8 = 0x4; // == (ZF=1)
const CC_NE: u8 = 0x5; // != (ZF=0)
const CC_A: u8 = 0x7; // unsigned > (CF=0 && ZF=0)
const CC_S: u8 = 0x8; // sign negative (SF=1)
const CC_P: u8 = 0xA; // parity / NaN (PF=1)
const CC_NP: u8 = 0xB; // no parity / ordered (PF=0)
const CC_L: u8 = 0xC; // signed <
const CC_GE: u8 = 0xD; // signed >=
const CC_LE: u8 = 0xE; // signed <=
const CC_G: u8 = 0xF; // signed >

#[inline]
fn cmp_int_cc(op: CompareOp) -> u8 {
    match op {
        CompareOp::Eq => CC_E,
        CompareOp::Ne => CC_NE,
        CompareOp::Lt => CC_L,
        CompareOp::Le => CC_LE,
        CompareOp::Gt => CC_G,
        CompareOp::Ge => CC_GE,
    }
}

/// Compact Verum-owned x86_64 + SSE2 machine-code assembler.
struct X86Assembler {
    bytes: List<u8>,
}

impl X86Assembler {
    fn new() -> Self {
        Self {
            bytes: List::with_capacity(256),
        }
    }

    #[inline]
    fn pos(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    fn byte_pos(&self) -> u32 {
        self.bytes.len() as u32
    }

    #[inline]
    fn push(&mut self, b: u8) {
        self.bytes.push(b);
    }

    #[inline]
    fn extend(&mut self, slice: &[u8]) {
        self.bytes.extend_from_slice(slice);
    }

    #[inline]
    fn emit_rex(&mut self, w: bool, r: u8, x: u8, b: u8) {
        let rex = 0x40
            | (u8::from(w) << 3)
            | (((r >> 3) & 1) << 2)
            | (((x >> 3) & 1) << 1)
            | ((b >> 3) & 1);
        if rex != 0x40 {
            self.push(rex);
        }
    }

    #[inline]
    fn emit_modrm_reg(&mut self, reg: u8, rm: u8) {
        self.push(0xC0 | ((reg & 7) << 3) | (rm & 7));
    }

    /// Encode `[base + disp]` cleanly for all 16 GPRs, including `RSP`/`R12`
    /// (requires SIB `0x24`) and `RBP`/`R13` with `disp == 0` (requires `disp8 = 0`).
    #[inline]
    fn emit_modrm_disp(&mut self, reg: u8, base: u8, disp: i32) {
        let r_low = (reg & 7) << 3;
        let b_low = base & 7;
        if disp == 0 && b_low != 5 {
            self.push(r_low | b_low);
            if b_low == 4 {
                self.push(0x24);
            }
        } else if (-128..=127).contains(&disp) {
            self.push(0x40 | r_low | b_low);
            if b_low == 4 {
                self.push(0x24);
            }
            self.push(disp as i8 as u8);
        } else {
            self.push(0x80 | r_low | b_low);
            if b_low == 4 {
                self.push(0x24);
            }
            self.extend(&disp.to_le_bytes());
        }
    }

    /// Encode `[base + idx * 8]` for all GPRs (`idx` must not be `RSP`).
    #[inline]
    fn emit_modrm_sib8(&mut self, reg: u8, base: u8, idx: u8) {
        debug_assert!(idx != RSP, "RSP cannot be an x86_64 SIB index register");
        let r_low = (reg & 7) << 3;
        let b_low = base & 7;
        let i_low = idx & 7;
        let sib = (3 << 6) | (i_low << 3) | b_low;
        if b_low == 5 {
            self.push(0x40 | r_low | 4);
            self.push(sib);
            self.push(0);
        } else {
            self.push(r_low | 4);
            self.push(sib);
        }
    }

    fn emit_push(&mut self, r: u8) {
        if r >= 8 {
            self.push(0x41);
        }
        self.push(0x50 + (r & 7));
    }

    fn emit_pop(&mut self, r: u8) {
        if r >= 8 {
            self.push(0x41);
        }
        self.push(0x58 + (r & 7));
    }

    fn emit_ret(&mut self) {
        self.push(0xC3);
    }

    fn emit_mov_rr(&mut self, dst: u8, src: u8) {
        if dst == src {
            return;
        }
        self.emit_rex(true, src, 0, dst);
        self.push(0x89);
        self.emit_modrm_reg(src, dst);
    }

    /// Flag-preserving 64-bit constant load into `dst`.
    fn emit_mov_i64(&mut self, dst: u8, imm: i64) {
        if (0..=i64::from(u32::MAX)).contains(&imm) {
            if dst >= 8 {
                self.push(0x41);
            }
            self.push(0xB8 + (dst & 7));
            self.extend(&(imm as u32).to_le_bytes());
        } else if (i64::from(i32::MIN)..=i64::from(i32::MAX)).contains(&imm) {
            self.emit_rex(true, 0, 0, dst);
            self.push(0xC7);
            self.emit_modrm_reg(0, dst);
            self.extend(&(imm as i32).to_le_bytes());
        } else {
            self.emit_rex(true, 0, 0, dst);
            self.push(0xB8 + (dst & 7));
            self.extend(&imm.to_le_bytes());
        }
    }

    fn emit_load_i64(&mut self, dst: u8, base: u8, disp: i32) {
        self.emit_rex(true, dst, 0, base);
        self.push(0x8B);
        self.emit_modrm_disp(dst, base, disp);
    }

    fn emit_store_i64(&mut self, base: u8, disp: i32, src: u8) {
        self.emit_rex(true, src, 0, base);
        self.push(0x89);
        self.emit_modrm_disp(src, base, disp);
    }

    fn emit_store_u32(&mut self, base: u8, disp: i32, src: u8) {
        self.emit_rex(false, src, 0, base);
        self.push(0x89);
        self.emit_modrm_disp(src, base, disp);
    }

    fn emit_load_sib8(&mut self, dst: u8, base: u8, idx: u8) {
        self.emit_rex(true, dst, idx, base);
        self.push(0x8B);
        self.emit_modrm_sib8(dst, base, idx);
    }

    fn emit_store_sib8(&mut self, base: u8, idx: u8, src: u8) {
        self.emit_rex(true, src, idx, base);
        self.push(0x89);
        self.emit_modrm_sib8(src, base, idx);
    }

    /// Flag-preserving `dst = base + disp`.
    fn emit_lea_disp(&mut self, dst: u8, base: u8, disp: i32) {
        self.emit_rex(true, dst, 0, base);
        self.push(0x8D);
        self.emit_modrm_disp(dst, base, disp);
    }

    fn emit_alu_rr(&mut self, opcode: u8, dst: u8, src: u8) {
        self.emit_rex(true, src, 0, dst);
        self.push(opcode);
        self.emit_modrm_reg(src, dst);
    }

    fn emit_add_rr(&mut self, dst: u8, src: u8) {
        self.emit_alu_rr(0x01, dst, src);
    }

    fn emit_sub_rr(&mut self, dst: u8, src: u8) {
        self.emit_alu_rr(0x29, dst, src);
    }

    fn emit_and_rr(&mut self, dst: u8, src: u8) {
        self.emit_alu_rr(0x21, dst, src);
    }

    fn emit_or_rr(&mut self, dst: u8, src: u8) {
        self.emit_alu_rr(0x09, dst, src);
    }

    fn emit_xor_rr(&mut self, dst: u8, src: u8) {
        self.emit_alu_rr(0x31, dst, src);
    }

    /// Sets RFLAGS from `a - b` (`CMP r/m64, r64`).
    fn emit_cmp_rr(&mut self, a: u8, b: u8) {
        self.emit_alu_rr(0x39, a, b);
    }

    fn emit_test_rr(&mut self, a: u8, b: u8) {
        self.emit_alu_rr(0x85, a, b);
    }

    fn emit_alu_imm(&mut self, ext: u8, dst: u8, imm: i32) {
        self.emit_rex(true, 0, 0, dst);
        if (-128..=127).contains(&imm) {
            self.push(0x83);
            self.emit_modrm_reg(ext, dst);
            self.push(imm as i8 as u8);
        } else {
            self.push(0x81);
            self.emit_modrm_reg(ext, dst);
            self.extend(&imm.to_le_bytes());
        }
    }

    fn emit_add_imm(&mut self, dst: u8, imm: i32) {
        if imm != 0 {
            self.emit_alu_imm(0, dst, imm);
        }
    }

    fn emit_sub_imm(&mut self, dst: u8, imm: i32) {
        if imm != 0 {
            self.emit_alu_imm(5, dst, imm);
        }
    }

    fn emit_cmp_imm(&mut self, a: u8, imm: i32) {
        self.emit_alu_imm(7, a, imm);
    }

    fn emit_imul_rr(&mut self, dst: u8, src: u8) {
        self.emit_rex(true, dst, 0, src);
        self.push(0x0F);
        self.push(0xAF);
        self.emit_modrm_reg(dst, src);
    }

    /// Signed 64x64 -> 128-bit multiply: `RDX:RAX = RAX * src`.
    fn emit_imul_one(&mut self, src: u8) {
        self.emit_rex(true, 0, 0, src);
        self.push(0xF7);
        self.emit_modrm_reg(5, src);
    }

    /// Signed 128 / 64 divide: `RAX = (RDX:RAX) / src`, `RDX = rem`.
    fn emit_idiv_one(&mut self, src: u8) {
        self.emit_rex(true, 0, 0, src);
        self.push(0xF7);
        self.emit_modrm_reg(7, src);
    }

    fn emit_cqo(&mut self) {
        self.extend(&[0x48, 0x99]);
    }

    fn emit_neg(&mut self, dst: u8) {
        self.emit_rex(true, 0, 0, dst);
        self.push(0xF7);
        self.emit_modrm_reg(3, dst);
    }

    fn emit_not(&mut self, dst: u8) {
        self.emit_rex(true, 0, 0, dst);
        self.push(0xF7);
        self.emit_modrm_reg(2, dst);
    }

    fn emit_shift_imm(&mut self, ext: u8, dst: u8, imm: u8) {
        self.emit_rex(true, 0, 0, dst);
        self.push(0xC1);
        self.emit_modrm_reg(ext, dst);
        self.push(imm);
    }

    fn emit_shl_imm(&mut self, dst: u8, imm: u8) {
        self.emit_shift_imm(4, dst, imm);
    }

    fn emit_shr_imm(&mut self, dst: u8, imm: u8) {
        self.emit_shift_imm(5, dst, imm);
    }

    fn emit_sar_imm(&mut self, dst: u8, imm: u8) {
        self.emit_shift_imm(7, dst, imm);
    }

    fn emit_shift_cl(&mut self, ext: u8, dst: u8) {
        self.emit_rex(true, 0, 0, dst);
        self.push(0xD3);
        self.emit_modrm_reg(ext, dst);
    }

    fn emit_shl_cl(&mut self, dst: u8) {
        self.emit_shift_cl(4, dst);
    }

    fn emit_shr_cl(&mut self, dst: u8) {
        self.emit_shift_cl(5, dst);
    }

    fn emit_sar_cl(&mut self, dst: u8) {
        self.emit_shift_cl(7, dst);
    }

    fn emit_setcc_al(&mut self, cc: u8) {
        self.extend(&[0x0F, 0x90 + (cc & 0xF), 0xC0]);
    }

    fn emit_setcc_dl(&mut self, cc: u8) {
        self.extend(&[0x0F, 0x90 + (cc & 0xF), 0xC2]);
    }

    fn emit_and_al_dl(&mut self) {
        self.extend(&[0x20, 0xD0]);
    }

    fn emit_or_al_dl(&mut self) {
        self.extend(&[0x08, 0xD0]);
    }

    fn emit_movzx_r64_al(&mut self, dst: u8) {
        self.emit_rex(true, dst, 0, RAX);
        self.extend(&[0x0F, 0xB6]);
        self.emit_modrm_reg(dst, RAX);
    }

    fn emit_cmovcc(&mut self, cc: u8, dst: u8, src: u8) {
        self.emit_rex(true, dst, 0, src);
        self.extend(&[0x0F, 0x40 + (cc & 0xF)]);
        self.emit_modrm_reg(dst, src);
    }

    fn emit_call_reg(&mut self, r: u8) {
        if r >= 8 {
            self.push(0x41);
        }
        self.push(0xFF);
        self.emit_modrm_reg(2, r);
    }

    /// Emit `call rel32` placeholder; returns byte offset of the 4-byte displacement.
    fn emit_call_rel32_placeholder(&mut self) -> usize {
        self.push(0xE8);
        let patch_off = self.pos();
        self.extend(&[0, 0, 0, 0]);
        patch_off
    }

    /// Emit `jmp rel32` placeholder; returns byte offset of the 4-byte displacement.
    fn emit_jmp_rel32_placeholder(&mut self) -> usize {
        self.push(0xE9);
        let patch_off = self.pos();
        self.extend(&[0, 0, 0, 0]);
        patch_off
    }

    /// Emit `jcc rel32` placeholder; returns byte offset of the 4-byte displacement.
    fn emit_jcc_rel32_placeholder(&mut self, cc: u8) -> usize {
        self.extend(&[0x0F, 0x80 + (cc & 0xF)]);
        let patch_off = self.pos();
        self.extend(&[0, 0, 0, 0]);
        patch_off
    }

    fn patch_rel32(&mut self, patch_off: usize, target_off: usize) {
        let rel = (target_off as i64)
            .checked_sub((patch_off as i64) + 4)
            .expect("x86_64 rel32 offset overflow");
        let rel32 = i32::try_from(rel).expect("x86_64 branch exceeds ±2 GiB");
        self.bytes.as_mut_slice()[patch_off..patch_off + 4]
            .copy_from_slice(&rel32.to_le_bytes());
    }

    // ---- SSE2 scalar double (`f64`) instructions ----

    fn emit_movsd_load(&mut self, xmm: u8, base: u8, disp: i32) {
        self.push(0xF2);
        self.emit_rex(false, xmm, 0, base);
        self.extend(&[0x0F, 0x10]);
        self.emit_modrm_disp(xmm, base, disp);
    }

    fn emit_movsd_store(&mut self, base: u8, disp: i32, xmm: u8) {
        self.push(0xF2);
        self.emit_rex(false, xmm, 0, base);
        self.extend(&[0x0F, 0x11]);
        self.emit_modrm_disp(xmm, base, disp);
    }

    fn emit_movapd_rr(&mut self, dst: u8, src: u8) {
        if dst == src {
            return;
        }
        self.push(0x66);
        self.emit_rex(false, dst, 0, src);
        self.extend(&[0x0F, 0x28]);
        self.emit_modrm_reg(dst, src);
    }

    fn emit_movq_xmm_gpr(&mut self, xmm: u8, gpr: u8) {
        self.push(0x66);
        self.emit_rex(true, xmm, 0, gpr);
        self.extend(&[0x0F, 0x6E]);
        self.emit_modrm_reg(xmm, gpr);
    }

    fn emit_movq_gpr_xmm(&mut self, gpr: u8, xmm: u8) {
        self.push(0x66);
        self.emit_rex(true, xmm, 0, gpr);
        self.extend(&[0x0F, 0x7E]);
        self.emit_modrm_reg(xmm, gpr);
    }

    fn emit_sd_rr(&mut self, opcode: u8, dst: u8, src: u8) {
        self.push(0xF2);
        self.emit_rex(false, dst, 0, src);
        self.extend(&[0x0F, opcode]);
        self.emit_modrm_reg(dst, src);
    }

    fn emit_addsd(&mut self, dst: u8, src: u8) {
        self.emit_sd_rr(0x58, dst, src);
    }

    fn emit_subsd(&mut self, dst: u8, src: u8) {
        self.emit_sd_rr(0x5C, dst, src);
    }

    fn emit_mulsd(&mut self, dst: u8, src: u8) {
        self.emit_sd_rr(0x59, dst, src);
    }

    fn emit_divsd(&mut self, dst: u8, src: u8) {
        self.emit_sd_rr(0x5E, dst, src);
    }

    fn emit_sqrtsd(&mut self, dst: u8, src: u8) {
        self.emit_sd_rr(0x51, dst, src);
    }

    fn emit_ucomisd(&mut self, a: u8, b: u8) {
        self.push(0x66);
        self.emit_rex(false, a, 0, b);
        self.extend(&[0x0F, 0x2E]);
        self.emit_modrm_reg(a, b);
    }

    fn emit_cvtsi2sd(&mut self, xmm: u8, gpr: u8) {
        self.push(0xF2);
        self.emit_rex(true, xmm, 0, gpr);
        self.extend(&[0x0F, 0x2A]);
        self.emit_modrm_reg(xmm, gpr);
    }

    fn emit_cvttsd2si(&mut self, gpr: u8, xmm: u8) {
        self.push(0xF2);
        self.emit_rex(true, gpr, 0, xmm);
        self.extend(&[0x0F, 0x2C]);
        self.emit_modrm_reg(gpr, xmm);
    }
}

/// Emit signed 64-bit constant division (`is_mod == false`) or remainder
/// (`is_mod == true`) into `RAX`. Clobbers `RAX`, `RDX`, `R10`, `R11`.
/// `ra` may be any GPR other than `R10`/`R11`.
fn emit_const_div_mod_x86(asm: &mut X86Assembler, is_mod: bool, ra: u8, d: i64) {
    debug_assert!(can_strength_reduce_div_const(d));
    asm.emit_mov_rr(R11, ra);
    if d == 1 {
        if is_mod {
            asm.emit_mov_i64(RAX, 0);
        } else {
            asm.emit_mov_rr(RAX, R11);
        }
        return;
    }
    if d > 0 && (d as u64).is_power_of_two() {
        let k = d.trailing_zeros() as u8;
        asm.emit_mov_rr(R10, R11);
        asm.emit_sar_imm(R10, 63);
        asm.emit_shr_imm(R10, 64 - k);
        asm.emit_add_rr(R10, R11);
        asm.emit_sar_imm(R10, k);
        if is_mod {
            asm.emit_shl_imm(R10, k);
            asm.emit_mov_rr(RAX, R11);
            asm.emit_sub_rr(RAX, R10);
        } else {
            asm.emit_mov_rr(RAX, R10);
        }
        return;
    }
    let (magic, shift) = signed_div_magic(d);
    asm.emit_mov_rr(RAX, R11);
    asm.emit_mov_i64(R10, magic);
    asm.emit_imul_one(R10); // RDX = smulh(R11, magic)
    if d > 0 && magic < 0 {
        asm.emit_add_rr(RDX, R11);
    } else if d < 0 && magic > 0 {
        asm.emit_sub_rr(RDX, R11);
    }
    if shift > 0 {
        asm.emit_sar_imm(RDX, shift as u8);
    }
    asm.emit_mov_rr(RAX, RDX);
    asm.emit_shr_imm(RAX, 63);
    asm.emit_add_rr(RDX, RAX); // RDX = exact signed quotient
    if is_mod {
        asm.emit_mov_i64(R10, d);
        asm.emit_imul_rr(RDX, R10);
        asm.emit_mov_rr(RAX, R11);
        asm.emit_sub_rr(RAX, RDX);
    } else {
        asm.emit_mov_rr(RAX, RDX);
    }
}

/// Loop-invariant view `data`/`len` slot pinned in `R15` for a looped region.
struct X86PinnedViews {
    data_pin: Option<(u8, u8)>,
    len_pin: Option<(u8, u8)>,
}

impl X86PinnedViews {
    fn new() -> Self {
        Self {
            data_pin: None,
            len_pin: None,
        }
    }

    #[inline]
    fn view_data_reg(&self, view_idx: u8) -> Option<u8> {
        self.data_pin.and_then(|(v, hw)| (v == view_idx).then_some(hw))
    }

    #[inline]
    fn view_len_reg(&self, view_idx: u8) -> Option<u8> {
        self.len_pin.and_then(|(v, hw)| (v == view_idx).then_some(hw))
    }

    #[inline]
    fn load_view_data(&self, asm: &mut X86Assembler, view_idx: u8, scratch: u8) -> u8 {
        if let Some(hw) = self.view_data_reg(view_idx) {
            return hw;
        }
        asm.emit_load_i64(scratch, R12, i32::from(view_idx) * 16);
        scratch
    }

    #[inline]
    fn load_view_len(&self, asm: &mut X86Assembler, view_idx: u8, scratch: u8) -> u8 {
        if let Some(hw) = self.view_len_reg(view_idx) {
            return hw;
        }
        asm.emit_load_i64(scratch, R12, i32::from(view_idx) * 16 + 8);
        scratch
    }
}

/// Basic-block write-through GPR + XMM register cache plus whole-region loop
/// promoted registers (`R15` for hot Int; `XMM10..XMM15` on call-free SysV).
struct X86RegCache {
    gpr_regs: &'static [u8],
    gprs: [Option<(u16, u8)>; 5],
    next_gpr: usize,
    fp_regs: &'static [u8],
    fps: [Option<(u16, u8)>; 8],
    next_fp: usize,
    known_const: [Option<i64>; 256],
    promoted_gpr: Option<(u16, u8)>,
    promoted_fps: [(u16, u8); 6],
    promoted_fps_len: usize,
}

impl X86RegCache {
    fn new(abi: X86CallingConv, reserve_r15: bool) -> Self {
        let gpr_regs: &'static [u8] = if reserve_r15 {
            &CACHE_GPRS_NO_R15
        } else {
            &CACHE_GPRS_FULL
        };
        let fp_regs: &'static [u8] = match abi {
            X86CallingConv::SysV => &FP_CACHE_SYSV,
            X86CallingConv::Win64 => &FP_CACHE_WIN64,
        };
        Self {
            gpr_regs,
            gprs: [None; 5],
            next_gpr: 0,
            fp_regs,
            fps: [None; 8],
            next_fp: 0,
            known_const: [None; 256],
            promoted_gpr: None,
            promoted_fps: [(0, 0); 6],
            promoted_fps_len: 0,
        }
    }

    fn push_promoted_fp(&mut self, vbc_reg: u16, hw: u8) {
        self.promoted_fps[self.promoted_fps_len] = (vbc_reg, hw);
        self.promoted_fps_len += 1;
    }

    #[inline]
    fn find_promoted_gpr(&self, vbc: u16) -> Option<u8> {
        self.promoted_gpr.and_then(|(r, hw)| (r == vbc).then_some(hw))
    }

    #[inline]
    fn find_promoted_fp(&self, vbc: u16) -> Option<u8> {
        self.promoted_fps[..self.promoted_fps_len]
            .iter()
            .find_map(|&(r, hw)| (r == vbc).then_some(hw))
    }

    #[inline]
    fn is_promoted_gpr(&self, vbc: u16) -> bool {
        self.find_promoted_gpr(vbc).is_some()
    }

    #[inline]
    fn is_promoted_fp(&self, vbc: u16) -> bool {
        self.find_promoted_fp(vbc).is_some()
    }

    #[inline]
    fn has_promoted_scalars(&self) -> bool {
        self.promoted_gpr.is_some() || self.promoted_fps_len > 0
    }

    #[inline]
    fn store_int(&self, asm: &mut X86Assembler, regs_base: u8, dst: u16, hw: u8) {
        if !self.is_promoted_gpr(dst) {
            asm.emit_store_i64(regs_base, i32::from(dst) * 8, hw);
        }
    }

    #[inline]
    fn store_float_xmm(&self, asm: &mut X86Assembler, regs_base: u8, dst: u16, xmm: u8) {
        if !self.is_promoted_fp(dst) {
            asm.emit_movsd_store(regs_base, i32::from(dst) * 8, xmm);
        }
    }

    #[inline]
    fn store_float_gpr(&self, asm: &mut X86Assembler, regs_base: u8, dst: u16, gpr: u8) {
        if !self.is_promoted_fp(dst) {
            asm.emit_store_i64(regs_base, i32::from(dst) * 8, gpr);
        }
    }

    fn clear(&mut self) {
        self.gprs = [None; 5];
        self.next_gpr = 0;
        self.fps = [None; 8];
        self.next_fp = 0;
        self.known_const = [None; 256];
    }

    #[inline]
    fn find_gpr(&self, vbc: u16) -> Option<u8> {
        if let Some(hw) = self.find_promoted_gpr(vbc) {
            return Some(hw);
        }
        for &(r, hw) in self.gprs[..self.gpr_regs.len()].iter().flatten() {
            if r == vbc {
                return Some(hw);
            }
        }
        None
    }

    #[inline]
    fn find_fp(&self, vbc: u16) -> Option<u8> {
        if let Some(hw) = self.find_promoted_fp(vbc) {
            return Some(hw);
        }
        for &(r, hw) in self.fps[..self.fp_regs.len()].iter().flatten() {
            if r == vbc {
                return Some(hw);
            }
        }
        None
    }

    #[inline]
    fn known_const_val(&self, vbc: u16) -> Option<i64> {
        self.known_const.get(usize::from(vbc)).copied().flatten()
    }

    #[inline]
    fn const_i32(&self, vbc: u16) -> Option<i32> {
        self.known_const_val(vbc)
            .and_then(|v| i32::try_from(v).ok())
    }

    fn invalidate_gpr(&mut self, vbc: u16) {
        for s in &mut self.gprs[..self.gpr_regs.len()] {
            if s.is_some_and(|(r, _)| r == vbc) {
                *s = None;
            }
        }
        if let Some(c) = self.known_const.get_mut(usize::from(vbc)) {
            *c = None;
        }
    }

    fn invalidate_fp(&mut self, vbc: u16) {
        for s in &mut self.fps[..self.fp_regs.len()] {
            if s.is_some_and(|(r, _)| r == vbc) {
                *s = None;
            }
        }
    }

    fn invalidate(&mut self, vbc: u16) {
        self.invalidate_gpr(vbc);
        self.invalidate_fp(vbc);
    }

    fn read_int(&mut self, asm: &mut X86Assembler, regs_base: u8, vbc: u16, scratch: u8) -> u8 {
        if let Some(hw) = self.find_gpr(vbc) {
            return hw;
        }
        let disp = i32::from(vbc) * 8;
        for (i, &hw) in self.gpr_regs.iter().enumerate() {
            if self.gprs[i].is_none() {
                asm.emit_load_i64(hw, regs_base, disp);
                self.gprs[i] = Some((vbc, hw));
                return hw;
            }
        }
        asm.emit_load_i64(scratch, regs_base, disp);
        scratch
    }

    fn alloc_gpr_dst(&mut self, dst: u16, avoid_a: u8, avoid_b: u8) -> u8 {
        self.invalidate_fp(dst);
        if let Some(c) = self.known_const.get_mut(usize::from(dst)) {
            *c = None;
        }
        if let Some(hw) = self.find_promoted_gpr(dst) {
            return hw;
        }
        if let Some(hw) = self.find_gpr(dst)
            && hw != avoid_a
            && hw != avoid_b
        {
            return hw;
        }
        let len = self.gpr_regs.len();
        for s in &mut self.gprs[..len] {
            if s.is_some_and(|(r, _)| r == dst) {
                *s = None;
            }
        }
        for i in 0..len {
            let hw = self.gpr_regs[i];
            if self.gprs[i].is_none() && hw != avoid_a && hw != avoid_b {
                self.gprs[i] = Some((dst, hw));
                return hw;
            }
        }
        for _ in 0..len {
            let idx = self.next_gpr % len;
            self.next_gpr = (idx + 1) % len;
            let hw = self.gpr_regs[idx];
            if hw != avoid_a && hw != avoid_b {
                self.gprs[idx] = Some((dst, hw));
                return hw;
            }
        }
        let hw = self.gpr_regs[0];
        self.gprs[0] = Some((dst, hw));
        hw
    }

    fn read_float(&mut self, asm: &mut X86Assembler, regs_base: u8, vbc: u16, avoid: u8) -> u8 {
        if let Some(hw) = self.find_fp(vbc) {
            return hw;
        }
        let disp = i32::from(vbc) * 8;
        let len = self.fp_regs.len();
        for i in 0..len {
            let hw = self.fp_regs[i];
            if self.fps[i].is_none() && hw != avoid {
                asm.emit_movsd_load(hw, regs_base, disp);
                self.fps[i] = Some((vbc, hw));
                return hw;
            }
        }
        let scratch = if avoid == XMM0 { XMM1 } else { XMM0 };
        asm.emit_movsd_load(scratch, regs_base, disp);
        scratch
    }

    fn alloc_fp_dst(&mut self, dst: u16, avoid_a: u8, avoid_b: u8) -> u8 {
        self.invalidate_gpr(dst);
        if let Some(hw) = self.find_promoted_fp(dst) {
            return hw;
        }
        if let Some(hw) = self.find_fp(dst)
            && hw != avoid_a
            && hw != avoid_b
        {
            return hw;
        }
        let len = self.fp_regs.len();
        for s in &mut self.fps[..len] {
            if s.is_some_and(|(r, _)| r == dst) {
                *s = None;
            }
        }
        for i in 0..len {
            let hw = self.fp_regs[i];
            if self.fps[i].is_none() && hw != avoid_a && hw != avoid_b {
                self.fps[i] = Some((dst, hw));
                return hw;
            }
        }
        for _ in 0..len {
            let idx = self.next_fp % len;
            self.next_fp = (idx + 1) % len;
            let hw = self.fp_regs[idx];
            if hw != avoid_a && hw != avoid_b {
                self.fps[idx] = Some((dst, hw));
                return hw;
            }
        }
        let hw = self.fp_regs[0];
        self.fps[0] = Some((dst, hw));
        hw
    }

    fn bind_gpr_exact(&mut self, dst: u16, hw: u8, const_val: Option<i64>) {
        self.invalidate(dst);
        if let Some(c) = self.known_const.get_mut(usize::from(dst)) {
            *c = const_val;
        }
        if let Some(idx) = self.gpr_regs.iter().position(|&r| r == hw) {
            self.gprs[idx] = Some((dst, hw));
        }
    }
}

/// Look past zero-emission instructions (`Nop`, `DropTyped`) after `CmpI` or
/// single-flag `CmpF` (`Gt`/`Ge`/`Lt`/`Le`) to fuse a forward `JmpIf`/`JmpNot`.
fn find_fused_branch(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    idx: usize,
    dst: u16,
    cmp_cc: u8,
) -> Option<(usize, u8)> {
    let mut j = idx + 1;
    while j < region.instructions.len() {
        if pred_counts[j] > 0 || region.instructions[j].deopt_to_tier0 {
            return None;
        }
        match &region.instructions[j].instr {
            Instruction::Nop => j += 1,
            Instruction::DropTyped { src, .. } if src.0 != dst => j += 1,
            Instruction::JmpNot { cond, .. } if cond.0 == dst => {
                let (_, _, is_backedge) = region.instructions[j].branch_target?;
                return (!is_backedge).then_some((j, cmp_cc ^ 1));
            }
            Instruction::JmpIf { cond, .. } if cond.0 == dst => {
                let (_, _, is_backedge) = region.instructions[j].branch_target?;
                return (!is_backedge).then_some((j, cmp_cc));
            }
            _ => return None,
        }
    }
    None
}

/// Flag-preserving retirement addition (`r14 += steps`) via `lea`.
#[inline]
fn retire(asm: &mut X86Assembler, steps: usize) {
    if steps != 0 {
        let disp = i32::try_from(steps).expect("metered segment fits i32");
        asm.emit_lea_disp(R14, R14, disp);
    }
}

/// Emit a host-ABI `call` to a 1-arg `extern "C" fn(f64) -> f64|i64` helper
/// with argument already in `XMM0` and `RSP % 16 == 0`.
fn emit_helper_call(asm: &mut X86Assembler, abi: X86CallingConv, fn_ptr: usize) {
    if abi == X86CallingConv::Win64 {
        asm.emit_sub_imm(RSP, 32);
    }
    asm.emit_mov_i64(RAX, fn_ptr as i64);
    asm.emit_call_reg(RAX);
    if abi == X86CallingConv::Win64 {
        asm.emit_add_imm(RSP, 32);
    }
}

struct Patch {
    patch_off: usize,
    target_instr: usize,
}

struct DeoptStub {
    patch_off: usize,
    status: u32,
    vbc_pc: u32,
}

/// True iff `region` qualifies for the compact zero-callee-save fast leaf ABI
/// `(rcx, rdx, r8, r9) -> rax` (pure, deopt-free, loop-free, call-free,
/// `<= 4` int/bool params, `<= 14` registers, no float ops, and any `Div`/`Mod`
/// statically proven to have a strength-reducible constant divisor).
fn is_fast_leaf_eligible(region: &VerifiedScalarRegion) -> bool {
    if region.has_calls
        || region.has_backedge
        || region.has_deopt_ops
        || !region.view_params.is_empty()
        || region.returns_unit
        || region.param_count > 4
        || usize::from(region.register_count) > 14
        || !matches!(region.return_rep, ValueRep::UnboxedI64 | ValueRep::UnboxedBool)
        || !region
            .param_reps
            .iter()
            .all(|r| matches!(r, ValueRep::UnboxedI64 | ValueRep::UnboxedBool))
    {
        return false;
    }
    let pred_counts = compute_branch_pred_counts(region);
    let mut known_const: [Option<i64>; 14] = [None; 14];
    for (idx, item) in region.instructions.iter().enumerate() {
        if pred_counts[idx] > 0 {
            known_const = [None; 14];
        }
        if item.deopt_to_tier0 {
            return false;
        }
        match &item.instr {
            Instruction::Nop
            | Instruction::DropTyped { .. }
            | Instruction::Jmp { .. }
            | Instruction::JmpIf { .. }
            | Instruction::JmpNot { .. }
            | Instruction::JmpCmp { .. }
            | Instruction::Ret { .. } => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                known_const[usize::from(dst.0)] = known_const[usize::from(src.0)];
            }
            Instruction::LoadI { dst, value } => {
                known_const[usize::from(dst.0)] = Some(*value);
            }
            Instruction::LoadSmallI { dst, value } => {
                known_const[usize::from(dst.0)] = Some(i64::from(*value));
            }
            Instruction::LoadTrue { dst } => {
                known_const[usize::from(dst.0)] = Some(1);
            }
            Instruction::LoadFalse { dst } | Instruction::LoadUnit { dst } => {
                known_const[usize::from(dst.0)] = Some(0);
            }
            Instruction::LoadK { dst, .. } => {
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float)
                    || item
                        .in_slot_kinds
                        .iter()
                        .any(|k| matches!(k, ScalarSlotKind::Float));
                if is_float {
                    return false;
                }
                known_const[usize::from(dst.0)] = item.const_bits;
            }
            Instruction::Not { dst, .. }
            | Instruction::CvtBI { dst, .. }
            | Instruction::UnaryI { dst, .. }
            | Instruction::Bitwise { dst, .. }
            | Instruction::CmpI { dst, .. } => {
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::BinaryI { op, dst, b, .. } => {
                match op {
                    BinaryIntOp::Add | BinaryIntOp::Sub | BinaryIntOp::Mul => {}
                    BinaryIntOp::Div | BinaryIntOp::Mod => {
                        if !known_const[usize::from(b.0)]
                            .is_some_and(can_strength_reduce_div_const)
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
                known_const[usize::from(dst.0)] = None;
            }
            _ => return false,
        }
    }
    true
}

/// Emit a dual-entry x86_64 buffer for a pure, deopt-free integer/bool leaf:
/// - Offset 0 (`entry_ptr`): compact `JitEntryFn` trampoline matching `abi`.
/// - `fast_entry_offset`: zero-callee-save internal leaf `(rcx, rdx, r8, r9) -> rax`
///   using ONLY registers volatile on BOTH SysV AMD64 and Win64 (`rax, rcx, rdx,
///   r8, r9, r10, r11`) plus a tiny stack scratch window when needed.
fn emit_x86_64_fast_leaf(region: &VerifiedScalarRegion, abi: X86CallingConv) -> EmittedCode {
    let mut asm = X86Assembler::new();

    // 1. Compact JitEntryFn trampoline at offset 0.
    //    `push out_reg` both preserves `out_val_ptr` and aligns `RSP % 16 == 0`.
    let (regs_arg, out_arg) = match abi {
        X86CallingConv::SysV => (RDI, RDX),
        X86CallingConv::Win64 => (RCX, R8),
    };
    asm.emit_push(out_arg);
    asm.emit_mov_rr(RAX, regs_arg);
    for k in 0..region.param_count {
        asm.emit_load_i64(FAST_LEAF_ARG_REGS[k], RAX, (k as i32) * 8);
    }
    let call_patch = asm.emit_call_rel32_placeholder();
    asm.emit_pop(R10);
    asm.emit_store_i64(R10, 0, RAX);
    asm.emit_mov_i64(RAX, i64::from(STATUS_NORMAL_RETURN));
    asm.emit_ret();

    // 2. Fast-leaf body: args arrive in [RCX, RDX, R8, R9], result returned in RAX.
    //    Touches ONLY volatile GPRs (RAX, RCX, RDX, R8, R9, R10, R11) and RSP.
    let fast_entry_bytes = asm.pos();
    asm.patch_rel32(call_patch, fast_entry_bytes);

    let frame_bytes = (i32::from(region.register_count).max(1) * 8 + 15) & !15;
    asm.emit_sub_imm(RSP, frame_bytes);
    for k in 0..region.param_count {
        asm.emit_store_i64(RSP, (k as i32) * 8, FAST_LEAF_ARG_REGS[k]);
    }

    let pred_counts = compute_branch_pred_counts(region);
    let mut known_const: [Option<i64>; 14] = [None; 14];
    let mut fused_branch: Option<(usize, u8)> = None;
    let mut instr_byte_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut ret_patches: List<usize> = List::new();

    for (idx, item) in region.instructions.iter().enumerate() {
        if pred_counts[idx] > 0 {
            known_const = [None; 14];
            fused_branch = None;
        }
        instr_byte_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if let Some((f_idx, cc)) = fused_branch
            && f_idx == idx
        {
            fused_branch = None;
            let (target_idx, _, _) = item.branch_target.expect("fused branch target");
            let p = asm.emit_jcc_rel32_placeholder(cc);
            patches.push(Patch {
                patch_off: p,
                target_instr: target_idx,
            });
            continue;
        }

        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if dst != src {
                    asm.emit_load_i64(RAX, RSP, i32::from(src.0) * 8);
                    asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                    known_const[usize::from(dst.0)] = known_const[usize::from(src.0)];
                }
            }
            Instruction::LoadI { dst, value } => {
                asm.emit_mov_i64(RAX, *value);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = Some(*value);
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                asm.emit_mov_i64(RAX, v);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = Some(v);
            }
            Instruction::LoadTrue { dst } => {
                asm.emit_mov_i64(RAX, 1);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = Some(1);
            }
            Instruction::LoadFalse { dst } | Instruction::LoadUnit { dst } => {
                asm.emit_mov_i64(RAX, 0);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = Some(0);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified LoadK bits");
                asm.emit_mov_i64(RAX, bits);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = Some(bits);
            }
            Instruction::Not { dst, src } => {
                asm.emit_load_i64(R10, RSP, i32::from(src.0) * 8);
                asm.emit_test_rr(R10, R10);
                asm.emit_setcc_al(CC_E);
                asm.emit_movzx_r64_al(RAX);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::CvtBI { dst, src } => {
                asm.emit_load_i64(R10, RSP, i32::from(src.0) * 8);
                asm.emit_test_rr(R10, R10);
                asm.emit_setcc_al(CC_NE);
                asm.emit_movzx_r64_al(RAX);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::BinaryI { op, dst, a, b } => {
                match op {
                    BinaryIntOp::Add => {
                        asm.emit_load_i64(RAX, RSP, i32::from(a.0) * 8);
                        if let Some(imm) = known_const[usize::from(b.0)].and_then(|v| i32::try_from(v).ok()) {
                            asm.emit_add_imm(RAX, imm);
                        } else {
                            asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                            asm.emit_add_rr(RAX, R10);
                        }
                    }
                    BinaryIntOp::Sub => {
                        asm.emit_load_i64(RAX, RSP, i32::from(a.0) * 8);
                        if let Some(imm) = known_const[usize::from(b.0)].and_then(|v| i32::try_from(v).ok()) {
                            asm.emit_sub_imm(RAX, imm);
                        } else {
                            asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                            asm.emit_sub_rr(RAX, R10);
                        }
                    }
                    BinaryIntOp::Mul => {
                        asm.emit_load_i64(RAX, RSP, i32::from(a.0) * 8);
                        asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                        asm.emit_imul_rr(RAX, R10);
                    }
                    BinaryIntOp::Div | BinaryIntOp::Mod => {
                        let d = known_const[usize::from(b.0)]
                            .expect("fast leaf verified constant divisor");
                        asm.emit_load_i64(R8, RSP, i32::from(a.0) * 8);
                        emit_const_div_mod_x86(&mut asm, *op == BinaryIntOp::Mod, R8, d);
                    }
                    _ => unreachable!("fast leaf excluded BinaryIntOp"),
                }
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::UnaryI { op, dst, src } => {
                asm.emit_load_i64(RAX, RSP, i32::from(src.0) * 8);
                match op {
                    UnaryIntOp::Neg => asm.emit_neg(RAX),
                    UnaryIntOp::Abs => {
                        asm.emit_mov_rr(R10, RAX);
                        asm.emit_neg(R10);
                        asm.emit_test_rr(RAX, RAX);
                        asm.emit_cmovcc(CC_S, RAX, R10);
                    }
                    UnaryIntOp::Inc => asm.emit_add_imm(RAX, 1),
                    UnaryIntOp::Dec => asm.emit_sub_imm(RAX, 1),
                }
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::Bitwise { op, dst, a, b } => {
                asm.emit_load_i64(RAX, RSP, i32::from(a.0) * 8);
                match op {
                    BitwiseOp::Not => asm.emit_not(RAX),
                    BitwiseOp::And => {
                        asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                        asm.emit_and_rr(RAX, R10);
                    }
                    BitwiseOp::Or => {
                        asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                        asm.emit_or_rr(RAX, R10);
                    }
                    BitwiseOp::Xor => {
                        asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                        asm.emit_xor_rr(RAX, R10);
                    }
                    BitwiseOp::Shl => {
                        asm.emit_load_i64(RCX, RSP, i32::from(b.0) * 8);
                        asm.emit_shl_cl(RAX);
                    }
                    BitwiseOp::Shr => {
                        asm.emit_load_i64(RCX, RSP, i32::from(b.0) * 8);
                        asm.emit_sar_cl(RAX);
                    }
                    BitwiseOp::Ushr => {
                        asm.emit_load_i64(RCX, RSP, i32::from(b.0) * 8);
                        asm.emit_shr_cl(RAX);
                    }
                }
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::CmpI { op, dst, a, b } => {
                let cc = cmp_int_cc(*op);
                asm.emit_load_i64(R10, RSP, i32::from(a.0) * 8);
                if let Some(imm) = known_const[usize::from(b.0)].and_then(|v| i32::try_from(v).ok()) {
                    asm.emit_cmp_imm(R10, imm);
                } else {
                    asm.emit_load_i64(R11, RSP, i32::from(b.0) * 8);
                    asm.emit_cmp_rr(R10, R11);
                }
                asm.emit_setcc_al(cc);
                asm.emit_movzx_r64_al(RAX);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                known_const[usize::from(dst.0)] = None;
                fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, cc);
            }
            Instruction::Jmp { .. } => {
                let (target_idx, _, _) = item.branch_target.expect("verified Jmp");
                let p = asm.emit_jmp_rel32_placeholder();
                patches.push(Patch {
                    patch_off: p,
                    target_instr: target_idx,
                });
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                let (target_idx, _, _) = item.branch_target.expect("verified cond branch");
                let cc = if matches!(item.instr, Instruction::JmpIf { .. }) {
                    CC_NE
                } else {
                    CC_E
                };
                asm.emit_load_i64(R10, RSP, i32::from(cond.0) * 8);
                asm.emit_test_rr(R10, R10);
                let p = asm.emit_jcc_rel32_placeholder(cc);
                patches.push(Patch {
                    patch_off: p,
                    target_instr: target_idx,
                });
            }
            Instruction::JmpCmp { op, a, b, .. } => {
                let (target_idx, _, _) = item.branch_target.expect("verified JmpCmp");
                asm.emit_load_i64(R10, RSP, i32::from(a.0) * 8);
                if let Some(imm) = known_const[usize::from(b.0)].and_then(|v| i32::try_from(v).ok()) {
                    asm.emit_cmp_imm(R10, imm);
                } else {
                    asm.emit_load_i64(R11, RSP, i32::from(b.0) * 8);
                    asm.emit_cmp_rr(R10, R11);
                }
                let p = asm.emit_jcc_rel32_placeholder(cmp_int_cc(*op));
                patches.push(Patch {
                    patch_off: p,
                    target_instr: target_idx,
                });
            }
            Instruction::Ret { value } => {
                asm.emit_load_i64(RAX, RSP, i32::from(value.0) * 8);
                let p = asm.emit_jmp_rel32_placeholder();
                ret_patches.push(p);
            }
            _ => unreachable!("fast leaf excluded other opcodes"),
        }
    }

    // Fall-off-end safety return.
    asm.emit_mov_i64(RAX, 0);
    let epilogue_pos = asm.pos();
    asm.emit_add_imm(RSP, frame_bytes);
    asm.emit_ret();
    for p in ret_patches.iter() {
        asm.patch_rel32(*p, epilogue_pos);
    }
    for patch in patches.iter() {
        let target_off = instr_byte_offsets[patch.target_instr];
        asm.patch_rel32(patch.patch_off, target_off);
    }

    EmittedCode {
        code: asm.bytes,
        pc_map,
        deopt_pcs: List::new(),
        fast_entry_offset: Some(fast_entry_bytes),
    }
}

/// Emit x86_64 native machine code for the host calling convention (unmetered).
pub fn emit_x86_64(region: &VerifiedScalarRegion) -> EmittedX86_64 {
    emit_region_for_abi(region, false, X86CallingConv::host())
}

/// Emit x86_64 native machine code for the host calling convention.
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
pub(super) fn emit_region(region: &VerifiedScalarRegion, metered: bool) -> EmittedCode {
    emit_region_for_abi(region, metered, X86CallingConv::host())
}

/// Emit x86_64 native machine code for an explicit [`X86CallingConv`] (`SysV` or
/// `Win64`). Exposed publicly so cross-ABI verification tests can validate both
/// SysV AMD64 and Win64 encodings from any host OS.
pub fn emit_region_for_abi(
    region: &VerifiedScalarRegion,
    metered: bool,
    abi: X86CallingConv,
) -> EmittedCode {
    assert!(!metered || !region.has_calls);
    if !metered && is_fast_leaf_eligible(region) {
        return emit_x86_64_fast_leaf(region, abi);
    }

    let mut asm = X86Assembler::new();
    let has_views = !region.view_params.is_empty();
    let track_fuel = region.has_backedge;
    let can_promote_sysv_fp = abi == X86CallingConv::SysV
        && region.has_backedge
        && !region.has_calls
        && !has_math_helper_calls(region)
        && !has_x86_cvt_fi_calls(region);
    let max_loop_fps = if can_promote_sysv_fp {
        LOOP_FP_SYSV.len()
    } else {
        0
    };
    let loop_plan = if region.has_backedge {
        compute_loop_reg_plan(region, None, 1, max_loop_fps)
    } else {
        Default::default()
    };
    let reserve_r15 = !loop_plan.gprs.is_empty();
    let mut cache = X86RegCache::new(abi, reserve_r15);
    let mut pinned = X86PinnedViews::new();
    if let Some(&alloc) = loop_plan.gprs.first() {
        match alloc {
            LoopGprAlloc::PromotedInt(r) => cache.promoted_gpr = Some((r, R15)),
            LoopGprAlloc::ViewData(v) => pinned.data_pin = Some((v, R15)),
            LoopGprAlloc::ViewLen(v) => pinned.len_pin = Some((v, R15)),
        }
    }
    for (i, &r) in loop_plan.promoted_floats.iter().enumerate() {
        cache.push_promoted_fp(r, LOOP_FP_SYSV[i]);
    }

    // Prologue: establish frame pointer, save callee-saved GPRs, keep RSP % 16 == 0.
    //   SysV:  5 pushes (40B) + sub rsp, 40 = 80B below RBP -> RSP % 16 == 0.
    //          Slots: fuel=-48, out=-56, deopt=-64, retired=-72.
    //   Win64: 7 pushes (56B) + sub rsp, 40 = 96B below RBP -> RSP % 16 == 0.
    //          Slots: fuel=-64, out=-72, deopt=-80, retired=-88.
    asm.emit_push(RBP);
    asm.emit_mov_rr(RBP, RSP);
    asm.emit_push(RBX);
    asm.emit_push(R12);
    asm.emit_push(R13);
    asm.emit_push(R14);
    asm.emit_push(R15);
    let (fuel_slot, out_slot, deopt_slot, retired_slot): (i32, i32, i32, i32) = match abi {
        X86CallingConv::SysV => (-48, -56, -64, -72),
        X86CallingConv::Win64 => {
            asm.emit_push(RSI);
            asm.emit_push(RDI);
            (-64, -72, -80, -88)
        }
    };
    asm.emit_sub_imm(RSP, 40);

    // Capture JitEntryFn arguments into pinned frame registers / rbp slots:
    //   (regs, fuel, out_val, deopt_pc, views, retired)
    match abi {
        X86CallingConv::SysV => {
            asm.emit_mov_rr(RBX, RDI); // regs
            asm.emit_store_i64(RBP, fuel_slot, RSI); // fuel_ptr
            asm.emit_store_i64(RBP, out_slot, RDX); // out_val_ptr
            asm.emit_store_i64(RBP, deopt_slot, RCX); // deopt_pc_ptr
            if has_views {
                asm.emit_mov_rr(R12, R8); // views
            }
            if metered {
                asm.emit_store_i64(RBP, retired_slot, R9); // retired_ptr
            }
            if track_fuel {
                asm.emit_load_i64(R13, RSI, 0); // rem_fuel = *fuel_ptr
            }
        }
        X86CallingConv::Win64 => {
            asm.emit_mov_rr(RBX, RCX); // regs
            asm.emit_store_i64(RBP, fuel_slot, RDX); // fuel_ptr
            asm.emit_store_i64(RBP, out_slot, R8); // out_val_ptr
            asm.emit_store_i64(RBP, deopt_slot, R9); // deopt_pc_ptr
            if has_views {
                // Win64 arg 5 sits at [rbp + 48] (old_rbp + ret + 32B shadow).
                asm.emit_load_i64(R12, RBP, 48);
            }
            if metered {
                // Win64 arg 6 sits at [rbp + 56].
                asm.emit_load_i64(RAX, RBP, 56);
                asm.emit_store_i64(RBP, retired_slot, RAX);
            }
            if track_fuel {
                asm.emit_load_i64(R13, RDX, 0); // rem_fuel = *fuel_ptr
            }
        }
    }
    if metered {
        asm.emit_mov_i64(R14, 0);
    }
    // Load loop-pinned view field (`R15`) and promoted registers once in prologue.
    if let Some((v, hw)) = pinned.data_pin {
        asm.emit_load_i64(hw, R12, i32::from(v) * 16);
    }
    if let Some((v, hw)) = pinned.len_pin {
        asm.emit_load_i64(hw, R12, i32::from(v) * 16 + 8);
    }
    if let Some((r, hw)) = cache.promoted_gpr {
        asm.emit_load_i64(hw, RBX, i32::from(r) * 8);
    }
    for &(r, xmm) in &cache.promoted_fps[..cache.promoted_fps_len] {
        asm.emit_movsd_load(xmm, RBX, i32::from(r) * 8);
    }

    let pred_counts = compute_branch_pred_counts(region);
    let mut fused_branch: Option<(usize, u8)> = None;
    let mut instr_byte_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut epilogue_patches: List<usize> = List::new();
    let mut deopt_epilogue_patches: List<usize> = List::new();
    let mut deopt_stubs: List<DeoptStub> = List::new();
    let mut segment = 0usize;
    let mut unpaid_prefix: List<usize> = List::with_capacity(region.instructions.len());

    let mut idx = 0usize;
    while idx < region.instructions.len() {
        let item = &region.instructions[idx];
        if pred_counts[idx] > 0 {
            if metered {
                retire(&mut asm, idx - segment);
                segment = idx;
            }
            cache.clear();
            fused_branch = None;
        }
        instr_byte_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if metered {
            unpaid_prefix.push(idx - segment);
            if !item.deopt_to_tier0
                && (item.branch_target.is_some()
                    || matches!(item.instr, Instruction::Ret { .. } | Instruction::RetV))
            {
                retire(&mut asm, idx + 1 - segment);
                segment = idx + 1;
            }
        }

        if item.deopt_to_tier0 {
            let p = asm.emit_jmp_rel32_placeholder();
            deopt_stubs.push(DeoptStub {
                patch_off: p,
                status: STATUS_DEOPT_TO_TIER0,
                vbc_pc: item.pc,
            });
            if metered {
                segment = idx + 1;
            }
            cache.clear();
            fused_branch = None;
            idx += 1;
            continue;
        }

        if let Some((f_idx, cc)) = fused_branch
            && f_idx == idx
        {
            fused_branch = None;
            let (target_idx, _, _) = item.branch_target.expect("fused branch target");
            let p = asm.emit_jcc_rel32_placeholder(cc);
            patches.push(Patch {
                patch_off: p,
                target_instr: target_idx,
            });
            idx += 1;
            continue;
        }

        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if dst != src {
                    let kind = item
                        .in_slot_kinds
                        .get(usize::from(src.0))
                        .copied()
                        .unwrap_or(ScalarSlotKind::Unknown);
                    if matches!(kind, ScalarSlotKind::Int | ScalarSlotKind::Bool) {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        let cval = cache.known_const_val(src.0);
                        let rd = cache.alloc_gpr_dst(dst.0, rs, 255);
                        asm.emit_mov_rr(rd, rs);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                        if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                            *c = cval;
                        }
                    } else if kind == ScalarSlotKind::Float {
                        let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                        let xd = cache.alloc_fp_dst(dst.0, xs, 255);
                        asm.emit_movapd_rr(xd, xs);
                        cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
                    } else {
                        cache.invalidate(dst.0);
                        asm.emit_load_i64(R10, RBX, i32::from(src.0) * 8);
                        asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
                    }
                }
            }
            Instruction::LoadI { dst, value } => {
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                asm.emit_mov_i64(rd, *value);
                cache.store_int(&mut asm, RBX, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(*value);
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                asm.emit_mov_i64(rd, v);
                cache.store_int(&mut asm, RBX, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(v);
                }
            }
            Instruction::LoadF { dst, value } => {
                let bits = value.to_bits() as i64;
                let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                asm.emit_mov_i64(R10, bits);
                asm.emit_movq_xmm_gpr(xd, R10);
                cache.store_float_gpr(&mut asm, RBX, dst.0, R10);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified LoadK constant bits");
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if is_float {
                    let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                    asm.emit_mov_i64(R10, bits);
                    asm.emit_movq_xmm_gpr(xd, R10);
                    cache.store_float_gpr(&mut asm, RBX, dst.0, R10);
                } else {
                    let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                    asm.emit_mov_i64(rd, bits);
                    cache.store_int(&mut asm, RBX, dst.0, rd);
                    if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                        *c = Some(bits);
                    }
                }
            }
            Instruction::LoadUnit { dst } => {
                cache.invalidate(dst.0);
                asm.emit_mov_i64(R10, 0);
                asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
            }
            Instruction::LoadTrue { dst } => {
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                asm.emit_mov_i64(rd, 1);
                cache.store_int(&mut asm, RBX, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(1);
                }
            }
            Instruction::LoadFalse { dst } => {
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                asm.emit_mov_i64(rd, 0);
                cache.store_int(&mut asm, RBX, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(0);
                }
            }
            Instruction::Not { dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let rd = cache.alloc_gpr_dst(dst.0, rs, 255);
                asm.emit_test_rr(rs, rs);
                asm.emit_setcc_al(CC_E);
                asm.emit_movzx_r64_al(rd);
                cache.store_int(&mut asm, RBX, dst.0, rd);
            }
            Instruction::CvtIF { dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                asm.emit_cvtsi2sd(xd, rs);
                cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
            }
            Instruction::CvtBI { dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let rd = cache.alloc_gpr_dst(dst.0, rs, 255);
                asm.emit_test_rr(rs, rs);
                asm.emit_setcc_al(CC_NE);
                asm.emit_movzx_r64_al(rd);
                cache.store_int(&mut asm, RBX, dst.0, rd);
            }
            Instruction::CvtFI { mode, dst, src } => {
                let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                match mode {
                    FloatToIntMode::Trunc => {
                        asm.emit_cvttsd2si(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MIN);
                        asm.emit_cmp_rr(RAX, R10);
                        let ok_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        // Slow path: NaN / ±Inf / out-of-range saturation matches Tier-0 & AArch64.
                        asm.emit_movapd_rr(XMM0, xs);
                        emit_helper_call(&mut asm, abi, jit_f64_to_i64_trunc as *const () as usize);
                        let ok_pos = asm.pos();
                        asm.patch_rel32(ok_patch, ok_pos);
                        cache.clear();
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    FloatToIntMode::Floor | FloatToIntMode::Ceil | FloatToIntMode::Round => {
                        asm.emit_movapd_rr(XMM0, xs);
                        let helper = match mode {
                            FloatToIntMode::Floor => jit_f64_to_i64_floor as *const () as usize,
                            FloatToIntMode::Ceil => jit_f64_to_i64_ceil as *const () as usize,
                            FloatToIntMode::Round => jit_f64_to_i64_round as *const () as usize,
                            FloatToIntMode::Trunc => unreachable!(),
                        };
                        emit_helper_call(&mut asm, abi, helper);
                        cache.clear();
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
            }
            Instruction::CvtToF { dst, src } => {
                let sk = item.in_slot_kinds[usize::from(src.0)];
                match sk {
                    ScalarSlotKind::Int => {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_cvtsi2sd(xd, rs);
                        cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        asm.emit_test_rr(rs, rs);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_movzx_r64_al(R11);
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_cvtsi2sd(xd, R11);
                        cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
                    }
                    ScalarSlotKind::Float => {
                        if dst != src {
                            let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                            let xd = cache.alloc_fp_dst(dst.0, xs, 255);
                            asm.emit_movapd_rr(xd, xs);
                            cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
                        }
                    }
                    _ => unreachable!("verified CvtToF requires Int/Bool/Float"),
                }
            }
            Instruction::CvtToI { dst, src } => {
                let sk = item.in_slot_kinds[usize::from(src.0)];
                match sk {
                    ScalarSlotKind::Int => {
                        if dst != src {
                            let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                            let cval = cache.known_const_val(src.0);
                            let rd = cache.alloc_gpr_dst(dst.0, rs, 255);
                            asm.emit_mov_rr(rd, rs);
                            cache.store_int(&mut asm, RBX, dst.0, rd);
                            if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                                *c = cval;
                            }
                        }
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        let rd = cache.alloc_gpr_dst(dst.0, rs, 255);
                        asm.emit_test_rr(rs, rs);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    ScalarSlotKind::Float => {
                        let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                        asm.emit_cvttsd2si(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MIN);
                        asm.emit_cmp_rr(RAX, R10);
                        let ok_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_movapd_rr(XMM0, xs);
                        emit_helper_call(&mut asm, abi, jit_f64_to_i64_trunc as *const () as usize);
                        let ok_pos = asm.pos();
                        asm.patch_rel32(ok_patch, ok_pos);
                        cache.clear();
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    _ => unreachable!("verified CvtToI requires Int/Bool/Float"),
                }
            }
            Instruction::BinaryI { op, dst, a, b } => match op {
                BinaryIntOp::Add => {
                    if let Some(imm) = cache.const_i32(b.0) {
                        let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, ra);
                        asm.emit_add_imm(rd, imm);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    } else if let Some(imm) = cache.const_i32(a.0) {
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, rb);
                        asm.emit_add_imm(rd, imm);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    } else {
                        let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        let rd = cache.alloc_gpr_dst(dst.0, rb, 255);
                        if rd == rb && rd != ra {
                            asm.emit_add_rr(rd, ra);
                        } else {
                            asm.emit_mov_rr(rd, ra);
                            asm.emit_add_rr(rd, rb);
                        }
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
                BinaryIntOp::Sub => {
                    if let Some(imm) = cache.const_i32(b.0) {
                        let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, ra);
                        asm.emit_sub_imm(rd, imm);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    } else {
                        let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        let rd = cache.alloc_gpr_dst(dst.0, rb, 255);
                        if rd == rb && rd != ra {
                            asm.emit_mov_rr(R11, rb);
                            asm.emit_mov_rr(rd, ra);
                            asm.emit_sub_rr(rd, R11);
                        } else {
                            asm.emit_mov_rr(rd, ra);
                            asm.emit_sub_rr(rd, rb);
                        }
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
                BinaryIntOp::Mul => {
                    let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                    let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                    let rd = cache.alloc_gpr_dst(dst.0, rb, 255);
                    if rd == rb && rd != ra {
                        asm.emit_imul_rr(rd, ra);
                    } else {
                        asm.emit_mov_rr(rd, ra);
                        asm.emit_imul_rr(rd, rb);
                    }
                    cache.store_int(&mut asm, RBX, dst.0, rd);
                }
                BinaryIntOp::Div | BinaryIntOp::Mod => {
                    let is_mod = *op == BinaryIntOp::Mod;
                    if let Some(d) = cache
                        .known_const_val(b.0)
                        .filter(|&d| can_strength_reduce_div_const(d))
                    {
                        let ra = cache.read_int(&mut asm, RBX, a.0, RAX);
                        emit_const_div_mod_x86(&mut asm, is_mod, ra, d);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    } else {
                        let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        asm.emit_test_rr(rb, rb);
                        let div0_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                        deopt_stubs.push(DeoptStub {
                            patch_off: div0_patch,
                            status: STATUS_DIVISION_BY_ZERO,
                            vbc_pc: item.pc,
                        });
                        // Guard `rb == -1` to prevent x86_64 `#DE` SIGFPE on `i64::MIN / -1`
                        // and `i64::MIN % -1`, matching Tier-0 wrapping_div / wrapping_rem.
                        asm.emit_cmp_imm(rb, -1);
                        let normal_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        if is_mod {
                            asm.emit_mov_i64(RAX, 0);
                        } else {
                            asm.emit_mov_rr(RAX, ra);
                            asm.emit_neg(RAX);
                        }
                        let done_patch = asm.emit_jmp_rel32_placeholder();
                        let normal_pos = asm.pos();
                        asm.patch_rel32(normal_patch, normal_pos);
                        asm.emit_mov_rr(RAX, ra);
                        asm.emit_cqo();
                        asm.emit_idiv_one(rb);
                        if is_mod {
                            asm.emit_mov_rr(RAX, RDX);
                        }
                        let done_pos = asm.pos();
                        asm.patch_rel32(done_patch, done_pos);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
                _ => unreachable!("verified scalar region rejected BinaryIntOp"),
            },
            Instruction::UnaryI { op, dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                asm.emit_mov_rr(rd, rs);
                match op {
                    UnaryIntOp::Neg => asm.emit_neg(rd),
                    UnaryIntOp::Abs => {
                        asm.emit_mov_rr(R11, rd);
                        asm.emit_neg(R11);
                        asm.emit_test_rr(rd, rd);
                        asm.emit_cmovcc(CC_S, rd, R11);
                    }
                    UnaryIntOp::Inc => asm.emit_add_imm(rd, 1),
                    UnaryIntOp::Dec => asm.emit_sub_imm(rd, 1),
                }
                cache.store_int(&mut asm, RBX, dst.0, rd);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                match op {
                    BitwiseOp::Not => {
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, ra);
                        asm.emit_not(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    BitwiseOp::Shl | BitwiseOp::Shr | BitwiseOp::Ushr => {
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        asm.emit_mov_rr(RCX, rb);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, ra);
                        match op {
                            BitwiseOp::Shl => asm.emit_shl_cl(rd),
                            BitwiseOp::Shr => asm.emit_sar_cl(rd),
                            BitwiseOp::Ushr => asm.emit_shr_cl(rd),
                            _ => unreachable!(),
                        }
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    other => {
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        let rd = cache.alloc_gpr_dst(dst.0, rb, 255);
                        let rhs = if rd == rb && rd != ra {
                            ra
                        } else {
                            asm.emit_mov_rr(rd, ra);
                            rb
                        };
                        match other {
                            BitwiseOp::And => asm.emit_and_rr(rd, rhs),
                            BitwiseOp::Or => asm.emit_or_rr(rd, rhs),
                            BitwiseOp::Xor => asm.emit_xor_rr(rd, rhs),
                            _ => unreachable!(),
                        }
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
            }
            Instruction::CmpI { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                let cc = cmp_int_cc(*op);
                if let Some(imm) = cache.const_i32(b.0) {
                    asm.emit_cmp_imm(ra, imm);
                } else {
                    let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                    asm.emit_cmp_rr(ra, rb);
                }
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                // SETcc, MOVZX, MOV store, and metered LEA all preserve RFLAGS.
                asm.emit_setcc_al(cc);
                asm.emit_movzx_r64_al(rd);
                cache.store_int(&mut asm, RBX, dst.0, rd);
                fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, cc);
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let xa = cache.read_float(&mut asm, RBX, a.0, 255);
                let xb = cache.read_float(&mut asm, RBX, b.0, xa);
                let xd = cache.alloc_fp_dst(dst.0, xb, 255);
                if xd == xb && xd != xa {
                    match op {
                        BinaryFloatOp::Add => asm.emit_addsd(xd, xa),
                        BinaryFloatOp::Mul => asm.emit_mulsd(xd, xa),
                        BinaryFloatOp::Sub => {
                            asm.emit_movapd_rr(XMM1, xb);
                            asm.emit_movapd_rr(xd, xa);
                            asm.emit_subsd(xd, XMM1);
                        }
                        BinaryFloatOp::Div => {
                            asm.emit_movapd_rr(XMM1, xb);
                            asm.emit_movapd_rr(xd, xa);
                            asm.emit_divsd(xd, XMM1);
                        }
                        _ => unreachable!("verified scalar region rejected BinaryFloatOp"),
                    }
                } else {
                    asm.emit_movapd_rr(xd, xa);
                    match op {
                        BinaryFloatOp::Add => asm.emit_addsd(xd, xb),
                        BinaryFloatOp::Sub => asm.emit_subsd(xd, xb),
                        BinaryFloatOp::Mul => asm.emit_mulsd(xd, xb),
                        BinaryFloatOp::Div => asm.emit_divsd(xd, xb),
                        _ => unreachable!("verified scalar region rejected BinaryFloatOp"),
                    }
                }
                cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
            }
            Instruction::UnaryF { op, dst, src } => {
                let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                match op {
                    UnaryFloatOp::Sqrt => {
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_sqrtsd(xd, xs);
                        cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
                    }
                    UnaryFloatOp::Neg => {
                        asm.emit_movq_gpr_xmm(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MIN);
                        asm.emit_xor_rr(RAX, R10);
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.store_float_gpr(&mut asm, RBX, dst.0, RAX);
                    }
                    UnaryFloatOp::Abs => {
                        asm.emit_movq_gpr_xmm(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MAX);
                        asm.emit_and_rr(RAX, R10);
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.store_float_gpr(&mut asm, RBX, dst.0, RAX);
                    }
                    _ => unreachable!("verified scalar region rejected UnaryFloatOp"),
                }
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (op, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                    .expect("verified MathExtended unary f64");
                let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                match op {
                    MathSubOpcode::AbsF64 => {
                        asm.emit_movq_gpr_xmm(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MAX);
                        asm.emit_and_rr(RAX, R10);
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.store_float_gpr(&mut asm, RBX, dst.0, RAX);
                    }
                    MathSubOpcode::SqrtF64 => {
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_sqrtsd(xd, xs);
                        cache.store_float_xmm(&mut asm, RBX, dst.0, xd);
                    }
                    MathSubOpcode::ExpF64 | MathSubOpcode::LogF64 => {
                        asm.emit_movapd_rr(XMM0, xs);
                        let helper = match op {
                            MathSubOpcode::ExpF64 => jit_math_exp_f64 as *const () as usize,
                            MathSubOpcode::LogF64 => jit_math_ln_f64 as *const () as usize,
                            _ => unreachable!(),
                        };
                        emit_helper_call(&mut asm, abi, helper);
                        cache.clear();
                        asm.emit_movsd_store(RBX, i32::from(dst.0) * 8, XMM0);
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_movapd_rr(xd, XMM0);
                    }
                    _ => unreachable!("verified MathExtended unary f64"),
                }
            }
            Instruction::CmpF { op, dst, a, b } => {
                let xa = cache.read_float(&mut asm, RBX, a.0, 255);
                let xb = cache.read_float(&mut asm, RBX, b.0, xa);
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                // IEEE-754 NaN-exact comparisons via `ucomisd`:
                //   NaN sets ZF=1, PF=1, CF=1.
                //   Gt/Ge/Lt/Le use `seta`/`setae` (swapping operands for Lt/Le),
                //   which are 1-flag NaN-exact and safely fusable with `JmpIf`/`JmpNot`.
                match op {
                    CompareOp::Gt => {
                        asm.emit_ucomisd(xa, xb);
                        asm.emit_setcc_al(CC_A);
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                        fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, CC_A);
                    }
                    CompareOp::Ge => {
                        asm.emit_ucomisd(xa, xb);
                        asm.emit_setcc_al(CC_AE);
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                        fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, CC_AE);
                    }
                    CompareOp::Lt => {
                        asm.emit_ucomisd(xb, xa);
                        asm.emit_setcc_al(CC_A);
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                        fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, CC_A);
                    }
                    CompareOp::Le => {
                        asm.emit_ucomisd(xb, xa);
                        asm.emit_setcc_al(CC_AE);
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                        fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, CC_AE);
                    }
                    CompareOp::Eq => {
                        asm.emit_ucomisd(xa, xb);
                        asm.emit_setcc_al(CC_E);
                        asm.emit_setcc_dl(CC_NP);
                        asm.emit_and_al_dl();
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    CompareOp::Ne => {
                        asm.emit_ucomisd(xa, xb);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_setcc_dl(CC_P);
                        asm.emit_or_al_dl();
                        asm.emit_movzx_r64_al(rd);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
            }
            Instruction::Len { dst, arr, .. } => {
                let ScalarSlotKind::ArrayView { view_idx, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified Len requires ArrayView");
                };
                let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                if let Some(len_hw) = pinned.view_len_reg(view_idx) {
                    asm.emit_mov_rr(rd, len_hw);
                } else {
                    asm.emit_load_i64(rd, R12, i32::from(view_idx) * 16 + 8);
                }
                cache.store_int(&mut asm, RBX, dst.0, rd);
            }
            Instruction::GetE {
                dst,
                arr,
                idx: idx_reg,
            } => {
                let ScalarSlotKind::ArrayView { view_idx, elem, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified GetE requires ArrayView");
                };
                let ridx = cache.read_int(&mut asm, RBX, idx_reg.0, R10);
                let len_hw = pinned.load_view_len(&mut asm, view_idx, R11);
                asm.emit_cmp_rr(ridx, len_hw);
                let oob_patch = asm.emit_jcc_rel32_placeholder(CC_AE);
                deopt_stubs.push(DeoptStub {
                    patch_off: oob_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                });
                let data_hw = pinned.load_view_data(&mut asm, view_idx, R11);
                asm.emit_load_sib8(RAX, data_hw, ridx);
                match elem {
                    ArrayElemKind::Float => {
                        asm.emit_mov_i64(R10, 0x7FF8_0000_0000_0000u64 as i64);
                        asm.emit_mov_rr(R11, RAX);
                        asm.emit_and_rr(R11, R10);
                        asm.emit_cmp_rr(R11, R10);
                        let tag_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                        deopt_stubs.push(DeoptStub {
                            patch_off: tag_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.store_float_gpr(&mut asm, RBX, dst.0, RAX);
                    }
                    ArrayElemKind::Int => {
                        asm.emit_mov_rr(R10, RAX);
                        asm.emit_shr_imm(R10, 48);
                        asm.emit_cmp_imm(R10, 0x7FF9);
                        let tag_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        deopt_stubs.push(DeoptStub {
                            patch_off: tag_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        asm.emit_shl_imm(RAX, 16);
                        asm.emit_sar_imm(RAX, 16);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                }
            }
            Instruction::SetE {
                arr,
                idx: idx_reg,
                value: val,
            } => {
                let ScalarSlotKind::ArrayView {
                    view_idx,
                    elem,
                    writable: true,
                    ..
                } = item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified SetE requires writable ArrayView");
                };
                let ridx = cache.read_int(&mut asm, RBX, idx_reg.0, R10);
                let len_hw = pinned.load_view_len(&mut asm, view_idx, R11);
                asm.emit_cmp_rr(ridx, len_hw);
                let oob_patch = asm.emit_jcc_rel32_placeholder(CC_AE);
                deopt_stubs.push(DeoptStub {
                    patch_off: oob_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                });
                match elem {
                    ArrayElemKind::Float => {
                        if let Some(xv) = cache.find_fp(val.0) {
                            asm.emit_movq_gpr_xmm(RAX, xv);
                        } else {
                            asm.emit_load_i64(RAX, RBX, i32::from(val.0) * 8);
                        }
                        asm.emit_mov_i64(RCX, 0x7FF8_0000_0000_0000u64 as i64);
                        asm.emit_mov_rr(R11, RAX);
                        asm.emit_and_rr(R11, RCX);
                        asm.emit_cmp_rr(R11, RCX);
                        let nan_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                        deopt_stubs.push(DeoptStub {
                            patch_off: nan_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R11);
                        asm.emit_store_sib8(data_hw, ridx, RAX);
                    }
                    ArrayElemKind::Int => {
                        let rval = cache.read_int(&mut asm, RBX, val.0, RAX);
                        asm.emit_mov_rr(R11, rval);
                        asm.emit_shl_imm(R11, 16);
                        asm.emit_sar_imm(R11, 16);
                        asm.emit_cmp_rr(R11, rval);
                        let box_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        deopt_stubs.push(DeoptStub {
                            patch_off: box_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        asm.emit_mov_rr(RAX, rval);
                        asm.emit_mov_i64(RCX, 0x0000_FFFF_FFFF_FFFFu64 as i64);
                        asm.emit_and_rr(RAX, RCX);
                        asm.emit_mov_i64(RCX, 0x7FF9_0000_0000_0000u64 as i64);
                        asm.emit_or_rr(RAX, RCX);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R11);
                        asm.emit_store_sib8(data_hw, ridx, RAX);
                    }
                }
            }
            Instruction::GetF {
                dst,
                obj,
                field_idx,
            } => {
                let ScalarSlotKind::RecordView { view_idx, .. } =
                    item.in_slot_kinds[usize::from(obj.0)]
                else {
                    unreachable!("verified GetF requires RecordView");
                };
                let field_off = i32::from(u16::try_from(*field_idx).expect("verified field_idx")) * 8;
                match item.resolved_field_kind {
                    Some(ScalarSlotKind::ArrayView { .. }) => {
                        cache.invalidate(dst.0);
                    }
                    Some(ScalarSlotKind::Float) => {
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                        asm.emit_load_i64(RAX, data_hw, field_off);
                        asm.emit_mov_i64(R10, 0x7FF8_0000_0000_0000u64 as i64);
                        asm.emit_mov_rr(R11, RAX);
                        asm.emit_and_rr(R11, R10);
                        asm.emit_cmp_rr(R11, R10);
                        let nan_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                        deopt_stubs.push(DeoptStub {
                            patch_off: nan_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.store_float_gpr(&mut asm, RBX, dst.0, RAX);
                    }
                    Some(ScalarSlotKind::Int) => {
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                        asm.emit_load_i64(RAX, data_hw, field_off);
                        asm.emit_mov_rr(R10, RAX);
                        asm.emit_shr_imm(R10, 48);
                        asm.emit_cmp_imm(R10, 0x7FF9);
                        let tag_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        deopt_stubs.push(DeoptStub {
                            patch_off: tag_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        asm.emit_shl_imm(RAX, 16);
                        asm.emit_sar_imm(RAX, 16);
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    Some(ScalarSlotKind::Bool) => {
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                        asm.emit_load_i64(RAX, data_hw, field_off);
                        asm.emit_mov_i64(R10, 0x7FFA_0000_0000_0000u64 as i64);
                        asm.emit_xor_rr(RAX, R10);
                        asm.emit_cmp_imm(RAX, 1);
                        let tag_patch = asm.emit_jcc_rel32_placeholder(CC_A);
                        deopt_stubs.push(DeoptStub {
                            patch_off: tag_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                    }
                    other => unreachable!("verified GetF unexpected field kind: {other:?}"),
                }
            }
            Instruction::SetF {
                obj,
                field_idx,
                value: val,
            } => {
                let ScalarSlotKind::RecordView {
                    view_idx,
                    writable: true,
                    ..
                } = item.in_slot_kinds[usize::from(obj.0)]
                else {
                    unreachable!("verified SetF requires writable RecordView");
                };
                let field_off = i32::from(u16::try_from(*field_idx).expect("verified field_idx")) * 8;
                match item.resolved_field_kind {
                    Some(ScalarSlotKind::Float) => {
                        if let Some(xv) = cache.find_fp(val.0) {
                            asm.emit_movq_gpr_xmm(RAX, xv);
                        } else {
                            asm.emit_load_i64(RAX, RBX, i32::from(val.0) * 8);
                        }
                        asm.emit_mov_i64(R10, 0x7FF8_0000_0000_0000u64 as i64);
                        asm.emit_mov_rr(R11, RAX);
                        asm.emit_and_rr(R11, R10);
                        asm.emit_cmp_rr(R11, R10);
                        let nan_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                        deopt_stubs.push(DeoptStub {
                            patch_off: nan_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                        asm.emit_store_i64(data_hw, field_off, RAX);
                    }
                    Some(ScalarSlotKind::Int) => {
                        let rval = cache.read_int(&mut asm, RBX, val.0, RAX);
                        asm.emit_mov_rr(R11, rval);
                        asm.emit_shl_imm(R11, 16);
                        asm.emit_sar_imm(R11, 16);
                        asm.emit_cmp_rr(R11, rval);
                        let box_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                        deopt_stubs.push(DeoptStub {
                            patch_off: box_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        asm.emit_mov_rr(RAX, rval);
                        asm.emit_mov_i64(R10, 0x0000_FFFF_FFFF_FFFFu64 as i64);
                        asm.emit_and_rr(RAX, R10);
                        asm.emit_mov_i64(R10, 0x7FF9_0000_0000_0000u64 as i64);
                        asm.emit_or_rr(RAX, R10);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                        asm.emit_store_i64(data_hw, field_off, RAX);
                    }
                    Some(ScalarSlotKind::Bool) => {
                        let rval = cache.read_int(&mut asm, RBX, val.0, R11);
                        asm.emit_test_rr(rval, rval);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_movzx_r64_al(RAX);
                        asm.emit_mov_i64(R10, 0x7FFA_0000_0000_0000u64 as i64);
                        asm.emit_or_rr(RAX, R10);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                        asm.emit_store_i64(data_hw, field_off, RAX);
                    }
                    other => unreachable!("verified SetF unexpected field kind: {other:?}"),
                }
            }
            Instruction::Jmp { .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified Jmp target");
                if is_backedge {
                    asm.emit_test_rr(R13, R13);
                    let fuel_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: fuel_patch,
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                    });
                    asm.emit_sub_imm(R13, 1);
                }
                let p = asm.emit_jmp_rel32_placeholder();
                patches.push(Patch {
                    patch_off: p,
                    target_instr: target_idx,
                });
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified cond branch target");
                let take_on_nonzero = matches!(item.instr, Instruction::JmpIf { .. });
                let rc = cache.read_int(&mut asm, RBX, cond.0, R10);
                asm.emit_test_rr(rc, rc);
                if !is_backedge {
                    let cc = if take_on_nonzero { CC_NE } else { CC_E };
                    let p = asm.emit_jcc_rel32_placeholder(cc);
                    patches.push(Patch {
                        patch_off: p,
                        target_instr: target_idx,
                    });
                } else {
                    let skip_cc = if take_on_nonzero { CC_E } else { CC_NE };
                    let skip_patch = asm.emit_jcc_rel32_placeholder(skip_cc);
                    asm.emit_test_rr(R13, R13);
                    let fuel_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: fuel_patch,
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                    });
                    asm.emit_sub_imm(R13, 1);
                    let p = asm.emit_jmp_rel32_placeholder();
                    patches.push(Patch {
                        patch_off: p,
                        target_instr: target_idx,
                    });
                    let after = asm.pos();
                    asm.patch_rel32(skip_patch, after);
                }
            }
            Instruction::JmpCmp { op, a, b, .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified JmpCmp target");
                let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                if let Some(imm) = cache.const_i32(b.0) {
                    asm.emit_cmp_imm(ra, imm);
                } else {
                    let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                    asm.emit_cmp_rr(ra, rb);
                }
                let cc = cmp_int_cc(*op);
                if !is_backedge {
                    let p = asm.emit_jcc_rel32_placeholder(cc);
                    patches.push(Patch {
                        patch_off: p,
                        target_instr: target_idx,
                    });
                } else {
                    let skip_patch = asm.emit_jcc_rel32_placeholder(cc ^ 1);
                    asm.emit_test_rr(R13, R13);
                    let fuel_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: fuel_patch,
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                    });
                    asm.emit_sub_imm(R13, 1);
                    let p = asm.emit_jmp_rel32_placeholder();
                    patches.push(Patch {
                        patch_off: p,
                        target_instr: target_idx,
                    });
                    let after = asm.pos();
                    asm.patch_rel32(skip_patch, after);
                }
            }
            Instruction::Call { dst, args, .. } => {
                if item.native_callee.is_none()
                    && let Some(const_bits) = item.const_bits
                {
                    if metered {
                        retire(&mut asm, 2);
                    }
                    let is_float = region
                        .instructions
                        .get(idx + 1)
                        .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                        .is_some_and(|k| *k == ScalarSlotKind::Float);
                    if is_float {
                        let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                        asm.emit_mov_i64(R10, const_bits);
                        asm.emit_movq_xmm_gpr(xd, R10);
                        cache.store_float_gpr(&mut asm, RBX, dst.0, R10);
                    } else {
                        let rd = cache.alloc_gpr_dst(dst.0, 255, 255);
                        asm.emit_mov_i64(rd, const_bits);
                        cache.store_int(&mut asm, RBX, dst.0, rd);
                        if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                            *c = Some(const_bits);
                        }
                    }
                    idx += 1;
                    continue;
                }
                let nc = item.native_callee.expect("verified native callee");
                if let Some(fast_ptr) = nc.fast_entry_ptr {
                    // Promoted Ints live in R15 (disjoint from FAST_LEAF_ARG_REGS);
                    // all other registers are write-through in `[rbx + arg*8]`.
                    for k in 0..u16::from(args.count) {
                        let arg_reg = args.start.0 + k;
                        let dst_arg_hw = FAST_LEAF_ARG_REGS[usize::from(k)];
                        if let Some(phw) = cache.find_promoted_gpr(arg_reg) {
                            asm.emit_mov_rr(dst_arg_hw, phw);
                        } else {
                            asm.emit_load_i64(dst_arg_hw, RBX, i32::from(arg_reg) * 8);
                        }
                    }
                    asm.emit_mov_i64(RAX, fast_ptr as i64);
                    asm.emit_call_reg(RAX);
                    cache.clear();
                    if let Some(phw) = cache.find_promoted_gpr(dst.0) {
                        asm.emit_mov_rr(phw, RAX);
                    } else {
                        asm.emit_store_i64(RBX, i32::from(dst.0) * 8, RAX);
                        let slot0 = cache.gpr_regs[0];
                        asm.emit_mov_rr(slot0, RAX);
                        cache.bind_gpr_exact(dst.0, slot0, None);
                    }
                } else {
                    let callee_slots =
                        i32::from(nc.callee_reg_count).max(i32::from(args.count)).max(1);
                    let regs_bytes = (callee_slots * 8 + 15) & !15;
                    let views_count = item.call_view_map.map_or(0i32, |(_, c)| i32::from(c));
                    let views_bytes = views_count * 16;
                    let call_area: i32 = match abi {
                        X86CallingConv::SysV => 0,
                        X86CallingConv::Win64 => 48, // 32B shadow + 16B stack args 5 & 6
                    };
                    let frame_bytes = call_area + regs_bytes + 16 + views_bytes;
                    let regs_off = call_area;
                    let out_off = call_area + regs_bytes;
                    let deopt_off = out_off + 8;
                    let views_off = out_off + 16;

                    let sync_fuel = track_fuel && nc.callee_has_backedge;
                    if sync_fuel {
                        asm.emit_load_i64(R10, RBP, fuel_slot);
                        asm.emit_store_i64(R10, 0, R13);
                    }
                    asm.emit_sub_imm(RSP, frame_bytes);

                    // Populate callee register window from promoted R15 or `[rbx + arg*8]`.
                    for k in 0..u16::from(args.count) {
                        let arg_reg = args.start.0 + k;
                        let arg_kind = item
                            .in_slot_kinds
                            .get(usize::from(arg_reg))
                            .copied()
                            .unwrap_or(ScalarSlotKind::Unknown);
                        if matches!(
                            arg_kind,
                            ScalarSlotKind::ArrayView { .. } | ScalarSlotKind::RecordView { .. }
                        ) {
                            asm.emit_mov_i64(R10, 0);
                        } else if let Some(phw) = cache.find_promoted_gpr(arg_reg) {
                            asm.emit_mov_rr(R10, phw);
                        } else {
                            asm.emit_load_i64(R10, RBX, i32::from(arg_reg) * 8);
                        }
                        asm.emit_store_i64(RSP, regs_off + i32::from(k) * 8, R10);
                    }

                    // Populate forwarded read-only view table on stack if needed.
                    if let Some((map, count)) = item.call_view_map {
                        for cv in 0..i32::from(count) {
                            let caller_v = map[cv as usize];
                            let dreg = pinned.load_view_data(&mut asm, caller_v, R10);
                            let lreg = pinned.load_view_len(&mut asm, caller_v, R11);
                            asm.emit_store_i64(RSP, views_off + cv * 16, dreg);
                            asm.emit_store_i64(RSP, views_off + cv * 16 + 8, lreg);
                        }
                    }

                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_lea_disp(RDI, RSP, regs_off);
                            asm.emit_load_i64(RSI, RBP, fuel_slot);
                            asm.emit_lea_disp(RDX, RSP, out_off);
                            asm.emit_lea_disp(RCX, RSP, deopt_off);
                            if views_count > 0 {
                                asm.emit_lea_disp(R8, RSP, views_off);
                            } else {
                                asm.emit_mov_i64(R8, 0);
                            }
                            asm.emit_mov_i64(R9, 0);
                        }
                        X86CallingConv::Win64 => {
                            if views_count > 0 {
                                asm.emit_lea_disp(R10, RSP, views_off);
                            } else {
                                asm.emit_mov_i64(R10, 0);
                            }
                            asm.emit_store_i64(RSP, 32, R10); // arg 5: views
                            asm.emit_mov_i64(R10, 0);
                            asm.emit_store_i64(RSP, 40, R10); // arg 6: retired (unmetered)
                            asm.emit_lea_disp(RCX, RSP, regs_off);
                            asm.emit_load_i64(RDX, RBP, fuel_slot);
                            asm.emit_lea_disp(R8, RSP, out_off);
                            asm.emit_lea_disp(R9, RSP, deopt_off);
                        }
                    }

                    asm.emit_mov_i64(RAX, nc.entry_ptr as i64);
                    asm.emit_call_reg(RAX);
                    cache.clear();
                    asm.emit_load_i64(R10, RSP, out_off);
                    asm.emit_add_imm(RSP, frame_bytes);
                    if sync_fuel {
                        asm.emit_load_i64(R11, RBP, fuel_slot);
                        asm.emit_load_i64(R13, R11, 0);
                    }
                    // Check status AFTER restoring RSP so any deopt jump reaches the
                    // balanced epilogue cleanly.
                    asm.emit_test_rr(RAX, RAX);
                    let deopt_patch = asm.emit_jcc_rel32_placeholder(CC_NE);
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                    });
                    if let Some(phw) = cache.find_promoted_gpr(dst.0) {
                        asm.emit_mov_rr(phw, R10);
                    } else {
                        asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
                        if matches!(
                            nc.callee_return_kind,
                            ScalarSlotKind::Int | ScalarSlotKind::Bool
                        ) {
                            let slot0 = cache.gpr_regs[0];
                            asm.emit_mov_rr(slot0, R10);
                            cache.bind_gpr_exact(dst.0, slot0, None);
                        } else if nc.callee_return_kind == ScalarSlotKind::Float {
                            let xd = cache.alloc_fp_dst(dst.0, 255, 255);
                            asm.emit_movq_xmm_gpr(xd, R10);
                        }
                    }
                }
            }
            Instruction::Ret { value } => {
                let kind = item
                    .in_slot_kinds
                    .get(usize::from(value.0))
                    .copied()
                    .unwrap_or(ScalarSlotKind::Unknown);
                let rv = if matches!(kind, ScalarSlotKind::Int | ScalarSlotKind::Bool) {
                    cache.read_int(&mut asm, RBX, value.0, R10)
                } else if kind == ScalarSlotKind::Float {
                    if let Some(xw) = cache.find_fp(value.0) {
                        asm.emit_movq_gpr_xmm(R10, xw);
                    } else {
                        asm.emit_load_i64(R10, RBX, i32::from(value.0) * 8);
                    }
                    R10
                } else {
                    asm.emit_load_i64(R10, RBX, i32::from(value.0) * 8);
                    R10
                };
                asm.emit_load_i64(R11, RBP, out_slot);
                asm.emit_store_i64(R11, 0, rv);
                if track_fuel {
                    asm.emit_load_i64(R11, RBP, fuel_slot);
                    asm.emit_store_i64(R11, 0, R13);
                }
                if metered {
                    asm.emit_load_i64(R11, RBP, retired_slot);
                    asm.emit_store_i64(R11, 0, R14);
                }
                asm.emit_mov_i64(RAX, i64::from(STATUS_NORMAL_RETURN));
                let p = asm.emit_jmp_rel32_placeholder();
                epilogue_patches.push(p);
            }
            Instruction::RetV => {
                asm.emit_load_i64(R11, RBP, out_slot);
                asm.emit_mov_i64(R10, 0);
                asm.emit_store_i64(R11, 0, R10);
                if track_fuel {
                    asm.emit_load_i64(R11, RBP, fuel_slot);
                    asm.emit_store_i64(R11, 0, R13);
                }
                if metered {
                    asm.emit_load_i64(R11, RBP, retired_slot);
                    asm.emit_store_i64(R11, 0, R14);
                }
                asm.emit_mov_i64(RAX, i64::from(STATUS_NORMAL_RETURN));
                let p = asm.emit_jmp_rel32_placeholder();
                epilogue_patches.push(p);
            }
            _ => unreachable!("verified scalar region rejected instruction"),
        }
        idx += 1;
    }

    // Fall-off-end safety return (0).
    if metered {
        retire(&mut asm, region.instructions.len() - segment);
        asm.emit_load_i64(R11, RBP, retired_slot);
        asm.emit_store_i64(R11, 0, R14);
    }
    asm.emit_load_i64(R11, RBP, out_slot);
    asm.emit_mov_i64(R10, 0);
    asm.emit_store_i64(R11, 0, R10);
    if track_fuel {
        asm.emit_load_i64(R11, RBP, fuel_slot);
        asm.emit_store_i64(R11, 0, R13);
    }
    asm.emit_mov_i64(RAX, i64::from(STATUS_NORMAL_RETURN));
    let fallthrough_ep = asm.emit_jmp_rel32_placeholder();
    epilogue_patches.push(fallthrough_ep);

    // Emit cold deopt stubs (exact recoverable VBC PC + live fuel/retired writeback).
    let mut deopt_pcs: List<u32> = List::with_capacity(deopt_stubs.len());
    for stub in deopt_stubs.iter() {
        if !deopt_pcs.contains(&stub.vbc_pc) {
            deopt_pcs.push(stub.vbc_pc);
        }
        let stub_pos = asm.pos();
        asm.patch_rel32(stub.patch_off, stub_pos);
        if track_fuel {
            asm.emit_load_i64(R11, RBP, fuel_slot);
            asm.emit_store_i64(R11, 0, R13);
        }
        if metered {
            if stub.status != STATUS_FUEL_EXHAUSTED {
                let sidx = *region.pc_to_index.get(&stub.vbc_pc).expect("verified exit PC");
                retire(&mut asm, unpaid_prefix[sidx]);
            }
            asm.emit_load_i64(R11, RBP, retired_slot);
            asm.emit_store_i64(R11, 0, R14);
        }
        asm.emit_load_i64(R11, RBP, deopt_slot);
        asm.emit_mov_i64(R10, i64::from(stub.vbc_pc));
        asm.emit_store_u32(R11, 0, R10);
        asm.emit_mov_i64(RAX, i64::from(stub.status));
        let ep = asm.emit_jmp_rel32_placeholder();
        deopt_epilogue_patches.push(ep);
    }

    // Shared epilogue:
    // - Deopt / OSR exits flush promoted `R15` and `XMM10..XMM15` back into `[RBX]` once.
    // - Normal returns jump straight to `epilogue_pos`.
    let deopt_flush_pos = asm.pos();
    if let Some((r, hw)) = cache.promoted_gpr {
        asm.emit_store_i64(RBX, i32::from(r) * 8, hw);
    }
    for &(r, xmm) in &cache.promoted_fps[..cache.promoted_fps_len] {
        asm.emit_movsd_store(RBX, i32::from(r) * 8, xmm);
    }

    let epilogue_pos = asm.pos();
    asm.emit_add_imm(RSP, 40);
    if abi == X86CallingConv::Win64 {
        asm.emit_pop(RDI);
        asm.emit_pop(RSI);
    }
    asm.emit_pop(R15);
    asm.emit_pop(R14);
    asm.emit_pop(R13);
    asm.emit_pop(R12);
    asm.emit_pop(RBX);
    asm.emit_pop(RBP);
    asm.emit_ret();

    for p in epilogue_patches.iter() {
        asm.patch_rel32(*p, epilogue_pos);
    }
    let deopt_target = if cache.has_promoted_scalars() {
        deopt_flush_pos
    } else {
        epilogue_pos
    };
    for p in deopt_epilogue_patches.iter() {
        asm.patch_rel32(*p, deopt_target);
    }
    for patch in patches.iter() {
        let target_off = instr_byte_offsets[patch.target_instr];
        asm.patch_rel32(patch.patch_off, target_off);
    }

    EmittedCode {
        code: asm.bytes,
        pc_map,
        deopt_pcs,
        fast_entry_offset: None,
    }
}
