#![allow(missing_docs)]
//! Compact, Verum-owned AArch64 baseline machine-code emitter (T6607).
//!
//! Zero external compiler/JIT crates (no Cranelift, no LLVM). Emits verified
//! 32-bit AArch64 instructions directly from a [`VerifiedScalarRegion`],
//! producing an explicit [`PcMapEntry`] table and exact recoverable deopt stubs
//! for backedge fuel exhaustion and division-by-zero.
//!
//! Native entry ABI:
//! ```c
//! uint32_t entry(
//!     int64_t  *regs,     // x0 -> x19: VBC register window [0..register_count]
//!     uint64_t *fuel,     // x1 -> x20: in/out remaining backedge fuel
//!     int64_t  *out_val,  // x2 -> x21: out return value (status == 0)
//!     uint32_t *deopt_pc, // x3 -> x22: out exact VBC byte PC (status != 0)
//! );
//! ```
//! Status codes:
//! - `0` = `NormalReturn`
//! - `1` = `FuelExhausted`
//! - `2` = `DivisionByZero`
//! - `3` = `DeoptToTier0`

use super::backend::{
    can_strength_reduce_div_const, compute_branch_pred_counts, compute_loop_reg_plan,
    compute_region_liveness, has_math_helper_calls, instr_uses_defs, jit_math_exp_f64,
    jit_math_ln_f64, signed_div_magic, LoopGprAlloc, RegionLiveness,
};
pub use super::backend::{
    EmittedCode as EmittedAArch64, PcMapEntry, STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO,
    STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN,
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

// Callee-saved ABI frame registers + scratch registers:
const X0: u32 = 0;
const X1: u32 = 1;
const X2: u32 = 2;
const X3: u32 = 3;
const X4: u32 = 4; // views: *const JitArrayView (copied to X24 when has_views)
const X5: u32 = 5; // retired-step output pointer in metered entries
const X6: u32 = 6; // exact retirement accumulator, reserved only in call-free metered code
const X9: u32 = 9; // scratch D (caller-saved)
const X10: u32 = 10; // scratch A
const X11: u32 = 11; // scratch B
const X12: u32 = 12; // scratch C
const CACHE_REGS: [u32; 7] = [7, 8, 13, 14, 15, 16, 17]; // basic-block write-through GPR cache (never X18 on Darwin)
const LEAF_REG_MAP: [u32; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17]; // fast-leaf register file
const X19: u32 = 19; // regs: *mut i64 (non-leaf)
const X20: u32 = 20; // fuel: *mut u64 (non-leaf)
const X21: u32 = 21; // out_val: *mut i64 (non-leaf)
const X22: u32 = 22; // deopt_pc: *mut u32 (non-leaf)
const X23: u32 = 23; // remaining fuel counter (callee-saved, only when has_backedge)
const X24: u32 = 24; // views: *const JitArrayView (callee-saved, only when has_views)
const X25: u32 = 25; // loop-pinned view field or promoted Int (callee-saved, on demand)
const X26: u32 = 26;
const X27: u32 = 27;
const X28: u32 = 28;
const LOOP_CALLEE_GPRS: [u32; 4] = [X25, X26, X27, X28];
const X29: u32 = 29; // FP
const X30: u32 = 30; // LR
const SP: u32 = 31;

// Caller-saved FP registers (AAPCS64: D0..D7 and D16..D31 are volatile; D8..D15 are callee-saved):
const D0: u32 = 0; // scratch FP A
const D1: u32 = 1; // scratch FP B
const FP_CACHE_REGS: [u32; 8] = [3, 4, 5, 6, 7, 16, 17, 18]; // basic-block write-through FP cache
const LOOP_CALLEE_FPS: [u32; 8] = [8, 9, 10, 11, 12, 13, 14, 15]; // loop-promoted Float regs
const D19: u32 = 19; // diamond then-arm FP scratch
const D20: u32 = 20; // diamond else-arm FP scratch

// AArch64 condition codes:
const COND_EQ: u32 = 0x0;
const COND_NE: u32 = 0x1;
const COND_HS: u32 = 0x2; // C == 1 (unsigned >=; single-branch bounds check)
const COND_MI: u32 = 0x4; // N == 1 (IEEE-754 ordered < after FCMP)
const COND_HI: u32 = 0x8; // C == 1 && Z == 0 (unsigned >)
const COND_LS: u32 = 0x9; // C == 0 || Z == 1 (IEEE-754 ordered <= after FCMP)
const COND_GE: u32 = 0xA;
const COND_LT: u32 = 0xB;
const COND_GT: u32 = 0xC;
const COND_LE: u32 = 0xD;

fn cmp_to_cond(op: CompareOp) -> u32 {
    match op {
        CompareOp::Eq => COND_EQ,
        CompareOp::Ne => COND_NE,
        CompareOp::Lt => COND_LT,
        CompareOp::Le => COND_LE,
        CompareOp::Gt => COND_GT,
        CompareOp::Ge => COND_GE,
    }
}

/// IEEE-754 ordered/unordered condition codes following `FCMP Dn, Dm`:
/// NaN produces `N=0, Z=0, C=1, V=1`, making `Eq`/`Lt`/`Le`/`Gt`/`Ge` false
/// and `Ne` true.
fn fcmp_to_cond(op: CompareOp) -> u32 {
    match op {
        CompareOp::Eq => COND_EQ,
        CompareOp::Ne => COND_NE,
        CompareOp::Lt => COND_MI,
        CompareOp::Le => COND_LS,
        CompareOp::Gt => COND_GT,
        CompareOp::Ge => COND_GE,
    }
}

enum PatchKind {
    B,
    BCond(u32),
    Cbz(u32),
    Cbnz(u32),
}

struct Patch {
    word_index: usize,
    target_instr: usize,
    kind: PatchKind,
}

struct EpiloguePatch {
    word_index: usize,
}

struct DeoptStub {
    branch_word_index: usize,
    branch_kind: PatchKind,
    status: u32,
    vbc_pc: u32,
}

struct AArch64Assembler {
    words: List<u32>,
}

impl AArch64Assembler {
    fn new() -> Self {
        Self { words: List::new() }
    }

    #[inline]
    fn pos(&self) -> usize {
        self.words.len()
    }

    #[inline]
    fn byte_pos(&self) -> u32 {
        (self.words.len() * 4) as u32
    }

    #[inline]
    fn emit(&mut self, word: u32) {
        self.words.push(word);
    }

    fn emit_stp_pre(&mut self, rt1: u32, rt2: u32, rn: u32, imm_bytes: i32) {
        debug_assert!(imm_bytes % 8 == 0);
        let imm7 = ((imm_bytes / 8) as u32) & 0x7F;
        self.emit(0xA980_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1);
    }

    fn emit_stp_off(&mut self, rt1: u32, rt2: u32, rn: u32, imm_bytes: i32) {
        debug_assert!(imm_bytes % 8 == 0);
        let imm7 = ((imm_bytes / 8) as u32) & 0x7F;
        self.emit(0xA900_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1);
    }

    fn emit_ldp_off(&mut self, rt1: u32, rt2: u32, rn: u32, imm_bytes: i32) {
        debug_assert!(imm_bytes % 8 == 0);
        let imm7 = ((imm_bytes / 8) as u32) & 0x7F;
        self.emit(0xA940_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1);
    }

    fn emit_ldp_post(&mut self, rt1: u32, rt2: u32, rn: u32, imm_bytes: i32) {
        debug_assert!(imm_bytes % 8 == 0);
        let imm7 = ((imm_bytes / 8) as u32) & 0x7F;
        self.emit(0xA8C0_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1);
    }

    /// `STP Dt1, Dt2, [Xn, #imm_bytes]` — 64-bit FP pair save (signed offset, scale 8).
    fn emit_stp_d_off(&mut self, dt1: u32, dt2: u32, rn: u32, imm_bytes: i32) {
        debug_assert!(imm_bytes % 8 == 0 && (-512..=504).contains(&imm_bytes));
        let imm7 = ((imm_bytes / 8) as u32) & 0x7F;
        self.emit(0x6D00_0000 | (imm7 << 15) | (dt2 << 10) | (rn << 5) | dt1);
    }

    /// `LDP Dt1, Dt2, [Xn, #imm_bytes]` — 64-bit FP pair restore (signed offset, scale 8).
    fn emit_ldp_d_off(&mut self, dt1: u32, dt2: u32, rn: u32, imm_bytes: i32) {
        debug_assert!(imm_bytes % 8 == 0 && (-512..=504).contains(&imm_bytes));
        let imm7 = ((imm_bytes / 8) as u32) & 0x7F;
        self.emit(0x6D40_0000 | (imm7 << 15) | (dt2 << 10) | (rn << 5) | dt1);
    }

    fn emit_mov_reg(&mut self, rd: u32, rm: u32) {
        self.emit(0xAA00_03E0 | (rm << 16) | rd);
    }

    fn emit_ldr_x(&mut self, rt: u32, rn: u32, slot_index: u16) {
        let imm12 = u32::from(slot_index);
        debug_assert!(imm12 < 4096);
        self.emit(0xF940_0000 | (imm12 << 10) | (rn << 5) | rt);
    }

    fn emit_str_x(&mut self, rt: u32, rn: u32, slot_index: u16) {
        let imm12 = u32::from(slot_index);
        debug_assert!(imm12 < 4096);
        self.emit(0xF900_0000 | (imm12 << 10) | (rn << 5) | rt);
    }

    fn emit_str_w(&mut self, rt: u32, rn: u32) {
        self.emit(0xB900_0000 | (rn << 5) | rt);
    }

    /// `LDR Xt, [Xn, Xm, LSL #3]` — scaled 64-bit register-indexed load.
    fn emit_ldr_x_reg_scaled3(&mut self, rt: u32, rn: u32, rm: u32) {
        self.emit(0xF860_7800 | (rm << 16) | (rn << 5) | rt);
    }

    /// `STR Xt, [Xn, Xm, LSL #3]` — scaled 64-bit register-indexed store.
    fn emit_str_x_reg_scaled3(&mut self, rt: u32, rn: u32, rm: u32) {
        self.emit(0xF820_7800 | (rm << 16) | (rn << 5) | rt);
    }

    /// `SBFX Xd, Xn, #0, #48` — sign-extend 48-bit inline NaN-box integer.
    fn emit_sbfx_48(&mut self, rd: u32, rn: u32) {
        self.emit(0x9340_BC00 | (rn << 5) | rd);
    }

    /// `UBFX Xd, Xn, #0, #48` — zero-extend low 48 payload bits.
    fn emit_ubfx_48(&mut self, rd: u32, rn: u32) {
        self.emit(0xD340_BC00 | (rn << 5) | rd);
    }

    /// `LSR Xd, Xn, #48` — extract 16-bit NaN-box header prefix.
    fn emit_lsr_48(&mut self, rd: u32, rn: u32) {
        self.emit(0xD370_FC00 | (rn << 5) | rd);
    }

    fn emit_movz_x(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0xD280_0000 | (hw << 21) | (u32::from(imm16) << 5) | rd);
    }

    fn emit_movn_x(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0x9280_0000 | (hw << 21) | (u32::from(imm16) << 5) | rd);
    }

    fn emit_movk_x(&mut self, rd: u32, imm16: u16, hw: u32) {
        self.emit(0xF280_0000 | (hw << 21) | (u32::from(imm16) << 5) | rd);
    }

    fn emit_mov_i64(&mut self, rd: u32, val: i64) {
        let u = val as u64;
        if u <= 0xFFFF {
            self.emit_movz_x(rd, u as u16, 0);
            return;
        }
        let inv = !u;
        if inv <= 0xFFFF {
            self.emit_movn_x(rd, inv as u16, 0);
            return;
        }
        self.emit_movz_x(rd, (u & 0xFFFF) as u16, 0);
        let h1 = ((u >> 16) & 0xFFFF) as u16;
        let h2 = ((u >> 32) & 0xFFFF) as u16;
        let h3 = ((u >> 48) & 0xFFFF) as u16;
        if h1 != 0 {
            self.emit_movk_x(rd, h1, 1);
        }
        if h2 != 0 {
            self.emit_movk_x(rd, h2, 2);
        }
        if h3 != 0 {
            self.emit_movk_x(rd, h3, 3);
        }
    }

    fn emit_add_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x8B00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_sub_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xCB00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_add_imm(&mut self, rd: u32, rn: u32, imm12: u32) {
        self.emit(0x9100_0000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd);
    }

    fn emit_sub_imm(&mut self, rd: u32, rn: u32, imm12: u32) {
        self.emit(0xD100_0000 | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd);
    }

    fn emit_mul_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9B00_7C00 | (rm << 16) | (rn << 5) | rd);
    }

    /// `SMULH Xd, Xn, Xm` — signed 64×64 -> high 64 bits (for magic-multiplier division).
    fn emit_smulh_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9B40_7C00 | (rm << 16) | (rn << 5) | rd);
    }

    /// `ASR Xd, Xn, #shift` (`SBFM Xd, Xn, #shift, #63`, `0 <= shift <= 63`).
    fn emit_asr_imm(&mut self, rd: u32, rn: u32, shift: u32) {
        debug_assert!(shift < 64);
        self.emit(0x9340_FC00 | ((shift & 63) << 16) | (rn << 5) | rd);
    }

    /// `LSR Xd, Xn, #shift` (`UBFM Xd, Xn, #shift, #63`, `0 <= shift <= 63`).
    fn emit_lsr_imm(&mut self, rd: u32, rn: u32, shift: u32) {
        debug_assert!(shift < 64);
        self.emit(0xD340_FC00 | ((shift & 63) << 16) | (rn << 5) | rd);
    }

    /// `SUB Xd, Xn, Xm, LSL #shift` (`0 <= shift <= 63`).
    fn emit_sub_x_lsl(&mut self, rd: u32, rn: u32, rm: u32, shift: u32) {
        debug_assert!(shift < 64);
        self.emit(0xCB00_0000 | (rm << 16) | ((shift & 63) << 10) | (rn << 5) | rd);
    }

    /// `ADD Xd, Xn, Xm, LSR #shift` (`0 <= shift <= 63`).
    fn emit_add_x_lsr(&mut self, rd: u32, rn: u32, rm: u32, shift: u32) {
        debug_assert!(shift < 64);
        self.emit(0x8B40_0000 | (rm << 16) | ((shift & 63) << 10) | (rn << 5) | rd);
    }

    fn emit_sdiv_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_0C00 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_msub_x(&mut self, rd: u32, rn: u32, rm: u32, ra: u32) {
        self.emit(0x9B00_8000 | (rm << 16) | (ra << 10) | (rn << 5) | rd);
    }

    fn emit_neg_x(&mut self, rd: u32, rm: u32) {
        self.emit(0xCB00_03E0 | (rm << 16) | rd);
    }

    /// `CSEL Xd, Xn, Xm, cond` — branchless conditional select (preserves NZCV).
    fn emit_csel_x(&mut self, rd: u32, rn: u32, rm: u32, cond: u32) {
        self.emit(0x9A80_0000 | (rm << 16) | ((cond & 0xF) << 12) | (rn << 5) | rd);
    }

    fn emit_csneg_x(&mut self, rd: u32, rn: u32, rm: u32, cond: u32) {
        self.emit(0xDA80_0400 | (rm << 16) | ((cond & 0xF) << 12) | (rn << 5) | rd);
    }

    fn emit_and_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x8A00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_orr_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xAA00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_eor_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0xCA00_0000 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_mvn_x(&mut self, rd: u32, rm: u32) {
        self.emit(0xAA20_03E0 | (rm << 16) | rd);
    }

    fn emit_lslv_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2000 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_asrv_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2800 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_lsrv_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_2400 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_cmp_x(&mut self, rn: u32, rm: u32) {
        self.emit(0xEB00_001F | (rm << 16) | (rn << 5));
    }

    fn emit_cmp_imm(&mut self, rn: u32, imm12: u32) {
        debug_assert!(imm12 < 4096);
        self.emit(0xF100_001F | ((imm12 & 0xFFF) << 10) | (rn << 5));
    }

    fn emit_cmp_zero(&mut self, rn: u32) {
        self.emit(0xF100_001F | (rn << 5));
    }

    fn emit_cset_x(&mut self, rd: u32, cond: u32) {
        self.emit(0x9A9F_07E0 | (((cond ^ 1) & 0xF) << 12) | rd);
    }

    // ---- IEEE-754 binary64 FP instructions ----
    fn emit_ldr_d(&mut self, rt: u32, rn: u32, slot_index: u16) {
        let imm12 = u32::from(slot_index);
        debug_assert!(imm12 < 4096);
        self.emit(0xFD40_0000 | (imm12 << 10) | (rn << 5) | rt);
    }

    fn emit_str_d(&mut self, rt: u32, rn: u32, slot_index: u16) {
        let imm12 = u32::from(slot_index);
        debug_assert!(imm12 < 4096);
        self.emit(0xFD00_0000 | (imm12 << 10) | (rn << 5) | rt);
    }

    fn emit_fadd_d(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x1E60_2800 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_fsub_d(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x1E60_3800 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_fmul_d(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x1E60_0800 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_fdiv_d(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x1E60_1800 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_fabs_d(&mut self, rd: u32, rn: u32) {
        self.emit(0x1E60_C000 | (rn << 5) | rd);
    }

    fn emit_fneg_d(&mut self, rd: u32, rn: u32) {
        self.emit(0x1E61_4000 | (rn << 5) | rd);
    }

    fn emit_fsqrt_d(&mut self, rd: u32, rn: u32) {
        self.emit(0x1E61_C000 | (rn << 5) | rd);
    }

    fn emit_fcmp_d(&mut self, rn: u32, rm: u32) {
        self.emit(0x1E60_2000 | (rm << 16) | (rn << 5));
    }

    /// `FCSEL Dd, Dn, Dm, cond` — branchless binary64 conditional select (preserves NZCV).
    fn emit_fcsel_d(&mut self, rd: u32, rn: u32, rm: u32, cond: u32) {
        self.emit(0x1E60_0C00 | (rm << 16) | ((cond & 0xF) << 12) | (rn << 5) | rd);
    }

    /// `FMOV Dd, Dn` — double-precision register copy.
    fn emit_fmov_d(&mut self, rd: u32, rn: u32) {
        self.emit(0x1E60_4000 | (rn << 5) | rd);
    }

    /// `FMOV Dd, Xn` — bit-exact 64-bit GPR -> FP transfer.
    fn emit_fmov_dx(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E67_0000 | (rn << 5) | rd);
    }

    /// `FMOV Xd, Dn` — bit-exact 64-bit FP -> GPR transfer.
    fn emit_fmov_xd(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E66_0000 | (rn << 5) | rd);
    }

    fn emit_scvtf_dx(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E62_0000 | (rn << 5) | rd);
    }

    fn emit_fcvtzs_xd(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E78_0000 | (rn << 5) | rd);
    }

    fn emit_fcvtms_xd(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E70_0000 | (rn << 5) | rd);
    }

    fn emit_fcvtps_xd(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E68_0000 | (rn << 5) | rd);
    }

    fn emit_fcvtas_xd(&mut self, rd: u32, rn: u32) {
        self.emit(0x9E64_0000 | (rn << 5) | rd);
    }

    fn emit_ret(&mut self) {
        self.emit(0xD65F_03C0);
    }

    fn emit_blr(&mut self, rn: u32) {
        self.emit(0xD63F_0000 | ((rn & 0x1F) << 5));
    }

    fn emit_sub_sp_imm(&mut self, imm12: u32) {
        debug_assert!(imm12 < 4096 && imm12 % 16 == 0);
        self.emit(0xD100_03FF | ((imm12 & 0xFFF) << 10));
    }

    fn emit_add_sp_imm(&mut self, imm12: u32) {
        debug_assert!(imm12 < 4096 && imm12 % 16 == 0);
        self.emit(0x9100_03FF | ((imm12 & 0xFFF) << 10));
    }

    fn emit_add_x_sp_imm(&mut self, rd: u32, imm12: u32) {
        debug_assert!(rd < 31 && imm12 < 4096);
        self.emit(0x9100_03E0 | ((imm12 & 0xFFF) << 10) | (rd & 0x1F));
    }

    fn encode_branch(kind: &PatchKind, delta_words: i32) -> u32 {
        match kind {
            PatchKind::B => 0x1400_0000 | ((delta_words as u32) & 0x03FF_FFFF),
            PatchKind::BCond(cond) => {
                0x5400_0000 | (((delta_words as u32) & 0x0007_FFFF) << 5) | (cond & 0xF)
            }
            PatchKind::Cbz(rt) => {
                0xB400_0000 | (((delta_words as u32) & 0x0007_FFFF) << 5) | (rt & 0x1F)
            }
            PatchKind::Cbnz(rt) => {
                0xB500_0000 | (((delta_words as u32) & 0x0007_FFFF) << 5) | (rt & 0x1F)
            }
        }
    }

    fn patch_branch(&mut self, word_index: usize, target_word: usize, kind: &PatchKind) {
        let delta = target_word as i32 - word_index as i32;
        self.words[word_index] = Self::encode_branch(kind, delta);
    }
}

/// Emit exact signed 64-bit constant division (`is_mod == false`) or remainder
/// (`is_mod == true`) for `d` satisfying `can_strength_reduce_div_const(d)`.
/// Uses only `X11` and `X12` as scratch; safe when `rd == ra` (`ra` is never
/// overwritten before its last read).
fn emit_const_div_mod_x(
    asm: &mut AArch64Assembler,
    is_mod: bool,
    rd: u32,
    ra: u32,
    d: i64,
) {
    debug_assert!(can_strength_reduce_div_const(d));
    debug_assert!(ra != X11 && ra != X12 && rd != X11 && rd != X12);
    if d == 1 {
        if is_mod {
            asm.emit_movz_x(rd, 0, 0);
        } else if rd != ra {
            asm.emit_mov_reg(rd, ra);
        }
        return;
    }
    if d > 0 && (d as u64).is_power_of_two() {
        let k = d.trailing_zeros();
        // Signed truncating division by 2^k (1 <= k <= 62):
        // bias = (a < 0) ? (2^k - 1) : 0; q = (a + bias) >> k.
        asm.emit_asr_imm(X11, ra, 63);
        asm.emit_lsr_imm(X11, X11, 64 - k);
        asm.emit_add_x(X12, ra, X11);
        if is_mod {
            asm.emit_asr_imm(X12, X12, k);
            asm.emit_sub_x_lsl(rd, ra, X12, k);
        } else {
            asm.emit_asr_imm(rd, X12, k);
        }
        return;
    }
    let (magic, shift) = signed_div_magic(d);
    asm.emit_mov_i64(X11, magic);
    asm.emit_smulh_x(X12, ra, X11);
    if d > 0 && magic < 0 {
        asm.emit_add_x(X12, X12, ra);
    } else if d < 0 && magic > 0 {
        asm.emit_sub_x(X12, X12, ra);
    }
    if shift > 0 {
        asm.emit_asr_imm(X12, X12, shift);
    }
    if is_mod {
        asm.emit_add_x_lsr(X12, X12, X12, 63);
        asm.emit_mov_i64(X11, d);
        asm.emit_msub_x(rd, X12, X11, ra);
    } else {
        asm.emit_add_x_lsr(rd, X12, X12, 63);
    }
}

/// Loop-invariant view `data`/`len` pointers pinned in callee-saved GPRs
/// (`X25..X28`) for the lifetime of a looped region.
struct PinnedViews {
    data_regs: [(u8, u32); 4],
    data_len: usize,
    len_regs: [(u8, u32); 4],
    len_len: usize,
}

impl PinnedViews {
    fn new() -> Self {
        Self {
            data_regs: [(0, 0); 4],
            data_len: 0,
            len_regs: [(0, 0); 4],
            len_len: 0,
        }
    }

    fn push_data(&mut self, view_idx: u8, hw: u32) {
        self.data_regs[self.data_len] = (view_idx, hw);
        self.data_len += 1;
    }

    fn push_len(&mut self, view_idx: u8, hw: u32) {
        self.len_regs[self.len_len] = (view_idx, hw);
        self.len_len += 1;
    }

    #[inline]
    fn view_data_reg(&self, view_idx: u8) -> Option<u32> {
        self.data_regs[..self.data_len]
            .iter()
            .find_map(|&(v, hw)| (v == view_idx).then_some(hw))
    }

    #[inline]
    fn view_len_reg(&self, view_idx: u8) -> Option<u32> {
        self.len_regs[..self.len_len]
            .iter()
            .find_map(|&(v, hw)| (v == view_idx).then_some(hw))
    }

    #[inline]
    fn load_view_data(&self, asm: &mut AArch64Assembler, view_idx: u8, scratch: u32) -> u32 {
        if let Some(hw) = self.view_data_reg(view_idx) {
            return hw;
        }
        asm.emit_ldr_x(scratch, X24, u16::from(view_idx) * 2);
        scratch
    }

    #[inline]
    fn load_view_len(&self, asm: &mut AArch64Assembler, view_idx: u8, scratch: u32) -> u32 {
        if let Some(hw) = self.view_len_reg(view_idx) {
            return hw;
        }
        asm.emit_ldr_x(scratch, X24, u16::from(view_idx) * 2 + 1);
        scratch
    }
}

/// Basic-block write-through GPR (`CACHE_REGS`, 7 slots) + FP (`FP_CACHE_REGS`,
/// 8 slots) cache, whole-region callee-saved promoted registers (`X25..X28`,
/// `D8..D15`), and immediate-constant map.
///
/// Basic-block cache entries are cleared at every non-diamond branch target and
/// every `Call` and write straight through to `[regs_reg, slot*8]`.
/// Whole-region promoted callee-saved registers survive branch targets and
/// calls with zero `[regs_reg]` traffic inside the loop and are flushed back
/// once in the shared cold `deopt_flush` block before returning any non-zero
/// deopt/OSR exit status.
struct RegCache {
    slots: [Option<(u16, u32)>; 7],
    next_evict: usize,
    fp_slots: [Option<(u16, u32)>; 8],
    fp_next_evict: usize,
    known_const: [Option<i64>; 256],
    promoted_ints: [(u16, u32); 4],
    promoted_ints_len: usize,
    promoted_floats: [(u16, u32); 8],
    promoted_floats_len: usize,
}

impl RegCache {
    fn new() -> Self {
        Self {
            slots: [None; 7],
            next_evict: 0,
            fp_slots: [None; 8],
            fp_next_evict: 0,
            known_const: [None; 256],
            promoted_ints: [(0, 0); 4],
            promoted_ints_len: 0,
            promoted_floats: [(0, 0); 8],
            promoted_floats_len: 0,
        }
    }

    fn push_promoted_int(&mut self, vbc_reg: u16, hw: u32) {
        self.promoted_ints[self.promoted_ints_len] = (vbc_reg, hw);
        self.promoted_ints_len += 1;
    }

    fn push_promoted_float(&mut self, vbc_reg: u16, hw: u32) {
        self.promoted_floats[self.promoted_floats_len] = (vbc_reg, hw);
        self.promoted_floats_len += 1;
    }

    #[inline]
    fn find_promoted_int(&self, vbc_reg: u16) -> Option<u32> {
        self.promoted_ints[..self.promoted_ints_len]
            .iter()
            .find_map(|&(r, hw)| (r == vbc_reg).then_some(hw))
    }

    #[inline]
    fn find_promoted_float(&self, vbc_reg: u16) -> Option<u32> {
        self.promoted_floats[..self.promoted_floats_len]
            .iter()
            .find_map(|&(r, hw)| (r == vbc_reg).then_some(hw))
    }

    #[inline]
    fn is_promoted_int(&self, vbc_reg: u16) -> bool {
        self.find_promoted_int(vbc_reg).is_some()
    }

    #[inline]
    fn is_promoted_float(&self, vbc_reg: u16) -> bool {
        self.find_promoted_float(vbc_reg).is_some()
    }

    #[inline]
    fn has_promoted_scalars(&self) -> bool {
        self.promoted_ints_len > 0 || self.promoted_floats_len > 0
    }

    #[inline]
    fn store_int(&self, asm: &mut AArch64Assembler, regs_reg: u32, dst: u16, hw: u32) {
        if !self.is_promoted_int(dst) {
            asm.emit_str_x(hw, regs_reg, dst);
        }
    }

    #[inline]
    fn store_float_d(&self, asm: &mut AArch64Assembler, regs_reg: u32, dst: u16, d_hw: u32) {
        if !self.is_promoted_float(dst) {
            asm.emit_str_d(d_hw, regs_reg, dst);
        }
    }

    #[inline]
    fn store_float_x(&self, asm: &mut AArch64Assembler, regs_reg: u32, dst: u16, x_hw: u32) {
        if !self.is_promoted_float(dst) {
            asm.emit_str_x(x_hw, regs_reg, dst);
        }
    }

    fn clear(&mut self) {
        self.slots = [None; 7];
        self.fp_slots = [None; 8];
        self.known_const = [None; 256];
    }

    fn invalidate_int(&mut self, vbc_reg: u16) {
        if let Some(c) = self.known_const.get_mut(usize::from(vbc_reg)) {
            *c = None;
        }
        for s in &mut self.slots {
            if s.is_some_and(|(r, _)| r == vbc_reg) {
                *s = None;
            }
        }
    }

    fn invalidate_float(&mut self, vbc_reg: u16) {
        for s in &mut self.fp_slots {
            if s.is_some_and(|(r, _)| r == vbc_reg) {
                *s = None;
            }
        }
    }

    fn invalidate(&mut self, vbc_reg: u16) {
        self.invalidate_int(vbc_reg);
        self.invalidate_float(vbc_reg);
    }

    fn known_const_val(&self, vbc_reg: u16) -> Option<i64> {
        self.known_const.get(usize::from(vbc_reg)).copied().flatten()
    }

    fn const_u12(&self, vbc_reg: u16) -> Option<u32> {
        let v = self.known_const_val(vbc_reg)?;
        (0..4096).contains(&v).then_some(v as u32)
    }

    fn find_hw(&self, vbc_reg: u16) -> Option<u32> {
        if let Some(hw) = self.find_promoted_int(vbc_reg) {
            return Some(hw);
        }
        self.slots
            .iter()
            .flatten()
            .find_map(|&(r, hw)| (r == vbc_reg).then_some(hw))
    }

    fn find_fp_hw(&self, vbc_reg: u16) -> Option<u32> {
        if let Some(hw) = self.find_promoted_float(vbc_reg) {
            return Some(hw);
        }
        self.fp_slots
            .iter()
            .flatten()
            .find_map(|&(r, hw)| (r == vbc_reg).then_some(hw))
    }

    /// Return a register holding the current integer/bool value of `vbc_reg`
    /// (zero memory loads when promoted, cached, or constant; otherwise loads into `scratch`).
    fn read_int(&self, asm: &mut AArch64Assembler, regs_reg: u32, vbc_reg: u16, scratch: u32) -> u32 {
        if let Some(hw) = self.find_hw(vbc_reg) {
            return hw;
        }
        if let Some(c) = self.known_const_val(vbc_reg) {
            asm.emit_mov_i64(scratch, c);
            return scratch;
        }
        asm.emit_ldr_x(scratch, regs_reg, vbc_reg);
        scratch
    }

    /// Materialize `vbc_reg` directly into `target_hw` (e.g. `X0..X3` for fast-leaf args).
    fn read_int_into(&self, asm: &mut AArch64Assembler, regs_reg: u32, vbc_reg: u16, target_hw: u32) {
        if let Some(hw) = self.find_hw(vbc_reg) {
            if hw != target_hw {
                asm.emit_mov_reg(target_hw, hw);
            }
            return;
        }
        if let Some(c) = self.known_const_val(vbc_reg) {
            asm.emit_mov_i64(target_hw, c);
            return;
        }
        asm.emit_ldr_x(target_hw, regs_reg, vbc_reg);
    }

    /// Read a Float VBC register without mutating cache state (loads into `scratch_d` on miss).
    fn read_float_ro(
        &self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        vbc_reg: u16,
        scratch_d: u32,
    ) -> u32 {
        if let Some(hw) = self.find_fp_hw(vbc_reg) {
            return hw;
        }
        asm.emit_ldr_d(scratch_d, regs_reg, vbc_reg);
        scratch_d
    }

    /// Read a Float VBC register, populating an `FP_CACHE_REGS` slot on miss
    /// (never evicting `avoid_d`). Safe for repeated parameter/loop-invariant reads.
    fn read_float_cached(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        vbc_reg: u16,
        avoid_d: u32,
    ) -> u32 {
        if let Some(hw) = self.find_fp_hw(vbc_reg) {
            return hw;
        }
        self.invalidate_int(vbc_reg);
        let d_hw = self.pick_fp_slot(vbc_reg, avoid_d, 31);
        asm.emit_ldr_d(d_hw, regs_reg, vbc_reg);
        d_hw
    }

    /// Pick a GPR cache register for writing `dst` without clobbering `avoid_a`/`avoid_b`,
    /// binding `dst` to that register and clearing any stale Float cache or constant.
    fn alloc_dst(&mut self, dst: u16, avoid_a: u32, avoid_b: u32) -> u32 {
        self.invalidate_float(dst);
        if let Some(c) = self.known_const.get_mut(usize::from(dst)) {
            *c = None;
        }
        if let Some(hw) = self.find_promoted_int(dst) {
            return hw;
        }
        if let Some(hw) = self.find_hw(dst)
            && hw != avoid_a
            && hw != avoid_b
        {
            return hw;
        }
        for s in &mut self.slots {
            if s.is_some_and(|(r, _)| r == dst) {
                *s = None;
            }
        }
        for i in 0..CACHE_REGS.len() {
            let hw = CACHE_REGS[i];
            if self.slots[i].is_none() && hw != avoid_a && hw != avoid_b {
                self.slots[i] = Some((dst, hw));
                return hw;
            }
        }
        for _ in 0..CACHE_REGS.len() {
            let idx = self.next_evict % CACHE_REGS.len();
            self.next_evict = (idx + 1) % CACHE_REGS.len();
            let hw = CACHE_REGS[idx];
            if hw != avoid_a && hw != avoid_b {
                self.slots[idx] = Some((dst, hw));
                return hw;
            }
        }
        let hw = CACHE_REGS[0];
        self.slots[0] = Some((dst, hw));
        hw
    }

    fn pick_fp_slot(&mut self, dst: u16, avoid_a: u32, avoid_b: u32) -> u32 {
        if let Some(hw) = self.find_promoted_float(dst) {
            return hw;
        }
        if let Some(hw) = self.find_fp_hw(dst)
            && hw != avoid_a
            && hw != avoid_b
        {
            return hw;
        }
        for s in &mut self.fp_slots {
            if s.is_some_and(|(r, _)| r == dst) {
                *s = None;
            }
        }
        for i in 0..FP_CACHE_REGS.len() {
            let hw = FP_CACHE_REGS[i];
            if self.fp_slots[i].is_none() && hw != avoid_a && hw != avoid_b {
                self.fp_slots[i] = Some((dst, hw));
                return hw;
            }
        }
        for _ in 0..FP_CACHE_REGS.len() {
            let idx = self.fp_next_evict & 7;
            self.fp_next_evict = (idx + 1) & 7;
            let hw = FP_CACHE_REGS[idx];
            if hw != avoid_a && hw != avoid_b {
                self.fp_slots[idx] = Some((dst, hw));
                return hw;
            }
        }
        let hw = FP_CACHE_REGS[0];
        self.fp_slots[0] = Some((dst, hw));
        hw
    }

    /// Pick an FP cache register for writing `dst`, invalidating any stale GPR binding.
    fn alloc_float_dst(&mut self, dst: u16, avoid_a: u32, avoid_b: u32) -> u32 {
        self.invalidate_int(dst);
        self.pick_fp_slot(dst, avoid_a, avoid_b)
    }

    fn bind_exact(&mut self, dst: u16, hw: u32, const_val: Option<i64>) {
        self.invalidate(dst);
        if let Some(c) = self.known_const.get_mut(usize::from(dst)) {
            *c = const_val;
        }
        if let Some(idx) = CACHE_REGS.iter().position(|&r| r == hw) {
            self.slots[idx] = Some((dst, hw));
        }
    }
}

/// Look past zero-emission instructions (`Nop`, `DropTyped`) after `CmpI`/`CmpF`
/// at `idx` to see if a forward `JmpIf`/`JmpNot` consumes `dst` directly with no
/// intervening branch target, returning `(branch_instr_idx, aarch64_cond)` to
/// fuse into `B.cond`.
fn find_fused_branch(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    idx: usize,
    dst: u16,
    cmp_cond: u32,
) -> Option<(usize, u32)> {
    let mut j = idx + 1;
    while j < region.instructions.len() {
        if pred_counts[j] > 0 || region.instructions[j].deopt_to_tier0 {
            return None;
        }
        match &region.instructions[j].instr {
            Instruction::Nop => {
                j += 1;
            }
            Instruction::DropTyped { src, .. } if src.0 != dst => {
                j += 1;
            }
            Instruction::JmpNot { cond, .. } if cond.0 == dst => {
                let (_, _, is_backedge) = region.instructions[j].branch_target?;
                return (!is_backedge).then_some((j, cmp_cond ^ 1));
            }
            Instruction::JmpIf { cond, .. } if cond.0 == dst => {
                let (_, _, is_backedge) = region.instructions[j].branch_target?;
                return (!is_backedge).then_some((j, cmp_cond));
            }
            _ => return None,
        }
    }
    None
}

// ---- Branchless diamond if-conversion (uses shared `RegionLiveness` from `backend.rs`) ----

#[derive(Clone, Copy)]
enum ArmIntLeaf {
    Input(u16),
    Const(i64),
}

#[derive(Clone, Copy)]
enum ArmIntUnOp {
    Neg,
    Abs,
    Inc,
    Dec,
    BitNot,
    LogicNot,
    BoolToInt,
}

#[derive(Clone, Copy)]
enum ArmIntBinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Ushr,
}

#[derive(Clone, Copy)]
enum ArmIntDepth1 {
    Unary(ArmIntUnOp, ArmIntLeaf),
    Binary(ArmIntBinOp, ArmIntLeaf, ArmIntLeaf),
}

#[derive(Clone, Copy)]
enum ArmIntExpr {
    Leaf(ArmIntLeaf),
    Depth1(ArmIntDepth1),
    BinaryLeft(ArmIntBinOp, ArmIntDepth1, ArmIntLeaf),
    BinaryRight(ArmIntBinOp, ArmIntLeaf, ArmIntDepth1),
    UnaryDepth1(ArmIntUnOp, ArmIntDepth1),
}

impl ArmIntExpr {
    fn as_leaf(self) -> Option<ArmIntLeaf> {
        match self {
            Self::Leaf(l) => Some(l),
            _ => None,
        }
    }

    fn as_depth1(self) -> Option<ArmIntDepth1> {
        match self {
            Self::Depth1(d1) => Some(d1),
            _ => None,
        }
    }

    fn check_inputs(self, pred: &impl Fn(u16) -> bool) -> bool {
        let chk_leaf = |l: ArmIntLeaf| match l {
            ArmIntLeaf::Input(r) => pred(r),
            ArmIntLeaf::Const(_) => true,
        };
        let chk_d1 = |d1: ArmIntDepth1| match d1 {
            ArmIntDepth1::Unary(_, l) => chk_leaf(l),
            ArmIntDepth1::Binary(_, a, b) => chk_leaf(a) && chk_leaf(b),
        };
        match self {
            Self::Leaf(l) => chk_leaf(l),
            Self::Depth1(d1) => chk_d1(d1),
            Self::BinaryLeft(_, d1, l) => chk_d1(d1) && chk_leaf(l),
            Self::BinaryRight(_, l, d1) => chk_leaf(l) && chk_d1(d1),
            Self::UnaryDepth1(_, d1) => chk_d1(d1),
        }
    }
}

#[derive(Clone, Copy)]
enum ArmFloatLeaf {
    Input(u16),
    Const(i64),
}

#[derive(Clone, Copy)]
enum ArmFloatUnOp {
    Neg,
    Abs,
}

#[derive(Clone, Copy)]
enum ArmFloatBinOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy)]
enum ArmFloatDepth1 {
    Unary(ArmFloatUnOp, ArmFloatLeaf),
    Binary(ArmFloatBinOp, ArmFloatLeaf, ArmFloatLeaf),
}

#[derive(Clone, Copy)]
enum ArmFloatExpr {
    Leaf(ArmFloatLeaf),
    Depth1(ArmFloatDepth1),
    BinaryLeft(ArmFloatBinOp, ArmFloatDepth1, ArmFloatLeaf),
    BinaryRight(ArmFloatBinOp, ArmFloatLeaf, ArmFloatDepth1),
    UnaryDepth1(ArmFloatUnOp, ArmFloatDepth1),
}

impl ArmFloatExpr {
    fn as_leaf(self) -> Option<ArmFloatLeaf> {
        match self {
            Self::Leaf(l) => Some(l),
            _ => None,
        }
    }

    fn as_depth1(self) -> Option<ArmFloatDepth1> {
        match self {
            Self::Depth1(d1) => Some(d1),
            _ => None,
        }
    }

    fn check_inputs(self, pred: &impl Fn(u16) -> bool) -> bool {
        let chk_leaf = |l: ArmFloatLeaf| match l {
            ArmFloatLeaf::Input(r) => pred(r),
            ArmFloatLeaf::Const(_) => true,
        };
        let chk_d1 = |d1: ArmFloatDepth1| match d1 {
            ArmFloatDepth1::Unary(_, l) => chk_leaf(l),
            ArmFloatDepth1::Binary(_, a, b) => chk_leaf(a) && chk_leaf(b),
        };
        match self {
            Self::Leaf(l) => chk_leaf(l),
            Self::Depth1(d1) => chk_d1(d1),
            Self::BinaryLeft(_, d1, l) => chk_d1(d1) && chk_leaf(l),
            Self::BinaryRight(_, l, d1) => chk_leaf(l) && chk_d1(d1),
            Self::UnaryDepth1(_, d1) => chk_d1(d1),
        }
    }
}

#[derive(Clone, Copy)]
enum DiamondCmp {
    Int { a: u16, b: u16 },
    Float { a: u16, b: u16 },
}

#[derive(Clone, Copy)]
enum DiamondValue {
    Int {
        then_expr: ArmIntExpr,
        else_expr: ArmIntExpr,
    },
    Float {
        then_expr: ArmFloatExpr,
        else_expr: ArmFloatExpr,
    },
}

struct DiamondPlan {
    join_idx: usize,
    cmp: DiamondCmp,
    /// Condition under which `then_expr` (the fallthrough arm) is selected.
    true_cond: u32,
    /// Original comparison condition for optional `CSET` when `cond_reg` is live at `join_idx`.
    cmp_cond: u32,
    cond_reg: Option<u16>,
    cond_reg_live_at_join: bool,
    out_reg: u16,
    value: DiamondValue,
    /// Live-at-join `ScalarSlotKind::Unit` destinations written by the arms
    /// (e.g. statement-`if` dummy result copied by an enclosing `while` body).
    live_unit_outs: [u16; 4],
    live_unit_outs_len: usize,
    /// All registers written by either arm (to invalidate dead temps in cache).
    arm_defs: [u16; 16],
    arm_defs_len: usize,
}

#[derive(Clone, Copy)]
enum IntArmSlot {
    Expr(ArmIntExpr),
    Unit,
}

fn eval_int_arm(
    region: &VerifiedScalarRegion,
    range: std::ops::Range<usize>,
    out_reg: u16,
) -> Option<ArmIntExpr> {
    let mut env: [(u16, IntArmSlot); 8] = [(0, IntArmSlot::Unit); 8];
    let mut len = 0usize;
    let lookup = |env: &[(u16, IntArmSlot); 8], len: usize, r: u16| -> Option<ArmIntExpr> {
        for &(k, v) in &env[..len] {
            if k == r {
                return match v {
                    IntArmSlot::Expr(e) => Some(e),
                    IntArmSlot::Unit => None,
                };
            }
        }
        Some(ArmIntExpr::Leaf(ArmIntLeaf::Input(r)))
    };
    let set = |env: &mut [(u16, IntArmSlot); 8], len: &mut usize, r: u16, v: IntArmSlot| -> bool {
        for slot in &mut env[..*len] {
            if slot.0 == r {
                slot.1 = v;
                return true;
            }
        }
        if *len >= 8 {
            return false;
        }
        env[*len] = (r, v);
        *len += 1;
        true
    };

    for idx in range {
        let item = &region.instructions[idx];
        if item.deopt_to_tier0 || item.branch_target.is_some() {
            return None;
        }
        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::LoadUnit { dst } => {
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Unit) {
                    return None;
                }
            }
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                let v = lookup(&env, len, src.0)?;
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(v)) {
                    return None;
                }
            }
            Instruction::LoadI { dst, value } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(*value));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(i64::from(*value)));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadK { dst, .. } => {
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if is_float {
                    return None;
                }
                let bits = item.const_bits?;
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(bits));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadTrue { dst } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(1));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadFalse { dst } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(0));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::Not { dst, src } => {
                let s = lookup(&env, len, src.0)?;
                let e = match s {
                    ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(i64::from(c == 0)))
                    }
                    ArmIntExpr::Leaf(l) => ArmIntExpr::Depth1(ArmIntDepth1::Unary(ArmIntUnOp::LogicNot, l)),
                    ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(ArmIntUnOp::LogicNot, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::CvtBI { dst, src } => {
                let s = lookup(&env, len, src.0)?;
                let e = match s {
                    ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(i64::from(c != 0)))
                    }
                    ArmIntExpr::Leaf(l) => ArmIntExpr::Depth1(ArmIntDepth1::Unary(ArmIntUnOp::BoolToInt, l)),
                    ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(ArmIntUnOp::BoolToInt, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::UnaryI { op, dst, src } => {
                let s = lookup(&env, len, src.0)?;
                let uop = match op {
                    UnaryIntOp::Neg => ArmIntUnOp::Neg,
                    UnaryIntOp::Abs => ArmIntUnOp::Abs,
                    UnaryIntOp::Inc => ArmIntUnOp::Inc,
                    UnaryIntOp::Dec => ArmIntUnOp::Dec,
                };
                let e = match s {
                    ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                        let folded = match op {
                            UnaryIntOp::Neg => c.wrapping_neg(),
                            UnaryIntOp::Abs => c.wrapping_abs(),
                            UnaryIntOp::Inc => c.wrapping_add(1),
                            UnaryIntOp::Dec => c.wrapping_sub(1),
                        };
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(folded))
                    }
                    ArmIntExpr::Leaf(l) => ArmIntExpr::Depth1(ArmIntDepth1::Unary(uop, l)),
                    ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(uop, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::BinaryI { op, dst, a, b } => {
                let bop = match op {
                    BinaryIntOp::Add => ArmIntBinOp::Add,
                    BinaryIntOp::Sub => ArmIntBinOp::Sub,
                    BinaryIntOp::Mul => ArmIntBinOp::Mul,
                    _ => return None,
                };
                let ea = lookup(&env, len, a.0)?;
                let eb = lookup(&env, len, b.0)?;
                let e = match (ea, eb) {
                    (ArmIntExpr::Leaf(ArmIntLeaf::Const(ca)), ArmIntExpr::Leaf(ArmIntLeaf::Const(cb))) => {
                        let folded = match op {
                            BinaryIntOp::Add => ca.wrapping_add(cb),
                            BinaryIntOp::Sub => ca.wrapping_sub(cb),
                            BinaryIntOp::Mul => ca.wrapping_mul(cb),
                            _ => unreachable!(),
                        };
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(folded))
                    }
                    _ => {
                        if let (Some(la), Some(lb)) = (ea.as_leaf(), eb.as_leaf()) {
                            ArmIntExpr::Depth1(ArmIntDepth1::Binary(bop, la, lb))
                        } else if let (Some(d1), Some(lb)) = (ea.as_depth1(), eb.as_leaf()) {
                            ArmIntExpr::BinaryLeft(bop, d1, lb)
                        } else if let (Some(la), Some(d1)) = (ea.as_leaf(), eb.as_depth1()) {
                            ArmIntExpr::BinaryRight(bop, la, d1)
                        } else {
                            return None;
                        }
                    }
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::Bitwise { op, dst, a, b } => {
                if *op == BitwiseOp::Not {
                    let s = lookup(&env, len, a.0)?;
                    let e = match s {
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => ArmIntExpr::Leaf(ArmIntLeaf::Const(!c)),
                        ArmIntExpr::Leaf(l) => ArmIntExpr::Depth1(ArmIntDepth1::Unary(ArmIntUnOp::BitNot, l)),
                        ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(ArmIntUnOp::BitNot, d1),
                        _ => return None,
                    };
                    if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                        return None;
                    }
                } else {
                    let bop = match op {
                        BitwiseOp::And => ArmIntBinOp::And,
                        BitwiseOp::Or => ArmIntBinOp::Or,
                        BitwiseOp::Xor => ArmIntBinOp::Xor,
                        BitwiseOp::Shl => ArmIntBinOp::Shl,
                        BitwiseOp::Shr => ArmIntBinOp::Shr,
                        BitwiseOp::Ushr => ArmIntBinOp::Ushr,
                        BitwiseOp::Not => unreachable!(),
                    };
                    let ea = lookup(&env, len, a.0)?;
                    let eb = lookup(&env, len, b.0)?;
                    let e = if let (Some(la), Some(lb)) = (ea.as_leaf(), eb.as_leaf()) {
                        ArmIntExpr::Depth1(ArmIntDepth1::Binary(bop, la, lb))
                    } else if let (Some(d1), Some(lb)) = (ea.as_depth1(), eb.as_leaf()) {
                        ArmIntExpr::BinaryLeft(bop, d1, lb)
                    } else if let (Some(la), Some(d1)) = (ea.as_leaf(), eb.as_depth1()) {
                        ArmIntExpr::BinaryRight(bop, la, d1)
                    } else {
                        return None;
                    };
                    if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    lookup(&env, len, out_reg)
}

#[derive(Clone, Copy)]
enum FloatArmSlot {
    Expr(ArmFloatExpr),
    Unit,
}

fn eval_float_arm(
    region: &VerifiedScalarRegion,
    range: std::ops::Range<usize>,
    out_reg: u16,
) -> Option<ArmFloatExpr> {
    let mut env: [(u16, FloatArmSlot); 8] = [(0, FloatArmSlot::Unit); 8];
    let mut len = 0usize;
    let lookup = |env: &[(u16, FloatArmSlot); 8], len: usize, r: u16| -> Option<ArmFloatExpr> {
        for &(k, v) in &env[..len] {
            if k == r {
                return match v {
                    FloatArmSlot::Expr(e) => Some(e),
                    FloatArmSlot::Unit => None,
                };
            }
        }
        Some(ArmFloatExpr::Leaf(ArmFloatLeaf::Input(r)))
    };
    let set = |env: &mut [(u16, FloatArmSlot); 8], len: &mut usize, r: u16, v: FloatArmSlot| -> bool {
        for slot in &mut env[..*len] {
            if slot.0 == r {
                slot.1 = v;
                return true;
            }
        }
        if *len >= 8 {
            return false;
        }
        env[*len] = (r, v);
        *len += 1;
        true
    };

    for idx in range {
        let item = &region.instructions[idx];
        if item.deopt_to_tier0 || item.branch_target.is_some() {
            return None;
        }
        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::LoadUnit { dst } => {
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Unit) {
                    return None;
                }
            }
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                let v = lookup(&env, len, src.0)?;
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(v)) {
                    return None;
                }
            }
            Instruction::LoadF { dst, value } => {
                let e = ArmFloatExpr::Leaf(ArmFloatLeaf::Const(value.to_bits() as i64));
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadK { dst, .. } => {
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if !is_float {
                    return None;
                }
                let bits = item.const_bits?;
                let e = ArmFloatExpr::Leaf(ArmFloatLeaf::Const(bits));
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::UnaryF { op, dst, src } => {
                let uop = match op {
                    UnaryFloatOp::Neg => ArmFloatUnOp::Neg,
                    UnaryFloatOp::Abs => ArmFloatUnOp::Abs,
                    _ => return None,
                };
                let s = lookup(&env, len, src.0)?;
                let e = match s {
                    ArmFloatExpr::Leaf(l) => ArmFloatExpr::Depth1(ArmFloatDepth1::Unary(uop, l)),
                    ArmFloatExpr::Depth1(d1) => ArmFloatExpr::UnaryDepth1(uop, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let bop = match op {
                    BinaryFloatOp::Add => ArmFloatBinOp::Add,
                    BinaryFloatOp::Sub => ArmFloatBinOp::Sub,
                    BinaryFloatOp::Mul => ArmFloatBinOp::Mul,
                    _ => return None,
                };
                let ea = lookup(&env, len, a.0)?;
                let eb = lookup(&env, len, b.0)?;
                let e = if let (Some(la), Some(lb)) = (ea.as_leaf(), eb.as_leaf()) {
                    ArmFloatExpr::Depth1(ArmFloatDepth1::Binary(bop, la, lb))
                } else if let (Some(d1), Some(lb)) = (ea.as_depth1(), eb.as_leaf()) {
                    ArmFloatExpr::BinaryLeft(bop, d1, lb)
                } else if let (Some(la), Some(d1)) = (ea.as_leaf(), eb.as_depth1()) {
                    ArmFloatExpr::BinaryRight(bop, la, d1)
                } else {
                    return None;
                };
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    lookup(&env, len, out_reg)
}

/// Match a pure, single-live-output `if-else` or one-armed `if` diamond starting
/// at `idx` (`CmpI`/`CmpF` + fused forward branch, or forward `JmpCmp`) suitable
/// for branchless `CSEL`/`FCSEL` if-conversion.
fn try_match_diamond(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    liveness: &RegionLiveness,
    idx: usize,
    allow_float: bool,
) -> Option<DiamondPlan> {
    let item = &region.instructions[idx];
    if item.deopt_to_tier0 {
        return None;
    }

    let (cmp, cmp_cond, cond_reg, branch_idx, branch_cond) = match &item.instr {
        Instruction::CmpI { op, dst, a, b } => {
            let cc = cmp_to_cond(*op);
            let (bi, bc) = find_fused_branch(region, pred_counts, idx, dst.0, cc)?;
            (DiamondCmp::Int { a: a.0, b: b.0 }, cc, Some(dst.0), bi, bc)
        }
        Instruction::CmpF { op, dst, a, b } => {
            if !allow_float {
                return None;
            }
            let cc = fcmp_to_cond(*op);
            let (bi, bc) = find_fused_branch(region, pred_counts, idx, dst.0, cc)?;
            (DiamondCmp::Float { a: a.0, b: b.0 }, cc, Some(dst.0), bi, bc)
        }
        Instruction::JmpCmp { op, a, b, .. } => {
            let (_, _, is_backedge) = item.branch_target?;
            if is_backedge {
                return None;
            }
            let bc = cmp_to_cond(*op);
            (DiamondCmp::Int { a: a.0, b: b.0 }, bc, None, idx, bc)
        }
        _ => return None,
    };

    let (target, _, is_backedge) = region.instructions[branch_idx].branch_target?;
    if is_backedge || target <= branch_idx + 1 || target >= region.instructions.len() {
        return None;
    }

    // Fallthrough arm runs when the conditional branch is NOT taken.
    let true_cond = branch_cond ^ 1;

    // Shape 1 (2-armed if-else): `target - 1` is an unconditional forward `Jmp join_idx`
    // with `join_idx > target`. Shape 2 (1-armed if): `join_idx == target`, empty else.
    let (then_range, else_range, join_idx) = match &region.instructions[target - 1].instr {
        Instruction::Jmp { .. }
            if !region.instructions[target - 1].deopt_to_tier0
                && pred_counts[target - 1] == 0
                && pred_counts[target] == 1 =>
        {
            let (join, _, jmp_backedge) = region.instructions[target - 1].branch_target?;
            if jmp_backedge || join <= target || join >= region.instructions.len() {
                return None;
            }
            ((branch_idx + 1)..(target - 1), target..join, join)
        }
        _ => ((branch_idx + 1)..target, target..target, target),
    };

    if then_range.len() > 8 || else_range.len() > 8 {
        return None;
    }

    // No internal branch targets or control flow / deopt ops inside either arm.
    for k in then_range.clone() {
        if pred_counts[k] > 0 || region.instructions[k].deopt_to_tier0 {
            return None;
        }
    }
    for k in else_range.clone() {
        if k != target && pred_counts[k] > 0 {
            return None;
        }
        if region.instructions[k].deopt_to_tier0 {
            return None;
        }
    }

    // Collect all registers defined in either arm and check single scalar live-out at `join_idx`.
    let mut arm_defs = [0u16; 16];
    let mut arm_defs_len = 0usize;
    let mut live_unit_outs = [0u16; 4];
    let mut live_unit_outs_len = 0usize;
    let mut live_out: Option<u16> = None;
    let join_kinds = &region.instructions[join_idx].in_slot_kinds;
    for k in then_range.clone().chain(else_range.clone()) {
        let mut too_many = false;
        instr_uses_defs(
            &region.instructions[k],
            region.register_count,
            |_| {},
            |d| {
                if !arm_defs[..arm_defs_len].contains(&d) {
                    if arm_defs_len < arm_defs.len() {
                        arm_defs[arm_defs_len] = d;
                        arm_defs_len += 1;
                    } else {
                        too_many = true;
                    }
                }
                if liveness.is_live_in(join_idx, d) {
                    if join_kinds.get(usize::from(d)).copied() == Some(ScalarSlotKind::Unit) {
                        if !live_unit_outs[..live_unit_outs_len].contains(&d) {
                            if live_unit_outs_len < live_unit_outs.len() {
                                live_unit_outs[live_unit_outs_len] = d;
                                live_unit_outs_len += 1;
                            } else {
                                too_many = true;
                            }
                        }
                    } else {
                        match live_out {
                            None => live_out = Some(d),
                            Some(prev) if prev == d => {}
                            Some(_) => too_many = true,
                        }
                    }
                }
            },
        );
        if too_many {
            return None;
        }
    }

    let out_reg = live_out?;
    let join_kind = region.instructions[join_idx]
        .in_slot_kinds
        .get(usize::from(out_reg))
        .copied()
        .unwrap_or(ScalarSlotKind::Unknown);

    // Both arms are evaluated before the fused comparison. An input
    // defined by that comparison cannot be read from the incoming frame,
    // even when the old condition register has the expected scalar kind.
    let arm_input = |r: u16| {
        if Some(r) == cond_reg {
            return None;
        }
        region.instructions[idx].in_slot_kinds.get(usize::from(r)).copied()
    };
    let value = match join_kind {
        ScalarSlotKind::Int | ScalarSlotKind::Bool => {
            let then_expr = eval_int_arm(region, then_range, out_reg)?;
            let else_expr = eval_int_arm(region, else_range, out_reg)?;
            let valid_in = |r: u16| {
                matches!(
                    arm_input(r),
                    Some(ScalarSlotKind::Int | ScalarSlotKind::Bool)
                )
            };
            if !then_expr.check_inputs(&valid_in) || !else_expr.check_inputs(&valid_in) {
                return None;
            }
            DiamondValue::Int {
                then_expr,
                else_expr,
            }
        }
        ScalarSlotKind::Float if allow_float => {
            let then_expr = eval_float_arm(region, then_range, out_reg)?;
            let else_expr = eval_float_arm(region, else_range, out_reg)?;
            let valid_in = |r: u16| {
                matches!(
                    arm_input(r),
                    Some(ScalarSlotKind::Float)
                )
            };
            if !then_expr.check_inputs(&valid_in) || !else_expr.check_inputs(&valid_in) {
                return None;
            }
            DiamondValue::Float {
                then_expr,
                else_expr,
            }
        }
        _ => return None,
    };

    let cond_reg_live_at_join = cond_reg
        .is_some_and(|cr| cr != out_reg && liveness.is_live_in(join_idx, cr));

    Some(DiamondPlan {
        join_idx,
        cmp,
        true_cond,
        cmp_cond,
        cond_reg,
        cond_reg_live_at_join,
        out_reg,
        value,
        live_unit_outs,
        live_unit_outs_len,
        arm_defs,
        arm_defs_len,
    })
}

fn emit_int_unop(asm: &mut AArch64Assembler, op: ArmIntUnOp, dst: u32, src: u32) {
    match op {
        ArmIntUnOp::Neg => asm.emit_neg_x(dst, src),
        ArmIntUnOp::Abs => {
            asm.emit_cmp_zero(src);
            asm.emit_csneg_x(dst, src, src, COND_GE);
        }
        ArmIntUnOp::Inc => asm.emit_add_imm(dst, src, 1),
        ArmIntUnOp::Dec => asm.emit_sub_imm(dst, src, 1),
        ArmIntUnOp::BitNot => asm.emit_mvn_x(dst, src),
        ArmIntUnOp::LogicNot => {
            asm.emit_cmp_zero(src);
            asm.emit_cset_x(dst, COND_EQ);
        }
        ArmIntUnOp::BoolToInt => {
            asm.emit_cmp_zero(src);
            asm.emit_cset_x(dst, COND_NE);
        }
    }
}

fn emit_int_binop_regs(asm: &mut AArch64Assembler, op: ArmIntBinOp, dst: u32, ra: u32, rb: u32) {
    match op {
        ArmIntBinOp::Add => asm.emit_add_x(dst, ra, rb),
        ArmIntBinOp::Sub => asm.emit_sub_x(dst, ra, rb),
        ArmIntBinOp::Mul => asm.emit_mul_x(dst, ra, rb),
        ArmIntBinOp::And => asm.emit_and_x(dst, ra, rb),
        ArmIntBinOp::Or => asm.emit_orr_x(dst, ra, rb),
        ArmIntBinOp::Xor => asm.emit_eor_x(dst, ra, rb),
        ArmIntBinOp::Shl => asm.emit_lslv_x(dst, ra, rb),
        ArmIntBinOp::Shr => asm.emit_asrv_x(dst, ra, rb),
        ArmIntBinOp::Ushr => asm.emit_lsrv_x(dst, ra, rb),
    }
}

fn eval_int_leaf_hw(
    asm: &mut AArch64Assembler,
    leaf: ArmIntLeaf,
    scratch: u32,
    read_reg: &impl Fn(&mut AArch64Assembler, u16, u32) -> u32,
) -> u32 {
    match leaf {
        ArmIntLeaf::Input(r) => read_reg(asm, r, scratch),
        ArmIntLeaf::Const(c) => {
            asm.emit_mov_i64(scratch, c);
            scratch
        }
    }
}

fn emit_int_depth1(
    asm: &mut AArch64Assembler,
    dst_hw: u32,
    d1: ArmIntDepth1,
    read_reg: &impl Fn(&mut AArch64Assembler, u16, u32) -> u32,
) {
    match d1 {
        ArmIntDepth1::Unary(op, leaf) => {
            let rs = eval_int_leaf_hw(asm, leaf, X11, read_reg);
            emit_int_unop(asm, op, dst_hw, rs);
        }
        ArmIntDepth1::Binary(op, a, b) => match (op, a, b) {
            (ArmIntBinOp::Add, ArmIntLeaf::Input(r), ArmIntLeaf::Const(c))
                if (0..4096).contains(&c) =>
            {
                let ra = read_reg(asm, r, X11);
                asm.emit_add_imm(dst_hw, ra, c as u32);
            }
            (ArmIntBinOp::Add, ArmIntLeaf::Const(c), ArmIntLeaf::Input(r))
                if (0..4096).contains(&c) =>
            {
                let rb = read_reg(asm, r, X11);
                asm.emit_add_imm(dst_hw, rb, c as u32);
            }
            (ArmIntBinOp::Sub, ArmIntLeaf::Input(r), ArmIntLeaf::Const(c))
                if (0..4096).contains(&c) =>
            {
                let ra = read_reg(asm, r, X11);
                asm.emit_sub_imm(dst_hw, ra, c as u32);
            }
            _ => {
                let ra = eval_int_leaf_hw(asm, a, X11, read_reg);
                let rb = eval_int_leaf_hw(asm, b, X12, read_reg);
                emit_int_binop_regs(asm, op, dst_hw, ra, rb);
            }
        },
    }
}

/// Evaluate an integer diamond arm expression into `dst_hw` (`X9` or `X10`) or
/// return an existing stable register when the expression is a bare `Input(r)`.
/// Uses only `X11` and `X12` as expression temporaries.
fn emit_arm_int_expr(
    asm: &mut AArch64Assembler,
    dst_hw: u32,
    expr: ArmIntExpr,
    read_reg: &impl Fn(&mut AArch64Assembler, u16, u32) -> u32,
) -> u32 {
    match expr {
        ArmIntExpr::Leaf(ArmIntLeaf::Input(r)) => read_reg(asm, r, dst_hw),
        ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
            asm.emit_mov_i64(dst_hw, c);
            dst_hw
        }
        ArmIntExpr::Depth1(d1) => {
            emit_int_depth1(asm, dst_hw, d1, read_reg);
            dst_hw
        }
        ArmIntExpr::BinaryLeft(op, inner, b) => {
            emit_int_depth1(asm, dst_hw, inner, read_reg);
            match (op, b) {
                (ArmIntBinOp::Add, ArmIntLeaf::Const(c)) if (0..4096).contains(&c) => {
                    asm.emit_add_imm(dst_hw, dst_hw, c as u32);
                }
                (ArmIntBinOp::Sub, ArmIntLeaf::Const(c)) if (0..4096).contains(&c) => {
                    asm.emit_sub_imm(dst_hw, dst_hw, c as u32);
                }
                _ => {
                    let rb = eval_int_leaf_hw(asm, b, X11, read_reg);
                    emit_int_binop_regs(asm, op, dst_hw, dst_hw, rb);
                }
            }
            dst_hw
        }
        ArmIntExpr::BinaryRight(op, a, inner) => {
            emit_int_depth1(asm, dst_hw, inner, read_reg);
            let ra = eval_int_leaf_hw(asm, a, X11, read_reg);
            emit_int_binop_regs(asm, op, dst_hw, ra, dst_hw);
            dst_hw
        }
        ArmIntExpr::UnaryDepth1(op, inner) => {
            emit_int_depth1(asm, dst_hw, inner, read_reg);
            emit_int_unop(asm, op, dst_hw, dst_hw);
            dst_hw
        }
    }
}

fn emit_float_unop(asm: &mut AArch64Assembler, op: ArmFloatUnOp, dst: u32, src: u32) {
    match op {
        ArmFloatUnOp::Neg => asm.emit_fneg_d(dst, src),
        ArmFloatUnOp::Abs => asm.emit_fabs_d(dst, src),
    }
}

fn emit_float_binop(asm: &mut AArch64Assembler, op: ArmFloatBinOp, dst: u32, da: u32, db: u32) {
    match op {
        ArmFloatBinOp::Add => asm.emit_fadd_d(dst, da, db),
        ArmFloatBinOp::Sub => asm.emit_fsub_d(dst, da, db),
        ArmFloatBinOp::Mul => asm.emit_fmul_d(dst, da, db),
    }
}

fn eval_float_leaf_hw(
    asm: &mut AArch64Assembler,
    leaf: ArmFloatLeaf,
    scratch_d: u32,
    cache: &RegCache,
    regs_reg: u32,
) -> u32 {
    match leaf {
        ArmFloatLeaf::Input(r) => cache.read_float_ro(asm, regs_reg, r, scratch_d),
        ArmFloatLeaf::Const(bits) => {
            asm.emit_mov_i64(X11, bits);
            asm.emit_fmov_dx(scratch_d, X11);
            scratch_d
        }
    }
}

fn emit_float_depth1(
    asm: &mut AArch64Assembler,
    dst_d: u32,
    d1: ArmFloatDepth1,
    cache: &RegCache,
    regs_reg: u32,
) {
    match d1 {
        ArmFloatDepth1::Unary(op, leaf) => {
            let ds = eval_float_leaf_hw(asm, leaf, D0, cache, regs_reg);
            emit_float_unop(asm, op, dst_d, ds);
        }
        ArmFloatDepth1::Binary(op, a, b) => {
            let da = eval_float_leaf_hw(asm, a, D0, cache, regs_reg);
            let db = eval_float_leaf_hw(asm, b, D1, cache, regs_reg);
            emit_float_binop(asm, op, dst_d, da, db);
        }
    }
}

/// Evaluate a Float diamond arm expression into `dst_d` (`D19` or `D20`) or
/// return an existing `FP_CACHE_REGS` register when bare `Input(r)`.
/// Uses only `D0`, `D1`, and `X11` as scratch.
fn emit_arm_float_expr(
    asm: &mut AArch64Assembler,
    dst_d: u32,
    expr: ArmFloatExpr,
    cache: &RegCache,
    regs_reg: u32,
) -> u32 {
    match expr {
        ArmFloatExpr::Leaf(ArmFloatLeaf::Input(r)) => cache.read_float_ro(asm, regs_reg, r, dst_d),
        ArmFloatExpr::Leaf(ArmFloatLeaf::Const(bits)) => {
            asm.emit_mov_i64(X11, bits);
            asm.emit_fmov_dx(dst_d, X11);
            dst_d
        }
        ArmFloatExpr::Depth1(d1) => {
            emit_float_depth1(asm, dst_d, d1, cache, regs_reg);
            dst_d
        }
        ArmFloatExpr::BinaryLeft(op, inner, b) => {
            emit_float_depth1(asm, dst_d, inner, cache, regs_reg);
            let db = eval_float_leaf_hw(asm, b, D0, cache, regs_reg);
            emit_float_binop(asm, op, dst_d, dst_d, db);
            dst_d
        }
        ArmFloatExpr::BinaryRight(op, a, inner) => {
            emit_float_depth1(asm, dst_d, inner, cache, regs_reg);
            let da = eval_float_leaf_hw(asm, a, D0, cache, regs_reg);
            emit_float_binop(asm, op, dst_d, da, dst_d);
            dst_d
        }
        ArmFloatExpr::UnaryDepth1(op, inner) => {
            emit_float_depth1(asm, dst_d, inner, cache, regs_reg);
            emit_float_unop(asm, op, dst_d, dst_d);
            dst_d
        }
    }
}

/// True iff `region` qualifies for the zero-frame, register-only fast leaf ABI
/// `(x0..x3) -> x0` (pure, deopt-free, loop-free, call-free, `<= 4` int/bool
/// params, `<= 14` registers, no float ops, and any `Div`/`Mod` statically
/// proven to have a strength-reducible constant divisor).
fn is_fast_leaf_eligible(region: &VerifiedScalarRegion) -> bool {
    if region.has_calls
        || region.has_backedge
        || region.has_deopt_ops
        || !region.view_params.is_empty()
        || region.returns_unit
        || region.param_count > 4
        || usize::from(region.register_count) > LEAF_REG_MAP.len()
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
            Instruction::Nop | Instruction::DropTyped { .. } | Instruction::Jmp { .. }
            | Instruction::JmpIf { .. } | Instruction::JmpNot { .. } | Instruction::JmpCmp { .. }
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

/// Emit a dual-entry buffer for a pure, deopt-free register-only leaf:
/// - Offset 0 (`entry_ptr`): compact `JitEntryFn` trampoline for direct Tier-0 calls.
/// - `fast_entry_offset`: zero-frame, zero-memory register body `(x0..x3) -> x0`
///   for native callers (no `SP` traffic, no stack arg copy, no status check).
fn emit_aarch64_fast_leaf(region: &VerifiedScalarRegion) -> EmittedAArch64 {
    let mut asm = AArch64Assembler::new();

    // 1. Compact `JitEntryFn` trampoline at offset 0:
    //    save FP/LR and `out_val` (X2), load args from `[X0]` in reverse order
    //    so X0 is read before being overwritten, `BL fast_leaf`, store result to
    //    `*out_val`, return `STATUS_NORMAL_RETURN`.
    asm.emit_stp_pre(X29, X30, SP, -32);
    asm.emit_str_x(X2, SP, 2); // [SP + 16] = out_val ptr
    for k in (0..region.param_count).rev() {
        asm.emit_ldr_x(LEAF_REG_MAP[k], X0, k as u16);
    }
    let bl_pos = asm.pos();
    asm.emit(0); // patched to BL fast_leaf
    asm.emit_ldr_x(X2, SP, 2);
    asm.emit_str_x(X0, X2, 0);
    asm.emit_movz_x(X0, STATUS_NORMAL_RETURN as u16, 0);
    asm.emit_ldp_post(X29, X30, SP, 32);
    asm.emit_ret();

    // 2. Register-allocated fast leaf body (`r0..r13` -> `X0..X8, X13..X17`).
    let fast_word = asm.pos();
    let fast_entry_bytes = asm.byte_pos() as usize;
    asm.words[bl_pos] = 0x9400_0000 | (((fast_word as i32 - bl_pos as i32) as u32) & 0x03FF_FFFF);

    let pred_counts = compute_branch_pred_counts(region);
    let liveness = compute_region_liveness(region);
    let mut known_const: [Option<i64>; 14] = [None; 14];
    let mut fused_branch: Option<(usize, u32)> = None;
    let mut skip_clear_at: Option<usize> = None;
    let mut instr_word_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();

    let mut idx = 0usize;
    while idx < region.instructions.len() {
        let item = &region.instructions[idx];
        if pred_counts[idx] > 0 {
            if skip_clear_at != Some(idx) {
                known_const = [None; 14];
            }
            fused_branch = None;
        }
        skip_clear_at = None;
        instr_word_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if let Some((f_idx, b_cond)) = fused_branch
            && f_idx == idx
        {
            fused_branch = None;
            let (target_idx, _, _) = item.branch_target.expect("fused branch target");
            let b_idx = asm.pos();
            asm.emit(0);
            patches.push(Patch {
                word_index: b_idx,
                target_instr: target_idx,
                kind: PatchKind::BCond(b_cond),
            });
            idx += 1;
            continue;
        }

        // Branchless `CSEL` if-conversion for pure single-output diamonds.
        if let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, false)
            && let DiamondValue::Int { then_expr, else_expr } = diamond.value
            && let DiamondCmp::Int { a, b } = diamond.cmp
        {
            let read_leaf = |_asm: &mut AArch64Assembler, r: u16, _scratch: u32| -> u32 {
                LEAF_REG_MAP[usize::from(r)]
            };
            let then_hw = emit_arm_int_expr(&mut asm, X9, then_expr, &read_leaf);
            let else_hw = emit_arm_int_expr(&mut asm, X10, else_expr, &read_leaf);
            let ra = LEAF_REG_MAP[usize::from(a)];
            if let Some(imm) = known_const[usize::from(b)].filter(|v| (0..4096).contains(v)) {
                asm.emit_cmp_imm(ra, imm as u32);
            } else {
                let rb = LEAF_REG_MAP[usize::from(b)];
                asm.emit_cmp_x(ra, rb);
            }
            let rd = LEAF_REG_MAP[usize::from(diamond.out_reg)];
            asm.emit_csel_x(rd, then_hw, else_hw, diamond.true_cond);
            if diamond.cond_reg_live_at_join
                && let Some(cr) = diamond.cond_reg
            {
                asm.emit_cset_x(LEAF_REG_MAP[usize::from(cr)], diamond.cmp_cond);
            }
            for &d in &diamond.arm_defs[..diamond.arm_defs_len] {
                known_const[usize::from(d)] = None;
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                asm.emit_movz_x(LEAF_REG_MAP[usize::from(u)], 0, 0);
                known_const[usize::from(u)] = Some(0);
            }
            if let Some(cr) = diamond.cond_reg {
                known_const[usize::from(cr)] = None;
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos();
            for k in (idx + 1)..diamond.join_idx {
                instr_word_offsets.push(after_pos);
                pc_map.push(PcMapEntry {
                    vbc_pc: region.instructions[k].pc,
                    native_offset: after_byte,
                });
            }
            if pred_counts[diamond.join_idx] == 1 {
                skip_clear_at = Some(diamond.join_idx);
            }
            idx = diamond.join_idx;
            continue;
        }

        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if dst != src {
                    asm.emit_mov_reg(LEAF_REG_MAP[usize::from(dst.0)], LEAF_REG_MAP[usize::from(src.0)]);
                    known_const[usize::from(dst.0)] = known_const[usize::from(src.0)];
                }
            }
            Instruction::LoadI { dst, value } => {
                asm.emit_mov_i64(LEAF_REG_MAP[usize::from(dst.0)], *value);
                known_const[usize::from(dst.0)] = Some(*value);
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                asm.emit_mov_i64(LEAF_REG_MAP[usize::from(dst.0)], v);
                known_const[usize::from(dst.0)] = Some(v);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified LoadK constant bits");
                asm.emit_mov_i64(LEAF_REG_MAP[usize::from(dst.0)], bits);
                known_const[usize::from(dst.0)] = Some(bits);
            }
            Instruction::LoadTrue { dst } => {
                asm.emit_movz_x(LEAF_REG_MAP[usize::from(dst.0)], 1, 0);
                known_const[usize::from(dst.0)] = Some(1);
            }
            Instruction::LoadFalse { dst } | Instruction::LoadUnit { dst } => {
                asm.emit_movz_x(LEAF_REG_MAP[usize::from(dst.0)], 0, 0);
                known_const[usize::from(dst.0)] = Some(0);
            }
            Instruction::Not { dst, src } => {
                asm.emit_cmp_zero(LEAF_REG_MAP[usize::from(src.0)]);
                asm.emit_cset_x(LEAF_REG_MAP[usize::from(dst.0)], COND_EQ);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::CvtBI { dst, src } => {
                asm.emit_cmp_zero(LEAF_REG_MAP[usize::from(src.0)]);
                asm.emit_cset_x(LEAF_REG_MAP[usize::from(dst.0)], COND_NE);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::BinaryI { op, dst, a, b } => {
                let rd = LEAF_REG_MAP[usize::from(dst.0)];
                let ra = LEAF_REG_MAP[usize::from(a.0)];
                let rb = LEAF_REG_MAP[usize::from(b.0)];
                let ca = known_const[usize::from(a.0)].filter(|v| (0..4096).contains(v));
                let cb = known_const[usize::from(b.0)].filter(|v| (0..4096).contains(v));
                match op {
                    BinaryIntOp::Add => {
                        if let Some(imm) = cb {
                            asm.emit_add_imm(rd, ra, imm as u32);
                        } else if let Some(imm) = ca {
                            asm.emit_add_imm(rd, rb, imm as u32);
                        } else {
                            asm.emit_add_x(rd, ra, rb);
                        }
                    }
                    BinaryIntOp::Sub => {
                        if let Some(imm) = cb {
                            asm.emit_sub_imm(rd, ra, imm as u32);
                        } else {
                            asm.emit_sub_x(rd, ra, rb);
                        }
                    }
                    BinaryIntOp::Mul => asm.emit_mul_x(rd, ra, rb),
                    BinaryIntOp::Div | BinaryIntOp::Mod => {
                        let d = known_const[usize::from(b.0)]
                            .expect("fast leaf verified constant divisor");
                        emit_const_div_mod_x(&mut asm, matches!(op, BinaryIntOp::Mod), rd, ra, d);
                    }
                    _ => unreachable!("fast leaf excluded other BinaryIntOp"),
                }
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::UnaryI { op, dst, src } => {
                let rd = LEAF_REG_MAP[usize::from(dst.0)];
                let rs = LEAF_REG_MAP[usize::from(src.0)];
                match op {
                    UnaryIntOp::Neg => asm.emit_neg_x(rd, rs),
                    UnaryIntOp::Abs => {
                        asm.emit_cmp_zero(rs);
                        asm.emit_csneg_x(rd, rs, rs, COND_GE);
                    }
                    UnaryIntOp::Inc => asm.emit_add_imm(rd, rs, 1),
                    UnaryIntOp::Dec => asm.emit_sub_imm(rd, rs, 1),
                }
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::Bitwise { op, dst, a, b } => {
                let rd = LEAF_REG_MAP[usize::from(dst.0)];
                let ra = LEAF_REG_MAP[usize::from(a.0)];
                let rb = LEAF_REG_MAP[usize::from(b.0)];
                match op {
                    BitwiseOp::Not => asm.emit_mvn_x(rd, ra),
                    BitwiseOp::And => asm.emit_and_x(rd, ra, rb),
                    BitwiseOp::Or => asm.emit_orr_x(rd, ra, rb),
                    BitwiseOp::Xor => asm.emit_eor_x(rd, ra, rb),
                    BitwiseOp::Shl => asm.emit_lslv_x(rd, ra, rb),
                    BitwiseOp::Shr => asm.emit_asrv_x(rd, ra, rb),
                    BitwiseOp::Ushr => asm.emit_lsrv_x(rd, ra, rb),
                }
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::CmpI { op, dst, a, b } => {
                let rd = LEAF_REG_MAP[usize::from(dst.0)];
                let ra = LEAF_REG_MAP[usize::from(a.0)];
                let rb = LEAF_REG_MAP[usize::from(b.0)];
                let cond = cmp_to_cond(*op);
                if let Some(imm) = known_const[usize::from(b.0)].filter(|v| (0..4096).contains(v)) {
                    asm.emit_cmp_imm(ra, imm as u32);
                } else {
                    asm.emit_cmp_x(ra, rb);
                }
                fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, cond);
                // CSET does not alter NZCV flags, preserving exact `dst`
                // if anything reads `dst` after the branch.
                asm.emit_cset_x(rd, cond);
                known_const[usize::from(dst.0)] = None;
            }
            Instruction::Jmp { .. } => {
                let (target_idx, _, _) = item.branch_target.expect("verified Jmp");
                let b_idx = asm.pos();
                asm.emit(0);
                patches.push(Patch {
                    word_index: b_idx,
                    target_instr: target_idx,
                    kind: PatchKind::B,
                });
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                let (target_idx, _, _) = item.branch_target.expect("verified cond branch");
                let rc = LEAF_REG_MAP[usize::from(cond.0)];
                let take_on_nonzero = matches!(item.instr, Instruction::JmpIf { .. });
                let b_idx = asm.pos();
                asm.emit(0);
                patches.push(Patch {
                    word_index: b_idx,
                    target_instr: target_idx,
                    kind: if take_on_nonzero {
                        PatchKind::Cbnz(rc)
                    } else {
                        PatchKind::Cbz(rc)
                    },
                });
            }
            Instruction::JmpCmp { op, a, b, .. } => {
                let (target_idx, _, _) = item.branch_target.expect("verified JmpCmp");
                let ra = LEAF_REG_MAP[usize::from(a.0)];
                let rb = LEAF_REG_MAP[usize::from(b.0)];
                if let Some(imm) = known_const[usize::from(b.0)].filter(|v| (0..4096).contains(v)) {
                    asm.emit_cmp_imm(ra, imm as u32);
                } else {
                    asm.emit_cmp_x(ra, rb);
                }
                let b_idx = asm.pos();
                asm.emit(0);
                patches.push(Patch {
                    word_index: b_idx,
                    target_instr: target_idx,
                    kind: PatchKind::BCond(cmp_to_cond(*op)),
                });
            }
            Instruction::Ret { value } => {
                let rv = LEAF_REG_MAP[usize::from(value.0)];
                if rv != X0 {
                    asm.emit_mov_reg(X0, rv);
                }
                asm.emit_ret();
            }
            _ => unreachable!("fast leaf excluded other opcodes"),
        }
        idx += 1;
    }

    // Fall-off-end safety return.
    asm.emit_movz_x(X0, 0, 0);
    asm.emit_ret();

    for patch in patches.iter() {
        let target_word = instr_word_offsets[patch.target_instr];
        asm.patch_branch(patch.word_index, target_word, &patch.kind);
    }

    let mut code = List::with_capacity(asm.words.len() * 4);
    for &w in asm.words.iter() {
        code.extend_from_slice(&w.to_le_bytes());
    }
    EmittedAArch64 {
        code,
        pc_map,
        deopt_pcs: List::new(),
        fast_entry_offset: Some(fast_entry_bytes),
    }
}

/// Emit AArch64 native machine code and exact VBC-to-native PC map for `region`.
pub fn emit_aarch64(region: &VerifiedScalarRegion) -> EmittedAArch64 {
    emit_region(region, false)
}

// ADD without S preserves NZCV for fused conditional branches.
fn retire(asm: &mut AArch64Assembler, mut steps: usize) {
    while steps != 0 {
        let part = steps.min(4095);
        asm.emit_add_imm(X6, X6, part as u32);
        steps -= part;
    }
}

#[cfg_attr(not(target_arch = "aarch64"), allow(dead_code))]
pub(super) fn emit_region(region: &VerifiedScalarRegion, metered: bool) -> EmittedAArch64 {
    // X5 and X6 are caller-saved. A metered child uses a fresh VM frame.
    assert!(!metered || !region.has_calls);
    if !metered && is_fast_leaf_eligible(region) {
        return emit_aarch64_fast_leaf(region);
    }

    let mut asm = AArch64Assembler::new();

    // Pure loopless viewless leaf functions (!has_calls && !has_backedge && !has_views
    // && !has_math_calls) need zero stack frame and zero callee-saved spills.
    let has_views = !region.view_params.is_empty();
    let has_math_calls = has_math_helper_calls(region);
    let is_leaf = !region.has_calls && !region.has_backedge && !has_views && !has_math_calls;
    let track_fuel = region.has_backedge;
    let save_x23_x24 = track_fuel || has_views;
    let regs_reg = if is_leaf { X0 } else { X19 };
    let out_reg = if is_leaf { X2 } else { X21 };
    let deopt_reg = if is_leaf { X3 } else { X22 };

    let pred_counts = compute_branch_pred_counts(region);
    let liveness = (!metered).then(|| compute_region_liveness(region));
    let mut cache = RegCache::new();
    let mut pinned = PinnedViews::new();
    let loop_plan = if !is_leaf && region.has_backedge {
        compute_loop_reg_plan(
            region,
            liveness.as_ref(),
            LOOP_CALLEE_GPRS.len(),
            LOOP_CALLEE_FPS.len(),
        )
    } else {
        Default::default()
    };
    let mut gpr_used = 0usize;
    for &alloc in loop_plan.gprs.iter() {
        let hw = LOOP_CALLEE_GPRS[gpr_used];
        gpr_used += 1;
        match alloc {
            LoopGprAlloc::PromotedInt(r) => cache.push_promoted_int(r, hw),
            LoopGprAlloc::ViewData(v) => pinned.push_data(v, hw),
            LoopGprAlloc::ViewLen(v) => pinned.push_len(v, hw),
        }
    }
    for (i, &r) in loop_plan.promoted_floats.iter().enumerate() {
        cache.push_promoted_float(r, LOOP_CALLEE_FPS[i]);
    }

    let save_x25_x26 = gpr_used >= 1;
    let save_x27_x28 = gpr_used >= 3;
    let fp_pairs = cache.promoted_floats_len.div_ceil(2);
    let mut frame_off: i32 = 48;
    let x23_off = if save_x23_x24 {
        let o = frame_off;
        frame_off += 16;
        o
    } else {
        0
    };
    let x25_off = if save_x25_x26 {
        let o = frame_off;
        frame_off += 16;
        o
    } else {
        0
    };
    let x27_off = if save_x27_x28 {
        let o = frame_off;
        frame_off += 16;
        o
    } else {
        0
    };
    let fp_base_off = frame_off;
    frame_off += (fp_pairs as i32) * 16;
    let frame_size: i32 = frame_off;

    if !is_leaf {
        asm.emit_stp_pre(X29, X30, SP, -frame_size);
        asm.emit_stp_off(X19, X20, SP, 16);
        asm.emit_stp_off(X21, X22, SP, 32);
        if save_x23_x24 {
            asm.emit_stp_off(X23, X24, SP, x23_off);
        }
        if save_x25_x26 {
            asm.emit_stp_off(X25, X26, SP, x25_off);
        }
        if save_x27_x28 {
            asm.emit_stp_off(X27, X28, SP, x27_off);
        }
        for p in 0..fp_pairs {
            let d0 = LOOP_CALLEE_FPS[p * 2];
            let d1 = LOOP_CALLEE_FPS[p * 2 + 1];
            asm.emit_stp_d_off(d0, d1, SP, fp_base_off + (p as i32) * 16);
        }
        asm.emit_mov_reg(X19, X0); // regs
        asm.emit_mov_reg(X20, X1); // fuel ptr
        asm.emit_mov_reg(X21, X2); // out_val ptr
        asm.emit_mov_reg(X22, X3); // deopt_pc ptr
        if track_fuel {
            asm.emit_ldr_x(X23, X20, 0); // x23 = *fuel (callee-saved!)
        }
        if has_views {
            asm.emit_mov_reg(X24, X4); // x24 = views: *const JitArrayView (callee-saved!)
        }
        // Populate loop-pinned view fields and promoted callee-saved registers once.
        for &(view_idx, hw) in &pinned.data_regs[..pinned.data_len] {
            asm.emit_ldr_x(hw, X24, u16::from(view_idx) * 2);
        }
        for &(view_idx, hw) in &pinned.len_regs[..pinned.len_len] {
            asm.emit_ldr_x(hw, X24, u16::from(view_idx) * 2 + 1);
        }
        for &(vbc_reg, hw) in &cache.promoted_ints[..cache.promoted_ints_len] {
            asm.emit_ldr_x(hw, X19, vbc_reg);
        }
        for &(vbc_reg, dhw) in &cache.promoted_floats[..cache.promoted_floats_len] {
            asm.emit_ldr_d(dhw, X19, vbc_reg);
        }
    }

    let mut fused_branch: Option<(usize, u32)> = None;
    let mut skip_clear_at: Option<usize> = None;
    let mut instr_word_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut epilogue_patches: List<EpiloguePatch> = List::new();
    let mut deopt_epilogue_patches: List<EpiloguePatch> = List::new();
    let mut deopt_stubs: List<DeoptStub> = List::new();
    let mut segment = 0;
    let mut unpaid_prefix = List::new();
    if metered {
        asm.emit_movz_x(X6, 0, 0);
    }

    let mut idx = 0usize;
    while idx < region.instructions.len() {
        let item = &region.instructions[idx];
        if pred_counts[idx] > 0 {
            // Only the fallthrough path owes these steps. Branches jump
            // directly to the label recorded below, after this addition.
            if metered {
                retire(&mut asm, idx - segment);
                segment = idx;
            }
            if skip_clear_at != Some(idx) {
                cache.clear();
            }
            fused_branch = None;
        }
        skip_clear_at = None;
        instr_word_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if metered {
            // A guard leaves the failing instruction to Tier 0. An actual
            // branch (including an exhausted backedge) retires the branch.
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
            let b_idx = asm.pos();
            asm.emit(0);
            deopt_stubs.push(DeoptStub {
                branch_word_index: b_idx,
                branch_kind: PatchKind::B,
                status: STATUS_DEOPT_TO_TIER0,
                vbc_pc: item.pc,
            });
            if metered {
                segment = idx + 1;
            }
            cache.clear();
            idx += 1;
            continue;
        }

        if let Some((f_idx, b_cond)) = fused_branch
            && f_idx == idx
        {
            fused_branch = None;
            let (target_idx, _, _) = item.branch_target.expect("fused branch target");
            let b_idx = asm.pos();
            asm.emit(0);
            patches.push(Patch {
                word_index: b_idx,
                target_instr: target_idx,
                kind: PatchKind::BCond(b_cond),
            });
            idx += 1;
            continue;
        }

        // Branchless `CSEL`/`FCSEL` if-conversion for pure single-output diamonds
        // (gated on `!metered` to preserve exact per-arm metered step counts).
        if let Some(ref liv) = liveness
            && let Some(diamond) = try_match_diamond(region, &pred_counts, liv, idx, true)
        {
            let rd_out = match diamond.value {
                DiamondValue::Int {
                    then_expr,
                    else_expr,
                } => {
                    let read_cached =
                        |a: &mut AArch64Assembler, r: u16, scratch: u32| -> u32 {
                            cache.read_int(a, regs_reg, r, scratch)
                        };
                    let then_hw = emit_arm_int_expr(&mut asm, X9, then_expr, &read_cached);
                    let else_hw = emit_arm_int_expr(&mut asm, X10, else_expr, &read_cached);
                    match diamond.cmp {
                        DiamondCmp::Int { a, b } => {
                            let ra = cache.read_int(&mut asm, regs_reg, a, X11);
                            if let Some(imm) = cache.const_u12(b) {
                                asm.emit_cmp_imm(ra, imm);
                            } else {
                                let rb = cache.read_int(&mut asm, regs_reg, b, X12);
                                asm.emit_cmp_x(ra, rb);
                            }
                        }
                        DiamondCmp::Float { a, b } => {
                            let da = cache.read_float_ro(&mut asm, regs_reg, a, D0);
                            let db = cache.read_float_ro(&mut asm, regs_reg, b, D1);
                            asm.emit_fcmp_d(da, db);
                        }
                    }
                    let cur_out = cache.find_hw(diamond.out_reg);
                    let avoid_a = if cur_out == Some(then_hw) { 31 } else { then_hw };
                    let avoid_b = if cur_out == Some(else_hw) { 31 } else { else_hw };
                    let rd = cache.alloc_dst(diamond.out_reg, avoid_a, avoid_b);
                    asm.emit_csel_x(rd, then_hw, else_hw, diamond.true_cond);
                    cache.store_int(&mut asm, regs_reg, diamond.out_reg, rd);
                    Some(rd)
                }
                DiamondValue::Float {
                    then_expr,
                    else_expr,
                } => {
                    let then_d =
                        emit_arm_float_expr(&mut asm, D19, then_expr, &cache, regs_reg);
                    let else_d =
                        emit_arm_float_expr(&mut asm, D20, else_expr, &cache, regs_reg);
                    match diamond.cmp {
                        DiamondCmp::Int { a, b } => {
                            let ra = cache.read_int(&mut asm, regs_reg, a, X11);
                            if let Some(imm) = cache.const_u12(b) {
                                asm.emit_cmp_imm(ra, imm);
                            } else {
                                let rb = cache.read_int(&mut asm, regs_reg, b, X12);
                                asm.emit_cmp_x(ra, rb);
                            }
                        }
                        DiamondCmp::Float { a, b } => {
                            let da = cache.read_float_ro(&mut asm, regs_reg, a, D0);
                            let db = cache.read_float_ro(&mut asm, regs_reg, b, D1);
                            asm.emit_fcmp_d(da, db);
                        }
                    }
                    let cur_out = cache.find_fp_hw(diamond.out_reg);
                    let avoid_a = if cur_out == Some(then_d) { 31 } else { then_d };
                    let avoid_b = if cur_out == Some(else_d) { 31 } else { else_d };
                    let dd = cache.alloc_float_dst(diamond.out_reg, avoid_a, avoid_b);
                    asm.emit_fcsel_d(dd, then_d, else_d, diamond.true_cond);
                    cache.store_float_d(&mut asm, regs_reg, diamond.out_reg, dd);
                    None
                }
            };
            for &d in &diamond.arm_defs[..diamond.arm_defs_len] {
                if d != diamond.out_reg {
                    cache.invalidate(d);
                }
            }
            if diamond.cond_reg_live_at_join
                && let Some(cr) = diamond.cond_reg
            {
                let rcond = cache.alloc_dst(cr, rd_out.unwrap_or(31), 31);
                asm.emit_cset_x(rcond, diamond.cmp_cond);
                cache.store_int(&mut asm, regs_reg, cr, rcond);
            } else if let Some(cr) = diamond.cond_reg
                && cr != diamond.out_reg
            {
                cache.invalidate(cr);
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                cache.invalidate(u);
                asm.emit_movz_x(X10, 0, 0);
                asm.emit_str_x(X10, regs_reg, u);
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos();
            for k in (idx + 1)..diamond.join_idx {
                instr_word_offsets.push(after_pos);
                pc_map.push(PcMapEntry {
                    vbc_pc: region.instructions[k].pc,
                    native_offset: after_byte,
                });
            }
            if pred_counts[diamond.join_idx] == 1 {
                skip_clear_at = Some(diamond.join_idx);
            }
            idx = diamond.join_idx;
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
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        let cval = cache.known_const_val(src.0);
                        let rd = cache.alloc_dst(dst.0, rs, 31);
                        if rd != rs {
                            asm.emit_mov_reg(rd, rs);
                        }
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                            *c = cval;
                        }
                    } else if kind == ScalarSlotKind::Float {
                        let ds = cache.read_float_cached(&mut asm, regs_reg, src.0, 31);
                        let dd = cache.alloc_float_dst(dst.0, ds, 31);
                        if dd != ds {
                            asm.emit_fmov_d(dd, ds);
                        }
                        cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
                    } else {
                        cache.invalidate(dst.0);
                        asm.emit_ldr_x(X10, regs_reg, src.0);
                        asm.emit_str_x(X10, regs_reg, dst.0);
                    }
                }
            }
            Instruction::LoadI { dst, value } => {
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_mov_i64(rd, *value);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(*value);
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_mov_i64(rd, v);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(v);
                }
            }
            Instruction::LoadF { dst, value } => {
                let dd = cache.alloc_float_dst(dst.0, 31, 31);
                asm.emit_mov_i64(X10, value.to_bits() as i64);
                asm.emit_fmov_dx(dd, X10);
                cache.store_float_x(&mut asm, regs_reg, dst.0, X10);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified LoadK constant bits");
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if is_float {
                    let dd = cache.alloc_float_dst(dst.0, 31, 31);
                    asm.emit_mov_i64(X10, bits);
                    asm.emit_fmov_dx(dd, X10);
                    cache.store_float_x(&mut asm, regs_reg, dst.0, X10);
                } else {
                    let rd = cache.alloc_dst(dst.0, 31, 31);
                    asm.emit_mov_i64(rd, bits);
                    cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                        *c = Some(bits);
                    }
                }
            }
            Instruction::LoadUnit { dst } => {
                cache.invalidate(dst.0);
                asm.emit_movz_x(X10, 0, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::Not { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(dst.0, rs, 31);
                asm.emit_cmp_zero(rs);
                asm.emit_cset_x(rd, COND_EQ);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
            }
            Instruction::CvtIF { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let dd = cache.alloc_float_dst(dst.0, 31, 31);
                asm.emit_scvtf_dx(dd, rs);
                cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
            }
            Instruction::CvtBI { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(dst.0, rs, 31);
                asm.emit_cmp_zero(rs);
                asm.emit_cset_x(rd, COND_NE);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
            }
            Instruction::CvtFI { mode, dst, src } => {
                let ds = cache.read_float_cached(&mut asm, regs_reg, src.0, 31);
                let rd = cache.alloc_dst(dst.0, 31, 31);
                match mode {
                    FloatToIntMode::Trunc => asm.emit_fcvtzs_xd(rd, ds),
                    FloatToIntMode::Floor => asm.emit_fcvtms_xd(rd, ds),
                    FloatToIntMode::Ceil => asm.emit_fcvtps_xd(rd, ds),
                    FloatToIntMode::Round => asm.emit_fcvtas_xd(rd, ds),
                }
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
            }
            Instruction::CvtToF { dst, src } => {
                let sk = item.in_slot_kinds[usize::from(src.0)];
                match sk {
                    ScalarSlotKind::Int => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        let dd = cache.alloc_float_dst(dst.0, 31, 31);
                        asm.emit_scvtf_dx(dd, rs);
                        cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        asm.emit_cmp_zero(rs);
                        asm.emit_cset_x(X11, COND_NE);
                        let dd = cache.alloc_float_dst(dst.0, 31, 31);
                        asm.emit_scvtf_dx(dd, X11);
                        cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
                    }
                    ScalarSlotKind::Float => {
                        if dst != src {
                            let ds = cache.read_float_cached(&mut asm, regs_reg, src.0, 31);
                            let dd = cache.alloc_float_dst(dst.0, ds, 31);
                            if dd != ds {
                                asm.emit_fmov_d(dd, ds);
                            }
                            cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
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
                            let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                            let cval = cache.known_const_val(src.0);
                            let rd = cache.alloc_dst(dst.0, rs, 31);
                            if rd != rs {
                                asm.emit_mov_reg(rd, rs);
                            }
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                            if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                                *c = cval;
                            }
                        }
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        let rd = cache.alloc_dst(dst.0, rs, 31);
                        asm.emit_cmp_zero(rs);
                        asm.emit_cset_x(rd, COND_NE);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                    ScalarSlotKind::Float => {
                        let ds = cache.read_float_cached(&mut asm, regs_reg, src.0, 31);
                        let rd = cache.alloc_dst(dst.0, 31, 31);
                        asm.emit_fcvtzs_xd(rd, ds);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                    _ => unreachable!("verified CvtToI requires Int/Bool/Float"),
                }
            }
            Instruction::LoadTrue { dst } => {
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_movz_x(rd, 1, 0);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(1);
                }
            }
            Instruction::LoadFalse { dst } => {
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_movz_x(rd, 0, 0);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(0);
                }
            }
            Instruction::BinaryI { op, dst, a, b } => {
                match op {
                    BinaryIntOp::Add => {
                        if let Some(imm) = cache.const_u12(b.0) {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(dst.0, ra, 31);
                            asm.emit_add_imm(rd, ra, imm);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        } else if let Some(imm) = cache.const_u12(a.0) {
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let rd = cache.alloc_dst(dst.0, rb, 31);
                            asm.emit_add_imm(rd, rb, imm);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        } else {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let rd = cache.alloc_dst(dst.0, ra, rb);
                            asm.emit_add_x(rd, ra, rb);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        }
                    }
                    BinaryIntOp::Sub => {
                        if let Some(imm) = cache.const_u12(b.0) {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(dst.0, ra, 31);
                            asm.emit_sub_imm(rd, ra, imm);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        } else {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let rd = cache.alloc_dst(dst.0, ra, rb);
                            asm.emit_sub_x(rd, ra, rb);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        }
                    }
                    BinaryIntOp::Mul => {
                        let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                        let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                        let rd = cache.alloc_dst(dst.0, ra, rb);
                        asm.emit_mul_x(rd, ra, rb);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                    BinaryIntOp::Div => {
                        if let Some(d) = cache
                            .known_const_val(b.0)
                            .filter(|&d| can_strength_reduce_div_const(d))
                        {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(dst.0, ra, 31);
                            emit_const_div_mod_x(&mut asm, false, rd, ra, d);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        } else {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let cbz_idx = asm.pos();
                            asm.emit(0); // patched to deopt stub if divisor == 0
                            deopt_stubs.push(DeoptStub {
                                branch_word_index: cbz_idx,
                                branch_kind: PatchKind::Cbz(rb),
                                status: STATUS_DIVISION_BY_ZERO,
                                vbc_pc: item.pc,
                            });
                            let rd = cache.alloc_dst(dst.0, ra, rb);
                            asm.emit_sdiv_x(rd, ra, rb);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        }
                    }
                    BinaryIntOp::Mod => {
                        if let Some(d) = cache
                            .known_const_val(b.0)
                            .filter(|&d| can_strength_reduce_div_const(d))
                        {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(dst.0, ra, 31);
                            emit_const_div_mod_x(&mut asm, true, rd, ra, d);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        } else {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let cbz_idx = asm.pos();
                            asm.emit(0); // patched to deopt stub if divisor == 0
                            deopt_stubs.push(DeoptStub {
                                branch_word_index: cbz_idx,
                                branch_kind: PatchKind::Cbz(rb),
                                status: STATUS_DIVISION_BY_ZERO,
                                vbc_pc: item.pc,
                            });
                            let rd = cache.alloc_dst(dst.0, ra, rb);
                            asm.emit_sdiv_x(X12, ra, rb);
                            asm.emit_msub_x(rd, X12, rb, ra);
                            cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        }
                    }
                    _ => unreachable!("verified scalar region rejected other BinaryIntOp"),
                }
            }
            Instruction::UnaryI { op, dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(dst.0, rs, 31);
                match op {
                    UnaryIntOp::Neg => asm.emit_neg_x(rd, rs),
                    UnaryIntOp::Abs => {
                        asm.emit_cmp_zero(rs);
                        asm.emit_csneg_x(rd, rs, rs, COND_GE);
                    }
                    UnaryIntOp::Inc => asm.emit_add_imm(rd, rs, 1),
                    UnaryIntOp::Dec => asm.emit_sub_imm(rd, rs, 1),
                }
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                match op {
                    BitwiseOp::Not => {
                        let rd = cache.alloc_dst(dst.0, ra, 31);
                        asm.emit_mvn_x(rd, ra);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                    other => {
                        let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                        let rd = cache.alloc_dst(dst.0, ra, rb);
                        match other {
                            BitwiseOp::And => asm.emit_and_x(rd, ra, rb),
                            BitwiseOp::Or => asm.emit_orr_x(rd, ra, rb),
                            BitwiseOp::Xor => asm.emit_eor_x(rd, ra, rb),
                            BitwiseOp::Shl => asm.emit_lslv_x(rd, ra, rb),
                            BitwiseOp::Shr => asm.emit_asrv_x(rd, ra, rb),
                            BitwiseOp::Ushr => asm.emit_lsrv_x(rd, ra, rb),
                            BitwiseOp::Not => unreachable!(),
                        }
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                }
            }
            Instruction::CmpI { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                let cond = cmp_to_cond(*op);
                if let Some(imm) = cache.const_u12(b.0) {
                    asm.emit_cmp_imm(ra, imm);
                } else {
                    let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                    asm.emit_cmp_x(ra, rb);
                }
                let rd = cache.alloc_dst(dst.0, 31, 31);
                // CSET and STR do not alter NZCV flags, so a subsequent fused
                // `JmpIf`/`JmpNot` branches directly on `B.cond` with zero stall.
                asm.emit_cset_x(rd, cond);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
                fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, cond);
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let da = cache.read_float_cached(&mut asm, regs_reg, a.0, 31);
                let db = cache.read_float_cached(&mut asm, regs_reg, b.0, da);
                let cur_out = cache.find_fp_hw(dst.0);
                let avoid_a = if cur_out == Some(da) { 31 } else { da };
                let avoid_b = if cur_out == Some(db) { 31 } else { db };
                let dd = cache.alloc_float_dst(dst.0, avoid_a, avoid_b);
                match op {
                    BinaryFloatOp::Add => asm.emit_fadd_d(dd, da, db),
                    BinaryFloatOp::Sub => asm.emit_fsub_d(dd, da, db),
                    BinaryFloatOp::Mul => asm.emit_fmul_d(dd, da, db),
                    BinaryFloatOp::Div => asm.emit_fdiv_d(dd, da, db),
                    _ => unreachable!("verified scalar region rejected BinaryFloatOp"),
                }
                cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
            }
            Instruction::UnaryF { op, dst, src } => {
                let ds = cache.read_float_cached(&mut asm, regs_reg, src.0, 31);
                let cur_out = cache.find_fp_hw(dst.0);
                let avoid = if cur_out == Some(ds) { 31 } else { ds };
                let dd = cache.alloc_float_dst(dst.0, avoid, 31);
                match op {
                    UnaryFloatOp::Neg => asm.emit_fneg_d(dd, ds),
                    UnaryFloatOp::Abs => asm.emit_fabs_d(dd, ds),
                    UnaryFloatOp::Sqrt => asm.emit_fsqrt_d(dd, ds),
                    _ => unreachable!("verified scalar region rejected UnaryFloatOp"),
                }
                cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (op, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                    .expect("verified MathExtended unary f64");
                match op {
                    MathSubOpcode::AbsF64 | MathSubOpcode::SqrtF64 => {
                        let ds = cache.read_float_cached(&mut asm, regs_reg, src.0, 31);
                        let cur_out = cache.find_fp_hw(dst.0);
                        let avoid = if cur_out == Some(ds) { 31 } else { ds };
                        let dd = cache.alloc_float_dst(dst.0, avoid, 31);
                        match op {
                            MathSubOpcode::AbsF64 => asm.emit_fabs_d(dd, ds),
                            MathSubOpcode::SqrtF64 => asm.emit_fsqrt_d(dd, ds),
                            _ => unreachable!(),
                        }
                        cache.store_float_d(&mut asm, regs_reg, dst.0, dd);
                    }
                    MathSubOpcode::ExpF64 | MathSubOpcode::LogF64 => {
                        if let Some(ds) = cache.find_fp_hw(src.0) {
                            if ds != D0 {
                                asm.emit_fmov_d(D0, ds);
                            }
                        } else {
                            asm.emit_ldr_d(D0, regs_reg, src.0);
                        }
                        if metered {
                            asm.emit_stp_pre(X5, X6, SP, -16);
                        }
                        let helper_ptr = match op {
                            MathSubOpcode::ExpF64 => jit_math_exp_f64 as *const () as usize as i64,
                            MathSubOpcode::LogF64 => jit_math_ln_f64 as *const () as usize as i64,
                            _ => unreachable!(),
                        };
                        asm.emit_mov_i64(X12, helper_ptr);
                        asm.emit_blr(X12);
                        if metered {
                            asm.emit_ldp_post(X5, X6, SP, 16);
                        }
                        cache.clear();
                        if let Some(dfw) = cache.find_promoted_float(dst.0) {
                            asm.emit_fmov_d(dfw, D0);
                        } else {
                            asm.emit_str_d(D0, regs_reg, dst.0);
                            let dd = cache.alloc_float_dst(dst.0, 31, 31);
                            asm.emit_fmov_d(dd, D0);
                        }
                    }
                    _ => unreachable!("verified MathExtended unary f64"),
                }
            }
            Instruction::CmpF { op, dst, a, b } => {
                let da = cache.read_float_cached(&mut asm, regs_reg, a.0, 31);
                let db = cache.read_float_cached(&mut asm, regs_reg, b.0, da);
                asm.emit_fcmp_d(da, db);
                let rd = cache.alloc_dst(dst.0, 31, 31);
                let cond = fcmp_to_cond(*op);
                asm.emit_cset_x(rd, cond);
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
                fused_branch = find_fused_branch(region, &pred_counts, idx, dst.0, cond);
            }
            Instruction::Len { dst, arr, .. } => {
                let ScalarSlotKind::ArrayView { view_idx, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified Len requires ArrayView");
                };
                let rd = cache.alloc_dst(dst.0, 31, 31);
                if let Some(len_hw) = pinned.view_len_reg(view_idx) {
                    if rd != len_hw {
                        asm.emit_mov_reg(rd, len_hw);
                    }
                } else {
                    asm.emit_ldr_x(rd, X24, u16::from(view_idx) * 2 + 1);
                }
                cache.store_int(&mut asm, regs_reg, dst.0, rd);
            }
            Instruction::GetE { dst, arr, idx: idx_reg } => {
                let ScalarSlotKind::ArrayView { view_idx, elem, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified GetE requires ArrayView");
                };
                let ridx = cache.read_int(&mut asm, regs_reg, idx_reg.0, X10);
                // Unsigned `idx >= len` catches both negative and out-of-range indices.
                let len_hw = pinned.load_view_len(&mut asm, view_idx, X11);
                asm.emit_cmp_x(ridx, len_hw);
                let oob_idx = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: oob_idx,
                    branch_kind: PatchKind::BCond(COND_HS),
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                });
                let data_hw = pinned.load_view_data(&mut asm, view_idx, X12);
                asm.emit_ldr_x_reg_scaled3(X11, data_hw, ridx);
                match elem {
                    ArrayElemKind::Float => {
                        // Reject tagged non-floats and quiet NaNs (deopt to Tier-0).
                        asm.emit_movz_x(X9, 0x7FF8, 3);
                        asm.emit_and_x(X12, X11, X9);
                        asm.emit_cmp_x(X12, X9);
                        let tag_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: tag_idx,
                            branch_kind: PatchKind::BCond(COND_EQ),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let dd = cache.alloc_float_dst(dst.0, 31, 31);
                        asm.emit_fmov_dx(dd, X11);
                        cache.store_float_x(&mut asm, regs_reg, dst.0, X11);
                    }
                    ArrayElemKind::Int => {
                        // Require inline 48-bit TAG_INTEGER (`0x7FF9`); boxed ints deopt.
                        asm.emit_lsr_48(X12, X11);
                        asm.emit_movz_x(X9, 0x7FF9, 0);
                        asm.emit_cmp_x(X12, X9);
                        let tag_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: tag_idx,
                            branch_kind: PatchKind::BCond(COND_NE),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let rd = cache.alloc_dst(dst.0, 31, 31);
                        asm.emit_sbfx_48(rd, X11);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                }
            }
            Instruction::SetE { arr, idx: idx_reg, value: val } => {
                let ScalarSlotKind::ArrayView { view_idx, elem, writable: true, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified SetE requires writable ArrayView");
                };
                let ridx = cache.read_int(&mut asm, regs_reg, idx_reg.0, X10);
                let len_hw = pinned.load_view_len(&mut asm, view_idx, X12);
                asm.emit_cmp_x(ridx, len_hw);
                let oob_idx = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: oob_idx,
                    branch_kind: PatchKind::BCond(COND_HS),
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                });
                match elem {
                    ArrayElemKind::Float => {
                        if let Some(dv) = cache.find_fp_hw(val.0) {
                            asm.emit_fmov_xd(X11, dv);
                        } else {
                            asm.emit_ldr_x(X11, regs_reg, val.0);
                        }
                        asm.emit_movz_x(X9, 0x7FF8, 3);
                        asm.emit_and_x(X12, X11, X9);
                        asm.emit_cmp_x(X12, X9);
                        let nan_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: nan_idx,
                            branch_kind: PatchKind::BCond(COND_EQ),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X12);
                        asm.emit_str_x_reg_scaled3(X11, data_hw, ridx);
                    }
                    ArrayElemKind::Int => {
                        let rval = cache.read_int(&mut asm, regs_reg, val.0, X11);
                        asm.emit_sbfx_48(X9, rval);
                        asm.emit_cmp_x(X9, rval);
                        let box_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: box_idx,
                            branch_kind: PatchKind::BCond(COND_NE),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        asm.emit_ubfx_48(X12, rval);
                        asm.emit_movz_x(X9, 0x7FF9, 3);
                        asm.emit_orr_x(X11, X12, X9);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X12);
                        asm.emit_str_x_reg_scaled3(X11, data_hw, ridx);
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
                let field_slot = u16::try_from(*field_idx).expect("verified field_idx fits u16");
                match item.resolved_field_kind {
                    Some(ScalarSlotKind::ArrayView { .. }) => {
                        // Derived record-field array view is resolved once at
                        // frame entry into `views[derived_idx]`. No runtime load
                        // needed; clear any stale cached scalar in `dst`.
                        cache.invalidate(dst.0);
                    }
                    Some(ScalarSlotKind::Float) => {
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                        asm.emit_ldr_x(X11, data_hw, field_slot);
                        asm.emit_movz_x(X9, 0x7FF8, 3);
                        asm.emit_and_x(X12, X11, X9);
                        asm.emit_cmp_x(X12, X9);
                        let nan_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: nan_idx,
                            branch_kind: PatchKind::BCond(COND_EQ),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let dd = cache.alloc_float_dst(dst.0, 31, 31);
                        asm.emit_fmov_dx(dd, X11);
                        cache.store_float_x(&mut asm, regs_reg, dst.0, X11);
                    }
                    Some(ScalarSlotKind::Int) => {
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                        asm.emit_ldr_x(X11, data_hw, field_slot);
                        asm.emit_lsr_48(X12, X11);
                        asm.emit_movz_x(X9, 0x7FF9, 0);
                        asm.emit_cmp_x(X12, X9);
                        let tag_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: tag_idx,
                            branch_kind: PatchKind::BCond(COND_NE),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let rd = cache.alloc_dst(dst.0, 31, 31);
                        asm.emit_sbfx_48(rd, X11);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                    }
                    Some(ScalarSlotKind::Bool) => {
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                        asm.emit_ldr_x(X11, data_hw, field_slot);
                        asm.emit_movz_x(X9, 0x7FFA, 3);
                        asm.emit_eor_x(X12, X11, X9);
                        asm.emit_movz_x(X9, 1, 0);
                        asm.emit_cmp_x(X12, X9);
                        let tag_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: tag_idx,
                            branch_kind: PatchKind::BCond(COND_HI),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let rd = cache.alloc_dst(dst.0, 31, 31);
                        asm.emit_mov_reg(rd, X12);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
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
                let field_slot = u16::try_from(*field_idx).expect("verified field_idx fits u16");
                match item.resolved_field_kind {
                    Some(ScalarSlotKind::Float) => {
                        if let Some(dv) = cache.find_fp_hw(val.0) {
                            asm.emit_fmov_xd(X11, dv);
                        } else {
                            asm.emit_ldr_x(X11, regs_reg, val.0);
                        }
                        asm.emit_movz_x(X9, 0x7FF8, 3);
                        asm.emit_and_x(X12, X11, X9);
                        asm.emit_cmp_x(X12, X9);
                        let nan_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: nan_idx,
                            branch_kind: PatchKind::BCond(COND_EQ),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                        asm.emit_str_x(X11, data_hw, field_slot);
                    }
                    Some(ScalarSlotKind::Int) => {
                        let rval = cache.read_int(&mut asm, regs_reg, val.0, X11);
                        asm.emit_sbfx_48(X9, rval);
                        asm.emit_cmp_x(X9, rval);
                        let box_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: box_idx,
                            branch_kind: PatchKind::BCond(COND_NE),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                        });
                        asm.emit_ubfx_48(X12, rval);
                        asm.emit_movz_x(X9, 0x7FF9, 3);
                        asm.emit_orr_x(X11, X12, X9);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                        asm.emit_str_x(X11, data_hw, field_slot);
                    }
                    Some(ScalarSlotKind::Bool) => {
                        let rval = cache.read_int(&mut asm, regs_reg, val.0, X11);
                        asm.emit_cmp_zero(rval);
                        asm.emit_cset_x(X12, COND_NE);
                        asm.emit_movz_x(X9, 0x7FFA, 3);
                        asm.emit_orr_x(X11, X12, X9);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                        asm.emit_str_x(X11, data_hw, field_slot);
                    }
                    other => unreachable!("verified SetF unexpected field kind: {other:?}"),
                }
            }
            Instruction::Jmp { .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified Jmp target");
                if is_backedge {
                    let fuel_idx = asm.pos();
                    asm.emit(0); // cbz x23, fuel_deopt
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: fuel_idx,
                        branch_kind: PatchKind::Cbz(X23),
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                    });
                    asm.emit_sub_imm(X23, X23, 1);
                }
                let b_idx = asm.pos();
                asm.emit(0);
                patches.push(Patch {
                    word_index: b_idx,
                    target_instr: target_idx,
                    kind: PatchKind::B,
                });
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified cond branch target");
                let take_on_nonzero = matches!(item.instr, Instruction::JmpIf { .. });
                let rc = cache.read_int(&mut asm, regs_reg, cond.0, X10);
                if !is_backedge {
                    let b_idx = asm.pos();
                    asm.emit(0);
                    patches.push(Patch {
                        word_index: b_idx,
                        target_instr: target_idx,
                        kind: if take_on_nonzero {
                            PatchKind::Cbnz(rc)
                        } else {
                            PatchKind::Cbz(rc)
                        },
                    });
                } else {
                    let skip_idx = asm.pos();
                    asm.emit(0);
                    let fuel_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: fuel_idx,
                        branch_kind: PatchKind::Cbz(X23),
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                    });
                    asm.emit_sub_imm(X23, X23, 1);
                    let b_idx = asm.pos();
                    asm.emit(0);
                    patches.push(Patch {
                        word_index: b_idx,
                        target_instr: target_idx,
                        kind: PatchKind::B,
                    });
                    let after = asm.pos();
                    asm.patch_branch(
                        skip_idx,
                        after,
                        &if take_on_nonzero {
                            PatchKind::Cbz(rc)
                        } else {
                            PatchKind::Cbnz(rc)
                        },
                    );
                }
            }
            Instruction::JmpCmp { op, a, b, .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified JmpCmp target");
                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                if let Some(imm) = cache.const_u12(b.0) {
                    asm.emit_cmp_imm(ra, imm);
                } else {
                    let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                    asm.emit_cmp_x(ra, rb);
                }
                let cond = cmp_to_cond(*op);
                if !is_backedge {
                    let b_idx = asm.pos();
                    asm.emit(0);
                    patches.push(Patch {
                        word_index: b_idx,
                        target_instr: target_idx,
                        kind: PatchKind::BCond(cond),
                    });
                } else {
                    let skip_idx = asm.pos();
                    asm.emit(0);
                    let fuel_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: fuel_idx,
                        branch_kind: PatchKind::Cbz(X23),
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                    });
                    asm.emit_sub_imm(X23, X23, 1);
                    let b_idx = asm.pos();
                    asm.emit(0);
                    patches.push(Patch {
                        word_index: b_idx,
                        target_instr: target_idx,
                        kind: PatchKind::B,
                    });
                    let after = asm.pos();
                    asm.patch_branch(skip_idx, after, &PatchKind::BCond(cond ^ 1));
                }
            }
            Instruction::Call { dst, args, .. } => {
                if item.native_callee.is_none()
                    && let Some(const_bits) = item.const_bits
                {
                    // Verified 2-instruction zero-arg scalar constant getter
                    // (e.g. `const EPS: Float`). The Call instruction itself is
                    // accounted for by the enclosing metered segment; add the
                    // exact 2 callee instructions (load + ret) here.
                    if metered {
                        retire(&mut asm, 2);
                    }
                    let is_float = region
                        .instructions
                        .get(idx + 1)
                        .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                        .is_some_and(|k| *k == ScalarSlotKind::Float);
                    if is_float {
                        let dd = cache.alloc_float_dst(dst.0, 31, 31);
                        asm.emit_mov_i64(X10, const_bits);
                        asm.emit_fmov_dx(dd, X10);
                        cache.store_float_x(&mut asm, regs_reg, dst.0, X10);
                    } else {
                        let rd = cache.alloc_dst(dst.0, 31, 31);
                        asm.emit_mov_i64(rd, const_bits);
                        cache.store_int(&mut asm, regs_reg, dst.0, rd);
                        if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                            *c = Some(const_bits);
                        }
                    }
                    idx += 1;
                    continue;
                }
                let nc = item.native_callee.expect("verified native callee");
                if let Some(fast_ptr) = nc.fast_entry_ptr {
                    // Fast register-only leaf call: zero stack frame, zero status check,
                    // zero fuel traffic; arguments pass directly in X0..X3 and return in X0.
                    for k in 0..u16::from(args.count) {
                        cache.read_int_into(
                            &mut asm,
                            regs_reg,
                            args.start.0 + k,
                            LEAF_REG_MAP[usize::from(k)],
                        );
                    }
                    asm.emit_mov_i64(X12, fast_ptr as i64);
                    asm.emit_blr(X12);
                    cache.clear();
                    if let Some(phw) = cache.find_promoted_int(dst.0) {
                        asm.emit_mov_reg(phw, X0);
                    } else {
                        asm.emit_str_x(X0, regs_reg, dst.0);
                        asm.emit_mov_reg(CACHE_REGS[0], X0);
                        cache.bind_exact(dst.0, CACHE_REGS[0], None);
                    }
                } else {
                    let callee_slots =
                        u32::from(nc.callee_reg_count).max(u32::from(args.count)).max(1);
                    let regs_bytes = (callee_slots * 8 + 15) & !15;
                    let views_count = item.call_view_map.map_or(0u32, |(_, c)| u32::from(c));
                    let views_bytes = views_count * 16;
                    let frame_bytes = regs_bytes + 16 + views_bytes; // +16 for [out_val: i64, deopt_pc: u32]
                    let out_slot = (regs_bytes / 8) as u16;
                    let views_off = regs_bytes + 16;
                    let views_slot_base = (views_off / 8) as u16;
                    let sync_fuel = track_fuel && nc.callee_has_backedge;
                    if sync_fuel {
                        asm.emit_str_x(X23, X20, 0);
                    }
                    asm.emit_sub_sp_imm(frame_bytes);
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
                            asm.emit_movz_x(X10, 0, 0);
                            asm.emit_str_x(X10, SP, k);
                        } else if let Some(dfw) = cache.find_promoted_float(arg_reg) {
                            asm.emit_str_d(dfw, SP, k);
                        } else {
                            let r = cache.read_int(&mut asm, regs_reg, arg_reg, X10);
                            asm.emit_str_x(r, SP, k);
                        }
                    }
                    if let Some((map, count)) = item.call_view_map {
                        for cv in 0..u16::from(count) {
                            let caller_v = map[usize::from(cv)];
                            let dreg = pinned.load_view_data(&mut asm, caller_v, X10);
                            let lreg = pinned.load_view_len(&mut asm, caller_v, X11);
                            asm.emit_str_x(dreg, SP, views_slot_base + cv * 2);
                            asm.emit_str_x(lreg, SP, views_slot_base + cv * 2 + 1);
                        }
                        asm.emit_add_x_sp_imm(X4, views_off);
                    } else {
                        asm.emit_movz_x(X4, 0, 0); // x4 = null views for pure scalar callees
                    }
                    asm.emit_add_x_sp_imm(X0, 0); // x0 = callee_regs (SP)
                    asm.emit_mov_reg(X1, X20); // x1 = fuel ptr
                    asm.emit_add_x_sp_imm(X2, regs_bytes); // x2 = &callee_out_val
                    asm.emit_add_x_sp_imm(X3, regs_bytes + 8); // x3 = &callee_deopt_pc
                    asm.emit_mov_i64(X12, nc.entry_ptr as i64);
                    asm.emit_blr(X12);
                    cache.clear();
                    asm.emit_ldr_x(X10, SP, out_slot);
                    asm.emit_add_sp_imm(frame_bytes);
                    if sync_fuel {
                        asm.emit_ldr_x(X23, X20, 0);
                    }
                    let deopt_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_idx,
                        branch_kind: PatchKind::Cbnz(X0),
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                    });
                    if let Some(phw) = cache.find_promoted_int(dst.0) {
                        asm.emit_mov_reg(phw, X10);
                    } else if let Some(dfw) = cache.find_promoted_float(dst.0) {
                        asm.emit_fmov_dx(dfw, X10);
                    } else {
                        asm.emit_str_x(X10, regs_reg, dst.0);
                        if matches!(
                            nc.callee_return_kind,
                            ScalarSlotKind::Int | ScalarSlotKind::Bool
                        ) {
                            asm.emit_mov_reg(CACHE_REGS[0], X10);
                            cache.bind_exact(dst.0, CACHE_REGS[0], None);
                        } else if nc.callee_return_kind == ScalarSlotKind::Float {
                            let dd = cache.alloc_float_dst(dst.0, 31, 31);
                            asm.emit_fmov_dx(dd, X10);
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
                    cache.read_int(&mut asm, regs_reg, value.0, X10)
                } else if kind == ScalarSlotKind::Float {
                    if let Some(dhw) = cache.find_fp_hw(value.0) {
                        asm.emit_fmov_xd(X10, dhw);
                    } else {
                        asm.emit_ldr_x(X10, regs_reg, value.0);
                    }
                    X10
                } else {
                    asm.emit_ldr_x(X10, regs_reg, value.0);
                    X10
                };
                asm.emit_str_x(rv, out_reg, 0);
                if track_fuel {
                    asm.emit_str_x(X23, X20, 0);
                }
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                }
                asm.emit_movz_x(X0, STATUS_NORMAL_RETURN as u16, 0);
                if is_leaf {
                    asm.emit_ret();
                } else {
                    let ep_idx = asm.pos();
                    asm.emit(0);
                    epilogue_patches.push(EpiloguePatch { word_index: ep_idx });
                }
            }
            Instruction::RetV => {
                asm.emit_movz_x(X10, 0, 0);
                asm.emit_str_x(X10, out_reg, 0);
                if track_fuel {
                    asm.emit_str_x(X23, X20, 0);
                }
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                }
                asm.emit_movz_x(X0, STATUS_NORMAL_RETURN as u16, 0);
                if is_leaf {
                    asm.emit_ret();
                } else {
                    let ep_idx = asm.pos();
                    asm.emit(0);
                    epilogue_patches.push(EpiloguePatch { word_index: ep_idx });
                }
            }
            _ => unreachable!("verified scalar region rejected instruction"),
        }
        idx += 1;
    }

    // Fall-off-end safety return (0).
    if metered {
        retire(&mut asm, region.instructions.len() - segment);
        asm.emit_str_x(X6, X5, 0);
    }
    asm.emit_movz_x(X10, 0, 0);
    asm.emit_str_x(X10, out_reg, 0);
    if track_fuel {
        asm.emit_str_x(X23, X20, 0);
    }
    asm.emit_movz_x(X0, STATUS_NORMAL_RETURN as u16, 0);
    if is_leaf {
        asm.emit_ret();
    } else {
        let fallthrough_ep = asm.pos();
        asm.emit(0);
        epilogue_patches.push(EpiloguePatch {
            word_index: fallthrough_ep,
        });
    }

    // Emit cold deopt stubs (exact recoverable VBC PC + live fuel writeback).
    let mut deopt_pcs: List<u32> = List::with_capacity(deopt_stubs.len());
    for stub in deopt_stubs.iter() {
        if !deopt_pcs.contains(&stub.vbc_pc) {
            deopt_pcs.push(stub.vbc_pc);
        }
        let stub_pos = asm.pos();
        asm.patch_branch(stub.branch_word_index, stub_pos, &stub.branch_kind);
        if track_fuel {
            asm.emit_str_x(X23, X20, 0);
        }
        if metered {
            if stub.status != STATUS_FUEL_EXHAUSTED {
                let idx = *region.pc_to_index.get(&stub.vbc_pc).expect("verified exit PC");
                retire(&mut asm, unpaid_prefix[idx]);
            }
            asm.emit_str_x(X6, X5, 0);
        }
        asm.emit_mov_i64(X10, i64::from(stub.vbc_pc));
        asm.emit_str_w(X10, deopt_reg);
        asm.emit_movz_x(X0, stub.status as u16, 0);
        if is_leaf {
            asm.emit_ret();
        } else {
            let ep_idx = asm.pos();
            asm.emit(0);
            deopt_epilogue_patches.push(EpiloguePatch { word_index: ep_idx });
        }
    }

    // Shared epilogue for non-leaf functions:
    // - Deopt / OSR exits enter at `deopt_flush_pos` to write back all promoted
    //   registers to `[X19, r*8]` once before falling into `epilogue_pos`.
    // - Normal returns (`Ret`/`RetV`) jump directly to `epilogue_pos`.
    if !is_leaf {
        let deopt_flush_pos = asm.pos();
        if cache.has_promoted_scalars() {
            for &(vbc_reg, hw) in &cache.promoted_ints[..cache.promoted_ints_len] {
                asm.emit_str_x(hw, X19, vbc_reg);
            }
            for &(vbc_reg, dhw) in &cache.promoted_floats[..cache.promoted_floats_len] {
                asm.emit_str_d(dhw, X19, vbc_reg);
            }
        }
        let epilogue_pos = asm.pos();
        for p in (0..fp_pairs).rev() {
            let d0 = LOOP_CALLEE_FPS[p * 2];
            let d1 = LOOP_CALLEE_FPS[p * 2 + 1];
            asm.emit_ldp_d_off(d0, d1, SP, fp_base_off + (p as i32) * 16);
        }
        if save_x27_x28 {
            asm.emit_ldp_off(X27, X28, SP, x27_off);
        }
        if save_x25_x26 {
            asm.emit_ldp_off(X25, X26, SP, x25_off);
        }
        if save_x23_x24 {
            asm.emit_ldp_off(X23, X24, SP, x23_off);
        }
        asm.emit_ldp_off(X21, X22, SP, 32);
        asm.emit_ldp_off(X19, X20, SP, 16);
        asm.emit_ldp_post(X29, X30, SP, frame_size);
        asm.emit_ret();

        for ep in epilogue_patches.iter() {
            asm.patch_branch(ep.word_index, epilogue_pos, &PatchKind::B);
        }
        let deopt_target = if cache.has_promoted_scalars() {
            deopt_flush_pos
        } else {
            epilogue_pos
        };
        for ep in deopt_epilogue_patches.iter() {
            asm.patch_branch(ep.word_index, deopt_target, &PatchKind::B);
        }
    }

    for patch in patches.iter() {
        let target_word = instr_word_offsets[patch.target_instr];
        asm.patch_branch(patch.word_index, target_word, &patch.kind);
    }

    let mut code = List::with_capacity(asm.words.len() * 4);
    for &w in asm.words.iter() {
        code.extend_from_slice(&w.to_le_bytes());
    }
    EmittedAArch64 {
        code,
        pc_map,
        deopt_pcs,
        fast_entry_offset: None,
    }
}
