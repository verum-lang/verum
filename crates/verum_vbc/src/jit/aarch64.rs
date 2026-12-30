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

use super::verify::{decode_unary_math_f64, ArrayElemKind, ScalarSlotKind, VerifiedScalarRegion};
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode, Instruction, UnaryFloatOp,
    UnaryIntOp,
};
use crate::typed_facts::ValueRep;
use verum_common::List;

pub const STATUS_NORMAL_RETURN: u32 = 0;
pub const STATUS_FUEL_EXHAUSTED: u32 = 1;
pub const STATUS_DIVISION_BY_ZERO: u32 = 2;
pub const STATUS_DEOPT_TO_TIER0: u32 = 3;

/// One entry mapping a VBC bytecode PC to its emitted native code byte offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PcMapEntry {
    pub vbc_pc: u32,
    pub native_offset: u32,
}

/// Output of the AArch64 baseline emitter before W^X mapping.
#[derive(Debug, Clone)]
pub struct EmittedAArch64 {
    pub code: List<u8>,
    pub pc_map: List<PcMapEntry>,
    /// Exact VBC byte PCs for which a deopt stub was emitted (backedge fuel,
    /// division-by-zero, cold deopt op, or callee deopt check). Only these PCs
    /// require retained flow-sensitive `ScalarSlotKind` snapshots in `JitCache`.
    pub deopt_pcs: List<u32>,
    /// Optional byte offset within `code` of a zero-frame register-only fast
    /// leaf entry (`(x0..x3) -> x0`) when the region is pure, deopt-free,
    /// loop-free, call-free, and fits in caller-saved registers.
    pub fast_entry_offset: Option<usize>,
}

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
const CACHE_REGS: [u32; 4] = [13, 14, 15, 16]; // basic-block write-through GPR cache
const LEAF_REG_MAP: [u32; 10] = [0, 1, 2, 3, 4, 5, 6, 7, 13, 14]; // fast-leaf register file
const X19: u32 = 19; // regs: *mut i64 (non-leaf)
const X20: u32 = 20; // fuel: *mut u64 (non-leaf)
const X21: u32 = 21; // out_val: *mut i64 (non-leaf)
const X22: u32 = 22; // deopt_pc: *mut u32 (non-leaf)
const X23: u32 = 23; // remaining fuel counter (callee-saved, only when has_backedge)
const X24: u32 = 24; // views: *const JitArrayView (callee-saved, only when has_views)
const X29: u32 = 29; // FP
const X30: u32 = 30; // LR
const SP: u32 = 31;

// Scratch FP registers (caller-saved d0..d2):
const D0: u32 = 0;
const D1: u32 = 1;
const D2: u32 = 2;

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

    fn emit_sdiv_x(&mut self, rd: u32, rn: u32, rm: u32) {
        self.emit(0x9AC0_0C00 | (rm << 16) | (rn << 5) | rd);
    }

    fn emit_msub_x(&mut self, rd: u32, rn: u32, rm: u32, ra: u32) {
        self.emit(0x9B00_8000 | (rm << 16) | (ra << 10) | (rn << 5) | rd);
    }

    fn emit_neg_x(&mut self, rd: u32, rm: u32) {
        self.emit(0xCB00_03E0 | (rm << 16) | rd);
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

/// Basic-block write-through GPR cache (`X13..X16`) + immediate-constant map.
/// Cleared at every branch target and every `Call`; every write stores straight
/// through to `[regs_reg, slot*8]` so deoptimization snapshots are always exact.
struct RegCache {
    slots: [Option<(u16, u32)>; 4],
    next_evict: usize,
    known_const: [Option<i64>; 256],
}

impl RegCache {
    fn new() -> Self {
        Self {
            slots: [None; 4],
            next_evict: 0,
            known_const: [None; 256],
        }
    }

    fn clear(&mut self) {
        self.slots = [None; 4];
        self.known_const = [None; 256];
    }

    fn invalidate(&mut self, vbc_reg: u16) {
        if let Some(c) = self.known_const.get_mut(usize::from(vbc_reg)) {
            *c = None;
        }
        for s in &mut self.slots {
            if s.is_some_and(|(r, _)| r == vbc_reg) {
                *s = None;
            }
        }
    }

    fn const_u12(&self, vbc_reg: u16) -> Option<u32> {
        let v = self.known_const.get(usize::from(vbc_reg)).copied().flatten()?;
        (0..4096).contains(&v).then_some(v as u32)
    }

    fn find_hw(&self, vbc_reg: u16) -> Option<u32> {
        self.slots
            .iter()
            .flatten()
            .find_map(|&(r, hw)| (r == vbc_reg).then_some(hw))
    }

    /// Return a register holding the current integer/bool value of `vbc_reg`
    /// (zero memory loads when cached or constant; otherwise loads into `scratch`).
    fn read_int(&self, asm: &mut AArch64Assembler, regs_reg: u32, vbc_reg: u16, scratch: u32) -> u32 {
        if let Some(hw) = self.find_hw(vbc_reg) {
            return hw;
        }
        if let Some(c) = self.known_const.get(usize::from(vbc_reg)).copied().flatten() {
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
        if let Some(c) = self.known_const.get(usize::from(vbc_reg)).copied().flatten() {
            asm.emit_mov_i64(target_hw, c);
            return;
        }
        asm.emit_ldr_x(target_hw, regs_reg, vbc_reg);
    }

    /// Pick a cache register for writing `dst` without clobbering `avoid_a`/`avoid_b`,
    /// binding `dst` to that register and clearing its known constant unless updated.
    fn alloc_dst(&mut self, dst: u16, avoid_a: u32, avoid_b: u32) -> u32 {
        if let Some(c) = self.known_const.get_mut(usize::from(dst)) {
            *c = None;
        }
        if let Some(hw) = self.find_hw(dst)
            && hw != avoid_a
            && hw != avoid_b
        {
            return hw;
        }
        // Evict any existing binding of `dst` first so no duplicate entry exists.
        for s in &mut self.slots {
            if s.is_some_and(|(r, _)| r == dst) {
                *s = None;
            }
        }
        // Prefer an empty slot not colliding with live operands.
        for i in 0..4 {
            let hw = CACHE_REGS[i];
            if self.slots[i].is_none() && hw != avoid_a && hw != avoid_b {
                self.slots[i] = Some((dst, hw));
                return hw;
            }
        }
        for _ in 0..4 {
            let idx = self.next_evict & 3;
            self.next_evict = (idx + 1) & 3;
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

fn compute_branch_targets(region: &VerifiedScalarRegion) -> Vec<bool> {
    let mut is_target = vec![false; region.instructions.len()];
    for item in region.instructions.iter() {
        if let Some((target_idx, _, _)) = item.branch_target
            && target_idx < is_target.len()
        {
            is_target[target_idx] = true;
        }
    }
    is_target
}

/// Look past zero-emission instructions (`Nop`, `DropTyped`) after `CmpI` at `idx`
/// to see if a forward `JmpIf`/`JmpNot` consumes `dst` directly with no intervening
/// branch target, returning `(branch_instr_idx, aarch64_cond)` to fuse into `B.cond`.
fn find_fused_branch(
    region: &VerifiedScalarRegion,
    is_target: &[bool],
    idx: usize,
    dst: u16,
    cmp_cond: u32,
) -> Option<(usize, u32)> {
    let mut j = idx + 1;
    while j < region.instructions.len() {
        if is_target[j] || region.instructions[j].deopt_to_tier0 {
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

/// True iff `region` qualifies for the zero-frame, register-only fast leaf ABI
/// `(x0..x3) -> x0` (pure, deopt-free, loop-free, call-free, `<= 4` int/bool
/// params, `<= 10` registers, no `Div`/`Mod` or float ops).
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
    region.instructions.iter().all(|item| {
        if item.deopt_to_tier0 {
            return false;
        }
        match &item.instr {
            Instruction::Nop
            | Instruction::DropTyped { .. }
            | Instruction::Mov { .. }
            | Instruction::CloneTyped { .. }
            | Instruction::LoadI { .. }
            | Instruction::LoadSmallI { .. }
            | Instruction::LoadTrue { .. }
            | Instruction::LoadFalse { .. }
            | Instruction::Not { .. }
            | Instruction::CvtBI { .. }
            | Instruction::UnaryI { .. }
            | Instruction::Bitwise { .. }
            | Instruction::CmpI { .. }
            | Instruction::Jmp { .. }
            | Instruction::JmpIf { .. }
            | Instruction::JmpNot { .. }
            | Instruction::JmpCmp { .. }
            | Instruction::Ret { .. } => true,
            Instruction::LoadK { .. } => item
                .in_slot_kinds
                .iter()
                .all(|k| !matches!(k, ScalarSlotKind::Float)),
            Instruction::BinaryI { op, .. } => {
                matches!(op, BinaryIntOp::Add | BinaryIntOp::Sub | BinaryIntOp::Mul)
            }
            _ => false,
        }
    })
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

    // 2. Register-allocated fast leaf body (`r0..r9` -> `X0..X7, X13, X14`).
    let fast_word = asm.pos();
    let fast_entry_bytes = asm.byte_pos() as usize;
    asm.words[bl_pos] = 0x9400_0000 | (((fast_word as i32 - bl_pos as i32) as u32) & 0x03FF_FFFF);

    let is_target = compute_branch_targets(region);
    let mut known_const: [Option<i64>; 10] = [None; 10];
    let mut fused_branch: Option<(usize, u32)> = None;
    let mut instr_word_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();

    for (idx, item) in region.instructions.iter().enumerate() {
        if is_target[idx] {
            known_const = [None; 10];
            fused_branch = None;
        }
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
            Instruction::LoadFalse { dst } => {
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
                    _ => unreachable!("fast leaf excluded Div/Mod"),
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
                fused_branch = find_fused_branch(region, &is_target, idx, dst.0, cond);
                if fused_branch.is_none() {
                    asm.emit_cset_x(rd, cond);
                } else {
                    // CSET does not alter NZCV flags, preserving exact `dst`
                    // if anything reads `dst` after the branch.
                    asm.emit_cset_x(rd, cond);
                }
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

pub(super) fn emit_region(region: &VerifiedScalarRegion, metered: bool) -> EmittedAArch64 {
    // X5 and X6 are caller-saved. A metered child uses a fresh VM frame.
    assert!(!metered || !region.has_calls);
    if !metered && is_fast_leaf_eligible(region) {
        return emit_aarch64_fast_leaf(region);
    }

    let mut asm = AArch64Assembler::new();

    // Pure loopless viewless leaf functions (!has_calls && !has_backedge && !has_views)
    // need zero stack frame and zero callee-saved spills.
    let has_views = !region.view_params.is_empty();
    let is_leaf = !region.has_calls && !region.has_backedge && !has_views;
    let track_fuel = region.has_backedge;
    let save_x23_x24 = track_fuel || has_views;
    let regs_reg = if is_leaf { X0 } else { X19 };
    let out_reg = if is_leaf { X2 } else { X21 };
    let deopt_reg = if is_leaf { X3 } else { X22 };
    let frame_size: i32 = if save_x23_x24 { 64 } else { 48 };

    if !is_leaf {
        asm.emit_stp_pre(X29, X30, SP, -frame_size);
        asm.emit_stp_off(X19, X20, SP, 16);
        asm.emit_stp_off(X21, X22, SP, 32);
        if save_x23_x24 {
            asm.emit_stp_off(X23, X24, SP, 48);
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
    }

    let is_target = compute_branch_targets(region);
    let mut cache = RegCache::new();
    let mut fused_branch: Option<(usize, u32)> = None;
    let mut instr_word_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut epilogue_patches: List<EpiloguePatch> = List::new();
    let mut deopt_stubs: List<DeoptStub> = List::new();
    let mut segment = 0;
    let mut unpaid_prefix = List::new();
    if metered {
        asm.emit_movz_x(X6, 0, 0);
    }

    for (idx, item) in region.instructions.iter().enumerate() {
        if is_target[idx] {
            // Only the fallthrough path owes these steps. Branches jump
            // directly to the label recorded below, after this addition.
            if metered {
                retire(&mut asm, idx - segment);
                segment = idx;
            }
            cache.clear();
            fused_branch = None;
        }
        instr_word_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if metered {
            // A guard leaves the failing instruction to Tier 0. An actual
            // branch (including an exhausted backedge) retires the branch.
            unpaid_prefix.push(idx - segment);
            if item.branch_target.is_some()
                || matches!(item.instr, Instruction::Ret { .. } | Instruction::RetV)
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
                        let cval = cache.known_const.get(usize::from(src.0)).copied().flatten();
                        let rd = cache.alloc_dst(dst.0, rs, 31);
                        if rd != rs {
                            asm.emit_mov_reg(rd, rs);
                        }
                        asm.emit_str_x(rd, regs_reg, dst.0);
                        if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                            *c = cval;
                        }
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
                asm.emit_str_x(rd, regs_reg, dst.0);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(*value);
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_mov_i64(rd, v);
                asm.emit_str_x(rd, regs_reg, dst.0);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(v);
                }
            }
            Instruction::LoadF { dst, value } => {
                cache.invalidate(dst.0);
                asm.emit_mov_i64(X10, value.to_bits() as i64);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified LoadK constant bits");
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if is_float {
                    cache.invalidate(dst.0);
                    asm.emit_mov_i64(X10, bits);
                    asm.emit_str_x(X10, regs_reg, dst.0);
                } else {
                    let rd = cache.alloc_dst(dst.0, 31, 31);
                    asm.emit_mov_i64(rd, bits);
                    asm.emit_str_x(rd, regs_reg, dst.0);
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
                asm.emit_str_x(rd, regs_reg, dst.0);
            }
            Instruction::CvtIF { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                cache.invalidate(dst.0);
                asm.emit_scvtf_dx(D0, rs);
                asm.emit_str_d(D0, regs_reg, dst.0);
            }
            Instruction::CvtBI { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(dst.0, rs, 31);
                asm.emit_cmp_zero(rs);
                asm.emit_cset_x(rd, COND_NE);
                asm.emit_str_x(rd, regs_reg, dst.0);
            }
            Instruction::CvtFI { mode, dst, src } => {
                asm.emit_ldr_d(D0, regs_reg, src.0);
                let rd = cache.alloc_dst(dst.0, 31, 31);
                match mode {
                    FloatToIntMode::Trunc => asm.emit_fcvtzs_xd(rd, D0),
                    FloatToIntMode::Floor => asm.emit_fcvtms_xd(rd, D0),
                    FloatToIntMode::Ceil => asm.emit_fcvtps_xd(rd, D0),
                    FloatToIntMode::Round => asm.emit_fcvtas_xd(rd, D0),
                }
                asm.emit_str_x(rd, regs_reg, dst.0);
            }
            Instruction::CvtToF { dst, src } => {
                let sk = item.in_slot_kinds[usize::from(src.0)];
                match sk {
                    ScalarSlotKind::Int => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        cache.invalidate(dst.0);
                        asm.emit_scvtf_dx(D0, rs);
                        asm.emit_str_d(D0, regs_reg, dst.0);
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        asm.emit_cmp_zero(rs);
                        asm.emit_cset_x(X11, COND_NE);
                        cache.invalidate(dst.0);
                        asm.emit_scvtf_dx(D0, X11);
                        asm.emit_str_d(D0, regs_reg, dst.0);
                    }
                    ScalarSlotKind::Float => {
                        cache.invalidate(dst.0);
                        asm.emit_ldr_x(X10, regs_reg, src.0);
                        asm.emit_str_x(X10, regs_reg, dst.0);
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
                            let cval = cache.known_const.get(usize::from(src.0)).copied().flatten();
                            let rd = cache.alloc_dst(dst.0, rs, 31);
                            if rd != rs {
                                asm.emit_mov_reg(rd, rs);
                            }
                            asm.emit_str_x(rd, regs_reg, dst.0);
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
                    }
                    ScalarSlotKind::Float => {
                        asm.emit_ldr_d(D0, regs_reg, src.0);
                        let rd = cache.alloc_dst(dst.0, 31, 31);
                        asm.emit_fcvtzs_xd(rd, D0);
                        asm.emit_str_x(rd, regs_reg, dst.0);
                    }
                    _ => unreachable!("verified CvtToI requires Int/Bool/Float"),
                }
            }
            Instruction::LoadTrue { dst } => {
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_movz_x(rd, 1, 0);
                asm.emit_str_x(rd, regs_reg, dst.0);
                if let Some(c) = cache.known_const.get_mut(usize::from(dst.0)) {
                    *c = Some(1);
                }
            }
            Instruction::LoadFalse { dst } => {
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_movz_x(rd, 0, 0);
                asm.emit_str_x(rd, regs_reg, dst.0);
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
                            asm.emit_str_x(rd, regs_reg, dst.0);
                        } else if let Some(imm) = cache.const_u12(a.0) {
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let rd = cache.alloc_dst(dst.0, rb, 31);
                            asm.emit_add_imm(rd, rb, imm);
                            asm.emit_str_x(rd, regs_reg, dst.0);
                        } else {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let rd = cache.alloc_dst(dst.0, ra, rb);
                            asm.emit_add_x(rd, ra, rb);
                            asm.emit_str_x(rd, regs_reg, dst.0);
                        }
                    }
                    BinaryIntOp::Sub => {
                        if let Some(imm) = cache.const_u12(b.0) {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(dst.0, ra, 31);
                            asm.emit_sub_imm(rd, ra, imm);
                            asm.emit_str_x(rd, regs_reg, dst.0);
                        } else {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                            let rd = cache.alloc_dst(dst.0, ra, rb);
                            asm.emit_sub_x(rd, ra, rb);
                            asm.emit_str_x(rd, regs_reg, dst.0);
                        }
                    }
                    BinaryIntOp::Mul => {
                        let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                        let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                        let rd = cache.alloc_dst(dst.0, ra, rb);
                        asm.emit_mul_x(rd, ra, rb);
                        asm.emit_str_x(rd, regs_reg, dst.0);
                    }
                    BinaryIntOp::Div => {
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
                    }
                    BinaryIntOp::Mod => {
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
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
                asm.emit_str_x(rd, regs_reg, dst.0);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                match op {
                    BitwiseOp::Not => {
                        let rd = cache.alloc_dst(dst.0, ra, 31);
                        asm.emit_mvn_x(rd, ra);
                        asm.emit_str_x(rd, regs_reg, dst.0);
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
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
                asm.emit_str_x(rd, regs_reg, dst.0);
                fused_branch = find_fused_branch(region, &is_target, idx, dst.0, cond);
            }
            Instruction::BinaryF { op, dst, a, b } => {
                cache.invalidate(dst.0);
                asm.emit_ldr_d(D0, regs_reg, a.0);
                asm.emit_ldr_d(D1, regs_reg, b.0);
                match op {
                    BinaryFloatOp::Add => asm.emit_fadd_d(D2, D0, D1),
                    BinaryFloatOp::Sub => asm.emit_fsub_d(D2, D0, D1),
                    BinaryFloatOp::Mul => asm.emit_fmul_d(D2, D0, D1),
                    BinaryFloatOp::Div => asm.emit_fdiv_d(D2, D0, D1),
                    _ => unreachable!("verified scalar region rejected BinaryFloatOp"),
                }
                asm.emit_str_d(D2, regs_reg, dst.0);
            }
            Instruction::UnaryF { op, dst, src } => {
                cache.invalidate(dst.0);
                asm.emit_ldr_d(D0, regs_reg, src.0);
                match op {
                    UnaryFloatOp::Neg => asm.emit_fneg_d(D1, D0),
                    UnaryFloatOp::Abs => asm.emit_fabs_d(D1, D0),
                    UnaryFloatOp::Sqrt => asm.emit_fsqrt_d(D1, D0),
                    _ => unreachable!("verified scalar region rejected UnaryFloatOp"),
                }
                asm.emit_str_d(D1, regs_reg, dst.0);
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (op, dst, src) = decode_unary_math_f64(*sub_op, operands)
                    .expect("verified MathExtended unary f64");
                cache.invalidate(dst.0);
                asm.emit_ldr_d(D0, regs_reg, src.0);
                match op {
                    UnaryFloatOp::Abs => asm.emit_fabs_d(D1, D0),
                    UnaryFloatOp::Sqrt => asm.emit_fsqrt_d(D1, D0),
                    _ => unreachable!("verified MathExtended unary f64"),
                }
                asm.emit_str_d(D1, regs_reg, dst.0);
            }
            Instruction::CmpF { op, dst, a, b } => {
                asm.emit_ldr_d(D0, regs_reg, a.0);
                asm.emit_ldr_d(D1, regs_reg, b.0);
                asm.emit_fcmp_d(D0, D1);
                let rd = cache.alloc_dst(dst.0, 31, 31);
                let cond = fcmp_to_cond(*op);
                asm.emit_cset_x(rd, cond);
                asm.emit_str_x(rd, regs_reg, dst.0);
                fused_branch = find_fused_branch(region, &is_target, idx, dst.0, cond);
            }
            Instruction::Len { dst, arr, .. } => {
                let ScalarSlotKind::ArrayView { view_idx, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified Len requires ArrayView");
                };
                let rd = cache.alloc_dst(dst.0, 31, 31);
                asm.emit_ldr_x(rd, X24, u16::from(view_idx) * 2 + 1);
                asm.emit_str_x(rd, regs_reg, dst.0);
            }
            Instruction::GetE { dst, arr, idx: idx_reg } => {
                let ScalarSlotKind::ArrayView { view_idx, elem, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified GetE requires ArrayView");
                };
                let ridx = cache.read_int(&mut asm, regs_reg, idx_reg.0, X10);
                // Unsigned `idx >= len` catches both negative and out-of-range indices.
                asm.emit_ldr_x(X11, X24, u16::from(view_idx) * 2 + 1);
                asm.emit_cmp_x(ridx, X11);
                let oob_idx = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: oob_idx,
                    branch_kind: PatchKind::BCond(COND_HS),
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                });
                asm.emit_ldr_x(X12, X24, u16::from(view_idx) * 2);
                asm.emit_ldr_x_reg_scaled3(X11, X12, ridx);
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
                        cache.invalidate(dst.0);
                        asm.emit_str_x(X11, regs_reg, dst.0);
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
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
                asm.emit_ldr_x(X12, X24, u16::from(view_idx) * 2 + 1);
                asm.emit_cmp_x(ridx, X12);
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
                        asm.emit_ldr_x(X11, regs_reg, val.0);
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
                        asm.emit_ldr_x(X12, X24, u16::from(view_idx) * 2);
                        asm.emit_str_x_reg_scaled3(X11, X12, ridx);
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
                        asm.emit_ldr_x(X12, X24, u16::from(view_idx) * 2);
                        asm.emit_str_x_reg_scaled3(X11, X12, ridx);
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
                        asm.emit_ldr_x(X10, X24, u16::from(view_idx) * 2);
                        asm.emit_ldr_x(X11, X10, field_slot);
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
                        cache.invalidate(dst.0);
                        asm.emit_str_x(X11, regs_reg, dst.0);
                    }
                    Some(ScalarSlotKind::Int) => {
                        asm.emit_ldr_x(X10, X24, u16::from(view_idx) * 2);
                        asm.emit_ldr_x(X11, X10, field_slot);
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
                    }
                    Some(ScalarSlotKind::Bool) => {
                        asm.emit_ldr_x(X10, X24, u16::from(view_idx) * 2);
                        asm.emit_ldr_x(X11, X10, field_slot);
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
                        asm.emit_str_x(rd, regs_reg, dst.0);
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
                        asm.emit_ldr_x(X11, regs_reg, val.0);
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
                        asm.emit_ldr_x(X10, X24, u16::from(view_idx) * 2);
                        asm.emit_str_x(X11, X10, field_slot);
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
                        asm.emit_ldr_x(X10, X24, u16::from(view_idx) * 2);
                        asm.emit_str_x(X11, X10, field_slot);
                    }
                    Some(ScalarSlotKind::Bool) => {
                        let rval = cache.read_int(&mut asm, regs_reg, val.0, X11);
                        asm.emit_cmp_zero(rval);
                        asm.emit_cset_x(X12, COND_NE);
                        asm.emit_movz_x(X9, 0x7FFA, 3);
                        asm.emit_orr_x(X11, X12, X9);
                        asm.emit_ldr_x(X10, X24, u16::from(view_idx) * 2);
                        asm.emit_str_x(X11, X10, field_slot);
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
                    cache.invalidate(dst.0);
                    asm.emit_mov_i64(X10, const_bits);
                    asm.emit_str_x(X10, regs_reg, dst.0);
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
                    asm.emit_str_x(X0, regs_reg, dst.0);
                    asm.emit_mov_reg(CACHE_REGS[0], X0);
                    cache.bind_exact(dst.0, CACHE_REGS[0], None);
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
                        } else {
                            let r = cache.read_int(&mut asm, regs_reg, arg_reg, X10);
                            asm.emit_str_x(r, SP, k);
                        }
                    }
                    if let Some((map, count)) = item.call_view_map {
                        for cv in 0..u16::from(count) {
                            let caller_v = u16::from(map[usize::from(cv)]);
                            asm.emit_ldr_x(X10, X24, caller_v * 2);
                            asm.emit_ldr_x(X11, X24, caller_v * 2 + 1);
                            asm.emit_str_x(X10, SP, views_slot_base + cv * 2);
                            asm.emit_str_x(X11, SP, views_slot_base + cv * 2 + 1);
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
                    asm.emit_str_x(X10, regs_reg, dst.0);
                    if matches!(
                        nc.callee_return_kind,
                        ScalarSlotKind::Int | ScalarSlotKind::Bool
                    ) {
                        asm.emit_mov_reg(CACHE_REGS[0], X10);
                        cache.bind_exact(dst.0, CACHE_REGS[0], None);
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
            epilogue_patches.push(EpiloguePatch { word_index: ep_idx });
        }
    }

    // Shared epilogue for non-leaf functions: restore callee-saved registers and return.
    if !is_leaf {
        let epilogue_pos = asm.pos();
        if save_x23_x24 {
            asm.emit_ldp_off(X23, X24, SP, 48);
        }
        asm.emit_ldp_off(X21, X22, SP, 32);
        asm.emit_ldp_off(X19, X20, SP, 16);
        asm.emit_ldp_post(X29, X30, SP, frame_size);
        asm.emit_ret();

        for ep in epilogue_patches.iter() {
            asm.patch_branch(ep.word_index, epilogue_pos, &PatchKind::B);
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
