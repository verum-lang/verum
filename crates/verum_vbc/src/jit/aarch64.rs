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

use super::verify::VerifiedScalarRegion;
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode, Instruction, UnaryFloatOp,
    UnaryIntOp,
};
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
}

// Callee-saved ABI frame registers + scratch registers:
const X0: u32 = 0;
const X1: u32 = 1;
const X2: u32 = 2;
const X3: u32 = 3;
const X10: u32 = 10; // scratch A
const X11: u32 = 11; // scratch B
const X12: u32 = 12; // scratch C
const X19: u32 = 19; // regs: *mut i64 (non-leaf)
const X20: u32 = 20; // fuel: *mut u64 (non-leaf)
const X21: u32 = 21; // out_val: *mut i64 (non-leaf)
const X22: u32 = 22; // deopt_pc: *mut u32 (non-leaf)
const X23: u32 = 23; // remaining fuel counter (callee-saved, only when has_backedge)
const X24: u32 = 24; // frame-alignment partner for X23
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
const COND_MI: u32 = 0x4; // N == 1 (IEEE-754 ordered < after FCMP)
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

/// Emit AArch64 native machine code and exact VBC-to-native PC map for `region`.
pub fn emit_aarch64(region: &VerifiedScalarRegion) -> EmittedAArch64 {
    let mut asm = AArch64Assembler::new();

    // Pure loopless leaf functions (!has_calls && !has_backedge) need zero
    // stack frame and zero callee-saved spills: they address `regs`/`out_val`/
    // `deopt_pc` directly via X0/X2/X3 and return inline with `RET`.
    let is_leaf = !region.has_calls && !region.has_backedge;
    let track_fuel = region.has_backedge;
    let regs_reg = if is_leaf { X0 } else { X19 };
    let out_reg = if is_leaf { X2 } else { X21 };
    let deopt_reg = if is_leaf { X3 } else { X22 };
    let frame_size: i32 = if track_fuel { 64 } else { 48 };

    if !is_leaf {
        asm.emit_stp_pre(X29, X30, SP, -frame_size);
        asm.emit_stp_off(X19, X20, SP, 16);
        asm.emit_stp_off(X21, X22, SP, 32);
        if track_fuel {
            asm.emit_stp_off(X23, X24, SP, 48);
        }
        asm.emit_mov_reg(X19, X0); // regs
        asm.emit_mov_reg(X20, X1); // fuel ptr
        asm.emit_mov_reg(X21, X2); // out_val ptr
        asm.emit_mov_reg(X22, X3); // deopt_pc ptr
        if track_fuel {
            asm.emit_ldr_x(X23, X20, 0); // x23 = *fuel (callee-saved!)
        }
    }

    let mut instr_word_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut epilogue_patches: List<EpiloguePatch> = List::new();
    let mut deopt_stubs: List<DeoptStub> = List::new();

    for item in region.instructions.iter() {
        instr_word_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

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

        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if dst != src {
                    asm.emit_ldr_x(X10, regs_reg, src.0);
                    asm.emit_str_x(X10, regs_reg, dst.0);
                }
            }
            Instruction::LoadI { dst, value } => {
                asm.emit_mov_i64(X10, *value);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadSmallI { dst, value } => {
                asm.emit_mov_i64(X10, i64::from(*value));
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadF { dst, value } => {
                asm.emit_mov_i64(X10, value.to_bits() as i64);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified LoadK constant bits");
                asm.emit_mov_i64(X10, bits);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadUnit { dst } => {
                asm.emit_movz_x(X10, 0, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::Not { dst, src } => {
                asm.emit_ldr_x(X10, regs_reg, src.0);
                asm.emit_cmp_zero(X10);
                asm.emit_cset_x(X10, COND_EQ);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::CvtIF { dst, src } => {
                asm.emit_ldr_x(X10, regs_reg, src.0);
                asm.emit_scvtf_dx(D0, X10);
                asm.emit_str_d(D0, regs_reg, dst.0);
            }
            Instruction::CvtBI { dst, src } => {
                asm.emit_ldr_x(X10, regs_reg, src.0);
                asm.emit_cmp_zero(X10);
                asm.emit_cset_x(X10, COND_NE);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::CvtFI { mode, dst, src } => {
                asm.emit_ldr_d(D0, regs_reg, src.0);
                match mode {
                    FloatToIntMode::Trunc => asm.emit_fcvtzs_xd(X10, D0),
                    FloatToIntMode::Floor => asm.emit_fcvtms_xd(X10, D0),
                    FloatToIntMode::Ceil => asm.emit_fcvtps_xd(X10, D0),
                    FloatToIntMode::Round => asm.emit_fcvtas_xd(X10, D0),
                }
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadTrue { dst } => {
                asm.emit_movz_x(X10, 1, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::LoadFalse { dst } => {
                asm.emit_movz_x(X10, 0, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::BinaryI { op, dst, a, b } => {
                asm.emit_ldr_x(X10, regs_reg, a.0);
                asm.emit_ldr_x(X11, regs_reg, b.0);
                match op {
                    BinaryIntOp::Add => asm.emit_add_x(X12, X10, X11),
                    BinaryIntOp::Sub => asm.emit_sub_x(X12, X10, X11),
                    BinaryIntOp::Mul => asm.emit_mul_x(X12, X10, X11),
                    BinaryIntOp::Div => {
                        let cbz_idx = asm.pos();
                        asm.emit(0); // patched to deopt stub if divisor == 0
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: cbz_idx,
                            branch_kind: PatchKind::Cbz(X11),
                            status: STATUS_DIVISION_BY_ZERO,
                            vbc_pc: item.pc,
                        });
                        asm.emit_sdiv_x(X12, X10, X11);
                    }
                    BinaryIntOp::Mod => {
                        let cbz_idx = asm.pos();
                        asm.emit(0); // patched to deopt stub if divisor == 0
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: cbz_idx,
                            branch_kind: PatchKind::Cbz(X11),
                            status: STATUS_DIVISION_BY_ZERO,
                            vbc_pc: item.pc,
                        });
                        asm.emit_sdiv_x(X12, X10, X11);
                        asm.emit_msub_x(X12, X12, X11, X10);
                    }
                    _ => unreachable!("verified scalar region rejected other BinaryIntOp"),
                }
                asm.emit_str_x(X12, regs_reg, dst.0);
            }
            Instruction::UnaryI { op, dst, src } => {
                asm.emit_ldr_x(X10, regs_reg, src.0);
                match op {
                    UnaryIntOp::Neg => asm.emit_neg_x(X10, X10),
                    UnaryIntOp::Abs => {
                        asm.emit_cmp_zero(X10);
                        asm.emit_csneg_x(X10, X10, X10, COND_GE);
                    }
                    UnaryIntOp::Inc => asm.emit_add_imm(X10, X10, 1),
                    UnaryIntOp::Dec => asm.emit_sub_imm(X10, X10, 1),
                }
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                asm.emit_ldr_x(X10, regs_reg, a.0);
                match op {
                    BitwiseOp::Not => asm.emit_mvn_x(X12, X10),
                    other => {
                        asm.emit_ldr_x(X11, regs_reg, b.0);
                        match other {
                            BitwiseOp::And => asm.emit_and_x(X12, X10, X11),
                            BitwiseOp::Or => asm.emit_orr_x(X12, X10, X11),
                            BitwiseOp::Xor => asm.emit_eor_x(X12, X10, X11),
                            BitwiseOp::Shl => asm.emit_lslv_x(X12, X10, X11),
                            BitwiseOp::Shr => asm.emit_asrv_x(X12, X10, X11),
                            BitwiseOp::Ushr => asm.emit_lsrv_x(X12, X10, X11),
                            BitwiseOp::Not => unreachable!(),
                        }
                    }
                }
                asm.emit_str_x(X12, regs_reg, dst.0);
            }
            Instruction::CmpI { op, dst, a, b } => {
                asm.emit_ldr_x(X10, regs_reg, a.0);
                asm.emit_ldr_x(X11, regs_reg, b.0);
                asm.emit_cmp_x(X10, X11);
                asm.emit_cset_x(X12, cmp_to_cond(*op));
                asm.emit_str_x(X12, regs_reg, dst.0);
            }
            Instruction::BinaryF { op, dst, a, b } => {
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
                asm.emit_ldr_d(D0, regs_reg, src.0);
                match op {
                    UnaryFloatOp::Neg => asm.emit_fneg_d(D1, D0),
                    UnaryFloatOp::Abs => asm.emit_fabs_d(D1, D0),
                    UnaryFloatOp::Sqrt => asm.emit_fsqrt_d(D1, D0),
                    _ => unreachable!("verified scalar region rejected UnaryFloatOp"),
                }
                asm.emit_str_d(D1, regs_reg, dst.0);
            }
            Instruction::CmpF { op, dst, a, b } => {
                asm.emit_ldr_d(D0, regs_reg, a.0);
                asm.emit_ldr_d(D1, regs_reg, b.0);
                asm.emit_fcmp_d(D0, D1);
                asm.emit_cset_x(X12, fcmp_to_cond(*op));
                asm.emit_str_x(X12, regs_reg, dst.0);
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
                asm.emit_ldr_x(X10, regs_reg, cond.0);
                if !is_backedge {
                    let b_idx = asm.pos();
                    asm.emit(0);
                    patches.push(Patch {
                        word_index: b_idx,
                        target_instr: target_idx,
                        kind: if take_on_nonzero {
                            PatchKind::Cbnz(X10)
                        } else {
                            PatchKind::Cbz(X10)
                        },
                    });
                } else {
                    // Fall-through skip over fuel check when branch is NOT taken.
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
                            PatchKind::Cbz(X10)
                        } else {
                            PatchKind::Cbnz(X10)
                        },
                    );
                }
            }
            Instruction::JmpCmp { op, a, b, .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified JmpCmp target");
                asm.emit_ldr_x(X10, regs_reg, a.0);
                asm.emit_ldr_x(X11, regs_reg, b.0);
                asm.emit_cmp_x(X10, X11);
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
                let nc = item.native_callee.expect("verified native callee");
                let callee_slots = u32::from(nc.callee_reg_count).max(u32::from(args.count)).max(1);
                let regs_bytes = (callee_slots * 8 + 15) & !15;
                let frame_bytes = regs_bytes + 16; // +16 for [out_val: i64, deopt_pc: u32]
                let out_slot = (regs_bytes / 8) as u16;
                // Only spill/reload X23 (fuel) when BOTH caller and callee use fuel.
                // Callee-saved X23 is preserved across any loopless callee automatically!
                let sync_fuel = track_fuel && nc.callee_has_backedge;
                if sync_fuel {
                    asm.emit_str_x(X23, X20, 0);
                }
                asm.emit_sub_sp_imm(frame_bytes);
                // Copy only argument slots: flow-sensitive verification proves
                // the callee never reads any unwritten register slot.
                for k in 0..u16::from(args.count) {
                    asm.emit_ldr_x(X10, regs_reg, args.start.0 + k);
                    asm.emit_str_x(X10, SP, k);
                }
                asm.emit_add_x_sp_imm(X0, 0); // x0 = callee_regs (SP)
                asm.emit_mov_reg(X1, X20); // x1 = fuel ptr
                asm.emit_add_x_sp_imm(X2, regs_bytes); // x2 = &callee_out_val
                asm.emit_add_x_sp_imm(X3, regs_bytes + 8); // x3 = &callee_deopt_pc
                asm.emit_mov_i64(X12, nc.entry_ptr as i64);
                asm.emit_blr(X12);
                // Unconditionally balance SP before checking status.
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
            }
            Instruction::Ret { value } => {
                asm.emit_ldr_x(X10, regs_reg, value.0);
                asm.emit_str_x(X10, out_reg, 0);
                if track_fuel {
                    asm.emit_str_x(X23, X20, 0);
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
        if track_fuel {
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
    }
}
