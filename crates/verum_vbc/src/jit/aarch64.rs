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
//!     int64_t  *regs,     // x0 -> x19: initialized VBC window for this entry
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

use super::JitCompileError;
use super::block_facts::{BlockFacts, CseBinOp, CseOperand};
use super::backend::{
    can_strength_reduce_div_const, compute_branch_pred_counts,
    compute_region_liveness, NativePlan, NativeTarget,
    decode_list_fill, runtime_text_args, encode_aarch64_fmov_imm8, find_fused_branch_target,
    has_math_helper_calls, is_float_fast_leaf_eligible, is_fused_cmp_dst_dead,
    is_runtime_bridge_item, jit_math_exp_f64, jit_math_ln_f64, runtime_list_text_drop_base,
    runtime_maybe_scalar_drop_base, runtime_owned_record_drop_type_id, runtime_scalar_array_type,
    signed_div_magic,
    try_match_diamond, view_fixed_len, ArmFloatBinOp, ArmFloatDepth1, ArmFloatExpr, ArmFloatLeaf,
    ArmFloatUnOp, ArmIntBinOp, ArmIntDepth1, ArmIntExpr, ArmIntLeaf, ArmIntUnOp, DiamondCmp,
    DiamondValue, LoopGprAlloc, RegionLiveness,
};
pub use super::backend::{
    EmittedCode as EmittedAArch64, PcMapEntry, STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO,
    STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN, STATUS_RUNTIME_ERROR,
};
use super::runtime_bridge::{
    jit_rt_call_native_ref_owner, jit_rt_call_native_tagged, jit_rt_clone_scalar_list,
    jit_rt_direct_method, jit_rt_drop_owned_record, jit_rt_drop_scalar_list,
    jit_rt_drop_typed_list_text, jit_rt_drop_typed_maybe_scalar, jit_rt_drop_typed_text,
    jit_rt_list_fill, jit_rt_list_op, jit_rt_list_push_grow, jit_rt_load_const, jit_rt_new_list,
    jit_rt_new_record, jit_rt_set_record_field, jit_rt_text_op, jit_rt_try_begin, jit_rt_try_end,
    pack_list_fill_meta, pack_local_view_meta, pack_pc_meta, pack_record_field_meta,
    pack_ref_call_meta, record_field_kind_tag, BRIDGE_DEOPT_AT_PC, BRIDGE_DEOPT_NEXT_PC,
    BRIDGE_ERROR,
    CTX_OFF_HAS_SLOW_GUARDS, CTX_OFF_LIST_BITS, CTX_OFF_LIST_DATA, CTX_OFF_LIST_LEN,
    CTX_OFF_LOCAL_LIST_CAPS, CTX_OFF_LOCAL_LIST_HDRS, CTX_OFF_SLOT0_BITS, CTX_OFF_SLOT0_DATA,
    CTX_OFF_SLOT0_LEN, CTX_OFF_SLOT1_BITS, CTX_OFF_SLOT1_CONST_ID, CTX_OFF_SLOT1_DATA,
    CTX_OFF_SLOT1_LEN, LIST_OP_GET, LIST_OP_LEN, TEXT_OP_BYTE_LEN, TEXT_OP_EQ, TEXT_OP_HAS_PREFIX,
};
use super::verify::{
    decode_pure_unary_math_f64, ArrayElemKind, ScalarSlotKind, VerifiedScalarRegion,
    LOCAL_OWNED_VIEW_PARAM,
};
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, FloatToIntMode, Instruction, MathSubOpcode,
    UnaryFloatOp, UnaryIntOp,
};
use crate::typed_facts::ValueRep;
use crate::types::{TypeId, TypeRef};
use crate::value::nanbox::NAN_UNIT_HEADER;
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
const X13: u32 = 13; // scratch E (used after reading inputs, before cache.clear())
const X14: u32 = 14; // scratch F (used after reading inputs, before cache.clear())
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
const FP_CACHE_REGS: [u32; 8] = [3, 4, 5, 6, 7, 16, 17, 18]; // basic-block FP cache
const FLOAT_LEAF_D_MAP: [u32; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 21, 22, 23]; // caller-saved Float fast-leaf file
const LOOP_CALLEE_FPS: [u32; 8] = [8, 9, 10, 11, 12, 13, 14, 15]; // loop-promoted Float regs
const D19: u32 = 19; // diamond then-arm FP scratch
const D20: u32 = 20; // diamond else-arm FP scratch
const D24: u32 = 24; // diamond expression temporary A (caller-saved, disjoint from FLOAT_LEAF_D_MAP)
const D25: u32 = 25; // diamond expression temporary B (caller-saved, disjoint from FLOAT_LEAF_D_MAP)

// AArch64 condition codes:
const COND_EQ: u32 = 0x0;
const COND_NE: u32 = 0x1;
const COND_HS: u32 = 0x2; // C == 1 (unsigned >=; single-branch bounds check)
const COND_LO: u32 = 0x3; // C == 0 (unsigned <)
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

#[inline]
fn flip_compare_op(op: CompareOp) -> CompareOp {
    match op {
        CompareOp::Eq => CompareOp::Eq,
        CompareOp::Ne => CompareOp::Ne,
        CompareOp::Lt => CompareOp::Gt,
        CompareOp::Le => CompareOp::Ge,
        CompareOp::Gt => CompareOp::Lt,
        CompareOp::Ge => CompareOp::Le,
    }
}

/// True iff `bits` is IEEE-754 `+0.0` or `-0.0` (both compare identically
/// against `FCMP Dn, #0.0` for all values including `±0.0` and `NaN`).
#[inline]
fn is_ieee_zero(bits: u64) -> bool {
    (bits & 0x7FFF_FFFF_FFFF_FFFF) == 0
}

enum PatchKind {
    B,
    Bl,
    BCond(u32),
    Cbz(u32),
    Cbnz(u32),
    ChildFailed, // cbnz w0, ... (JitEntryFn returns a u32)
}

struct Patch {
    word_index: usize,
    target_instr: usize,
    kind: PatchKind,
}

struct EpiloguePatch {
    word_index: usize,
}

/// Snapshot of live dirty `RegCache` entries and lazy constants that a cold
/// straight-line guard `DeoptStub` must flush to `[regs_reg, r*8]` only if the
/// guard actually triggers (zero hot-path store cost).
#[derive(Default, PartialEq, Eq)]
struct DeoptFlushState {
    // Only a failed ordinary child still has an outgoing frame to release.
    child_frame_bytes: u32,
    gprs: [(u16, u32); 7],
    gprs_len: usize,
    fps: [(u16, u32); 8],
    fps_len: usize,
    consts: List<(u16, i64)>,
}

impl DeoptFlushState {
    #[inline]
    fn is_empty(&self) -> bool {
        self.child_frame_bytes == 0
            && self.gprs_len == 0
            && self.fps_len == 0
            && self.consts.is_empty()
    }
}

struct DeoptStub {
    branch_word_index: usize,
    branch_kind: PatchKind,
    status: u32,
    vbc_pc: u32,
    flush: DeoptFlushState,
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
    fn byte_pos(&self) -> Result<u32, JitCompileError> {
        Self::byte_offset(self.pos())
    }

    fn byte_offset(words: usize) -> Result<u32, JitCompileError> {
        u32::try_from(words)
            .ok()
            .and_then(|n| n.checked_mul(4))
            .ok_or(JitCompileError::CodeTooLarge { words })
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

    /// `UBFX Xd, Xn, #51, #12` — extract IEEE-754 exponent (11 bits) + quiet-NaN
    /// bit (1 bit), ignoring sign bit 63. Equals `0xFFF` iff `(x & 0x7FF8_0000_0000_0000) == 0x7FF8_0000_0000_0000`.
    fn emit_ubfx_51_12(&mut self, rd: u32, rn: u32) {
        self.emit(0xD373_F800 | (rn << 5) | rd);
    }

    /// `LSL Xd, Xn, #shift` (`UBFM Xd, Xn, #(64-shift), #(63-shift)`, `1 <= shift <= 63`).
    fn emit_lsl_imm(&mut self, rd: u32, rn: u32, shift: u32) {
        debug_assert!((1..64).contains(&shift));
        let immr = (64 - shift) & 63;
        let imms = (63 - shift) & 63;
        self.emit(0xD340_0000 | (immr << 16) | (imms << 10) | (rn << 5) | rd);
    }

    /// `ADD Xd, Xn, Xm, LSL #shift` (`0 <= shift <= 63`).
    fn emit_add_x_lsl(&mut self, rd: u32, rn: u32, rm: u32, shift: u32) {
        debug_assert!(shift < 64);
        self.emit(0x8B00_0000 | (rm << 16) | ((shift & 63) << 10) | (rn << 5) | rd);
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

    /// `LDRB Wt, [Xn, #byte_offset]` — unsigned byte load zero-extended into `Xt`.
    fn emit_ldrb(&mut self, rt: u32, rn: u32, byte_offset: u16) {
        let imm12 = u32::from(byte_offset);
        debug_assert!(imm12 < 4096);
        self.emit(0x3940_0000 | (imm12 << 10) | (rn << 5) | rt);
    }

    /// `LDR Wt, [Xn, #word_index * 4]` — unsigned 32-bit load zero-extended into `Xt`.
    fn emit_ldr_w(&mut self, rt: u32, rn: u32, word_index: u16) {
        let imm12 = u32::from(word_index);
        debug_assert!(imm12 < 4096);
        self.emit(0xB940_0000 | (imm12 << 10) | (rn << 5) | rt);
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

    /// `FCMP Dn, #0.0` — IEEE-754 comparison against `+0.0` (exact on `-0.0` and `NaN`).
    fn emit_fcmp_d_zero(&mut self, rn: u32) {
        self.emit(0x1E60_2008 | ((rn & 0x1F) << 5));
    }

    /// `MOVI Dd, #0` — 1-instruction zero-idiom loading `+0.0` directly in FP domain.
    fn emit_movi_d_zero(&mut self, rd: u32) {
        self.emit(0x2F00_E400 | (rd & 0x1F));
    }

    /// `FMOV Dd, #imm8` — 1-instruction double-precision FP immediate load.
    fn emit_fmov_d_imm8(&mut self, rd: u32, imm8: u8) {
        self.emit(0x1E60_1000 | (u32::from(imm8) << 13) | (rd & 0x1F));
    }

    /// Load an arbitrary IEEE-754 binary64 bit pattern into `dd` using the shortest
    /// exact sequence: `MOVI Dd, #0` for `+0.0`, `FMOV Dd, #imm8` when representable,
    /// else `MOVZ/MOVK scratch_x; FMOV Dd, scratch_x`.
    fn emit_load_f64_bits(&mut self, dd: u32, bits: u64, scratch_x: u32) {
        if bits == 0 {
            self.emit_movi_d_zero(dd);
        } else if let Some(imm8) = encode_aarch64_fmov_imm8(bits) {
            self.emit_fmov_d_imm8(dd, imm8);
        } else {
            self.emit_mov_i64(scratch_x, bits as i64);
            self.emit_fmov_dx(dd, scratch_x);
        }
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

    // A VBC instruction limit is not a native branch bound. Argument
    // copies and cold spill sequences expand before the final patch pass.
    fn encode_branch(
        kind: &PatchKind,
        source_word: usize,
        target_word: usize,
    ) -> Result<u32, JitCompileError> {
        let bits = match kind {
            PatchKind::B | PatchKind::Bl => 26,
            PatchKind::BCond(_) | PatchKind::Cbz(_) | PatchKind::Cbnz(_) | PatchKind::ChildFailed => 19,
        };
        // Widen both indices before subtracting, including backward edges.
        let delta = target_word as i128 - source_word as i128;
        let span = 1_i128 << (bits - 1);
        if !(-span..span).contains(&delta) {
            return Err(JitCompileError::BranchOutOfRange {
                source_word,
                target_word,
                bits,
            });
        }
        let field = delta as u32 & ((1_u32 << bits) - 1);
        Ok(match kind {
            PatchKind::B => 0x1400_0000 | field,
            PatchKind::Bl => 0x9400_0000 | field,
            PatchKind::BCond(cond) => 0x5400_0000 | (field << 5) | (cond & 0xF),
            PatchKind::Cbz(rt) => 0xB400_0000 | (field << 5) | (rt & 0x1F),
            PatchKind::Cbnz(rt) => 0xB500_0000 | (field << 5) | (rt & 0x1F),
            PatchKind::ChildFailed => 0x3500_0000 | (field << 5),
        })
    }

    fn patch_branch(
        &mut self,
        word_index: usize,
        target_word: usize,
        kind: &PatchKind,
    ) -> Result<(), JitCompileError> {
        self.words[word_index] = Self::encode_branch(kind, word_index, target_word)?;
        Ok(())
    }
}

/// One native entry for a bounded sequence of pure readers. Keep the common
/// register window, fuel, exit PC and view table in callee-saved registers.
/// Child results live beyond the scratch registers and remain unpublished
/// until all calls succeed. Any child exit discards the entire private window.
#[cfg(any(test, target_arch = "aarch64"))]
pub(super) fn emit_borrowed_group(
    readers: &[super::borrowed_run::Reader],
    window: super::borrowed_run::ReaderWindow,
) -> Result<List<u8>, JitCompileError> {
    emit_reader_chain(readers, window, None)
}

/// The first child commits independently. Scratch above the common window
/// holds phase, raw A, remaining fuel A, raw B and then the typed SSA lanes.
#[cfg(any(test, target_arch = "aarch64"))]
pub(super) fn emit_reader_pair(
    readers: &[super::borrowed_run::Reader],
    window: super::borrowed_run::ReaderWindow,
    gate: &super::borrowed_run::PairGate,
) -> Result<List<u8>, JitCompileError> {
    if readers.len() != 2 || readers.iter().any(|r| r.view_start != 0) {
        return Err(invalid_reader_gate());
    }
    emit_reader_chain(readers, window, Some(gate))
}

#[cfg(any(test, target_arch = "aarch64"))]
fn invalid_reader_gate() -> JitCompileError {
    JitCompileError::Rejected(super::verify::JitRejectReason::UnsupportedInstruction {
        pc: 0,
        detail: "invalid linked reader gate".into(),
    })
}

#[cfg(any(test, target_arch = "aarch64"))]
fn emit_reader_chain(
    readers: &[super::borrowed_run::Reader],
    window: super::borrowed_run::ReaderWindow,
    gate: verum_common::Maybe<&super::borrowed_run::PairGate>,
) -> Result<List<u8>, JitCompileError> {
    let mut asm = AArch64Assembler::new();
    let suffix = gate.is_some_and(|g| g.suffix);
    let frame = if suffix { 64 } else { 48 };
    asm.emit_stp_pre(X29, X30, SP, -frame);
    asm.emit_add_x_sp_imm(X29, 0);
    asm.emit_stp_off(X19, X20, SP, 16);
    asm.emit_stp_off(X21, X22, SP, 32);
    if suffix {
        // The seventh argument belongs to the wrapper. Neither reader
        // receives it, and A can freely clobber the incoming X6.
        asm.emit_str_x(X6, SP, 6); // [sp, #48]
    }
    asm.emit_mov_reg(X19, X0);
    asm.emit_mov_reg(X20, X1);
    asm.emit_mov_reg(X21, X4);
    asm.emit_mov_reg(X22, X3);
    let mut stops = List::new();
    let width = window.registers() as u16;
    if gate.is_some() {
        asm.emit_str_x(31, X19, width); // phase zero even on reused scratch
    }
    for (index, reader) in readers.iter().enumerate() {
        // The sole view parameter is represented by a zero register.
        asm.emit_str_x(31, X19, 0);
        asm.emit_mov_reg(X0, X19);
        asm.emit_mov_reg(X1, X20);
        let result = if gate.is_some() { 1 + 2 * index } else { index };
        asm.emit_add_imm(X2, X19, (u32::from(width) + result as u32) * 8);
        asm.emit_mov_reg(X3, X22);
        asm.emit_add_imm(X4, X21, u32::from(reader.view_start) * 16);
        asm.emit_movz_x(X5, 0, 0);
        asm.emit_movz_x(X6, 0, 0);
        asm.emit_mov_i64(X12, reader.entry_ptr as i64);
        asm.emit_blr(X12);
        if index + 1 != readers.len() {
            stops.push((asm.pos(), PatchKind::ChildFailed));
            asm.emit(0);
            if let Some(gate) = gate {
                emit_reader_gate(&mut asm, width, gate, &mut stops)?;
            }
        }
    }
    for (stop, kind) in stops {
        asm.patch_branch(stop, asm.pos(), &kind)?;
    }
    asm.emit_ldp_off(X21, X22, SP, 32);
    asm.emit_ldp_off(X19, X20, SP, 16);
    asm.emit_ldp_post(X29, X30, SP, frame);
    asm.emit_ret();
    let mut code = List::with_capacity(asm.byte_pos()? as usize);
    for &word in &asm.words {
        code.extend_from_slice(&word.to_le_bytes());
    }
    Ok(code)
}

// The linker checks types, predecessor indices and total scratch width.
// W0 still holds A's normal status on every early exit. No live VM storage
// is changed here. Even a late B fault preserves all words above its frame.
#[cfg(any(test, target_arch = "aarch64"))]
fn emit_reader_gate(
    asm: &mut AArch64Assembler,
    width: u16,
    gate: &super::borrowed_run::PairGate,
    stops: &mut List<(usize, PatchKind)>,
) -> Result<(), JitCompileError> {
    use super::borrowed_run::GateOp;
    use crate::instruction::Opcode;

    let lane = |id: u8| width + 4 + u16::from(id);
    let mut ordered = |asm: &mut AArch64Assembler, reg| {
        asm.emit_fcmp_d(reg, reg);
        stops.push((asm.pos(), PatchKind::BCond(0x6))); // VS iff unordered
        asm.emit(0);
    };
    asm.emit_ldr_x(X9, X20, 0);
    asm.emit_str_x(X9, X19, width + 2);
    asm.emit_movz_x(X9, 1, 0);
    asm.emit_str_x(X9, X19, width);
    asm.emit_ldr_d(D19, X19, width + 1);
    ordered(asm, D19);
    for (i, &op) in gate.ops.iter().enumerate() {
        let dst = width + 4 + i as u16;
        match op {
            GateOp::Input => asm.emit_str_d(D19, X19, dst),
            GateOp::Unit => asm.emit_str_x(31, X19, dst),
            GateOp::Float(bits) => {
                asm.emit_load_f64_bits(D0, bits, X9);
                if f64::from_bits(bits).is_nan() {
                    ordered(asm, D0);
                }
                asm.emit_str_d(D0, X19, dst);
            }
            GateOp::Binary(op, a, b) => {
                asm.emit_ldr_d(D0, X19, lane(a));
                asm.emit_ldr_d(D1, X19, lane(b));
                match op {
                    Opcode::AddF => asm.emit_fadd_d(D0, D0, D1),
                    Opcode::SubF => asm.emit_fsub_d(D0, D0, D1),
                    Opcode::MulF => asm.emit_fmul_d(D0, D0, D1),
                    _ => return Err(invalid_reader_gate()),
                }
                ordered(asm, D0);
                asm.emit_str_d(D0, X19, dst);
            }
            GateOp::Unary(op, a) => {
                asm.emit_ldr_d(D0, X19, lane(a));
                match op {
                    UnaryFloatOp::Abs => asm.emit_fabs_d(D0, D0),
                    UnaryFloatOp::Neg => asm.emit_fneg_d(D0, D0),
                    _ => return Err(invalid_reader_gate()),
                }
                // Abs and Neg only change the sign of an ordered input.
                asm.emit_str_d(D0, X19, dst);
            }
            GateOp::Compare(op, a, b) => {
                asm.emit_ldr_d(D0, X19, lane(a));
                asm.emit_ldr_d(D1, X19, lane(b));
                asm.emit_fcmp_d(D0, D1);
                asm.emit_cset_x(X9, fcmp_to_cond(op));
                asm.emit_str_x(X9, X19, dst);
            }
        }
    }
    asm.emit_ldr_x(X9, X19, lane(gate.test));
    let skip = if gate.required {
        PatchKind::Cbz(X9)
    } else {
        PatchKind::Cbnz(X9)
    };
    stops.push((asm.pos(), skip));
    asm.emit(0);
    if gate.suffix {
        // The predicate selected B. An unavailable suffix leaves its Ref
        // unpaid, with A and the complete edge available for publication.
        asm.emit_movz_x(X9, 3, 0);
        asm.emit_str_x(X9, X19, width);
        asm.emit_ldr_x(X0, SP, 6);
        let resolve: unsafe extern "C" fn(*mut core::ffi::c_void) -> u32 =
            super::borrowed_run::resolve_suffix;
        asm.emit_mov_i64(X12, resolve as *const () as usize as i64);
        asm.emit_blr(X12);
        asm.emit(0x7100_041f); // cmp w0, #1 (the high half of X0 is unspecified)
        asm.emit_movz_x(X0, 0, 0); // normal return, preserving NZCV
        stops.push((asm.pos(), PatchKind::BCond(COND_NE)));
        asm.emit(0);
    }
    asm.emit_mov_i64(X9, super::NATIVE_FUEL as i64);
    asm.emit_str_x(X9, X20, 0);
    asm.emit_movz_x(X9, 2, 0);
    asm.emit_str_x(X9, X19, width);
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/interpreter/paired_arm.rs"]
mod paired_arm;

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

/// Strength-reduce constant 64-bit integer multiplication when cheaper than
/// materializing the constant + `MUL` (covers `0, 1, -1, 2^k, 3, 5, 7, 9`,
/// including `Density7`'s `i * 7` and `j * 7`). Uses at most `X12` as scratch.
fn try_emit_mul_const_x(asm: &mut AArch64Assembler, rd: u32, ra: u32, c: i64) -> bool {
    debug_assert!(ra != X12);
    match c {
        0 => {
            asm.emit_movz_x(rd, 0, 0);
            true
        }
        1 => {
            if rd != ra {
                asm.emit_mov_reg(rd, ra);
            }
            true
        }
        -1 => {
            asm.emit_neg_x(rd, ra);
            true
        }
        3 => {
            asm.emit_add_x_lsl(rd, ra, ra, 1);
            true
        }
        5 => {
            asm.emit_add_x_lsl(rd, ra, ra, 2);
            true
        }
        7 => {
            asm.emit_lsl_imm(X12, ra, 3);
            asm.emit_sub_x(rd, X12, ra);
            true
        }
        9 => {
            asm.emit_add_x_lsl(rd, ra, ra, 3);
            true
        }
        v if v > 0 && (v as u64).is_power_of_two() => {
            asm.emit_lsl_imm(rd, ra, v.trailing_zeros());
            true
        }
        _ => false,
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

    /// Reload any pinned callee-saved GPR holding `views[view_idx].data` or
    /// `views[view_idx].len` after a `LocalOwned` mutator (`NewList`, slow
    /// `ListPush`, `DropTyped`).
    #[inline]
    fn reload_view(&self, asm: &mut AArch64Assembler, view_idx: u8) {
        if let Some(hw) = self.view_data_reg(view_idx) {
            asm.emit_ldr_x(hw, X24, u16::from(view_idx) * 2);
        }
        if let Some(hw) = self.view_len_reg(view_idx) {
            asm.emit_ldr_x(hw, X24, u16::from(view_idx) * 2 + 1);
        }
    }
}

/// Basic-block GPR (`CACHE_REGS`, 7 slots) + FP (`FP_CACHE_REGS`, 8 slots)
/// register cache with deopt-aware store elision (`dirty` + spill-on-eviction +
/// cold guard-stub materialization), O(1) epoch-based `clear()`, local value
/// numbering & CSE (`Add`/`Sub`/`Mul`, `GetE`, `GetF`), redundant bounds-check
/// elimination, FP-constant reuse, whole-region callee-saved promoted registers
/// (`X25..X28`, `D8..D15`), and lazy constant folding.
struct RegCache {
    slots: [Option<(u16, u32, bool)>; 7],
    next_evict: usize,
    fp_slots: [Option<(u16, u32, bool)>; 8],
    fp_next_evict: usize,
    epoch: u32,
    const_epoch: [u32; 256],
    const_vals: [i64; 256],
    const_dirty_epoch: [u32; 256],
    dirty_const_regs: List<u16>,
    fp_const_epoch: [u32; 256],
    fp_const_vals: [u64; 256],
    fp_const_dirty_epoch: [u32; 256],
    dirty_fp_const_regs: List<u16>,
    facts: BlockFacts<u32>,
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
            epoch: 1,
            const_epoch: [0; 256],
            const_vals: [0; 256],
            const_dirty_epoch: [0; 256],
            dirty_const_regs: List::new(),
            fp_const_epoch: [0; 256],
            fp_const_vals: [0; 256],
            fp_const_dirty_epoch: [0; 256],
            dirty_fp_const_regs: List::new(),
            facts: BlockFacts::default(),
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
    fn cse_operand(&mut self, vbc_reg: u16) -> CseOperand {
        if let Some(c) = self.known_const_val(vbc_reg) {
            CseOperand::Const(c)
        } else {
            CseOperand::Vn(self.facts.vn_of(vbc_reg))
        }
    }

    #[inline]
    fn finish_int_store(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        dst: u16,
        hw: u32,
        need_mem: bool,
    ) {
        if self.is_promoted_int(dst) {
            return;
        }
        if need_mem {
            asm.emit_str_x(hw, regs_reg, dst);
            for s in &mut self.slots {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = false;
                }
            }
        } else {
            let mut marked = false;
            for s in &mut self.slots {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = true;
                    marked = true;
                }
            }
            if !marked {
                asm.emit_str_x(hw, regs_reg, dst);
            }
        }
    }

    #[inline]
    fn finish_float_d_store(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        dst: u16,
        d_hw: u32,
        need_mem: bool,
    ) {
        if self.is_promoted_float(dst) {
            return;
        }
        if need_mem {
            asm.emit_str_d(d_hw, regs_reg, dst);
            for s in &mut self.fp_slots {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = false;
                }
            }
        } else {
            let mut marked = false;
            for s in &mut self.fp_slots {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = true;
                    marked = true;
                }
            }
            if !marked {
                asm.emit_str_d(d_hw, regs_reg, dst);
            }
        }
    }

    #[inline]
    fn finish_float_x_store(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        dst: u16,
        x_hw: u32,
        need_mem: bool,
    ) {
        if self.is_promoted_float(dst) {
            return;
        }
        if need_mem {
            asm.emit_str_x(x_hw, regs_reg, dst);
            for s in &mut self.fp_slots {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = false;
                }
            }
        } else {
            let mut marked = false;
            for s in &mut self.fp_slots {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = true;
                    marked = true;
                }
            }
            if !marked {
                asm.emit_str_x(x_hw, regs_reg, dst);
            }
        }
    }

    #[inline]
    fn can_bind_lazy_const(&self, dst: u16) -> bool {
        usize::from(dst) < self.const_epoch.len() && !self.is_promoted_int(dst)
    }

    #[inline]
    fn can_bind_lazy_fp_const(&self, dst: u16) -> bool {
        usize::from(dst) < self.fp_const_epoch.len() && !self.is_promoted_float(dst)
    }

    #[inline]
    fn set_known_const(&mut self, dst: u16, val: Option<i64>) {
        let idx = usize::from(dst);
        if idx < self.const_epoch.len() {
            match val {
                Some(v) => {
                    self.const_epoch[idx] = self.epoch;
                    self.const_vals[idx] = v;
                }
                None => {
                    self.const_epoch[idx] = 0;
                }
            }
            self.const_dirty_epoch[idx] = 0;
        }
    }

    #[inline]
    fn set_fp_const(&mut self, dst: u16, bits: Option<u64>) {
        let idx = usize::from(dst);
        if idx < self.fp_const_epoch.len() {
            match bits {
                Some(b) => {
                    self.fp_const_epoch[idx] = self.epoch;
                    self.fp_const_vals[idx] = b;
                }
                None => {
                    self.fp_const_epoch[idx] = 0;
                }
            }
            self.fp_const_dirty_epoch[idx] = 0;
        }
    }

    fn bind_lazy_const(&mut self, dst: u16, val: i64) {
        debug_assert!(self.can_bind_lazy_const(dst));
        self.invalidate(dst);
        let idx = usize::from(dst);
        self.const_epoch[idx] = self.epoch;
        self.const_vals[idx] = val;
        self.const_dirty_epoch[idx] = self.epoch;
        if !self.dirty_const_regs.contains(&dst) {
            self.dirty_const_regs.push(dst);
        }
    }

    fn bind_lazy_fp_const(&mut self, dst: u16, bits: u64) {
        debug_assert!(self.can_bind_lazy_fp_const(dst));
        self.invalidate(dst);
        let idx = usize::from(dst);
        self.fp_const_epoch[idx] = self.epoch;
        self.fp_const_vals[idx] = bits;
        self.fp_const_dirty_epoch[idx] = self.epoch;
        if !self.dirty_fp_const_regs.contains(&dst) {
            self.dirty_fp_const_regs.push(dst);
        }
    }

    fn clear(&mut self) {
        self.slots = [None; 7];
        self.fp_slots = [None; 8];
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            self.const_epoch = [0; 256];
            self.const_dirty_epoch = [0; 256];
            self.fp_const_epoch = [0; 256];
            self.fp_const_dirty_epoch = [0; 256];
        }
        self.dirty_const_regs.clear();
        self.dirty_fp_const_regs.clear();
        self.facts.clear();
    }

    fn invalidate_int_slot_only(&mut self, vbc_reg: u16) {
        let idx = usize::from(vbc_reg);
        if idx < self.const_epoch.len() {
            self.const_epoch[idx] = 0;
            self.const_dirty_epoch[idx] = 0;
        }
        for s in &mut self.slots {
            if s.is_some_and(|(r, _, _)| r == vbc_reg) {
                *s = None;
            }
        }
    }

    fn invalidate_float_slot_only(&mut self, vbc_reg: u16) {
        let idx = usize::from(vbc_reg);
        if idx < self.fp_const_epoch.len() {
            self.fp_const_epoch[idx] = 0;
            self.fp_const_dirty_epoch[idx] = 0;
        }
        for s in &mut self.fp_slots {
            if s.is_some_and(|(r, _, _)| r == vbc_reg) {
                *s = None;
            }
        }
    }

    fn invalidate(&mut self, vbc_reg: u16) {
        self.invalidate_int_slot_only(vbc_reg);
        self.invalidate_float_slot_only(vbc_reg);
        self.facts.set_reg_vn(vbc_reg, 0);
    }

    #[inline]
    fn known_const_val(&self, vbc_reg: u16) -> Option<i64> {
        let idx = usize::from(vbc_reg);
        (idx < self.const_epoch.len() && self.const_epoch[idx] == self.epoch)
            .then(|| self.const_vals[idx])
    }

    #[inline]
    fn known_fp_const_bits(&self, vbc_reg: u16) -> Option<u64> {
        let idx = usize::from(vbc_reg);
        (idx < self.fp_const_epoch.len() && self.fp_const_epoch[idx] == self.epoch)
            .then(|| self.fp_const_vals[idx])
    }

    #[inline]
    fn find_fp_const_hw(&self, bits: u64) -> Option<u32> {
        for &(r, dhw, _) in self.fp_slots.iter().flatten() {
            if self.known_fp_const_bits(r) == Some(bits) {
                return Some(dhw);
            }
        }
        for &(r, dhw) in &self.promoted_floats[..self.promoted_floats_len] {
            if self.known_fp_const_bits(r) == Some(bits) {
                return Some(dhw);
            }
        }
        None
    }

    /// Snapshot every live dirty cached GPR, cached FP, and lazy constant that
    /// must be flushed to `[regs_reg, r*8]` if a straight-line deopt guard at
    /// `resume_idx` actually fires.
    fn snapshot_dirty_for_deopt(
        &self,
        liveness: &RegionLiveness,
        resume_idx: usize,
    ) -> DeoptFlushState {
        let mut out = DeoptFlushState::default();
        for &(r, hw, dirty) in self.slots.iter().flatten() {
            if dirty && liveness.is_live_in(resume_idx, r) {
                out.gprs[out.gprs_len] = (r, hw);
                out.gprs_len += 1;
            }
        }
        for &(r, dhw, dirty) in self.fp_slots.iter().flatten() {
            if dirty && liveness.is_live_in(resume_idx, r) {
                out.fps[out.fps_len] = (r, dhw);
                out.fps_len += 1;
            }
        }
        for &r in self.dirty_const_regs.iter() {
            let idx = usize::from(r);
            if idx < self.const_dirty_epoch.len()
                && self.const_dirty_epoch[idx] == self.epoch
                && liveness.is_live_in(resume_idx, r)
            {
                out.consts.push((r, self.const_vals[idx]));
            }
        }
        for &r in self.dirty_fp_const_regs.iter() {
            let idx = usize::from(r);
            if idx < self.fp_const_dirty_epoch.len()
                && self.fp_const_dirty_epoch[idx] == self.epoch
                && liveness.is_live_in(resume_idx, r)
            {
                out.consts.push((r, self.fp_const_vals[idx] as i64));
            }
        }
        out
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
            .find_map(|&(r, hw, _)| (r == vbc_reg).then_some(hw))
    }

    fn find_fp_hw(&self, vbc_reg: u16) -> Option<u32> {
        if let Some(hw) = self.find_promoted_float(vbc_reg) {
            return Some(hw);
        }
        self.fp_slots
            .iter()
            .flatten()
            .find_map(|&(r, hw, _)| (r == vbc_reg).then_some(hw))
    }

    /// Read-only integer/bool register read (never mutates cache slots; used in diamonds).
    fn read_int_ro(
        &self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        vbc_reg: u16,
        scratch: u32,
    ) -> u32 {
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

    /// Return a register holding the current integer/bool value of `vbc_reg`
    /// (zero memory loads when promoted, cached, or constant; populates an
    /// empty non-CSE `CACHE_REGS` slot on miss without evicting live entries).
    fn read_int(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        vbc_reg: u16,
        scratch: u32,
    ) -> u32 {
        if let Some(hw) = self.find_hw(vbc_reg) {
            return hw;
        }
        if let Some(c) = self.known_const_val(vbc_reg) {
            asm.emit_mov_i64(scratch, c);
            return scratch;
        }
        for (i, &hw) in CACHE_REGS.iter().enumerate() {
            if self.slots[i].is_none() && !self.facts.is_gpr_in_cse(hw) {
                asm.emit_ldr_x(hw, regs_reg, vbc_reg);
                self.facts.invalidate_cse_gpr(hw);
                self.slots[i] = Some((vbc_reg, hw, false));
                return hw;
            }
        }
        for (i, &hw) in CACHE_REGS.iter().enumerate() {
            if self.slots[i].is_none() {
                asm.emit_ldr_x(hw, regs_reg, vbc_reg);
                self.facts.invalidate_cse_gpr(hw);
                self.slots[i] = Some((vbc_reg, hw, false));
                return hw;
            }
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
        if let Some(bits) = self.known_fp_const_bits(vbc_reg) {
            asm.emit_load_f64_bits(scratch_d, bits, X11);
            return scratch_d;
        }
        asm.emit_ldr_d(scratch_d, regs_reg, vbc_reg);
        scratch_d
    }

    /// Read a Float VBC register, populating an `FP_CACHE_REGS` slot on miss
    /// (spilling any live dirty victim before reuse, never evicting `avoid_d`).
    fn read_float_cached(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        cur_idx: usize,
        vbc_reg: u16,
        avoid_d: u32,
    ) -> u32 {
        if let Some(hw) = self.find_fp_hw(vbc_reg) {
            return hw;
        }
        let fp_const = self.known_fp_const_bits(vbc_reg);
        let idx = usize::from(vbc_reg);
        let was_const_dirty =
            idx < self.fp_const_dirty_epoch.len() && self.fp_const_dirty_epoch[idx] == self.epoch;
        self.invalidate_int_slot_only(vbc_reg);
        let d_hw = self.pick_fp_slot(asm, regs_reg, liveness, cur_idx, vbc_reg, avoid_d, 31);
        if let Some(bits) = fp_const {
            asm.emit_load_f64_bits(d_hw, bits, X10);
            if was_const_dirty {
                self.fp_const_dirty_epoch[idx] = 0;
                for s in &mut self.fp_slots {
                    if let Some((r, _, dirty)) = s
                        && *r == vbc_reg
                    {
                        *dirty = true;
                    }
                }
            }
        } else {
            asm.emit_ldr_d(d_hw, regs_reg, vbc_reg);
        }
        d_hw
    }

    /// Pick a GPR cache register for writing `dst` without clobbering `avoid_a`/`avoid_b`.
    /// Spills any live dirty victim to `[regs_reg, old_r*8]` before overwriting,
    /// purges CSE entries referencing the chosen hardware register, and resets
    /// `known_const[dst]` / `reg_vn[dst]`.
    #[allow(clippy::too_many_arguments)]
    fn alloc_dst(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        avoid_a: u32,
        avoid_b: u32,
    ) -> u32 {
        self.invalidate_float_slot_only(dst);
        self.set_known_const(dst, None);
        self.facts.set_reg_vn(dst, 0);
        if let Some(hw) = self.find_promoted_int(dst) {
            self.facts.invalidate_cse_gpr(hw);
            return hw;
        }
        for s in &mut self.slots {
            if let Some((r, hw, dirty)) = s
                && *r == dst
            {
                let h = *hw;
                if h != avoid_a && h != avoid_b {
                    *dirty = false;
                    self.facts.invalidate_cse_gpr(h);
                    return h;
                }
                *s = None;
            }
        }

        // Priority 1: empty slot not referenced by CSE; 2: any empty slot;
        // 3: dead slot not in CSE; 4: any dead slot; 5: clean slot; 6: dirty slot.
        let mut chosen: Option<usize> = None;
        for pass in 0..4u8 {
            for i in 0..CACHE_REGS.len() {
                let hw = CACHE_REGS[i];
                if hw == avoid_a || hw == avoid_b {
                    continue;
                }
                let ok = match (pass, self.slots[i]) {
                    (0, None) => !self.facts.is_gpr_in_cse(hw),
                    (1, None) => true,
                    (2, Some((r, _, _))) => {
                        !liveness.is_live_in(cur_idx, r) && !self.facts.is_gpr_in_cse(hw)
                    }
                    (3, Some((r, _, _))) => !liveness.is_live_in(cur_idx, r),
                    _ => false,
                };
                if ok {
                    chosen = Some(i);
                    break;
                }
            }
            if chosen.is_some() {
                break;
            }
        }
        if chosen.is_none() {
            for pass in 0..2u8 {
                for step in 0..CACHE_REGS.len() {
                    let i = (self.next_evict + step) % CACHE_REGS.len();
                    let hw = CACHE_REGS[i];
                    if hw == avoid_a || hw == avoid_b {
                        continue;
                    }
                    if pass == 0 && self.slots[i].is_some_and(|(_, _, d)| d) {
                        continue;
                    }
                    self.next_evict = (i + 1) % CACHE_REGS.len();
                    chosen = Some(i);
                    break;
                }
                if chosen.is_some() {
                    break;
                }
            }
        }
        let idx = chosen.unwrap_or(0);
        if let Some((old_r, old_hw, true)) = self.slots[idx]
            && liveness.is_live_in(cur_idx, old_r)
        {
            asm.emit_str_x(old_hw, regs_reg, old_r);
        }
        let hw = CACHE_REGS[idx];
        self.facts.invalidate_cse_gpr(hw);
        self.slots[idx] = Some((dst, hw, false));
        hw
    }

    #[allow(clippy::too_many_arguments)]
    fn pick_fp_slot(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        avoid_a: u32,
        avoid_b: u32,
    ) -> u32 {
        if let Some(hw) = self.find_promoted_float(dst) {
            self.facts.invalidate_cse_fp(hw);
            return hw;
        }
        for s in &mut self.fp_slots {
            if let Some((r, hw, dirty)) = s
                && *r == dst
            {
                let h = *hw;
                if h != avoid_a && h != avoid_b {
                    *dirty = false;
                    self.facts.invalidate_cse_fp(h);
                    return h;
                }
                *s = None;
            }
        }

        let mut chosen: Option<usize> = None;
        for pass in 0..4u8 {
            for i in 0..FP_CACHE_REGS.len() {
                let hw = FP_CACHE_REGS[i];
                if hw == avoid_a || hw == avoid_b {
                    continue;
                }
                let ok = match (pass, self.fp_slots[i]) {
                    (0, None) => !self.facts.is_fp_in_cse(hw),
                    (1, None) => true,
                    (2, Some((r, _, _))) => {
                        !liveness.is_live_in(cur_idx, r) && !self.facts.is_fp_in_cse(hw)
                    }
                    (3, Some((r, _, _))) => !liveness.is_live_in(cur_idx, r),
                    _ => false,
                };
                if ok {
                    chosen = Some(i);
                    break;
                }
            }
            if chosen.is_some() {
                break;
            }
        }
        if chosen.is_none() {
            for pass in 0..2u8 {
                for step in 0..FP_CACHE_REGS.len() {
                    let i = (self.fp_next_evict + step) & 7;
                    let hw = FP_CACHE_REGS[i];
                    if hw == avoid_a || hw == avoid_b {
                        continue;
                    }
                    if pass == 0 && self.fp_slots[i].is_some_and(|(_, _, d)| d) {
                        continue;
                    }
                    self.fp_next_evict = (i + 1) & 7;
                    chosen = Some(i);
                    break;
                }
                if chosen.is_some() {
                    break;
                }
            }
        }
        let idx = chosen.unwrap_or(0);
        if let Some((old_r, old_hw, true)) = self.fp_slots[idx]
            && liveness.is_live_in(cur_idx, old_r)
        {
            asm.emit_str_d(old_hw, regs_reg, old_r);
        }
        let hw = FP_CACHE_REGS[idx];
        self.facts.invalidate_cse_fp(hw);
        self.fp_slots[idx] = Some((dst, hw, false));
        hw
    }

    /// Pick an FP cache register for writing `dst`, invalidating any stale GPR
    /// or FP-constant binding.
    #[allow(clippy::too_many_arguments)]
    fn alloc_float_dst(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        avoid_a: u32,
        avoid_b: u32,
    ) -> u32 {
        self.invalidate_int_slot_only(dst);
        self.set_fp_const(dst, None);
        self.facts.set_reg_vn(dst, 0);
        self.pick_fp_slot(asm, regs_reg, liveness, cur_idx, dst, avoid_a, avoid_b)
    }

    /// Load an IEEE-754 f64 constant into `dst`, exploiting lazy `±0.0` elision,
    /// basic-block FP-constant reuse, `MOVI Dd, #0`, and `FMOV Dd, #imm8`.
    #[allow(clippy::too_many_arguments)]
    fn emit_load_float_const(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        bits: u64,
        need_mem: bool,
    ) {
        if is_ieee_zero(bits) && !need_mem && self.can_bind_lazy_fp_const(dst) {
            self.bind_lazy_fp_const(dst, bits);
            return;
        }
        if let Some(hit_dhw) = self.find_fp_const_hw(bits) {
            if self.find_fp_hw(dst) == Some(hit_dhw) {
                self.invalidate_int_slot_only(dst);
                self.set_fp_const(dst, Some(bits));
                self.finish_float_d_store(asm, regs_reg, dst, hit_dhw, need_mem);
                return;
            }
            if bits != 0 && encode_aarch64_fmov_imm8(bits).is_none() {
                let dd = self.alloc_float_dst(asm, regs_reg, liveness, cur_idx, dst, hit_dhw, 31);
                if dd != hit_dhw {
                    asm.emit_fmov_d(dd, hit_dhw);
                }
                self.finish_float_d_store(asm, regs_reg, dst, dd, need_mem);
                self.set_fp_const(dst, Some(bits));
                return;
            }
        }
        let dd = self.alloc_float_dst(asm, regs_reg, liveness, cur_idx, dst, 31, 31);
        asm.emit_load_f64_bits(dd, bits, X10);
        self.finish_float_d_store(asm, regs_reg, dst, dd, need_mem);
        self.set_fp_const(dst, Some(bits));
    }

    /// Zero-instruction register-slot rename when `src` dies at `cur_idx`
    /// (preserving CSE entries pointing to `hw` since its bits are unchanged).
    #[allow(clippy::too_many_arguments)]
    fn try_rename_dead_int_slot(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        src: u16,
        need_mem: bool,
    ) -> bool {
        if self.is_promoted_int(src) || self.is_promoted_int(dst) {
            return false;
        }
        if cur_idx + 1 >= region_len || liveness.is_live_in(cur_idx + 1, src) {
            return false;
        }
        let Some(slot_i) = self
            .slots
            .iter()
            .position(|s| s.is_some_and(|(r, _, _)| r == src))
        else {
            return false;
        };
        let hw = self.slots[slot_i].unwrap().1;
        let src_vn = self.facts.vn_of(src);
        let cval = self.known_const_val(src);
        self.invalidate_float_slot_only(dst);
        self.invalidate_int_slot_only(dst);
        self.slots[slot_i] = Some((dst, hw, false));
        self.finish_int_store(asm, regs_reg, dst, hw, need_mem);
        self.set_known_const(dst, cval);
        self.facts.set_reg_vn(dst, src_vn);
        self.set_known_const(src, None);
        self.facts.set_reg_vn(src, 0);
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn try_rename_dead_fp_slot(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        src: u16,
        need_mem: bool,
    ) -> bool {
        if self.is_promoted_float(src) || self.is_promoted_float(dst) {
            return false;
        }
        if cur_idx + 1 >= region_len || liveness.is_live_in(cur_idx + 1, src) {
            return false;
        }
        let Some(slot_i) = self
            .fp_slots
            .iter()
            .position(|s| s.is_some_and(|(r, _, _)| r == src))
        else {
            return false;
        };
        let dhw = self.fp_slots[slot_i].unwrap().1;
        let src_vn = self.facts.vn_of(src);
        let fp_const = self.known_fp_const_bits(src);
        self.invalidate_int_slot_only(dst);
        self.invalidate_float_slot_only(dst);
        self.fp_slots[slot_i] = Some((dst, dhw, false));
        self.finish_float_d_store(asm, regs_reg, dst, dhw, need_mem);
        self.set_fp_const(dst, fp_const);
        self.facts.set_reg_vn(dst, src_vn);
        self.set_fp_const(src, None);
        self.facts.set_reg_vn(src, 0);
        true
    }

    /// Lower an integer CSE hit whose value already sits in `hit_hw` with VN `res_vn`.
    #[allow(clippy::too_many_arguments)]
    fn emit_int_cse_hit(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        hit_hw: u32,
        res_vn: u32,
        need_mem: bool,
    ) {
        if self.find_hw(dst) == Some(hit_hw) {
            self.invalidate_float_slot_only(dst);
            self.set_known_const(dst, None);
            self.facts.set_reg_vn(dst, res_vn);
            self.finish_int_store(asm, regs_reg, dst, hit_hw, need_mem);
            return;
        }
        if !self.is_promoted_int(dst)
            && let Some(slot_i) = CACHE_REGS.iter().position(|&r| r == hit_hw)
        {
            let can_claim = match self.slots[slot_i] {
                None => true,
                Some((old_r, _, _)) => {
                    cur_idx + 1 < region_len && !liveness.is_live_in(cur_idx + 1, old_r)
                }
            };
            if can_claim {
                if let Some((old_r, _, _)) = self.slots[slot_i] {
                    self.set_known_const(old_r, None);
                    self.facts.set_reg_vn(old_r, 0);
                }
                self.invalidate_float_slot_only(dst);
                self.invalidate_int_slot_only(dst);
                self.slots[slot_i] = Some((dst, hit_hw, false));
                self.finish_int_store(asm, regs_reg, dst, hit_hw, need_mem);
                self.facts.set_reg_vn(dst, res_vn);
                return;
            }
        }
        let rd = self.alloc_dst(asm, regs_reg, liveness, cur_idx, dst, hit_hw, 31);
        if rd != hit_hw {
            asm.emit_mov_reg(rd, hit_hw);
        }
        self.finish_int_store(asm, regs_reg, dst, rd, need_mem);
        self.facts.set_reg_vn(dst, res_vn);
    }

    /// Lower a Float CSE hit whose value already sits in `hit_dhw` with VN `res_vn`.
    #[allow(clippy::too_many_arguments)]
    fn emit_float_cse_hit(
        &mut self,
        asm: &mut AArch64Assembler,
        regs_reg: u32,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        hit_dhw: u32,
        res_vn: u32,
        need_mem: bool,
    ) {
        if self.find_fp_hw(dst) == Some(hit_dhw) {
            self.invalidate_int_slot_only(dst);
            self.set_fp_const(dst, None);
            self.facts.set_reg_vn(dst, res_vn);
            self.finish_float_d_store(asm, regs_reg, dst, hit_dhw, need_mem);
            return;
        }
        if !self.is_promoted_float(dst)
            && let Some(slot_i) = FP_CACHE_REGS.iter().position(|&r| r == hit_dhw)
        {
            let can_claim = match self.fp_slots[slot_i] {
                None => true,
                Some((old_r, _, _)) => {
                    cur_idx + 1 < region_len && !liveness.is_live_in(cur_idx + 1, old_r)
                }
            };
            if can_claim {
                if let Some((old_r, _, _)) = self.fp_slots[slot_i] {
                    self.set_fp_const(old_r, None);
                    self.facts.set_reg_vn(old_r, 0);
                }
                self.invalidate_int_slot_only(dst);
                self.invalidate_float_slot_only(dst);
                self.fp_slots[slot_i] = Some((dst, hit_dhw, false));
                self.finish_float_d_store(asm, regs_reg, dst, hit_dhw, need_mem);
                self.facts.set_reg_vn(dst, res_vn);
                return;
            }
        }
        let dd = self.alloc_float_dst(asm, regs_reg, liveness, cur_idx, dst, hit_dhw, 31);
        if dd != hit_dhw {
            asm.emit_fmov_d(dd, hit_dhw);
        }
        self.finish_float_d_store(asm, regs_reg, dst, dd, need_mem);
        self.facts.set_reg_vn(dst, res_vn);
    }

    fn bind_exact(&mut self, dst: u16, hw: u32, const_val: Option<i64>) {
        self.invalidate(dst);
        self.set_known_const(dst, const_val);
        self.facts.invalidate_cse_gpr(hw);
        if let Some(idx) = CACHE_REGS.iter().position(|&r| r == hw) {
            self.slots[idx] = Some((dst, hw, false));
        }
    }
}

// ---- Branchless diamond lowering (matcher shared in `backend.rs`) ----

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
    read_freg: &impl Fn(&mut AArch64Assembler, u16, u32) -> u32,
) -> u32 {
    match leaf {
        ArmFloatLeaf::Input(r) => read_freg(asm, r, scratch_d),
        ArmFloatLeaf::Const(bits) => {
            asm.emit_load_f64_bits(scratch_d, bits as u64, X11);
            scratch_d
        }
    }
}

fn emit_float_depth1(
    asm: &mut AArch64Assembler,
    dst_d: u32,
    d1: ArmFloatDepth1,
    read_freg: &impl Fn(&mut AArch64Assembler, u16, u32) -> u32,
) {
    match d1 {
        ArmFloatDepth1::Unary(op, leaf) => {
            let ds = eval_float_leaf_hw(asm, leaf, D24, read_freg);
            emit_float_unop(asm, op, dst_d, ds);
        }
        ArmFloatDepth1::Binary(op, a, b) => {
            let da = eval_float_leaf_hw(asm, a, D24, read_freg);
            let db = eval_float_leaf_hw(asm, b, D25, read_freg);
            emit_float_binop(asm, op, dst_d, da, db);
        }
    }
}

/// Evaluate a Float diamond arm expression into `dst_d` (`D19` or `D20`) or
/// return an existing register when bare `Input(r)`.
/// Uses only caller-saved `D24`, `D25`, and `X11` as scratch (safe in both
/// `emit_region` and `emit_aarch64_float_fast_leaf`).
fn emit_arm_float_expr(
    asm: &mut AArch64Assembler,
    dst_d: u32,
    expr: ArmFloatExpr,
    read_freg: &impl Fn(&mut AArch64Assembler, u16, u32) -> u32,
) -> u32 {
    match expr {
        ArmFloatExpr::Leaf(ArmFloatLeaf::Input(r)) => read_freg(asm, r, dst_d),
        ArmFloatExpr::Leaf(ArmFloatLeaf::Const(bits)) => {
            asm.emit_load_f64_bits(dst_d, bits as u64, X11);
            dst_d
        }
        ArmFloatExpr::Depth1(d1) => {
            emit_float_depth1(asm, dst_d, d1, read_freg);
            dst_d
        }
        ArmFloatExpr::BinaryLeft(op, inner, b) => {
            emit_float_depth1(asm, dst_d, inner, read_freg);
            let db = eval_float_leaf_hw(asm, b, D24, read_freg);
            emit_float_binop(asm, op, dst_d, dst_d, db);
            dst_d
        }
        ArmFloatExpr::BinaryRight(op, a, inner) => {
            emit_float_depth1(asm, dst_d, inner, read_freg);
            let da = eval_float_leaf_hw(asm, a, D24, read_freg);
            emit_float_binop(asm, op, dst_d, da, dst_d);
            dst_d
        }
        ArmFloatExpr::UnaryDepth1(op, inner) => {
            emit_float_depth1(asm, dst_d, inner, read_freg);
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
        || region.has_runtime_ops
        || !region.view_params.is_empty()
        || region.returns_unit
        || region.returns_tagged_value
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
fn emit_aarch64_fast_leaf(
    region: &VerifiedScalarRegion,
) -> Result<EmittedAArch64, JitCompileError> {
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
    let fast_entry_bytes = asm.byte_pos()? as usize;
    asm.patch_branch(bl_pos, fast_word, &PatchKind::Bl)?;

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
            native_offset: asm.byte_pos()?,
        });

        if item.fused_method_noop {
            fused_branch = None;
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

        // Branchless `CSEL` if-conversion for pure single-output diamonds.
        if let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, false)
            && let DiamondValue::Int { then_expr, else_expr } = diamond.value
            && let DiamondCmp::Int { op, a, b } = diamond.cmp
        {
            let cmp_cond = cmp_to_cond(op);
            let true_cond = if diamond.invert_for_then {
                cmp_cond ^ 1
            } else {
                cmp_cond
            };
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
            asm.emit_csel_x(rd, then_hw, else_hw, true_cond);
            if diamond.cond_reg_live_at_join
                && let Some(cr) = diamond.cond_reg
            {
                asm.emit_cset_x(LEAF_REG_MAP[usize::from(cr)], cmp_cond);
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
            let after_byte = asm.byte_pos()?;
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
            Instruction::Mov { dst, src }
            | Instruction::CloneTyped { dst, src, .. }
            | Instruction::Deref {
                dst,
                ref_reg: src,
            } => {
                let src = match &item.instr {
                    Instruction::Deref { .. } => item
                        .deref_local_src
                        .expect("verified non-escaping local Deref source"),
                    _ => *src,
                };
                let dst = *dst;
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
                    BinaryIntOp::Mul => {
                        if let Some(c) = known_const[usize::from(b.0)]
                            && try_emit_mul_const_x(&mut asm, rd, ra, c)
                        {
                        } else if let Some(c) = known_const[usize::from(a.0)]
                            && try_emit_mul_const_x(&mut asm, rd, rb, c)
                        {
                        } else {
                            asm.emit_mul_x(rd, ra, rb);
                        }
                    }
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
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if !dst_dead {
                    asm.emit_cset_x(rd, cond);
                }
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cond ^ 1 } else { cond }));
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
        asm.patch_branch(patch.word_index, target_word, &patch.kind)?;
    }

    let mut code = List::with_capacity(asm.byte_pos()? as usize);
    for &w in asm.words.iter() {
        code.extend_from_slice(&w.to_le_bytes());
    }
    Ok(EmittedAArch64 {
        code,
        pc_map,
        deopt_pcs: List::new(),
        fast_entry_offset: Some(fast_entry_bytes),
    })
}

/// Emit a dual-entry AArch64 buffer for a pure, deopt-free Float leaf:
/// - Offset 0 (`entry_ptr`): compact `JitEntryFn` trampoline for direct Tier-0 calls.
/// - `fast_entry_offset`: zero-frame, zero-memory register body `(d0..d3) -> d0`
///   for native callers (covering `clampf`, `minf`, `maxf`, `lerp`, `hypotf`, etc.).
fn emit_aarch64_float_fast_leaf(
    region: &VerifiedScalarRegion,
) -> Result<EmittedAArch64, JitCompileError> {
    let mut asm = AArch64Assembler::new();

    // 1. Compact `JitEntryFn` trampoline at offset 0.
    asm.emit_stp_pre(X29, X30, SP, -32);
    asm.emit_str_x(X2, SP, 2); // [SP + 16] = out_val ptr
    for k in 0..region.param_count {
        asm.emit_ldr_d(FLOAT_LEAF_D_MAP[k], X0, k as u16);
    }
    let bl_pos = asm.pos();
    asm.emit(0); // patched to BL fast_float_leaf
    asm.emit_ldr_x(X2, SP, 2);
    asm.emit_str_d(D0, X2, 0);
    asm.emit_movz_x(X0, STATUS_NORMAL_RETURN as u16, 0);
    asm.emit_ldp_post(X29, X30, SP, 32);
    asm.emit_ret();

    // 2. Register-allocated Float fast leaf body (`r0..r13` -> `FLOAT_LEAF_D_MAP` / `LEAF_REG_MAP`).
    let fast_word = asm.pos();
    let fast_entry_bytes = asm.byte_pos()? as usize;
    asm.patch_branch(bl_pos, fast_word, &PatchKind::Bl)?;

    let pred_counts = compute_branch_pred_counts(region);
    let liveness = compute_region_liveness(region);
    let mut known_fp_bits: [Option<u64>; 14] = [None; 14];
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
                known_fp_bits = [None; 14];
            }
            fused_branch = None;
        }
        skip_clear_at = None;
        instr_word_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos()?,
        });

        if item.fused_method_noop {
            fused_branch = None;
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

        // Branchless `FCSEL` if-conversion for pure Float diamonds (e.g. `clampf`).
        if let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, true)
            && let DiamondValue::Float {
                then_expr,
                else_expr,
            } = diamond.value
            && let DiamondCmp::Float { op, a, b } = diamond.cmp
        {
            let read_leaf_f = |_asm: &mut AArch64Assembler, r: u16, _scratch: u32| -> u32 {
                FLOAT_LEAF_D_MAP[usize::from(r)]
            };
            let then_d = emit_arm_float_expr(&mut asm, D19, then_expr, &read_leaf_f);
            let else_d = emit_arm_float_expr(&mut asm, D20, else_expr, &read_leaf_f);
            let eff_op = if known_fp_bits[usize::from(b)].is_some_and(is_ieee_zero) {
                asm.emit_fcmp_d_zero(FLOAT_LEAF_D_MAP[usize::from(a)]);
                op
            } else if known_fp_bits[usize::from(a)].is_some_and(is_ieee_zero) {
                asm.emit_fcmp_d_zero(FLOAT_LEAF_D_MAP[usize::from(b)]);
                flip_compare_op(op)
            } else {
                asm.emit_fcmp_d(
                    FLOAT_LEAF_D_MAP[usize::from(a)],
                    FLOAT_LEAF_D_MAP[usize::from(b)],
                );
                op
            };
            let cmp_cond = fcmp_to_cond(eff_op);
            let true_cond = if diamond.invert_for_then {
                cmp_cond ^ 1
            } else {
                cmp_cond
            };
            let dd = FLOAT_LEAF_D_MAP[usize::from(diamond.out_reg)];
            asm.emit_fcsel_d(dd, then_d, else_d, true_cond);
            if diamond.cond_reg_live_at_join
                && let Some(cr) = diamond.cond_reg
            {
                asm.emit_cset_x(LEAF_REG_MAP[usize::from(cr)], cmp_cond);
            }
            for &d in &diamond.arm_defs[..diamond.arm_defs_len] {
                known_fp_bits[usize::from(d)] = None;
            }
            known_fp_bits[usize::from(diamond.out_reg)] = None;
            if let Some(cr) = diamond.cond_reg {
                known_fp_bits[usize::from(cr)] = None;
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                asm.emit_movz_x(LEAF_REG_MAP[usize::from(u)], 0, 0);
                known_fp_bits[usize::from(u)] = None;
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos()?;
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
            Instruction::Mov { dst, src }
            | Instruction::CloneTyped { dst, src, .. }
            | Instruction::Deref {
                dst,
                ref_reg: src,
            } => {
                let src = match &item.instr {
                    Instruction::Deref { .. } => item
                        .deref_local_src
                        .expect("verified non-escaping local Deref source"),
                    _ => *src,
                };
                let dst = *dst;
                if dst != src {
                    let sk = item
                        .in_slot_kinds
                        .get(usize::from(src.0))
                        .copied()
                        .unwrap_or(ScalarSlotKind::Float);
                    if sk == ScalarSlotKind::Float {
                        asm.emit_fmov_d(
                            FLOAT_LEAF_D_MAP[usize::from(dst.0)],
                            FLOAT_LEAF_D_MAP[usize::from(src.0)],
                        );
                        known_fp_bits[usize::from(dst.0)] = known_fp_bits[usize::from(src.0)];
                    } else {
                        asm.emit_mov_reg(
                            LEAF_REG_MAP[usize::from(dst.0)],
                            LEAF_REG_MAP[usize::from(src.0)],
                        );
                        known_fp_bits[usize::from(dst.0)] = None;
                    }
                }
            }
            Instruction::LoadF { dst, value } => {
                let bits = value.to_bits();
                asm.emit_load_f64_bits(FLOAT_LEAF_D_MAP[usize::from(dst.0)], bits, X10);
                known_fp_bits[usize::from(dst.0)] = Some(bits);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified float LoadK bits") as u64;
                asm.emit_load_f64_bits(FLOAT_LEAF_D_MAP[usize::from(dst.0)], bits, X10);
                known_fp_bits[usize::from(dst.0)] = Some(bits);
            }
            Instruction::LoadTrue { dst } => {
                asm.emit_movz_x(LEAF_REG_MAP[usize::from(dst.0)], 1, 0);
                known_fp_bits[usize::from(dst.0)] = None;
            }
            Instruction::LoadFalse { dst } | Instruction::LoadUnit { dst } => {
                asm.emit_movz_x(LEAF_REG_MAP[usize::from(dst.0)], 0, 0);
                known_fp_bits[usize::from(dst.0)] = None;
            }
            Instruction::Not { dst, src } => {
                asm.emit_cmp_zero(LEAF_REG_MAP[usize::from(src.0)]);
                asm.emit_cset_x(LEAF_REG_MAP[usize::from(dst.0)], COND_EQ);
                known_fp_bits[usize::from(dst.0)] = None;
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let dd = FLOAT_LEAF_D_MAP[usize::from(dst.0)];
                let da = FLOAT_LEAF_D_MAP[usize::from(a.0)];
                let db = FLOAT_LEAF_D_MAP[usize::from(b.0)];
                match op {
                    BinaryFloatOp::Add => asm.emit_fadd_d(dd, da, db),
                    BinaryFloatOp::Sub => asm.emit_fsub_d(dd, da, db),
                    BinaryFloatOp::Mul => asm.emit_fmul_d(dd, da, db),
                    BinaryFloatOp::Div => asm.emit_fdiv_d(dd, da, db),
                    _ => unreachable!("float fast leaf excluded other BinaryFloatOp"),
                }
                known_fp_bits[usize::from(dst.0)] = None;
            }
            Instruction::UnaryF { op, dst, src } => {
                let dd = FLOAT_LEAF_D_MAP[usize::from(dst.0)];
                let ds = FLOAT_LEAF_D_MAP[usize::from(src.0)];
                match op {
                    UnaryFloatOp::Neg => asm.emit_fneg_d(dd, ds),
                    UnaryFloatOp::Abs => asm.emit_fabs_d(dd, ds),
                    UnaryFloatOp::Sqrt => asm.emit_fsqrt_d(dd, ds),
                    _ => unreachable!("float fast leaf excluded other UnaryFloatOp"),
                }
                known_fp_bits[usize::from(dst.0)] = None;
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (op, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                    .expect("verified float fast leaf MathExtended");
                let dd = FLOAT_LEAF_D_MAP[usize::from(dst.0)];
                let ds = FLOAT_LEAF_D_MAP[usize::from(src.0)];
                match op {
                    MathSubOpcode::AbsF64 => asm.emit_fabs_d(dd, ds),
                    MathSubOpcode::SqrtF64 => asm.emit_fsqrt_d(dd, ds),
                    _ => unreachable!("float fast leaf excluded helper MathExtended"),
                }
                known_fp_bits[usize::from(dst.0)] = None;
            }
            Instruction::CmpF { op, dst, a, b } => {
                let da = FLOAT_LEAF_D_MAP[usize::from(a.0)];
                let db = FLOAT_LEAF_D_MAP[usize::from(b.0)];
                let eff_op = if known_fp_bits[usize::from(b.0)].is_some_and(is_ieee_zero) {
                    asm.emit_fcmp_d_zero(da);
                    *op
                } else if known_fp_bits[usize::from(a.0)].is_some_and(is_ieee_zero) {
                    asm.emit_fcmp_d_zero(db);
                    flip_compare_op(*op)
                } else {
                    asm.emit_fcmp_d(da, db);
                    *op
                };
                let cond = fcmp_to_cond(eff_op);
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if !dst_dead {
                    asm.emit_cset_x(LEAF_REG_MAP[usize::from(dst.0)], cond);
                }
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cond ^ 1 } else { cond }));
                known_fp_bits[usize::from(dst.0)] = None;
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
            Instruction::Ret { value } => {
                let dv = FLOAT_LEAF_D_MAP[usize::from(value.0)];
                if dv != D0 {
                    asm.emit_fmov_d(D0, dv);
                }
                asm.emit_ret();
            }
            _ => unreachable!("float fast leaf excluded other opcodes"),
        }
        idx += 1;
    }

    asm.emit_movi_d_zero(D0);
    asm.emit_ret();

    for patch in patches.iter() {
        let target_word = instr_word_offsets[patch.target_instr];
        asm.patch_branch(patch.word_index, target_word, &patch.kind)?;
    }

    let mut code = List::with_capacity(asm.byte_pos()? as usize);
    for &w in asm.words.iter() {
        code.extend_from_slice(&w.to_le_bytes());
    }
    Ok(EmittedAArch64 {
        code,
        pc_map,
        deopt_pcs: List::new(),
        fast_entry_offset: Some(fast_entry_bytes),
    })
}

/// Emit AArch64 native machine code and exact VBC-to-native PC map for `region`.
/// Refuse an unrepresentable PC map or branch before publishing code.
pub fn emit_aarch64(
    region: &VerifiedScalarRegion,
) -> Result<EmittedAArch64, JitCompileError> {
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
pub(super) fn emit_region(
    region: &VerifiedScalarRegion,
    metered: bool,
) -> Result<EmittedAArch64, JitCompileError> {
    // X5 and X6 are caller-saved. A metered child uses a fresh VM frame.
    assert!(!metered || !region.has_calls);
    if !metered && is_fast_leaf_eligible(region) {
        return emit_aarch64_fast_leaf(region);
    }
    if !metered && is_float_fast_leaf_eligible(region) {
        return emit_aarch64_float_fast_leaf(region);
    }

    let mut asm = AArch64Assembler::new();

    // Pure loopless viewless leaf functions (!has_calls && !has_backedge && !has_views
    // && !has_math_calls) need zero stack frame and zero callee-saved spills.
    let has_views = !region.view_params.is_empty();
    let has_math_calls = has_math_helper_calls(region);
    let is_leaf = !region.has_calls
        && !region.has_backedge
        && !has_views
        && !has_math_calls
        && !region.has_runtime_ops;
    let track_fuel = region.has_backedge;
    let save_x23_x24 = track_fuel || has_views;
    let regs_reg = if is_leaf { X0 } else { X19 };
    let out_reg = if is_leaf { X2 } else { X21 };
    let deopt_reg = if is_leaf { X3 } else { X22 };

    let mut cache = RegCache::new();
    let mut pinned = PinnedViews::new();
    let NativePlan { pred_counts, index_bounds, liveness, store_elision, loop_plan } =
        NativePlan::build(region, NativeTarget {
            gprs: LOOP_CALLEE_GPRS.len(),
            floats: LOOP_CALLEE_FPS.len(),
            cvt_fi_clears_cache: false,
        });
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
    let ctx_off = if region.has_runtime_ops {
        let o = frame_off;
        frame_off += 16;
        o
    } else {
        0
    };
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
            asm.emit_mov_reg(X24, X4); // x24 = views: *mut JitArrayView (callee-saved!)
        }
        if region.has_runtime_ops {
            // Preserve 7th ABI parameter (`ctx: *mut JitRuntimeContext` in X6)
            // before metered code zeros X6 as the step accumulator.
            asm.emit_str_x(X6, SP, (ctx_off / 8) as u16);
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
                if idx > 0 {
                    let prev = &region.instructions[idx - 1];
                    if !prev.deopt_to_tier0
                        && !matches!(
                            prev.instr,
                            Instruction::Jmp { .. } | Instruction::Ret { .. } | Instruction::RetV
                        )
                    {
                        debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    }
                }
                cache.clear();
            }
            fused_branch = None;
        }
        skip_clear_at = None;
        instr_word_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos()?,
        });

        let is_runtime_bridge = is_runtime_bridge_item(item);

        if metered {
            // A guard leaves the failing instruction to Tier 0. An actual
            // branch (including an exhausted backedge) retires the branch.
            // Runtime bridge ops flush `idx - segment` inline before calling
            // into Rust and account for their own +1 step on completion/error.
            if is_runtime_bridge {
                retire(&mut asm, idx - segment);
                segment = idx + 1;
                unpaid_prefix.push(0);
            } else {
                unpaid_prefix.push(idx - segment);
                if !item.deopt_to_tier0
                    && (item.branch_target.is_some()
                        || matches!(item.instr, Instruction::Ret { .. } | Instruction::RetV))
                {
                    retire(&mut asm, idx + 1 - segment);
                    segment = idx + 1;
                }
            }
        }

        if item.deopt_to_tier0 {
            debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
            let b_idx = asm.pos();
            asm.emit(0);
            deopt_stubs.push(DeoptStub {
                branch_word_index: b_idx,
                branch_kind: PatchKind::B,
                status: STATUS_DEOPT_TO_TIER0,
                vbc_pc: item.pc,
                flush: DeoptFlushState::default(),
            });
            if metered {
                segment = idx + 1;
            }
            cache.clear();
            idx += 1;
            continue;
        }

        if item.fused_method_noop {
            fused_branch = None;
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
        if !metered
            && let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, true)
        {
            let out_need_mem = (pred_counts[diamond.join_idx] > 1
                && liveness.is_live_in(diamond.join_idx, diamond.out_reg))
                || store_elision.needs_mem_entering(diamond.join_idx, diamond.out_reg);
            let emit_diamond_cmp = |asm: &mut AArch64Assembler, cache: &mut RegCache| -> u32 {
                match diamond.cmp {
                    DiamondCmp::Int { op, a, b } => {
                        let ra = cache.read_int(asm, regs_reg, a, X11);
                        if let Some(imm) = cache.const_u12(b) {
                            asm.emit_cmp_imm(ra, imm);
                        } else {
                            let rb = cache.read_int(asm, regs_reg, b, X12);
                            asm.emit_cmp_x(ra, rb);
                        }
                        cmp_to_cond(op)
                    }
                    DiamondCmp::Float { op, a, b } => {
                        let eff_op = if cache.known_fp_const_bits(b).is_some_and(is_ieee_zero) {
                            let da = cache.read_float_ro(asm, regs_reg, a, D0);
                            asm.emit_fcmp_d_zero(da);
                            op
                        } else if cache.known_fp_const_bits(a).is_some_and(is_ieee_zero) {
                            let db = cache.read_float_ro(asm, regs_reg, b, D1);
                            asm.emit_fcmp_d_zero(db);
                            flip_compare_op(op)
                        } else {
                            let da = cache.read_float_ro(asm, regs_reg, a, D0);
                            let db = cache.read_float_ro(asm, regs_reg, b, D1);
                            asm.emit_fcmp_d(da, db);
                            op
                        };
                        fcmp_to_cond(eff_op)
                    }
                }
            };
            let (rd_out, cmp_cond) = match diamond.value {
                DiamondValue::Int {
                    then_expr,
                    else_expr,
                } => {
                    let read_cached =
                        |a: &mut AArch64Assembler, r: u16, scratch: u32| -> u32 {
                            cache.read_int_ro(a, regs_reg, r, scratch)
                        };
                    let then_hw = emit_arm_int_expr(&mut asm, X9, then_expr, &read_cached);
                    let else_hw = emit_arm_int_expr(&mut asm, X10, else_expr, &read_cached);
                    let cmp_cond = emit_diamond_cmp(&mut asm, &mut cache);
                    let true_cond = if diamond.invert_for_then {
                        cmp_cond ^ 1
                    } else {
                        cmp_cond
                    };
                    let cur_out = cache.find_hw(diamond.out_reg);
                    let avoid_a = if cur_out == Some(then_hw) { 31 } else { then_hw };
                    let avoid_b = if cur_out == Some(else_hw) { 31 } else { else_hw };
                    let rd = cache.alloc_dst(
                        &mut asm,
                        regs_reg,
                        &liveness,
                        idx,
                        diamond.out_reg,
                        avoid_a,
                        avoid_b,
                    );
                    asm.emit_csel_x(rd, then_hw, else_hw, true_cond);
                    cache.finish_int_store(&mut asm, regs_reg, diamond.out_reg, rd, out_need_mem);
                    (Some(rd), cmp_cond)
                }
                DiamondValue::Float {
                    then_expr,
                    else_expr,
                } => {
                    let read_freg =
                        |a: &mut AArch64Assembler, r: u16, scratch: u32| -> u32 {
                            cache.read_float_ro(a, regs_reg, r, scratch)
                        };
                    let then_d = emit_arm_float_expr(&mut asm, D19, then_expr, &read_freg);
                    let else_d = emit_arm_float_expr(&mut asm, D20, else_expr, &read_freg);
                    let cmp_cond = emit_diamond_cmp(&mut asm, &mut cache);
                    let true_cond = if diamond.invert_for_then {
                        cmp_cond ^ 1
                    } else {
                        cmp_cond
                    };
                    let cur_out = cache.find_fp_hw(diamond.out_reg);
                    let avoid_a = if cur_out == Some(then_d) { 31 } else { then_d };
                    let avoid_b = if cur_out == Some(else_d) { 31 } else { else_d };
                    let dd = cache.alloc_float_dst(
                        &mut asm,
                        regs_reg,
                        &liveness,
                        idx,
                        diamond.out_reg,
                        avoid_a,
                        avoid_b,
                    );
                    asm.emit_fcsel_d(dd, then_d, else_d, true_cond);
                    cache.finish_float_d_store(
                        &mut asm,
                        regs_reg,
                        diamond.out_reg,
                        dd,
                        out_need_mem,
                    );
                    (None, cmp_cond)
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
                let cr_need_mem = (pred_counts[diamond.join_idx] > 1
                    && liveness.is_live_in(diamond.join_idx, cr))
                    || store_elision.needs_mem_entering(diamond.join_idx, cr);
                let rcond = cache.alloc_dst(
                    &mut asm,
                    regs_reg,
                    &liveness,
                    idx,
                    cr,
                    rd_out.unwrap_or(31),
                    31,
                );
                asm.emit_cset_x(rcond, cmp_cond);
                cache.finish_int_store(&mut asm, regs_reg, cr, rcond, cr_need_mem);
            } else if let Some(cr) = diamond.cond_reg
                && cr != diamond.out_reg
            {
                cache.invalidate(cr);
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                cache.invalidate(u);
                asm.emit_mov_i64(X10, NAN_UNIT_HEADER as i64);
                asm.emit_str_x(X10, regs_reg, u);
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos()?;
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

        let need_mem = store_elision.needs_mem_store[idx];
        let region_len = region.instructions.len();
        match &item.instr {
            Instruction::Nop
            | Instruction::Ref { .. }
            | Instruction::ChkRef { .. }
            | Instruction::RefLocal { .. }
            | Instruction::SetCallWitness { .. } => {}
            Instruction::DropTyped { src, type_ref } => {
                let src_kind = item.in_slot_kinds.get(usize::from(src.0)).copied();
                if matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                    && matches!(
                        src_kind,
                        Some(ScalarSlotKind::TaggedValue | ScalarSlotKind::Unit)
                    )
                {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let rv = cache.read_int(&mut asm, regs_reg, src.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                    // Inline fast-path for `Unit` (`0x7FFB_0000_0000_0000`),
                    // `SmallString` (`(val >> 48) == 0x7FFC`), and (when unmetered
                    // with no slow guards) a verified immutable `MODULE_LITERAL`
                    // cached in `ctx.text_cache[1]`: zero callout.
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_cmp_x(X10, X9);
                    let fast_unit_br = asm.pos();
                    asm.emit(0);
                    asm.emit_lsr_48(X11, X10);
                    asm.emit_movz_x(X12, 0x7FFC, 0);
                    asm.emit_cmp_x(X11, X12);
                    let fast_small_br = asm.pos();
                    asm.emit(0);
                    let fast_lit_br = if !metered {
                        asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                        asm.emit_ldrb(X9, X12, CTX_OFF_HAS_SLOW_GUARDS as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_guard = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT1_BITS / 8) as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_empty = asm.pos();
                        asm.emit(0);
                        asm.emit_cmp_x(X10, X9);
                        let hit = asm.pos();
                        asm.emit(0);
                        let slow_pos = asm.pos();
                        asm.patch_branch(slow_guard, slow_pos, &PatchKind::BCond(COND_NE))?;
                        asm.patch_branch(slow_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                        Some(hit)
                    } else {
                        None
                    };

                    // Slow path: call `jit_rt_drop_typed_text(ctx, meta, val_bits, 0)`.
                    let meta = pack_pc_meta(src.0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_movz_x(X3, 0, 0);
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(X12, jit_rt_drop_typed_text as *const () as usize as i64);
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });

                    let done_pos = asm.pos();
                    asm.patch_branch(fast_unit_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(fast_small_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    if let Some(hit) = fast_lit_br {
                        asm.patch_branch(hit, done_pos, &PatchKind::BCond(COND_EQ))?;
                    }
                    asm.patch_branch(ok_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    cache.clear();
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_str_x(X9, regs_reg, src.0);
                    if metered {
                        retire(&mut asm, 1);
                    }
                } else if let Some(list_base) = runtime_list_text_drop_base(type_ref)
                    && matches!(
                        src_kind,
                        Some(ScalarSlotKind::TextList | ScalarSlotKind::Unit)
                    )
                {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let rv = cache.read_int(&mut asm, regs_reg, src.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                    // Inline `Unit` fast-path (already retired/moved slot).
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_cmp_x(X10, X9);
                    let fast_unit_br = asm.pos();
                    asm.emit(0);

                    let meta = pack_pc_meta(src.0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_i64(X3, i64::from(list_base.0));
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(
                        X12,
                        jit_rt_drop_typed_list_text as *const () as usize as i64,
                    );
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });

                    let done_pos = asm.pos();
                    asm.patch_branch(fast_unit_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(ok_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    cache.clear();
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_str_x(X9, regs_reg, src.0);
                    if metered {
                        retire(&mut asm, 1);
                    }
                } else if let Some(maybe_tid) = runtime_maybe_scalar_drop_base(type_ref)
                    && matches!(
                        src_kind,
                        Some(ScalarSlotKind::TaggedValue | ScalarSlotKind::Unit)
                    )
                {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let rv = cache.read_int(&mut asm, regs_reg, src.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_cmp_x(X10, X9);
                    let fast_unit_br = asm.pos();
                    asm.emit(0);

                    let meta = pack_pc_meta(src.0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_i64(X3, i64::from(maybe_tid.0));
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(
                        X12,
                        jit_rt_drop_typed_maybe_scalar as *const () as usize as i64,
                    );
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });

                    let done_pos = asm.pos();
                    asm.patch_branch(fast_unit_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(ok_br, done_pos, &PatchKind::BCond(COND_EQ))?;
                    cache.clear();
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_str_x(X9, regs_reg, src.0);
                    if metered {
                        retire(&mut asm, 1);
                    }
                } else if let Some((_, expected_len)) = runtime_scalar_array_type(type_ref)
                    && matches!(
                        src_kind,
                        Some(
                            ScalarSlotKind::ArrayView {
                                param_idx: LOCAL_OWNED_VIEW_PARAM,
                                ..
                            } | ScalarSlotKind::Unit
                        )
                    )
                {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let view_idx = match src_kind {
                        Some(ScalarSlotKind::ArrayView { view_idx, .. }) => view_idx,
                        _ => 0xFF,
                    };
                    let rv = cache.read_int(&mut asm, regs_reg, src.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                    let meta = pack_local_view_meta(view_idx, src.0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_i64(X3, expected_len as i64);
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(
                        X12,
                        jit_rt_drop_scalar_list as *const () as usize as i64,
                    );
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    cache.clear();
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    if view_idx != 0xFF {
                        pinned.reload_view(&mut asm, view_idx);
                    }
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_str_x(X9, regs_reg, src.0);
                    if metered {
                        retire(&mut asm, 1);
                    }
                } else if let Some(expected_tid) = runtime_owned_record_drop_type_id(type_ref)
                    && matches!(
                        src_kind,
                        Some(ScalarSlotKind::OwnedRecord { .. } | ScalarSlotKind::Unit)
                    )
                {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let rv = cache.read_int(&mut asm, regs_reg, src.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                    let meta = pack_local_view_meta(0xFF, src.0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_i64(X3, i64::from(expected_tid.0));
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(
                        X12,
                        jit_rt_drop_owned_record as *const () as usize as i64,
                    );
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    cache.clear();
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.emit_mov_i64(X9, NAN_UNIT_HEADER as i64);
                    asm.emit_str_x(X9, regs_reg, src.0);
                    if metered {
                        retire(&mut asm, 1);
                    }
                }
            }
            Instruction::NewList { dst, capacity_hint } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let Some(ScalarSlotKind::ArrayView { view_idx, .. }) = item.resolved_field_kind
                else {
                    unreachable!("verified NewList must record LocalOwned ArrayView");
                };
                let meta = pack_local_view_meta(view_idx, dst.0, item.pc);
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_i64(X2, i64::from(*capacity_hint));
                asm.emit_mov_i64(X3, i64::from(item.next_pc));
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_new_list as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                pinned.reload_view(&mut asm, view_idx);
                asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                asm.emit_ldr_x(X10, X11, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::ListPush { list, val } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let ScalarSlotKind::ArrayView {
                    view_idx, elem, ..
                } = item.in_slot_kinds[usize::from(list.0)]
                else {
                    unreachable!("verified ListPush requires LocalOwned ArrayView");
                };
                if elem == ArrayElemKind::Float {
                    if let Some(dv) = cache.find_fp_hw(val.0) {
                        asm.emit_fmov_xd(X10, dv);
                    } else if let Some(bits) = cache.known_fp_const_bits(val.0) {
                        asm.emit_mov_i64(X10, bits as i64);
                    } else {
                        asm.emit_ldr_x(X10, regs_reg, val.0);
                    }
                } else {
                    let rv = cache.read_int(&mut asm, regs_reg, val.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                }
                let mut fast_done_br: Option<usize> = None;
                if !metered {
                    asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                    asm.emit_ldrb(X9, X11, CTX_OFF_HAS_SLOW_GUARDS as u16);
                    let slow_guard = asm.pos();
                    asm.emit(0);
                    let view_slot = u16::from(view_idx);
                    asm.emit_ldr_x(X12, X24, view_slot * 2 + 1); // len
                    asm.emit_ldr_x(X9, X11, (CTX_OFF_LOCAL_LIST_CAPS / 8) as u16 + view_slot); // cap
                    asm.emit_cmp_x(X12, X9);
                    let slow_cap = asm.pos();
                    asm.emit(0);
                    let slow_val = if elem == ArrayElemKind::Float {
                        asm.emit_ubfx_51_12(X9, X10);
                        asm.emit_cmp_imm(X9, 0xFFF);
                        let br = asm.pos();
                        asm.emit(0);
                        asm.emit_mov_reg(X13, X10);
                        (br, PatchKind::BCond(COND_EQ))
                    } else {
                        asm.emit_sbfx_48(X9, X10);
                        asm.emit_cmp_x(X9, X10);
                        let br = asm.pos();
                        asm.emit(0);
                        asm.emit_ubfx_48(X9, X10);
                        asm.emit_movz_x(X14, 0x7FF9, 3);
                        asm.emit_orr_x(X13, X9, X14);
                        (br, PatchKind::BCond(COND_NE))
                    };
                    let data_hw = pinned.load_view_data(&mut asm, view_idx, X9);
                    asm.emit_str_x_reg_scaled3(X13, data_hw, X12);
                    asm.emit_add_imm(X14, X12, 1);
                    asm.emit_str_x(X14, X24, view_slot * 2 + 1);
                    if let Some(len_hw) = pinned.view_len_reg(view_idx) {
                        asm.emit_mov_reg(len_hw, X14);
                    }
                    asm.emit_movz_x(X13, 0x7FF9, 3);
                    asm.emit_orr_x(X14, X14, X13);
                    asm.emit_ldr_x(X9, X11, (CTX_OFF_LOCAL_LIST_HDRS / 8) as u16 + view_slot);
                    asm.emit_str_x(X14, X9, 0);
                    let done_br = asm.pos();
                    asm.emit(0);
                    fast_done_br = Some(done_br);
                    let slow_pos = asm.pos();
                    asm.patch_branch(slow_guard, slow_pos, &PatchKind::Cbnz(X9))?;
                    asm.patch_branch(slow_cap, slow_pos, &PatchKind::BCond(COND_HS))?;
                    asm.patch_branch(slow_val.0, slow_pos, &slow_val.1)?;
                }
                let meta = pack_local_view_meta(view_idx, 0, item.pc);
                let elem_tag = if elem == ArrayElemKind::Float { 1i64 } else { 0i64 };
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_reg(X2, X10);
                asm.emit_movz_x(X3, elem_tag as u16, 0);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_list_push_grow as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let slow_ok_pos = asm.pos();
                asm.patch_branch(ok_br, slow_ok_pos, &PatchKind::BCond(COND_EQ))?;
                pinned.reload_view(&mut asm, view_idx);
                let done_pos = asm.pos();
                if let Some(br) = fast_done_br {
                    asm.patch_branch(br, done_pos, &PatchKind::B)?;
                }
                cache.clear();
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::New {
                dst,
                type_id,
                field_count,
            } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let meta = pack_pc_meta(0, item.pc);
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_i64(X2, i64::from(*type_id));
                asm.emit_mov_i64(X3, i64::from(*field_count));
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_new_record as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                asm.emit_ldr_x(X10, X11, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::CloneTyped {
                dst,
                src,
                type_ref,
            } if runtime_scalar_array_type(type_ref).is_some() => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let (_, expected_len) =
                    runtime_scalar_array_type(type_ref).expect("verified scalar array type");
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                if rs != X10 {
                    asm.emit_mov_reg(X10, rs);
                }
                let meta = pack_pc_meta(0, item.pc);
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_reg(X2, X10);
                asm.emit_mov_i64(X3, expected_len as i64);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(
                    X12,
                    jit_rt_clone_scalar_list as *const () as usize as i64,
                );
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                asm.emit_ldr_x(X10, X11, 0);
                asm.emit_str_x(X10, regs_reg, dst.0);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::TryBegin { handler_offset } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let handler_pc = i64::from(item.next_pc) + i64::from(*handler_offset);
                let meta = pack_pc_meta(0, item.pc);
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_i64(X2, handler_pc);
                asm.emit_movz_x(X3, 0, 0);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_try_begin as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::TryEnd => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let meta = pack_pc_meta(0, item.pc);
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_movz_x(X2, 0, 0);
                asm.emit_movz_x(X3, 0, 0);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_try_end as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::TextExtended { .. }
            | Instruction::Concat { .. }
            | Instruction::CloneTyped { type_ref: TypeRef::Concrete(TypeId::TEXT), .. } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let (op_tag, dst_r, a_r, b_r_opt) =
                    runtime_text_args(&item.instr).expect("verified text bridge operation");
                let ra = cache.read_int(&mut asm, regs_reg, a_r.0, X10);
                if ra != X10 {
                    asm.emit_mov_reg(X10, ra);
                }
                if let Some(br) = b_r_opt {
                    let rb = cache.read_int(&mut asm, regs_reg, br.0, X11);
                    if rb != X11 {
                        asm.emit_mov_reg(X11, rb);
                    }
                } else {
                    asm.emit_movz_x(X11, 0, 0);
                }

                // Inline fast-paths (`SmallString` + window-scoped `CachedTextSlice`
                // when `!metered && ctx.has_slow_guards == 0`): leave `X10`/`X11`
                // untouched on any miss so the canonical `jit_rt_text_op` slow path
                // handles full matching, validation, and errors.
                let mut fast_done_branches: List<usize> = List::new();
                if op_tag == TEXT_OP_EQ {
                    asm.emit_lsr_48(X9, X10);
                    asm.emit_movz_x(X12, 0x7FFC, 0);
                    asm.emit_cmp_x(X9, X12);
                    let slow_a = asm.pos();
                    asm.emit(0);
                    asm.emit_lsr_48(X9, X11);
                    asm.emit_cmp_x(X9, X12);
                    let slow_b = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_x(X10, X11);
                    asm.emit_cset_x(X10, COND_EQ);
                    let done_b = asm.pos();
                    asm.emit(0);
                    fast_done_branches.push(done_b);
                    let slow_pos = asm.pos();
                    asm.patch_branch(slow_a, slow_pos, &PatchKind::BCond(COND_NE))?;
                    asm.patch_branch(slow_b, slow_pos, &PatchKind::BCond(COND_NE))?;
                } else if !metered && op_tag == TEXT_OP_HAS_PREFIX {
                    asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                    asm.emit_ldrb(X9, X12, CTX_OFF_HAS_SLOW_GUARDS as u16);
                    asm.emit_cmp_zero(X9);
                    let slow_guard = asm.pos();
                    asm.emit(0);

                    // Branch 1: `text` (`X10`) is a `SmallString` (`0x7FFC`).
                    asm.emit_lsr_48(X9, X10);
                    asm.emit_movz_x(X13, 0x7FFC, 0);
                    asm.emit_cmp_x(X9, X13);
                    let try_slot0_br = asm.pos();
                    asm.emit(0);

                    // 1a: `prefix` (`X11`) is also a `SmallString`: reject on first-byte mismatch
                    // when `prefix` is non-empty (`(prefix & 0xFF) != 0`).
                    asm.emit_lsr_48(X9, X11);
                    asm.emit_cmp_x(X9, X13);
                    let small_vs_slot1_br = asm.pos();
                    asm.emit(0);
                    asm.emit_movz_x(X14, 0xFF, 0);
                    asm.emit_and_x(X9, X11, X14);
                    asm.emit_cmp_zero(X9);
                    let slow_sm_empty_pfx = asm.pos();
                    asm.emit(0);
                    asm.emit_and_x(X13, X10, X14);
                    asm.emit_cmp_x(X13, X9);
                    let slow_sm_match = asm.pos();
                    asm.emit(0);
                    asm.emit_movz_x(X10, 0, 0);
                    let done_sm_false = asm.pos();
                    asm.emit(0);
                    fast_done_branches.push(done_sm_false);

                    // 1b: `text` is `SmallString` (<= 6 bytes) and `prefix` hits Slot 1 with `len > 6`.
                    let small_vs_slot1_pos = asm.pos();
                    asm.patch_branch(
                        small_vs_slot1_br,
                        small_vs_slot1_pos,
                        &PatchKind::BCond(COND_NE),
                    )?;
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT1_BITS / 8) as u16);
                    asm.emit_cmp_zero(X9);
                    let slow_sm_s1_empty = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_x(X11, X9);
                    let slow_sm_s1_miss = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT1_LEN / 8) as u16);
                    asm.emit_cmp_imm(X9, 6);
                    let slow_sm_s1_short = asm.pos();
                    asm.emit(0);
                    asm.emit_movz_x(X10, 0, 0);
                    let done_sm_s1_false = asm.pos();
                    asm.emit(0);
                    fast_done_branches.push(done_sm_s1_false);

                    // Branch 2: `text` (`X10`) hits verified cached heap slice in Slot 0.
                    let try_slot0_pos = asm.pos();
                    asm.patch_branch(try_slot0_br, try_slot0_pos, &PatchKind::BCond(COND_NE))?;
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT0_BITS / 8) as u16);
                    asm.emit_cmp_zero(X9);
                    let slow_s0_empty = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_x(X10, X9);
                    let slow_s0_miss = asm.pos();
                    asm.emit(0);

                    // 2a: `prefix` (`X11`) is a non-empty `SmallString`.
                    asm.emit_lsr_48(X9, X11);
                    asm.emit_movz_x(X13, 0x7FFC, 0);
                    asm.emit_cmp_x(X9, X13);
                    let s0_vs_s1_br = asm.pos();
                    asm.emit(0);
                    asm.emit_movz_x(X14, 0xFF, 0);
                    asm.emit_and_x(X13, X11, X14);
                    asm.emit_cmp_zero(X13);
                    let slow_s0_empty_pfx = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT0_LEN / 8) as u16);
                    asm.emit_cmp_zero(X9);
                    let s0_empty_hay_false = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT0_DATA / 8) as u16);
                    asm.emit_ldrb(X9, X9, 0);
                    asm.emit_cmp_x(X9, X13);
                    let slow_s0_sm_match = asm.pos();
                    asm.emit(0);
                    let s0_sm_false_br = asm.pos();
                    asm.emit(0);

                    // 2b: `prefix` (`X11`) hits verified cached `MODULE_LITERAL` in Slot 1.
                    let s0_vs_s1_pos = asm.pos();
                    asm.patch_branch(s0_vs_s1_br, s0_vs_s1_pos, &PatchKind::BCond(COND_NE))?;
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT1_BITS / 8) as u16);
                    asm.emit_cmp_zero(X9);
                    let slow_s0_s1_empty = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_x(X11, X9);
                    let slow_s0_s1_miss = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X13, X12, (CTX_OFF_SLOT1_LEN / 8) as u16);
                    asm.emit_cmp_zero(X13);
                    let slow_s0_s1_zero = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT0_LEN / 8) as u16);
                    asm.emit_cmp_x(X9, X13);
                    let s0_too_short_false = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT0_DATA / 8) as u16);
                    asm.emit_ldrb(X9, X9, 0);
                    asm.emit_ldr_x(X13, X12, (CTX_OFF_SLOT1_DATA / 8) as u16);
                    asm.emit_ldrb(X13, X13, 0);
                    asm.emit_cmp_x(X9, X13);
                    let slow_s0_s1_match = asm.pos();
                    asm.emit(0);

                    let fast_false_pos = asm.pos();
                    asm.patch_branch(s0_empty_hay_false, fast_false_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(s0_sm_false_br, fast_false_pos, &PatchKind::B)?;
                    asm.patch_branch(s0_too_short_false, fast_false_pos, &PatchKind::BCond(COND_LO))?;
                    asm.emit_movz_x(X10, 0, 0);
                    let done_s0_false = asm.pos();
                    asm.emit(0);
                    fast_done_branches.push(done_s0_false);

                    let slow_pos = asm.pos();
                    asm.patch_branch(slow_guard, slow_pos, &PatchKind::BCond(COND_NE))?;
                    asm.patch_branch(slow_sm_empty_pfx, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_sm_match, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_sm_s1_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_sm_s1_miss, slow_pos, &PatchKind::BCond(COND_NE))?;
                    asm.patch_branch(slow_sm_s1_short, slow_pos, &PatchKind::BCond(COND_LS))?;
                    asm.patch_branch(slow_s0_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_s0_miss, slow_pos, &PatchKind::BCond(COND_NE))?;
                    asm.patch_branch(slow_s0_empty_pfx, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_s0_sm_match, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_s0_s1_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_s0_s1_miss, slow_pos, &PatchKind::BCond(COND_NE))?;
                    asm.patch_branch(slow_s0_s1_zero, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_s0_s1_match, slow_pos, &PatchKind::BCond(COND_EQ))?;
                } else if !metered && op_tag == TEXT_OP_BYTE_LEN {
                    asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                    asm.emit_ldrb(X9, X12, CTX_OFF_HAS_SLOW_GUARDS as u16);
                    asm.emit_cmp_zero(X9);
                    let slow_guard = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT0_BITS / 8) as u16);
                    asm.emit_cmp_zero(X9);
                    let try_s1_a = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_x(X10, X9);
                    let try_s1_b = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X10, X12, (CTX_OFF_SLOT0_LEN / 8) as u16);
                    let done_s0 = asm.pos();
                    asm.emit(0);
                    fast_done_branches.push(done_s0);
                    let s1_pos = asm.pos();
                    asm.patch_branch(try_s1_a, s1_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(try_s1_b, s1_pos, &PatchKind::BCond(COND_NE))?;
                    asm.emit_ldr_x(X9, X12, (CTX_OFF_SLOT1_BITS / 8) as u16);
                    asm.emit_cmp_zero(X9);
                    let slow_s1_empty = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_x(X10, X9);
                    let slow_s1_miss = asm.pos();
                    asm.emit(0);
                    asm.emit_ldr_x(X10, X12, (CTX_OFF_SLOT1_LEN / 8) as u16);
                    let done_s1 = asm.pos();
                    asm.emit(0);
                    fast_done_branches.push(done_s1);
                    let slow_pos = asm.pos();
                    asm.patch_branch(slow_guard, slow_pos, &PatchKind::BCond(COND_NE))?;
                    asm.patch_branch(slow_s1_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.patch_branch(slow_s1_miss, slow_pos, &PatchKind::BCond(COND_NE))?;
                }

                let meta = pack_pc_meta(u16::from(op_tag), item.pc);
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_reg(X2, X10);
                asm.emit_mov_reg(X3, X11);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_text_op as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                asm.emit_ldr_x(X10, X12, 0);

                if !fast_done_branches.is_empty() {
                    let merge_pos = asm.pos();
                    for done_b in fast_done_branches.iter() {
                        asm.patch_branch(*done_b, merge_pos, &PatchKind::B)?;
                    }
                }
                cache.clear();
                let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst_r.0, 31, 31);
                if rd != X10 {
                    asm.emit_mov_reg(rd, X10);
                }
                cache.finish_int_store(&mut asm, regs_reg, dst_r.0, rd, need_mem);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::Mov { dst, src }
            | Instruction::CloneTyped { dst, src, .. }
            | Instruction::Deref {
                dst,
                ref_reg: src,
            } => {
                let src = match &item.instr {
                    Instruction::Deref { .. } => item
                        .deref_local_src
                        .expect("verified non-escaping local Deref source"),
                    _ => *src,
                };
                let dst = *dst;
                if dst != src {
                    let kind = item
                        .in_slot_kinds
                        .get(usize::from(src.0))
                        .copied()
                        .unwrap_or(ScalarSlotKind::Unknown);
                    if matches!(
                        kind,
                        ScalarSlotKind::Int
                            | ScalarSlotKind::Bool
                            | ScalarSlotKind::TaggedValue
                            | ScalarSlotKind::TextList
                            | ScalarSlotKind::OwnedRecord { .. }
                            | ScalarSlotKind::ArrayView {
                                param_idx: LOCAL_OWNED_VIEW_PARAM,
                                ..
                            }
                    ) {
                        if let Some(cval) = cache.known_const_val(src.0)
                            && !need_mem
                            && cache.can_bind_lazy_const(dst.0)
                        {
                            cache.bind_lazy_const(dst.0, cval);
                        } else if !cache.try_rename_dead_int_slot(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            src.0,
                            need_mem,
                        ) {
                            let src_vn = cache.facts.vn_of(src.0);
                            let cval = cache.known_const_val(src.0);
                            let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, rs, 31);
                            if rd != rs {
                                asm.emit_mov_reg(rd, rs);
                            }
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            cache.set_known_const(dst.0, cval);
                            cache.facts.set_reg_vn(dst.0, src_vn);
                        }
                    } else if kind == ScalarSlotKind::Float {
                        if let Some(bits) = cache.known_fp_const_bits(src.0)
                            && cache.find_fp_hw(src.0).is_none()
                            && !need_mem
                            && cache.can_bind_lazy_fp_const(dst.0)
                        {
                            cache.bind_lazy_fp_const(dst.0, bits);
                        } else if !cache.try_rename_dead_fp_slot(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            src.0,
                            need_mem,
                        ) {
                            let src_vn = cache.facts.vn_of(src.0);
                            let fp_const = cache.known_fp_const_bits(src.0);
                            let ds =
                                cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, src.0, 31);
                            let dd = cache.alloc_float_dst(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                idx,
                                dst.0,
                                ds,
                                31,
                            );
                            if dd != ds {
                                asm.emit_fmov_d(dd, ds);
                            }
                            cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
                            cache.set_fp_const(dst.0, fp_const);
                            cache.facts.set_reg_vn(dst.0, src_vn);
                        }
                    } else {
                        cache.invalidate(dst.0);
                        asm.emit_ldr_x(X10, regs_reg, src.0);
                        asm.emit_str_x(X10, regs_reg, dst.0);
                    }
                }
            }
            Instruction::LoadI { dst, value } => {
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, *value);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    asm.emit_mov_i64(rd, *value);
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(*value));
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, v);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    asm.emit_mov_i64(rd, v);
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(v));
                }
            }
            Instruction::LoadF { dst, value } => {
                cache.emit_load_float_const(
                    &mut asm,
                    regs_reg,
                    &liveness,
                    idx,
                    dst.0,
                    value.to_bits(),
                    need_mem,
                );
            }
            Instruction::LoadK { dst, const_id } => {
                if let Some(bits) = item.const_bits {
                    let is_float = region
                        .instructions
                        .get(idx + 1)
                        .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                        .is_some_and(|k| *k == ScalarSlotKind::Float);
                    if is_float {
                        cache.emit_load_float_const(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            idx,
                            dst.0,
                            bits as u64,
                            need_mem,
                        );
                    } else if !need_mem && cache.can_bind_lazy_const(dst.0) {
                        cache.bind_lazy_const(dst.0, bits);
                    } else {
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_mov_i64(rd, bits);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                        cache.set_known_const(dst.0, Some(bits));
                    }
                } else {
                    // Heap string constant (> 6 UTF-8 bytes): inline hit against
                    // verified Slot 1 `MODULE_LITERAL` cache when unmetered and free
                    // of slow guards; otherwise load via canonical `literal_cache`.
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let fast_loadk_br = if !metered && *const_id != u32::MAX {
                        asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                        asm.emit_ldrb(X9, X12, CTX_OFF_HAS_SLOW_GUARDS as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_guard = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X10, X12, (CTX_OFF_SLOT1_BITS / 8) as u16);
                        asm.emit_cmp_zero(X10);
                        let slow_empty = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_w(X9, X12, (CTX_OFF_SLOT1_CONST_ID / 4) as u16);
                        asm.emit_mov_i64(X11, i64::from(*const_id));
                        asm.emit_cmp_x(X9, X11);
                        let slow_id = asm.pos();
                        asm.emit(0);
                        let hit = asm.pos();
                        asm.emit(0);
                        let slow_pos = asm.pos();
                        asm.patch_branch(slow_guard, slow_pos, &PatchKind::BCond(COND_NE))?;
                        asm.patch_branch(slow_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                        asm.patch_branch(slow_id, slow_pos, &PatchKind::BCond(COND_NE))?;
                        Some(hit)
                    } else {
                        None
                    };
                    let meta = pack_pc_meta(0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_i64(X2, i64::from(*const_id));
                    asm.emit_movz_x(X3, 0, 0);
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(X12, jit_rt_load_const as *const () as usize as i64);
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                    asm.emit_ldr_x(X10, X12, 0);
                    if let Some(hit) = fast_loadk_br {
                        let merge_pos = asm.pos();
                        asm.patch_branch(hit, merge_pos, &PatchKind::B)?;
                    }
                    cache.clear();
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    if rd != X10 {
                        asm.emit_mov_reg(rd, X10);
                    }
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    if metered {
                        retire(&mut asm, 1);
                    }
                }
            }
            Instruction::LoadUnit { dst } => {
                cache.invalidate(dst.0);
                asm.emit_mov_i64(X10, NAN_UNIT_HEADER as i64);
                asm.emit_str_x(X10, regs_reg, dst.0);
            }
            Instruction::Not { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, rs, 31);
                asm.emit_cmp_zero(rs);
                asm.emit_cset_x(rd, COND_EQ);
                cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
            }
            Instruction::CvtIF { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let dd = cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                asm.emit_scvtf_dx(dd, rs);
                cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
            }
            Instruction::CvtBI { dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, rs, 31);
                asm.emit_cmp_zero(rs);
                asm.emit_cset_x(rd, COND_NE);
                cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
            }
            Instruction::CvtFI { mode, dst, src } => {
                let ds = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, src.0, 31);
                let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                match mode {
                    FloatToIntMode::Trunc => asm.emit_fcvtzs_xd(rd, ds),
                    FloatToIntMode::Floor => asm.emit_fcvtms_xd(rd, ds),
                    FloatToIntMode::Ceil => asm.emit_fcvtps_xd(rd, ds),
                    FloatToIntMode::Round => asm.emit_fcvtas_xd(rd, ds),
                }
                cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
            }
            Instruction::CvtToF { dst, src } => {
                let sk = item.in_slot_kinds[usize::from(src.0)];
                match sk {
                    ScalarSlotKind::Int => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        let dd =
                            cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_scvtf_dx(dd, rs);
                        cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        asm.emit_cmp_zero(rs);
                        asm.emit_cset_x(X11, COND_NE);
                        let dd =
                            cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_scvtf_dx(dd, X11);
                        cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
                    }
                    ScalarSlotKind::Float => {
                        if dst != src {
                            if let Some(bits) = cache.known_fp_const_bits(src.0)
                                && cache.find_fp_hw(src.0).is_none()
                                && !need_mem
                                && cache.can_bind_lazy_fp_const(dst.0)
                            {
                                cache.bind_lazy_fp_const(dst.0, bits);
                            } else if !cache.try_rename_dead_fp_slot(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                src.0,
                                need_mem,
                            ) {
                                let src_vn = cache.facts.vn_of(src.0);
                                let fp_const = cache.known_fp_const_bits(src.0);
                                let ds = cache.read_float_cached(
                                    &mut asm,
                                    regs_reg,
                                    &liveness,
                                    idx,
                                    src.0,
                                    31,
                                );
                                let dd = cache.alloc_float_dst(
                                    &mut asm,
                                    regs_reg,
                                    &liveness,
                                    idx,
                                    dst.0,
                                    ds,
                                    31,
                                );
                                if dd != ds {
                                    asm.emit_fmov_d(dd, ds);
                                }
                                cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
                                cache.set_fp_const(dst.0, fp_const);
                                cache.facts.set_reg_vn(dst.0, src_vn);
                            }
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
                            if let Some(cval) = cache.known_const_val(src.0)
                                && !need_mem
                                && cache.can_bind_lazy_const(dst.0)
                            {
                                cache.bind_lazy_const(dst.0, cval);
                            } else if !cache.try_rename_dead_int_slot(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                src.0,
                                need_mem,
                            ) {
                                let src_vn = cache.facts.vn_of(src.0);
                                let cval = cache.known_const_val(src.0);
                                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, rs, 31);
                                if rd != rs {
                                    asm.emit_mov_reg(rd, rs);
                                }
                                cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                                cache.set_known_const(dst.0, cval);
                                cache.facts.set_reg_vn(dst.0, src_vn);
                            }
                        }
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, rs, 31);
                        asm.emit_cmp_zero(rs);
                        asm.emit_cset_x(rd, COND_NE);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    }
                    ScalarSlotKind::Float => {
                        let ds =
                            cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, src.0, 31);
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_fcvtzs_xd(rd, ds);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    }
                    _ => unreachable!("verified CvtToI requires Int/Bool/Float"),
                }
            }
            Instruction::LoadTrue { dst } => {
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, 1);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    asm.emit_movz_x(rd, 1, 0);
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(1));
                }
            }
            Instruction::LoadFalse { dst } => {
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, 0);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    asm.emit_movz_x(rd, 0, 0);
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(0));
                }
            }
            Instruction::BinaryI { op, dst, a, b } => {
                match op {
                    BinaryIntOp::Add => {
                        let op_a = cache.cse_operand(a.0);
                        let op_b = cache.cse_operand(b.0);
                        if let Some((res_vn, hit_hw)) =
                            cache.facts.find_bin_cse(CseBinOp::Add, op_a, op_b)
                        {
                            cache.emit_int_cse_hit(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
                            let rd = if let Some(imm) = cache.const_u12(b.0) {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let avoid = if cache.find_hw(dst.0) == Some(ra) { 31 } else { ra };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                asm.emit_add_imm(rd, ra, imm);
                                rd
                            } else if let Some(v) =
                                cache.known_const_val(b.0).filter(|&v| (-4095..0).contains(&v))
                            {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let avoid = if cache.find_hw(dst.0) == Some(ra) { 31 } else { ra };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                asm.emit_sub_imm(rd, ra, (-v) as u32);
                                rd
                            } else if let Some(imm) = cache.const_u12(a.0) {
                                let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                                let avoid = if cache.find_hw(dst.0) == Some(rb) { 31 } else { rb };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                asm.emit_add_imm(rd, rb, imm);
                                rd
                            } else if let Some(v) =
                                cache.known_const_val(a.0).filter(|&v| (-4095..0).contains(&v))
                            {
                                let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                                let avoid = if cache.find_hw(dst.0) == Some(rb) { 31 } else { rb };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                asm.emit_sub_imm(rd, rb, (-v) as u32);
                                rd
                            } else {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                                let cur = cache.find_hw(dst.0);
                                let avoid_a = if cur == Some(ra) { 31 } else { ra };
                                let avoid_b = if cur == Some(rb) { 31 } else { rb };
                                let rd = cache.alloc_dst(
                                    &mut asm,
                                    regs_reg,
                                    &liveness,
                                    idx,
                                    dst.0,
                                    avoid_a,
                                    avoid_b,
                                );
                                asm.emit_add_x(rd, ra, rb);
                                rd
                            };
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache
                                .facts
                                .insert_bin_cse(CseBinOp::Add, op_a, op_b, res_vn, rd);
                        }
                    }
                    BinaryIntOp::Sub => {
                        let op_a = cache.cse_operand(a.0);
                        let op_b = cache.cse_operand(b.0);
                        if let Some((res_vn, hit_hw)) =
                            cache.facts.find_bin_cse(CseBinOp::Sub, op_a, op_b)
                        {
                            cache.emit_int_cse_hit(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
                            let rd = if let Some(imm) = cache.const_u12(b.0) {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let avoid = if cache.find_hw(dst.0) == Some(ra) { 31 } else { ra };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                asm.emit_sub_imm(rd, ra, imm);
                                rd
                            } else if let Some(v) =
                                cache.known_const_val(b.0).filter(|&v| (-4095..0).contains(&v))
                            {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let avoid = if cache.find_hw(dst.0) == Some(ra) { 31 } else { ra };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                asm.emit_add_imm(rd, ra, (-v) as u32);
                                rd
                            } else {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                                let cur = cache.find_hw(dst.0);
                                let avoid_a = if cur == Some(ra) { 31 } else { ra };
                                let avoid_b = if cur == Some(rb) { 31 } else { rb };
                                let rd = cache.alloc_dst(
                                    &mut asm,
                                    regs_reg,
                                    &liveness,
                                    idx,
                                    dst.0,
                                    avoid_a,
                                    avoid_b,
                                );
                                asm.emit_sub_x(rd, ra, rb);
                                rd
                            };
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache
                                .facts
                                .insert_bin_cse(CseBinOp::Sub, op_a, op_b, res_vn, rd);
                        }
                    }
                    BinaryIntOp::Mul => {
                        let op_a = cache.cse_operand(a.0);
                        let op_b = cache.cse_operand(b.0);
                        if let Some((res_vn, hit_hw)) =
                            cache.facts.find_bin_cse(CseBinOp::Mul, op_a, op_b)
                        {
                            cache.emit_int_cse_hit(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
                            let cb = cache.known_const_val(b.0);
                            let ca = cache.known_const_val(a.0);
                            let rd = if let Some(c) = cb
                                && (matches!(c, 0 | 1 | -1 | 3 | 5 | 7 | 9)
                                    || (c > 0 && (c as u64).is_power_of_two()))
                            {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let avoid = if cache.find_hw(dst.0) == Some(ra) { 31 } else { ra };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                let ok = try_emit_mul_const_x(&mut asm, rd, ra, c);
                                debug_assert!(ok);
                                rd
                            } else if let Some(c) = ca
                                && (matches!(c, 0 | 1 | -1 | 3 | 5 | 7 | 9)
                                    || (c > 0 && (c as u64).is_power_of_two()))
                            {
                                let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                                let avoid = if cache.find_hw(dst.0) == Some(rb) { 31 } else { rb };
                                let rd =
                                    cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                                let ok = try_emit_mul_const_x(&mut asm, rd, rb, c);
                                debug_assert!(ok);
                                rd
                            } else {
                                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                                let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                                let cur = cache.find_hw(dst.0);
                                let avoid_a = if cur == Some(ra) { 31 } else { ra };
                                let avoid_b = if cur == Some(rb) { 31 } else { rb };
                                let rd = cache.alloc_dst(
                                    &mut asm,
                                    regs_reg,
                                    &liveness,
                                    idx,
                                    dst.0,
                                    avoid_a,
                                    avoid_b,
                                );
                                asm.emit_mul_x(rd, ra, rb);
                                rd
                            };
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache
                                .facts
                                .insert_bin_cse(CseBinOp::Mul, op_a, op_b, res_vn, rd);
                        }
                    }
                    BinaryIntOp::Div => {
                        if let Some(d) = cache
                            .known_const_val(b.0)
                            .filter(|&d| can_strength_reduce_div_const(d))
                        {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, ra, 31);
                            emit_const_div_mod_x(&mut asm, false, rd, ra, d);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, ra, rb);
                            asm.emit_sdiv_x(rd, ra, rb);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                        }
                    }
                    BinaryIntOp::Mod => {
                        if let Some(d) = cache
                            .known_const_val(b.0)
                            .filter(|&d| can_strength_reduce_div_const(d))
                        {
                            let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, ra, 31);
                            emit_const_div_mod_x(&mut asm, true, rd, ra, d);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, ra, rb);
                            asm.emit_sdiv_x(X12, ra, rb);
                            asm.emit_msub_x(rd, X12, rb, ra);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                        }
                    }
                    _ => unreachable!("verified scalar region rejected other BinaryIntOp"),
                }
            }
            Instruction::UnaryI { op, dst, src } => {
                let rs = cache.read_int(&mut asm, regs_reg, src.0, X10);
                let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, rs, 31);
                match op {
                    UnaryIntOp::Neg => asm.emit_neg_x(rd, rs),
                    UnaryIntOp::Abs => {
                        asm.emit_cmp_zero(rs);
                        asm.emit_csneg_x(rd, rs, rs, COND_GE);
                    }
                    UnaryIntOp::Inc => asm.emit_add_imm(rd, rs, 1),
                    UnaryIntOp::Dec => asm.emit_sub_imm(rd, rs, 1),
                }
                cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, regs_reg, a.0, X10);
                match op {
                    BitwiseOp::Not => {
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, ra, 31);
                        asm.emit_mvn_x(rd, ra);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    }
                    other => {
                        let rb = cache.read_int(&mut asm, regs_reg, b.0, X11);
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, ra, rb);
                        match other {
                            BitwiseOp::And => asm.emit_and_x(rd, ra, rb),
                            BitwiseOp::Or => asm.emit_orr_x(rd, ra, rb),
                            BitwiseOp::Xor => asm.emit_eor_x(rd, ra, rb),
                            BitwiseOp::Shl => asm.emit_lslv_x(rd, ra, rb),
                            BitwiseOp::Shr => asm.emit_asrv_x(rd, ra, rb),
                            BitwiseOp::Ushr => asm.emit_lsrv_x(rd, ra, rb),
                            BitwiseOp::Not => unreachable!(),
                        }
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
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
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if dst_dead {
                    cache.invalidate(dst.0);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    // CSET and STR preserve NZCV flags for any fused `B.cond`.
                    asm.emit_cset_x(rd, cond);
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                }
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cond ^ 1 } else { cond }));
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let da = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, a.0, 31);
                let db = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, b.0, da);
                let cur_out = cache.find_fp_hw(dst.0);
                let avoid_a = if cur_out == Some(da) { 31 } else { da };
                let avoid_b = if cur_out == Some(db) { 31 } else { db };
                let dd =
                    cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid_a, avoid_b);
                match op {
                    BinaryFloatOp::Add => asm.emit_fadd_d(dd, da, db),
                    BinaryFloatOp::Sub => asm.emit_fsub_d(dd, da, db),
                    BinaryFloatOp::Mul => asm.emit_fmul_d(dd, da, db),
                    BinaryFloatOp::Div => asm.emit_fdiv_d(dd, da, db),
                    _ => unreachable!("verified scalar region rejected BinaryFloatOp"),
                }
                cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
            }
            Instruction::UnaryF { op, dst, src } => {
                let ds = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, src.0, 31);
                let cur_out = cache.find_fp_hw(dst.0);
                let avoid = if cur_out == Some(ds) { 31 } else { ds };
                let dd = cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                match op {
                    UnaryFloatOp::Neg => asm.emit_fneg_d(dd, ds),
                    UnaryFloatOp::Abs => asm.emit_fabs_d(dd, ds),
                    UnaryFloatOp::Sqrt => asm.emit_fsqrt_d(dd, ds),
                    _ => unreachable!("verified scalar region rejected UnaryFloatOp"),
                }
                cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (op, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                    .expect("verified MathExtended unary f64");
                match op {
                    MathSubOpcode::AbsF64 | MathSubOpcode::SqrtF64 => {
                        let ds =
                            cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, src.0, 31);
                        let cur_out = cache.find_fp_hw(dst.0);
                        let avoid = if cur_out == Some(ds) { 31 } else { ds };
                        let dd =
                            cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, avoid, 31);
                        match op {
                            MathSubOpcode::AbsF64 => asm.emit_fabs_d(dd, ds),
                            MathSubOpcode::SqrtF64 => asm.emit_fsqrt_d(dd, ds),
                            _ => unreachable!(),
                        }
                        cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
                    }
                    MathSubOpcode::ExpF64 | MathSubOpcode::LogF64 => {
                        debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                        if let Some(ds) = cache.find_fp_hw(src.0) {
                            if ds != D0 {
                                asm.emit_fmov_d(D0, ds);
                            }
                        } else if let Some(bits) = cache.known_fp_const_bits(src.0) {
                            asm.emit_load_f64_bits(D0, bits, X10);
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
                            let dd = cache.alloc_float_dst(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                idx,
                                dst.0,
                                31,
                                31,
                            );
                            asm.emit_fmov_d(dd, D0);
                            cache.finish_float_d_store(&mut asm, regs_reg, dst.0, D0, need_mem);
                        }
                    }
                    _ => unreachable!("verified MathExtended unary f64"),
                }
            }
            Instruction::MemExtended { sub_op, operands } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let (list_r, val_r, count_r) =
                    decode_list_fill(*sub_op, operands).expect("verified MemExtended::ListFill");
                let ScalarSlotKind::ArrayView {
                    param_idx: list_param_reg,
                    ..
                } = item
                    .in_slot_kinds
                    .get(usize::from(list_r.0))
                    .copied()
                    .unwrap_or(ScalarSlotKind::Unknown)
                else {
                    unreachable!("verified ListFill ArrayView");
                };
                let elem_kind = item
                    .in_slot_kinds
                    .get(usize::from(val_r.0))
                    .copied()
                    .unwrap_or(ScalarSlotKind::Unknown);
                let packed_meta =
                    pack_list_fill_meta(list_param_reg, val_r.0, elem_kind, item.pc)
                        .expect("verified ListFill registers fit u8");

                // 1. Read unboxed `elem_raw` -> X10 and `count_raw` -> X11 before populating X0..X3.
                if elem_kind == ScalarSlotKind::Float {
                    if let Some(dhw) = cache.find_fp_hw(val_r.0) {
                        asm.emit_fmov_xd(X10, dhw);
                    } else if let Some(bits) = cache.known_fp_const_bits(val_r.0) {
                        asm.emit_mov_i64(X10, bits as i64);
                    } else {
                        asm.emit_ldr_x(X10, regs_reg, val_r.0);
                    }
                } else {
                    let rv = cache.read_int(&mut asm, regs_reg, val_r.0, X10);
                    if rv != X10 {
                        asm.emit_mov_reg(X10, rv);
                    }
                }
                let rc = cache.read_int(&mut asm, regs_reg, count_r.0, X11);
                if rc != X11 {
                    asm.emit_mov_reg(X11, rc);
                }

                // 2. Load 4-register AAPCS64 arguments (before SP adjustment in metered mode).
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, packed_meta as i64);
                asm.emit_mov_reg(X2, X10);
                asm.emit_mov_reg(X3, X11);

                if metered {
                    // Publish live retired count for pre-effect budget verification.
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_list_fill as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();

                // 3. Branch on 4-outcome bridge status in X0:
                //    0 = BRIDGE_OK -> retire +1 and continue natively at next_pc
                //    2 = BRIDGE_ERROR -> STATUS_RUNTIME_ERROR at item.pc (+1)
                //    3 = BRIDGE_DEOPT_AT_PC -> STATUS_DEOPT_TO_TIER0 at item.pc (+0)
                //    1 = BRIDGE_DEOPT_NEXT_PC -> STATUS_DEOPT_TO_TIER0 at item.next_pc (+1)
                asm.emit_cmp_imm(X0, 0);
                let ok_branch = asm.pos();
                asm.emit(0);

                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_branch = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_branch,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });

                asm.emit_cmp_imm(X0, BRIDGE_DEOPT_AT_PC);
                let at_pc_branch = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: at_pc_branch,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });

                if metered {
                    retire(&mut asm, 1);
                }
                let next_pc_branch = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: next_pc_branch,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.next_pc,
                    flush: DeoptFlushState::default(),
                });

                let ok_pos = asm.pos();
                asm.patch_branch(ok_branch, ok_pos, &PatchKind::BCond(COND_EQ))?;
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::CmpF { op, dst, a, b } => {
                let eff_op = if cache.known_fp_const_bits(b.0).is_some_and(is_ieee_zero) {
                    let da = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, a.0, 31);
                    asm.emit_fcmp_d_zero(da);
                    *op
                } else if cache.known_fp_const_bits(a.0).is_some_and(is_ieee_zero) {
                    let db = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, b.0, 31);
                    asm.emit_fcmp_d_zero(db);
                    flip_compare_op(*op)
                } else {
                    let da = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, a.0, 31);
                    let db = cache.read_float_cached(&mut asm, regs_reg, &liveness, idx, b.0, da);
                    asm.emit_fcmp_d(da, db);
                    *op
                };
                let cond = fcmp_to_cond(eff_op);
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if dst_dead {
                    cache.invalidate(dst.0);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    asm.emit_cset_x(rd, cond);
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                }
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cond ^ 1 } else { cond }));
            }
            Instruction::Len { dst, arr, .. } => {
                if item.in_slot_kinds[usize::from(arr.0)] == ScalarSlotKind::TextList {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let ra = cache.read_int(&mut asm, regs_reg, arr.0, X10);
                    if ra != X10 {
                        asm.emit_mov_reg(X10, ra);
                    }
                    let fast_done = if !metered {
                        asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                        asm.emit_ldrb(X9, X12, CTX_OFF_HAS_SLOW_GUARDS as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_guard = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X9, X12, (CTX_OFF_LIST_BITS / 8) as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_empty = asm.pos();
                        asm.emit(0);
                        asm.emit_cmp_x(X10, X9);
                        let slow_miss = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X10, X12, (CTX_OFF_LIST_LEN / 8) as u16);
                        let done_br = asm.pos();
                        asm.emit(0);
                        let slow_pos = asm.pos();
                        asm.patch_branch(slow_guard, slow_pos, &PatchKind::BCond(COND_NE))?;
                        asm.patch_branch(slow_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                        asm.patch_branch(slow_miss, slow_pos, &PatchKind::BCond(COND_NE))?;
                        Some(done_br)
                    } else {
                        None
                    };
                    let meta = pack_pc_meta(u16::from(LIST_OP_LEN), item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_movz_x(X3, 0, 0);
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(X12, jit_rt_list_op as *const () as usize as i64);
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                    asm.emit_ldr_x(X10, X12, 0);
                    if let Some(done_br) = fast_done {
                        let merge_pos = asm.pos();
                        asm.patch_branch(done_br, merge_pos, &PatchKind::B)?;
                    }
                    cache.clear();
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    if rd != X10 {
                        asm.emit_mov_reg(rd, X10);
                    }
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    if metered {
                        retire(&mut asm, 1);
                    }
                } else {
                let ScalarSlotKind::ArrayView { view_idx, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified Len requires ArrayView");
                };
                if let Some(n) = view_fixed_len(region, view_idx)
                    && let Ok(ni) = i64::try_from(n)
                {
                    if !need_mem && cache.can_bind_lazy_const(dst.0) {
                        cache.bind_lazy_const(dst.0, ni);
                    } else {
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_mov_i64(rd, ni);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                        cache.set_known_const(dst.0, Some(ni));
                    }
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    if let Some(len_hw) = pinned.view_len_reg(view_idx) {
                        if rd != len_hw {
                            asm.emit_mov_reg(rd, len_hw);
                        }
                    } else {
                        asm.emit_ldr_x(rd, X24, u16::from(view_idx) * 2 + 1);
                    }
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                }
                }
            }
            Instruction::GetE { dst, arr, idx: idx_reg } => {
                if item.in_slot_kinds[usize::from(arr.0)] == ScalarSlotKind::TextList {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let ra = cache.read_int(&mut asm, regs_reg, arr.0, X10);
                    if ra != X10 {
                        asm.emit_mov_reg(X10, ra);
                    }
                    let ri = cache.read_int(&mut asm, regs_reg, idx_reg.0, X11);
                    if ri != X11 {
                        asm.emit_mov_reg(X11, ri);
                    }
                    let fast_done = if !metered {
                        asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                        asm.emit_ldrb(X9, X12, CTX_OFF_HAS_SLOW_GUARDS as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_guard = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X9, X12, (CTX_OFF_LIST_BITS / 8) as u16);
                        asm.emit_cmp_zero(X9);
                        let slow_empty = asm.pos();
                        asm.emit(0);
                        asm.emit_cmp_x(X10, X9);
                        let slow_miss = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X9, X12, (CTX_OFF_LIST_LEN / 8) as u16);
                        asm.emit_cmp_x(X11, X9);
                        let slow_oob = asm.pos();
                        asm.emit(0);
                        asm.emit_ldr_x(X9, X12, (CTX_OFF_LIST_DATA / 8) as u16);
                        asm.emit_ldr_x_reg_scaled3(X10, X9, X11);
                        let done_br = asm.pos();
                        asm.emit(0);
                        let slow_pos = asm.pos();
                        asm.patch_branch(slow_guard, slow_pos, &PatchKind::BCond(COND_NE))?;
                        asm.patch_branch(slow_empty, slow_pos, &PatchKind::BCond(COND_EQ))?;
                        asm.patch_branch(slow_miss, slow_pos, &PatchKind::BCond(COND_NE))?;
                        asm.patch_branch(slow_oob, slow_pos, &PatchKind::BCond(COND_HS))?;
                        Some(done_br)
                    } else {
                        None
                    };
                    let meta = pack_pc_meta(u16::from(LIST_OP_GET), item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_reg(X3, X11);
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(X12, jit_rt_list_op as *const () as usize as i64);
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.emit_ldr_x(X12, SP, (ctx_off / 8) as u16);
                    asm.emit_ldr_x(X10, X12, 0);
                    if let Some(done_br) = fast_done {
                        let merge_pos = asm.pos();
                        asm.patch_branch(done_br, merge_pos, &PatchKind::B)?;
                    }
                    cache.clear();
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    if rd != X10 {
                        asm.emit_mov_reg(rd, X10);
                    }
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    if metered {
                        retire(&mut asm, 1);
                    }
                } else {
                let ScalarSlotKind::ArrayView { view_idx, elem, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified GetE requires ArrayView");
                };
                let idx_op = cache.cse_operand(idx_reg.0);
                if let Some((res_vn, hit_hw)) = cache.facts.find_gete_cse(view_idx, idx_op, elem) {
                    match elem {
                        ArrayElemKind::Float => cache.emit_float_cse_hit(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            hit_hw,
                            res_vn,
                            need_mem,
                        ),
                        ArrayElemKind::Int | ArrayElemKind::TaggedValue => cache.emit_int_cse_hit(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            hit_hw,
                            res_vn,
                            need_mem,
                        ),
                    }
                } else {
                    let fixed_len = view_fixed_len(region, view_idx);
                    let ridx = cache.read_int(&mut asm, regs_reg, idx_reg.0, X10);
                    if !index_bounds.proven(idx)
                        && !cache.facts.is_bound_checked(view_idx, fixed_len, idx_op)
                    {
                        // Unsigned `idx >= len` catches both negative and out-of-range indices.
                        if let Some(n) = fixed_len.filter(|&n| n < 4096) {
                            asm.emit_cmp_imm(ridx, n as u32);
                        } else {
                            let len_hw = pinned.load_view_len(&mut asm, view_idx, X11);
                            asm.emit_cmp_x(ridx, len_hw);
                        }
                        let oob_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: oob_idx,
                            branch_kind: PatchKind::BCond(COND_HS),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                        });
                        cache.facts.record_bound_checked(view_idx, fixed_len, idx_op);
                    }
                    let data_hw = pinned.load_view_data(&mut asm, view_idx, X12);
                    asm.emit_ldr_x_reg_scaled3(X11, data_hw, ridx);
                    match elem {
                        ArrayElemKind::Float => {
                            // 2-instruction quiet-NaN / NaN-box tag check (bit-exact).
                            asm.emit_ubfx_51_12(X12, X11);
                            asm.emit_cmp_imm(X12, 0xFFF);
                            let tag_idx = asm.pos();
                            asm.emit(0);
                            deopt_stubs.push(DeoptStub {
                                branch_word_index: tag_idx,
                                branch_kind: PatchKind::BCond(COND_EQ),
                                status: STATUS_DEOPT_TO_TIER0,
                                vbc_pc: item.pc,
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let dd = cache.alloc_float_dst(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                idx,
                                dst.0,
                                31,
                                31,
                            );
                            asm.emit_fmov_dx(dd, X11);
                            cache.finish_float_x_store(&mut asm, regs_reg, dst.0, X11, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_gete_cse(view_idx, idx_op, elem, res_vn, dd);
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                            asm.emit_sbfx_48(rd, X11);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_gete_cse(view_idx, idx_op, elem, res_vn, rd);
                        }
                        ArrayElemKind::TaggedValue => {
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                            if rd != X11 {
                                asm.emit_mov_reg(rd, X11);
                            }
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_gete_cse(view_idx, idx_op, elem, res_vn, rd);
                        }
                    }
                }
                }
            }
            Instruction::SetE { arr, idx: idx_reg, value: val } => {
                let ScalarSlotKind::ArrayView { view_idx, elem, writable: true, .. } =
                    item.in_slot_kinds[usize::from(arr.0)]
                else {
                    unreachable!("verified SetE requires writable ArrayView");
                };
                let idx_op = cache.cse_operand(idx_reg.0);
                let fixed_len = view_fixed_len(region, view_idx);
                let ridx = cache.read_int(&mut asm, regs_reg, idx_reg.0, X10);
                if !index_bounds.proven(idx)
                    && !cache.facts.is_bound_checked(view_idx, fixed_len, idx_op)
                {
                    if let Some(n) = fixed_len.filter(|&n| n < 4096) {
                        asm.emit_cmp_imm(ridx, n as u32);
                    } else {
                        let len_hw = pinned.load_view_len(&mut asm, view_idx, X12);
                        asm.emit_cmp_x(ridx, len_hw);
                    }
                    let oob_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: oob_idx,
                        branch_kind: PatchKind::BCond(COND_HS),
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                    });
                    cache
                        .facts
                        .record_bound_checked(view_idx, fixed_len, idx_op);
                }
                match elem {
                    ArrayElemKind::Float => {
                        if let Some(dv) = cache.find_fp_hw(val.0) {
                            asm.emit_fmov_xd(X11, dv);
                        } else if let Some(bits) = cache.known_fp_const_bits(val.0) {
                            asm.emit_mov_i64(X11, bits as i64);
                        } else {
                            asm.emit_ldr_x(X11, regs_reg, val.0);
                        }
                        asm.emit_ubfx_51_12(X12, X11);
                        asm.emit_cmp_imm(X12, 0xFFF);
                        let nan_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: nan_idx,
                            branch_kind: PatchKind::BCond(COND_EQ),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                        });
                        asm.emit_ubfx_48(X12, rval);
                        asm.emit_movz_x(X9, 0x7FF9, 3);
                        asm.emit_orr_x(X11, X12, X9);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, X12);
                        asm.emit_str_x_reg_scaled3(X11, data_hw, ridx);
                    }
                    ArrayElemKind::TaggedValue => {
                        unreachable!("verified SetE rejects TaggedValue")
                    }
                }
                let resident = match elem {
                    ArrayElemKind::Float => cache.find_fp_hw(val.0),
                    ArrayElemKind::Int => cache.find_hw(val.0),
                    ArrayElemKind::TaggedValue => None,
                };
                let value = resident.map(|hw| (cache.facts.vn_of(val.0), hw));
                cache.facts.after_sete(view_idx, idx_op, elem, value);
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
                        if let Some((res_vn, hit_dhw)) =
                            cache
                                .facts
                                .find_getf_cse(view_idx, field_slot, ScalarSlotKind::Float)
                        {
                            cache.emit_float_cse_hit(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_dhw,
                                res_vn,
                                need_mem,
                            );
                        } else {
                            let data_hw = pinned.load_view_data(&mut asm, view_idx, X10);
                            asm.emit_ldr_x(X11, data_hw, field_slot);
                            asm.emit_ubfx_51_12(X12, X11);
                            asm.emit_cmp_imm(X12, 0xFFF);
                            let nan_idx = asm.pos();
                            asm.emit(0);
                            deopt_stubs.push(DeoptStub {
                                branch_word_index: nan_idx,
                                branch_kind: PatchKind::BCond(COND_EQ),
                                status: STATUS_DEOPT_TO_TIER0,
                                vbc_pc: item.pc,
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let dd = cache.alloc_float_dst(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                idx,
                                dst.0,
                                31,
                                31,
                            );
                            asm.emit_fmov_dx(dd, X11);
                            cache.finish_float_x_store(&mut asm, regs_reg, dst.0, X11, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_getf_cse(
                                view_idx,
                                field_slot,
                                ScalarSlotKind::Float,
                                res_vn,
                                dd,
                            );
                        }
                    }
                    Some(ScalarSlotKind::Int) => {
                        if let Some((res_vn, hit_hw)) =
                            cache
                                .facts
                                .find_getf_cse(view_idx, field_slot, ScalarSlotKind::Int)
                        {
                            cache.emit_int_cse_hit(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                            asm.emit_sbfx_48(rd, X11);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_getf_cse(
                                view_idx,
                                field_slot,
                                ScalarSlotKind::Int,
                                res_vn,
                                rd,
                            );
                        }
                    }
                    Some(ScalarSlotKind::Bool) => {
                        if let Some((res_vn, hit_hw)) =
                            cache
                                .facts
                                .find_getf_cse(view_idx, field_slot, ScalarSlotKind::Bool)
                        {
                            cache.emit_int_cse_hit(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                            asm.emit_mov_reg(rd, X12);
                            cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_getf_cse(
                                view_idx,
                                field_slot,
                                ScalarSlotKind::Bool,
                                res_vn,
                                rd,
                            );
                        }
                    }
                    other => unreachable!("verified GetF unexpected field kind: {other:?}"),
                }
            }
            Instruction::SetF {
                obj,
                field_idx,
                value: val,
            } if matches!(
                item.in_slot_kinds[usize::from(obj.0)],
                ScalarSlotKind::OwnedRecord { .. }
            ) =>
            {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let store_kind = item
                    .resolved_field_kind
                    .expect("verified SetF on OwnedRecord field kind");
                let robj = cache.read_int(&mut asm, regs_reg, obj.0, X10);
                if robj != X10 {
                    asm.emit_mov_reg(X10, robj);
                }
                if store_kind == ScalarSlotKind::Float {
                    if let Some(dv) = cache.find_fp_hw(val.0) {
                        asm.emit_fmov_xd(X11, dv);
                    } else if let Some(bits) = cache.known_fp_const_bits(val.0) {
                        asm.emit_mov_i64(X11, bits as i64);
                    } else {
                        asm.emit_ldr_x(X11, regs_reg, val.0);
                    }
                } else {
                    let rval = cache.read_int(&mut asm, regs_reg, val.0, X11);
                    if rval != X11 {
                        asm.emit_mov_reg(X11, rval);
                    }
                }
                let meta = pack_record_field_meta(
                    *field_idx as u16,
                    record_field_kind_tag(store_kind),
                    item.pc,
                );
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_mov_i64(X1, meta as i64);
                asm.emit_mov_reg(X2, X10);
                asm.emit_mov_reg(X3, X11);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(
                    X12,
                    jit_rt_set_record_field as *const () as usize as i64,
                );
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                if metered {
                    retire(&mut asm, 1);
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
                        } else if let Some(bits) = cache.known_fp_const_bits(val.0) {
                            asm.emit_mov_i64(X11, bits as i64);
                        } else {
                            asm.emit_ldr_x(X11, regs_reg, val.0);
                        }
                        asm.emit_ubfx_51_12(X12, X11);
                        asm.emit_cmp_imm(X12, 0xFFF);
                        let nan_idx = asm.pos();
                        asm.emit(0);
                        deopt_stubs.push(DeoptStub {
                            branch_word_index: nan_idx,
                            branch_kind: PatchKind::BCond(COND_EQ),
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                cache.facts.clear_view_reads();
            }
            Instruction::Jmp { .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified Jmp target");
                if is_backedge {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, target_idx).is_empty());
                    let fuel_idx = asm.pos();
                    asm.emit(0); // cbz x23, fuel_deopt
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: fuel_idx,
                        branch_kind: PatchKind::Cbz(X23),
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                        flush: DeoptFlushState::default(),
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
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, target_idx).is_empty());
                    let skip_idx = asm.pos();
                    asm.emit(0);
                    let fuel_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: fuel_idx,
                        branch_kind: PatchKind::Cbz(X23),
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                        flush: DeoptFlushState::default(),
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
                    )?;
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
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, target_idx).is_empty());
                    let skip_idx = asm.pos();
                    asm.emit(0);
                    let fuel_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: fuel_idx,
                        branch_kind: PatchKind::Cbz(X23),
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                        flush: DeoptFlushState::default(),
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
                    asm.patch_branch(skip_idx, after, &PatchKind::BCond(cond ^ 1))?;
                }
            }
            Instruction::CallM {
                dst,
                receiver,
                args,
                ..
            } => {
                use crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind as DMK;

                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let dm_idx = item
                    .direct_method_idx
                    .expect("verified DirectMethodKind CallM");
                let spec = region.direct_methods[usize::from(dm_idx)];
                match spec.kind {
                    DMK::MapGet { .. } => {
                        let r0 = cache.read_int(&mut asm, regs_reg, spec.recv_reg, X10);
                        if r0 != X10 {
                            asm.emit_mov_reg(X10, r0);
                        }
                        let r1 = cache.read_int(&mut asm, regs_reg, spec.arg0_reg, X11);
                        if r1 != X11 {
                            asm.emit_mov_reg(X11, r1);
                        }
                    }
                    DMK::MapInsert { .. } => {
                        let r0 = cache.read_int(&mut asm, regs_reg, args.start.0, X10);
                        if r0 != X10 {
                            asm.emit_mov_reg(X10, r0);
                        }
                        let val_reg = args.start.0 + 1;
                        if spec.val_kind == ScalarSlotKind::Float {
                            let dv = cache.read_float_ro(&mut asm, regs_reg, val_reg, D0);
                            asm.emit_fmov_xd(X11, dv);
                        } else {
                            let r1 = cache.read_int(&mut asm, regs_reg, val_reg, X11);
                            if r1 != X11 {
                                asm.emit_mov_reg(X11, r1);
                            }
                        }
                    }
                    DMK::MaybeUnwrapOr { .. } => {
                        let r0 = cache.read_int(&mut asm, regs_reg, receiver.0, X10);
                        if r0 != X10 {
                            asm.emit_mov_reg(X10, r0);
                        }
                        if spec.val_kind == ScalarSlotKind::Float {
                            let dv = cache.read_float_ro(&mut asm, regs_reg, args.start.0, D0);
                            asm.emit_fmov_xd(X11, dv);
                        } else {
                            let r1 = cache.read_int(&mut asm, regs_reg, args.start.0, X11);
                            if r1 != X11 {
                                asm.emit_mov_reg(X11, r1);
                            }
                        }
                    }
                    DMK::MaybeUnwrap { .. } => {
                        let r0 = cache.read_int(&mut asm, regs_reg, receiver.0, X10);
                        if r0 != X10 {
                            asm.emit_mov_reg(X10, r0);
                        }
                        asm.emit_movz_x(X11, 0, 0);
                    }
                    DMK::None | DMK::ListJoin => unreachable!("unverified DirectMethodKind"),
                }
                asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                asm.emit_movz_x(X1, dm_idx, 0);
                asm.emit_mov_reg(X2, X10);
                asm.emit_mov_reg(X3, X11);
                if metered {
                    asm.emit_str_x(X6, X5, 0);
                    asm.emit_stp_pre(X5, X6, SP, -16);
                }
                asm.emit_mov_i64(X12, jit_rt_direct_method as *const () as usize as i64);
                asm.emit_blr(X12);
                if metered {
                    asm.emit_ldp_post(X5, X6, SP, 16);
                }
                cache.clear();
                asm.emit_cmp_imm(X0, 0);
                let ok_br = asm.pos();
                asm.emit(0);
                asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                let err_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: err_br,
                    branch_kind: PatchKind::BCond(COND_EQ),
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: spec.call_pc,
                    flush: DeoptFlushState::default(),
                });
                let deopt_br = asm.pos();
                asm.emit(0);
                deopt_stubs.push(DeoptStub {
                    branch_word_index: deopt_br,
                    branch_kind: PatchKind::B,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: spec.resume_pc,
                    flush: DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                asm.emit_ldr_x(X10, X11, 0);
                let returns_float = (matches!(
                    spec.kind,
                    DMK::MaybeUnwrapOr { .. } | DMK::MaybeUnwrap { .. }
                ) || matches!(
                    spec.fusion,
                    super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr { .. }
                )) && spec.val_kind == ScalarSlotKind::Float;
                if returns_float {
                    if let Some(dfw) = cache.find_promoted_float(dst.0) {
                        asm.emit_fmov_dx(dfw, X10);
                    } else {
                        let dd = cache.alloc_float_dst(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            idx,
                            dst.0,
                            31,
                            31,
                        );
                        asm.emit_fmov_dx(dd, X10);
                        cache.finish_float_d_store(&mut asm, regs_reg, dst.0, dd, need_mem);
                    }
                } else if let Some(phw) = cache.find_promoted_int(dst.0) {
                    asm.emit_mov_reg(phw, X10);
                } else {
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    if rd != X10 {
                        asm.emit_mov_reg(rd, X10);
                    }
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                }
                if metered {
                    retire(&mut asm, usize::from(spec.step_count));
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
                        cache.emit_load_float_const(
                            &mut asm,
                            regs_reg,
                            &liveness,
                            idx,
                            dst.0,
                            const_bits as u64,
                            need_mem,
                        );
                    } else if !need_mem && cache.can_bind_lazy_const(dst.0) {
                        cache.bind_lazy_const(dst.0, const_bits);
                    } else {
                        let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_mov_i64(rd, const_bits);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                        cache.set_known_const(dst.0, Some(const_bits));
                    }
                    idx += 1;
                    continue;
                }
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let nc = item.native_callee.as_deref().expect("verified native callee");
                if let Some(rc) = item.ref_call {
                    let ro = cache.read_int(&mut asm, regs_reg, rc.owner_reg.0, X10);
                    if ro != X10 {
                        asm.emit_mov_reg(X10, ro);
                    }
                    let meta = pack_ref_call_meta(
                        dst.0,
                        rc.owner_view_idx,
                        rc.dst_view_idx,
                        item.pc,
                    );
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_i64(X3, i64::from(nc.callee_func_id.0));
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(
                        X12,
                        jit_rt_call_native_ref_owner as *const () as usize as i64,
                    );
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    cache.clear();
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_DEOPT_NEXT_PC);
                    let next_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: rc.resume_pc,
                        flush: DeoptFlushState::default(),
                    });
                    let next_pos = asm.pos();
                    asm.patch_branch(next_br, next_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                    asm.emit_ldr_x(X10, X11, 0);
                    asm.emit_str_x(X10, regs_reg, dst.0);
                    let next_deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: next_deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.next_pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    if rc.dst_view_idx != 0xFF {
                        pinned.reload_view(&mut asm, rc.dst_view_idx);
                    }
                    asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                    if nc.callee_return_kind == ScalarSlotKind::Float {
                        asm.emit_ldr_d(D0, X11, 0);
                        if let Some(dfw) = cache.find_promoted_float(dst.0) {
                            asm.emit_fmov_d(dfw, D0);
                        } else {
                            let dd = cache.alloc_float_dst(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                idx,
                                dst.0,
                                31,
                                31,
                            );
                            asm.emit_fmov_d(dd, D0);
                            cache.finish_float_d_store(&mut asm, regs_reg, dst.0, D0, need_mem);
                        }
                    } else {
                        asm.emit_ldr_x(X10, X11, 0);
                        let rd =
                            cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        if rd != X10 {
                            asm.emit_mov_reg(rd, X10);
                        }
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                    }
                } else if nc.callee_is_bridged_tagged {
                    let arg0_reg = args.start.0;
                    let ra = cache.read_int(&mut asm, regs_reg, arg0_reg, X10);
                    if ra != X10 {
                        asm.emit_mov_reg(X10, ra);
                    }
                    let meta = pack_pc_meta(dst.0, item.pc);
                    asm.emit_ldr_x(X0, SP, (ctx_off / 8) as u16);
                    asm.emit_mov_i64(X1, meta as i64);
                    asm.emit_mov_reg(X2, X10);
                    asm.emit_mov_i64(X3, i64::from(nc.callee_func_id.0));
                    if metered {
                        asm.emit_str_x(X6, X5, 0);
                        asm.emit_stp_pre(X5, X6, SP, -16);
                    }
                    asm.emit_mov_i64(
                        X12,
                        jit_rt_call_native_tagged as *const () as usize as i64,
                    );
                    asm.emit_blr(X12);
                    if metered {
                        asm.emit_ldp_post(X5, X6, SP, 16);
                    }
                    cache.clear();
                    asm.emit_cmp_imm(X0, 0);
                    let ok_br = asm.pos();
                    asm.emit(0);
                    asm.emit_cmp_imm(X0, BRIDGE_ERROR);
                    let err_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: err_br,
                        branch_kind: PatchKind::BCond(COND_EQ),
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let deopt_br = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_br,
                        branch_kind: PatchKind::B,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_branch(ok_br, ok_pos, &PatchKind::BCond(COND_EQ))?;
                    asm.emit_ldr_x(X11, SP, (ctx_off / 8) as u16);
                    asm.emit_ldr_x(X10, X11, 0);
                    let rd = cache.alloc_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                    if rd != X10 {
                        asm.emit_mov_reg(rd, X10);
                    }
                    cache.finish_int_store(&mut asm, regs_reg, dst.0, rd, need_mem);
                } else if let Some(fast_ptr) = nc.fast_entry_ptr {
                    if nc.callee_return_kind == ScalarSlotKind::Float {
                        // Fast register-only Float leaf call `(D0..D3) -> D0`.
                        // Ascending order `0..count` has zero swap cycles because
                        // `FP_CACHE_REGS = [3,4,5,6,7,16,17,18]` only overlaps `D3` (written last).
                        for k in 0..u16::from(args.count) {
                            let arg_reg = args.start.0 + k;
                            let target_d = FLOAT_LEAF_D_MAP[usize::from(k)];
                            if let Some(dfw) = cache.find_fp_hw(arg_reg) {
                                if dfw != target_d {
                                    asm.emit_fmov_d(target_d, dfw);
                                }
                            } else if let Some(bits) = cache.known_fp_const_bits(arg_reg) {
                                asm.emit_load_f64_bits(target_d, bits, X10);
                            } else {
                                asm.emit_ldr_d(target_d, regs_reg, arg_reg);
                            }
                        }
                        asm.emit_mov_i64(X12, fast_ptr as i64);
                        asm.emit_blr(X12);
                        cache.clear();
                        if let Some(dfw) = cache.find_promoted_float(dst.0) {
                            asm.emit_fmov_d(dfw, D0);
                        } else {
                            let dd = cache.alloc_float_dst(
                                &mut asm,
                                regs_reg,
                                &liveness,
                                idx,
                                dst.0,
                                31,
                                31,
                            );
                            asm.emit_fmov_d(dd, D0);
                            cache.finish_float_d_store(&mut asm, regs_reg, dst.0, D0, need_mem);
                        }
                    } else {
                        // Fast register-only Int/Bool leaf call `(X0..X3) -> X0`.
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
                            asm.emit_mov_reg(CACHE_REGS[0], X0);
                            cache.bind_exact(dst.0, CACHE_REGS[0], None);
                            cache.finish_int_store(
                                &mut asm,
                                regs_reg,
                                dst.0,
                                CACHE_REGS[0],
                                need_mem,
                            );
                        }
                    }
                } else {
                    let callee_slots =
                        u32::from(nc.callee_reg_count).max(u32::from(args.count)).max(1);
                    let regs_bytes = (callee_slots * 8 + 15) & !15;
                    let window = super::backend::call_view_window(region, item);
                    let views_bytes = if window.is_some() {
                        0
                    } else {
                        item.call_view_map.map_or(0, |(_, c)| u32::from(c) * 16)
                    };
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
                        } else if arg_kind == ScalarSlotKind::Float {
                            if let Some(dfw) = cache.find_fp_hw(arg_reg) {
                                asm.emit_str_d(dfw, SP, k);
                            } else if let Some(bits) = cache.known_fp_const_bits(arg_reg) {
                                asm.emit_mov_i64(X10, bits as i64);
                                asm.emit_str_x(X10, SP, k);
                            } else {
                                asm.emit_ldr_x(X10, regs_reg, arg_reg);
                                asm.emit_str_x(X10, SP, k);
                            }
                        } else {
                            let r = cache.read_int(&mut asm, regs_reg, arg_reg, X10);
                            asm.emit_str_x(r, SP, k);
                        }
                    }
                    if let Some(first) = window {
                        asm.emit_add_imm(X4, X24, u32::from(first) * 16);
                    } else if let Some((map, count)) = item.call_view_map {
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
                    // Both paths need the child's remaining fuel. Only normal
                    // return initializes out_slot. The cold stub pops its own frame.
                    if sync_fuel {
                        asm.emit_ldr_x(X23, X20, 0);
                    }
                    let deopt_idx = asm.pos();
                    asm.emit(0);
                    deopt_stubs.push(DeoptStub {
                        branch_word_index: deopt_idx,
                        branch_kind: PatchKind::ChildFailed,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: DeoptFlushState {
                            child_frame_bytes: frame_bytes,
                            ..Default::default()
                        },
                    });
                    asm.emit_ldr_x(X10, SP, out_slot);
                    asm.emit_add_sp_imm(frame_bytes);
                    if let Some(phw) = cache.find_promoted_int(dst.0) {
                        asm.emit_mov_reg(phw, X10);
                    } else if let Some(dfw) = cache.find_promoted_float(dst.0) {
                        asm.emit_fmov_dx(dfw, X10);
                    } else if matches!(
                        nc.callee_return_kind,
                        ScalarSlotKind::Int | ScalarSlotKind::Bool
                    ) {
                        asm.emit_mov_reg(CACHE_REGS[0], X10);
                        cache.bind_exact(dst.0, CACHE_REGS[0], None);
                        cache.finish_int_store(&mut asm, regs_reg, dst.0, CACHE_REGS[0], need_mem);
                    } else if nc.callee_return_kind == ScalarSlotKind::Float {
                        let dd =
                            cache.alloc_float_dst(&mut asm, regs_reg, &liveness, idx, dst.0, 31, 31);
                        asm.emit_fmov_dx(dd, X10);
                        cache.finish_float_x_store(&mut asm, regs_reg, dst.0, X10, need_mem);
                    } else {
                        asm.emit_str_x(X10, regs_reg, dst.0);
                    }
                }
            }
            Instruction::Ret { value } => {
                let kind = item
                    .in_slot_kinds
                    .get(usize::from(value.0))
                    .copied()
                    .unwrap_or(ScalarSlotKind::Unknown);
                let rv = if matches!(
                    kind,
                    ScalarSlotKind::Int
                        | ScalarSlotKind::Bool
                        | ScalarSlotKind::TaggedValue
                        | ScalarSlotKind::OwnedRecord { .. }
                        | ScalarSlotKind::ArrayView {
                            param_idx: LOCAL_OWNED_VIEW_PARAM,
                            ..
                        }
                ) {
                    cache.read_int(&mut asm, regs_reg, value.0, X10)
                } else if kind == ScalarSlotKind::Float {
                    if let Some(dhw) = cache.find_fp_hw(value.0) {
                        asm.emit_fmov_xd(X10, dhw);
                    } else if let Some(bits) = cache.known_fp_const_bits(value.0) {
                        asm.emit_mov_i64(X10, bits as i64);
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
    let mut seen = pred_counts;
    let mut deopt_pcs = List::with_capacity(deopt_stubs.len().min(seen.len()));
    let mut previous = super::backend::ColdExit::default();
    for stub in deopt_stubs.iter() {
        let stub_pos = asm.pos();
        if let Some(target) = previous.reuse(stub.vbc_pc, stub.status, &stub.flush, stub_pos) {
            asm.patch_branch(stub.branch_word_index, target, &stub.branch_kind)?;
            continue;
        }
        asm.patch_branch(stub.branch_word_index, stub_pos, &stub.branch_kind)?;
        if stub.flush.child_frame_bytes != 0 {
            asm.emit_add_sp_imm(stub.flush.child_frame_bytes);
        }
        let sidx = super::backend::record_deopt_pc(region, &mut seen, &mut deopt_pcs, stub.vbc_pc);
        // The common liveness pass must preserve every scalar restored at this PC.
        debug_assert!(region.instructions[sidx].in_slot_kinds.iter().enumerate().all(
            |(r, kind)| !kind.is_live_value() || liveness.is_live_in(sidx, r as u16)
        ));
        // Materialize live dirty cached registers and lazy constants onto
        // `[regs_reg, r*8]` only on this cold guard-exit path (before `X0` is
        // overwritten with `stub.status` in leaf entries).
        for &(vbc_reg, hw) in &stub.flush.gprs[..stub.flush.gprs_len] {
            asm.emit_str_x(hw, regs_reg, vbc_reg);
        }
        for &(vbc_reg, dhw) in &stub.flush.fps[..stub.flush.fps_len] {
            asm.emit_str_d(dhw, regs_reg, vbc_reg);
        }
        for &(vbc_reg, val) in stub.flush.consts.iter() {
            asm.emit_mov_i64(X10, val);
            asm.emit_str_x(X10, regs_reg, vbc_reg);
        }
        if track_fuel {
            asm.emit_str_x(X23, X20, 0);
        }
        if metered {
            if stub.status == STATUS_RUNTIME_ERROR {
                retire(&mut asm, unpaid_prefix[sidx] + 1);
            } else if stub.status != STATUS_FUEL_EXHAUSTED {
                retire(&mut asm, unpaid_prefix[sidx]);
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
            asm.patch_branch(ep.word_index, epilogue_pos, &PatchKind::B)?;
        }
        let deopt_target = if cache.has_promoted_scalars() {
            deopt_flush_pos
        } else {
            epilogue_pos
        };
        for ep in deopt_epilogue_patches.iter() {
            asm.patch_branch(ep.word_index, deopt_target, &PatchKind::B)?;
        }
    }

    for patch in patches.iter() {
        let target_word = instr_word_offsets[patch.target_instr];
        asm.patch_branch(patch.word_index, target_word, &patch.kind)?;
    }

    let mut code = List::with_capacity(asm.byte_pos()? as usize);
    for &w in asm.words.iter() {
        code.extend_from_slice(&w.to_le_bytes());
    }
    Ok(EmittedAArch64 {
        code,
        pc_map,
        deopt_pcs,
        fast_entry_offset: None,
    })
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_sete_forward.rs"]
mod sete_forward;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_branch_limits.rs"]
mod branch_limits;
