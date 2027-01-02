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

use super::block_facts::{BlockFacts, CseBinOp, CseOperand};
use super::backend::{
    can_strength_reduce_div_const, compute_branch_pred_counts,
    compute_region_liveness, NativePlan, NativeTarget,
    decode_list_fill, runtime_text_args, find_fused_branch_target, has_math_helper_calls,
    has_x86_cvt_fi_calls, is_float_fast_leaf_eligible, is_fused_cmp_dst_dead,
    is_runtime_bridge_item, jit_f64_to_i64_ceil, jit_f64_to_i64_floor, jit_f64_to_i64_round,
    jit_f64_to_i64_trunc, jit_math_exp_f64, jit_math_ln_f64, runtime_list_text_drop_base,
    runtime_maybe_scalar_drop_base, runtime_owned_record_drop_type_id, runtime_scalar_array_type,
    signed_div_magic, try_match_diamond,
    view_fixed_len, ArmFloatBinOp, ArmFloatDepth1, ArmFloatExpr, ArmFloatLeaf, ArmFloatUnOp,
    ArmIntBinOp, ArmIntDepth1, ArmIntExpr, ArmIntLeaf, ArmIntUnOp, DiamondCmp, DiamondValue,
    EmittedCode, LoopGprAlloc, PcMapEntry, RegionLiveness, X86CallingConv,
    STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO, STATUS_FUEL_EXHAUSTED, STATUS_NORMAL_RETURN,
    STATUS_RUNTIME_ERROR,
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

#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_x86.rs"]
mod borrowed_x86;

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
const CC_B: u8 = 0x2; // unsigned < (CF=1)
const CC_AE: u8 = 0x3; // unsigned >= (CF=0)
const CC_E: u8 = 0x4; // == (ZF=1)
const CC_NE: u8 = 0x5; // != (ZF=0)
const CC_BE: u8 = 0x6; // unsigned <= (CF=1 || ZF=1)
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

    /// `movzx r64, byte ptr [base + disp]` — unsigned byte load zero-extended to 64 bits.
    fn emit_load_u8(&mut self, dst: u8, base: u8, disp: i32) {
        self.emit_rex(true, dst, 0, base);
        self.extend(&[0x0F, 0xB6]);
        self.emit_modrm_disp(dst, base, disp);
    }

    /// `mov r32, dword ptr [base + disp]` — unsigned 32-bit load zero-extended to 64 bits.
    fn emit_load_u32(&mut self, dst: u8, base: u8, disp: i32) {
        self.emit_rex(false, dst, 0, base);
        self.push(0x8B);
        self.emit_modrm_disp(dst, base, disp);
    }

    /// `and r64, imm32` (sign-extended 32-bit immediate).
    fn emit_and_imm32(&mut self, dst: u8, imm: i32) {
        self.emit_rex(true, 0, 0, dst);
        self.push(0x81);
        self.emit_modrm_reg(4, dst);
        self.extend(&imm.to_le_bytes());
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

    /// 3-operand signed multiply `dst = src * imm` (`REX.W 6B/69 /r imm`).
    /// Does not clobber `src`.
    fn emit_imul_rri(&mut self, dst: u8, src: u8, imm: i32) {
        self.emit_rex(true, dst, 0, src);
        if (-128..=127).contains(&imm) {
            self.push(0x6B);
            self.emit_modrm_reg(dst, src);
            self.push(imm as i8 as u8);
        } else {
            self.push(0x69);
            self.emit_modrm_reg(dst, src);
            self.extend(&imm.to_le_bytes());
        }
    }

    /// Compact quiet-NaN / NaN-box tag check on `RAX`: branches on `CC_E` iff
    /// `(RAX & 0x7FF8_0000_0000_0000) == 0x7FF8_0000_0000_0000`. Clobbers only `R11`.
    fn emit_float_nan_check_rax(&mut self) -> usize {
        self.emit_mov_rr(R11, RAX);
        self.emit_shl_imm(R11, 1);
        self.emit_shr_imm(R11, 52);
        self.emit_cmp_imm(R11, 0xFFF);
        self.emit_jcc_rel32_placeholder(CC_E)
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

    /// All ordinary children return a u32 status. Upper RAX bits are
    /// outside the entry ABI, including between two borrowed readers.
    fn emit_child_failure_branch(&mut self) -> usize {
        self.extend(&[0x85, 0xC0]); // test eax, eax
        self.emit_jcc_rel32_placeholder(CC_NE)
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

    /// `XORPD xmm1, xmm2` (`66 [REX] 0F 57 /r`): 0-cycle zero-idiom for `+0.0` when `dst == src`.
    fn emit_xorpd_rr(&mut self, dst: u8, src: u8) {
        self.push(0x66);
        self.emit_rex(false, dst, 0, src);
        self.extend(&[0x0F, 0x57]);
        self.emit_modrm_reg(dst, src);
    }

    /// `CMPSD xmm1, xmm2, imm8` (`F2 [REX] 0F C2 /r imm8`): IEEE-754 scalar
    /// double predicate (`0 = EQ`, `4 = NEQ`), yielding all-1s or all-0s in low 64 bits.
    fn emit_cmpsd_rri(&mut self, dst: u8, src: u8, imm8: u8) {
        self.push(0xF2);
        self.emit_rex(false, dst, 0, src);
        self.extend(&[0x0F, 0xC2]);
        self.emit_modrm_reg(dst, src);
        self.push(imm8);
    }

    /// Load an arbitrary IEEE-754 binary64 bit pattern into `xd`, using 0-cycle
    /// `XORPD xd, xd` for `+0.0` and `mov_i64 + movq` otherwise.
    fn emit_load_f64_bits_xmm(&mut self, xd: u8, bits: u64, scratch_gpr: u8) {
        if bits == 0 {
            self.emit_xorpd_rr(xd, xd);
        } else {
            self.emit_mov_i64(scratch_gpr, bits as i64);
            self.emit_movq_xmm_gpr(xd, scratch_gpr);
        }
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

    #[inline]
    fn reload_view(&self, asm: &mut X86Assembler, view_idx: u8) {
        if let Some(hw) = self.view_data_reg(view_idx) {
            asm.emit_load_i64(hw, R12, i32::from(view_idx) * 16);
        }
        if let Some(hw) = self.view_len_reg(view_idx) {
            asm.emit_load_i64(hw, R12, i32::from(view_idx) * 16 + 8);
        }
    }
}

/// Emit constant 64-bit signed multiply `dst = src * c` using `shl`/`neg`/`imul rri`.
fn try_emit_mul_const_x86(asm: &mut X86Assembler, dst: u8, src: u8, c: i64) -> bool {
    match c {
        0 => {
            asm.emit_mov_i64(dst, 0);
            true
        }
        1 => {
            asm.emit_mov_rr(dst, src);
            true
        }
        -1 => {
            asm.emit_mov_rr(dst, src);
            asm.emit_neg(dst);
            true
        }
        v if v > 0 && (v as u64).is_power_of_two() => {
            asm.emit_mov_rr(dst, src);
            asm.emit_shl_imm(dst, v.trailing_zeros() as u8);
            true
        }
        v => {
            if let Ok(imm) = i32::try_from(v) {
                asm.emit_imul_rri(dst, src, imm);
                true
            } else {
                false
            }
        }
    }
}

/// Snapshot of live dirty `X86RegCache` entries and lazy constants that a cold
/// straight-line guard `DeoptStub` must flush to `[RBX + r*8]` only if the
/// guard actually triggers (zero hot-path store cost).
#[derive(Default, PartialEq, Eq)]
struct X86DeoptFlushState {
    // Only a failed ordinary child still has an outgoing frame to release.
    child_frame_bytes: i32,
    gprs: [(u16, u8); 5],
    gprs_len: usize,
    fps: [(u16, u8); 8],
    fps_len: usize,
    consts: List<(u16, i64)>,
}

impl X86DeoptFlushState {
    #[inline]
    fn is_empty(&self) -> bool {
        self.child_frame_bytes == 0
            && self.gprs_len == 0
            && self.fps_len == 0
            && self.consts.is_empty()
    }
}

/// Basic-block GPR + XMM register cache with deopt-aware store elision
/// (`dirty` + spill-on-eviction + cold guard-stub materialization), O(1)
/// epoch-based `clear()`, local value numbering & CSE, redundant bounds-check
/// elimination, FP-constant reuse, lazy constant folding, and whole-region loop
/// promoted registers (`R15` for hot Int; `XMM10..XMM15` on call-free SysV).
struct X86RegCache {
    gpr_regs: &'static [u8],
    gprs: [Option<(u16, u8, bool)>; 5],
    next_gpr: usize,
    fp_regs: &'static [u8],
    fps: [Option<(u16, u8, bool)>; 8],
    next_fp: usize,
    epoch: u32,
    const_epoch: [u32; 256],
    const_vals: [i64; 256],
    const_dirty_epoch: [u32; 256],
    dirty_const_regs: List<u16>,
    fp_const_epoch: [u32; 256],
    fp_const_vals: [u64; 256],
    facts: BlockFacts<u8>,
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
            epoch: 1,
            const_epoch: [0; 256],
            const_vals: [0; 256],
            const_dirty_epoch: [0; 256],
            dirty_const_regs: List::new(),
            fp_const_epoch: [0; 256],
            fp_const_vals: [0; 256],
            facts: BlockFacts::default(),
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
    fn cse_operand(&mut self, vbc: u16) -> CseOperand {
        if let Some(c) = self.known_const_val(vbc) {
            CseOperand::Const(c)
        } else {
            CseOperand::Vn(self.facts.vn_of(vbc))
        }
    }

    #[inline]
    fn finish_int_store(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        dst: u16,
        hw: u8,
        need_mem: bool,
    ) {
        if self.is_promoted_gpr(dst) {
            return;
        }
        if need_mem {
            asm.emit_store_i64(regs_base, i32::from(dst) * 8, hw);
            for s in &mut self.gprs[..self.gpr_regs.len()] {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = false;
                }
            }
        } else {
            let mut marked = false;
            for s in &mut self.gprs[..self.gpr_regs.len()] {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = true;
                    marked = true;
                }
            }
            if !marked {
                asm.emit_store_i64(regs_base, i32::from(dst) * 8, hw);
            }
        }
    }

    #[inline]
    fn finish_float_xmm_store(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        dst: u16,
        xmm: u8,
        need_mem: bool,
    ) {
        if self.is_promoted_fp(dst) {
            return;
        }
        if need_mem {
            asm.emit_movsd_store(regs_base, i32::from(dst) * 8, xmm);
            for s in &mut self.fps[..self.fp_regs.len()] {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = false;
                }
            }
        } else {
            let mut marked = false;
            for s in &mut self.fps[..self.fp_regs.len()] {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = true;
                    marked = true;
                }
            }
            if !marked {
                asm.emit_movsd_store(regs_base, i32::from(dst) * 8, xmm);
            }
        }
    }

    #[inline]
    fn finish_float_gpr_store(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        dst: u16,
        gpr: u8,
        need_mem: bool,
    ) {
        if self.is_promoted_fp(dst) {
            return;
        }
        if need_mem {
            asm.emit_store_i64(regs_base, i32::from(dst) * 8, gpr);
            for s in &mut self.fps[..self.fp_regs.len()] {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = false;
                }
            }
        } else {
            let mut marked = false;
            for s in &mut self.fps[..self.fp_regs.len()] {
                if let Some((r, _, dirty)) = s
                    && *r == dst
                {
                    *dirty = true;
                    marked = true;
                }
            }
            if !marked {
                asm.emit_store_i64(regs_base, i32::from(dst) * 8, gpr);
            }
        }
    }

    #[inline]
    fn can_bind_lazy_const(&self, dst: u16) -> bool {
        usize::from(dst) < self.const_epoch.len() && !self.is_promoted_gpr(dst)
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
        }
    }

    #[inline]
    fn known_fp_const_bits(&self, vbc: u16) -> Option<u64> {
        let idx = usize::from(vbc);
        (idx < self.fp_const_epoch.len() && self.fp_const_epoch[idx] == self.epoch)
            .then(|| self.fp_const_vals[idx])
    }

    #[inline]
    fn find_fp_const_hw(&self, bits: u64) -> Option<u8> {
        for &(r, xhw, _) in self.fps[..self.fp_regs.len()].iter().flatten() {
            if self.known_fp_const_bits(r) == Some(bits) {
                return Some(xhw);
            }
        }
        for &(r, xhw) in &self.promoted_fps[..self.promoted_fps_len] {
            if self.known_fp_const_bits(r) == Some(bits) {
                return Some(xhw);
            }
        }
        None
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

    fn clear(&mut self) {
        self.gprs = [None; 5];
        self.next_gpr = 0;
        self.fps = [None; 8];
        self.next_fp = 0;
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            self.const_epoch = [0; 256];
            self.const_dirty_epoch = [0; 256];
            self.fp_const_epoch = [0; 256];
        }
        self.dirty_const_regs.clear();
        self.facts.clear();
    }

    /// Snapshot every live dirty cached GPR, cached XMM, and lazy constant that
    /// must be flushed to `[RBX + r*8]` if a straight-line deopt guard at
    /// `resume_idx` actually fires.
    fn snapshot_dirty_for_deopt(
        &self,
        liveness: &RegionLiveness,
        resume_idx: usize,
    ) -> X86DeoptFlushState {
        let mut out = X86DeoptFlushState::default();
        for &(r, hw, dirty) in self.gprs[..self.gpr_regs.len()].iter().flatten() {
            if dirty && liveness.is_live_in(resume_idx, r) {
                out.gprs[out.gprs_len] = (r, hw);
                out.gprs_len += 1;
            }
        }
        for &(r, xhw, dirty) in self.fps[..self.fp_regs.len()].iter().flatten() {
            if dirty && liveness.is_live_in(resume_idx, r) {
                out.fps[out.fps_len] = (r, xhw);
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
        out
    }

    #[inline]
    fn find_gpr(&self, vbc: u16) -> Option<u8> {
        if let Some(hw) = self.find_promoted_gpr(vbc) {
            return Some(hw);
        }
        for &(r, hw, _) in self.gprs[..self.gpr_regs.len()].iter().flatten() {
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
        for &(r, hw, _) in self.fps[..self.fp_regs.len()].iter().flatten() {
            if r == vbc {
                return Some(hw);
            }
        }
        None
    }

    #[inline]
    fn known_const_val(&self, vbc: u16) -> Option<i64> {
        let idx = usize::from(vbc);
        (idx < self.const_epoch.len() && self.const_epoch[idx] == self.epoch)
            .then(|| self.const_vals[idx])
    }

    #[inline]
    fn const_i32(&self, vbc: u16) -> Option<i32> {
        self.known_const_val(vbc)
            .and_then(|v| i32::try_from(v).ok())
    }

    fn invalidate_gpr_slot_only(&mut self, vbc: u16) {
        for s in &mut self.gprs[..self.gpr_regs.len()] {
            if s.is_some_and(|(r, _, _)| r == vbc) {
                *s = None;
            }
        }
        let idx = usize::from(vbc);
        if idx < self.const_epoch.len() {
            self.const_epoch[idx] = 0;
            self.const_dirty_epoch[idx] = 0;
        }
    }

    fn invalidate_fp_slot_only(&mut self, vbc: u16) {
        for s in &mut self.fps[..self.fp_regs.len()] {
            if s.is_some_and(|(r, _, _)| r == vbc) {
                *s = None;
            }
        }
        let idx = usize::from(vbc);
        if idx < self.fp_const_epoch.len() {
            self.fp_const_epoch[idx] = 0;
        }
    }

    fn invalidate(&mut self, vbc: u16) {
        self.invalidate_gpr_slot_only(vbc);
        self.invalidate_fp_slot_only(vbc);
        self.facts.set_reg_vn(vbc, 0);
    }

    /// Read-only GPR read (for diamond evaluation without mutating cache slots).
    fn read_int_ro(&self, asm: &mut X86Assembler, regs_base: u8, vbc: u16, scratch: u8) -> u8 {
        if let Some(hw) = self.find_gpr(vbc) {
            return hw;
        }
        if let Some(c) = self.known_const_val(vbc) {
            asm.emit_mov_i64(scratch, c);
            return scratch;
        }
        asm.emit_load_i64(scratch, regs_base, i32::from(vbc) * 8);
        scratch
    }

    fn read_int(&mut self, asm: &mut X86Assembler, regs_base: u8, vbc: u16, scratch: u8) -> u8 {
        if let Some(hw) = self.find_gpr(vbc) {
            return hw;
        }
        if let Some(c) = self.known_const_val(vbc) {
            asm.emit_mov_i64(scratch, c);
            return scratch;
        }
        let disp = i32::from(vbc) * 8;
        for (i, &hw) in self.gpr_regs.iter().enumerate() {
            if self.gprs[i].is_none() && !self.facts.is_gpr_in_cse(hw) {
                asm.emit_load_i64(hw, regs_base, disp);
                self.facts.invalidate_cse_gpr(hw);
                self.gprs[i] = Some((vbc, hw, false));
                return hw;
            }
        }
        for (i, &hw) in self.gpr_regs.iter().enumerate() {
            if self.gprs[i].is_none() {
                asm.emit_load_i64(hw, regs_base, disp);
                self.facts.invalidate_cse_gpr(hw);
                self.gprs[i] = Some((vbc, hw, false));
                return hw;
            }
        }
        asm.emit_load_i64(scratch, regs_base, disp);
        scratch
    }

    /// Read-only XMM read (never mutates cache slots; loads into `scratch_xmm` on miss).
    fn read_float_ro(
        &self,
        asm: &mut X86Assembler,
        regs_base: u8,
        vbc: u16,
        scratch_xmm: u8,
    ) -> u8 {
        if let Some(hw) = self.find_fp(vbc) {
            return hw;
        }
        asm.emit_movsd_load(scratch_xmm, regs_base, i32::from(vbc) * 8);
        scratch_xmm
    }

    /// Read a Float VBC register's raw 64-bit IEEE-754 bits directly into `dst_gpr`
    /// without mutating cache state (for `R10`/`R11` branchless Float diamonds).
    fn read_float_bits_to_gpr(
        &self,
        asm: &mut X86Assembler,
        regs_base: u8,
        vbc: u16,
        dst_gpr: u8,
    ) {
        if let Some(xhw) = self.find_fp(vbc) {
            asm.emit_movq_gpr_xmm(dst_gpr, xhw);
        } else if let Some(bits) = self.known_fp_const_bits(vbc) {
            asm.emit_mov_i64(dst_gpr, bits as i64);
        } else {
            asm.emit_load_i64(dst_gpr, regs_base, i32::from(vbc) * 8);
        }
    }

    /// Load an IEEE-754 f64 constant into `dst`, exploiting basic-block FP-const
    /// reuse (`movapd`) and 0-cycle `XORPD xd, xd` for `+0.0`.
    #[allow(clippy::too_many_arguments)]
    fn emit_load_float_const(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        bits: u64,
        need_mem: bool,
    ) {
        if let Some(hit_xhw) = self.find_fp_const_hw(bits) {
            if self.find_fp(dst) == Some(hit_xhw) {
                self.invalidate_gpr_slot_only(dst);
                self.set_fp_const(dst, Some(bits));
                self.finish_float_xmm_store(asm, regs_base, dst, hit_xhw, need_mem);
                return;
            }
            if bits != 0 {
                let xd = self.alloc_fp_dst(asm, regs_base, liveness, cur_idx, dst, hit_xhw, 255);
                asm.emit_movapd_rr(xd, hit_xhw);
                self.finish_float_xmm_store(asm, regs_base, dst, xd, need_mem);
                self.set_fp_const(dst, Some(bits));
                return;
            }
        }
        let xd = self.alloc_fp_dst(asm, regs_base, liveness, cur_idx, dst, 255, 255);
        asm.emit_load_f64_bits_xmm(xd, bits, R10);
        self.finish_float_xmm_store(asm, regs_base, dst, xd, need_mem);
        self.set_fp_const(dst, Some(bits));
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_gpr_dst(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        avoid_a: u8,
        avoid_b: u8,
    ) -> u8 {
        self.invalidate_fp_slot_only(dst);
        self.set_known_const(dst, None);
        self.facts.set_reg_vn(dst, 0);
        if let Some(hw) = self.find_promoted_gpr(dst) {
            self.facts.invalidate_cse_gpr(hw);
            return hw;
        }
        let len = self.gpr_regs.len();
        for s in &mut self.gprs[..len] {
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
        let mut chosen: Option<usize> = None;
        for pass in 0..4u8 {
            for i in 0..len {
                let hw = self.gpr_regs[i];
                if hw == avoid_a || hw == avoid_b {
                    continue;
                }
                let ok = match (pass, self.gprs[i]) {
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
                for step in 0..len {
                    let i = (self.next_gpr + step) % len;
                    let hw = self.gpr_regs[i];
                    if hw == avoid_a || hw == avoid_b {
                        continue;
                    }
                    if pass == 0 && self.gprs[i].is_some_and(|(_, _, d)| d) {
                        continue;
                    }
                    self.next_gpr = (i + 1) % len;
                    chosen = Some(i);
                    break;
                }
                if chosen.is_some() {
                    break;
                }
            }
        }
        let idx = chosen.unwrap_or(0);
        if let Some((old_r, old_hw, true)) = self.gprs[idx]
            && liveness.is_live_in(cur_idx, old_r)
        {
            asm.emit_store_i64(regs_base, i32::from(old_r) * 8, old_hw);
        }
        let hw = self.gpr_regs[idx];
        self.facts.invalidate_cse_gpr(hw);
        self.gprs[idx] = Some((dst, hw, false));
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
            if self.fps[i].is_none() && hw != avoid && !self.facts.is_fp_in_cse(hw) {
                asm.emit_movsd_load(hw, regs_base, disp);
                self.facts.invalidate_cse_fp(hw);
                self.fps[i] = Some((vbc, hw, false));
                return hw;
            }
        }
        for i in 0..len {
            let hw = self.fp_regs[i];
            if self.fps[i].is_none() && hw != avoid {
                asm.emit_movsd_load(hw, regs_base, disp);
                self.facts.invalidate_cse_fp(hw);
                self.fps[i] = Some((vbc, hw, false));
                return hw;
            }
        }
        let scratch = if avoid == XMM0 { XMM1 } else { XMM0 };
        asm.emit_movsd_load(scratch, regs_base, disp);
        scratch
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_fp_dst(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        cur_idx: usize,
        dst: u16,
        avoid_a: u8,
        avoid_b: u8,
    ) -> u8 {
        self.invalidate_gpr_slot_only(dst);
        self.set_fp_const(dst, None);
        self.facts.set_reg_vn(dst, 0);
        if let Some(hw) = self.find_promoted_fp(dst) {
            self.facts.invalidate_cse_fp(hw);
            return hw;
        }
        let len = self.fp_regs.len();
        for s in &mut self.fps[..len] {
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
            for i in 0..len {
                let hw = self.fp_regs[i];
                if hw == avoid_a || hw == avoid_b {
                    continue;
                }
                let ok = match (pass, self.fps[i]) {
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
                for step in 0..len {
                    let i = (self.next_fp + step) % len;
                    let hw = self.fp_regs[i];
                    if hw == avoid_a || hw == avoid_b {
                        continue;
                    }
                    if pass == 0 && self.fps[i].is_some_and(|(_, _, d)| d) {
                        continue;
                    }
                    self.next_fp = (i + 1) % len;
                    chosen = Some(i);
                    break;
                }
                if chosen.is_some() {
                    break;
                }
            }
        }
        let idx = chosen.unwrap_or(0);
        if let Some((old_r, old_hw, true)) = self.fps[idx]
            && liveness.is_live_in(cur_idx, old_r)
        {
            asm.emit_movsd_store(regs_base, i32::from(old_r) * 8, old_hw);
        }
        let hw = self.fp_regs[idx];
        self.facts.invalidate_cse_fp(hw);
        self.fps[idx] = Some((dst, hw, false));
        hw
    }

    #[allow(clippy::too_many_arguments)]
    fn try_rename_dead_gpr_slot(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        src: u16,
        need_mem: bool,
    ) -> bool {
        if self.is_promoted_gpr(src) || self.is_promoted_gpr(dst) {
            return false;
        }
        if cur_idx + 1 >= region_len || liveness.is_live_in(cur_idx + 1, src) {
            return false;
        }
        let len = self.gpr_regs.len();
        let Some(slot_i) = self.gprs[..len]
            .iter()
            .position(|s| s.is_some_and(|(r, _, _)| r == src))
        else {
            return false;
        };
        let hw = self.gprs[slot_i].unwrap().1;
        let src_vn = self.facts.vn_of(src);
        let cval = self.known_const_val(src);
        self.invalidate_fp_slot_only(dst);
        self.invalidate_gpr_slot_only(dst);
        self.gprs[slot_i] = Some((dst, hw, false));
        self.finish_int_store(asm, regs_base, dst, hw, need_mem);
        self.set_known_const(dst, cval);
        self.facts.set_reg_vn(dst, src_vn);
        self.set_known_const(src, None);
        self.facts.set_reg_vn(src, 0);
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn try_rename_dead_fp_slot(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        src: u16,
        need_mem: bool,
    ) -> bool {
        if self.is_promoted_fp(src) || self.is_promoted_fp(dst) {
            return false;
        }
        if cur_idx + 1 >= region_len || liveness.is_live_in(cur_idx + 1, src) {
            return false;
        }
        let len = self.fp_regs.len();
        let Some(slot_i) = self.fps[..len]
            .iter()
            .position(|s| s.is_some_and(|(r, _, _)| r == src))
        else {
            return false;
        };
        let xhw = self.fps[slot_i].unwrap().1;
        let src_vn = self.facts.vn_of(src);
        let fp_const = self.known_fp_const_bits(src);
        self.invalidate_gpr_slot_only(dst);
        self.invalidate_fp_slot_only(dst);
        self.fps[slot_i] = Some((dst, xhw, false));
        self.finish_float_xmm_store(asm, regs_base, dst, xhw, need_mem);
        self.set_fp_const(dst, fp_const);
        self.facts.set_reg_vn(dst, src_vn);
        self.set_fp_const(src, None);
        self.facts.set_reg_vn(src, 0);
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_int_cse_hit(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        hit_hw: u8,
        res_vn: u32,
        need_mem: bool,
    ) {
        if self.find_gpr(dst) == Some(hit_hw) {
            self.invalidate_fp_slot_only(dst);
            self.set_known_const(dst, None);
            self.facts.set_reg_vn(dst, res_vn);
            self.finish_int_store(asm, regs_base, dst, hit_hw, need_mem);
            return;
        }
        if !self.is_promoted_gpr(dst)
            && let Some(slot_i) = self.gpr_regs.iter().position(|&r| r == hit_hw)
        {
            let can_claim = match self.gprs[slot_i] {
                None => true,
                Some((old_r, _, _)) => {
                    cur_idx + 1 < region_len && !liveness.is_live_in(cur_idx + 1, old_r)
                }
            };
            if can_claim {
                if let Some((old_r, _, _)) = self.gprs[slot_i] {
                    self.set_known_const(old_r, None);
                    self.facts.set_reg_vn(old_r, 0);
                }
                self.invalidate_fp_slot_only(dst);
                self.invalidate_gpr_slot_only(dst);
                self.gprs[slot_i] = Some((dst, hit_hw, false));
                self.finish_int_store(asm, regs_base, dst, hit_hw, need_mem);
                self.facts.set_reg_vn(dst, res_vn);
                return;
            }
        }
        let rd = self.alloc_gpr_dst(asm, regs_base, liveness, cur_idx, dst, hit_hw, 255);
        asm.emit_mov_rr(rd, hit_hw);
        self.finish_int_store(asm, regs_base, dst, rd, need_mem);
        self.facts.set_reg_vn(dst, res_vn);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_float_cse_hit(
        &mut self,
        asm: &mut X86Assembler,
        regs_base: u8,
        liveness: &RegionLiveness,
        region_len: usize,
        cur_idx: usize,
        dst: u16,
        hit_xhw: u8,
        res_vn: u32,
        need_mem: bool,
    ) {
        if self.find_fp(dst) == Some(hit_xhw) {
            self.invalidate_gpr_slot_only(dst);
            self.set_fp_const(dst, None);
            self.facts.set_reg_vn(dst, res_vn);
            self.finish_float_xmm_store(asm, regs_base, dst, hit_xhw, need_mem);
            return;
        }
        if !self.is_promoted_fp(dst)
            && let Some(slot_i) = self.fp_regs.iter().position(|&r| r == hit_xhw)
        {
            let can_claim = match self.fps[slot_i] {
                None => true,
                Some((old_r, _, _)) => {
                    cur_idx + 1 < region_len && !liveness.is_live_in(cur_idx + 1, old_r)
                }
            };
            if can_claim {
                if let Some((old_r, _, _)) = self.fps[slot_i] {
                    self.set_fp_const(old_r, None);
                    self.facts.set_reg_vn(old_r, 0);
                }
                self.invalidate_gpr_slot_only(dst);
                self.invalidate_fp_slot_only(dst);
                self.fps[slot_i] = Some((dst, hit_xhw, false));
                self.finish_float_xmm_store(asm, regs_base, dst, hit_xhw, need_mem);
                self.facts.set_reg_vn(dst, res_vn);
                return;
            }
        }
        let xd = self.alloc_fp_dst(asm, regs_base, liveness, cur_idx, dst, hit_xhw, 255);
        asm.emit_movapd_rr(xd, hit_xhw);
        self.finish_float_xmm_store(asm, regs_base, dst, xd, need_mem);
        self.facts.set_reg_vn(dst, res_vn);
    }

    fn bind_gpr_exact(&mut self, dst: u16, hw: u8, const_val: Option<i64>) {
        self.invalidate(dst);
        self.set_known_const(dst, const_val);
        self.facts.invalidate_cse_gpr(hw);
        if let Some(idx) = self.gpr_regs.iter().position(|&r| r == hw) {
            self.gprs[idx] = Some((dst, hw, false));
        }
    }
}

// ---- Branchless `CMOVcc` integer diamond lowering (matcher shared in `backend.rs`) ----
// Uses `R10` / `R11` as then/else outputs and ONLY `RAX`, `RCX`, `RDX` as
// expression temporaries so neither output register is clobbered while
// evaluating the other arm or the final comparison.

fn emit_x86_int_unop(asm: &mut X86Assembler, op: ArmIntUnOp, dst: u8) {
    debug_assert!(dst != RAX && dst != RDX);
    match op {
        ArmIntUnOp::Neg => asm.emit_neg(dst),
        ArmIntUnOp::Abs => {
            asm.emit_mov_rr(RDX, dst);
            asm.emit_neg(RDX);
            asm.emit_test_rr(dst, dst);
            asm.emit_cmovcc(CC_S, dst, RDX);
        }
        ArmIntUnOp::Inc => asm.emit_add_imm(dst, 1),
        ArmIntUnOp::Dec => asm.emit_sub_imm(dst, 1),
        ArmIntUnOp::BitNot => asm.emit_not(dst),
        ArmIntUnOp::LogicNot => {
            asm.emit_test_rr(dst, dst);
            asm.emit_setcc_al(CC_E);
            asm.emit_movzx_r64_al(dst);
        }
        ArmIntUnOp::BoolToInt => {
            asm.emit_test_rr(dst, dst);
            asm.emit_setcc_al(CC_NE);
            asm.emit_movzx_r64_al(dst);
        }
    }
}

fn eval_x86_int_leaf(
    asm: &mut X86Assembler,
    leaf: ArmIntLeaf,
    scratch: u8,
    read_reg: &impl Fn(&mut X86Assembler, u16, u8) -> u8,
) -> u8 {
    match leaf {
        ArmIntLeaf::Input(r) => read_reg(asm, r, scratch),
        ArmIntLeaf::Const(c) => {
            asm.emit_mov_i64(scratch, c);
            scratch
        }
    }
}

fn emit_x86_int_binop_into(asm: &mut X86Assembler, op: ArmIntBinOp, dst: u8, ra: u8, rb: u8) {
    debug_assert!(dst != ra && dst != rb && dst != RAX && dst != RCX && dst != RDX);
    match op {
        ArmIntBinOp::Add => {
            asm.emit_mov_rr(dst, ra);
            asm.emit_add_rr(dst, rb);
        }
        ArmIntBinOp::Sub => {
            asm.emit_mov_rr(dst, ra);
            asm.emit_sub_rr(dst, rb);
        }
        ArmIntBinOp::Mul => {
            asm.emit_mov_rr(dst, ra);
            asm.emit_imul_rr(dst, rb);
        }
        ArmIntBinOp::And => {
            asm.emit_mov_rr(dst, ra);
            asm.emit_and_rr(dst, rb);
        }
        ArmIntBinOp::Or => {
            asm.emit_mov_rr(dst, ra);
            asm.emit_or_rr(dst, rb);
        }
        ArmIntBinOp::Xor => {
            asm.emit_mov_rr(dst, ra);
            asm.emit_xor_rr(dst, rb);
        }
        ArmIntBinOp::Shl => {
            asm.emit_mov_rr(RCX, rb);
            asm.emit_mov_rr(dst, ra);
            asm.emit_shl_cl(dst);
        }
        ArmIntBinOp::Shr => {
            asm.emit_mov_rr(RCX, rb);
            asm.emit_mov_rr(dst, ra);
            asm.emit_sar_cl(dst);
        }
        ArmIntBinOp::Ushr => {
            asm.emit_mov_rr(RCX, rb);
            asm.emit_mov_rr(dst, ra);
            asm.emit_shr_cl(dst);
        }
    }
}

fn emit_x86_int_depth1(
    asm: &mut X86Assembler,
    dst: u8,
    d1: ArmIntDepth1,
    read_reg: &impl Fn(&mut X86Assembler, u16, u8) -> u8,
) {
    match d1 {
        ArmIntDepth1::Unary(op, leaf) => {
            let rs = eval_x86_int_leaf(asm, leaf, RAX, read_reg);
            asm.emit_mov_rr(dst, rs);
            emit_x86_int_unop(asm, op, dst);
        }
        ArmIntDepth1::Binary(op, a, b) => match (op, a, b) {
            (ArmIntBinOp::Add, ArmIntLeaf::Input(r), ArmIntLeaf::Const(c))
                if i32::try_from(c).is_ok() =>
            {
                let ra = read_reg(asm, r, RAX);
                asm.emit_mov_rr(dst, ra);
                asm.emit_add_imm(dst, c as i32);
            }
            (ArmIntBinOp::Add, ArmIntLeaf::Const(c), ArmIntLeaf::Input(r))
                if i32::try_from(c).is_ok() =>
            {
                let rb = read_reg(asm, r, RAX);
                asm.emit_mov_rr(dst, rb);
                asm.emit_add_imm(dst, c as i32);
            }
            (ArmIntBinOp::Sub, ArmIntLeaf::Input(r), ArmIntLeaf::Const(c))
                if i32::try_from(c).is_ok() =>
            {
                let ra = read_reg(asm, r, RAX);
                asm.emit_mov_rr(dst, ra);
                asm.emit_sub_imm(dst, c as i32);
            }
            (ArmIntBinOp::Mul, ArmIntLeaf::Input(r), ArmIntLeaf::Const(c))
                if i32::try_from(c).is_ok() =>
            {
                let ra = read_reg(asm, r, RAX);
                let _ = try_emit_mul_const_x86(asm, dst, ra, c);
            }
            (ArmIntBinOp::Mul, ArmIntLeaf::Const(c), ArmIntLeaf::Input(r))
                if i32::try_from(c).is_ok() =>
            {
                let rb = read_reg(asm, r, RAX);
                let _ = try_emit_mul_const_x86(asm, dst, rb, c);
            }
            _ => {
                let ra = eval_x86_int_leaf(asm, a, RAX, read_reg);
                let rb = eval_x86_int_leaf(asm, b, RDX, read_reg);
                emit_x86_int_binop_into(asm, op, dst, ra, rb);
            }
        },
    }
}

/// Evaluate an integer diamond arm expression into `dst` (`R10` or `R11`) or
/// return an existing stable cached GPR when bare `Input(r)`.
fn emit_x86_arm_int_expr(
    asm: &mut X86Assembler,
    dst: u8,
    expr: ArmIntExpr,
    read_reg: &impl Fn(&mut X86Assembler, u16, u8) -> u8,
) -> u8 {
    match expr {
        ArmIntExpr::Leaf(ArmIntLeaf::Input(r)) => read_reg(asm, r, dst),
        ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
            asm.emit_mov_i64(dst, c);
            dst
        }
        ArmIntExpr::Depth1(d1) => {
            emit_x86_int_depth1(asm, dst, d1, read_reg);
            dst
        }
        ArmIntExpr::BinaryLeft(op, inner, b) => {
            emit_x86_int_depth1(asm, dst, inner, read_reg);
            match (op, b) {
                (ArmIntBinOp::Add, ArmIntLeaf::Const(c)) if i32::try_from(c).is_ok() => {
                    asm.emit_add_imm(dst, c as i32);
                }
                (ArmIntBinOp::Sub, ArmIntLeaf::Const(c)) if i32::try_from(c).is_ok() => {
                    asm.emit_sub_imm(dst, c as i32);
                }
                (ArmIntBinOp::Mul, ArmIntLeaf::Const(c)) if i32::try_from(c).is_ok() => {
                    let _ = try_emit_mul_const_x86(asm, dst, dst, c);
                }
                _ => {
                    let rb = eval_x86_int_leaf(asm, b, RAX, read_reg);
                    match op {
                        ArmIntBinOp::Add => asm.emit_add_rr(dst, rb),
                        ArmIntBinOp::Sub => asm.emit_sub_rr(dst, rb),
                        ArmIntBinOp::Mul => asm.emit_imul_rr(dst, rb),
                        ArmIntBinOp::And => asm.emit_and_rr(dst, rb),
                        ArmIntBinOp::Or => asm.emit_or_rr(dst, rb),
                        ArmIntBinOp::Xor => asm.emit_xor_rr(dst, rb),
                        ArmIntBinOp::Shl => {
                            asm.emit_mov_rr(RCX, rb);
                            asm.emit_shl_cl(dst);
                        }
                        ArmIntBinOp::Shr => {
                            asm.emit_mov_rr(RCX, rb);
                            asm.emit_sar_cl(dst);
                        }
                        ArmIntBinOp::Ushr => {
                            asm.emit_mov_rr(RCX, rb);
                            asm.emit_shr_cl(dst);
                        }
                    }
                }
            }
            dst
        }
        ArmIntExpr::BinaryRight(op, a, inner) => {
            emit_x86_int_depth1(asm, dst, inner, read_reg);
            let ra = eval_x86_int_leaf(asm, a, RAX, read_reg);
            match op {
                ArmIntBinOp::Add => asm.emit_add_rr(dst, ra),
                ArmIntBinOp::Mul => asm.emit_imul_rr(dst, ra),
                ArmIntBinOp::And => asm.emit_and_rr(dst, ra),
                ArmIntBinOp::Or => asm.emit_or_rr(dst, ra),
                ArmIntBinOp::Xor => asm.emit_xor_rr(dst, ra),
                ArmIntBinOp::Sub => {
                    asm.emit_mov_rr(RDX, dst);
                    asm.emit_mov_rr(dst, ra);
                    asm.emit_sub_rr(dst, RDX);
                }
                ArmIntBinOp::Shl => {
                    asm.emit_mov_rr(RCX, dst);
                    asm.emit_mov_rr(dst, ra);
                    asm.emit_shl_cl(dst);
                }
                ArmIntBinOp::Shr => {
                    asm.emit_mov_rr(RCX, dst);
                    asm.emit_mov_rr(dst, ra);
                    asm.emit_sar_cl(dst);
                }
                ArmIntBinOp::Ushr => {
                    asm.emit_mov_rr(RCX, dst);
                    asm.emit_mov_rr(dst, ra);
                    asm.emit_shr_cl(dst);
                }
            }
            dst
        }
        ArmIntExpr::UnaryDepth1(op, inner) => {
            emit_x86_int_depth1(asm, dst, inner, read_reg);
            emit_x86_int_unop(asm, op, dst);
            dst
        }
    }
}

// ---- Branchless `CMOVcc` Float diamond lowering (`R10`/`R11` + `ucomisd`/`cmpsd`) ----
// Works identically on SysV AMD64 and Win64 without spending any XMM cache
// slots: evaluates each arm's 64-bit IEEE-754 representation into `R10`/`R11`
// using ONLY `dst_gpr`, `RAX`, `scratch_xmm0`, and `scratch_xmm1`, compares
// operands (`ucomisd` for Gt/Ge/Lt/Le; `cmpsd` + `movq` + `test` for Eq/Ne),
// and selects exact bit patterns (preserving `-0.0`, `+0.0`, `±Inf`, `NaN`)
// via `CMOVcc R11, R10`.

fn emit_x86_float_binop_xmm(asm: &mut X86Assembler, op: ArmFloatBinOp, dst_xmm: u8, src_xmm: u8) {
    match op {
        ArmFloatBinOp::Add => asm.emit_addsd(dst_xmm, src_xmm),
        ArmFloatBinOp::Sub => asm.emit_subsd(dst_xmm, src_xmm),
        ArmFloatBinOp::Mul => asm.emit_mulsd(dst_xmm, src_xmm),
    }
}

fn emit_x86_float_unop_gpr(asm: &mut X86Assembler, op: ArmFloatUnOp, dst_gpr: u8) {
    debug_assert!(dst_gpr != RAX);
    match op {
        ArmFloatUnOp::Neg => {
            asm.emit_mov_i64(RAX, i64::MIN);
            asm.emit_xor_rr(dst_gpr, RAX);
        }
        ArmFloatUnOp::Abs => {
            asm.emit_mov_i64(RAX, i64::MAX);
            asm.emit_and_rr(dst_gpr, RAX);
        }
    }
}

fn eval_x86_float_leaf_xmm(
    asm: &mut X86Assembler,
    leaf: ArmFloatLeaf,
    scratch_xmm: u8,
    read_freg: &impl Fn(&mut X86Assembler, u16, u8) -> u8,
) -> u8 {
    match leaf {
        ArmFloatLeaf::Input(r) => read_freg(asm, r, scratch_xmm),
        ArmFloatLeaf::Const(bits) => {
            asm.emit_load_f64_bits_xmm(scratch_xmm, bits as u64, RAX);
            scratch_xmm
        }
    }
}

fn emit_x86_float_depth1_to_xmm0(
    asm: &mut X86Assembler,
    d1: ArmFloatDepth1,
    dst_gpr_scratch: u8,
    scratch_xmm0: u8,
    scratch_xmm1: u8,
    read_freg: &impl Fn(&mut X86Assembler, u16, u8) -> u8,
    read_freg_gpr: &impl Fn(&mut X86Assembler, u16, u8),
) {
    match d1 {
        ArmFloatDepth1::Unary(op, leaf) => {
            match leaf {
                ArmFloatLeaf::Input(r) => read_freg_gpr(asm, r, dst_gpr_scratch),
                ArmFloatLeaf::Const(bits) => asm.emit_mov_i64(dst_gpr_scratch, bits),
            }
            emit_x86_float_unop_gpr(asm, op, dst_gpr_scratch);
            asm.emit_movq_xmm_gpr(scratch_xmm0, dst_gpr_scratch);
        }
        ArmFloatDepth1::Binary(op, a, b) => {
            let xa = eval_x86_float_leaf_xmm(asm, a, scratch_xmm0, read_freg);
            if xa != scratch_xmm0 {
                asm.emit_movapd_rr(scratch_xmm0, xa);
            }
            let xb = eval_x86_float_leaf_xmm(asm, b, scratch_xmm1, read_freg);
            emit_x86_float_binop_xmm(asm, op, scratch_xmm0, xb);
        }
    }
}

fn emit_x86_arm_float_expr_to_gpr(
    asm: &mut X86Assembler,
    dst_gpr: u8,
    expr: ArmFloatExpr,
    scratch_xmm0: u8,
    scratch_xmm1: u8,
    read_freg: &impl Fn(&mut X86Assembler, u16, u8) -> u8,
    read_freg_gpr: &impl Fn(&mut X86Assembler, u16, u8),
) {
    debug_assert!(dst_gpr != RAX && scratch_xmm0 != scratch_xmm1);
    match expr {
        ArmFloatExpr::Leaf(ArmFloatLeaf::Input(r)) => read_freg_gpr(asm, r, dst_gpr),
        ArmFloatExpr::Leaf(ArmFloatLeaf::Const(bits)) => asm.emit_mov_i64(dst_gpr, bits),
        ArmFloatExpr::Depth1(ArmFloatDepth1::Unary(op, leaf)) => {
            match leaf {
                ArmFloatLeaf::Input(r) => read_freg_gpr(asm, r, dst_gpr),
                ArmFloatLeaf::Const(bits) => asm.emit_mov_i64(dst_gpr, bits),
            }
            emit_x86_float_unop_gpr(asm, op, dst_gpr);
        }
        ArmFloatExpr::Depth1(d1) => {
            emit_x86_float_depth1_to_xmm0(
                asm,
                d1,
                dst_gpr,
                scratch_xmm0,
                scratch_xmm1,
                read_freg,
                read_freg_gpr,
            );
            asm.emit_movq_gpr_xmm(dst_gpr, scratch_xmm0);
        }
        ArmFloatExpr::BinaryLeft(op, inner, b) => {
            emit_x86_float_depth1_to_xmm0(
                asm,
                inner,
                dst_gpr,
                scratch_xmm0,
                scratch_xmm1,
                read_freg,
                read_freg_gpr,
            );
            let xb = eval_x86_float_leaf_xmm(asm, b, scratch_xmm1, read_freg);
            emit_x86_float_binop_xmm(asm, op, scratch_xmm0, xb);
            asm.emit_movq_gpr_xmm(dst_gpr, scratch_xmm0);
        }
        ArmFloatExpr::BinaryRight(op, a, inner) => {
            emit_x86_float_depth1_to_xmm0(
                asm,
                inner,
                dst_gpr,
                scratch_xmm0,
                scratch_xmm1,
                read_freg,
                read_freg_gpr,
            );
            let xa = eval_x86_float_leaf_xmm(asm, a, scratch_xmm1, read_freg);
            if xa != scratch_xmm1 {
                asm.emit_movapd_rr(scratch_xmm1, xa);
            }
            emit_x86_float_binop_xmm(asm, op, scratch_xmm1, scratch_xmm0);
            asm.emit_movq_gpr_xmm(dst_gpr, scratch_xmm1);
        }
        ArmFloatExpr::UnaryDepth1(op, inner) => {
            emit_x86_float_depth1_to_xmm0(
                asm,
                inner,
                dst_gpr,
                scratch_xmm0,
                scratch_xmm1,
                read_freg,
                read_freg_gpr,
            );
            asm.emit_movq_gpr_xmm(dst_gpr, scratch_xmm0);
            emit_x86_float_unop_gpr(asm, op, dst_gpr);
        }
    }
}

/// Emit a single-flag IEEE-754 Float comparison (100% NaN-exact, including
/// `Eq`/`Ne` via `CMPSD` + `MOVQ RAX` + `TEST RAX, RAX`). Returns the RFLAGS
/// condition code `cc` that is true iff `op(xa, xb)` holds (`cc ^ 1` is exact
/// logical negation). Clobbers at most `scratch_xmm0` and `RAX`.
fn emit_x86_float_cmp_flags(
    asm: &mut X86Assembler,
    op: CompareOp,
    xa: u8,
    xb: u8,
    scratch_xmm0: u8,
) -> u8 {
    debug_assert!(xb != scratch_xmm0);
    match op {
        CompareOp::Gt => {
            asm.emit_ucomisd(xa, xb);
            CC_A
        }
        CompareOp::Ge => {
            asm.emit_ucomisd(xa, xb);
            CC_AE
        }
        CompareOp::Lt => {
            asm.emit_ucomisd(xb, xa);
            CC_A
        }
        CompareOp::Le => {
            asm.emit_ucomisd(xb, xa);
            CC_AE
        }
        CompareOp::Eq => {
            asm.emit_movapd_rr(scratch_xmm0, xa);
            asm.emit_cmpsd_rri(scratch_xmm0, xb, 0);
            asm.emit_movq_gpr_xmm(RAX, scratch_xmm0);
            asm.emit_test_rr(RAX, RAX);
            CC_NE
        }
        CompareOp::Ne => {
            asm.emit_movapd_rr(scratch_xmm0, xa);
            asm.emit_cmpsd_rri(scratch_xmm0, xb, 4);
            asm.emit_movq_gpr_xmm(RAX, scratch_xmm0);
            asm.emit_test_rr(RAX, RAX);
            CC_NE
        }
    }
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
    flush: X86DeoptFlushState,
}

/// True iff `region` qualifies for the compact zero-callee-save fast leaf ABI
/// `(rcx, rdx, r8, r9) -> rax` (pure, deopt-free, loop-free, call-free,
/// `<= 4` int/bool params, `<= 14` registers, no float ops, and any `Div`/`Mod`
/// statically proven to have a strength-reducible constant divisor).
fn is_fast_leaf_eligible(region: &VerifiedScalarRegion) -> bool {
    if region.has_calls
        || region.has_backedge
        || region.has_deopt_ops
        || region.has_runtime_ops
        || !region.view_params.is_empty()
        || region.returns_unit
        || region.returns_tagged_value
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
    let liveness = compute_region_liveness(region);
    let mut known_const: [Option<i64>; 14] = [None; 14];
    let mut fused_branch: Option<(usize, u8)> = None;
    let mut skip_clear_at: Option<usize> = None;
    let mut instr_byte_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut ret_patches: List<usize> = List::new();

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
        instr_byte_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if item.fused_method_noop {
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

        // Branchless `CMOVcc` if-conversion for pure single-output integer diamonds.
        if let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, false)
            && let DiamondValue::Int {
                then_expr,
                else_expr,
            } = diamond.value
            && let DiamondCmp::Int { op, a, b } = diamond.cmp
        {
            let cc = cmp_int_cc(op);
            let true_cc = if diamond.invert_for_then { cc ^ 1 } else { cc };
            let read_leaf = |asm_r: &mut X86Assembler, r: u16, scratch: u8| -> u8 {
                if let Some(c) = known_const[usize::from(r)] {
                    asm_r.emit_mov_i64(scratch, c);
                } else {
                    asm_r.emit_load_i64(scratch, RSP, i32::from(r) * 8);
                }
                scratch
            };
            let then_hw = emit_x86_arm_int_expr(&mut asm, R10, then_expr, &read_leaf);
            let else_hw = emit_x86_arm_int_expr(&mut asm, R11, else_expr, &read_leaf);
            let ra = read_leaf(&mut asm, a, RAX);
            if let Some(imm) = known_const[usize::from(b)].and_then(|v| i32::try_from(v).ok()) {
                asm.emit_cmp_imm(ra, imm);
            } else {
                let rb = read_leaf(&mut asm, b, RDX);
                asm.emit_cmp_rr(ra, rb);
            }
            asm.emit_cmovcc(true_cc, else_hw, then_hw);
            asm.emit_store_i64(RSP, i32::from(diamond.out_reg) * 8, else_hw);
            if diamond.cond_reg_live_at_join
                && let Some(cr) = diamond.cond_reg
            {
                asm.emit_setcc_al(cc);
                asm.emit_movzx_r64_al(RAX);
                asm.emit_store_i64(RSP, i32::from(cr) * 8, RAX);
            }
            for &d in &diamond.arm_defs[..diamond.arm_defs_len] {
                known_const[usize::from(d)] = None;
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                asm.emit_mov_i64(RAX, 0);
                asm.emit_store_i64(RSP, i32::from(u) * 8, RAX);
                known_const[usize::from(u)] = Some(0);
            }
            if let Some(cr) = diamond.cond_reg {
                known_const[usize::from(cr)] = None;
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos();
            for k in (idx + 1)..diamond.join_idx {
                instr_byte_offsets.push(after_pos);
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
                        if let Some(c) = known_const[usize::from(b.0)] {
                            asm.emit_load_i64(R10, RSP, i32::from(a.0) * 8);
                            if !try_emit_mul_const_x86(&mut asm, RAX, R10, c) {
                                asm.emit_mov_i64(RAX, c);
                                asm.emit_imul_rr(RAX, R10);
                            }
                        } else if let Some(c) = known_const[usize::from(a.0)] {
                            asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                            if !try_emit_mul_const_x86(&mut asm, RAX, R10, c) {
                                asm.emit_mov_i64(RAX, c);
                                asm.emit_imul_rr(RAX, R10);
                            }
                        } else {
                            asm.emit_load_i64(RAX, RSP, i32::from(a.0) * 8);
                            asm.emit_load_i64(R10, RSP, i32::from(b.0) * 8);
                            asm.emit_imul_rr(RAX, R10);
                        }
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
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if !dst_dead {
                    asm.emit_setcc_al(cc);
                    asm.emit_movzx_r64_al(RAX);
                    asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                }
                known_const[usize::from(dst.0)] = None;
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cc ^ 1 } else { cc }));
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
        idx += 1;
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

/// Assign every live Float register in a Float fast leaf to volatile XMM
/// registers via exact liveness interference coloring + copy coalescing
/// (`XMM0..XMM13` with `XMM14`/`XMM15` scratch on SysV AMD64; `XMM0..XMM3`
/// with `XMM4`/`XMM5` scratch on Win64) and every live Bool/Unit register to
/// `[RCX, RDX, R8, R9]`, enabling a zero-stack register-only body.
fn plan_float_leaf_regonly(
    region: &VerifiedScalarRegion,
    liveness: &RegionLiveness,
    abi: X86CallingConv,
) -> Option<([u8; 14], [u8; 14], u8, u8)> {
    let rc = usize::from(region.register_count);
    if rc > 14 {
        return None;
    }
    let mut is_float = [false; 14];
    let mut is_bool = [false; 14];
    let mut copy_pref = [0u16; 14];
    for slot in is_float.iter_mut().take(region.param_count) {
        *slot = true;
    }
    for item in region.instructions.iter() {
        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } | Instruction::Jmp { .. } => {}
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                let d = usize::from(dst.0);
                let s = usize::from(src.0);
                match item.in_slot_kinds.get(s).copied() {
                    Some(ScalarSlotKind::Float) => {
                        is_float[s] = true;
                        is_float[d] = true;
                        if d != s {
                            copy_pref[d] |= 1u16 << s;
                            copy_pref[s] |= 1u16 << d;
                        }
                    }
                    Some(ScalarSlotKind::Bool) => {
                        is_bool[s] = true;
                        is_bool[d] = true;
                    }
                    _ => return None,
                }
            }
            Instruction::LoadF { dst, .. } | Instruction::LoadK { dst, .. } => {
                is_float[usize::from(dst.0)] = true;
            }
            Instruction::LoadTrue { dst }
            | Instruction::LoadFalse { dst }
            | Instruction::LoadUnit { dst } => {
                is_bool[usize::from(dst.0)] = true;
            }
            Instruction::Not { dst, src } => {
                is_bool[usize::from(dst.0)] = true;
                is_bool[usize::from(src.0)] = true;
            }
            Instruction::BinaryF { dst, a, b, .. } => {
                is_float[usize::from(dst.0)] = true;
                is_float[usize::from(a.0)] = true;
                is_float[usize::from(b.0)] = true;
            }
            Instruction::UnaryF { dst, src, .. } => {
                is_float[usize::from(dst.0)] = true;
                is_float[usize::from(src.0)] = true;
            }
            Instruction::MathExtended { sub_op, operands } => {
                let (_, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)?;
                is_float[usize::from(dst.0)] = true;
                is_float[usize::from(src.0)] = true;
            }
            Instruction::CmpF { dst, a, b, .. } => {
                is_bool[usize::from(dst.0)] = true;
                is_float[usize::from(a.0)] = true;
                is_float[usize::from(b.0)] = true;
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                is_bool[usize::from(cond.0)] = true;
            }
            Instruction::Ret { value } => {
                is_float[usize::from(value.0)] = true;
            }
            _ => return None,
        }
    }

    // Build exact 14-bit interference graph from `liveness`.
    // Float values live in XMM registers and Bool/Unit values live in GPRs, so
    // a single VBC register reused across Float and Bool lifetimes safely owns
    // independent XMM and GPR assignments without conflict.
    let n = region.instructions.len();
    let live_mask_at = |i: usize| -> u16 {
        let mut m = 0u16;
        for r in 0..rc {
            if liveness.is_live_in(i, r as u16) {
                m |= 1u16 << r;
            }
        }
        m
    };
    let mut interfere = [0u16; 14];
    // Params 0..param_count are all live simultaneously at function entry.
    let param_mask = (1u16 << region.param_count).wrapping_sub(1);
    for p in 0..region.param_count {
        interfere[p] |= param_mask & !(1u16 << p);
    }
    for (i, item) in region.instructions.iter().enumerate() {
        let lin = live_mask_at(i);
        let mut m = lin;
        while m != 0 {
            let u = m.trailing_zeros() as usize;
            interfere[u] |= lin & !(1u16 << u);
            m &= m - 1;
        }
        let lout = match &item.instr {
            Instruction::Ret { .. } | Instruction::RetV => 0u16,
            Instruction::Jmp { .. } => item
                .branch_target
                .filter(|&(t, _, _)| t < n)
                .map_or(0, |(t, _, _)| live_mask_at(t)),
            Instruction::JmpIf { .. } | Instruction::JmpNot { .. } => {
                let mut o = if i + 1 < n { live_mask_at(i + 1) } else { 0 };
                if let Some((t, _, _)) = item.branch_target
                    && t < n
                {
                    o |= live_mask_at(t);
                }
                o
            }
            _ => {
                if i + 1 < n {
                    live_mask_at(i + 1)
                } else {
                    0
                }
            }
        };
        if let Some(d) = super::backend::instr_unconditional_def(item) {
            let du = usize::from(d);
            // For `Mov dst, src`, `dst` and `src` hold identical bits after `i`,
            // so `dst` does not interfere with `src` (enabling zero-cost coalescing).
            let copy_src_bit = match &item.instr {
                Instruction::Mov { src, .. } | Instruction::CloneTyped { src, .. } => {
                    1u16 << usize::from(src.0)
                }
                _ => 0u16,
            };
            let conflict = lout & !(1u16 << du) & !copy_src_bit;
            interfere[du] |= conflict;
            let mut cm = conflict;
            while cm != 0 {
                let v = cm.trailing_zeros() as usize;
                interfere[v] |= 1u16 << du;
                cm &= cm - 1;
            }
        }
    }

    let (max_xmms, scratch_xmm0, scratch_xmm1): (u8, u8, u8) = match abi {
        X86CallingConv::SysV => (14, 14, 15),
        X86CallingConv::Win64 => (4, 4, 5),
    };
    let mut float_map = [255u8; 14];
    let mut bool_map = [255u8; 14];
    for (k, slot) in float_map.iter_mut().enumerate().take(region.param_count) {
        *slot = k as u8;
    }

    for r in region.param_count..rc {
        if !is_float[r] {
            continue;
        }
        let mut used = 0u16;
        let mut nbrs = interfere[r];
        while nbrs != 0 {
            let v = nbrs.trailing_zeros() as usize;
            if float_map[v] != 255 {
                used |= 1u16 << float_map[v];
            }
            nbrs &= nbrs - 1;
        }
        let mut chosen = None;
        // Prefer coalescing with any already-colored copy-related register.
        let mut prefs = copy_pref[r];
        while prefs != 0 {
            let p = prefs.trailing_zeros() as usize;
            let c = float_map[p];
            if c != 255 && (used & (1u16 << c)) == 0 {
                chosen = Some(c);
                break;
            }
            prefs &= prefs - 1;
        }
        if chosen.is_none() {
            for c in 0..max_xmms {
                if (used & (1u16 << c)) == 0 {
                    chosen = Some(c);
                    break;
                }
            }
        }
        float_map[r] = chosen?;
    }

    for r in 0..rc {
        if !is_bool[r] {
            continue;
        }
        let mut used = 0u8;
        let mut nbrs = interfere[r];
        while nbrs != 0 {
            let v = nbrs.trailing_zeros() as usize;
            if let Some(ci) = FAST_LEAF_ARG_REGS.iter().position(|&hw| hw == bool_map[v]) {
                used |= 1u8 << ci;
            }
            nbrs &= nbrs - 1;
        }
        let mut chosen = None;
        for (ci, &hw) in FAST_LEAF_ARG_REGS.iter().enumerate() {
            if (used & (1u8 << ci)) == 0 {
                chosen = Some(hw);
                break;
            }
        }
        bool_map[r] = chosen?;
    }

    Some((float_map, bool_map, scratch_xmm0, scratch_xmm1))
}

/// Emit a dual-entry x86_64 buffer for a pure, deopt-free Float leaf:
/// - Offset 0 (`entry_ptr`): compact `JitEntryFn` trampoline matching `abi`.
/// - `fast_entry_offset`: zero-callee-save internal leaf `(xmm0..xmm3) -> xmm0`
///   using ONLY registers volatile on BOTH SysV AMD64 and Win64 (`rax, rcx,
///   rdx, r8, r9, r10, r11, xmm0..xmm5`), with zero stack frame whenever all
///   live Float/Bool slots fit in `XMM0..XMM3` + `[RCX, RDX, R8, R9]` and
///   branchless `R10`/`R11` + `CMOVcc` Float diamonds in both modes.
fn emit_x86_64_float_fast_leaf(region: &VerifiedScalarRegion, abi: X86CallingConv) -> EmittedCode {
    let mut asm = X86Assembler::new();

    // 1. Compact JitEntryFn trampoline at offset 0.
    let (regs_arg, out_arg) = match abi {
        X86CallingConv::SysV => (RDI, RDX),
        X86CallingConv::Win64 => (RCX, R8),
    };
    asm.emit_push(out_arg);
    asm.emit_mov_rr(RAX, regs_arg);
    for k in 0..region.param_count {
        asm.emit_movsd_load(k as u8, RAX, (k as i32) * 8);
    }
    let call_patch = asm.emit_call_rel32_placeholder();
    asm.emit_pop(R10);
    asm.emit_movsd_store(R10, 0, XMM0);
    asm.emit_mov_i64(RAX, i64::from(STATUS_NORMAL_RETURN));
    asm.emit_ret();

    // 2. Float fast-leaf body: args in XMM0..XMM3, return in XMM0.
    let fast_entry_bytes = asm.pos();
    asm.patch_rel32(call_patch, fast_entry_bytes);

    let pred_counts = compute_branch_pred_counts(region);
    let liveness = compute_region_liveness(region);
    let mut fused_branch: Option<(usize, u8)> = None;
    let mut instr_byte_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();

    if let Some((float_map, bool_map, scratch_xmm0, scratch_xmm1)) =
        plan_float_leaf_regonly(region, &liveness, abi)
    {
        // Zero-stack, interference-colored register-only Float fast leaf
        // (SysV: `XMM0..XMM13` + `XMM14/15` scratch; Win64: `XMM0..XMM3` + `XMM4/5` scratch;
        // Bool regs in `RCX/RDX/R8/R9` and `RAX/R10/R11` as scratch).
        let mut idx = 0usize;
        while idx < region.instructions.len() {
            let item = &region.instructions[idx];
            if pred_counts[idx] > 0 {
                fused_branch = None;
            }
            instr_byte_offsets.push(asm.pos());
            pc_map.push(PcMapEntry {
                vbc_pc: item.pc,
                native_offset: asm.byte_pos(),
            });

            if item.fused_method_noop {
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

            if let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, true)
                && let DiamondValue::Float {
                    then_expr,
                    else_expr,
                } = diamond.value
                && let DiamondCmp::Float { op, a, b } = diamond.cmp
            {
                let read_freg = |_a: &mut X86Assembler, r: u16, _s: u8| -> u8 {
                    float_map[usize::from(r)]
                };
                let read_freg_gpr = |a: &mut X86Assembler, r: u16, dst_gpr: u8| {
                    a.emit_movq_gpr_xmm(dst_gpr, float_map[usize::from(r)]);
                };
                emit_x86_arm_float_expr_to_gpr(
                    &mut asm,
                    R10,
                    then_expr,
                    scratch_xmm0,
                    scratch_xmm1,
                    &read_freg,
                    &read_freg_gpr,
                );
                emit_x86_arm_float_expr_to_gpr(
                    &mut asm,
                    R11,
                    else_expr,
                    scratch_xmm0,
                    scratch_xmm1,
                    &read_freg,
                    &read_freg_gpr,
                );
                let cmp_cc = emit_x86_float_cmp_flags(
                    &mut asm,
                    op,
                    float_map[usize::from(a)],
                    float_map[usize::from(b)],
                    scratch_xmm0,
                );
                let true_cc = if diamond.invert_for_then {
                    cmp_cc ^ 1
                } else {
                    cmp_cc
                };
                asm.emit_cmovcc(true_cc, R11, R10);
                asm.emit_movq_xmm_gpr(float_map[usize::from(diamond.out_reg)], R11);
                if diamond.cond_reg_live_at_join
                    && let Some(cr) = diamond.cond_reg
                {
                    let br = bool_map[usize::from(cr)];
                    asm.emit_setcc_al(cmp_cc);
                    asm.emit_movzx_r64_al(br);
                }
                for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                    let br = bool_map[usize::from(u)];
                    if br != 255 {
                        asm.emit_mov_i64(br, 0);
                    }
                }
                let after_pos = asm.pos();
                let after_byte = asm.byte_pos();
                for k in (idx + 1)..diamond.join_idx {
                    instr_byte_offsets.push(after_pos);
                    pc_map.push(PcMapEntry {
                        vbc_pc: region.instructions[k].pc,
                        native_offset: after_byte,
                    });
                }
                idx = diamond.join_idx;
                continue;
            }

            match &item.instr {
                Instruction::Nop | Instruction::DropTyped { .. } => {}
                Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                    if dst != src {
                        let sk = item
                            .in_slot_kinds
                            .get(usize::from(src.0))
                            .copied()
                            .unwrap_or(ScalarSlotKind::Float);
                        if sk == ScalarSlotKind::Float {
                            asm.emit_movapd_rr(
                                float_map[usize::from(dst.0)],
                                float_map[usize::from(src.0)],
                            );
                        } else {
                            asm.emit_mov_rr(
                                bool_map[usize::from(dst.0)],
                                bool_map[usize::from(src.0)],
                            );
                        }
                    }
                }
                Instruction::LoadF { dst, value } => {
                    asm.emit_load_f64_bits_xmm(
                        float_map[usize::from(dst.0)],
                        value.to_bits(),
                        RAX,
                    );
                }
                Instruction::LoadK { dst, .. } => {
                    let bits = item.const_bits.expect("verified float LoadK bits") as u64;
                    asm.emit_load_f64_bits_xmm(float_map[usize::from(dst.0)], bits, RAX);
                }
                Instruction::LoadTrue { dst } => {
                    asm.emit_mov_i64(bool_map[usize::from(dst.0)], 1);
                }
                Instruction::LoadFalse { dst } | Instruction::LoadUnit { dst } => {
                    asm.emit_mov_i64(bool_map[usize::from(dst.0)], 0);
                }
                Instruction::Not { dst, src } => {
                    let rs = bool_map[usize::from(src.0)];
                    asm.emit_test_rr(rs, rs);
                    asm.emit_setcc_al(CC_E);
                    asm.emit_movzx_r64_al(bool_map[usize::from(dst.0)]);
                }
                Instruction::BinaryF { op, dst, a, b } => {
                    let xd = float_map[usize::from(dst.0)];
                    let xa = float_map[usize::from(a.0)];
                    let xb = float_map[usize::from(b.0)];
                    if xd == xb && xd != xa {
                        match op {
                            BinaryFloatOp::Add => asm.emit_addsd(xd, xa),
                            BinaryFloatOp::Mul => asm.emit_mulsd(xd, xa),
                            BinaryFloatOp::Sub => {
                                asm.emit_movapd_rr(scratch_xmm0, xb);
                                asm.emit_movapd_rr(xd, xa);
                                asm.emit_subsd(xd, scratch_xmm0);
                            }
                            BinaryFloatOp::Div => {
                                asm.emit_movapd_rr(scratch_xmm0, xb);
                                asm.emit_movapd_rr(xd, xa);
                                asm.emit_divsd(xd, scratch_xmm0);
                            }
                            _ => unreachable!("float fast leaf excluded other BinaryFloatOp"),
                        }
                    } else {
                        asm.emit_movapd_rr(xd, xa);
                        match op {
                            BinaryFloatOp::Add => asm.emit_addsd(xd, xb),
                            BinaryFloatOp::Sub => asm.emit_subsd(xd, xb),
                            BinaryFloatOp::Mul => asm.emit_mulsd(xd, xb),
                            BinaryFloatOp::Div => asm.emit_divsd(xd, xb),
                            _ => unreachable!("float fast leaf excluded other BinaryFloatOp"),
                        }
                    }
                }
                Instruction::UnaryF { op, dst, src } => {
                    let xd = float_map[usize::from(dst.0)];
                    let xs = float_map[usize::from(src.0)];
                    match op {
                        UnaryFloatOp::Sqrt => asm.emit_sqrtsd(xd, xs),
                        UnaryFloatOp::Neg => {
                            asm.emit_movq_gpr_xmm(RAX, xs);
                            asm.emit_mov_i64(R10, i64::MIN);
                            asm.emit_xor_rr(RAX, R10);
                            asm.emit_movq_xmm_gpr(xd, RAX);
                        }
                        UnaryFloatOp::Abs => {
                            asm.emit_movq_gpr_xmm(RAX, xs);
                            asm.emit_mov_i64(R10, i64::MAX);
                            asm.emit_and_rr(RAX, R10);
                            asm.emit_movq_xmm_gpr(xd, RAX);
                        }
                        _ => unreachable!("float fast leaf excluded other UnaryFloatOp"),
                    }
                }
                Instruction::MathExtended { sub_op, operands } => {
                    let (op, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                        .expect("verified float fast leaf MathExtended");
                    let xd = float_map[usize::from(dst.0)];
                    let xs = float_map[usize::from(src.0)];
                    match op {
                        MathSubOpcode::AbsF64 => {
                            asm.emit_movq_gpr_xmm(RAX, xs);
                            asm.emit_mov_i64(R10, i64::MAX);
                            asm.emit_and_rr(RAX, R10);
                            asm.emit_movq_xmm_gpr(xd, RAX);
                        }
                        MathSubOpcode::SqrtF64 => asm.emit_sqrtsd(xd, xs),
                        _ => unreachable!("float fast leaf excluded helper MathExtended"),
                    }
                }
                Instruction::CmpF { op, dst, a, b } => {
                    let xa = float_map[usize::from(a.0)];
                    let xb = float_map[usize::from(b.0)];
                    let cc = emit_x86_float_cmp_flags(&mut asm, *op, xa, xb, scratch_xmm0);
                    let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                    let dst_dead = fused.is_some_and(|(bi, _)| {
                        is_fused_cmp_dst_dead(region, &liveness, bi, dst.0)
                    });
                    if !dst_dead {
                        asm.emit_setcc_al(cc);
                        asm.emit_movzx_r64_al(bool_map[usize::from(dst.0)]);
                    }
                    fused_branch = fused.map(|(bi, inv)| (bi, if inv { cc ^ 1 } else { cc }));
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
                    let rc = bool_map[usize::from(cond.0)];
                    asm.emit_test_rr(rc, rc);
                    let p = asm.emit_jcc_rel32_placeholder(cc);
                    patches.push(Patch {
                        patch_off: p,
                        target_instr: target_idx,
                    });
                }
                Instruction::Ret { value } => {
                    let xv = float_map[usize::from(value.0)];
                    asm.emit_movapd_rr(XMM0, xv);
                    asm.emit_ret();
                }
                _ => unreachable!("float fast leaf excluded other opcodes"),
            }
            idx += 1;
        }

        asm.emit_xorpd_rr(XMM0, XMM0);
        asm.emit_ret();
        for patch in patches.iter() {
            let target_off = instr_byte_offsets[patch.target_instr];
            asm.patch_rel32(patch.patch_off, target_off);
        }
        return EmittedCode {
            code: asm.bytes,
            pc_map,
            deopt_pcs: List::new(),
            fast_entry_offset: Some(fast_entry_bytes),
        };
    }

    // Stack-window fallback for Float fast leaves with >4 Float or >4 Bool slots
    // (still supports branchless `R10`/`R11` + `CMOVcc` Float diamonds & `XORPD`).
    let frame_bytes = (i32::from(region.register_count).max(1) * 8 + 15) & !15;
    asm.emit_sub_imm(RSP, frame_bytes);
    for k in 0..region.param_count {
        asm.emit_movsd_store(RSP, (k as i32) * 8, k as u8);
    }

    let mut ret_patches: List<usize> = List::new();
    let mut idx = 0usize;
    while idx < region.instructions.len() {
        let item = &region.instructions[idx];
        if pred_counts[idx] > 0 {
            fused_branch = None;
        }
        instr_byte_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        if item.fused_method_noop {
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

        if let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, true)
            && let DiamondValue::Float {
                then_expr,
                else_expr,
            } = diamond.value
            && let DiamondCmp::Float { op, a, b } = diamond.cmp
        {
            let read_freg = |a_asm: &mut X86Assembler, r: u16, scratch: u8| -> u8 {
                a_asm.emit_movsd_load(scratch, RSP, i32::from(r) * 8);
                scratch
            };
            let read_freg_gpr = |a_asm: &mut X86Assembler, r: u16, dst_gpr: u8| {
                a_asm.emit_load_i64(dst_gpr, RSP, i32::from(r) * 8);
            };
            emit_x86_arm_float_expr_to_gpr(
                &mut asm,
                R10,
                then_expr,
                XMM0,
                XMM1,
                &read_freg,
                &read_freg_gpr,
            );
            emit_x86_arm_float_expr_to_gpr(
                &mut asm,
                R11,
                else_expr,
                XMM0,
                XMM1,
                &read_freg,
                &read_freg_gpr,
            );
            asm.emit_movsd_load(XMM0, RSP, i32::from(a) * 8);
            asm.emit_movsd_load(XMM1, RSP, i32::from(b) * 8);
            let cmp_cc = emit_x86_float_cmp_flags(&mut asm, op, XMM0, XMM1, XMM0);
            let true_cc = if diamond.invert_for_then {
                cmp_cc ^ 1
            } else {
                cmp_cc
            };
            asm.emit_cmovcc(true_cc, R11, R10);
            asm.emit_store_i64(RSP, i32::from(diamond.out_reg) * 8, R11);
            if diamond.cond_reg_live_at_join
                && let Some(cr) = diamond.cond_reg
            {
                asm.emit_setcc_al(cmp_cc);
                asm.emit_movzx_r64_al(RAX);
                asm.emit_store_i64(RSP, i32::from(cr) * 8, RAX);
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                asm.emit_mov_i64(RAX, 0);
                asm.emit_store_i64(RSP, i32::from(u) * 8, RAX);
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos();
            for k in (idx + 1)..diamond.join_idx {
                instr_byte_offsets.push(after_pos);
                pc_map.push(PcMapEntry {
                    vbc_pc: region.instructions[k].pc,
                    native_offset: after_byte,
                });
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
                    asm.emit_load_i64(RAX, RSP, i32::from(src.0) * 8);
                    asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                }
            }
            Instruction::LoadF { dst, value } => {
                asm.emit_mov_i64(RAX, value.to_bits() as i64);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
            }
            Instruction::LoadK { dst, .. } => {
                let bits = item.const_bits.expect("verified float LoadK bits");
                asm.emit_mov_i64(RAX, bits);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
            }
            Instruction::LoadTrue { dst } => {
                asm.emit_mov_i64(RAX, 1);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
            }
            Instruction::LoadFalse { dst } | Instruction::LoadUnit { dst } => {
                asm.emit_mov_i64(RAX, 0);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
            }
            Instruction::Not { dst, src } => {
                asm.emit_load_i64(R10, RSP, i32::from(src.0) * 8);
                asm.emit_test_rr(R10, R10);
                asm.emit_setcc_al(CC_E);
                asm.emit_movzx_r64_al(RAX);
                asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
            }
            Instruction::BinaryF { op, dst, a, b } => {
                asm.emit_movsd_load(XMM0, RSP, i32::from(a.0) * 8);
                asm.emit_movsd_load(XMM1, RSP, i32::from(b.0) * 8);
                match op {
                    BinaryFloatOp::Add => asm.emit_addsd(XMM0, XMM1),
                    BinaryFloatOp::Sub => asm.emit_subsd(XMM0, XMM1),
                    BinaryFloatOp::Mul => asm.emit_mulsd(XMM0, XMM1),
                    BinaryFloatOp::Div => asm.emit_divsd(XMM0, XMM1),
                    _ => unreachable!("float fast leaf excluded other BinaryFloatOp"),
                }
                asm.emit_movsd_store(RSP, i32::from(dst.0) * 8, XMM0);
            }
            Instruction::UnaryF { op, dst, src } => match op {
                UnaryFloatOp::Sqrt => {
                    asm.emit_movsd_load(XMM0, RSP, i32::from(src.0) * 8);
                    asm.emit_sqrtsd(XMM0, XMM0);
                    asm.emit_movsd_store(RSP, i32::from(dst.0) * 8, XMM0);
                }
                UnaryFloatOp::Neg => {
                    asm.emit_load_i64(RAX, RSP, i32::from(src.0) * 8);
                    asm.emit_mov_i64(R10, i64::MIN);
                    asm.emit_xor_rr(RAX, R10);
                    asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                }
                UnaryFloatOp::Abs => {
                    asm.emit_load_i64(RAX, RSP, i32::from(src.0) * 8);
                    asm.emit_mov_i64(R10, i64::MAX);
                    asm.emit_and_rr(RAX, R10);
                    asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                }
                _ => unreachable!("float fast leaf excluded other UnaryFloatOp"),
            },
            Instruction::MathExtended { sub_op, operands } => {
                let (op, dst, src) = decode_pure_unary_math_f64(*sub_op, operands)
                    .expect("verified float fast leaf MathExtended");
                match op {
                    MathSubOpcode::AbsF64 => {
                        asm.emit_load_i64(RAX, RSP, i32::from(src.0) * 8);
                        asm.emit_mov_i64(R10, i64::MAX);
                        asm.emit_and_rr(RAX, R10);
                        asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                    }
                    MathSubOpcode::SqrtF64 => {
                        asm.emit_movsd_load(XMM0, RSP, i32::from(src.0) * 8);
                        asm.emit_sqrtsd(XMM0, XMM0);
                        asm.emit_movsd_store(RSP, i32::from(dst.0) * 8, XMM0);
                    }
                    _ => unreachable!("float fast leaf excluded helper MathExtended"),
                }
            }
            Instruction::CmpF { op, dst, a, b } => {
                asm.emit_movsd_load(XMM0, RSP, i32::from(a.0) * 8);
                asm.emit_movsd_load(XMM1, RSP, i32::from(b.0) * 8);
                let cc = emit_x86_float_cmp_flags(&mut asm, *op, XMM0, XMM1, XMM0);
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if !dst_dead {
                    asm.emit_setcc_al(cc);
                    asm.emit_movzx_r64_al(RAX);
                    asm.emit_store_i64(RSP, i32::from(dst.0) * 8, RAX);
                }
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cc ^ 1 } else { cc }));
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
            Instruction::Ret { value } => {
                asm.emit_movsd_load(XMM0, RSP, i32::from(value.0) * 8);
                let p = asm.emit_jmp_rel32_placeholder();
                ret_patches.push(p);
            }
            _ => unreachable!("float fast leaf excluded other opcodes"),
        }
        idx += 1;
    }

    asm.emit_xorpd_rr(XMM0, XMM0);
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

/// Chain prelinked read-only entries using the ordinary unmetered JitEntryFn ABI.
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
pub(super) fn emit_borrowed_group(
    readers: &[super::borrowed_run::Reader],
    window: super::borrowed_run::ReaderWindow,
) -> List<u8> {
    emit_borrowed_group_for_abi(readers, window, X86CallingConv::host())
}

fn emit_borrowed_group_for_abi(
    readers: &[super::borrowed_run::Reader],
    window: super::borrowed_run::ReaderWindow,
    abi: X86CallingConv,
) -> List<u8> {
    if readers.is_empty() || readers.len() > super::borrowed_run::MAX_READERS {
        return List::new();
    }
    let mut asm = X86Assembler::new();
    let mut exits = List::with_capacity(readers.len() - 1);
    let saved = [RBX, R12, R13, R14];
    for reg in saved {
        asm.emit_push(reg);
    }

    // Keep the four shared pointers in nonvolatile registers. After four
    // pushes RSP still needs 8 mod 16 bytes to align each nested call.
    let (regs, fuel, out, deopt, frame) = match abi {
        X86CallingConv::SysV => {
            asm.emit_mov_rr(R12, R8);
            (RDI, RSI, RDX, RCX, 8) // stack argument 7
        }
        X86CallingConv::Win64 => {
            // Incoming argument 5, above the saved registers, return address
            // and caller's four home slots. The outbound frame follows.
            asm.emit_load_i64(R12, RSP, 32 + 8 + 32);
            (RCX, RDX, R8, R9, 56) // home slots plus arguments 5..=7
        }
    };
    asm.emit_mov_rr(RBX, regs);
    asm.emit_mov_rr(R13, fuel);
    asm.emit_mov_rr(R14, deopt);
    asm.emit_sub_imm(RSP, frame);

    for (index, reader) in readers.iter().enumerate() {
        let result = ((window.registers() + index) * 8) as i32;
        let views = i32::from(reader.view_start) * 16;
        // A child may clobber its register file and incoming stack slots.
        // Each result lives beyond the full scratch file until group commit.
        asm.emit_xor_rr(RAX, RAX);
        asm.emit_store_i64(RBX, 0, RAX);
        asm.emit_mov_rr(regs, RBX);
        asm.emit_mov_rr(fuel, R13);
        asm.emit_lea_disp(out, RBX, result);
        asm.emit_mov_rr(deopt, R14);
        match abi {
            X86CallingConv::SysV => {
                asm.emit_lea_disp(R8, R12, views);
                asm.emit_mov_rr(R9, RAX); // retired
                asm.emit_store_i64(RSP, 0, RAX); // ctx
            }
            X86CallingConv::Win64 => {
                asm.emit_lea_disp(R10, R12, views);
                asm.emit_store_i64(RSP, 32, R10);
                asm.emit_store_i64(RSP, 40, RAX); // retired
                asm.emit_store_i64(RSP, 48, RAX); // ctx
            }
        }
        asm.emit_mov_i64(R11, reader.entry_ptr as i64);
        asm.emit_call_reg(R11);
        if index + 1 != readers.len() {
            exits.push(asm.emit_child_failure_branch());
        }
    }

    // The first nonzero status or the last child's status is already in EAX.
    let exit = asm.pos();
    for patch in exits {
        asm.patch_rel32(patch, exit);
    }
    asm.emit_add_imm(RSP, frame);
    for reg in saved.into_iter().rev() {
        asm.emit_pop(reg);
    }
    asm.emit_ret();
    asm.bytes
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
    if !metered && is_float_fast_leaf_eligible(region) {
        return emit_x86_64_float_fast_leaf(region, abi);
    }

    let mut asm = X86Assembler::new();
    let has_views = !region.view_params.is_empty();
    let track_fuel = region.has_backedge;
    let can_promote_sysv_fp = abi == X86CallingConv::SysV
        && region.has_backedge
        && !region.has_calls
        && !region.has_runtime_ops
        && !has_math_helper_calls(region)
        && !has_x86_cvt_fi_calls(region);
    let max_loop_fps = if can_promote_sysv_fp {
        LOOP_FP_SYSV.len()
    } else {
        0
    };
    let NativePlan { pred_counts, index_bounds, liveness, store_elision, loop_plan } =
        NativePlan::build(region, NativeTarget {
            gprs: 1,
            floats: max_loop_fps,
            cvt_fi_clears_cache: true,
        });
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

    let mut fused_branch: Option<(usize, u8)> = None;
    let mut skip_clear_at: Option<usize> = None;
    let mut instr_byte_offsets: List<usize> = List::with_capacity(region.instructions.len());
    let mut pc_map: List<PcMapEntry> = List::with_capacity(region.instructions.len());
    let mut patches: List<Patch> = List::new();
    let mut epilogue_patches: List<usize> = List::new();
    let mut deopt_epilogue_patches: List<usize> = List::new();
    let mut deopt_stubs: List<DeoptStub> = List::new();
    let mut segment = 0usize;
    let mut unpaid_prefix: List<usize> = List::with_capacity(region.instructions.len());

    let region_len = region.instructions.len();
    let mut idx = 0usize;
    while idx < region_len {
        let item = &region.instructions[idx];
        if pred_counts[idx] > 0 {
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
        instr_byte_offsets.push(asm.pos());
        pc_map.push(PcMapEntry {
            vbc_pc: item.pc,
            native_offset: asm.byte_pos(),
        });

        let is_runtime_bridge = is_runtime_bridge_item(item);

        if metered {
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
            let p = asm.emit_jmp_rel32_placeholder();
            deopt_stubs.push(DeoptStub {
                patch_off: p,
                status: STATUS_DEOPT_TO_TIER0,
                vbc_pc: item.pc,
                flush: X86DeoptFlushState::default(),
            });
            if metered {
                segment = idx + 1;
            }
            cache.clear();
            fused_branch = None;
            idx += 1;
            continue;
        }

        if item.fused_method_noop {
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

        // Branchless `CMOVcc` if-conversion for pure single-output Int/Bool AND
        // Float diamonds (`R10`/`R11` + `ucomisd`/`cmpsd`, SysV + Win64; gated on
        // `!metered` to preserve exact per-arm metered step counts).
        if !metered
            && let Some(diamond) = try_match_diamond(region, &pred_counts, &liveness, idx, true)
        {
            let out_need_mem = (pred_counts[diamond.join_idx] > 1
                && liveness.is_live_in(diamond.join_idx, diamond.out_reg))
                || store_elision.needs_mem_entering(diamond.join_idx, diamond.out_reg);
            let emit_diamond_cmp = |asm: &mut X86Assembler, cache: &X86RegCache| -> u8 {
                match diamond.cmp {
                    DiamondCmp::Int { op, a, b } => {
                        let ra = cache.read_int_ro(asm, RBX, a, RAX);
                        if let Some(imm) = cache.const_i32(b) {
                            asm.emit_cmp_imm(ra, imm);
                        } else {
                            let rb = cache.read_int_ro(asm, RBX, b, RDX);
                            asm.emit_cmp_rr(ra, rb);
                        }
                        cmp_int_cc(op)
                    }
                    DiamondCmp::Float { op, a, b } => {
                        let xa = cache.read_float_ro(asm, RBX, a, XMM0);
                        let xb = cache.read_float_ro(asm, RBX, b, XMM1);
                        emit_x86_float_cmp_flags(asm, op, xa, xb, XMM0)
                    }
                }
            };
            let (rd_out, cmp_cc) = match diamond.value {
                DiamondValue::Int {
                    then_expr,
                    else_expr,
                } => {
                    let read_ro = |a_asm: &mut X86Assembler, r: u16, scratch: u8| -> u8 {
                        cache.read_int_ro(a_asm, RBX, r, scratch)
                    };
                    let then_hw = emit_x86_arm_int_expr(&mut asm, R10, then_expr, &read_ro);
                    let else_hw = emit_x86_arm_int_expr(&mut asm, R11, else_expr, &read_ro);
                    let cmp_cc = emit_diamond_cmp(&mut asm, &cache);
                    let true_cc = if diamond.invert_for_then {
                        cmp_cc ^ 1
                    } else {
                        cmp_cc
                    };
                    let cur_out = cache.find_gpr(diamond.out_reg);
                    let avoid_a = if cur_out == Some(then_hw) { 255 } else { then_hw };
                    let avoid_b = if cur_out == Some(else_hw) { 255 } else { else_hw };
                    let rd = cache.alloc_gpr_dst(
                        &mut asm,
                        RBX,
                        &liveness,
                        idx,
                        diamond.out_reg,
                        avoid_a,
                        avoid_b,
                    );
                    if rd == then_hw {
                        asm.emit_cmovcc(true_cc ^ 1, rd, else_hw);
                    } else if rd == else_hw {
                        asm.emit_cmovcc(true_cc, rd, then_hw);
                    } else {
                        asm.emit_mov_rr(rd, else_hw);
                        asm.emit_cmovcc(true_cc, rd, then_hw);
                    }
                    cache.finish_int_store(&mut asm, RBX, diamond.out_reg, rd, out_need_mem);
                    (Some(rd), cmp_cc)
                }
                DiamondValue::Float {
                    then_expr,
                    else_expr,
                } => {
                    let read_freg = |a_asm: &mut X86Assembler, r: u16, scratch: u8| -> u8 {
                        cache.read_float_ro(a_asm, RBX, r, scratch)
                    };
                    let read_freg_gpr = |a_asm: &mut X86Assembler, r: u16, dst_gpr: u8| {
                        cache.read_float_bits_to_gpr(a_asm, RBX, r, dst_gpr);
                    };
                    emit_x86_arm_float_expr_to_gpr(
                        &mut asm,
                        R10,
                        then_expr,
                        XMM0,
                        XMM1,
                        &read_freg,
                        &read_freg_gpr,
                    );
                    emit_x86_arm_float_expr_to_gpr(
                        &mut asm,
                        R11,
                        else_expr,
                        XMM0,
                        XMM1,
                        &read_freg,
                        &read_freg_gpr,
                    );
                    let cmp_cc = emit_diamond_cmp(&mut asm, &cache);
                    let true_cc = if diamond.invert_for_then {
                        cmp_cc ^ 1
                    } else {
                        cmp_cc
                    };
                    asm.emit_cmovcc(true_cc, R11, R10);
                    let xd = cache.alloc_fp_dst(
                        &mut asm,
                        RBX,
                        &liveness,
                        idx,
                        diamond.out_reg,
                        255,
                        255,
                    );
                    asm.emit_movq_xmm_gpr(xd, R11);
                    cache.finish_float_gpr_store(&mut asm, RBX, diamond.out_reg, R11, out_need_mem);
                    (None, cmp_cc)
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
                let rcond =
                    cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, cr, rd_out.unwrap_or(255), 255);
                asm.emit_setcc_al(cmp_cc);
                asm.emit_movzx_r64_al(rcond);
                cache.finish_int_store(&mut asm, RBX, cr, rcond, cr_need_mem);
            } else if let Some(cr) = diamond.cond_reg
                && cr != diamond.out_reg
            {
                cache.invalidate(cr);
            }
            for &u in &diamond.live_unit_outs[..diamond.live_unit_outs_len] {
                cache.invalidate(u);
                asm.emit_mov_i64(R10, NAN_UNIT_HEADER as i64);
                asm.emit_store_i64(RBX, i32::from(u) * 8, R10);
            }
            let after_pos = asm.pos();
            let after_byte = asm.byte_pos();
            for k in (idx + 1)..diamond.join_idx {
                instr_byte_offsets.push(after_pos);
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
                    let rv = cache.read_int(&mut asm, RBX, src.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                    // Inline fast-path for `Unit`, `SmallString`, and (when unmetered
                    // with no slow guards) verified cached immutable `MODULE_LITERAL`
                    // in `ctx.text_cache[1]`: zero callout.
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_cmp_rr(R10, RAX);
                    let fast_unit = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_mov_rr(R11, R10);
                    asm.emit_shr_imm(R11, 48);
                    asm.emit_cmp_imm(R11, 0x7FFC);
                    let fast_small = asm.emit_jcc_rel32_placeholder(CC_E);
                    let fast_lit = if !metered {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT1_BITS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                        asm.emit_cmp_rr(R10, RAX);
                        let hit = asm.emit_jcc_rel32_placeholder(CC_E);
                        let slow_pos = asm.pos();
                        asm.patch_rel32(slow_guard, slow_pos);
                        asm.patch_rel32(slow_empty, slow_pos);
                        Some(hit)
                    } else {
                        None
                    };

                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(src.0, item.pc);
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, 16);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, 0);
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, 64);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, 0);
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_drop_typed_text as *const () as usize,
                    );
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });

                    let done_pos = asm.pos();
                    asm.patch_rel32(fast_unit, done_pos);
                    asm.patch_rel32(fast_small, done_pos);
                    if let Some(hit) = fast_lit {
                        asm.patch_rel32(hit, done_pos);
                    }
                    asm.patch_rel32(ok_patch, done_pos);
                    cache.clear();
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_store_i64(RBX, i32::from(src.0) * 8, RAX);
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
                    let rv = cache.read_int(&mut asm, RBX, src.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_cmp_rr(R10, RAX);
                    let fast_unit = asm.emit_jcc_rel32_placeholder(CC_E);

                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(src.0, item.pc);
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, 16);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, i64::from(list_base.0));
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, 64);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, i64::from(list_base.0));
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_drop_typed_list_text as *const () as usize,
                    );
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });

                    let done_pos = asm.pos();
                    asm.patch_rel32(fast_unit, done_pos);
                    asm.patch_rel32(ok_patch, done_pos);
                    cache.clear();
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_store_i64(RBX, i32::from(src.0) * 8, RAX);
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
                    let rv = cache.read_int(&mut asm, RBX, src.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_cmp_rr(R10, RAX);
                    let fast_unit = asm.emit_jcc_rel32_placeholder(CC_E);

                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(src.0, item.pc);
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, 16);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, i64::from(maybe_tid.0));
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, 64);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, i64::from(maybe_tid.0));
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_drop_typed_maybe_scalar as *const () as usize,
                    );
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });

                    let done_pos = asm.pos();
                    asm.patch_rel32(fast_unit, done_pos);
                    asm.patch_rel32(ok_patch, done_pos);
                    cache.clear();
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_store_i64(RBX, i32::from(src.0) * 8, RAX);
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
                    let rv = cache.read_int(&mut asm, RBX, src.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_local_view_meta(view_idx, src.0, item.pc);
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, ctx_disp);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, expected_len as i64);
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, ctx_disp);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, expected_len as i64);
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_drop_scalar_list as *const () as usize,
                    );
                    cache.clear();
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    if view_idx != 0xFF {
                        pinned.reload_view(&mut asm, view_idx);
                    }
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_store_i64(RBX, i32::from(src.0) * 8, RAX);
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
                    let rv = cache.read_int(&mut asm, RBX, src.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_local_view_meta(0xFF, src.0, item.pc);
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, ctx_disp);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, i64::from(expected_tid.0));
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, ctx_disp);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, i64::from(expected_tid.0));
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_drop_owned_record as *const () as usize,
                    );
                    cache.clear();
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    asm.emit_mov_i64(RAX, NAN_UNIT_HEADER as i64);
                    asm.emit_store_i64(RBX, i32::from(src.0) * 8, RAX);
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
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let meta = pack_local_view_meta(view_idx, dst.0, item.pc);
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, ctx_disp);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_i64(RDX, i64::from(*capacity_hint));
                        asm.emit_mov_i64(RCX, i64::from(item.next_pc));
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_i64(R8, i64::from(*capacity_hint));
                        asm.emit_mov_i64(R9, i64::from(item.next_pc));
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_new_list as *const () as usize);
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                pinned.reload_view(&mut asm, view_idx);
                asm.emit_load_i64(R11, RBP, ctx_disp);
                asm.emit_load_i64(R10, R11, 0);
                asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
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
                    if let Some(xv) = cache.find_fp(val.0) {
                        asm.emit_movq_gpr_xmm(R10, xv);
                    } else {
                        asm.emit_load_i64(R10, RBX, i32::from(val.0) * 8);
                    }
                } else {
                    let rv = cache.read_int(&mut asm, RBX, val.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                }
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                let mut fast_done_patch: Option<usize> = None;
                if !metered {
                    let v_i32 = i32::from(view_idx);
                    asm.emit_load_i64(RCX, RBP, ctx_disp);
                    asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_load_i64(R11, R12, v_i32 * 16 + 8); // len
                    asm.emit_load_i64(RDX, RCX, CTX_OFF_LOCAL_LIST_CAPS as i32 + v_i32 * 8); // cap
                    asm.emit_cmp_rr(R11, RDX);
                    let slow_cap = asm.emit_jcc_rel32_placeholder(CC_AE);
                    let slow_val = if elem == ArrayElemKind::Float {
                        asm.emit_mov_rr(RAX, R10);
                        asm.emit_float_nan_check_rax()
                    } else {
                        asm.emit_mov_rr(RAX, R10);
                        asm.emit_shl_imm(RAX, 16);
                        asm.emit_sar_imm(RAX, 16);
                        asm.emit_cmp_rr(RAX, R10);
                        let br = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_mov_rr(RAX, R10);
                        asm.emit_mov_i64(RDX, 0x0000_FFFF_FFFF_FFFFu64 as i64);
                        asm.emit_and_rr(RAX, RDX);
                        asm.emit_mov_i64(RDX, 0x7FF9_0000_0000_0000u64 as i64);
                        asm.emit_or_rr(RAX, RDX);
                        br
                    };
                    let data_hw = pinned.load_view_data(&mut asm, view_idx, RDX);
                    asm.emit_store_sib8(data_hw, R11, RAX);
                    asm.emit_mov_rr(R8, R11);
                    asm.emit_add_imm(R8, 1);
                    asm.emit_store_i64(R12, v_i32 * 16 + 8, R8);
                    if let Some(len_hw) = pinned.view_len_reg(view_idx) {
                        asm.emit_mov_rr(len_hw, R8);
                    }
                    asm.emit_mov_i64(RDX, 0x7FF9_0000_0000_0000u64 as i64);
                    asm.emit_or_rr(R8, RDX);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_LOCAL_LIST_HDRS as i32 + v_i32 * 8);
                    asm.emit_store_i64(RAX, 0, R8);
                    fast_done_patch = Some(asm.emit_jmp_rel32_placeholder());
                    let slow_pos = asm.pos();
                    asm.patch_rel32(slow_guard, slow_pos);
                    asm.patch_rel32(slow_cap, slow_pos);
                    asm.patch_rel32(slow_val, slow_pos);
                }
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let meta = pack_local_view_meta(view_idx, 0, item.pc);
                let elem_tag = if elem == ArrayElemKind::Float { 1i64 } else { 0i64 };
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, ctx_disp);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_rr(RDX, R10);
                        asm.emit_mov_i64(RCX, elem_tag);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_rr(R8, R10);
                        asm.emit_mov_i64(R9, elem_tag);
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_list_push_grow as *const () as usize);
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let slow_ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, slow_ok_pos);
                pinned.reload_view(&mut asm, view_idx);
                let done_pos = asm.pos();
                if let Some(p) = fast_done_patch {
                    asm.patch_rel32(p, done_pos);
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
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let meta = pack_pc_meta(0, item.pc);
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, ctx_disp);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_i64(RDX, i64::from(*type_id));
                        asm.emit_mov_i64(RCX, i64::from(*field_count));
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_i64(R8, i64::from(*type_id));
                        asm.emit_mov_i64(R9, i64::from(*field_count));
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_new_record as *const () as usize);
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                asm.emit_load_i64(R11, RBP, ctx_disp);
                asm.emit_load_i64(R10, R11, 0);
                asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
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
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                if rs != R10 {
                    asm.emit_mov_rr(R10, rs);
                }
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let meta = pack_pc_meta(0, item.pc);
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, ctx_disp);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_rr(RDX, R10);
                        asm.emit_mov_i64(RCX, expected_len as i64);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_rr(R8, R10);
                        asm.emit_mov_i64(R9, expected_len as i64);
                    }
                }
                emit_helper_call(
                    &mut asm,
                    abi,
                    jit_rt_clone_scalar_list as *const () as usize,
                );
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                asm.emit_load_i64(R11, RBP, ctx_disp);
                asm.emit_load_i64(R10, R11, 0);
                asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::TryBegin { handler_offset } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let handler_pc = i64::from(item.next_pc) + i64::from(*handler_offset);
                let meta = pack_pc_meta(0, item.pc);
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, 16);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_i64(RDX, handler_pc);
                        asm.emit_mov_i64(RCX, 0);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, 64);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_i64(R8, handler_pc);
                        asm.emit_mov_i64(R9, 0);
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_try_begin as *const () as usize);
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::TryEnd => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let meta = pack_pc_meta(0, item.pc);
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, 16);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_i64(RDX, 0);
                        asm.emit_mov_i64(RCX, 0);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, 64);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_i64(R8, 0);
                        asm.emit_mov_i64(R9, 0);
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_try_end as *const () as usize);
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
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
                let ra = cache.read_int(&mut asm, RBX, a_r.0, R10);
                if ra != R10 {
                    asm.emit_mov_rr(R10, ra);
                }
                if let Some(br) = b_r_opt {
                    let rb = cache.read_int(&mut asm, RBX, br.0, R11);
                    if rb != R11 {
                        asm.emit_mov_rr(R11, rb);
                    }
                } else {
                    asm.emit_mov_i64(R11, 0);
                }

                // Inline fast-paths (`SmallString` + window-scoped `CachedTextSlice`
                // when `!metered && ctx.has_slow_guards == 0`): preserve `R10`/`R11`
                // on every miss so canonical `jit_rt_text_op` handles full matching.
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                let mut fast_done_patches: List<usize> = List::new();
                if op_tag == TEXT_OP_EQ {
                    asm.emit_mov_rr(RAX, R10);
                    asm.emit_shr_imm(RAX, 48);
                    asm.emit_cmp_imm(RAX, 0x7FFC);
                    let slow_a = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_mov_rr(RAX, R11);
                    asm.emit_shr_imm(RAX, 48);
                    asm.emit_cmp_imm(RAX, 0x7FFC);
                    let slow_b = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_cmp_rr(R10, R11);
                    asm.emit_setcc_al(CC_E);
                    asm.emit_movzx_r64_al(R10);
                    let done_p = asm.emit_jmp_rel32_placeholder();
                    fast_done_patches.push(done_p);
                    let slow_pos = asm.pos();
                    asm.patch_rel32(slow_a, slow_pos);
                    asm.patch_rel32(slow_b, slow_pos);
                } else if !metered && op_tag == TEXT_OP_HAS_PREFIX {
                    asm.emit_load_i64(RCX, RBP, ctx_disp);
                    asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);

                    // Branch 1: `text` (`R10`) is a `SmallString`.
                    asm.emit_mov_rr(RAX, R10);
                    asm.emit_shr_imm(RAX, 48);
                    asm.emit_cmp_imm(RAX, 0x7FFC);
                    let try_slot0 = asm.emit_jcc_rel32_placeholder(CC_NE);

                    // 1a: `prefix` (`R11`) is a non-empty `SmallString`.
                    asm.emit_mov_rr(RAX, R11);
                    asm.emit_shr_imm(RAX, 48);
                    asm.emit_cmp_imm(RAX, 0x7FFC);
                    let small_vs_s1 = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_mov_rr(RAX, R11);
                    asm.emit_and_imm32(RAX, 0xFF);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_sm_empty_pfx = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_mov_rr(RDX, R10);
                    asm.emit_and_imm32(RDX, 0xFF);
                    asm.emit_cmp_rr(RDX, RAX);
                    let slow_sm_match = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_mov_i64(R10, 0);
                    fast_done_patches.push(asm.emit_jmp_rel32_placeholder());

                    // 1b: `text` is `SmallString` (<= 6 bytes) and `prefix` hits Slot 1 (`len > 6`).
                    let small_vs_s1_pos = asm.pos();
                    asm.patch_rel32(small_vs_s1, small_vs_s1_pos);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT1_BITS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_sm_s1_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_rr(R11, RAX);
                    let slow_sm_s1_miss = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT1_LEN as i32);
                    asm.emit_cmp_imm(RAX, 6);
                    let slow_sm_s1_short = asm.emit_jcc_rel32_placeholder(CC_BE);
                    asm.emit_mov_i64(R10, 0);
                    fast_done_patches.push(asm.emit_jmp_rel32_placeholder());

                    // Branch 2: `text` (`R10`) hits verified cached heap slice in Slot 0.
                    let try_slot0_pos = asm.pos();
                    asm.patch_rel32(try_slot0, try_slot0_pos);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT0_BITS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_s0_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_rr(R10, RAX);
                    let slow_s0_miss = asm.emit_jcc_rel32_placeholder(CC_NE);

                    // 2a: `prefix` (`R11`) is a non-empty `SmallString`.
                    asm.emit_mov_rr(RAX, R11);
                    asm.emit_shr_imm(RAX, 48);
                    asm.emit_cmp_imm(RAX, 0x7FFC);
                    let s0_vs_s1 = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_mov_rr(RDX, R11);
                    asm.emit_and_imm32(RDX, 0xFF);
                    asm.emit_test_rr(RDX, RDX);
                    let slow_s0_empty_pfx = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT0_LEN as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let s0_empty_hay_false = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT0_DATA as i32);
                    asm.emit_load_u8(RAX, RAX, 0);
                    asm.emit_cmp_rr(RAX, RDX);
                    let slow_s0_sm_match = asm.emit_jcc_rel32_placeholder(CC_E);
                    let s0_sm_false = asm.emit_jmp_rel32_placeholder();

                    // 2b: `prefix` (`R11`) hits verified cached `MODULE_LITERAL` in Slot 1.
                    let s0_vs_s1_pos = asm.pos();
                    asm.patch_rel32(s0_vs_s1, s0_vs_s1_pos);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT1_BITS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_s0_s1_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_rr(R11, RAX);
                    let slow_s0_s1_miss = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_load_i64(RDX, RCX, CTX_OFF_SLOT1_LEN as i32);
                    asm.emit_test_rr(RDX, RDX);
                    let slow_s0_s1_zero = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT0_LEN as i32);
                    asm.emit_cmp_rr(RAX, RDX);
                    let s0_too_short_false = asm.emit_jcc_rel32_placeholder(CC_B);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT0_DATA as i32);
                    asm.emit_load_u8(RAX, RAX, 0);
                    asm.emit_load_i64(RDX, RCX, CTX_OFF_SLOT1_DATA as i32);
                    asm.emit_load_u8(RDX, RDX, 0);
                    asm.emit_cmp_rr(RAX, RDX);
                    let slow_s0_s1_match = asm.emit_jcc_rel32_placeholder(CC_E);

                    let fast_false_pos = asm.pos();
                    asm.patch_rel32(s0_empty_hay_false, fast_false_pos);
                    asm.patch_rel32(s0_sm_false, fast_false_pos);
                    asm.patch_rel32(s0_too_short_false, fast_false_pos);
                    asm.emit_mov_i64(R10, 0);
                    fast_done_patches.push(asm.emit_jmp_rel32_placeholder());

                    let slow_pos = asm.pos();
                    asm.patch_rel32(slow_guard, slow_pos);
                    asm.patch_rel32(slow_sm_empty_pfx, slow_pos);
                    asm.patch_rel32(slow_sm_match, slow_pos);
                    asm.patch_rel32(slow_sm_s1_empty, slow_pos);
                    asm.patch_rel32(slow_sm_s1_miss, slow_pos);
                    asm.patch_rel32(slow_sm_s1_short, slow_pos);
                    asm.patch_rel32(slow_s0_empty, slow_pos);
                    asm.patch_rel32(slow_s0_miss, slow_pos);
                    asm.patch_rel32(slow_s0_empty_pfx, slow_pos);
                    asm.patch_rel32(slow_s0_sm_match, slow_pos);
                    asm.patch_rel32(slow_s0_s1_empty, slow_pos);
                    asm.patch_rel32(slow_s0_s1_miss, slow_pos);
                    asm.patch_rel32(slow_s0_s1_zero, slow_pos);
                    asm.patch_rel32(slow_s0_s1_match, slow_pos);
                } else if !metered && op_tag == TEXT_OP_BYTE_LEN {
                    asm.emit_load_i64(RCX, RBP, ctx_disp);
                    asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT0_BITS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let try_s1_a = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_rr(R10, RAX);
                    let try_s1_b = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_load_i64(R10, RCX, CTX_OFF_SLOT0_LEN as i32);
                    fast_done_patches.push(asm.emit_jmp_rel32_placeholder());
                    let s1_pos = asm.pos();
                    asm.patch_rel32(try_s1_a, s1_pos);
                    asm.patch_rel32(try_s1_b, s1_pos);
                    asm.emit_load_i64(RAX, RCX, CTX_OFF_SLOT1_BITS as i32);
                    asm.emit_test_rr(RAX, RAX);
                    let slow_s1_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_rr(R10, RAX);
                    let slow_s1_miss = asm.emit_jcc_rel32_placeholder(CC_NE);
                    asm.emit_load_i64(R10, RCX, CTX_OFF_SLOT1_LEN as i32);
                    fast_done_patches.push(asm.emit_jmp_rel32_placeholder());
                    let slow_pos = asm.pos();
                    asm.patch_rel32(slow_guard, slow_pos);
                    asm.patch_rel32(slow_s1_empty, slow_pos);
                    asm.patch_rel32(slow_s1_miss, slow_pos);
                }

                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let meta = pack_pc_meta(u16::from(op_tag), item.pc);
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, 16);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_rr(RDX, R10);
                        asm.emit_mov_rr(RCX, R11);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, 64);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_rr(R8, R10);
                        asm.emit_mov_rr(R9, R11);
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_text_op as *const () as usize);
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                asm.emit_load_i64(R11, RBP, ctx_disp);
                asm.emit_load_i64(R10, R11, 0);

                if !fast_done_patches.is_empty() {
                    let merge_pos = asm.pos();
                    for done_p in fast_done_patches.iter() {
                        asm.patch_rel32(*done_p, merge_pos);
                    }
                }
                cache.clear();
                let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst_r.0, 255, 255);
                if rd != R10 {
                    asm.emit_mov_rr(rd, R10);
                }
                cache.finish_int_store(&mut asm, RBX, dst_r.0, rd, need_mem);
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
                        } else if !cache.try_rename_dead_gpr_slot(
                            &mut asm,
                            RBX,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            src.0,
                            need_mem,
                        ) {
                            let src_vn = cache.facts.vn_of(src.0);
                            let cval = cache.known_const_val(src.0);
                            let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                            let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, rs, 255);
                            asm.emit_mov_rr(rd, rs);
                            cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                            cache.set_known_const(dst.0, cval);
                            cache.facts.set_reg_vn(dst.0, src_vn);
                        }
                    } else if kind == ScalarSlotKind::Float {
                        if !cache.try_rename_dead_fp_slot(
                            &mut asm,
                            RBX,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            src.0,
                            need_mem,
                        ) {
                            let src_vn = cache.facts.vn_of(src.0);
                            let fp_const = cache.known_fp_const_bits(src.0);
                            let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                            let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, xs, 255);
                            asm.emit_movapd_rr(xd, xs);
                            cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                            cache.set_fp_const(dst.0, fp_const);
                            cache.facts.set_reg_vn(dst.0, src_vn);
                        }
                    } else {
                        cache.invalidate(dst.0);
                        asm.emit_load_i64(R10, RBX, i32::from(src.0) * 8);
                        asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
                    }
                }
            }
            Instruction::LoadI { dst, value } => {
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, *value);
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    asm.emit_mov_i64(rd, *value);
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(*value));
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let v = i64::from(*value);
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, v);
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    asm.emit_mov_i64(rd, v);
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(v));
                }
            }
            Instruction::LoadF { dst, value } => {
                cache.emit_load_float_const(
                    &mut asm,
                    RBX,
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
                            RBX,
                            &liveness,
                            idx,
                            dst.0,
                            bits as u64,
                            need_mem,
                        );
                    } else if !need_mem && cache.can_bind_lazy_const(dst.0) {
                        cache.bind_lazy_const(dst.0, bits);
                    } else {
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_i64(rd, bits);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                        cache.set_known_const(dst.0, Some(bits));
                    }
                } else {
                    // Heap string constant (> 6 UTF-8 bytes): inline hit against
                    // verified Slot 1 `MODULE_LITERAL` cache when unmetered and free
                    // of slow guards; otherwise load via canonical `literal_cache`.
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    let fast_loadk = if !metered && *const_id != u32::MAX {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_load_i64(R10, RCX, CTX_OFF_SLOT1_BITS as i32);
                        asm.emit_test_rr(R10, R10);
                        let slow_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                        asm.emit_load_u32(RAX, RCX, CTX_OFF_SLOT1_CONST_ID as i32);
                        asm.emit_mov_i64(RDX, i64::from(*const_id));
                        asm.emit_cmp_rr(RAX, RDX);
                        let slow_id = asm.emit_jcc_rel32_placeholder(CC_NE);
                        let hit = asm.emit_jmp_rel32_placeholder();
                        let slow_pos = asm.pos();
                        asm.patch_rel32(slow_guard, slow_pos);
                        asm.patch_rel32(slow_empty, slow_pos);
                        asm.patch_rel32(slow_id, slow_pos);
                        Some(hit)
                    } else {
                        None
                    };
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(0, item.pc);
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, 16);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_i64(RDX, i64::from(*const_id));
                            asm.emit_mov_i64(RCX, 0);
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, 64);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_i64(R8, i64::from(*const_id));
                            asm.emit_mov_i64(R9, 0);
                        }
                    }
                    emit_helper_call(&mut asm, abi, jit_rt_load_const as *const () as usize);
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    asm.emit_load_i64(R11, RBP, ctx_disp);
                    asm.emit_load_i64(R10, R11, 0);
                    if let Some(hit) = fast_loadk {
                        let merge_pos = asm.pos();
                        asm.patch_rel32(hit, merge_pos);
                    }
                    cache.clear();
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    if rd != R10 {
                        asm.emit_mov_rr(rd, R10);
                    }
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    if metered {
                        retire(&mut asm, 1);
                    }
                }
            }
            Instruction::LoadUnit { dst } => {
                cache.invalidate(dst.0);
                asm.emit_mov_i64(R10, NAN_UNIT_HEADER as i64);
                asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
            }
            Instruction::LoadTrue { dst } => {
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, 1);
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    asm.emit_mov_i64(rd, 1);
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(1));
                }
            }
            Instruction::LoadFalse { dst } => {
                if !need_mem && cache.can_bind_lazy_const(dst.0) {
                    cache.bind_lazy_const(dst.0, 0);
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    asm.emit_mov_i64(rd, 0);
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    cache.set_known_const(dst.0, Some(0));
                }
            }
            Instruction::Not { dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, rs, 255);
                asm.emit_test_rr(rs, rs);
                asm.emit_setcc_al(CC_E);
                asm.emit_movzx_r64_al(rd);
                cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
            }
            Instruction::CvtIF { dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                asm.emit_cvtsi2sd(xd, rs);
                cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
            }
            Instruction::CvtBI { dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, rs, 255);
                asm.emit_test_rr(rs, rs);
                asm.emit_setcc_al(CC_NE);
                asm.emit_movzx_r64_al(rd);
                cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
            }
            Instruction::CvtFI { mode, dst, src } => {
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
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
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                }
            }
            Instruction::CvtToF { dst, src } => {
                let sk = item.in_slot_kinds[usize::from(src.0)];
                match sk {
                    ScalarSlotKind::Int => {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_cvtsi2sd(xd, rs);
                        cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        asm.emit_test_rr(rs, rs);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_movzx_r64_al(R11);
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_cvtsi2sd(xd, R11);
                        cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                    }
                    ScalarSlotKind::Float => {
                        if dst != src
                            && !cache.try_rename_dead_fp_slot(
                                &mut asm,
                                RBX,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                src.0,
                                need_mem,
                            )
                        {
                            let src_vn = cache.facts.vn_of(src.0);
                            let fp_const = cache.known_fp_const_bits(src.0);
                            let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                            let xd =
                                cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, xs, 255);
                            asm.emit_movapd_rr(xd, xs);
                            cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                            cache.set_fp_const(dst.0, fp_const);
                            cache.facts.set_reg_vn(dst.0, src_vn);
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
                            } else if !cache.try_rename_dead_gpr_slot(
                                &mut asm,
                                RBX,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                src.0,
                                need_mem,
                            ) {
                                let src_vn = cache.facts.vn_of(src.0);
                                let cval = cache.known_const_val(src.0);
                                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                                let rd = cache.alloc_gpr_dst(
                                    &mut asm,
                                    RBX,
                                    &liveness,
                                    idx,
                                    dst.0,
                                    rs,
                                    255,
                                );
                                asm.emit_mov_rr(rd, rs);
                                cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                                cache.set_known_const(dst.0, cval);
                                cache.facts.set_reg_vn(dst.0, src_vn);
                            }
                        }
                    }
                    ScalarSlotKind::Bool => {
                        let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, rs, 255);
                        asm.emit_test_rr(rs, rs);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_movzx_r64_al(rd);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                    ScalarSlotKind::Float => {
                        debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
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
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                    _ => unreachable!("verified CvtToI requires Int/Bool/Float"),
                }
            }
            Instruction::BinaryI { op, dst, a, b } => match op {
                BinaryIntOp::Add => {
                    let op_a = cache.cse_operand(a.0);
                    let op_b = cache.cse_operand(b.0);
                    if let Some((res_vn, hit_hw)) =
                        cache.facts.find_bin_cse(CseBinOp::Add, op_a, op_b)
                    {
                        cache.emit_int_cse_hit(
                            &mut asm,
                            RBX,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            hit_hw,
                            res_vn,
                            need_mem,
                        );
                    } else {
                        let rd = if let Some(imm) = cache.const_i32(b.0) {
                            let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                            let avoid = if cache.find_gpr(dst.0) == Some(ra) { 255 } else { ra };
                            let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                            asm.emit_mov_rr(rd, ra);
                            asm.emit_add_imm(rd, imm);
                            rd
                        } else if let Some(imm) = cache.const_i32(a.0) {
                            let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                            let avoid = if cache.find_gpr(dst.0) == Some(rb) { 255 } else { rb };
                            let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                            asm.emit_mov_rr(rd, rb);
                            asm.emit_add_imm(rd, imm);
                            rd
                        } else {
                            let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                            let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                            let cur = cache.find_gpr(dst.0);
                            let avoid_a = if cur == Some(ra) { 255 } else { ra };
                            let avoid_b = if cur == Some(rb) { 255 } else { rb };
                            let rd = cache.alloc_gpr_dst(
                                &mut asm,
                                RBX,
                                &liveness,
                                idx,
                                dst.0,
                                avoid_a,
                                avoid_b,
                            );
                            if rd == rb && rd != ra {
                                asm.emit_add_rr(rd, ra);
                            } else {
                                asm.emit_mov_rr(rd, ra);
                                asm.emit_add_rr(rd, rb);
                            }
                            rd
                        };
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                            RBX,
                            &liveness,
                            region_len,
                            idx,
                            dst.0,
                            hit_hw,
                            res_vn,
                            need_mem,
                        );
                    } else {
                        let rd = if let Some(imm) = cache.const_i32(b.0) {
                            let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                            let avoid = if cache.find_gpr(dst.0) == Some(ra) { 255 } else { ra };
                            let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                            asm.emit_mov_rr(rd, ra);
                            asm.emit_sub_imm(rd, imm);
                            rd
                        } else {
                            let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                            let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                            let cur = cache.find_gpr(dst.0);
                            let avoid_a = if cur == Some(ra) { 255 } else { ra };
                            let avoid_b = if cur == Some(rb) { 255 } else { rb };
                            let rd = cache.alloc_gpr_dst(
                                &mut asm,
                                RBX,
                                &liveness,
                                idx,
                                dst.0,
                                avoid_a,
                                avoid_b,
                            );
                            if rd == rb && rd != ra {
                                asm.emit_mov_rr(R11, rb);
                                asm.emit_mov_rr(rd, ra);
                                asm.emit_sub_rr(rd, R11);
                            } else {
                                asm.emit_mov_rr(rd, ra);
                                asm.emit_sub_rr(rd, rb);
                            }
                            rd
                        };
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                            RBX,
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
                            && (i32::try_from(c).is_ok()
                                || (c > 0 && (c as u64).is_power_of_two()))
                        {
                            let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                            let avoid = if cache.find_gpr(dst.0) == Some(ra) { 255 } else { ra };
                            let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                            let ok = try_emit_mul_const_x86(&mut asm, rd, ra, c);
                            debug_assert!(ok);
                            rd
                        } else if let Some(c) = ca
                            && (i32::try_from(c).is_ok()
                                || (c > 0 && (c as u64).is_power_of_two()))
                        {
                            let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                            let avoid = if cache.find_gpr(dst.0) == Some(rb) { 255 } else { rb };
                            let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                            let ok = try_emit_mul_const_x86(&mut asm, rd, rb, c);
                            debug_assert!(ok);
                            rd
                        } else {
                            let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                            let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                            let cur = cache.find_gpr(dst.0);
                            let avoid_a = if cur == Some(ra) { 255 } else { ra };
                            let avoid_b = if cur == Some(rb) { 255 } else { rb };
                            let rd = cache.alloc_gpr_dst(
                                &mut asm,
                                RBX,
                                &liveness,
                                idx,
                                dst.0,
                                avoid_a,
                                avoid_b,
                            );
                            if rd == rb && rd != ra {
                                asm.emit_imul_rr(rd, ra);
                            } else {
                                asm.emit_mov_rr(rd, ra);
                                asm.emit_imul_rr(rd, rb);
                            }
                            rd
                        };
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                        let res_vn = cache.facts.fresh_vn();
                        cache.facts.set_reg_vn(dst.0, res_vn);
                        cache
                            .facts
                            .insert_bin_cse(CseBinOp::Mul, op_a, op_b, res_vn, rd);
                    }
                }
                BinaryIntOp::Div | BinaryIntOp::Mod => {
                    let is_mod = *op == BinaryIntOp::Mod;
                    if let Some(d) = cache
                        .known_const_val(b.0)
                        .filter(|&d| can_strength_reduce_div_const(d))
                    {
                        let ra = cache.read_int(&mut asm, RBX, a.0, RAX);
                        emit_const_div_mod_x86(&mut asm, is_mod, ra, d);
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    } else {
                        let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        asm.emit_test_rr(rb, rb);
                        let div0_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                        deopt_stubs.push(DeoptStub {
                            patch_off: div0_patch,
                            status: STATUS_DIVISION_BY_ZERO,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_rr(rd, RAX);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                }
                _ => unreachable!("verified scalar region rejected BinaryIntOp"),
            },
            Instruction::UnaryI { op, dst, src } => {
                let rs = cache.read_int(&mut asm, RBX, src.0, R10);
                let avoid = if cache.find_gpr(dst.0) == Some(rs) { 255 } else { rs };
                let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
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
                cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                let ra = cache.read_int(&mut asm, RBX, a.0, R10);
                match op {
                    BitwiseOp::Not => {
                        let avoid = if cache.find_gpr(dst.0) == Some(ra) { 255 } else { ra };
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                        asm.emit_mov_rr(rd, ra);
                        asm.emit_not(rd);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                    BitwiseOp::Shl | BitwiseOp::Shr | BitwiseOp::Ushr => {
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        asm.emit_mov_rr(RCX, rb);
                        let avoid = if cache.find_gpr(dst.0) == Some(ra) { 255 } else { ra };
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                        asm.emit_mov_rr(rd, ra);
                        match op {
                            BitwiseOp::Shl => asm.emit_shl_cl(rd),
                            BitwiseOp::Shr => asm.emit_sar_cl(rd),
                            BitwiseOp::Ushr => asm.emit_shr_cl(rd),
                            _ => unreachable!(),
                        }
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                    other => {
                        let rb = cache.read_int(&mut asm, RBX, b.0, R11);
                        let cur = cache.find_gpr(dst.0);
                        let avoid_a = if cur == Some(ra) { 255 } else { ra };
                        let avoid_b = if cur == Some(rb) { 255 } else { rb };
                        let rd =
                            cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid_a, avoid_b);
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
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                let dst_dead = fused
                    .is_some_and(|(bi, _)| is_fused_cmp_dst_dead(region, &liveness, bi, dst.0));
                if dst_dead {
                    cache.invalidate(dst.0);
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    // SETcc, MOVZX, MOV store, and metered LEA all preserve RFLAGS.
                    asm.emit_setcc_al(cc);
                    asm.emit_movzx_r64_al(rd);
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                }
                fused_branch = fused.map(|(bi, inv)| (bi, if inv { cc ^ 1 } else { cc }));
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let xa = cache.read_float(&mut asm, RBX, a.0, 255);
                let xb = cache.read_float(&mut asm, RBX, b.0, xa);
                let cur = cache.find_fp(dst.0);
                let avoid_a = if cur == Some(xa) { 255 } else { xa };
                let avoid_b = if cur == Some(xb) { 255 } else { xb };
                let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid_a, avoid_b);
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
                cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
            }
            Instruction::UnaryF { op, dst, src } => {
                let xs = cache.read_float(&mut asm, RBX, src.0, 255);
                match op {
                    UnaryFloatOp::Sqrt => {
                        let avoid = if cache.find_fp(dst.0) == Some(xs) { 255 } else { xs };
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                        asm.emit_sqrtsd(xd, xs);
                        cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                    }
                    UnaryFloatOp::Neg => {
                        asm.emit_movq_gpr_xmm(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MIN);
                        asm.emit_xor_rr(RAX, R10);
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.finish_float_gpr_store(&mut asm, RBX, dst.0, RAX, need_mem);
                    }
                    UnaryFloatOp::Abs => {
                        asm.emit_movq_gpr_xmm(RAX, xs);
                        asm.emit_mov_i64(R10, i64::MAX);
                        asm.emit_and_rr(RAX, R10);
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.finish_float_gpr_store(&mut asm, RBX, dst.0, RAX, need_mem);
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
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, RAX);
                        cache.finish_float_gpr_store(&mut asm, RBX, dst.0, RAX, need_mem);
                    }
                    MathSubOpcode::SqrtF64 => {
                        let avoid = if cache.find_fp(dst.0) == Some(xs) { 255 } else { xs };
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, avoid, 255);
                        asm.emit_sqrtsd(xd, xs);
                        cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                    }
                    MathSubOpcode::ExpF64 | MathSubOpcode::LogF64 => {
                        debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                        asm.emit_movapd_rr(XMM0, xs);
                        let helper = match op {
                            MathSubOpcode::ExpF64 => jit_math_exp_f64 as *const () as usize,
                            MathSubOpcode::LogF64 => jit_math_ln_f64 as *const () as usize,
                            _ => unreachable!(),
                        };
                        emit_helper_call(&mut asm, abi, helper);
                        cache.clear();
                        if let Some(pfp) = cache.find_promoted_fp(dst.0) {
                            asm.emit_movapd_rr(pfp, XMM0);
                        } else {
                            let xd =
                                cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_movapd_rr(xd, XMM0);
                            cache.finish_float_xmm_store(&mut asm, RBX, dst.0, XMM0, need_mem);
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

                // 1. Read unboxed `elem_raw` -> R10 and `count_raw` -> R11.
                if elem_kind == ScalarSlotKind::Float {
                    if let Some(xw) = cache.find_fp(val_r.0) {
                        asm.emit_movq_gpr_xmm(R10, xw);
                    } else {
                        asm.emit_load_i64(R10, RBX, i32::from(val_r.0) * 8);
                    }
                } else {
                    let rv = cache.read_int(&mut asm, RBX, val_r.0, R10);
                    if rv != R10 {
                        asm.emit_mov_rr(R10, rv);
                    }
                }
                let rc = cache.read_int(&mut asm, RBX, count_r.0, R11);
                if rc != R11 {
                    asm.emit_mov_rr(R11, rc);
                }

                if metered {
                    // Publish live retired count for pre-effect budget verification.
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }

                // 2. Populate 4-register arguments for SysV AMD64 or Microsoft x64 ABI:
                //    `jit_rt_list_fill(ctx, packed_meta, elem_raw, count_raw) -> u32`
                match abi {
                    X86CallingConv::SysV => {
                        // 7th JitEntryFn arg (`ctx`) sits at [rbp + 16].
                        asm.emit_load_i64(RDI, RBP, 16);
                        asm.emit_mov_i64(RSI, packed_meta as i64);
                        asm.emit_mov_rr(RDX, R10);
                        asm.emit_mov_rr(RCX, R11);
                    }
                    X86CallingConv::Win64 => {
                        // 7th JitEntryFn arg (`ctx`) sits at [rbp + 64].
                        asm.emit_load_i64(RCX, RBP, 64);
                        asm.emit_mov_i64(RDX, packed_meta as i64);
                        asm.emit_mov_rr(R8, R10);
                        asm.emit_mov_rr(R9, R11);
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_list_fill as *const () as usize);
                cache.clear();

                // 3. Branch on 4-outcome bridge status in RAX (zero-extended u32):
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);

                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });

                asm.emit_cmp_imm(RAX, BRIDGE_DEOPT_AT_PC as i32);
                let at_pc_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: at_pc_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });

                if metered {
                    retire(&mut asm, 1);
                }
                let next_pc_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: next_pc_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.next_pc,
                    flush: X86DeoptFlushState::default(),
                });

                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                if metered {
                    retire(&mut asm, 1);
                }
            }
            Instruction::CmpF { op, dst, a, b } => {
                let xa = cache.read_float(&mut asm, RBX, a.0, 255);
                let xb = cache.read_float(&mut asm, RBX, b.0, xa);
                // IEEE-754 NaN-exact comparisons via `ucomisd`:
                //   NaN sets ZF=1, PF=1, CF=1.
                //   Gt/Ge/Lt/Le use `seta`/`setae` (swapping operands for Lt/Le),
                //   which are 1-flag NaN-exact and safely fusable with `JmpIf`/`JmpNot`.
                match op {
                    CompareOp::Gt | CompareOp::Ge | CompareOp::Lt | CompareOp::Le => {
                        let cc = match op {
                            CompareOp::Gt => {
                                asm.emit_ucomisd(xa, xb);
                                CC_A
                            }
                            CompareOp::Ge => {
                                asm.emit_ucomisd(xa, xb);
                                CC_AE
                            }
                            CompareOp::Lt => {
                                asm.emit_ucomisd(xb, xa);
                                CC_A
                            }
                            CompareOp::Le => {
                                asm.emit_ucomisd(xb, xa);
                                CC_AE
                            }
                            _ => unreachable!(),
                        };
                        let fused = find_fused_branch_target(region, &pred_counts, idx, dst.0);
                        let dst_dead = fused.is_some_and(|(bi, _)| {
                            is_fused_cmp_dst_dead(region, &liveness, bi, dst.0)
                        });
                        if dst_dead {
                            cache.invalidate(dst.0);
                        } else {
                            let rd =
                                cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_setcc_al(cc);
                            asm.emit_movzx_r64_al(rd);
                            cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                        }
                        fused_branch = fused.map(|(bi, inv)| (bi, if inv { cc ^ 1 } else { cc }));
                    }
                    CompareOp::Eq => {
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_ucomisd(xa, xb);
                        asm.emit_setcc_al(CC_E);
                        asm.emit_setcc_dl(CC_NP);
                        asm.emit_and_al_dl();
                        asm.emit_movzx_r64_al(rd);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                    CompareOp::Ne => {
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_ucomisd(xa, xb);
                        asm.emit_setcc_al(CC_NE);
                        asm.emit_setcc_dl(CC_P);
                        asm.emit_or_al_dl();
                        asm.emit_movzx_r64_al(rd);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                }
            }
            Instruction::Len { dst, arr, .. } => {
                if item.in_slot_kinds[usize::from(arr.0)] == ScalarSlotKind::TextList {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let ra = cache.read_int(&mut asm, RBX, arr.0, R10);
                    if ra != R10 {
                        asm.emit_mov_rr(R10, ra);
                    }
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    let fast_done = if !metered {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_load_i64(RAX, RCX, CTX_OFF_LIST_BITS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                        asm.emit_cmp_rr(R10, RAX);
                        let slow_miss = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_load_i64(R10, RCX, CTX_OFF_LIST_LEN as i32);
                        let done_p = asm.emit_jmp_rel32_placeholder();
                        let slow_pos = asm.pos();
                        asm.patch_rel32(slow_guard, slow_pos);
                        asm.patch_rel32(slow_empty, slow_pos);
                        asm.patch_rel32(slow_miss, slow_pos);
                        Some(done_p)
                    } else {
                        None
                    };
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(u16::from(LIST_OP_LEN), item.pc);
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, 16);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, 0);
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, 64);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, 0);
                        }
                    }
                    emit_helper_call(&mut asm, abi, jit_rt_list_op as *const () as usize);
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    asm.emit_load_i64(R11, RBP, ctx_disp);
                    asm.emit_load_i64(R10, R11, 0);
                    if let Some(done_p) = fast_done {
                        let merge_pos = asm.pos();
                        asm.patch_rel32(done_p, merge_pos);
                    }
                    cache.clear();
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    if rd != R10 {
                        asm.emit_mov_rr(rd, R10);
                    }
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_i64(rd, ni);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                        cache.set_known_const(dst.0, Some(ni));
                    }
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    if let Some(len_hw) = pinned.view_len_reg(view_idx) {
                        asm.emit_mov_rr(rd, len_hw);
                    } else {
                        asm.emit_load_i64(rd, R12, i32::from(view_idx) * 16 + 8);
                    }
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                }
                }
            }
            Instruction::GetE {
                dst,
                arr,
                idx: idx_reg,
            } => {
                if item.in_slot_kinds[usize::from(arr.0)] == ScalarSlotKind::TextList {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                    let ra = cache.read_int(&mut asm, RBX, arr.0, R10);
                    if ra != R10 {
                        asm.emit_mov_rr(R10, ra);
                    }
                    let ri = cache.read_int(&mut asm, RBX, idx_reg.0, R11);
                    if ri != R11 {
                        asm.emit_mov_rr(R11, ri);
                    }
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    let fast_done = if !metered {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_load_u8(RAX, RCX, CTX_OFF_HAS_SLOW_GUARDS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_guard = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_load_i64(RAX, RCX, CTX_OFF_LIST_BITS as i32);
                        asm.emit_test_rr(RAX, RAX);
                        let slow_empty = asm.emit_jcc_rel32_placeholder(CC_E);
                        asm.emit_cmp_rr(R10, RAX);
                        let slow_miss = asm.emit_jcc_rel32_placeholder(CC_NE);
                        asm.emit_load_i64(RAX, RCX, CTX_OFF_LIST_LEN as i32);
                        asm.emit_cmp_rr(R11, RAX);
                        let slow_oob = asm.emit_jcc_rel32_placeholder(CC_AE);
                        asm.emit_load_i64(RAX, RCX, CTX_OFF_LIST_DATA as i32);
                        asm.emit_load_sib8(R10, RAX, R11);
                        let done_p = asm.emit_jmp_rel32_placeholder();
                        let slow_pos = asm.pos();
                        asm.patch_rel32(slow_guard, slow_pos);
                        asm.patch_rel32(slow_empty, slow_pos);
                        asm.patch_rel32(slow_miss, slow_pos);
                        asm.patch_rel32(slow_oob, slow_pos);
                        Some(done_p)
                    } else {
                        None
                    };
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(u16::from(LIST_OP_GET), item.pc);
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, 16);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_rr(RCX, R11);
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, 64);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_rr(R9, R11);
                        }
                    }
                    emit_helper_call(&mut asm, abi, jit_rt_list_op as *const () as usize);
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    asm.emit_load_i64(R11, RBP, ctx_disp);
                    asm.emit_load_i64(R10, R11, 0);
                    if let Some(done_p) = fast_done {
                        let merge_pos = asm.pos();
                        asm.patch_rel32(done_p, merge_pos);
                    }
                    cache.clear();
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    if rd != R10 {
                        asm.emit_mov_rr(rd, R10);
                    }
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                            RBX,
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
                            RBX,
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
                    let ridx = cache.read_int(&mut asm, RBX, idx_reg.0, R10);
                    if !index_bounds.proven(idx)
                        && !cache.facts.is_bound_checked(view_idx, fixed_len, idx_op)
                    {
                        if let Some(imm) = fixed_len.and_then(|n| i32::try_from(n).ok()) {
                            asm.emit_cmp_imm(ridx, imm);
                        } else {
                            let len_hw = pinned.load_view_len(&mut asm, view_idx, R11);
                            asm.emit_cmp_rr(ridx, len_hw);
                        }
                        let oob_patch = asm.emit_jcc_rel32_placeholder(CC_AE);
                        deopt_stubs.push(DeoptStub {
                            patch_off: oob_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                        });
                        cache.facts.record_bound_checked(view_idx, fixed_len, idx_op);
                    }
                    let data_hw = pinned.load_view_data(&mut asm, view_idx, R11);
                    asm.emit_load_sib8(RAX, data_hw, ridx);
                    match elem {
                        ArrayElemKind::Float => {
                            let tag_patch = asm.emit_float_nan_check_rax();
                            deopt_stubs.push(DeoptStub {
                                patch_off: tag_patch,
                                status: STATUS_DEOPT_TO_TIER0,
                                vbc_pc: item.pc,
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let xd =
                                cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_movq_xmm_gpr(xd, RAX);
                            cache.finish_float_gpr_store(&mut asm, RBX, dst.0, RAX, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_gete_cse(view_idx, idx_op, elem, res_vn, xd);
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            asm.emit_shl_imm(RAX, 16);
                            asm.emit_sar_imm(RAX, 16);
                            let rd =
                                cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_mov_rr(rd, RAX);
                            cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_gete_cse(view_idx, idx_op, elem, res_vn, rd);
                        }
                        ArrayElemKind::TaggedValue => {
                            let rd =
                                cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_mov_rr(rd, RAX);
                            cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_gete_cse(view_idx, idx_op, elem, res_vn, rd);
                        }
                    }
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
                let idx_op = cache.cse_operand(idx_reg.0);
                let fixed_len = view_fixed_len(region, view_idx);
                let ridx = cache.read_int(&mut asm, RBX, idx_reg.0, R10);
                if !index_bounds.proven(idx)
                    && !cache.facts.is_bound_checked(view_idx, fixed_len, idx_op)
                {
                    if let Some(imm) = fixed_len.and_then(|n| i32::try_from(n).ok()) {
                        asm.emit_cmp_imm(ridx, imm);
                    } else {
                        let len_hw = pinned.load_view_len(&mut asm, view_idx, R11);
                        asm.emit_cmp_rr(ridx, len_hw);
                    }
                    let oob_patch = asm.emit_jcc_rel32_placeholder(CC_AE);
                    deopt_stubs.push(DeoptStub {
                        patch_off: oob_patch,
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
                        if let Some(xv) = cache.find_fp(val.0) {
                            asm.emit_movq_gpr_xmm(RAX, xv);
                        } else {
                            asm.emit_load_i64(RAX, RBX, i32::from(val.0) * 8);
                        }
                        let nan_patch = asm.emit_float_nan_check_rax();
                        deopt_stubs.push(DeoptStub {
                            patch_off: nan_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                        });
                        asm.emit_mov_rr(RAX, rval);
                        asm.emit_mov_i64(RCX, 0x0000_FFFF_FFFF_FFFFu64 as i64);
                        asm.emit_and_rr(RAX, RCX);
                        asm.emit_mov_i64(RCX, 0x7FF9_0000_0000_0000u64 as i64);
                        asm.emit_or_rr(RAX, RCX);
                        let data_hw = pinned.load_view_data(&mut asm, view_idx, R11);
                        asm.emit_store_sib8(data_hw, ridx, RAX);
                    }
                    ArrayElemKind::TaggedValue => {
                        unreachable!("verified SetE rejects TaggedValue")
                    }
                }
                let resident = match elem {
                    ArrayElemKind::Float => cache.find_fp(val.0),
                    ArrayElemKind::Int => cache.find_gpr(val.0),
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
                let field_slot = u16::try_from(*field_idx).expect("verified field_idx");
                let field_off = i32::from(field_slot) * 8;
                match item.resolved_field_kind {
                    Some(ScalarSlotKind::ArrayView { .. }) => {
                        cache.invalidate(dst.0);
                    }
                    Some(ScalarSlotKind::Float) => {
                        if let Some((res_vn, hit_xhw)) =
                            cache
                                .facts
                                .find_getf_cse(view_idx, field_slot, ScalarSlotKind::Float)
                        {
                            cache.emit_float_cse_hit(
                                &mut asm,
                                RBX,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_xhw,
                                res_vn,
                                need_mem,
                            );
                        } else {
                            let data_hw = pinned.load_view_data(&mut asm, view_idx, R10);
                            asm.emit_load_i64(RAX, data_hw, field_off);
                            let nan_patch = asm.emit_float_nan_check_rax();
                            deopt_stubs.push(DeoptStub {
                                patch_off: nan_patch,
                                status: STATUS_DEOPT_TO_TIER0,
                                vbc_pc: item.pc,
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let xd =
                                cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_movq_xmm_gpr(xd, RAX);
                            cache.finish_float_gpr_store(&mut asm, RBX, dst.0, RAX, need_mem);
                            let res_vn = cache.facts.fresh_vn();
                            cache.facts.set_reg_vn(dst.0, res_vn);
                            cache.facts.insert_getf_cse(
                                view_idx,
                                field_slot,
                                ScalarSlotKind::Float,
                                res_vn,
                                xd,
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
                                RBX,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            asm.emit_shl_imm(RAX, 16);
                            asm.emit_sar_imm(RAX, 16);
                            let rd =
                                cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_mov_rr(rd, RAX);
                            cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                                RBX,
                                &liveness,
                                region_len,
                                idx,
                                dst.0,
                                hit_hw,
                                res_vn,
                                need_mem,
                            );
                        } else {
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
                                flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
                            });
                            let rd =
                                cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_mov_rr(rd, RAX);
                            cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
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
                let robj = cache.read_int(&mut asm, RBX, obj.0, R10);
                if robj != R10 {
                    asm.emit_mov_rr(R10, robj);
                }
                if store_kind == ScalarSlotKind::Float {
                    if let Some(xv) = cache.find_fp(val.0) {
                        asm.emit_movq_gpr_xmm(R11, xv);
                    } else {
                        asm.emit_load_i64(R11, RBX, i32::from(val.0) * 8);
                    }
                } else {
                    let rval = cache.read_int(&mut asm, RBX, val.0, R11);
                    if rval != R11 {
                        asm.emit_mov_rr(R11, rval);
                    }
                }
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let meta = pack_record_field_meta(
                    *field_idx as u16,
                    record_field_kind_tag(store_kind),
                    item.pc,
                );
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, ctx_disp);
                        asm.emit_mov_i64(RSI, meta as i64);
                        asm.emit_mov_rr(RDX, R10);
                        asm.emit_mov_rr(RCX, R11);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_mov_i64(RDX, meta as i64);
                        asm.emit_mov_rr(R8, R10);
                        asm.emit_mov_rr(R9, R11);
                    }
                }
                emit_helper_call(
                    &mut asm,
                    abi,
                    jit_rt_set_record_field as *const () as usize,
                );
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: item.pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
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
                let field_off = i32::from(u16::try_from(*field_idx).expect("verified field_idx")) * 8;
                match item.resolved_field_kind {
                    Some(ScalarSlotKind::Float) => {
                        if let Some(xv) = cache.find_fp(val.0) {
                            asm.emit_movq_gpr_xmm(RAX, xv);
                        } else {
                            asm.emit_load_i64(RAX, RBX, i32::from(val.0) * 8);
                        }
                        let nan_patch = asm.emit_float_nan_check_rax();
                        deopt_stubs.push(DeoptStub {
                            patch_off: nan_patch,
                            status: STATUS_DEOPT_TO_TIER0,
                            vbc_pc: item.pc,
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                            flush: cache.snapshot_dirty_for_deopt(&liveness, idx),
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
                cache.facts.clear_view_reads();
            }
            Instruction::Jmp { .. } => {
                let (target_idx, target_pc, is_backedge) =
                    item.branch_target.expect("verified Jmp target");
                if is_backedge {
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, target_idx).is_empty());
                    asm.emit_test_rr(R13, R13);
                    let fuel_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: fuel_patch,
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                        flush: X86DeoptFlushState::default(),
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
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, target_idx).is_empty());
                    let skip_cc = if take_on_nonzero { CC_E } else { CC_NE };
                    let skip_patch = asm.emit_jcc_rel32_placeholder(skip_cc);
                    asm.emit_test_rr(R13, R13);
                    let fuel_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: fuel_patch,
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                        flush: X86DeoptFlushState::default(),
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
                    debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, target_idx).is_empty());
                    let skip_patch = asm.emit_jcc_rel32_placeholder(cc ^ 1);
                    asm.emit_test_rr(R13, R13);
                    let fuel_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: fuel_patch,
                        status: STATUS_FUEL_EXHAUSTED,
                        vbc_pc: target_pc,
                        flush: X86DeoptFlushState::default(),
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
                        let r0 = cache.read_int(&mut asm, RBX, spec.recv_reg, R10);
                        if r0 != R10 {
                            asm.emit_mov_rr(R10, r0);
                        }
                        let r1 = cache.read_int(&mut asm, RBX, spec.arg0_reg, R11);
                        if r1 != R11 {
                            asm.emit_mov_rr(R11, r1);
                        }
                    }
                    DMK::MapInsert { .. } => {
                        let r0 = cache.read_int(&mut asm, RBX, args.start.0, R10);
                        if r0 != R10 {
                            asm.emit_mov_rr(R10, r0);
                        }
                        let val_reg = args.start.0 + 1;
                        if spec.val_kind == ScalarSlotKind::Float {
                            let xv = cache.read_float(&mut asm, RBX, val_reg, 255);
                            asm.emit_movq_gpr_xmm(R11, xv);
                        } else {
                            let r1 = cache.read_int(&mut asm, RBX, val_reg, R11);
                            if r1 != R11 {
                                asm.emit_mov_rr(R11, r1);
                            }
                        }
                    }
                    DMK::MaybeUnwrapOr { .. } => {
                        let r0 = cache.read_int(&mut asm, RBX, receiver.0, R10);
                        if r0 != R10 {
                            asm.emit_mov_rr(R10, r0);
                        }
                        if spec.val_kind == ScalarSlotKind::Float {
                            let xv = cache.read_float(&mut asm, RBX, args.start.0, 255);
                            asm.emit_movq_gpr_xmm(R11, xv);
                        } else {
                            let r1 = cache.read_int(&mut asm, RBX, args.start.0, R11);
                            if r1 != R11 {
                                asm.emit_mov_rr(R11, r1);
                            }
                        }
                    }
                    DMK::MaybeUnwrap { .. } => {
                        let r0 = cache.read_int(&mut asm, RBX, receiver.0, R10);
                        if r0 != R10 {
                            asm.emit_mov_rr(R10, r0);
                        }
                        asm.emit_mov_i64(R11, 0);
                    }
                    DMK::None | DMK::ListJoin => unreachable!("unverified DirectMethodKind"),
                }
                if metered {
                    asm.emit_load_i64(RAX, RBP, retired_slot);
                    asm.emit_store_i64(RAX, 0, R14);
                }
                let ctx_disp = match abi {
                    X86CallingConv::SysV => 16,
                    X86CallingConv::Win64 => 64,
                };
                match abi {
                    X86CallingConv::SysV => {
                        asm.emit_load_i64(RDI, RBP, ctx_disp);
                        asm.emit_mov_i64(RSI, i64::from(dm_idx));
                        asm.emit_mov_rr(RDX, R10);
                        asm.emit_mov_rr(RCX, R11);
                    }
                    X86CallingConv::Win64 => {
                        asm.emit_load_i64(RCX, RBP, ctx_disp);
                        asm.emit_mov_i64(RDX, i64::from(dm_idx));
                        asm.emit_mov_rr(R8, R10);
                        asm.emit_mov_rr(R9, R11);
                    }
                }
                emit_helper_call(&mut asm, abi, jit_rt_direct_method as *const () as usize);
                cache.clear();
                asm.emit_test_rr(RAX, RAX);
                let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                deopt_stubs.push(DeoptStub {
                    patch_off: err_patch,
                    status: STATUS_RUNTIME_ERROR,
                    vbc_pc: spec.call_pc,
                    flush: X86DeoptFlushState::default(),
                });
                let deopt_patch = asm.emit_jmp_rel32_placeholder();
                deopt_stubs.push(DeoptStub {
                    patch_off: deopt_patch,
                    status: STATUS_DEOPT_TO_TIER0,
                    vbc_pc: spec.resume_pc,
                    flush: X86DeoptFlushState::default(),
                });
                let ok_pos = asm.pos();
                asm.patch_rel32(ok_patch, ok_pos);
                asm.emit_load_i64(R11, RBP, ctx_disp);
                asm.emit_load_i64(R10, R11, 0);
                let returns_float = (matches!(
                    spec.kind,
                    DMK::MaybeUnwrapOr { .. } | DMK::MaybeUnwrap { .. }
                ) || matches!(
                    spec.fusion,
                    super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr { .. }
                )) && spec.val_kind == ScalarSlotKind::Float;
                if returns_float {
                    if let Some(pfp) = cache.find_promoted_fp(dst.0) {
                        asm.emit_movq_xmm_gpr(pfp, R10);
                    } else {
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, R10);
                        cache.finish_float_xmm_store(&mut asm, RBX, dst.0, xd, need_mem);
                    }
                } else if let Some(phw) = cache.find_promoted_gpr(dst.0) {
                    asm.emit_mov_rr(phw, R10);
                } else {
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    if rd != R10 {
                        asm.emit_mov_rr(rd, R10);
                    }
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                }
                if metered {
                    retire(&mut asm, usize::from(spec.step_count));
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
                        cache.emit_load_float_const(
                            &mut asm,
                            RBX,
                            &liveness,
                            idx,
                            dst.0,
                            const_bits as u64,
                            need_mem,
                        );
                    } else if !need_mem && cache.can_bind_lazy_const(dst.0) {
                        cache.bind_lazy_const(dst.0, const_bits);
                    } else {
                        let rd =
                            cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_mov_i64(rd, const_bits);
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                        cache.set_known_const(dst.0, Some(const_bits));
                    }
                    idx += 1;
                    continue;
                }
                debug_assert!(cache.snapshot_dirty_for_deopt(&liveness, idx).is_empty());
                let nc = item.native_callee.as_deref().expect("verified native callee");
                if let Some(rc) = item.ref_call {
                    let ro = cache.read_int(&mut asm, RBX, rc.owner_reg.0, R10);
                    if ro != R10 {
                        asm.emit_mov_rr(R10, ro);
                    }
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_ref_call_meta(
                        dst.0,
                        rc.owner_view_idx,
                        rc.dst_view_idx,
                        item.pc,
                    );
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, ctx_disp);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, i64::from(nc.callee_func_id.0));
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, ctx_disp);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, i64::from(nc.callee_func_id.0));
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_call_native_ref_owner as *const () as usize,
                    );
                    cache.clear();
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_DEOPT_NEXT_PC as i32);
                    let next_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: rc.resume_pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let next_pos = asm.pos();
                    asm.patch_rel32(next_patch, next_pos);
                    asm.emit_load_i64(R11, RBP, ctx_disp);
                    asm.emit_load_i64(R10, R11, 0);
                    asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
                    let next_deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: next_deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.next_pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    if rc.dst_view_idx != 0xFF {
                        pinned.reload_view(&mut asm, rc.dst_view_idx);
                    }
                    asm.emit_load_i64(R11, RBP, ctx_disp);
                    if nc.callee_return_kind == ScalarSlotKind::Float {
                        asm.emit_movsd_load(XMM0, R11, 0);
                        if let Some(pfp) = cache.find_promoted_fp(dst.0) {
                            asm.emit_movapd_rr(pfp, XMM0);
                        } else {
                            let xd = cache.alloc_fp_dst(
                                &mut asm,
                                RBX,
                                &liveness,
                                idx,
                                dst.0,
                                255,
                                255,
                            );
                            asm.emit_movapd_rr(xd, XMM0);
                            cache.finish_float_xmm_store(&mut asm, RBX, dst.0, XMM0, need_mem);
                        }
                    } else {
                        asm.emit_load_i64(R10, R11, 0);
                        let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        if rd != R10 {
                            asm.emit_mov_rr(rd, R10);
                        }
                        cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                    }
                } else if nc.callee_is_bridged_tagged {
                    let arg0_reg = args.start.0;
                    let ra = cache.read_int(&mut asm, RBX, arg0_reg, R10);
                    if ra != R10 {
                        asm.emit_mov_rr(R10, ra);
                    }
                    if metered {
                        asm.emit_load_i64(RAX, RBP, retired_slot);
                        asm.emit_store_i64(RAX, 0, R14);
                    }
                    let meta = pack_pc_meta(dst.0, item.pc);
                    let ctx_disp = match abi {
                        X86CallingConv::SysV => 16,
                        X86CallingConv::Win64 => 64,
                    };
                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_load_i64(RDI, RBP, ctx_disp);
                            asm.emit_mov_i64(RSI, meta as i64);
                            asm.emit_mov_rr(RDX, R10);
                            asm.emit_mov_i64(RCX, i64::from(nc.callee_func_id.0));
                        }
                        X86CallingConv::Win64 => {
                            asm.emit_load_i64(RCX, RBP, ctx_disp);
                            asm.emit_mov_i64(RDX, meta as i64);
                            asm.emit_mov_rr(R8, R10);
                            asm.emit_mov_i64(R9, i64::from(nc.callee_func_id.0));
                        }
                    }
                    emit_helper_call(
                        &mut asm,
                        abi,
                        jit_rt_call_native_tagged as *const () as usize,
                    );
                    cache.clear();
                    asm.emit_test_rr(RAX, RAX);
                    let ok_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    asm.emit_cmp_imm(RAX, BRIDGE_ERROR as i32);
                    let err_patch = asm.emit_jcc_rel32_placeholder(CC_E);
                    deopt_stubs.push(DeoptStub {
                        patch_off: err_patch,
                        status: STATUS_RUNTIME_ERROR,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let deopt_patch = asm.emit_jmp_rel32_placeholder();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState::default(),
                    });
                    let ok_pos = asm.pos();
                    asm.patch_rel32(ok_patch, ok_pos);
                    asm.emit_load_i64(R11, RBP, ctx_disp);
                    asm.emit_load_i64(R10, R11, 0);
                    let rd = cache.alloc_gpr_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                    if rd != R10 {
                        asm.emit_mov_rr(rd, R10);
                    }
                    cache.finish_int_store(&mut asm, RBX, dst.0, rd, need_mem);
                } else if let Some(fast_ptr) = nc.fast_entry_ptr {
                    if nc.callee_return_kind == ScalarSlotKind::Float {
                        // Fast Float leaf call `(XMM0..XMM3) -> XMM0` (volatile on SysV + Win64).
                        // `Call` is a StoreElision barrier and `has_calls` disables `LOOP_FP_SYSV`,
                        // so `[RBX + arg*8]` is always up to date; read directly from FP cache
                        // when the cached register cannot be clobbered by earlier `k' < k`.
                        let argc = args.count;
                        for k in 0..u16::from(argc) {
                            let arg_reg = args.start.0 + k;
                            let target_xmm = k as u8;
                            if let Some(hw) = cache.find_fp(arg_reg)
                                && (hw >= argc || hw == target_xmm)
                            {
                                asm.emit_movapd_rr(target_xmm, hw);
                            } else {
                                asm.emit_movsd_load(target_xmm, RBX, i32::from(arg_reg) * 8);
                            }
                        }
                        asm.emit_mov_i64(RAX, fast_ptr as i64);
                        asm.emit_call_reg(RAX);
                        cache.clear();
                        if let Some(pfp) = cache.find_promoted_fp(dst.0) {
                            asm.emit_movapd_rr(pfp, XMM0);
                        } else {
                            let xd =
                                cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                            asm.emit_movapd_rr(xd, XMM0);
                            cache.finish_float_xmm_store(&mut asm, RBX, dst.0, XMM0, need_mem);
                        }
                    } else {
                        // Promoted Ints live in R15 (disjoint from FAST_LEAF_ARG_REGS);
                        // all other live args are synced to `[rbx + arg*8]` before `Call`.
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
                            let slot0 = cache.gpr_regs[0];
                            asm.emit_mov_rr(slot0, RAX);
                            cache.bind_gpr_exact(dst.0, slot0, None);
                            cache.finish_int_store(&mut asm, RBX, dst.0, slot0, need_mem);
                        }
                    }
                } else {
                    let callee_slots =
                        i32::from(nc.callee_reg_count).max(i32::from(args.count)).max(1);
                    let regs_bytes = (callee_slots * 8 + 15) & !15;
                    let window = super::backend::call_view_window(region, item);
                    let views_bytes = if window.is_some() {
                        0
                    } else {
                        item.call_view_map.map_or(0, |(_, c)| i32::from(c) * 16)
                    };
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

                    let views = if let Some(first) = window {
                        Some((R12, i32::from(first) * 16))
                    } else if let Some((map, count)) = item.call_view_map {
                        for cv in 0..i32::from(count) {
                            let caller_v = map[cv as usize];
                            let dreg = pinned.load_view_data(&mut asm, caller_v, R10);
                            let lreg = pinned.load_view_len(&mut asm, caller_v, R11);
                            asm.emit_store_i64(RSP, views_off + cv * 16, dreg);
                            asm.emit_store_i64(RSP, views_off + cv * 16 + 8, lreg);
                        }
                        Some((RSP, views_off))
                    } else {
                        None
                    };

                    match abi {
                        X86CallingConv::SysV => {
                            asm.emit_lea_disp(RDI, RSP, regs_off);
                            asm.emit_load_i64(RSI, RBP, fuel_slot);
                            asm.emit_lea_disp(RDX, RSP, out_off);
                            asm.emit_lea_disp(RCX, RSP, deopt_off);
                            if let Some((base, offset)) = views {
                                asm.emit_lea_disp(R8, base, offset);
                            } else {
                                asm.emit_mov_i64(R8, 0);
                            }
                            asm.emit_mov_i64(R9, 0);
                        }
                        X86CallingConv::Win64 => {
                            if let Some((base, offset)) = views {
                                asm.emit_lea_disp(R10, base, offset);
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
                    // The fuel pointer is RBP-relative even with the outgoing
                    // frame live. Synchronize before either return path.
                    if sync_fuel {
                        asm.emit_load_i64(R11, RBP, fuel_slot);
                        asm.emit_load_i64(R13, R11, 0);
                    }
                    // Only normal return initializes out_off. The failure
                    // stub restores RSP without reading the output slot.
                    let deopt_patch = asm.emit_child_failure_branch();
                    deopt_stubs.push(DeoptStub {
                        patch_off: deopt_patch,
                        status: STATUS_DEOPT_TO_TIER0,
                        vbc_pc: item.pc,
                        flush: X86DeoptFlushState {
                            child_frame_bytes: frame_bytes,
                            ..Default::default()
                        },
                    });
                    asm.emit_load_i64(R10, RSP, out_off);
                    asm.emit_add_imm(RSP, frame_bytes);
                    if let Some(phw) = cache.find_promoted_gpr(dst.0) {
                        asm.emit_mov_rr(phw, R10);
                    } else if matches!(
                        nc.callee_return_kind,
                        ScalarSlotKind::Int | ScalarSlotKind::Bool
                    ) {
                        let slot0 = cache.gpr_regs[0];
                        asm.emit_mov_rr(slot0, R10);
                        cache.bind_gpr_exact(dst.0, slot0, None);
                        cache.finish_int_store(&mut asm, RBX, dst.0, slot0, need_mem);
                    } else if nc.callee_return_kind == ScalarSlotKind::Float {
                        let xd = cache.alloc_fp_dst(&mut asm, RBX, &liveness, idx, dst.0, 255, 255);
                        asm.emit_movq_xmm_gpr(xd, R10);
                        cache.finish_float_gpr_store(&mut asm, RBX, dst.0, R10, need_mem);
                    } else {
                        asm.emit_store_i64(RBX, i32::from(dst.0) * 8, R10);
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
    let mut seen = pred_counts;
    let mut deopt_pcs = List::with_capacity(deopt_stubs.len().min(seen.len()));
    let mut previous = super::backend::ColdExit::default();
    for stub in deopt_stubs.iter() {
        let stub_pos = asm.pos();
        if let Some(target) = previous.reuse(stub.vbc_pc, stub.status, &stub.flush, stub_pos) {
            asm.patch_rel32(stub.patch_off, target);
            continue;
        }
        asm.patch_rel32(stub.patch_off, stub_pos);
        if stub.flush.child_frame_bytes != 0 {
            asm.emit_add_imm(RSP, stub.flush.child_frame_bytes);
        }
        let sidx = super::backend::record_deopt_pc(region, &mut seen, &mut deopt_pcs, stub.vbc_pc);
        // The common liveness pass must preserve every scalar restored at this PC.
        debug_assert!(region.instructions[sidx].in_slot_kinds.iter().enumerate().all(
            |(r, kind)| !kind.is_live_value() || liveness.is_live_in(sidx, r as u16)
        ));
        // Materialize live dirty cached registers and lazy constants onto
        // `[RBX + r*8]` only on this cold guard-exit path.
        for &(vbc_reg, hw) in &stub.flush.gprs[..stub.flush.gprs_len] {
            asm.emit_store_i64(RBX, i32::from(vbc_reg) * 8, hw);
        }
        for &(vbc_reg, xhw) in &stub.flush.fps[..stub.flush.fps_len] {
            asm.emit_movsd_store(RBX, i32::from(vbc_reg) * 8, xhw);
        }
        for &(vbc_reg, val) in stub.flush.consts.iter() {
            asm.emit_mov_i64(R10, val);
            asm.emit_store_i64(RBX, i32::from(vbc_reg) * 8, R10);
        }
        if track_fuel {
            asm.emit_load_i64(R11, RBP, fuel_slot);
            asm.emit_store_i64(R11, 0, R13);
        }
        if metered {
            if stub.status == STATUS_RUNTIME_ERROR {
                retire(&mut asm, unpaid_prefix[sidx] + 1);
            } else if stub.status != STATUS_FUEL_EXHAUSTED {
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
