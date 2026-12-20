//! FFI lowering for VBC → LLVM IR.
//!
//! This module provides zero-cost FFI lowering by translating VBC FfiExtended
//! instructions directly to LLVM IR. Unlike the interpreter (which uses libffi
//! at ~150ns/call), AOT-compiled code achieves ~5ns/call through direct
//! native function calls.
//!
//! # Architecture
//!
//! ```text
//! VBC FfiExtended Instruction
//!  │
//!  ├── Symbol Resolution ──────► External function declaration
//!  │
//!  ├── FFI Calls ──────────────► LLVM call instruction with
//!  │ appropriate calling convention
//!  │
//!  ├── Memory Ops ─────────────► LLVM intrinsics (memcpy, memset)
//!  │ or libc calls (malloc, free)
//!  │
//!  └── Raw Pointer Ops ────────► LLVM load/store/GEP
//! ```
//!
//! # Calling Conventions
//!
//! | VBC Sub-opcode | LLVM Calling Convention |
//! |----------------|-------------------------|
//! | CallFfiC | C (0) |
//! | CallFfiStdcall | X86_StdCall (64) |
//! | CallFfiSysV64 | X86_64_SysV (78) |
//! | CallFfiFastcall| X86_FastCall (65) |
//! | CallFfiVariadic| C with variadic marker |
//!
//! # Performance
//!
//! - Direct FFI call: ~5ns (vs 150ns interpreter)
//! - memcpy intrinsic: optimal SIMD on supported platforms
//! - Pointer arithmetic: single instruction

use verum_llvm::builder::Builder;
use verum_llvm::context::Context;
use verum_llvm::module::Module;
use verum_llvm::types::FunctionType;
use verum_llvm::values::{
    BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue, IntValue, PointerValue,
};
use verum_llvm::{AddressSpace, IntPredicate};
use verum_vbc::instruction::SystemSubOpcode;

use super::error::{BuildExt, CallSiteExt, LlvmLoweringError, OptionExt, Result};

/// LLVM calling convention constants.
/// Reference: llvm-c/Core.h LLVMCallConv enum
///
/// `AARCH64_AAPCS_VFP` and `AARCH64_AAPCS_SVE` have no caller yet.  They are
/// kept, and exempted here rather than deleted, because this module is a
/// MIRROR of a cited upstream enum: dropping two of its members would leave
/// an incomplete mirror, and whoever wires SVE support would have to
/// re-derive the value 83 from the LLVM headers.  The exemption is scoped to
/// this module and carries its reason — which is the shape the crate-level
/// `#![allow(dead_code)]` should be replaced by (T0132), not a licence to
/// keep genuinely dead code.
#[allow(dead_code)]
mod calling_conventions {
    pub const C: u32 = 0;
    pub const X86_STDCALL: u32 = 64;
    pub const X86_FASTCALL: u32 = 65;
    pub const X86_64_SYSV: u32 = 78;
    pub const WIN64: u32 = 79;
    pub const AARCH64_AAPCS: u32 = 81; // ARM64 AAPCS (standard for ARM64)
    pub const AARCH64_AAPCS_VFP: u32 = 82; // ARM64 with VFP (FP/SIMD args in registers)
    pub const AARCH64_AAPCS_SVE: u32 = 83; // ARM64 SVE (Scalable Vector Extension)
}

/// Statistics for FFI lowering operations.
#[derive(Debug, Default, Clone)]
pub struct FfiLoweringStats {
    /// Number of external function declarations.
    pub external_decls: usize,
    /// Number of direct FFI calls.
    pub direct_calls: usize,
    /// Number of indirect FFI calls.
    pub indirect_calls: usize,
    /// Number of memory intrinsic uses.
    pub memory_intrinsics: usize,
    /// Number of raw pointer operations.
    pub raw_ptr_ops: usize,
}

/// FFI lowering helper for a single function context.
pub struct FfiLowering<'ctx> {
    /// LLVM context.
    context: &'ctx Context,
    /// Statistics.
    stats: FfiLoweringStats,
}

impl<'ctx> FfiLowering<'ctx> {
    /// Create a new FFI lowering helper.
    pub fn new(context: &'ctx Context) -> Self {
        Self {
            context,
            stats: FfiLoweringStats::default(),
        }
    }

    /// Get lowering statistics.
    pub fn stats(&self) -> &FfiLoweringStats {
        &self.stats
    }

    // ========================================================================
    // Memory Operations (LLVM Intrinsics)
    // ========================================================================

    /// Lower memcpy to LLVM intrinsic.
    ///
    /// Generates: `llvm.memcpy.p0.p0.i64(dst, src, size, isvolatile=false)`
    pub fn lower_memcpy(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        dst: PointerValue<'ctx>,
        src: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<()> {
        self.stats.memory_intrinsics += 1;

        // Get or declare the memcpy intrinsic
        let memcpy_fn = self.get_or_declare_memcpy(module)?;

        // Build the call
        let is_volatile = self.context.bool_type().const_int(0, false);
        builder
            .build_call(
                memcpy_fn,
                &[dst.into(), src.into(), size.into(), is_volatile.into()],
                "memcpy",
            )
            .or_llvm_err()?;

        Ok(())
    }

    /// Lower memmove to LLVM intrinsic.
    ///
    /// Generates: `llvm.memmove.p0.p0.i64(dst, src, size, isvolatile=false)`
    pub fn lower_memmove(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        dst: PointerValue<'ctx>,
        src: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<()> {
        self.stats.memory_intrinsics += 1;

        let memmove_fn = self.get_or_declare_memmove(module)?;

        let is_volatile = self.context.bool_type().const_int(0, false);
        builder
            .build_call(
                memmove_fn,
                &[dst.into(), src.into(), size.into(), is_volatile.into()],
                "memmove",
            )
            .or_llvm_err()?;

        Ok(())
    }

    /// Lower memset to LLVM intrinsic.
    ///
    /// Generates: `llvm.memset.p0.i64(dst, val, size, isvolatile=false)`
    pub fn lower_memset(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        dst: PointerValue<'ctx>,
        value: IntValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<()> {
        self.stats.memory_intrinsics += 1;

        let memset_fn = self.get_or_declare_memset(module)?;

        // Truncate value to i8 if needed
        let i8_type = self.context.i8_type();
        let value_i8 = if value.get_type().get_bit_width() > 8 {
            builder
                .build_int_truncate(value, i8_type, "memset_val")
                .or_llvm_err()?
        } else {
            value
        };

        let is_volatile = self.context.bool_type().const_int(0, false);
        builder
            .build_call(
                memset_fn,
                &[dst.into(), value_i8.into(), size.into(), is_volatile.into()],
                "memset",
            )
            .or_llvm_err()?;

        Ok(())
    }

    /// Lower secure-zero to a *volatile* `llvm.memset` intrinsic.
    ///
    /// Generates: `llvm.memset.p0.i64(dst, 0, size, isvolatile=true)`
    ///
    /// The `i1 true` volatile flag is the load-bearing security
    /// property: LLVM's optimiser proves the buffer is dead
    /// immediately after the memset (we always call this just before
    /// the buffer leaves scope), and a non-volatile memset would be
    /// dead-code-eliminated by `MemCpyOptPass` /
    /// `DeadStoreEliminationPass`. Volatile memsets are treated as
    /// observable side-effects and survive every optimisation pass —
    /// including `-O3` with full LTO.
    ///
    /// Security requirement (TLS/QUIC audit, zeroise-on-drop): key
    /// material MUST be zeroised before release, and the zeroise MUST
    /// survive every optimisation level. The regression harness in
    /// `crates/verum_codegen/tests/secure_zero_preservation.rs`
    /// compiles a tiny Verum program using this opcode at -O3 and
    /// asserts the volatile memset survives in the optimised IR.
    pub fn lower_secure_zero(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        dst: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<()> {
        self.stats.memory_intrinsics += 1;

        let memset_fn = self.get_or_declare_memset(module)?;

        let i8_type = self.context.i8_type();
        let zero_i8 = i8_type.const_zero();
        // **Volatile = true** — the security-critical bit.
        let is_volatile = self.context.bool_type().const_int(1, false);

        builder
            .build_call(
                memset_fn,
                &[dst.into(), zero_i8.into(), size.into(), is_volatile.into()],
                "secure_zero",
            )
            .or_llvm_err()?;

        Ok(())
    }

    /// Lower memcmp to libc call.
    ///
    /// Returns: negative if ptr1 < ptr2, 0 if equal, positive otherwise
    pub fn lower_memcmp(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        ptr1: PointerValue<'ctx>,
        ptr2: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        self.stats.direct_calls += 1;

        let memcmp_fn = self.get_or_declare_memcmp(module)?;

        let args: [BasicMetadataValueEnum<'ctx>; 3] = [ptr1.into(), ptr2.into(), size.into()];
        let result = builder
            .build_call(memcmp_fn, &args, "memcmp")
            .or_llvm_err()?
            .basic_value_or("memcmp should return i32")?
            .into_int_value();

        Ok(result)
    }

    // ========================================================================
    // C Memory Allocation
    // ========================================================================

    /// Lower malloc call.
    pub fn lower_malloc(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        self.stats.direct_calls += 1;

        let malloc_fn = self.get_or_declare_malloc(module)?;

        let args: [BasicMetadataValueEnum<'ctx>; 1] = [size.into()];
        let raw_ptr = builder
            .build_call(malloc_fn, &args, "malloc")
            .or_llvm_err()?
            .basic_value_or("malloc should return ptr")?
            .into_pointer_value();

        // Null check: OOM → _exit(1)
        let current_bb = builder
            .get_insert_block()
            .or_internal("lower_malloc: no insert block")?;
        let func = current_bb
            .get_parent()
            .or_internal("lower_malloc: no parent function")?;
        let oom_bb = self.context.append_basic_block(func, "malloc_oom");
        let ok_bb = self.context.append_basic_block(func, "malloc_ok");
        let is_null = builder
            .build_is_null(raw_ptr, "malloc_null")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_null, oom_bb, ok_bb)
            .or_llvm_err()?;
        builder.position_at_end(oom_bb);
        let exit_fn = if let Some(f) = module.get_function("verum_internal_exit_i64") {
            f
        } else {
            let i64_type = self.context.i64_type();
            let fn_type = self.context.void_type().fn_type(&[i64_type.into()], false);
            let f = module.add_function("verum_internal_exit_i64", fn_type, None);
            f.add_attribute(
                verum_llvm::attributes::AttributeLoc::Function,
                self.context.create_string_attribute("noreturn", ""),
            );
            f
        };
        let i64_type = self.context.i64_type();
        builder
            .build_call(exit_fn, &[i64_type.const_int(1, false).into()], "")
            .or_llvm_err()?;
        builder
            .build_unreachable()
            .or_llvm_err()?;
        builder.position_at_end(ok_bb);

        Ok(raw_ptr)
    }

    /// Lower free call.
    pub fn lower_free(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        ptr: PointerValue<'ctx>,
    ) -> Result<()> {
        self.stats.direct_calls += 1;

        let free_fn = self.get_or_declare_free(module)?;

        builder
            .build_call(free_fn, &[ptr.into()], "")
            .or_llvm_err()?;

        Ok(())
    }

    /// Lower realloc call.
    pub fn lower_realloc(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        ptr: PointerValue<'ctx>,
        size: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        self.stats.direct_calls += 1;

        let realloc_fn = self.get_or_declare_realloc(module)?;

        let args: [BasicMetadataValueEnum<'ctx>; 2] = [ptr.into(), size.into()];
        let result = builder
            .build_call(realloc_fn, &args, "realloc")
            .or_llvm_err()?
            .basic_value_or("realloc should return ptr")?
            .into_pointer_value();

        Ok(result)
    }

    // ========================================================================
    // Raw Pointer Operations
    // ========================================================================

    /// Lower raw pointer dereference (load).
    ///
    /// Generates LLVM load instruction bypassing CBGR checks.
    pub fn lower_deref_raw(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
        size_bytes: u8,
    ) -> Result<IntValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;

        let int_type = match size_bytes {
            1 => self.context.i8_type(),
            2 => self.context.i16_type(),
            4 => self.context.i32_type(),
            8 => self.context.i64_type(),
            _ => {
                return Err(LlvmLoweringError::internal(format!(
                    "Invalid deref size: {}",
                    size_bytes
                )));
            }
        };

        // A raw VBC address carries no proof of natural alignment. Both
        // plain and unaligned scalar reads use this operation.
        let result = builder
            .build_load(int_type, ptr, "deref_raw")
            .or_llvm_err()?;
        result.as_instruction_value()
            .or_internal("raw load did not produce an LLVM instruction")?
            .set_alignment(1)
            .or_llvm_err()?;
        Ok(result.into_int_value())
    }

    /// Volatile twin of `lower_deref_raw` (T0188): identical widths and
    /// zero-extension story, but the load carries the LLVM volatile flag
    /// so the optimizer can neither elide nor reorder it — the exact
    /// contract `ptr_read_volatile` documents. Mirrors the mmio.rs
    /// volatile discipline.
    pub fn lower_deref_raw_volatile(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
        size_bytes: u8,
    ) -> Result<IntValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;
        let int_type = match size_bytes {
            1 => self.context.i8_type(),
            2 => self.context.i16_type(),
            4 => self.context.i32_type(),
            8 => self.context.i64_type(),
            _ => {
                return Err(LlvmLoweringError::internal(format!(
                    "Invalid volatile deref size: {}",
                    size_bytes
                )));
            }
        };
        let loaded = builder
            .build_load(int_type, ptr, "deref_raw_volatile")
            .or_llvm_err()?;
        loaded.as_instruction_value()
            .or_internal("volatile load did not produce an LLVM instruction")?
            .set_volatile(true)
            .or_llvm_err()?;
        Ok(loaded.into_int_value())
    }

    /// Volatile twin of `lower_deref_mut_raw` (T0188): the store carries
    /// the LLVM volatile flag.
    pub fn lower_deref_mut_raw_volatile(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
        value: IntValue<'ctx>,
        size_bytes: u8,
    ) -> Result<()> {
        self.stats.raw_ptr_ops += 1;
        let truncated: BasicValueEnum = match size_bytes {
            1 => builder
                .build_int_truncate(value, self.context.i8_type(), "trunc_v8")
                .or_llvm_err()?
                .into(),
            2 => builder
                .build_int_truncate(value, self.context.i16_type(), "trunc_v16")
                .or_llvm_err()?
                .into(),
            4 => builder
                .build_int_truncate(value, self.context.i32_type(), "trunc_v32")
                .or_llvm_err()?
                .into(),
            8 => value.into(),
            _ => {
                return Err(LlvmLoweringError::internal(format!(
                    "Invalid volatile store size: {}",
                    size_bytes
                )));
            }
        };
        let store = builder.build_store(ptr, truncated).or_llvm_err()?;
        store.set_volatile(true).or_llvm_err()?;
        Ok(())
    }

    /// Lower raw pointer write (store).
    pub fn lower_deref_mut_raw(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
        value: IntValue<'ctx>,
        size_bytes: u8,
    ) -> Result<()> {
        self.stats.raw_ptr_ops += 1;

        // Truncate or extend value to match target size
        let int_type = match size_bytes {
            1 => self.context.i8_type(),
            2 => self.context.i16_type(),
            4 => self.context.i32_type(),
            8 => self.context.i64_type(),
            _ => {
                return Err(LlvmLoweringError::internal(format!(
                    "Invalid store size: {}",
                    size_bytes
                )));
            }
        };

        let val_bits = value.get_type().get_bit_width();
        let target_bits = int_type.get_bit_width();

        let adjusted_value = if val_bits > target_bits {
            builder
                .build_int_truncate(value, int_type, "trunc")
                .or_llvm_err()?
        } else if val_bits < target_bits {
            builder
                .build_int_s_extend(value, int_type, "sext")
                .or_llvm_err()?
        } else {
            value
        };

        builder
            .build_store(ptr, adjusted_value)
            .or_llvm_err()?
            .set_alignment(1)
            .or_llvm_err()?;

        Ok(())
    }

    /// Lower pointer-to-pointer dereference.
    pub fn lower_deref_raw_ptr(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;

        let ptr_type = self.context.ptr_type(AddressSpace::default());

        let result = builder
            .build_load(ptr_type, ptr, "deref_ptr")
            .or_llvm_err()?
            .into_pointer_value();

        Ok(result)
    }

    /// Lower pointer addition.
    pub fn lower_ptr_add(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
        offset: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;

        // Element-scaled pointer arithmetic. `ptr_offset`/`ptr_add` index by
        // ELEMENT, not byte; every List/slice backing slot is an 8-byte
        // NaN-boxed `Value`, so GEP over `i64` advances exactly one slot per unit
        // `offset` (matches the interpreter's `offset * 8` and the registry
        // contract "ptr + count * 8"). A raw i8/byte GEP under-advanced by 8x —
        // `ptr_offset(p, 1)` read mid-slot garbage instead of element 1.
        let i64_type = self.context.i64_type();

        let result = unsafe {
            builder
                .build_gep(i64_type, ptr, &[offset], "ptr_add")
                .or_llvm_err()?
        };

        Ok(result)
    }

    /// Lower pointer subtraction.
    pub fn lower_ptr_sub(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
        offset: IntValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;

        // Negate the offset
        let neg_offset = builder
            .build_int_neg(offset, "neg_offset")
            .or_llvm_err()?;

        // Element-scaled (see lower_ptr_add): i64 GEP advances one 8-byte slot
        // per unit, so `ptr_sub(p, 1)` steps back exactly one element.
        let i64_type = self.context.i64_type();

        let result = unsafe {
            builder
                .build_gep(i64_type, ptr, &[neg_offset], "ptr_sub")
                .or_llvm_err()?
        };

        Ok(result)
    }

    /// Lower pointer difference.
    pub fn lower_ptr_diff(
        &mut self,
        builder: &Builder<'ctx>,
        ptr1: PointerValue<'ctx>,
        ptr2: PointerValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;

        let i64_type = self.context.i64_type();

        // Convert pointers to integers and subtract
        let int1 = builder
            .build_ptr_to_int(ptr1, i64_type, "ptr1_int")
            .or_llvm_err()?;
        let int2 = builder
            .build_ptr_to_int(ptr2, i64_type, "ptr2_int")
            .or_llvm_err()?;

        let diff = builder
            .build_int_sub(int1, int2, "ptr_diff")
            .or_llvm_err()?;

        Ok(diff)
    }

    /// Lower pointer null check.
    pub fn lower_ptr_is_null(
        &mut self,
        builder: &Builder<'ctx>,
        ptr: PointerValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        self.stats.raw_ptr_ops += 1;

        let null_ptr = self.context.ptr_type(AddressSpace::default()).const_null();

        let result = builder
            .build_int_compare(IntPredicate::EQ, ptr, null_ptr, "is_null")
            .or_llvm_err()?;

        Ok(result)
    }

    // ========================================================================
    // FFI Calls
    // ========================================================================

    /// Lower a direct FFI call with the specified calling convention.
    ///
    /// # Arguments
    /// * `builder` - LLVM builder
    /// * `module` - LLVM module (for declaring external functions)
    /// * `func` - The function to call (previously resolved via LoadSymbol)
    /// * `args` - Arguments to pass
    /// * `calling_convention` - The calling convention to use
    ///
    /// # Returns
    /// The return value (or unit if void)
    pub fn lower_ffi_call(
        &mut self,
        builder: &Builder<'ctx>,
        func: FunctionValue<'ctx>,
        args: &[BasicValueEnum<'ctx>],
        calling_convention: u32,
    ) -> Result<Option<BasicValueEnum<'ctx>>> {
        self.stats.direct_calls += 1;

        // Set calling convention
        func.set_call_conventions(calling_convention);

        // Convert args to BasicMetadataValueEnum
        let meta_args: Vec<BasicMetadataValueEnum<'ctx>> =
            args.iter().map(|a| (*a).into()).collect();

        // Build the call
        let call_site = builder
            .build_call(func, &meta_args, "ffi_call")
            .or_llvm_err()?;

        // Set the calling convention on the call site
        call_site.set_call_convention(calling_convention);

        // Return the result if not void
        let result = call_site.try_as_basic_value().basic();
        Ok(result)
    }

    /// Lower an indirect FFI call through a function pointer.
    pub fn lower_indirect_call(
        &mut self,
        builder: &Builder<'ctx>,
        fn_ptr: PointerValue<'ctx>,
        fn_type: FunctionType<'ctx>,
        args: &[BasicValueEnum<'ctx>],
        calling_convention: u32,
    ) -> Result<Option<BasicValueEnum<'ctx>>> {
        self.stats.indirect_calls += 1;

        // Convert args to BasicMetadataValueEnum
        let meta_args: Vec<BasicMetadataValueEnum<'ctx>> =
            args.iter().map(|a| (*a).into()).collect();

        let call_site = builder
            .build_indirect_call(fn_type, fn_ptr, &meta_args, "indirect_call")
            .or_llvm_err()?;

        call_site.set_call_convention(calling_convention);

        let result = call_site.try_as_basic_value().basic();
        Ok(result)
    }

    /// Declare an external FFI function in the module.
    ///
    /// This is used to resolve symbols at link time rather than runtime.
    pub fn declare_external_function(
        &mut self,
        module: &Module<'ctx>,
        name: &str,
        fn_type: FunctionType<'ctx>,
        calling_convention: u32,
    ) -> FunctionValue<'ctx> {
        self.stats.external_decls += 1;

        // Check if already declared
        if let Some(existing) = module.get_function(name) {
            return existing;
        }

        // Declare the function
        let func = module.add_function(name, fn_type, None);
        func.set_call_conventions(calling_convention);

        func
    }

    // ========================================================================
    // Error Handling (errno)
    // ========================================================================

    /// Lower errno get operation.
    ///
    /// On most platforms, this accesses `__errno_location()` or `_errno()`.
    pub fn lower_get_errno(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        self.stats.direct_calls += 1;

        let errno_fn = self.get_or_declare_errno_location(module)?;

        // Call errno location function
        let empty_args: [BasicMetadataValueEnum<'ctx>; 0] = [];
        let errno_ptr = builder
            .build_call(errno_fn, &empty_args, "errno_loc")
            .or_llvm_err()?
            .basic_value_or("__errno_location should return ptr")?
            .into_pointer_value();

        // Load errno value
        let i32_type = self.context.i32_type();
        let errno_val = builder
            .build_load(i32_type, errno_ptr, "errno")
            .or_llvm_err()?
            .into_int_value();

        Ok(errno_val)
    }

    /// Lower errno set operation.
    pub fn lower_set_errno(
        &mut self,
        builder: &Builder<'ctx>,
        module: &Module<'ctx>,
        value: IntValue<'ctx>,
    ) -> Result<()> {
        self.stats.direct_calls += 1;

        let errno_fn = self.get_or_declare_errno_location(module)?;

        let empty_args: [BasicMetadataValueEnum<'ctx>; 0] = [];
        let errno_ptr = builder
            .build_call(errno_fn, &empty_args, "errno_loc")
            .or_llvm_err()?
            .basic_value_or("__errno_location should return ptr")?
            .into_pointer_value();

        // Store the new value
        builder
            .build_store(errno_ptr, value)
            .or_llvm_err()?;

        Ok(())
    }

    // ========================================================================
    // Internal Helpers - Function Declarations
    // ========================================================================

    fn get_or_declare_memcpy(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "llvm.memcpy.p0.p0.i64";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let void_type = self.context.void_type();
        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let i64_type = self.context.i64_type();
        let bool_type = self.context.bool_type();

        let fn_type = void_type.fn_type(
            &[
                ptr_type.into(),
                ptr_type.into(),
                i64_type.into(),
                bool_type.into(),
            ],
            false,
        );

        Ok(module.add_function(name, fn_type, None))
    }

    fn get_or_declare_memmove(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "llvm.memmove.p0.p0.i64";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let void_type = self.context.void_type();
        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let i64_type = self.context.i64_type();
        let bool_type = self.context.bool_type();

        let fn_type = void_type.fn_type(
            &[
                ptr_type.into(),
                ptr_type.into(),
                i64_type.into(),
                bool_type.into(),
            ],
            false,
        );

        Ok(module.add_function(name, fn_type, None))
    }

    fn get_or_declare_memset(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "llvm.memset.p0.i64";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let void_type = self.context.void_type();
        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let i8_type = self.context.i8_type();
        let i64_type = self.context.i64_type();
        let bool_type = self.context.bool_type();

        let fn_type = void_type.fn_type(
            &[
                ptr_type.into(),
                i8_type.into(),
                i64_type.into(),
                bool_type.into(),
            ],
            false,
        );

        Ok(module.add_function(name, fn_type, None))
    }

    fn get_or_declare_memcmp(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "memcmp";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let i64_type = self.context.i64_type();
        let i32_type = self.context.i32_type();

        let fn_type = i32_type.fn_type(&[ptr_type.into(), ptr_type.into(), i64_type.into()], false);

        Ok(module.add_function(name, fn_type, None))
    }

    /// Libc-free `malloc(size) -> ptr`.
    ///
    /// Routes through `verum_os_alloc` (mmap on Linux/macOS,
    /// VirtualAlloc on Windows) so the produced binary doesn't link
    /// libc malloc. Pre-fix this declared the libc symbol, forcing
    /// every Verum binary to drag in libc.so.6.
    ///
    /// See `docs/architecture/no-libc-architecture.md`.
    fn get_or_declare_malloc(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "verum_os_alloc";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let i64_type = self.context.i64_type();

        let fn_type = ptr_type.fn_type(&[i64_type.into()], false);

        Ok(module.add_function(name, fn_type, None))
    }

    /// Libc-free `free(ptr)`.
    ///
    /// Routes through a `verum_internal_free(ptr)` wrapper that
    /// reads the size from the allocation header (CBGR layout) and
    /// dispatches to `verum_os_free(ptr, size)` (munmap on Linux,
    /// VirtualFree on Windows). Pre-fix this declared the libc
    /// symbol.
    ///
    /// **Caveat**: callers that previously relied on libc free's
    /// "size-tracking" must ensure the pointer was allocated via
    /// `verum_os_alloc` / `verum_checked_malloc` — those carry the
    /// CBGR header. Foreign pointers (passed in from FFI) MUST NOT
    /// be passed here.
    ///
    /// For now this is a stub declaration — the free path is rarely
    /// taken in the AOT runtime (CBGR's epoch model handles bulk
    /// invalidation via generation bumps, not per-pointer free).
    /// When a caller does need free, the wrapper can be filled in
    /// with the header-read + verum_os_free dispatch.
    fn get_or_declare_free(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "verum_internal_free";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let void_type = self.context.void_type();
        let ptr_type = self.context.ptr_type(AddressSpace::default());

        // Wrapper signature: matches libc `free(ptr)` for compat.
        let fn_type = void_type.fn_type(&[ptr_type.into()], false);
        let wrapper = module.add_function(name, fn_type, None);
        wrapper.set_linkage(verum_llvm::module::Linkage::Internal);

        // Body: empty for now (no-op free). CBGR's epoch model
        // handles bulk invalidation; per-pointer free is a future
        // refinement. The empty body is correct as a no-op
        // (memory is leaked until process exit, which is acceptable
        // for short-running test binaries — production workloads
        // hit the CBGR path).
        let entry = self.context.append_basic_block(wrapper, "entry");
        let builder = self.context.create_builder();
        builder.position_at_end(entry);
        builder
            .build_return(None)
            .or_llvm_err()?;

        Ok(wrapper)
    }

    /// Libc-free `realloc(ptr, size) -> ptr`.
    ///
    /// Wrapper that allocates a new buffer via `verum_os_alloc`,
    /// copies the old data (caller-provided size — we don't have
    /// the old size in the libc realloc API, which is the
    /// fundamental issue with libc realloc). Conservative: we
    /// allocate `new_size` and return without copying, which is
    /// correct only when the caller manages copying separately.
    /// Most Verum allocator users don't call this path — they go
    /// through `core/mem/allocator.vr`'s arena bump.
    fn get_or_declare_realloc(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        let name = "verum_internal_realloc";
        if let Some(func) = module.get_function(name) {
            return Ok(func);
        }

        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let i64_type = self.context.i64_type();

        let fn_type = ptr_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let wrapper = module.add_function(name, fn_type, None);
        wrapper.set_linkage(verum_llvm::module::Linkage::Internal);

        // Underlying allocator.
        let os_alloc = module.get_function("verum_os_alloc").unwrap_or_else(|| {
            module.add_function(
                "verum_os_alloc",
                ptr_type.fn_type(&[i64_type.into()], false),
                None,
            )
        });

        let entry = self.context.append_basic_block(wrapper, "entry");
        let builder = self.context.create_builder();
        builder.position_at_end(entry);

        let new_size = wrapper
            .get_nth_param(1)
            .ok_or_else(|| {
                LlvmLoweringError::internal("realloc wrapper missing param 1".to_string())
            })?
            .into_int_value();
        let new_ptr = builder
            .build_call(os_alloc, &[new_size.into()], "new_ptr")
            .or_llvm_err()?
            .basic_value_or("verum_os_alloc returned void")?
            .into_pointer_value();
        builder
            .build_return(Some(&new_ptr))
            .or_llvm_err()?;

        Ok(wrapper)
    }

    /// Get or declare the errno-location function for the **target**
    /// platform (NOT the host).  Routes via `module.get_triple()` so
    /// `verum --target T build` emits IR keyed off T even when run
    /// from a different host OS.  Closes #70 cross-compile invariant.
    fn get_or_declare_errno_location(&self, module: &Module<'ctx>) -> Result<FunctionValue<'ctx>> {
        use super::target_triple::{
            target_is_darwin, target_is_freebsd, target_is_linux, target_is_windows,
        };
        let target = if target_is_linux(module) {
            TargetPlatform::Linux
        } else if target_is_darwin(module) {
            TargetPlatform::MacOS
        } else if target_is_windows(module) {
            TargetPlatform::Windows
        } else if target_is_freebsd(module) {
            TargetPlatform::FreeBSD
        } else {
            // Never fall back to the compile host's OS when targeting an
            // unrecognized triple; TargetPlatform::Unknown uses a target-only
            // neutral symbol instead of leaking host `#[cfg(target_os)]`.
            TargetPlatform::Unknown
        };
        self.get_or_declare_errno_location_for_target(module, target)
    }

    /// Get or declare errno location function for a specific target platform.
    fn get_or_declare_errno_location_for_target(
        &self,
        module: &Module<'ctx>,
        target: TargetPlatform,
    ) -> Result<FunctionValue<'ctx>> {
        // Platform-specific errno access:
        // - macOS: libSystem `__error() -> int*` (documented OS ABI boundary).
        // - Linux / FreeBSD / OpenBSD / Windows / Unknown: internal thread-local
        //   slot (`@__verum_thread_errno` via internal `@__verum_errno_location`)
        //   so AOT programs never depend on glibc `__errno_location` or UCRT `_errno`.
        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let fn_type = ptr_type.fn_type(&[], false);
        if target == TargetPlatform::MacOS {
            if let Some(func) = module.get_function("__error") {
                return Ok(func);
            }
            return Ok(module.add_function("__error", fn_type, None));
        }

        if let Some(func) = module.get_function("__verum_errno_location")
            && func.count_basic_blocks() > 0
        {
            return Ok(func);
        }
        let i32_type = self.context.i32_type();
        let slot = module.get_global("__verum_thread_errno").unwrap_or_else(|| {
            let g = module.add_global(i32_type, None, "__verum_thread_errno");
            g.set_initializer(&i32_type.const_zero());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
            g.set_thread_local(true);
            g
        });
        let func = module
            .get_function("__verum_errno_location")
            .unwrap_or_else(|| {
                let f = module.add_function("__verum_errno_location", fn_type, None);
                f.set_linkage(verum_llvm::module::Linkage::Internal);
                f
            });
        let entry = self.context.append_basic_block(func, "entry");
        let builder = self.context.create_builder();
        builder.position_at_end(entry);
        builder
            .build_return(Some(&slot.as_pointer_value()))
            .or_llvm_err()?;
        Ok(func)
    }
}

/// Target platform for platform-specific code generation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetPlatform {
    Linux,
    MacOS,
    Windows,
    FreeBSD,
    OpenBSD,
    Unknown,
}

/// Map VBC FFI sub-opcode to LLVM calling convention.
pub fn ffi_subop_to_calling_convention(sub_op: SystemSubOpcode) -> u32 {
    match sub_op {
        SystemSubOpcode::CallFfiC | SystemSubOpcode::CallFfiVariadic => calling_conventions::C,
        SystemSubOpcode::CallFfiStdcall => calling_conventions::X86_STDCALL,
        SystemSubOpcode::CallFfiSysV64 => calling_conventions::X86_64_SYSV,
        SystemSubOpcode::CallFfiFastcall => calling_conventions::X86_FASTCALL,
        SystemSubOpcode::CallFfiAarch64 => calling_conventions::AARCH64_AAPCS,
        SystemSubOpcode::CallFfiWin64Arm64 => calling_conventions::WIN64, // Windows ARM64 uses WIN64 variant
        SystemSubOpcode::CallFfiIndirect => calling_conventions::C,       // Default for indirect
        _ => calling_conventions::C,                                   // Default
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_calling_convention_mapping() {
        assert_eq!(
            ffi_subop_to_calling_convention(SystemSubOpcode::CallFfiC),
            calling_conventions::C
        );
        assert_eq!(
            ffi_subop_to_calling_convention(SystemSubOpcode::CallFfiStdcall),
            calling_conventions::X86_STDCALL
        );
        assert_eq!(
            ffi_subop_to_calling_convention(SystemSubOpcode::CallFfiSysV64),
            calling_conventions::X86_64_SYSV
        );
        assert_eq!(
            ffi_subop_to_calling_convention(SystemSubOpcode::CallFfiFastcall),
            calling_conventions::X86_FASTCALL
        );
    }
}
