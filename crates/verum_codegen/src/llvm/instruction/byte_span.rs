//! Lower registered byte operations without a runtime call. The raw address
//! API requires live storage from the caller. Check the arithmetic before
//! passing a length or an aliasing promise to LLVM.
use super::*;

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    op: SystemSubOpcode,
    operands: &[u8],
) -> Result<()> {
    use SystemSubOpcode::{CMemcpy, CMemmove, CMemset};
    let [out, arg, len] = exact_operand_registers(operands)?;
    let dst = as_ptr(ctx, ctx.get_register(out.0)?, "span.dst")?;
    let operand = ctx.get_register(arg.0)?;
    let size = as_i64(ctx, ctx.get_register(len.0)?, "span.size")?;
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let max = word.const_int(verum_common::layout::MAX_ALLOCATION_SIZE as u64, false);
    let empty = b
        .build_int_compare(IntPredicate::EQ, size, word.const_zero(), "span.empty")
        .or_llvm_err()?;
    // One unsigned comparison excludes negative lengths as well.
    let bounded = b
        .build_int_compare(IntPredicate::ULE, size, max, "span.bounded")
        .or_llvm_err()?;
    let range = |ptr| -> Result<_> {
        let address = b
            .build_ptr_to_int(ptr, word, "span.address")
            .or_llvm_err()?;
        let end = b.build_int_add(address, size, "span.end").or_llvm_err()?;
        let fits = b
            .build_int_compare(IntPredicate::UGE, end, address, "span.fits")
            .or_llvm_err()?;
        let nonnull = b
            .build_int_compare(IntPredicate::NE, address, word.const_zero(), "span.nonnull")
            .or_llvm_err()?;
        Ok((
            address,
            end,
            b.build_and(fits, nonnull, "span.live_address")
                .or_llvm_err()?,
        ))
    };
    let (start, end, writable) = range(dst)?;
    let mut valid = b.build_and(bounded, writable, "span.valid").or_llvm_err()?;
    let source = match op {
        CMemcpy | CMemmove => {
            let src = as_ptr(ctx, operand, "span.src")?;
            let (other, limit, readable) = range(src)?;
            valid = b.build_and(valid, readable, "span.pair").or_llvm_err()?;
            if op == CMemcpy {
                let left = b
                    .build_int_compare(IntPredicate::ULE, end, other, "span.left")
                    .or_llvm_err()?;
                let right = b
                    .build_int_compare(IntPredicate::ULE, limit, start, "span.right")
                    .or_llvm_err()?;
                let disjoint = b.build_or(left, right, "span.disjoint").or_llvm_err()?;
                valid = b
                    .build_and(valid, disjoint, "span.copyable")
                    .or_llvm_err()?;
            }
            Some(src)
        }
        CMemset => None,
        _ => return Err(LlvmLoweringError::internal("invalid byte operation")),
    };
    let accepted = b.build_or(empty, valid, "span.accepted").or_llvm_err()?;
    let run = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "span.run");
    let denied = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "span.denied");
    b.build_conditional_branch(accepted, run, denied)
        .or_llvm_err()?;
    b.position_at_end(denied);
    control_hint::trap(ctx, false)?;
    b.position_at_end(run);
    let mut ffi = FfiLowering::new(ctx.llvm_context());
    match source {
        Some(src) if op == CMemcpy => ffi.lower_memcpy(b, ctx.get_module(), dst, src, size),
        Some(src) => ffi.lower_memmove(b, ctx.get_module(), dst, src, size),
        None => ffi.lower_memset(
            b,
            ctx.get_module(),
            dst,
            as_i64(ctx, operand, "span.byte")?,
            size,
        ),
    }
}
