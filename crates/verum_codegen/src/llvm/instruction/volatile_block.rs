//! A typed volatile transfer observes one native access per scalar.
use super::*;
use verum_llvm::intrinsics::Intrinsic;
use verum_vbc::encoding::PackedArrayLayout;

#[derive(Clone, Copy)]
enum Input<'ctx> {
    Copy(PointerValue<'ctx>, IntValue<'ctx>),
    Fill(IntValue<'ctx>),
}

pub(super) fn lower<'ctx>(ctx: &FunctionContext<'_, 'ctx>, op: u8, operands: &[u8]) -> Result<()> {
    let vbc = ctx
        .vbc_module()
        .or_internal("volatile transfer requires VBC metadata")?;
    if vbc.header.version_minor < verum_vbc::format::VOLATILE_BLOCK_VERSION {
        return Err(LlvmLoweringError::unsupported(
            "volatile block transfer requires VBC minor 143 or newer",
        ));
    }
    let block = PackedArrayLayout::Access
        .decode(operands, &mut 0)
        .map_err(|error| LlvmLoweringError::unsupported(format!("invalid volatile operands: {error}")))?;
    let [first, second, n] = block.regs;
    let copy = op == MemSubOpcode::VolatileCopy.to_byte();
    let width = u64::from(block.format);
    let c = ctx.llvm_context();
    let b = ctx.builder();
    let word = c.i64_type();
    let k = |x| word.const_int(x, false);
    let bb = |s: &str| c.append_basic_block(ctx.function(), s);
    let check = bb("volatile_check");
    let reject = bb("volatile_reject");
    let body = bb("volatile_element");
    let done = bb("volatile_done");
    let count = as_i64(ctx, ctx.get_register(n.0)?, "volatile_count")?;
    let empty = b
        .build_int_compare(IntPredicate::EQ, count, k(0), "volatile_empty")
        .or_llvm_err()?;
    b.build_conditional_branch(empty, done, check).or_llvm_err()?;
    b.position_at_end(check);
    let pointer_bits = ctx
        .target_machine
        .or_internal("volatile transfer requires target layout")?
        .get_target_data()
        .get_pointer_byte_size(None)
        * 8;
    if !(1..=64).contains(&pointer_bits) {
        return Err(LlvmLoweringError::unsupported(
            "unsupported volatile address width",
        ));
    }
    let max = u64::MAX >> (64 - pointer_bits);
    let fits = b
        .build_int_compare(
            IntPredicate::ULE,
            count,
            k((max >> 1) / width),
            "volatile_count_fits",
        )
        .or_llvm_err()?;
    let bytes = b.build_int_mul(count, k(width), "volatile_bytes").or_llvm_err()?;
    let and = |x, y| b.build_and(x, y, "volatile_valid").or_llvm_err();
    let range = |reg: Reg| -> Result<_> {
        let p = as_ptr(ctx, ctx.get_register(reg.0)?, "volatile_base")?;
        let addr = b.build_ptr_to_int(p, word, "volatile_address").or_llvm_err()?;
        let present = b.build_is_not_null(p, "volatile_present").or_llvm_err()?;
        let low = b.build_and(addr, k(width - 1), "volatile_low").or_llvm_err()?;
        let aligned = b
            .build_int_compare(IntPredicate::EQ, low, k(0), "volatile_aligned")
            .or_llvm_err()?;
        let room = b.build_int_sub(k(max), addr, "volatile_room").or_llvm_err()?;
        let within = b
            .build_int_compare(IntPredicate::ULE, bytes, room, "volatile_no_wrap")
            .or_llvm_err()?;
        // Ask LLVM for a known remaining allocation size. Unknown external
        // storage returns UINT64_MAX and remains the unsafe caller's contract.
        let measure = Intrinsic::find("llvm.objectsize")
            .and_then(|op| op.get_declaration(ctx.get_module(), &[word.into(), p.get_type().into()]))
            .or_internal("missing LLVM object size intrinsic")?;
        let no = c.bool_type().const_zero();
        let size = b
            .build_call(
                measure,
                &[
                    p.into(),
                    no.into(),
                    no.into(),
                    c.bool_type().const_int(1, false).into(),
                ],
                "volatile_extent",
            )
            .or_llvm_err()?
            .basic_value_or("volatile extent")?
            .into_int_value();
        let bounded = b
            .build_int_compare(IntPredicate::ULE, bytes, size, "volatile_in_bounds")
            .or_llvm_err()?;
        Ok((p, addr, and(and(present, aligned)?, and(within, bounded)?)?))
    };
    let (dst, to, destination_ok) = range(if copy { second } else { first })?;
    let mut valid = and(fits, destination_ok)?;
    let transfer = if copy {
        let (src, from, source_ok) = range(first)?;
        valid = and(valid, source_ok)?;
        let above = b
            .build_int_compare(IntPredicate::UGT, to, from, "volatile_above")
            .or_llvm_err()?;
        let delta = b.build_int_sub(to, from, "volatile_distance").or_llvm_err()?;
        let overlaps = b
            .build_int_compare(IntPredicate::ULT, delta, bytes, "volatile_overlap")
            .or_llvm_err()?;
        Input::Copy(src, and(above, overlaps)?)
    } else {
        Input::Fill(as_i64(ctx, ctx.get_register(second.0)?, "volatile_fill_bits")?)
    };
    b.build_conditional_branch(valid, body, reject).or_llvm_err()?;
    b.position_at_end(reject);
    control_hint::trap(ctx, false)?;
    b.position_at_end(body);
    let phi = b.build_phi(word, "volatile_offset").or_llvm_err()?;
    phi.add_incoming(&[(&k(0), check)]);
    let pos = phi.as_basic_value().into_int_value();
    let next = b.build_int_add(pos, k(width), "volatile_next").or_llvm_err()?;
    let offset = if let Input::Copy(_, reverse) = transfer {
        let back = b.build_int_sub(bytes, next, "volatile_backward").or_llvm_err()?;
        b.build_select(reverse, back, pos, "volatile_index")
            .or_llvm_err()?
            .into_int_value()
    } else {
        pos
    };
    let at = |base| {
        // SAFETY: the loop selects a scalar byte offset in the checked range.
        unsafe {
            b.build_gep(c.i8_type(), base, &[offset], "volatile_element_ptr")
                .or_llvm_err()
        }
    };
    let mut ffi = FfiLowering::new(c);
    let value = match transfer {
        Input::Copy(src, _) => {
            let bits = ffi.lower_deref_raw_volatile(b, at(src)?, block.format)?;
            as_i64(ctx, bits.into(), "volatile_copy_bits")?
        }
        Input::Fill(bits) => bits,
    };
    ffi.lower_deref_mut_raw_volatile(b, at(dst)?, value, block.format)?;
    phi.add_incoming(&[(&next, body)]);
    let more = b
        .build_int_compare(IntPredicate::ULT, next, bytes, "volatile_more")
        .or_llvm_err()?;
    b.build_conditional_branch(more, body, done).or_llvm_err()?;
    b.position_at_end(done);
    Ok(())
}
