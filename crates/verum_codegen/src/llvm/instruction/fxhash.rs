//! Lower the ordered byte fold directly over the borrowed slice storage.
//! The carrier supplies a live descriptor and backing allocation. Guard
//! arithmetic and dispatch on the physical width once, outside the loop.
use super::super::slice_cell::{CELL_ELEM_OFF, CELL_LEN_OFF};
use super::*;
use verum_common::layout::{MAX_ALLOCATION_SIZE, VALUE_SLOT_SIZE};

pub(super) fn lower<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let registers: [Reg; 3] = exact_operand_registers(operands)?;
    if registers.iter().any(|reg| reg.0 > Reg::MAX)
        || registers
            .into_iter()
            .map(verum_vbc::encoding::reg_size)
            .sum::<usize>()
            != operands.len()
    {
        return Err(LlvmLoweringError::unsupported(
            "invalid fxhash_bytes register encoding",
        ));
    }
    if let Some(count) = ctx.body_register_count
        && let Some(invalid) = registers.iter().find(|r| r.0 >= count)
    {
        return Err(LlvmLoweringError::InvalidRegister(invalid.0));
    }
    let [dst, seed, bytes] = registers;
    let seed = ctx.get_register(seed.0)?;
    let bytes = ctx.get_register(bytes.0)?;
    if !seed.is_int_value() || !(bytes.is_int_value() || bytes.is_pointer_value()) {
        return Err(LlvmLoweringError::unsupported(
            "fxhash_bytes requires an integer and a byte view",
        ));
    }
    let seed = as_i64(ctx, seed, "fx_seed")?;
    let view = as_ptr(ctx, bytes, "fx_view")?;
    let word = ctx.types().i64_type();
    let constant = |n| word.const_int(n, false);
    let llvm = ctx.llvm_context();
    let function = ctx.function();
    let block = |name| llvm.append_basic_block(function, name);
    let inspect = block("fx_inspect");
    let denied = block("fx_denied");
    let done = block("fx_done");
    let classify = block("fx_classify");
    let object = block("fx_object");
    let zero_tag = block("fx_zero_tag");
    let null_cell = block("fx_null_cell");
    let present = ctx
        .builder()
        .build_is_not_null(view, "fx_present")
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(present, inspect, denied)
        .or_llvm_err()?;
    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;
    ctx.builder().position_at_end(inspect);
    // Raw slices can carry {null, 0, stride}. A null first word alone
    // would send a 24-byte cell to the legacy List arm, reading fields
    // beyond the descriptor. The old unstamped List has a zero header
    // including its third word. Only a null *data* pointer is optional.
    let (cell, first) = emit_slice_cell_probe(ctx, view, "fx_header")?;
    let b = ctx.builder();
    b.build_conditional_branch(cell, classify, object)
        .or_llvm_err()?;
    // Unknown small stamps must not fall through to the larger List layout.
    b.position_at_end(object);
    b.build_switch(
        first,
        denied,
        &[
            (constant(0), zero_tag),
            (constant(TypeId::LIST.0.into()), classify),
            (constant(TypeId::BYTE_LIST.0.into()), classify),
            (constant(TypeId::TUPLE.0.into()), classify),
            (constant(TypeId::BYTE_SLICE.0.into()), classify),
        ],
    )
    .or_llvm_err()?;
    b.position_at_end(zero_tag);
    let field = |offset| -> Result<_> {
        // SAFETY: offsets 8 and 16 are within both the slice cell and
        // the legacy object header, after the null descriptor guard.
        let ptr = unsafe {
            b.build_in_bounds_gep(llvm.i8_type(), view, &[constant(offset)], "fx_field")
                .or_llvm_err()?
        };
        Ok(b.build_load(word, ptr, "fx_field_value")
            .or_llvm_err()?
            .into_int_value())
    };
    b.build_switch(
        field(CELL_ELEM_OFF)?,
        denied,
        &[
            (constant(0), classify),
            (constant(1), null_cell),
            (constant(VALUE_SLOT_SIZE), null_cell),
        ],
    )
    .or_llvm_err()?;
    b.position_at_end(null_cell);
    let zero_len = b
        .build_int_compare(
            IntPredicate::EQ,
            field(CELL_LEN_OFF)?,
            constant(0),
            "fx_zero_len",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(zero_len, done, denied)
        .or_llvm_err()?;
    b.position_at_end(classify);
    let (data, len, stride) = emit_container_view(ctx, view, "fx")?;
    let b = ctx.builder();
    let origin = b
        .get_insert_block()
        .or_internal("missing fxhash_bytes view block")?;
    let bounds = block("fx_bounds");
    let dispatch = block("fx_dispatch");
    let empty = b
        .build_int_compare(IntPredicate::EQ, len, constant(0), "fx_empty")
        .or_llvm_err()?;
    b.build_conditional_branch(empty, done, bounds)
        .or_llvm_err()?;

    b.position_at_end(bounds);
    // On each admitted stride this bound also excludes multiplication
    // overflow and negative lengths. The end address must not wrap.
    let max = MAX_ALLOCATION_SIZE as u64;
    let packed = b
        .build_int_compare(IntPredicate::EQ, stride, constant(1), "fx_packed")
        .or_llvm_err()?;
    let limit = b
        .build_select(
            packed,
            constant(max),
            constant(max / VALUE_SLOT_SIZE),
            "fx_limit",
        )
        .or_llvm_err()?
        .into_int_value();
    let bounded = b
        .build_int_compare(IntPredicate::ULE, len, limit, "fx_bounded")
        .or_llvm_err()?;
    let size = b.build_int_mul(len, stride, "fx_size").or_llvm_err()?;
    let end = b.build_int_add(data, size, "fx_end").or_llvm_err()?;
    let fits = b
        .build_int_compare(IntPredicate::UGT, end, data, "fx_fits")
        .or_llvm_err()?;
    let nonnull = b
        .build_int_compare(IntPredicate::NE, data, constant(0), "fx_nonnull")
        .or_llvm_err()?;
    let valid = b.build_and(fits, nonnull, "fx_range").or_llvm_err()?;
    let valid = b.build_and(valid, bounded, "fx_valid").or_llvm_err()?;
    b.build_conditional_branch(valid, dispatch, denied)
        .or_llvm_err()?;

    b.position_at_end(dispatch);
    let bytes = block("fx_bytes");
    let slots = block("fx_slots");
    b.build_switch(
        stride,
        denied,
        &[(constant(1), bytes), (constant(VALUE_SLOT_SIZE), slots)],
    )
    .or_llvm_err()?;
    b.position_at_end(done);
    let result = b.build_phi(word, "fx_result").or_llvm_err()?;
    result.add_incoming(&[(&seed, origin), (&seed, null_cell)]);

    for (body, width) in [(bytes, 1), (slots, VALUE_SLOT_SIZE)] {
        b.position_at_end(body);
        let cursor = b.build_phi(word, "fx_cursor").or_llvm_err()?;
        let hash = b.build_phi(word, "fx_hash").or_llvm_err()?;
        let address = cursor.as_basic_value().into_int_value();
        let state = hash.as_basic_value().into_int_value();
        let ptr = b
            .build_int_to_ptr(address, ctx.types().ptr_type(), "fx_ptr")
            .or_llvm_err()?;
        let byte = if width == 1 {
            let value = b.build_load(llvm.i8_type(), ptr, "fx_byte").or_llvm_err()?;
            b.build_int_z_extend(value.into_int_value(), word, "fx_unsigned")
                .or_llvm_err()?
        } else {
            // Mask a target-endian integer. Its low byte need not reside
            // at offset zero in a Value slot on the compilation target.
            let value = b.build_load(word, ptr, "fx_slot").or_llvm_err()?;
            value
                .as_instruction_value()
                .or_internal("missing fxhash_bytes load")?
                .set_alignment(1)
                .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
            b.build_and(value.into_int_value(), constant(255), "fx_low")
                .or_llvm_err()?
        };
        let rotated =
            build_ternary_intrinsic(ctx, "llvm.fshl.i64", state, state, constant(5), "fx_rot")?;
        let mixed = b.build_xor(rotated, byte, "fx_mixed").or_llvm_err()?;
        let next = b
            .build_int_mul(mixed, constant(0x517c_c1b7_2722_0a95), "fx_next")
            .or_llvm_err()?;
        let advance = b
            .build_int_add(address, constant(width), "fx_advance")
            .or_llvm_err()?;
        cursor.add_incoming(&[(&data, dispatch), (&advance, body)]);
        hash.add_incoming(&[(&seed, dispatch), (&next, body)]);
        result.add_incoming(&[(&next, body)]);
        let more = b
            .build_int_compare(IntPredicate::NE, advance, end, "fx_more")
            .or_llvm_err()?;
        b.build_conditional_branch(more, body, done).or_llvm_err()?;
    }
    b.position_at_end(done);
    ctx.set_register(dst.0, result.as_basic_value());
    Ok(())
}
