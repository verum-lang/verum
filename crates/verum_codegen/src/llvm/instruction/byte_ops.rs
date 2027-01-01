//! Native Tier-1 LLVM IR lowering for checked byte-range search
//! (`MemSubOpcode::BytesFindByte`, 0x38), checked unsigned lexicographic byte
//! comparison (`MemSubOpcode::BytesCmp`, 0x39), and libc-free `CMemcmp`
//! (`SystemSubOpcode::CMemcmp`, 0x46) (T6609).
//!
//! No-libc invariant: NEVER emit calls to external `@memchr`, `@memcmp`, or
//! `@bcmp`. All scan/compare loops live inside module-internal (`Linkage::Internal`)
//! helpers annotated with `"no-builtins"` so LLVM's `LoopIdiomRecognize` cannot
//! synthesize libc calls while `LoopVectorize` can still vectorize the packed
//! byte loops into NEON / SSE2 / AVX2 instructions for the target triple.

use super::super::slice_cell::{CELL_ELEM_OFF, CELL_LEN_OFF};
use super::*;
use verum_common::layout::{MAX_ALLOCATION_SIZE, VALUE_SLOT_SIZE};
use verum_llvm::attributes::AttributeLoc;
use verum_llvm::module::Linkage;

fn decode_canonical_regs<const N: usize>(
    ctx: &FunctionContext<'_, '_>,
    operands: &[u8],
    op: &str,
) -> Result<[Reg; N]> {
    let registers: [Reg; N] = exact_operand_registers(operands)?;
    if registers.iter().any(|reg| reg.0 > Reg::MAX)
        || registers
            .into_iter()
            .map(verum_vbc::encoding::reg_size)
            .sum::<usize>()
            != operands.len()
    {
        return Err(LlvmLoweringError::unsupported(format!(
            "invalid {op} register encoding"
        )));
    }
    if let Some(count) = ctx.body_register_count
        && let Some(invalid) = registers.iter().find(|r| r.0 >= count)
    {
        return Err(LlvmLoweringError::InvalidRegister(invalid.0));
    }
    Ok(registers)
}

/// Emit or fetch the internal `"no-builtins"` byte-search helper:
/// `i64 @__verum_internal_bytes_find_byte(ptr %data, i64 %len, i64 %stride, i8 %needle)`
/// Returns relative index in `0..len`, or `-1` if absent.
fn get_or_define_find_byte_helper<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
) -> Result<FunctionValue<'ctx>> {
    const NAME: &str = "__verum_internal_bytes_find_byte";
    let module = ctx.get_module();
    if let Some(existing) = module.get_function(NAME) {
        return Ok(existing);
    }
    let llvm = ctx.llvm_context();
    let ptr_ty = ctx.types().ptr_type();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = llvm.i8_type();
    let fn_ty = i64_ty.fn_type(
        &[ptr_ty.into(), i64_ty.into(), i64_ty.into(), i8_ty.into()],
        false,
    );
    let func = module.add_function(NAME, fn_ty, Some(Linkage::Internal));
    // Prevent LLVM LoopIdiomRecognize from synthesizing an external `@memchr` call
    // while still permitting target SIMD vectorization.
    let no_builtins = llvm.create_string_attribute("no-builtins", "");
    func.add_attribute(AttributeLoc::Function, no_builtins);

    let b = llvm.create_builder();
    let entry = llvm.append_basic_block(func, "entry");
    let packed_hdr = llvm.append_basic_block(func, "packed_hdr");
    let packed_body = llvm.append_basic_block(func, "packed_body");
    let packed_next = llvm.append_basic_block(func, "packed_next");
    let slot_hdr = llvm.append_basic_block(func, "slot_hdr");
    let slot_body = llvm.append_basic_block(func, "slot_body");
    let slot_next = llvm.append_basic_block(func, "slot_next");
    let found_bb = llvm.append_basic_block(func, "found");
    let not_found_bb = llvm.append_basic_block(func, "not_found");

    let data = func.get_nth_param(0).or_internal("missing data")?.into_pointer_value();
    let len = func.get_nth_param(1).or_internal("missing len")?.into_int_value();
    let stride = func.get_nth_param(2).or_internal("missing stride")?.into_int_value();
    let needle = func.get_nth_param(3).or_internal("missing needle")?.into_int_value();
    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);
    let neg1 = i64_ty.const_int((-1i64) as u64, true);

    b.position_at_end(entry);
    let is_packed = b
        .build_int_compare(IntPredicate::EQ, stride, one, "is_packed")
        .or_llvm_err()?;
    b.build_conditional_branch(is_packed, packed_hdr, slot_hdr)
        .or_llvm_err()?;

    // Packed u8 loop (stride == 1)
    b.position_at_end(packed_hdr);
    let p_idx = b.build_phi(i64_ty, "p_idx").or_llvm_err()?;
    let p_i = p_idx.as_basic_value().into_int_value();
    let p_more = b
        .build_int_compare(IntPredicate::ULT, p_i, len, "p_more")
        .or_llvm_err()?;
    b.build_conditional_branch(p_more, packed_body, not_found_bb)
        .or_llvm_err()?;

    b.position_at_end(packed_body);
    // SAFETY: caller verified `data[0..len]` is in bounds for stride == 1.
    let p_ptr = unsafe {
        b.build_in_bounds_gep(i8_ty, data, &[p_i], "p_ptr")
            .or_llvm_err()?
    };
    let p_byte = b
        .build_load(i8_ty, p_ptr, "p_byte")
        .or_llvm_err()?
        .into_int_value();
    let p_hit = b
        .build_int_compare(IntPredicate::EQ, p_byte, needle, "p_hit")
        .or_llvm_err()?;
    b.build_conditional_branch(p_hit, found_bb, packed_next)
        .or_llvm_err()?;

    b.position_at_end(packed_next);
    let p_inc = b.build_int_add(p_i, one, "p_inc").or_llvm_err()?;
    p_idx.add_incoming(&[(&zero, entry), (&p_inc, packed_next)]);
    b.build_unconditional_branch(packed_hdr).or_llvm_err()?;

    // Value-slot loop (stride == 8, target-endian low byte)
    b.position_at_end(slot_hdr);
    let s_idx = b.build_phi(i64_ty, "s_idx").or_llvm_err()?;
    let s_i = s_idx.as_basic_value().into_int_value();
    let s_more = b
        .build_int_compare(IntPredicate::ULT, s_i, len, "s_more")
        .or_llvm_err()?;
    b.build_conditional_branch(s_more, slot_body, not_found_bb)
        .or_llvm_err()?;

    b.position_at_end(slot_body);
    let s_off = b
        .build_int_mul(s_i, i64_ty.const_int(VALUE_SLOT_SIZE, false), "s_off")
        .or_llvm_err()?;
    // SAFETY: caller verified `data[0..len*8]` is in bounds for stride == 8.
    let s_ptr = unsafe {
        b.build_in_bounds_gep(i8_ty, data, &[s_off], "s_ptr")
            .or_llvm_err()?
    };
    let s_load = b.build_load(i64_ty, s_ptr, "s_word").or_llvm_err()?;
    s_load
        .as_instruction_value()
        .or_internal("missing slot load")?
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    let s_byte = b
        .build_int_truncate(s_load.into_int_value(), i8_ty, "s_byte")
        .or_llvm_err()?;
    let s_hit = b
        .build_int_compare(IntPredicate::EQ, s_byte, needle, "s_hit")
        .or_llvm_err()?;
    b.build_conditional_branch(s_hit, found_bb, slot_next)
        .or_llvm_err()?;

    b.position_at_end(slot_next);
    let s_inc = b.build_int_add(s_i, one, "s_inc").or_llvm_err()?;
    s_idx.add_incoming(&[(&zero, entry), (&s_inc, slot_next)]);
    b.build_unconditional_branch(slot_hdr).or_llvm_err()?;

    b.position_at_end(found_bb);
    let res = b.build_phi(i64_ty, "found_idx").or_llvm_err()?;
    res.add_incoming(&[(&p_i, packed_body), (&s_i, slot_body)]);
    b.build_return(Some(&res.as_basic_value())).or_llvm_err()?;

    b.position_at_end(not_found_bb);
    b.build_return(Some(&neg1)).or_llvm_err()?;

    Ok(func)
}

/// Emit or fetch the internal `"no-builtins"` unsigned byte comparison helper:
/// `i64 @__verum_internal_bytes_cmp(ptr %a, i64 %a_len, i64 %a_stride, ptr %b, i64 %b_len, i64 %b_stride)`
/// Returns `-1`, `0`, or `1`. Overlapping buffers are valid.
fn get_or_define_bytes_cmp_helper<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
) -> Result<FunctionValue<'ctx>> {
    const NAME: &str = "__verum_internal_bytes_cmp";
    let module = ctx.get_module();
    if let Some(existing) = module.get_function(NAME) {
        return Ok(existing);
    }
    let llvm = ctx.llvm_context();
    let ptr_ty = ctx.types().ptr_type();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = llvm.i8_type();
    let fn_ty = i64_ty.fn_type(
        &[
            ptr_ty.into(),
            i64_ty.into(),
            i64_ty.into(),
            ptr_ty.into(),
            i64_ty.into(),
            i64_ty.into(),
        ],
        false,
    );
    let func = module.add_function(NAME, fn_ty, Some(Linkage::Internal));
    // Prevent LLVM from synthesizing external `@memcmp` / `@bcmp` calls.
    let no_builtins = llvm.create_string_attribute("no-builtins", "");
    func.add_attribute(AttributeLoc::Function, no_builtins);

    let b = llvm.create_builder();
    let entry = llvm.append_basic_block(func, "entry");
    let packed_hdr = llvm.append_basic_block(func, "packed_hdr");
    let packed_body = llvm.append_basic_block(func, "packed_body");
    let packed_next = llvm.append_basic_block(func, "packed_next");
    let gen_hdr = llvm.append_basic_block(func, "gen_hdr");
    let gen_body = llvm.append_basic_block(func, "gen_body");
    let gen_a_slot = llvm.append_basic_block(func, "gen_a_slot");
    let gen_a_byte = llvm.append_basic_block(func, "gen_a_byte");
    let gen_b_chk = llvm.append_basic_block(func, "gen_b_chk");
    let gen_b_slot = llvm.append_basic_block(func, "gen_b_slot");
    let gen_b_byte = llvm.append_basic_block(func, "gen_b_byte");
    let gen_cmp = llvm.append_basic_block(func, "gen_cmp");
    let gen_next = llvm.append_basic_block(func, "gen_next");
    let diff_bb = llvm.append_basic_block(func, "diff");
    let tie_bb = llvm.append_basic_block(func, "tie");

    let a_ptr = func.get_nth_param(0).or_internal("missing a_ptr")?.into_pointer_value();
    let a_len = func.get_nth_param(1).or_internal("missing a_len")?.into_int_value();
    let a_stride = func.get_nth_param(2).or_internal("missing a_stride")?.into_int_value();
    let b_ptr = func.get_nth_param(3).or_internal("missing b_ptr")?.into_pointer_value();
    let b_len = func.get_nth_param(4).or_internal("missing b_len")?.into_int_value();
    let b_stride = func.get_nth_param(5).or_internal("missing b_stride")?.into_int_value();

    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);
    let neg1 = i64_ty.const_int((-1i64) as u64, true);

    b.position_at_end(entry);
    let a_shorter = b
        .build_int_compare(IntPredicate::ULT, a_len, b_len, "a_shorter")
        .or_llvm_err()?;
    let min_len = b
        .build_select(a_shorter, a_len, b_len, "min_len")
        .or_llvm_err()?
        .into_int_value();
    let a_is1 = b
        .build_int_compare(IntPredicate::EQ, a_stride, one, "a_is1")
        .or_llvm_err()?;
    let b_is1 = b
        .build_int_compare(IntPredicate::EQ, b_stride, one, "b_is1")
        .or_llvm_err()?;
    let both_packed = b.build_and(a_is1, b_is1, "both_packed").or_llvm_err()?;
    b.build_conditional_branch(both_packed, packed_hdr, gen_hdr)
        .or_llvm_err()?;

    // Fast path: both stride == 1
    b.position_at_end(packed_hdr);
    let p_idx = b.build_phi(i64_ty, "p_idx").or_llvm_err()?;
    let p_i = p_idx.as_basic_value().into_int_value();
    let p_more = b
        .build_int_compare(IntPredicate::ULT, p_i, min_len, "p_more")
        .or_llvm_err()?;
    b.build_conditional_branch(p_more, packed_body, tie_bb)
        .or_llvm_err()?;

    b.position_at_end(packed_body);
    let pa = unsafe { b.build_in_bounds_gep(i8_ty, a_ptr, &[p_i], "pa").or_llvm_err()? };
    let pb = unsafe { b.build_in_bounds_gep(i8_ty, b_ptr, &[p_i], "pb").or_llvm_err()? };
    let ba = b.build_load(i8_ty, pa, "ba").or_llvm_err()?.into_int_value();
    let bb = b.build_load(i8_ty, pb, "bb").or_llvm_err()?.into_int_value();
    let peq = b.build_int_compare(IntPredicate::EQ, ba, bb, "peq").or_llvm_err()?;
    b.build_conditional_branch(peq, packed_next, diff_bb)
        .or_llvm_err()?;

    b.position_at_end(packed_next);
    let p_inc = b.build_int_add(p_i, one, "p_inc").or_llvm_err()?;
    p_idx.add_incoming(&[(&zero, entry), (&p_inc, packed_next)]);
    b.build_unconditional_branch(packed_hdr).or_llvm_err()?;

    // General path: mixed stride 1 / stride 8
    b.position_at_end(gen_hdr);
    let g_idx = b.build_phi(i64_ty, "g_idx").or_llvm_err()?;
    let g_i = g_idx.as_basic_value().into_int_value();
    let g_more = b
        .build_int_compare(IntPredicate::ULT, g_i, min_len, "g_more")
        .or_llvm_err()?;
    b.build_conditional_branch(g_more, gen_body, tie_bb)
        .or_llvm_err()?;

    b.position_at_end(gen_body);
    let a_off = b.build_int_mul(g_i, a_stride, "a_off").or_llvm_err()?;
    let ga = unsafe { b.build_in_bounds_gep(i8_ty, a_ptr, &[a_off], "ga").or_llvm_err()? };
    b.build_conditional_branch(a_is1, gen_a_byte, gen_a_slot)
        .or_llvm_err()?;

    b.position_at_end(gen_a_byte);
    let ga_b = b.build_load(i8_ty, ga, "ga_b").or_llvm_err()?.into_int_value();
    b.build_unconditional_branch(gen_b_chk).or_llvm_err()?;

    b.position_at_end(gen_a_slot);
    let ga_w = b.build_load(i64_ty, ga, "ga_w").or_llvm_err()?;
    ga_w.as_instruction_value()
        .or_internal("missing ga_w load")?
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    let ga_s = b
        .build_int_truncate(ga_w.into_int_value(), i8_ty, "ga_s")
        .or_llvm_err()?;
    b.build_unconditional_branch(gen_b_chk).or_llvm_err()?;

    b.position_at_end(gen_b_chk);
    let ga_val = b.build_phi(i8_ty, "ga_val").or_llvm_err()?;
    ga_val.add_incoming(&[(&ga_b, gen_a_byte), (&ga_s, gen_a_slot)]);
    let b_off = b.build_int_mul(g_i, b_stride, "b_off").or_llvm_err()?;
    let gb = unsafe { b.build_in_bounds_gep(i8_ty, b_ptr, &[b_off], "gb").or_llvm_err()? };
    b.build_conditional_branch(b_is1, gen_b_byte, gen_b_slot)
        .or_llvm_err()?;

    b.position_at_end(gen_b_byte);
    let gb_b = b.build_load(i8_ty, gb, "gb_b").or_llvm_err()?.into_int_value();
    b.build_unconditional_branch(gen_cmp).or_llvm_err()?;

    b.position_at_end(gen_b_slot);
    let gb_w = b.build_load(i64_ty, gb, "gb_w").or_llvm_err()?;
    gb_w.as_instruction_value()
        .or_internal("missing gb_w load")?
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    let gb_s = b
        .build_int_truncate(gb_w.into_int_value(), i8_ty, "gb_s")
        .or_llvm_err()?;
    b.build_unconditional_branch(gen_cmp).or_llvm_err()?;

    b.position_at_end(gen_cmp);
    let gb_val = b.build_phi(i8_ty, "gb_val").or_llvm_err()?;
    gb_val.add_incoming(&[(&gb_b, gen_b_byte), (&gb_s, gen_b_slot)]);
    let geq = b
        .build_int_compare(
            IntPredicate::EQ,
            ga_val.as_basic_value().into_int_value(),
            gb_val.as_basic_value().into_int_value(),
            "geq",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(geq, gen_next, diff_bb)
        .or_llvm_err()?;

    b.position_at_end(gen_next);
    let g_inc = b.build_int_add(g_i, one, "g_inc").or_llvm_err()?;
    g_idx.add_incoming(&[(&zero, entry), (&g_inc, gen_next)]);
    b.build_unconditional_branch(gen_hdr).or_llvm_err()?;

    // First differing byte: unsigned compare (< => -1, > => 1)
    b.position_at_end(diff_bb);
    let diff_a = b.build_phi(i8_ty, "diff_a").or_llvm_err()?;
    let diff_b = b.build_phi(i8_ty, "diff_b").or_llvm_err()?;
    diff_a.add_incoming(&[(&ba, packed_body), (&ga_val.as_basic_value(), gen_cmp)]);
    diff_b.add_incoming(&[(&bb, packed_body), (&gb_val.as_basic_value(), gen_cmp)]);
    let lt = b
        .build_int_compare(
            IntPredicate::ULT,
            diff_a.as_basic_value().into_int_value(),
            diff_b.as_basic_value().into_int_value(),
            "lt",
        )
        .or_llvm_err()?;
    let diff_res = b.build_select(lt, neg1, one, "diff_res").or_llvm_err()?;
    b.build_return(Some(&diff_res)).or_llvm_err()?;

    // Equal prefix: tie-break by length
    b.position_at_end(tie_bb);
    let len_eq = b
        .build_int_compare(IntPredicate::EQ, a_len, b_len, "len_eq")
        .or_llvm_err()?;
    let len_lt = b
        .build_int_compare(IntPredicate::ULT, a_len, b_len, "len_lt")
        .or_llvm_err()?;
    let non_eq = b
        .build_select(len_lt, neg1, one, "non_eq")
        .or_llvm_err()?
        .into_int_value();
    let tie_res = b.build_select(len_eq, zero, non_eq, "tie_res").or_llvm_err()?;
    b.build_return(Some(&tie_res)).or_llvm_err()?;

    Ok(func)
}

/// Validate a byte-slice container view and checked subrange `[start .. start + len]`,
/// branching to `denied` on any null descriptor, unrecognized tag, invalid stride,
/// negative/overflowing/out-of-bounds `[start .. start + len]`, or non-empty null/wrapping base.
/// Returns `(subrange_data_ptr, subrange_len_i64, stride_i64)`.
fn emit_checked_subrange<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    view_reg: BasicValueEnum<'ctx>,
    start_val: IntValue<'ctx>,
    sub_len_val: IntValue<'ctx>,
    denied: verum_llvm::basic_block::BasicBlock<'ctx>,
    prefix: &str,
) -> Result<(PointerValue<'ctx>, IntValue<'ctx>, IntValue<'ctx>)> {
    let view = as_ptr(ctx, view_reg, &format!("{prefix}_view"))?;
    let word = ctx.types().i64_type();
    let constant = |n| word.const_int(n, false);
    let llvm = ctx.llvm_context();
    let function = ctx.function();
    let block = |name: &str| llvm.append_basic_block(function, &format!("{prefix}_{name}"));

    let inspect = block("inspect");
    let classify = block("classify");
    let object = block("object");
    let zero_tag = block("zero_tag");
    let null_cell = block("null_cell");
    let bounds = block("bounds");
    let nonempty_addr = block("nonempty_addr");
    let ready = block("ready");

    let present = ctx
        .builder()
        .build_is_not_null(view, &format!("{prefix}_present"))
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(present, inspect, denied)
        .or_llvm_err()?;

    ctx.builder().position_at_end(inspect);
    let (cell, first) = emit_slice_cell_probe(ctx, view, &format!("{prefix}_hdr"))?;
    let b = ctx.builder();
    b.build_conditional_branch(cell, classify, object)
        .or_llvm_err()?;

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
        let ptr = unsafe {
            b.build_in_bounds_gep(llvm.i8_type(), view, &[constant(offset)], &format!("{prefix}_f"))
                .or_llvm_err()?
        };
        Ok(b.build_load(word, ptr, &format!("{prefix}_fv"))
            .or_llvm_err()?
            .into_int_value())
    };
    let elem_field = field(CELL_ELEM_OFF)?;
    b.build_switch(
        elem_field,
        denied,
        &[
            (constant(0), classify),
            (constant(1), null_cell),
            (constant(VALUE_SLOT_SIZE), null_cell),
        ],
    )
    .or_llvm_err()?;

    b.position_at_end(null_cell);
    let zero_total = b
        .build_int_compare(IntPredicate::EQ, field(CELL_LEN_OFF)?, constant(0), "null_zlen")
        .or_llvm_err()?;
    let start_zero = b
        .build_int_compare(IntPredicate::EQ, start_val, constant(0), "null_zstart")
        .or_llvm_err()?;
    let sub_zero = b
        .build_int_compare(IntPredicate::EQ, sub_len_val, constant(0), "null_zsub")
        .or_llvm_err()?;
    let ok_null = b.build_and(zero_total, start_zero, "null_ok0").or_llvm_err()?;
    let ok_null = b.build_and(ok_null, sub_zero, "null_ok1").or_llvm_err()?;
    b.build_conditional_branch(ok_null, ready, denied)
        .or_llvm_err()?;

    b.position_at_end(classify);
    let (data, total_len, stride) = emit_container_view(ctx, view, prefix)?;
    let b = ctx.builder();
    let stride_is_1 = b
        .build_int_compare(IntPredicate::EQ, stride, constant(1), "stride_is_1")
        .or_llvm_err()?;
    let stride_is_8 = b
        .build_int_compare(IntPredicate::EQ, stride, constant(VALUE_SLOT_SIZE), "stride_is_8")
        .or_llvm_err()?;
    let stride_ok = b.build_or(stride_is_1, stride_is_8, "stride_ok").or_llvm_err()?;
    b.build_conditional_branch(stride_ok, bounds, denied)
        .or_llvm_err()?;

    b.position_at_end(bounds);
    let max = MAX_ALLOCATION_SIZE as u64;
    let limit = b
        .build_select(stride_is_1, constant(max), constant(max / VALUE_SLOT_SIZE), "limit")
        .or_llvm_err()?
        .into_int_value();
    let total_ok = b
        .build_int_compare(IntPredicate::ULE, total_len, limit, "total_ok")
        .or_llvm_err()?;
    let start_nonneg = b
        .build_int_compare(IntPredicate::SGE, start_val, constant(0), "start_nonneg")
        .or_llvm_err()?;
    let sub_nonneg = b
        .build_int_compare(IntPredicate::SGE, sub_len_val, constant(0), "sub_nonneg")
        .or_llvm_err()?;
    let sub_end = b
        .build_int_add(start_val, sub_len_val, "sub_end")
        .or_llvm_err()?;
    let no_ovf = b
        .build_int_compare(IntPredicate::UGE, sub_end, start_val, "no_ovf")
        .or_llvm_err()?;
    let in_bounds = b
        .build_int_compare(IntPredicate::ULE, sub_end, total_len, "in_bounds")
        .or_llvm_err()?;
    let mut valid = b.build_and(total_ok, start_nonneg, "v0").or_llvm_err()?;
    valid = b.build_and(valid, sub_nonneg, "v1").or_llvm_err()?;
    valid = b.build_and(valid, no_ovf, "v2").or_llvm_err()?;
    valid = b.build_and(valid, in_bounds, "v3").or_llvm_err()?;
    let is_empty_total = b
        .build_int_compare(IntPredicate::EQ, total_len, constant(0), "empty_total")
        .or_llvm_err()?;
    let check_empty_path = block("check_empty");
    b.build_conditional_branch(valid, check_empty_path, denied)
        .or_llvm_err()?;

    b.position_at_end(check_empty_path);
    b.build_conditional_branch(is_empty_total, ready, nonempty_addr)
        .or_llvm_err()?;

    b.position_at_end(nonempty_addr);
    let total_bytes = b.build_int_mul(total_len, stride, "total_bytes").or_llvm_err()?;
    let backing_end = b.build_int_add(data, total_bytes, "backing_end").or_llvm_err()?;
    let fits = b
        .build_int_compare(IntPredicate::UGT, backing_end, data, "fits")
        .or_llvm_err()?;
    let nonnull = b
        .build_int_compare(IntPredicate::NE, data, constant(0), "nonnull")
        .or_llvm_err()?;
    let addr_ok = b.build_and(fits, nonnull, "addr_ok").or_llvm_err()?;
    let start_bytes = b.build_int_mul(start_val, stride, "start_bytes").or_llvm_err()?;
    let sub_addr = b.build_int_add(data, start_bytes, "sub_addr").or_llvm_err()?;
    let sub_ptr = b
        .build_int_to_ptr(sub_addr, ctx.types().ptr_type(), "sub_ptr")
        .or_llvm_err()?;
    b.build_conditional_branch(addr_ok, ready, denied)
        .or_llvm_err()?;

    b.position_at_end(ready);
    let null_ptr = ctx.types().ptr_type().const_null();
    let out_ptr = b.build_phi(ctx.types().ptr_type(), "out_ptr").or_llvm_err()?;
    out_ptr.add_incoming(&[
        (&null_ptr, null_cell),
        (&null_ptr, check_empty_path),
        (&sub_ptr, nonempty_addr),
    ]);
    let out_stride = b.build_phi(word, "out_stride").or_llvm_err()?;
    let one = constant(1);
    out_stride.add_incoming(&[
        (&one, null_cell),
        (&stride, check_empty_path),
        (&stride, nonempty_addr),
    ]);
    Ok((
        out_ptr.as_basic_value().into_pointer_value(),
        sub_len_val,
        out_stride.as_basic_value().into_int_value(),
    ))
}

/// Lower `MemSubOpcode::BytesFindByte` (0x38): `[dst, haystack, start, len, needle]`.
pub(super) fn lower_find_byte<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    let [dst, haystack_reg, start_reg, len_reg, needle_reg] =
        decode_canonical_regs::<5>(ctx, operands, "bytes_find_byte")?;
    let haystack = ctx.get_register(haystack_reg.0)?;
    let start_raw = ctx.get_register(start_reg.0)?;
    let len_raw = ctx.get_register(len_reg.0)?;
    let needle_raw = ctx.get_register(needle_reg.0)?;
    if !(haystack.is_int_value() || haystack.is_pointer_value())
        || !start_raw.is_int_value()
        || !len_raw.is_int_value()
        || !needle_raw.is_int_value()
    {
        return Err(LlvmLoweringError::unsupported(
            "bytes_find_byte requires (&[Byte], Int, Int, Byte)",
        ));
    }
    let start_val = as_i64(ctx, start_raw, "bfb_start")?;
    let len_val = as_i64(ctx, len_raw, "bfb_len")?;
    let needle_i64 = as_i64(ctx, needle_raw, "bfb_needle_i64")?;
    let llvm = ctx.llvm_context();
    let i64_ty = ctx.types().i64_type();
    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "bfb_denied");
    let helper = get_or_define_find_byte_helper(ctx)?;

    // Reject out-of-range needle outside 0..=255 before touching storage.
    let needle_ok_bb = llvm.append_basic_block(function, "bfb_needle_ok");
    let needle_in_range = ctx
        .builder()
        .build_int_compare(
            IntPredicate::ULE,
            needle_i64,
            i64_ty.const_int(255, false),
            "bfb_needle_u8",
        )
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(needle_in_range, needle_ok_bb, denied)
        .or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(needle_ok_bb);
    let (sub_ptr, sub_len, stride) =
        emit_checked_subrange(ctx, haystack, start_val, len_val, denied, "bfb")?;
    let needle_u8 = ctx
        .builder()
        .build_int_truncate(needle_i64, llvm.i8_type(), "bfb_needle")
        .or_llvm_err()?;
    let rel = ctx
        .builder()
        .build_call(
            helper,
            &[sub_ptr.into(), sub_len.into(), stride.into(), needle_u8.into()],
            "bfb_rel",
        )
        .or_llvm_err()?
        .basic_value_or("bytes_find_byte helper returned void")?
        .into_int_value();
    let found = ctx
        .builder()
        .build_int_compare(IntPredicate::SGE, rel, i64_ty.const_zero(), "bfb_found")
        .or_llvm_err()?;
    let abs = ctx
        .builder()
        .build_int_add(start_val, rel, "bfb_abs")
        .or_llvm_err()?;
    let result = ctx
        .builder()
        .build_select(found, abs, rel, "bfb_result")
        .or_llvm_err()?;
    ctx.set_register(dst.0, result);
    Ok(())
}

/// Lower `MemSubOpcode::BytesCmp` (0x39):
/// `[dst, lhs, lhs_start, lhs_len, rhs, rhs_start, rhs_len]`.
pub(super) fn lower_cmp<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    let [dst, lhs_reg, lhs_start_reg, lhs_len_reg, rhs_reg, rhs_start_reg, rhs_len_reg] =
        decode_canonical_regs::<7>(ctx, operands, "bytes_cmp")?;
    let lhs = ctx.get_register(lhs_reg.0)?;
    let lhs_start_raw = ctx.get_register(lhs_start_reg.0)?;
    let lhs_len_raw = ctx.get_register(lhs_len_reg.0)?;
    let rhs = ctx.get_register(rhs_reg.0)?;
    let rhs_start_raw = ctx.get_register(rhs_start_reg.0)?;
    let rhs_len_raw = ctx.get_register(rhs_len_reg.0)?;
    if !(lhs.is_int_value() || lhs.is_pointer_value())
        || !lhs_start_raw.is_int_value()
        || !lhs_len_raw.is_int_value()
        || !(rhs.is_int_value() || rhs.is_pointer_value())
        || !rhs_start_raw.is_int_value()
        || !rhs_len_raw.is_int_value()
    {
        return Err(LlvmLoweringError::unsupported(
            "bytes_cmp requires (&[Byte], Int, Int, &[Byte], Int, Int)",
        ));
    }
    let lhs_start = as_i64(ctx, lhs_start_raw, "bcmp_ls")?;
    let lhs_len = as_i64(ctx, lhs_len_raw, "bcmp_ll")?;
    let rhs_start = as_i64(ctx, rhs_start_raw, "bcmp_rs")?;
    let rhs_len = as_i64(ctx, rhs_len_raw, "bcmp_rl")?;

    let llvm = ctx.llvm_context();
    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "bcmp_denied");
    let body_start = llvm.append_basic_block(function, "bcmp_entry");
    let helper = get_or_define_bytes_cmp_helper(ctx)?;

    ctx.builder().build_unconditional_branch(body_start).or_llvm_err()?;
    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(body_start);
    let (lhs_ptr, lhs_n, lhs_stride) =
        emit_checked_subrange(ctx, lhs, lhs_start, lhs_len, denied, "bcmp_l")?;
    let (rhs_ptr, rhs_n, rhs_stride) =
        emit_checked_subrange(ctx, rhs, rhs_start, rhs_len, denied, "bcmp_r")?;
    let result = ctx
        .builder()
        .build_call(
            helper,
            &[
                lhs_ptr.into(),
                lhs_n.into(),
                lhs_stride.into(),
                rhs_ptr.into(),
                rhs_n.into(),
                rhs_stride.into(),
            ],
            "bcmp_res",
        )
        .or_llvm_err()?
        .basic_value_or("bytes_cmp helper returned void")?;
    ctx.set_register(dst.0, result);
    Ok(())
}

/// Lower `SystemSubOpcode::CMemcmp` (`FfiExtended 0x46`) without libc `@memcmp`
/// and with full varlen register support (`regs >= 128`) (T6609).
pub(super) fn lower_raw_memcmp<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    let [dst, ptr1_reg, ptr2_reg, size_reg] =
        decode_canonical_regs::<4>(ctx, operands, "CMemcmp")?;
    let ptr1 = as_ptr(ctx, ctx.get_register(ptr1_reg.0)?, "memcmp_p1")?;
    let ptr2 = as_ptr(ctx, ctx.get_register(ptr2_reg.0)?, "memcmp_p2")?;
    let size = as_i64(ctx, ctx.get_register(size_reg.0)?, "memcmp_size")?;
    let i64_ty = ctx.types().i64_type();
    let llvm = ctx.llvm_context();
    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "memcmp_denied");
    let ok_bb = llvm.append_basic_block(function, "memcmp_ok");
    let helper = get_or_define_bytes_cmp_helper(ctx)?;

    let nonneg = ctx
        .builder()
        .build_int_compare(IntPredicate::SGE, size, i64_ty.const_zero(), "memcmp_nonneg")
        .or_llvm_err()?;
    let bounded = ctx
        .builder()
        .build_int_compare(
            IntPredicate::ULE,
            size,
            i64_ty.const_int(MAX_ALLOCATION_SIZE as u64, false),
            "memcmp_bounded",
        )
        .or_llvm_err()?;
    let is_zero = ctx
        .builder()
        .build_int_compare(IntPredicate::EQ, size, i64_ty.const_zero(), "memcmp_zero")
        .or_llvm_err()?;
    let p1_ok = ctx.builder().build_is_not_null(ptr1, "memcmp_p1_nn").or_llvm_err()?;
    let p2_ok = ctx.builder().build_is_not_null(ptr2, "memcmp_p2_nn").or_llvm_err()?;
    let ptrs_ok = ctx.builder().build_and(p1_ok, p2_ok, "memcmp_ptrs_nn").or_llvm_err()?;
    let ptr_guard = ctx.builder().build_or(is_zero, ptrs_ok, "memcmp_pguard").or_llvm_err()?;
    let valid = ctx.builder().build_and(nonneg, bounded, "memcmp_v0").or_llvm_err()?;
    let valid = ctx.builder().build_and(valid, ptr_guard, "memcmp_v1").or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(valid, ok_bb, denied)
        .or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(ok_bb);
    let one = i64_ty.const_int(1, false);
    let result = ctx
        .builder()
        .build_call(
            helper,
            &[
                ptr1.into(),
                size.into(),
                one.into(),
                ptr2.into(),
                size.into(),
                one.into(),
            ],
            "memcmp_res",
        )
        .or_llvm_err()?
        .basic_value_or("CMemcmp helper returned void")?;
    ctx.set_register(dst.0, result);
    Ok(())
}

/// Emit or fetch the internal `"no-builtins"` overlapping byte-copy helper:
/// `void @__verum_internal_list_transfer_bytes(ptr %dst, ptr %src, i64 %bytes)`
///
/// Separate forward and backward loops allow LLVM `LoopVectorize` to generate
/// NEON/SSE2/AVX2 vector transfers while `"no-builtins"` guarantees LLVM
/// `LoopIdiomRecognize` never synthesizes external `@memmove`/`@memcpy`.
fn get_or_define_list_transfer_bytes_helper<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
) -> Result<FunctionValue<'ctx>> {
    const NAME: &str = "__verum_internal_list_transfer_bytes";
    let module = ctx.get_module();
    if let Some(existing) = module.get_function(NAME) {
        return Ok(existing);
    }
    let llvm = ctx.llvm_context();
    let ptr_ty = ctx.types().ptr_type();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = llvm.i8_type();
    let fn_ty = llvm
        .void_type()
        .fn_type(&[ptr_ty.into(), ptr_ty.into(), i64_ty.into()], false);
    let func = module.add_function(NAME, fn_ty, Some(Linkage::Internal));
    let no_builtins = llvm.create_string_attribute("no-builtins", "");
    func.add_attribute(AttributeLoc::Function, no_builtins);

    let b = llvm.create_builder();
    let entry = llvm.append_basic_block(func, "entry");
    let check_dir = llvm.append_basic_block(func, "check_dir");
    let fwd_loop = llvm.append_basic_block(func, "fwd_loop");
    let bwd_loop = llvm.append_basic_block(func, "bwd_loop");
    let done = llvm.append_basic_block(func, "done");

    let dst = func.get_nth_param(0).or_internal("missing dst")?.into_pointer_value();
    let src = func.get_nth_param(1).or_internal("missing src")?.into_pointer_value();
    let bytes = func.get_nth_param(2).or_internal("missing bytes")?.into_int_value();
    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);

    b.position_at_end(entry);
    let is_zero = b
        .build_int_compare(IntPredicate::EQ, bytes, zero, "is_zero")
        .or_llvm_err()?;
    let dst_addr = b.build_ptr_to_int(dst, i64_ty, "dst_addr").or_llvm_err()?;
    let src_addr = b.build_ptr_to_int(src, i64_ty, "src_addr").or_llvm_err()?;
    let same_addr = b
        .build_int_compare(IntPredicate::EQ, dst_addr, src_addr, "same_addr")
        .or_llvm_err()?;
    let noop = b.build_or(is_zero, same_addr, "noop").or_llvm_err()?;
    b.build_conditional_branch(noop, done, check_dir)
        .or_llvm_err()?;

    b.position_at_end(check_dir);
    let copy_backward = b
        .build_int_compare(IntPredicate::UGT, dst_addr, src_addr, "copy_backward")
        .or_llvm_err()?;
    b.build_conditional_branch(copy_backward, bwd_loop, fwd_loop)
        .or_llvm_err()?;

    // Forward loop: 0 .. bytes (safe when dst < src or disjoint)
    b.position_at_end(fwd_loop);
    let f_idx = b.build_phi(i64_ty, "f_idx").or_llvm_err()?;
    let f_i = f_idx.as_basic_value().into_int_value();
    // SAFETY: caller verified `src[0..bytes]` and `dst[0..bytes]` are in bounds.
    let f_sp = unsafe { b.build_in_bounds_gep(i8_ty, src, &[f_i], "f_sp").or_llvm_err()? };
    let f_dp = unsafe { b.build_in_bounds_gep(i8_ty, dst, &[f_i], "f_dp").or_llvm_err()? };
    let f_val = b.build_load(i8_ty, f_sp, "f_val").or_llvm_err()?;
    b.build_store(f_dp, f_val).or_llvm_err()?;
    let f_next = b.build_int_add(f_i, one, "f_next").or_llvm_err()?;
    f_idx.add_incoming(&[(&zero, check_dir), (&f_next, fwd_loop)]);
    let f_more = b
        .build_int_compare(IntPredicate::ULT, f_next, bytes, "f_more")
        .or_llvm_err()?;
    b.build_conditional_branch(f_more, fwd_loop, done)
        .or_llvm_err()?;

    // Backward loop: bytes - 1 ..= 0 (safe when dst > src or disjoint)
    b.position_at_end(bwd_loop);
    let b_rem = b.build_phi(i64_ty, "b_rem").or_llvm_err()?;
    let b_n = b_rem.as_basic_value().into_int_value();
    let b_idx = b.build_int_sub(b_n, one, "b_idx").or_llvm_err()?;
    // SAFETY: caller verified `src[0..bytes]` and `dst[0..bytes]` are in bounds.
    let b_sp = unsafe { b.build_in_bounds_gep(i8_ty, src, &[b_idx], "b_sp").or_llvm_err()? };
    let b_dp = unsafe { b.build_in_bounds_gep(i8_ty, dst, &[b_idx], "b_dp").or_llvm_err()? };
    let b_val = b.build_load(i8_ty, b_sp, "b_val").or_llvm_err()?;
    b.build_store(b_dp, b_val).or_llvm_err()?;
    b_rem.add_incoming(&[(&bytes, check_dir), (&b_idx, bwd_loop)]);
    let b_more = b
        .build_int_compare(IntPredicate::NE, b_idx, zero, "b_more")
        .or_llvm_err()?;
    b.build_conditional_branch(b_more, bwd_loop, done)
        .or_llvm_err()?;

    b.position_at_end(done);
    b.build_return(None).or_llvm_err()?;

    Ok(func)
}

/// Lower `MemSubOpcode::ListStorageTransfer` (0x3A, VBC 2.161):
/// `[dst_unit, dst_list, dst_offset, src_list, src_offset, count]`.
///
/// Validates both List owners, element-width equality, and both complete
/// capacity ranges via `verum_list_storage_address_checked` before writing any
/// byte, then invokes `@__verum_internal_list_transfer_bytes` (no libc).
pub(super) fn lower_list_transfer<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    let [dst_unit, dst_list_reg, dst_off_reg, src_list_reg, src_off_reg, count_reg] =
        decode_canonical_regs::<6>(ctx, operands, "list_storage_transfer")?;
    let dst_raw = ctx.get_register(dst_list_reg.0)?;
    let dst_view = ctx.reference_value_view(dst_list_reg.0, dst_raw)?;
    let dst_owner = as_ptr(ctx, dst_view, "lst_dst_owner")?;
    let dst_off = as_i64(ctx, ctx.get_register(dst_off_reg.0)?, "lst_dst_off")?;
    let src_raw = ctx.get_register(src_list_reg.0)?;
    let src_view = ctx.reference_value_view(src_list_reg.0, src_raw)?;
    let src_owner = as_ptr(ctx, src_view, "lst_src_owner")?;
    let src_off = as_i64(ctx, ctx.get_register(src_off_reg.0)?, "lst_src_off")?;
    let count = as_i64(ctx, ctx.get_register(count_reg.0)?, "lst_count")?;

    let checked = ctx
        .get_module()
        .get_function("verum_list_storage_address_checked")
        .or_missing_fn("verum_list_storage_address_checked")?;
    let helper = get_or_define_list_transfer_bytes_helper(ctx)?;

    let dst_res = ctx
        .builder()
        .build_call(
            checked,
            &[dst_owner.into(), dst_off.into(), count.into()],
            "lst_dst_checked",
        )
        .or_llvm_err()?
        .try_as_basic_value()
        .basic()
        .or_internal("checked dst storage returned void")?
        .into_struct_value();
    let src_res = ctx
        .builder()
        .build_call(
            checked,
            &[src_owner.into(), src_off.into(), count.into()],
            "lst_src_checked",
        )
        .or_llvm_err()?
        .try_as_basic_value()
        .basic()
        .or_internal("checked src storage returned void")?
        .into_struct_value();

    let dst_ok = ctx
        .builder()
        .build_extract_value(dst_res, 0, "lst_dst_ok")
        .or_llvm_err()?
        .into_int_value();
    let dst_ptr = ctx
        .builder()
        .build_extract_value(dst_res, 1, "lst_dst_ptr")
        .or_llvm_err()?
        .into_pointer_value();
    let dst_width = ctx
        .builder()
        .build_extract_value(dst_res, 2, "lst_dst_w")
        .or_llvm_err()?
        .into_int_value();

    let src_ok = ctx
        .builder()
        .build_extract_value(src_res, 0, "lst_src_ok")
        .or_llvm_err()?
        .into_int_value();
    let src_ptr = ctx
        .builder()
        .build_extract_value(src_res, 1, "lst_src_ptr")
        .or_llvm_err()?
        .into_pointer_value();
    let src_width = ctx
        .builder()
        .build_extract_value(src_res, 2, "lst_src_w")
        .or_llvm_err()?
        .into_int_value();

    let width_eq = ctx
        .builder()
        .build_int_compare(IntPredicate::EQ, dst_width, src_width, "lst_w_eq")
        .or_llvm_err()?;
    let ok0 = ctx.builder().build_and(dst_ok, src_ok, "lst_ok0").or_llvm_err()?;
    let valid = ctx.builder().build_and(ok0, width_eq, "lst_valid").or_llvm_err()?;

    let llvm = ctx.llvm_context();
    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "lst_denied");
    let copy_bb = llvm.append_basic_block(function, "lst_copy");
    ctx.builder()
        .build_conditional_branch(valid, copy_bb, denied)
        .or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(copy_bb);
    let total_bytes = ctx
        .builder()
        .build_int_mul(count, dst_width, "lst_bytes")
        .or_llvm_err()?;
    ctx.builder()
        .build_call(
            helper,
            &[dst_ptr.into(), src_ptr.into(), total_bytes.into()],
            "",
        )
        .or_llvm_err()?;
    ctx.set_register(dst_unit.0, ctx.types().i64_type().const_zero().into());
    Ok(())
}

/// Emit or fetch the internal `"no-builtins"` Map hash-probe helper:
/// `i64 @__verum_internal_map_probe_hash(ptr %entries, i64 %cap, i64 %start_probed, i64 %target_hash, i64 %slot_size, i64 %hash_offset)`
///
/// Precondition verified by caller: `cap > 0`, `(cap & (cap - 1)) == 0`,
/// `0 <= start_probed <= cap`, `target_hash > 0`, `entries != null`,
/// `slot_size >= 8`, `hash_offset + 8 <= slot_size`.
/// Returns next matching probe distance `probed` (`start_probed <= probed < cap`),
/// or `-1` on `EMPTY (0)` or full-table exhaustion.
fn get_or_define_map_probe_hash_helper<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
) -> Result<FunctionValue<'ctx>> {
    const NAME: &str = "__verum_internal_map_probe_hash";
    let module = ctx.get_module();
    if let Some(existing) = module.get_function(NAME) {
        return Ok(existing);
    }
    let llvm = ctx.llvm_context();
    let ptr_ty = ctx.types().ptr_type();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = llvm.i8_type();
    let fn_ty = i64_ty.fn_type(
        &[
            ptr_ty.into(),
            i64_ty.into(),
            i64_ty.into(),
            i64_ty.into(),
            i64_ty.into(),
            i64_ty.into(),
        ],
        false,
    );
    let func = module.add_function(NAME, fn_ty, Some(Linkage::Internal));
    let no_builtins = llvm.create_string_attribute("no-builtins", "");
    func.add_attribute(AttributeLoc::Function, no_builtins);

    let b = llvm.create_builder();
    let entry = llvm.append_basic_block(func, "entry");
    let hdr = llvm.append_basic_block(func, "hdr");
    let body = llvm.append_basic_block(func, "body");
    let check_hit = llvm.append_basic_block(func, "check_hit");
    let next_bb = llvm.append_basic_block(func, "next");
    let found_bb = llvm.append_basic_block(func, "found");
    let not_found_bb = llvm.append_basic_block(func, "not_found");

    let entries = func.get_nth_param(0).or_internal("missing entries")?.into_pointer_value();
    let cap = func.get_nth_param(1).or_internal("missing cap")?.into_int_value();
    let start_probed = func.get_nth_param(2).or_internal("missing start_probed")?.into_int_value();
    let target_hash = func.get_nth_param(3).or_internal("missing target_hash")?.into_int_value();
    let slot_size = func.get_nth_param(4).or_internal("missing slot_size")?.into_int_value();
    let hash_offset = func.get_nth_param(5).or_internal("missing hash_offset")?.into_int_value();

    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);
    let neg1 = i64_ty.const_int((-1i64) as u64, true);

    b.position_at_end(entry);
    let mask = b.build_int_sub(cap, one, "mask").or_llvm_err()?;
    b.build_unconditional_branch(hdr).or_llvm_err()?;

    b.position_at_end(hdr);
    let p_phi = b.build_phi(i64_ty, "p").or_llvm_err()?;
    let p = p_phi.as_basic_value().into_int_value();
    let more = b.build_int_compare(IntPredicate::ULT, p, cap, "more").or_llvm_err()?;
    b.build_conditional_branch(more, body, not_found_bb).or_llvm_err()?;

    b.position_at_end(body);
    let sum = b.build_int_add(target_hash, p, "sum").or_llvm_err()?;
    let idx = b.build_and(sum, mask, "idx").or_llvm_err()?;
    let slot_off = b.build_int_mul(idx, slot_size, "slot_off").or_llvm_err()?;
    let byte_off = b.build_int_add(slot_off, hash_offset, "byte_off").or_llvm_err()?;
    // SAFETY: caller verified `idx < cap`, `entries != null`, and `hash_offset + 8 <= slot_size`.
    let slot_ptr = unsafe {
        b.build_in_bounds_gep(i8_ty, entries, &[byte_off], "slot_hash_ptr")
            .or_llvm_err()?
    };
    let loaded = b.build_load(i64_ty, slot_ptr, "slot_hash").or_llvm_err()?;
    loaded
        .as_instruction_value()
        .or_internal("missing slot_hash load")?
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    let slot_hash = loaded.into_int_value();
    let is_empty = b.build_int_compare(IntPredicate::EQ, slot_hash, zero, "is_empty").or_llvm_err()?;
    b.build_conditional_branch(is_empty, not_found_bb, check_hit).or_llvm_err()?;

    b.position_at_end(check_hit);
    let is_hit = b.build_int_compare(IntPredicate::EQ, slot_hash, target_hash, "is_hit").or_llvm_err()?;
    b.build_conditional_branch(is_hit, found_bb, next_bb).or_llvm_err()?;

    b.position_at_end(next_bb);
    let p_next = b.build_int_add(p, one, "p_next").or_llvm_err()?;
    p_phi.add_incoming(&[(&start_probed, entry), (&p_next, next_bb)]);
    b.build_unconditional_branch(hdr).or_llvm_err()?;

    b.position_at_end(found_bb);
    b.build_return(Some(&p)).or_llvm_err()?;

    b.position_at_end(not_found_bb);
    b.build_return(Some(&neg1)).or_llvm_err()?;

    Ok(func)
}

/// Lower `MemSubOpcode::MapProbeHash` (0x3B, VBC 2.162):
/// `[dst, entries, cap, start_probed, target_hash, slot_size: u8, hash_offset: u8]`.
///
/// Validates layout, `target_hash > 0`, `0 <= start_probed <= cap`, power-of-2
/// non-zero capacity, and non-null `entries` before calling
/// `@__verum_internal_map_probe_hash` (zero libc, target-triple agnostic).
pub(super) fn lower_map_probe_hash<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    if operands.len() < 7 {
        return Err(LlvmLoweringError::unsupported(
            "invalid map_storage_probe_hash operand length",
        ));
    }
    let reg_bytes = &operands[..operands.len() - 2];
    let slot_size = operands[operands.len() - 2] as u64;
    let hash_offset = operands[operands.len() - 1] as u64;
    if slot_size < 8
        || slot_size % 8 != 0
        || hash_offset % 8 != 0
        || hash_offset + 8 > slot_size
    {
        return Err(LlvmLoweringError::unsupported(format!(
            "invalid map_storage_probe_hash layout: slot_size={slot_size} hash_offset={hash_offset}"
        )));
    }
    let [dst_reg, entries_reg, cap_reg, start_probed_reg, target_hash_reg] =
        decode_canonical_regs::<5>(ctx, reg_bytes, "map_storage_probe_hash")?;

    let entries = as_ptr(ctx, ctx.get_register(entries_reg.0)?, "mp_entries")?;
    let cap = as_i64(ctx, ctx.get_register(cap_reg.0)?, "mp_cap")?;
    let start_probed = as_i64(ctx, ctx.get_register(start_probed_reg.0)?, "mp_start")?;
    let target_hash = as_i64(ctx, ctx.get_register(target_hash_reg.0)?, "mp_hash")?;

    let helper = get_or_define_map_probe_hash_helper(ctx)?;
    let llvm = ctx.llvm_context();
    let i64_ty = ctx.types().i64_type();
    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);
    let neg1 = i64_ty.const_int((-1i64) as u64, true);
    let max_cap = i64_ty.const_int((MAX_ALLOCATION_SIZE as u64) / slot_size, false);
    let slot_size_val = i64_ty.const_int(slot_size, false);
    let hash_offset_val = i64_ty.const_int(hash_offset, false);

    let hash_ok = ctx.builder().build_int_compare(IntPredicate::SGT, target_hash, zero, "mp_hash_ok").or_llvm_err()?;
    let cap_nonneg = ctx.builder().build_int_compare(IntPredicate::SGE, cap, zero, "mp_cap_ge0").or_llvm_err()?;
    let start_ge0 = ctx.builder().build_int_compare(IntPredicate::SGE, start_probed, zero, "mp_start_ge0").or_llvm_err()?;
    let start_le_cap = ctx.builder().build_int_compare(IntPredicate::SLE, start_probed, cap, "mp_start_le_cap").or_llvm_err()?;
    let ok0 = ctx.builder().build_and(hash_ok, cap_nonneg, "mp_ok0").or_llvm_err()?;
    let ok1 = ctx.builder().build_and(start_ge0, start_le_cap, "mp_ok1").or_llvm_err()?;
    let common_ok = ctx.builder().build_and(ok0, ok1, "mp_common_ok").or_llvm_err()?;

    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "mp_denied");
    let check_empty = llvm.append_basic_block(function, "mp_check_empty");
    let check_table = llvm.append_basic_block(function, "mp_check_table");
    let probe_bb = llvm.append_basic_block(function, "mp_probe");
    let done_bb = llvm.append_basic_block(function, "mp_done");

    ctx.builder().build_conditional_branch(common_ok, check_empty, denied).or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(check_empty);
    let is_empty = ctx.builder().build_int_compare(IntPredicate::EQ, cap, zero, "mp_empty").or_llvm_err()?;
    ctx.builder().build_conditional_branch(is_empty, done_bb, check_table).or_llvm_err()?;

    ctx.builder().position_at_end(check_table);
    let cap_m1 = ctx.builder().build_int_sub(cap, one, "mp_cap_m1").or_llvm_err()?;
    let cap_and = ctx.builder().build_and(cap, cap_m1, "mp_cap_and").or_llvm_err()?;
    let is_pow2 = ctx.builder().build_int_compare(IntPredicate::EQ, cap_and, zero, "mp_pow2").or_llvm_err()?;
    let cap_bounded = ctx.builder().build_int_compare(IntPredicate::SLE, cap, max_cap, "mp_cap_bounded").or_llvm_err()?;
    let entries_int = ctx.builder().build_ptr_to_int(entries, i64_ty, "mp_entries_i").or_llvm_err()?;
    let nonnull = ctx.builder().build_int_compare(IntPredicate::NE, entries_int, zero, "mp_nonnull").or_llvm_err()?;
    let t0 = ctx.builder().build_and(is_pow2, cap_bounded, "mp_t0").or_llvm_err()?;
    let table_ok = ctx.builder().build_and(t0, nonnull, "mp_table_ok").or_llvm_err()?;
    ctx.builder().build_conditional_branch(table_ok, probe_bb, denied).or_llvm_err()?;

    ctx.builder().position_at_end(probe_bb);
    let call_val = ctx
        .builder()
        .build_call(
            helper,
            &[
                entries.into(),
                cap.into(),
                start_probed.into(),
                target_hash.into(),
                slot_size_val.into(),
                hash_offset_val.into(),
            ],
            "mp_res",
        )
        .or_llvm_err()?
        .try_as_basic_value()
        .basic()
        .or_internal("map probe helper returned void")?
        .into_int_value();
    ctx.builder().build_unconditional_branch(done_bb).or_llvm_err()?;

    ctx.builder().position_at_end(done_bb);
    let res_phi = ctx.builder().build_phi(i64_ty, "mp_out").or_llvm_err()?;
    res_phi.add_incoming(&[(&neg1, check_empty), (&call_val, probe_bb)]);
    ctx.set_register(dst_reg.0, res_phi.as_basic_value());
    Ok(())
}

/// Lower `MemSubOpcode::MapProbeKey` (0x3D, VBC 2.167):
/// `[dst, entries, cap, start_probed, target_hash, key_ref, slot_size: u8, hash_offset: u8, key_offset: u8, key_type: TypeRef]`.
///
/// Validates operands and table invariants, probes via the zero-libc
/// `@__verum_internal_map_probe_hash` helper, and maps hits `p >= 0` to
/// `-(p + 2)` so monomorphized LLVM callers inline `slot.key.eq(key)` natively.
pub(super) fn lower_map_probe_key<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    let mut cursor = 0usize;
    let mut regs = [Reg(0); 6];
    for reg in &mut regs {
        let start = cursor;
        let r = verum_vbc::encoding::decode_reg(operands, &mut cursor).map_err(|_| {
            LlvmLoweringError::unsupported("invalid map_storage_probe_key register encoding")
        })?;
        if r.0 > Reg::MAX || cursor - start != verum_vbc::encoding::reg_size(r) {
            return Err(LlvmLoweringError::unsupported(
                "non-canonical map_storage_probe_key register encoding",
            ));
        }
        if let Some(count) = ctx.body_register_count
            && r.0 >= count
        {
            return Err(LlvmLoweringError::InvalidRegister(r.0));
        }
        *reg = r;
    }
    if operands.len().saturating_sub(cursor) < 4 {
        return Err(LlvmLoweringError::unsupported(
            "invalid map_storage_probe_key immediate length",
        ));
    }
    let slot_size = operands[cursor] as u64;
    let hash_offset = operands[cursor + 1] as u64;
    let key_offset = operands[cursor + 2] as u64;
    cursor += 3;
    if slot_size < 16
        || slot_size % 8 != 0
        || hash_offset % 8 != 0
        || hash_offset + 8 > slot_size
        || key_offset % 8 != 0
        || key_offset + 8 > slot_size
        || hash_offset == key_offset
    {
        return Err(LlvmLoweringError::unsupported(format!(
            "invalid map_storage_probe_key layout: slot_size={slot_size} hash_offset={hash_offset} key_offset={key_offset}"
        )));
    }
    verum_vbc::bytecode::decode_type_ref(operands, &mut cursor).map_err(|_| {
        LlvmLoweringError::unsupported("invalid map_storage_probe_key TypeRef operand")
    })?;
    if cursor != operands.len() {
        return Err(LlvmLoweringError::unsupported(
            "trailing map_storage_probe_key operands",
        ));
    }

    let [dst_reg, entries_reg, cap_reg, start_probed_reg, target_hash_reg, _key_reg] = regs;
    let entries = as_ptr(ctx, ctx.get_register(entries_reg.0)?, "mpk_entries")?;
    let cap = as_i64(ctx, ctx.get_register(cap_reg.0)?, "mpk_cap")?;
    let start_probed = as_i64(ctx, ctx.get_register(start_probed_reg.0)?, "mpk_start")?;
    let target_hash = as_i64(ctx, ctx.get_register(target_hash_reg.0)?, "mpk_hash")?;

    let helper = get_or_define_map_probe_hash_helper(ctx)?;
    let llvm = ctx.llvm_context();
    let i64_ty = ctx.types().i64_type();
    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);
    let two = i64_ty.const_int(2, false);
    let neg1 = i64_ty.const_int((-1i64) as u64, true);
    let max_cap = i64_ty.const_int((MAX_ALLOCATION_SIZE as u64) / slot_size, false);
    let slot_size_val = i64_ty.const_int(slot_size, false);
    let hash_offset_val = i64_ty.const_int(hash_offset, false);

    let hash_ok = ctx.builder().build_int_compare(IntPredicate::SGT, target_hash, zero, "mpk_hash_ok").or_llvm_err()?;
    let cap_nonneg = ctx.builder().build_int_compare(IntPredicate::SGE, cap, zero, "mpk_cap_ge0").or_llvm_err()?;
    let start_ge0 = ctx.builder().build_int_compare(IntPredicate::SGE, start_probed, zero, "mpk_start_ge0").or_llvm_err()?;
    let start_le_cap = ctx.builder().build_int_compare(IntPredicate::SLE, start_probed, cap, "mpk_start_le_cap").or_llvm_err()?;
    let ok0 = ctx.builder().build_and(hash_ok, cap_nonneg, "mpk_ok0").or_llvm_err()?;
    let ok1 = ctx.builder().build_and(start_ge0, start_le_cap, "mpk_ok1").or_llvm_err()?;
    let common_ok = ctx.builder().build_and(ok0, ok1, "mpk_common_ok").or_llvm_err()?;

    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "mpk_denied");
    let check_empty = llvm.append_basic_block(function, "mpk_check_empty");
    let check_table = llvm.append_basic_block(function, "mpk_check_table");
    let probe_bb = llvm.append_basic_block(function, "mpk_probe");
    let done_bb = llvm.append_basic_block(function, "mpk_done");

    ctx.builder().build_conditional_branch(common_ok, check_empty, denied).or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(check_empty);
    let is_empty = ctx.builder().build_int_compare(IntPredicate::EQ, cap, zero, "mpk_empty").or_llvm_err()?;
    ctx.builder().build_conditional_branch(is_empty, done_bb, check_table).or_llvm_err()?;

    ctx.builder().position_at_end(check_table);
    let cap_m1 = ctx.builder().build_int_sub(cap, one, "mpk_cap_m1").or_llvm_err()?;
    let cap_and = ctx.builder().build_and(cap, cap_m1, "mpk_cap_and").or_llvm_err()?;
    let is_pow2 = ctx.builder().build_int_compare(IntPredicate::EQ, cap_and, zero, "mpk_pow2").or_llvm_err()?;
    let cap_bounded = ctx.builder().build_int_compare(IntPredicate::SLE, cap, max_cap, "mpk_cap_bounded").or_llvm_err()?;
    let entries_int = ctx.builder().build_ptr_to_int(entries, i64_ty, "mpk_entries_i").or_llvm_err()?;
    let nonnull = ctx.builder().build_int_compare(IntPredicate::NE, entries_int, zero, "mpk_nonnull").or_llvm_err()?;
    let t0 = ctx.builder().build_and(is_pow2, cap_bounded, "mpk_t0").or_llvm_err()?;
    let table_ok = ctx.builder().build_and(t0, nonnull, "mpk_table_ok").or_llvm_err()?;
    ctx.builder().build_conditional_branch(table_ok, probe_bb, denied).or_llvm_err()?;

    ctx.builder().position_at_end(probe_bb);
    let probed = ctx
        .builder()
        .build_call(
            helper,
            &[
                entries.into(),
                cap.into(),
                start_probed.into(),
                target_hash.into(),
                slot_size_val.into(),
                hash_offset_val.into(),
            ],
            "mpk_probed",
        )
        .or_llvm_err()?
        .try_as_basic_value()
        .basic()
        .or_internal("map probe helper returned void")?
        .into_int_value();
    let is_miss = ctx.builder().build_int_compare(IntPredicate::SLT, probed, zero, "mpk_miss").or_llvm_err()?;
    let plus2 = ctx.builder().build_int_add(probed, two, "mpk_p2").or_llvm_err()?;
    let encoded_hit = ctx.builder().build_int_sub(zero, plus2, "mpk_neg_p2").or_llvm_err()?;
    let mapped = ctx
        .builder()
        .build_select(is_miss, neg1, encoded_hit, "mpk_mapped")
        .or_llvm_err()?
        .into_int_value();
    ctx.builder().build_unconditional_branch(done_bb).or_llvm_err()?;

    ctx.builder().position_at_end(done_bb);
    let res_phi = ctx.builder().build_phi(i64_ty, "mpk_out").or_llvm_err()?;
    res_phi.add_incoming(&[(&neg1, check_empty), (&mapped, probe_bb)]);
    ctx.set_register(dst_reg.0, res_phi.as_basic_value());
    Ok(())
}

/// Lower `MemSubOpcode::MapReadValue` (0x3E, VBC 2.167):
/// `[dst, entries, cap, index, slot_size: u8, value_offset: u8]`.
pub(super) fn lower_map_read_value<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    if operands.len() < 6 {
        return Err(LlvmLoweringError::unsupported(
            "invalid map_storage_read_value operand length",
        ));
    }
    let reg_bytes = &operands[..operands.len() - 2];
    let slot_size = operands[operands.len() - 2] as u64;
    let value_offset = operands[operands.len() - 1] as u64;
    if slot_size < 8 || slot_size % 8 != 0 || value_offset % 8 != 0 || value_offset + 8 > slot_size {
        return Err(LlvmLoweringError::unsupported(format!(
            "invalid map_storage_read_value layout: slot_size={slot_size} value_offset={value_offset}"
        )));
    }
    let [dst_reg, entries_reg, cap_reg, index_reg] =
        decode_canonical_regs::<4>(ctx, reg_bytes, "map_storage_read_value")?;

    let entries = as_ptr(ctx, ctx.get_register(entries_reg.0)?, "mrv_entries")?;
    let cap = as_i64(ctx, ctx.get_register(cap_reg.0)?, "mrv_cap")?;
    let index = as_i64(ctx, ctx.get_register(index_reg.0)?, "mrv_index")?;

    let llvm = ctx.llvm_context();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = llvm.i8_type();
    let zero = i64_ty.const_zero();
    let max_cap = i64_ty.const_int((MAX_ALLOCATION_SIZE as u64) / slot_size, false);
    let slot_size_val = i64_ty.const_int(slot_size, false);
    let value_offset_val = i64_ty.const_int(value_offset, false);

    let cap_pos = ctx.builder().build_int_compare(IntPredicate::SGT, cap, zero, "mrv_cap_pos").or_llvm_err()?;
    let cap_ok = ctx.builder().build_int_compare(IntPredicate::SLE, cap, max_cap, "mrv_cap_ok").or_llvm_err()?;
    let idx_ge0 = ctx.builder().build_int_compare(IntPredicate::SGE, index, zero, "mrv_idx_ge0").or_llvm_err()?;
    let idx_lt = ctx.builder().build_int_compare(IntPredicate::SLT, index, cap, "mrv_idx_lt").or_llvm_err()?;
    let entries_i = ctx.builder().build_ptr_to_int(entries, i64_ty, "mrv_entries_i").or_llvm_err()?;
    let nonnull = ctx.builder().build_int_compare(IntPredicate::NE, entries_i, zero, "mrv_nonnull").or_llvm_err()?;
    let ok0 = ctx.builder().build_and(cap_pos, cap_ok, "mrv_ok0").or_llvm_err()?;
    let ok1 = ctx.builder().build_and(idx_ge0, idx_lt, "mrv_ok1").or_llvm_err()?;
    let ok2 = ctx.builder().build_and(ok0, ok1, "mrv_ok2").or_llvm_err()?;
    let all_ok = ctx.builder().build_and(ok2, nonnull, "mrv_ok").or_llvm_err()?;

    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "mrv_denied");
    let load_bb = llvm.append_basic_block(function, "mrv_load");
    ctx.builder().build_conditional_branch(all_ok, load_bb, denied).or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(load_bb);
    let slot_off = ctx.builder().build_int_mul(index, slot_size_val, "mrv_slot_off").or_llvm_err()?;
    let byte_off = ctx.builder().build_int_add(slot_off, value_offset_val, "mrv_byte_off").or_llvm_err()?;
    // SAFETY: bounds `0 <= index < cap`, `entries != null`, and `value_offset + 8 <= slot_size` checked above.
    let val_ptr = unsafe {
        ctx.builder()
            .build_in_bounds_gep(i8_ty, entries, &[byte_off], "mrv_val_ptr")
            .or_llvm_err()?
    };
    let loaded = ctx.builder().build_load(i64_ty, val_ptr, "mrv_val").or_llvm_err()?;
    loaded
        .as_instruction_value()
        .or_internal("missing map read load")?
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    ctx.set_register(dst_reg.0, loaded);
    Ok(())
}

/// Lower `MemSubOpcode::MapReplaceValue` (0x3F, VBC 2.167):
/// `[dst, entries, cap, index, new_value, slot_size: u8, value_offset: u8]`.
pub(super) fn lower_map_replace_value<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    if operands.len() < 7 {
        return Err(LlvmLoweringError::unsupported(
            "invalid map_storage_replace_value operand length",
        ));
    }
    let reg_bytes = &operands[..operands.len() - 2];
    let slot_size = operands[operands.len() - 2] as u64;
    let value_offset = operands[operands.len() - 1] as u64;
    if slot_size < 8 || slot_size % 8 != 0 || value_offset % 8 != 0 || value_offset + 8 > slot_size {
        return Err(LlvmLoweringError::unsupported(format!(
            "invalid map_storage_replace_value layout: slot_size={slot_size} value_offset={value_offset}"
        )));
    }
    let [dst_reg, entries_reg, cap_reg, index_reg, new_val_reg] =
        decode_canonical_regs::<5>(ctx, reg_bytes, "map_storage_replace_value")?;

    let entries = as_ptr(ctx, ctx.get_register(entries_reg.0)?, "mrp_entries")?;
    let cap = as_i64(ctx, ctx.get_register(cap_reg.0)?, "mrp_cap")?;
    let index = as_i64(ctx, ctx.get_register(index_reg.0)?, "mrp_index")?;
    let new_val = as_i64(ctx, ctx.get_register(new_val_reg.0)?, "mrp_new")?;

    let llvm = ctx.llvm_context();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = llvm.i8_type();
    let zero = i64_ty.const_zero();
    let max_cap = i64_ty.const_int((MAX_ALLOCATION_SIZE as u64) / slot_size, false);
    let slot_size_val = i64_ty.const_int(slot_size, false);
    let value_offset_val = i64_ty.const_int(value_offset, false);

    let cap_pos = ctx.builder().build_int_compare(IntPredicate::SGT, cap, zero, "mrp_cap_pos").or_llvm_err()?;
    let cap_ok = ctx.builder().build_int_compare(IntPredicate::SLE, cap, max_cap, "mrp_cap_ok").or_llvm_err()?;
    let idx_ge0 = ctx.builder().build_int_compare(IntPredicate::SGE, index, zero, "mrp_idx_ge0").or_llvm_err()?;
    let idx_lt = ctx.builder().build_int_compare(IntPredicate::SLT, index, cap, "mrp_idx_lt").or_llvm_err()?;
    let entries_i = ctx.builder().build_ptr_to_int(entries, i64_ty, "mrp_entries_i").or_llvm_err()?;
    let nonnull = ctx.builder().build_int_compare(IntPredicate::NE, entries_i, zero, "mrp_nonnull").or_llvm_err()?;
    let ok0 = ctx.builder().build_and(cap_pos, cap_ok, "mrp_ok0").or_llvm_err()?;
    let ok1 = ctx.builder().build_and(idx_ge0, idx_lt, "mrp_ok1").or_llvm_err()?;
    let ok2 = ctx.builder().build_and(ok0, ok1, "mrp_ok2").or_llvm_err()?;
    let all_ok = ctx.builder().build_and(ok2, nonnull, "mrp_ok").or_llvm_err()?;

    let function = ctx.function();
    let denied = llvm.append_basic_block(function, "mrp_denied");
    let swap_bb = llvm.append_basic_block(function, "mrp_swap");
    ctx.builder().build_conditional_branch(all_ok, swap_bb, denied).or_llvm_err()?;

    ctx.builder().position_at_end(denied);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(swap_bb);
    let slot_off = ctx.builder().build_int_mul(index, slot_size_val, "mrp_slot_off").or_llvm_err()?;
    let byte_off = ctx.builder().build_int_add(slot_off, value_offset_val, "mrp_byte_off").or_llvm_err()?;
    // SAFETY: bounds `0 <= index < cap`, `entries != null`, and `value_offset + 8 <= slot_size` checked above.
    let val_ptr = unsafe {
        ctx.builder()
            .build_in_bounds_gep(i8_ty, entries, &[byte_off], "mrp_val_ptr")
            .or_llvm_err()?
    };
    let old_val = ctx.builder().build_load(i64_ty, val_ptr, "mrp_old").or_llvm_err()?;
    old_val
        .as_instruction_value()
        .or_internal("missing map replace load")?
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    let store = ctx.builder().build_store(val_ptr, new_val).or_llvm_err()?;
    store
        .set_alignment(1)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    ctx.set_register(dst_reg.0, old_val);
    Ok(())
}

/// Lower `MemSubOpcode::ListFill` (0x3C, VBC 2.166):
/// `[list_reg, val_reg, count_reg]` — bulk-fill a freshly constructed empty
/// scalar List with `count` copies of `val`, preserving exact ListPush layout,
/// null/non-empty/negative-count trapping, and element-type metadata stamps (no libc).
pub(super) fn lower_list_fill<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
) -> Result<()> {
    let [list_reg, val_reg, count_reg] = decode_canonical_regs::<3>(ctx, operands, "list_fill")?;
    let recv_val = super::deref_marked_receiver(ctx, list_reg.0, "lf_recv")?;
    let list_ptr = as_ptr(ctx, recv_val, "lf_list_ptr")?;
    let value = ctx.get_register(val_reg.0)?;
    let count = as_i64(ctx, ctx.get_register(count_reg.0)?, "lf_count")?;

    let i64_ty = ctx.types().i64_type();
    let i8_ty = ctx.llvm_context().i8_type();
    let zero = i64_ty.const_zero();
    let one = i64_ty.const_int(1, false);
    let current_fn = ctx.function();
    let denied_bb = ctx.llvm_context().append_basic_block(current_fn, "lf_denied");
    let check_empty_bb = ctx.llvm_context().append_basic_block(current_fn, "lf_chk_empty");
    let hdr_bb = ctx.llvm_context().append_basic_block(current_fn, "lf_hdr");
    let body_bb = ctx.llvm_context().append_basic_block(current_fn, "lf_body");
    let done_bb = ctx.llvm_context().append_basic_block(current_fn, "lf_done");

    let non_null = ctx
        .builder()
        .build_is_not_null(list_ptr, "lf_non_null")
        .or_llvm_err()?;
    let count_nonneg = ctx
        .builder()
        .build_int_compare(IntPredicate::SGE, count, zero, "lf_nonneg")
        .or_llvm_err()?;
    let pre_ok = ctx
        .builder()
        .build_and(non_null, count_nonneg, "lf_pre_ok")
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(pre_ok, check_empty_bb, denied_bb)
        .or_llvm_err()?;

    ctx.builder().position_at_end(check_empty_bb);
    // SAFETY: list_ptr was verified non-null and points to a Verum List header.
    let len_slot = unsafe {
        ctx.builder()
            .build_in_bounds_gep(
                i8_ty,
                list_ptr,
                &[i64_ty.const_int(verum_common::layout::LIST_LEN_OFFSET, false)],
                "lf_len_slot",
            )
            .or_llvm_err()?
    };
    let cur_len = ctx
        .builder()
        .build_load(i64_ty, len_slot, "lf_cur_len")
        .or_llvm_err()?
        .into_int_value();
    let is_empty = ctx
        .builder()
        .build_int_compare(IntPredicate::EQ, cur_len, zero, "lf_is_empty")
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(is_empty, hdr_bb, denied_bb)
        .or_llvm_err()?;

    ctx.builder().position_at_end(denied_bb);
    control_hint::trap(ctx, false)?;

    ctx.builder().position_at_end(hdr_bb);
    let idx_phi = ctx.builder().build_phi(i64_ty, "lf_i").or_llvm_err()?;
    let idx = idx_phi.as_basic_value().into_int_value();
    let cond = ctx
        .builder()
        .build_int_compare(IntPredicate::SLT, idx, count, "lf_lt")
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(cond, body_bb, done_bb)
        .or_llvm_err()?;

    ctx.builder().position_at_end(body_bb);
    let runtime = super::RuntimeLowering::new(ctx.llvm_context());
    runtime.lower_list_push(ctx.builder(), ctx.get_module(), list_ptr, value)?;
    let next_idx = ctx
        .builder()
        .build_int_add(idx, one, "lf_next")
        .or_llvm_err()?;
    let latch_bb = ctx
        .builder()
        .get_insert_block()
        .or_internal("lower_list_fill: no latch block")?;
    ctx.builder().build_unconditional_branch(hdr_bb).or_llvm_err()?;
    idx_phi.add_incoming(&[(&zero, check_empty_bb), (&next_idx, latch_bb)]);

    ctx.builder().position_at_end(done_bb);
    if ctx.is_float_register(val_reg.0) || ctx.is_prescan_float_register(val_reg.0) {
        let type_args = vec![verum_vbc::types::TypeRef::Concrete(verum_vbc::types::TypeId::FLOAT)];
        ctx.set_generic_type_args(list_reg.0, type_args.clone());
        for src in ctx.refmut_chain(list_reg.0) {
            ctx.set_generic_type_args(src, type_args.clone());
        }
    }
    Ok(())
}
