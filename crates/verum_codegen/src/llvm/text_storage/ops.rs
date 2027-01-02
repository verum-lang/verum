//! Checked Text slice, prefix/suffix, and trim operations in pure LLVM IR.
//! No C/C++ shim and no libc calls: every check uses the descriptor's producer
//! receipt and allocates independent owned Text storage through `verum_text_alloc`.
use super::append;
use super::*;

fn panic_static<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    module: &Module<'ctx>,
    message: &str,
    global_name: &str,
) -> Result<()> {
    let bytes = message.as_bytes();
    let ptr_type = context.ptr_type(AddressSpace::default());
    let i64_type = context.i64_type();
    let i32_type = context.i32_type();
    let msg_ptr = if let Some(existing) = module.get_global(global_name) {
        existing.as_pointer_value()
    } else {
        let storage = context.const_string(bytes, true);
        let data = module.add_global(storage.get_type(), None, global_name);
        data.set_initializer(&storage);
        data.set_constant(true);
        data.set_linkage(Linkage::Private);
        data.set_unnamed_addr(true);
        data.as_pointer_value()
    };
    let panic_fn = get_or_declare_function(
        module,
        "verum_panic",
        context.void_type().fn_type(
            &[
                ptr_type.into(),
                i64_type.into(),
                ptr_type.into(),
                i32_type.into(),
            ],
            false,
        ),
    );
    builder
        .build_call(
            panic_fn,
            &[
                msg_ptr.into(),
                i64_type.const_int(bytes.len() as u64, false).into(),
                ptr_type.const_null().into(),
                i32_type.const_zero().into(),
            ],
            "",
        )
        .or_llvm_err()?;
    builder.build_unreachable().or_llvm_err()?;
    Ok(())
}

fn require_or_panic<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    module: &Module<'ctx>,
    cond: IntValue<'ctx>,
    ok_label: &str,
    message: &str,
    global_name: &str,
) -> Result<()> {
    let function = builder
        .get_insert_block()
        .or_internal("Text op check has no block")?
        .get_parent()
        .or_internal("Text op check has no function")?;
    let ok_bb = context.append_basic_block(function, ok_label);
    let fail_bb = context.append_basic_block(function, &format!("{ok_label}_panic"));
    builder
        .build_conditional_branch(cond, ok_bb, fail_bb)
        .or_llvm_err()?;
    builder.position_at_end(fail_bb);
    panic_static(context, builder, module, message, global_name)?;
    builder.position_at_end(ok_bb);
    Ok(())
}

fn materialize_subslice<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    module: &Module<'ctx>,
    src_bytes: PointerValue<'ctx>,
    start: IntValue<'ctx>,
    slice_len: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let function = builder
        .get_insert_block()
        .or_internal("Text materialize has no block")?
        .get_parent()
        .or_internal("Text materialize has no function")?;
    let text_alloc = get_or_declare_function(
        module,
        "verum_text_alloc",
        word.fn_type(&[ptr_ty.into(), word.into(), word.into()], false),
    );
    let empty_bb = context.append_basic_block(function, "text_sub_empty");
    let copy_bb = context.append_basic_block(function, "text_sub_copy");
    let done_bb = context.append_basic_block(function, "text_sub_done");
    let is_empty = builder
        .build_int_compare(IntPredicate::EQ, slice_len, word.const_zero(), "sub_empty")
        .or_llvm_err()?;
    builder
        .build_conditional_branch(is_empty, empty_bb, copy_bb)
        .or_llvm_err()?;

    builder.position_at_end(empty_bb);
    let empty_res = builder
        .build_call(
            text_alloc,
            &[
                ptr_ty.const_null().into(),
                word.const_zero().into(),
                word.const_zero().into(),
            ],
            "empty_text",
        )
        .or_llvm_err()?
        .basic_value_or("verum_text_alloc returned void")?
        .into_int_value();
    builder.build_unconditional_branch(done_bb).or_llvm_err()?;

    builder.position_at_end(copy_bb);
    let alloc_size = builder
        .build_int_add(slice_len, word.const_int(1, false), "sub_alloc_size")
        .or_llvm_err()?;
    let dst_buf = allocate_bytes(context, builder, module, alloc_size, "sub_buf")?;
    // SAFETY: caller validated `0 <= start <= start + slice_len <= src.len`.
    let src_at = unsafe {
        builder
            .build_in_bounds_gep(i8_ty, src_bytes, &[start], "src_at")
            .or_llvm_err()?
    };
    super::super::ffi::FfiLowering::new(context)
        .lower_memcpy(builder, module, dst_buf, src_at, slice_len)?;
    // SAFETY: `dst_buf` has `slice_len + 1` bytes.
    let term = unsafe {
        builder
            .build_in_bounds_gep(i8_ty, dst_buf, &[slice_len], "sub_term")
            .or_llvm_err()?
    };
    builder
        .build_store(term, i8_ty.const_zero())
        .or_llvm_err()?;
    let owned_res = builder
        .build_call(
            text_alloc,
            &[dst_buf.into(), slice_len.into(), slice_len.into()],
            "owned_sub_text",
        )
        .or_llvm_err()?
        .basic_value_or("verum_text_alloc returned void")?
        .into_int_value();
    let copy_end_bb = builder
        .get_insert_block()
        .or_internal("Text materialize copy end block missing")?;
    builder.build_unconditional_branch(done_bb).or_llvm_err()?;

    builder.position_at_end(done_bb);
    let phi = builder.build_phi(word, "text_sub_result").or_llvm_err()?;
    phi.add_incoming(&[(&empty_res, empty_bb), (&owned_res, copy_end_bb)]);
    Ok(phi.as_basic_value().into_int_value())
}

pub(in crate::llvm) fn define_slice<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let function = get_or_declare_function(
        module,
        "verum_text_slice_checked",
        word.fn_type(&[word.into(), word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    b.position_at_end(context.append_basic_block(function, "entry"));
    let text_val = function
        .get_nth_param(0)
        .or_internal("Text slice operand 0")?
        .into_int_value();
    let start = function
        .get_nth_param(1)
        .or_internal("Text slice operand 1")?
        .into_int_value();
    let end = function
        .get_nth_param(2)
        .or_internal("Text slice operand 2")?
        .into_int_value();

    let span = append::read(context, module, &b, text_val)?;
    let start_nonneg = b
        .build_int_compare(IntPredicate::SGE, start, word.const_zero(), "start_nonneg")
        .or_llvm_err()?;
    let start_in = b
        .build_int_compare(IntPredicate::SLE, start, span.len, "start_in")
        .or_llvm_err()?;
    let start_ok = b
        .build_and(start_nonneg, start_in, "start_bounds_ok")
        .or_llvm_err()?;
    require_or_panic(
        context,
        &b,
        module,
        start_ok,
        "start_bounds",
        "slice start out of bounds",
        "__verum_panic_text_slice_start_oob",
    )?;

    let end_ge = b
        .build_int_compare(IntPredicate::SGE, end, start, "end_ge_start")
        .or_llvm_err()?;
    let end_in = b
        .build_int_compare(IntPredicate::SLE, end, span.len, "end_in")
        .or_llvm_err()?;
    let end_ok = b
        .build_and(end_ge, end_in, "end_bounds_ok")
        .or_llvm_err()?;
    require_or_panic(
        context,
        &b,
        module,
        end_ok,
        "end_bounds",
        "slice end out of bounds",
        "__verum_panic_text_slice_end_oob",
    )?;

    // UTF-8 start boundary check: start == 0 || start == len || (bytes[start] & 0xC0) != 0x80
    let start_is_0 = b
        .build_int_compare(IntPredicate::EQ, start, word.const_zero(), "start_is_0")
        .or_llvm_err()?;
    let start_is_len = b
        .build_int_compare(IntPredicate::EQ, start, span.len, "start_is_len")
        .or_llvm_err()?;
    let start_edge = b
        .build_or(start_is_0, start_is_len, "start_edge")
        .or_llvm_err()?;
    let check_start_bb = context.append_basic_block(function, "check_start_utf8");
    let after_start_bb = context.append_basic_block(function, "after_start_utf8");
    b.build_conditional_branch(start_edge, after_start_bb, check_start_bb)
        .or_llvm_err()?;
    b.position_at_end(check_start_bb);
    // SAFETY: `0 < start < span.len`.
    let sb = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, span.bytes, &[start], "sb_ptr")
                    .or_llvm_err()?
            },
            "sb",
        )
        .or_llvm_err()?
        .into_int_value();
    let sb_masked = b
        .build_and(sb, i8_ty.const_int(0xC0, false), "sb_mask")
        .or_llvm_err()?;
    let sb_ok = b
        .build_int_compare(
            IntPredicate::NE,
            sb_masked,
            i8_ty.const_int(0x80, false),
            "sb_ok",
        )
        .or_llvm_err()?;
    require_or_panic(
        context,
        &b,
        module,
        sb_ok,
        "start_utf8_ok",
        "slice start not on UTF-8 boundary",
        "__verum_panic_text_slice_start_utf8",
    )?;
    b.build_unconditional_branch(after_start_bb).or_llvm_err()?;

    // UTF-8 end boundary check: end == len || (bytes[end] & 0xC0) != 0x80
    b.position_at_end(after_start_bb);
    let end_is_len = b
        .build_int_compare(IntPredicate::EQ, end, span.len, "end_is_len")
        .or_llvm_err()?;
    let check_end_bb = context.append_basic_block(function, "check_end_utf8");
    let after_end_bb = context.append_basic_block(function, "after_end_utf8");
    b.build_conditional_branch(end_is_len, after_end_bb, check_end_bb)
        .or_llvm_err()?;
    b.position_at_end(check_end_bb);
    // SAFETY: `0 <= end < span.len`.
    let eb = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, span.bytes, &[end], "eb_ptr")
                    .or_llvm_err()?
            },
            "eb",
        )
        .or_llvm_err()?
        .into_int_value();
    let eb_masked = b
        .build_and(eb, i8_ty.const_int(0xC0, false), "eb_mask")
        .or_llvm_err()?;
    let eb_ok = b
        .build_int_compare(
            IntPredicate::NE,
            eb_masked,
            i8_ty.const_int(0x80, false),
            "eb_ok",
        )
        .or_llvm_err()?;
    require_or_panic(
        context,
        &b,
        module,
        eb_ok,
        "end_utf8_ok",
        "slice end not on UTF-8 boundary",
        "__verum_panic_text_slice_end_utf8",
    )?;
    b.build_unconditional_branch(after_end_bb).or_llvm_err()?;

    b.position_at_end(after_end_bb);
    let slice_len = b.build_int_sub(end, start, "slice_len").or_llvm_err()?;
    let result = materialize_subslice(context, &b, module, span.bytes, start, slice_len)?;
    b.build_return(Some(&result)).or_llvm_err()?;
    Ok(function)
}

pub(in crate::llvm) fn define_affix<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    is_suffix: bool,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let name = if is_suffix {
        "verum_text_has_suffix"
    } else {
        "verum_text_has_prefix"
    };
    let function = get_or_declare_function(
        module,
        name,
        word.fn_type(&[word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    b.position_at_end(context.append_basic_block(function, "entry"));
    let hay_val = function
        .get_nth_param(0)
        .or_internal("Text affix operand 0")?
        .into_int_value();
    let affix_val = function
        .get_nth_param(1)
        .or_internal("Text affix operand 1")?
        .into_int_value();
    let hay = append::read(context, module, &b, hay_val)?;
    let affix = append::read(context, module, &b, affix_val)?;

    let ret_true = context.append_basic_block(function, "ret_true");
    let check_len = context.append_basic_block(function, "check_len");
    let ret_false = context.append_basic_block(function, "ret_false");
    let loop_prep = context.append_basic_block(function, "loop_prep");
    let loop_hdr = context.append_basic_block(function, "loop_hdr");
    let loop_body = context.append_basic_block(function, "loop_body");
    let loop_next = context.append_basic_block(function, "loop_next");

    let empty = b
        .build_int_compare(IntPredicate::EQ, affix.len, word.const_zero(), "affix_empty")
        .or_llvm_err()?;
    b.build_conditional_branch(empty, ret_true, check_len)
        .or_llvm_err()?;

    b.position_at_end(check_len);
    let too_long = b
        .build_int_compare(IntPredicate::UGT, affix.len, hay.len, "affix_too_long")
        .or_llvm_err()?;
    b.build_conditional_branch(too_long, ret_false, loop_prep)
        .or_llvm_err()?;

    b.position_at_end(loop_prep);
    let offset = if is_suffix {
        b.build_int_sub(hay.len, affix.len, "suffix_off")
            .or_llvm_err()?
    } else {
        word.const_zero()
    };
    b.build_unconditional_branch(loop_hdr).or_llvm_err()?;

    b.position_at_end(loop_hdr);
    let idx = b.build_phi(word, "idx").or_llvm_err()?;
    idx.add_incoming(&[(&word.const_zero(), loop_prep)]);
    let idx_val = idx.as_basic_value().into_int_value();
    let more = b
        .build_int_compare(IntPredicate::ULT, idx_val, affix.len, "more")
        .or_llvm_err()?;
    b.build_conditional_branch(more, loop_body, ret_true)
        .or_llvm_err()?;

    b.position_at_end(loop_body);
    let hay_idx = b
        .build_int_add(offset, idx_val, "hay_idx")
        .or_llvm_err()?;
    // SAFETY: `offset + idx_val < hay.len` and `idx_val < affix.len`.
    let hb = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, hay.bytes, &[hay_idx], "hb_ptr")
                    .or_llvm_err()?
            },
            "hb",
        )
        .or_llvm_err()?
        .into_int_value();
    let ab = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, affix.bytes, &[idx_val], "ab_ptr")
                    .or_llvm_err()?
            },
            "ab",
        )
        .or_llvm_err()?
        .into_int_value();
    let eq = b
        .build_int_compare(IntPredicate::EQ, hb, ab, "byte_eq")
        .or_llvm_err()?;
    b.build_conditional_branch(eq, loop_next, ret_false)
        .or_llvm_err()?;

    b.position_at_end(loop_next);
    let next_idx = b
        .build_int_add(idx_val, word.const_int(1, false), "next_idx")
        .or_llvm_err()?;
    idx.add_incoming(&[(&next_idx, loop_next)]);
    b.build_unconditional_branch(loop_hdr).or_llvm_err()?;

    b.position_at_end(ret_true);
    b.build_return(Some(&word.const_int(1, false)))
        .or_llvm_err()?;

    b.position_at_end(ret_false);
    b.build_return(Some(&word.const_zero())).or_llvm_err()?;

    Ok(function)
}

pub(in crate::llvm) fn define_trim<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let function = get_or_declare_function(
        module,
        "verum_text_trim_checked",
        word.fn_type(&[word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    b.position_at_end(context.append_basic_block(function, "entry"));
    let text_val = function
        .get_nth_param(0)
        .or_internal("Text trim operand 0")?
        .into_int_value();
    let mode = function
        .get_nth_param(1)
        .or_internal("Text trim operand 1")?
        .into_int_value();
    // Every path through the trim loops reuses the same three words, even at O0.
    let start_slot = b.build_alloca(word, "trim_start").or_llvm_err()?;
    let end_slot = b.build_alloca(word, "trim_end").or_llvm_err()?;
    let scan_slot = b.build_alloca(word, "utf8_scan").or_llvm_err()?;
    let span = append::read(context, module, &b, text_val)?;

    let valid_mode = b
        .build_int_compare(IntPredicate::ULE, mode, word.const_int(2, false), "mode_ok")
        .or_llvm_err()?;
    require(context, &b, module, valid_mode, "trim_mode_accepted")?;

    b.build_store(start_slot, word.const_zero()).or_llvm_err()?;
    b.build_store(end_slot, span.len).or_llvm_err()?;

    // Leading trim when mode == 0 || mode == 1 (ASCII: 32, 9, 10, 13, 12).
    let do_lead = b
        .build_int_compare(IntPredicate::NE, mode, word.const_int(2, false), "do_lead")
        .or_llvm_err()?;
    let lead_hdr = context.append_basic_block(function, "lead_hdr");
    let lead_body = context.append_basic_block(function, "lead_body");
    let lead_inc = context.append_basic_block(function, "lead_inc");
    let after_lead = context.append_basic_block(function, "after_lead");
    b.build_conditional_branch(do_lead, lead_hdr, after_lead)
        .or_llvm_err()?;

    b.position_at_end(lead_hdr);
    let s_cur = b
        .build_load(word, start_slot, "s_cur")
        .or_llvm_err()?
        .into_int_value();
    let s_more = b
        .build_int_compare(IntPredicate::ULT, s_cur, span.len, "s_more")
        .or_llvm_err()?;
    b.build_conditional_branch(s_more, lead_body, after_lead)
        .or_llvm_err()?;

    b.position_at_end(lead_body);
    // SAFETY: `s_cur < span.len`.
    let lb = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, span.bytes, &[s_cur], "lb_ptr")
                    .or_llvm_err()?
            },
            "lb",
        )
        .or_llvm_err()?
        .into_int_value();
    let mut is_lead_ws = context.bool_type().const_zero();
    for ws_byte in [32u64, 9, 10, 13, 12] {
        let m = b
            .build_int_compare(IntPredicate::EQ, lb, i8_ty.const_int(ws_byte, false), "lws")
            .or_llvm_err()?;
        is_lead_ws = b.build_or(is_lead_ws, m, "lws_or").or_llvm_err()?;
    }
    b.build_conditional_branch(is_lead_ws, lead_inc, after_lead)
        .or_llvm_err()?;

    b.position_at_end(lead_inc);
    let s_next = b
        .build_int_add(s_cur, word.const_int(1, false), "s_next")
        .or_llvm_err()?;
    b.build_store(start_slot, s_next).or_llvm_err()?;
    b.build_unconditional_branch(lead_hdr).or_llvm_err()?;

    // Trailing trim when mode == 0 || mode == 2 (ASCII 9..=13, 32 + Unicode White_Space).
    b.position_at_end(after_lead);
    let start_final = b
        .build_load(word, start_slot, "start_final")
        .or_llvm_err()?
        .into_int_value();
    let do_trail = b
        .build_int_compare(IntPredicate::NE, mode, word.const_int(1, false), "do_trail")
        .or_llvm_err()?;
    let trail_hdr = context.append_basic_block(function, "trail_hdr");
    let trail_body = context.append_basic_block(function, "trail_body");
    let trail_ascii = context.append_basic_block(function, "trail_ascii");
    let trail_dec_one = context.append_basic_block(function, "trail_dec_one");
    let trail_utf8 = context.append_basic_block(function, "trail_utf8");
    let trail_back_hdr = context.append_basic_block(function, "trail_back_hdr");
    let trail_back_check = context.append_basic_block(function, "trail_back_check");
    let trail_back_dec = context.append_basic_block(function, "trail_back_dec");
    let trail_decode = context.append_basic_block(function, "trail_decode");
    let trail_len2 = context.append_basic_block(function, "trail_len2");
    let trail_len3 = context.append_basic_block(function, "trail_len3");
    let trail_check_cp = context.append_basic_block(function, "trail_check_cp");
    let trail_commit = context.append_basic_block(function, "trail_commit");
    let finish = context.append_basic_block(function, "trim_finish");
    b.build_conditional_branch(do_trail, trail_hdr, finish)
        .or_llvm_err()?;

    b.position_at_end(trail_hdr);
    let e_cur = b
        .build_load(word, end_slot, "e_cur")
        .or_llvm_err()?
        .into_int_value();
    let e_more = b
        .build_int_compare(IntPredicate::UGT, e_cur, start_final, "e_more")
        .or_llvm_err()?;
    b.build_conditional_branch(e_more, trail_body, finish)
        .or_llvm_err()?;

    b.position_at_end(trail_body);
    let e_prev = b
        .build_int_sub(e_cur, word.const_int(1, false), "e_prev")
        .or_llvm_err()?;
    // SAFETY: `start_final <= e_prev < span.len`.
    let tb = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, span.bytes, &[e_prev], "tb_ptr")
                    .or_llvm_err()?
            },
            "tb",
        )
        .or_llvm_err()?
        .into_int_value();
    let is_ascii = b
        .build_int_compare(IntPredicate::ULT, tb, i8_ty.const_int(128, false), "is_ascii")
        .or_llvm_err()?;
    b.build_conditional_branch(is_ascii, trail_ascii, trail_utf8)
        .or_llvm_err()?;

    b.position_at_end(trail_ascii);
    let is_sp = b
        .build_int_compare(IntPredicate::EQ, tb, i8_ty.const_int(32, false), "t_sp")
        .or_llvm_err()?;
    let ge9 = b
        .build_int_compare(IntPredicate::UGE, tb, i8_ty.const_int(9, false), "t_ge9")
        .or_llvm_err()?;
    let le13 = b
        .build_int_compare(IntPredicate::ULE, tb, i8_ty.const_int(13, false), "t_le13")
        .or_llvm_err()?;
    let ctl_ws = b.build_and(ge9, le13, "t_ctl_ws").or_llvm_err()?;
    let ascii_ws = b.build_or(is_sp, ctl_ws, "t_ascii_ws").or_llvm_err()?;
    b.build_conditional_branch(ascii_ws, trail_dec_one, finish)
        .or_llvm_err()?;

    b.position_at_end(trail_dec_one);
    b.build_store(end_slot, e_prev).or_llvm_err()?;
    b.build_unconditional_branch(trail_hdr).or_llvm_err()?;

    // Walk backward from `e_prev` to find UTF-8 lead byte.
    b.position_at_end(trail_utf8);
    b.build_store(scan_slot, e_prev).or_llvm_err()?;
    b.build_unconditional_branch(trail_back_hdr).or_llvm_err()?;

    b.position_at_end(trail_back_hdr);
    let scan = b
        .build_load(word, scan_slot, "scan")
        .or_llvm_err()?
        .into_int_value();
    let can_back = b
        .build_int_compare(IntPredicate::UGT, scan, start_final, "can_back")
        .or_llvm_err()?;
    b.build_conditional_branch(can_back, trail_back_check, trail_decode)
        .or_llvm_err()?;

    b.position_at_end(trail_back_check);
    let scan_b = b
        .build_load(
            i8_ty,
            unsafe {
                b.build_in_bounds_gep(i8_ty, span.bytes, &[scan], "scan_ptr")
                    .or_llvm_err()?
            },
            "scan_b",
        )
        .or_llvm_err()?
        .into_int_value();
    let cont_mask = b
        .build_and(scan_b, i8_ty.const_int(0xC0, false), "cont_mask")
        .or_llvm_err()?;
    let is_cont = b
        .build_int_compare(
            IntPredicate::EQ,
            cont_mask,
            i8_ty.const_int(0x80, false),
            "is_cont",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(is_cont, trail_back_dec, trail_decode)
        .or_llvm_err()?;

    b.position_at_end(trail_back_dec);
    let scan_prev = b
        .build_int_sub(scan, word.const_int(1, false), "scan_prev")
        .or_llvm_err()?;
    b.build_store(scan_slot, scan_prev).or_llvm_err()?;
    b.build_unconditional_branch(trail_back_hdr).or_llvm_err()?;

    // All non-ASCII Unicode White_Space scalars are 2-byte or 3-byte UTF-8.
    b.position_at_end(trail_decode);
    let scalar_start = b
        .build_load(word, scan_slot, "scalar_start")
        .or_llvm_err()?
        .into_int_value();
    let scalar_len = b
        .build_int_sub(e_cur, scalar_start, "scalar_len")
        .or_llvm_err()?;
    b.build_switch(
        scalar_len,
        finish,
        &[
            (word.const_int(2, false), trail_len2),
            (word.const_int(3, false), trail_len3),
        ],
    )
    .or_llvm_err()?;

    let load_u8_zext = |bb_b: &Builder<'ctx>, base: IntValue<'ctx>, off: u64| -> Result<IntValue<'ctx>> {
        let idx = bb_b
            .build_int_add(base, word.const_int(off, false), "u8_idx")
            .or_llvm_err()?;
        let byte = bb_b
            .build_load(
                i8_ty,
                unsafe {
                    bb_b.build_in_bounds_gep(i8_ty, span.bytes, &[idx], "u8_ptr")
                        .or_llvm_err()?
                },
                "u8_val",
            )
            .or_llvm_err()?
            .into_int_value();
        bb_b.build_int_z_extend(byte, word, "u8_w").or_llvm_err()
    };

    b.position_at_end(trail_len2);
    let b0_2 = load_u8_zext(&b, scalar_start, 0)?;
    let b1_2 = load_u8_zext(&b, scalar_start, 1)?;
    let hi2 = b
        .build_left_shift(
            b.build_and(b0_2, word.const_int(0x1F, false), "b0_2_m")
                .or_llvm_err()?,
            word.const_int(6, false),
            "hi2",
        )
        .or_llvm_err()?;
    let lo2 = b
        .build_and(b1_2, word.const_int(0x3F, false), "lo2")
        .or_llvm_err()?;
    let cp2 = b.build_or(hi2, lo2, "cp2").or_llvm_err()?;
    b.build_unconditional_branch(trail_check_cp).or_llvm_err()?;

    b.position_at_end(trail_len3);
    let b0_3 = load_u8_zext(&b, scalar_start, 0)?;
    let b1_3 = load_u8_zext(&b, scalar_start, 1)?;
    let b2_3 = load_u8_zext(&b, scalar_start, 2)?;
    let hi3 = b
        .build_left_shift(
            b.build_and(b0_3, word.const_int(0x0F, false), "b0_3_m")
                .or_llvm_err()?,
            word.const_int(12, false),
            "hi3",
        )
        .or_llvm_err()?;
    let mid3 = b
        .build_left_shift(
            b.build_and(b1_3, word.const_int(0x3F, false), "b1_3_m")
                .or_llvm_err()?,
            word.const_int(6, false),
            "mid3",
        )
        .or_llvm_err()?;
    let lo3 = b
        .build_and(b2_3, word.const_int(0x3F, false), "lo3")
        .or_llvm_err()?;
    let cp3 = b
        .build_or(b.build_or(hi3, mid3, "cp3_hm").or_llvm_err()?, lo3, "cp3")
        .or_llvm_err()?;
    b.build_unconditional_branch(trail_check_cp).or_llvm_err()?;

    b.position_at_end(trail_check_cp);
    let cp_phi = b.build_phi(word, "cp").or_llvm_err()?;
    cp_phi.add_incoming(&[(&cp2, trail_len2), (&cp3, trail_len3)]);
    let cp = cp_phi.as_basic_value().into_int_value();
    let mut is_uni_ws = context.bool_type().const_zero();
    for exact in [0x85u64, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000] {
        let eq = b
            .build_int_compare(IntPredicate::EQ, cp, word.const_int(exact, false), "uws")
            .or_llvm_err()?;
        is_uni_ws = b.build_or(is_uni_ws, eq, "uws_or").or_llvm_err()?;
    }
    let ge_2000 = b
        .build_int_compare(IntPredicate::UGE, cp, word.const_int(0x2000, false), "ge2k")
        .or_llvm_err()?;
    let le_200a = b
        .build_int_compare(IntPredicate::ULE, cp, word.const_int(0x200A, false), "le2ka")
        .or_llvm_err()?;
    let in_2000 = b.build_and(ge_2000, le_200a, "in2k").or_llvm_err()?;
    is_uni_ws = b.build_or(is_uni_ws, in_2000, "is_uni_ws").or_llvm_err()?;
    b.build_conditional_branch(is_uni_ws, trail_commit, finish)
        .or_llvm_err()?;

    b.position_at_end(trail_commit);
    b.build_store(end_slot, scalar_start).or_llvm_err()?;
    b.build_unconditional_branch(trail_hdr).or_llvm_err()?;

    b.position_at_end(finish);
    let end_final = b
        .build_load(word, end_slot, "end_final")
        .or_llvm_err()?
        .into_int_value();
    let trim_len = b
        .build_int_sub(end_final, start_final, "trim_len")
        .or_llvm_err()?;
    let result = materialize_subslice(context, &b, module, span.bytes, start_final, trim_len)?;
    b.build_return(Some(&result)).or_llvm_err()?;
    Ok(function)
}
