//! Checked Text split and FxHash operations in pure LLVM IR (T6610).
//! No C/C++ shim and no libc calls: every check validates the producer receipt
//! via `append::read` and allocates independent owned Text/List storage through
//! `verum_text_alloc` and `RuntimeLowering::lower_new_list_storage`.
use super::append;
use super::*;
use super::super::runtime::{LIST_LEN_OFFSET, LIST_PTR_OFFSET, RuntimeLowering};

const FXHASH_SEED: u64 = 0x517cc1b727220a95;

fn materialize_owned_slice<'ctx>(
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
        .or_internal("Text split materialize has no block")?
        .get_parent()
        .or_internal("Text split materialize has no function")?;
    let text_alloc = get_or_declare_function(
        module,
        "verum_text_alloc",
        word.fn_type(&[ptr_ty.into(), word.into(), word.into()], false),
    );
    let empty_bb = context.append_basic_block(function, "split_sub_empty");
    let copy_bb = context.append_basic_block(function, "split_sub_copy");
    let done_bb = context.append_basic_block(function, "split_sub_done");
    let is_empty = builder
        .build_int_compare(IntPredicate::EQ, slice_len, word.const_zero(), "split_sub_empty_cmp")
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
            "split_empty_text",
        )
        .or_llvm_err()?
        .basic_value_or("verum_text_alloc returned void")?
        .into_int_value();
    let empty_end_bb = builder
        .get_insert_block()
        .or_internal("empty split block missing")?;
    builder.build_unconditional_branch(done_bb).or_llvm_err()?;

    builder.position_at_end(copy_bb);
    let alloc_size = builder
        .build_int_add(slice_len, word.const_int(1, false), "split_alloc_size")
        .or_llvm_err()?;
    let dst_buf = allocate_bytes(context, builder, module, alloc_size, "split_buf")?;
    // SAFETY: caller verified `0 <= start <= start + slice_len <= hay.len`.
    let src_at = unsafe {
        builder
            .build_in_bounds_gep(i8_ty, src_bytes, &[start], "split_src_at")
            .or_llvm_err()?
    };
    super::super::ffi::FfiLowering::new(context)
        .lower_memcpy(builder, module, dst_buf, src_at, slice_len)?;
    // SAFETY: `dst_buf` has `slice_len + 1` bytes.
    let term = unsafe {
        builder
            .build_in_bounds_gep(i8_ty, dst_buf, &[slice_len], "split_term")
            .or_llvm_err()?
    };
    builder.build_store(term, i8_ty.const_zero()).or_llvm_err()?;
    let owned_res = builder
        .build_call(
            text_alloc,
            &[dst_buf.into(), slice_len.into(), slice_len.into()],
            "split_owned_text",
        )
        .or_llvm_err()?
        .basic_value_or("verum_text_alloc returned void")?
        .into_int_value();
    let copy_end_bb = builder
        .get_insert_block()
        .or_internal("copy split block missing")?;
    builder.build_unconditional_branch(done_bb).or_llvm_err()?;

    builder.position_at_end(done_bb);
    let phi = builder.build_phi(word, "split_text_res").or_llvm_err()?;
    phi.add_incoming(&[(&empty_res, empty_end_bb), (&owned_res, copy_end_bb)]);
    Ok(phi.as_basic_value().into_int_value())
}

/// Pure LLVM IR `i64 @verum_text_fxhash(i64 %text_desc)`.
/// Folds the validated Text byte span with canonical FxHash (seed 0, rotate_left 5,
/// multiply by `0x517cc1b727220a95`). Zero heap allocation, zero libc.
pub(in crate::llvm) fn define_fxhash<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let function = get_or_declare_function(
        module,
        "verum_text_fxhash",
        word.fn_type(&[word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    let entry = context.append_basic_block(function, "entry");
    b.position_at_end(entry);
    let text_arg = function
        .get_nth_param(0)
        .or_internal("text_fxhash arg")?
        .into_int_value();
    let span = append::read(context, module, &b, text_arg)?;
    let preheader = b.get_insert_block().or_internal("fxhash preheader")?;

    let loop_bb = context.append_basic_block(function, "fxhash_loop");
    let body_bb = context.append_basic_block(function, "fxhash_body");
    let done_bb = context.append_basic_block(function, "fxhash_done");
    b.build_unconditional_branch(loop_bb).or_llvm_err()?;

    b.position_at_end(loop_bb);
    let idx_phi = b.build_phi(word, "idx").or_llvm_err()?;
    let hash_phi = b.build_phi(word, "hash").or_llvm_err()?;
    let idx = idx_phi.as_basic_value().into_int_value();
    let hash = hash_phi.as_basic_value().into_int_value();
    let cont = b
        .build_int_compare(IntPredicate::ULT, idx, span.len, "fxhash_cont")
        .or_llvm_err()?;
    b.build_conditional_branch(cont, body_bb, done_bb)
        .or_llvm_err()?;

    b.position_at_end(body_bb);
    // SAFETY: `idx < span.len` verified above.
    let byte_ptr = unsafe {
        b.build_in_bounds_gep(i8_ty, span.bytes, &[idx], "byte_ptr")
            .or_llvm_err()?
    };
    let byte_val = b
        .build_load(i8_ty, byte_ptr, "byte")
        .or_llvm_err()?
        .into_int_value();
    let byte_i64 = b
        .build_int_z_extend(byte_val, word, "byte_i64")
        .or_llvm_err()?;
    let shl5 = b
        .build_left_shift(hash, word.const_int(5, false), "shl5")
        .or_llvm_err()?;
    let shr59 = b
        .build_right_shift(hash, word.const_int(59, false), false, "shr59")
        .or_llvm_err()?;
    let rot5 = b.build_or(shl5, shr59, "rot5").or_llvm_err()?;
    let xored = b.build_xor(rot5, byte_i64, "xored").or_llvm_err()?;
    let next_hash = b
        .build_int_mul(xored, word.const_int(FXHASH_SEED, false), "next_hash")
        .or_llvm_err()?;
    let next_idx = b
        .build_int_add(idx, word.const_int(1, false), "next_idx")
        .or_llvm_err()?;
    b.build_unconditional_branch(loop_bb).or_llvm_err()?;

    let zero = word.const_zero();
    idx_phi.add_incoming(&[(&zero, preheader), (&next_idx, body_bb)]);
    hash_phi.add_incoming(&[(&zero, preheader), (&next_hash, body_bb)]);

    b.position_at_end(done_bb);
    b.build_return(Some(&hash)).or_llvm_err()?;
    Ok(function)
}

/// Pure LLVM IR `ptr @verum_text_split_checked(i64 %text_desc, i64 %sep_desc)`.
/// Splits a validated Text by a validated delimiter into an owned canonical
/// `List<Text>`, preserving empty fields and non-overlapping matches.
pub(in crate::llvm) fn define_split<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let ptr_ty = context.ptr_type(AddressSpace::default());
    let function = get_or_declare_function(
        module,
        "verum_text_split_checked",
        ptr_ty.fn_type(&[word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    let entry = context.append_basic_block(function, "entry");
    b.position_at_end(entry);

    let text_arg = function
        .get_nth_param(0)
        .or_internal("text_split text")?
        .into_int_value();
    let sep_arg = function
        .get_nth_param(1)
        .or_internal("text_split sep")?
        .into_int_value();
    let hay = append::read(context, module, &b, text_arg)?;
    let sep = append::read(context, module, &b, sep_arg)?;

    let zero = word.const_zero();
    let one = word.const_int(1, false);
    let rt = RuntimeLowering::new(context);

    // Fast path: empty separator or separator longer than haystack -> 1-element list `[copy(text)]`.
    let sep_empty = b
        .build_int_compare(IntPredicate::EQ, sep.len, zero, "sep_empty")
        .or_llvm_err()?;
    let sep_longer = b
        .build_int_compare(IntPredicate::UGT, sep.len, hay.len, "sep_longer")
        .or_llvm_err()?;
    let single_part = b.build_or(sep_empty, sep_longer, "single_part").or_llvm_err()?;

    let single_bb = context.append_basic_block(function, "split_single");
    let multi_bb = context.append_basic_block(function, "split_multi");
    b.build_conditional_branch(single_part, single_bb, multi_bb)
        .or_llvm_err()?;

    // === Single-part return ===
    b.position_at_end(single_bb);
    let single_list = rt.lower_new_list_storage(&b, module, one, verum_vbc::types::TypeId::LIST)?;
    let single_len_ptr = rt.list_field_address(&b, single_list, LIST_LEN_OFFSET, "single_len_ptr")?;
    b.build_store(single_len_ptr, one).or_llvm_err()?;
    let single_data_ptr = rt.list_field_address(&b, single_list, LIST_PTR_OFFSET, "single_data_ptr")?;
    let single_data = b
        .build_load(ptr_ty, single_data_ptr, "single_data")
        .or_llvm_err()?
        .into_pointer_value();
    let whole_copy = materialize_owned_slice(context, &b, module, hay.bytes, zero, hay.len)?;
    b.build_store(single_data, whole_copy).or_llvm_err()?;
    b.build_return(Some(&single_list)).or_llvm_err()?;

    // === General non-overlapping scan (1 <= sep.len <= hay.len) ===
    b.position_at_end(multi_bb);
    let last_start = b.build_int_sub(hay.len, sep.len, "last_start").or_llvm_err()?;
    let multi_end = b.get_insert_block().or_internal("split multi block")?;

    // Pass 1: count non-overlapping matches -> exact `part_count = matches + 1`.
    let c_outer = context.append_basic_block(function, "count_outer");
    let c_inner = context.append_basic_block(function, "count_inner");
    let c_cmp = context.append_basic_block(function, "count_cmp");
    let c_match = context.append_basic_block(function, "count_match");
    let c_nomatch = context.append_basic_block(function, "count_nomatch");
    let alloc_bb = context.append_basic_block(function, "split_alloc");
    b.build_unconditional_branch(c_outer).or_llvm_err()?;

    b.position_at_end(c_outer);
    let c_pos_phi = b.build_phi(word, "c_pos").or_llvm_err()?;
    let c_cnt_phi = b.build_phi(word, "c_cnt").or_llvm_err()?;
    let c_pos = c_pos_phi.as_basic_value().into_int_value();
    let c_cnt = c_cnt_phi.as_basic_value().into_int_value();
    let c_in_bounds = b
        .build_int_compare(IntPredicate::ULE, c_pos, last_start, "c_in_bounds")
        .or_llvm_err()?;
    b.build_conditional_branch(c_in_bounds, c_inner, alloc_bb)
        .or_llvm_err()?;

    b.position_at_end(c_inner);
    let c_k_phi = b.build_phi(word, "c_k").or_llvm_err()?;
    let c_k = c_k_phi.as_basic_value().into_int_value();
    let c_k_done = b
        .build_int_compare(IntPredicate::EQ, c_k, sep.len, "c_k_done")
        .or_llvm_err()?;
    b.build_conditional_branch(c_k_done, c_match, c_cmp)
        .or_llvm_err()?;

    b.position_at_end(c_cmp);
    let c_h_idx = b.build_int_add(c_pos, c_k, "c_h_idx").or_llvm_err()?;
    let c_hb = unsafe {
        b.build_load(
            i8_ty,
            b.build_in_bounds_gep(i8_ty, hay.bytes, &[c_h_idx], "c_hp")
                .or_llvm_err()?,
            "c_hb",
        )
        .or_llvm_err()?
        .into_int_value()
    };
    let c_sb = unsafe {
        b.build_load(
            i8_ty,
            b.build_in_bounds_gep(i8_ty, sep.bytes, &[c_k], "c_sp")
                .or_llvm_err()?,
            "c_sb",
        )
        .or_llvm_err()?
        .into_int_value()
    };
    let c_eq = b
        .build_int_compare(IntPredicate::EQ, c_hb, c_sb, "c_eq")
        .or_llvm_err()?;
    let c_k_next = b.build_int_add(c_k, one, "c_k_next").or_llvm_err()?;
    b.build_conditional_branch(c_eq, c_inner, c_nomatch)
        .or_llvm_err()?;
    c_k_phi.add_incoming(&[(&zero, c_outer), (&c_k_next, c_cmp)]);

    b.position_at_end(c_match);
    let c_pos_match = b.build_int_add(c_pos, sep.len, "c_pos_match").or_llvm_err()?;
    let c_cnt_match = b.build_int_add(c_cnt, one, "c_cnt_match").or_llvm_err()?;
    b.build_unconditional_branch(c_outer).or_llvm_err()?;

    b.position_at_end(c_nomatch);
    let c_pos_step = b.build_int_add(c_pos, one, "c_pos_step").or_llvm_err()?;
    b.build_unconditional_branch(c_outer).or_llvm_err()?;

    c_pos_phi.add_incoming(&[
        (&zero, multi_end),
        (&c_pos_match, c_match),
        (&c_pos_step, c_nomatch),
    ]);
    c_cnt_phi.add_incoming(&[
        (&zero, multi_end),
        (&c_cnt_match, c_match),
        (&c_cnt, c_nomatch),
    ]);

    // Allocate exact List<Text> of length `part_count = c_cnt + 1`.
    b.position_at_end(alloc_bb);
    let part_count = b.build_int_add(c_cnt, one, "part_count").or_llvm_err()?;
    let list_owner =
        rt.lower_new_list_storage(&b, module, part_count, verum_vbc::types::TypeId::LIST)?;
    let list_len_ptr = rt.list_field_address(&b, list_owner, LIST_LEN_OFFSET, "list_len_ptr")?;
    b.build_store(list_len_ptr, part_count).or_llvm_err()?;
    let list_data_ptr = rt.list_field_address(&b, list_owner, LIST_PTR_OFFSET, "list_data_ptr")?;
    let list_data = b
        .build_load(ptr_ty, list_data_ptr, "list_data")
        .or_llvm_err()?
        .into_pointer_value();
    let alloc_end_bb = b.get_insert_block().or_internal("split alloc end")?;

    // Pass 2: materialize each segment directly into `list_data[out_idx]`.
    let f_outer = context.append_basic_block(function, "fill_outer");
    let f_inner = context.append_basic_block(function, "fill_inner");
    let f_cmp = context.append_basic_block(function, "fill_cmp");
    let f_match = context.append_basic_block(function, "fill_match");
    let f_nomatch = context.append_basic_block(function, "fill_nomatch");
    let f_tail = context.append_basic_block(function, "fill_tail");
    b.build_unconditional_branch(f_outer).or_llvm_err()?;

    b.position_at_end(f_outer);
    let f_start_phi = b.build_phi(word, "f_start").or_llvm_err()?;
    let f_pos_phi = b.build_phi(word, "f_pos").or_llvm_err()?;
    let f_out_phi = b.build_phi(word, "f_out").or_llvm_err()?;
    let f_start = f_start_phi.as_basic_value().into_int_value();
    let f_pos = f_pos_phi.as_basic_value().into_int_value();
    let f_out = f_out_phi.as_basic_value().into_int_value();
    let f_in_bounds = b
        .build_int_compare(IntPredicate::ULE, f_pos, last_start, "f_in_bounds")
        .or_llvm_err()?;
    b.build_conditional_branch(f_in_bounds, f_inner, f_tail)
        .or_llvm_err()?;

    b.position_at_end(f_inner);
    let f_k_phi = b.build_phi(word, "f_k").or_llvm_err()?;
    let f_k = f_k_phi.as_basic_value().into_int_value();
    let f_k_done = b
        .build_int_compare(IntPredicate::EQ, f_k, sep.len, "f_k_done")
        .or_llvm_err()?;
    b.build_conditional_branch(f_k_done, f_match, f_cmp)
        .or_llvm_err()?;

    b.position_at_end(f_cmp);
    let f_h_idx = b.build_int_add(f_pos, f_k, "f_h_idx").or_llvm_err()?;
    let f_hb = unsafe {
        b.build_load(
            i8_ty,
            b.build_in_bounds_gep(i8_ty, hay.bytes, &[f_h_idx], "f_hp")
                .or_llvm_err()?,
            "f_hb",
        )
        .or_llvm_err()?
        .into_int_value()
    };
    let f_sb = unsafe {
        b.build_load(
            i8_ty,
            b.build_in_bounds_gep(i8_ty, sep.bytes, &[f_k], "f_sp")
                .or_llvm_err()?,
            "f_sb",
        )
        .or_llvm_err()?
        .into_int_value()
    };
    let f_eq = b
        .build_int_compare(IntPredicate::EQ, f_hb, f_sb, "f_eq")
        .or_llvm_err()?;
    let f_k_next = b.build_int_add(f_k, one, "f_k_next").or_llvm_err()?;
    b.build_conditional_branch(f_eq, f_inner, f_nomatch)
        .or_llvm_err()?;
    f_k_phi.add_incoming(&[(&zero, f_outer), (&f_k_next, f_cmp)]);

    b.position_at_end(f_match);
    let seg_len = b.build_int_sub(f_pos, f_start, "seg_len").or_llvm_err()?;
    let seg_text = materialize_owned_slice(context, &b, module, hay.bytes, f_start, seg_len)?;
    // SAFETY: Pass 1 counted exact matches, so `f_out < part_count`.
    let slot_ptr = unsafe {
        b.build_in_bounds_gep(word, list_data, &[f_out], "slot_ptr")
            .or_llvm_err()?
    };
    b.build_store(slot_ptr, seg_text).or_llvm_err()?;
    let f_next_pos = b.build_int_add(f_pos, sep.len, "f_next_pos").or_llvm_err()?;
    let f_next_out = b.build_int_add(f_out, one, "f_next_out").or_llvm_err()?;
    let f_match_end = b.get_insert_block().or_internal("fill match end")?;
    b.build_unconditional_branch(f_outer).or_llvm_err()?;

    b.position_at_end(f_nomatch);
    let f_step_pos = b.build_int_add(f_pos, one, "f_step_pos").or_llvm_err()?;
    b.build_unconditional_branch(f_outer).or_llvm_err()?;

    f_start_phi.add_incoming(&[
        (&zero, alloc_end_bb),
        (&f_next_pos, f_match_end),
        (&f_start, f_nomatch),
    ]);
    f_pos_phi.add_incoming(&[
        (&zero, alloc_end_bb),
        (&f_next_pos, f_match_end),
        (&f_step_pos, f_nomatch),
    ]);
    f_out_phi.add_incoming(&[
        (&zero, alloc_end_bb),
        (&f_next_out, f_match_end),
        (&f_out, f_nomatch),
    ]);

    // Final trailing segment `[f_start .. hay.len)`.
    b.position_at_end(f_tail);
    let tail_len = b.build_int_sub(hay.len, f_start, "tail_len").or_llvm_err()?;
    let tail_text = materialize_owned_slice(context, &b, module, hay.bytes, f_start, tail_len)?;
    // SAFETY: Pass 1 reserved `c_cnt + 1` slots, so `f_out == c_cnt < part_count`.
    let tail_slot = unsafe {
        b.build_in_bounds_gep(word, list_data, &[f_out], "tail_slot")
            .or_llvm_err()?
    };
    b.build_store(tail_slot, tail_text).or_llvm_err()?;
    b.build_return(Some(&list_owner)).or_llvm_err()?;
    Ok(function)
}

/// Pure LLVM IR `i64 @verum_text_eq_checked(i64 %lhs_desc, i64 %rhs_desc)`.
/// Returns `1` iff both validated Texts have identical byte length and identical
/// bytes (NUL-safe, zero libc/C shims, constant stack).
pub(in crate::llvm) fn define_eq<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let function = get_or_declare_function(
        module,
        "verum_text_eq_checked",
        word.fn_type(&[word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    let entry = context.append_basic_block(function, "entry");
    b.position_at_end(entry);

    let lhs_arg = function
        .get_nth_param(0)
        .or_internal("text_eq lhs")?
        .into_int_value();
    let rhs_arg = function
        .get_nth_param(1)
        .or_internal("text_eq rhs")?
        .into_int_value();
    let lhs = append::read(context, module, &b, lhs_arg)?;
    let rhs = append::read(context, module, &b, rhs_arg)?;

    let zero = word.const_zero();
    let one = word.const_int(1, false);
    let len_eq = b
        .build_int_compare(IntPredicate::EQ, lhs.len, rhs.len, "len_eq")
        .or_llvm_err()?;
    let preheader = b.get_insert_block().or_internal("eq preheader")?;
    let loop_bb = context.append_basic_block(function, "eq_loop");
    let body_bb = context.append_basic_block(function, "eq_body");
    let ret_true = context.append_basic_block(function, "eq_true");
    let ret_false = context.append_basic_block(function, "eq_false");
    b.build_conditional_branch(len_eq, loop_bb, ret_false)
        .or_llvm_err()?;

    b.position_at_end(loop_bb);
    let idx_phi = b.build_phi(word, "idx").or_llvm_err()?;
    let idx = idx_phi.as_basic_value().into_int_value();
    let cont = b
        .build_int_compare(IntPredicate::ULT, idx, lhs.len, "eq_cont")
        .or_llvm_err()?;
    b.build_conditional_branch(cont, body_bb, ret_true)
        .or_llvm_err()?;

    b.position_at_end(body_bb);
    // SAFETY: `idx < lhs.len == rhs.len` checked above.
    let lp = unsafe {
        b.build_in_bounds_gep(i8_ty, lhs.bytes, &[idx], "lp")
            .or_llvm_err()?
    };
    let rp = unsafe {
        b.build_in_bounds_gep(i8_ty, rhs.bytes, &[idx], "rp")
            .or_llvm_err()?
    };
    let lb = b.build_load(i8_ty, lp, "lb").or_llvm_err()?.into_int_value();
    let rb = b.build_load(i8_ty, rp, "rb").or_llvm_err()?.into_int_value();
    let same = b
        .build_int_compare(IntPredicate::EQ, lb, rb, "same")
        .or_llvm_err()?;
    let next_idx = b.build_int_add(idx, one, "next_idx").or_llvm_err()?;
    b.build_conditional_branch(same, loop_bb, ret_false)
        .or_llvm_err()?;
    idx_phi.add_incoming(&[(&zero, preheader), (&next_idx, body_bb)]);

    b.position_at_end(ret_true);
    b.build_return(Some(&one)).or_llvm_err()?;

    b.position_at_end(ret_false);
    b.build_return(Some(&zero)).or_llvm_err()?;
    Ok(function)
}

/// Pure LLVM IR `i64 @verum_text_cmp_checked(i64 %lhs_desc, i64 %rhs_desc)`.
/// Lexicographic unsigned byte comparison returning `-1`, `0`, or `1`
/// (NUL-safe, zero libc/C shims, constant stack).
pub(in crate::llvm) fn define_cmp<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let i8_ty = context.i8_type();
    let function = get_or_declare_function(
        module,
        "verum_text_cmp_checked",
        word.fn_type(&[word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    let entry = context.append_basic_block(function, "entry");
    b.position_at_end(entry);

    let lhs_arg = function
        .get_nth_param(0)
        .or_internal("text_cmp lhs")?
        .into_int_value();
    let rhs_arg = function
        .get_nth_param(1)
        .or_internal("text_cmp rhs")?
        .into_int_value();
    let lhs = append::read(context, module, &b, lhs_arg)?;
    let rhs = append::read(context, module, &b, rhs_arg)?;

    let zero = word.const_zero();
    let one = word.const_int(1, false);
    let neg_one = word.const_int(u64::MAX, true);
    let lhs_shorter = b
        .build_int_compare(IntPredicate::ULT, lhs.len, rhs.len, "lhs_shorter")
        .or_llvm_err()?;
    let min_len = b
        .build_select(lhs_shorter, lhs.len, rhs.len, "min_len")
        .or_llvm_err()?
        .into_int_value();
    let preheader = b.get_insert_block().or_internal("cmp preheader")?;

    let loop_bb = context.append_basic_block(function, "cmp_loop");
    let body_bb = context.append_basic_block(function, "cmp_body");
    let diff_bb = context.append_basic_block(function, "cmp_diff");
    let len_bb = context.append_basic_block(function, "cmp_len");
    b.build_unconditional_branch(loop_bb).or_llvm_err()?;

    b.position_at_end(loop_bb);
    let idx_phi = b.build_phi(word, "idx").or_llvm_err()?;
    let idx = idx_phi.as_basic_value().into_int_value();
    let cont = b
        .build_int_compare(IntPredicate::ULT, idx, min_len, "cmp_cont")
        .or_llvm_err()?;
    b.build_conditional_branch(cont, body_bb, len_bb)
        .or_llvm_err()?;

    b.position_at_end(body_bb);
    // SAFETY: `idx < min_len <= min(lhs.len, rhs.len)`.
    let lp = unsafe {
        b.build_in_bounds_gep(i8_ty, lhs.bytes, &[idx], "lp")
            .or_llvm_err()?
    };
    let rp = unsafe {
        b.build_in_bounds_gep(i8_ty, rhs.bytes, &[idx], "rp")
            .or_llvm_err()?
    };
    let lb = b.build_load(i8_ty, lp, "lb").or_llvm_err()?.into_int_value();
    let rb = b.build_load(i8_ty, rp, "rb").or_llvm_err()?.into_int_value();
    let same = b
        .build_int_compare(IntPredicate::EQ, lb, rb, "same")
        .or_llvm_err()?;
    let next_idx = b.build_int_add(idx, one, "next_idx").or_llvm_err()?;
    b.build_conditional_branch(same, loop_bb, diff_bb)
        .or_llvm_err()?;
    idx_phi.add_incoming(&[(&zero, preheader), (&next_idx, body_bb)]);

    b.position_at_end(diff_bb);
    let lb_lt = b
        .build_int_compare(IntPredicate::ULT, lb, rb, "lb_lt")
        .or_llvm_err()?;
    let diff_res = b
        .build_select(lb_lt, neg_one, one, "diff_res")
        .or_llvm_err()?
        .into_int_value();
    b.build_return(Some(&diff_res)).or_llvm_err()?;

    b.position_at_end(len_bb);
    let lhs_longer = b
        .build_int_compare(IntPredicate::UGT, lhs.len, rhs.len, "lhs_longer")
        .or_llvm_err()?;
    let gt_or_eq = b
        .build_select(lhs_longer, one, zero, "gt_or_eq")
        .or_llvm_err()?
        .into_int_value();
    let len_res = b
        .build_select(lhs_shorter, neg_one, gt_or_eq, "len_res")
        .or_llvm_err()?
        .into_int_value();
    b.build_return(Some(&len_res)).or_llvm_err()?;
    Ok(function)
}
