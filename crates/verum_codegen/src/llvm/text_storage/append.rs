//! Append to a reserved Text without exposing a pointer to the source.
//! A live native descriptor and its receipt come from the issuing operation.
//! As with exchange, these checks cannot manufacture ownership from capacity.
use super::*;

pub(super) struct Span<'ctx> {
    pub(super) descriptor: PointerValue<'ctx>,
    pub(super) bytes: PointerValue<'ctx>,
    pub(super) start: IntValue<'ctx>,
    pub(super) end: IntValue<'ctx>,
    pub(super) len: IntValue<'ctx>,
    pub(super) capacity: IntValue<'ctx>,
    pub(super) owned: IntValue<'ctx>,
}

pub(super) fn read<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    b: &Builder<'ctx>,
    value: IntValue<'ctx>,
) -> Result<Span<'ctx>> {
    let word = context.i64_type();
    let descriptor = b
        .build_int_to_ptr(value, context.ptr_type(AddressSpace::default()), "text")
        .or_llvm_err()?;
    let live = b.build_is_not_null(descriptor, "present").or_llvm_err()?;
    require(context, b, module, live, "descriptor_present")?;
    let tag = b
        .build_load(
            word,
            slot(context, b, descriptor, RECEIPT_OFFSET)?,
            "text_receipt",
        )
        .or_llvm_err()?
        .into_int_value();
    let is = |r: Receipt| {
        b.build_int_compare(
            IntPredicate::EQ,
            tag,
            word.const_int(r as u64, false),
            "has_receipt",
        )
        .or_llvm_err()
    };
    let owned = b
        .build_or(is(Receipt::ArenaCbgr)?, is(Receipt::OsCbgr)?, "text_owned")
        .or_llvm_err()?;
    let borrowed = b
        .build_or(
            is(Receipt::ArenaBorrowed)?,
            is(Receipt::OsBorrowed)?,
            "text_borrowed",
        )
        .or_llvm_err()?;
    let borrowed = b
        .build_or(borrowed, is(Receipt::Static)?, "text_shared")
        .or_llvm_err()?;
    let valid = b
        .build_or(owned, borrowed, "text_recognized")
        .or_llvm_err()?;
    require(context, b, module, valid, "receipt_accepted")?;
    let ([start, len, capacity], bytes) = checked_bytes(context, b, module, descriptor, owned)?;
    // Include the terminator and spare bytes of owned allocations.
    let reserved = b
        .build_int_add(capacity, word.const_int(1, false), "reserved")
        .or_llvm_err()?;
    let size = b
        .build_select(owned, reserved, len, "size")
        .or_llvm_err()?
        .into_int_value();
    let end = b.build_int_add(start, size, "span_end").or_llvm_err()?;
    let valid = b
        .build_int_compare(IntPredicate::UGE, end, start, "address_fits")
        .or_llvm_err()?;
    require(context, b, module, valid, "extent_accepted")?;
    Ok(Span {
        descriptor,
        bytes,
        start,
        end,
        len,
        capacity,
        owned,
    })
}

pub(in crate::llvm) fn define<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<FunctionValue<'ctx>> {
    let word = context.i64_type();
    let function = get_or_declare_function(
        module,
        "verum_text_append_reserved",
        context
            .void_type()
            .fn_type(&[word.into(), word.into()], false),
    );
    if function.get_first_basic_block().is_some() {
        return Ok(function);
    }
    function.set_linkage(Linkage::Internal);
    let b = context.create_builder();
    b.position_at_end(context.append_basic_block(function, "entry"));
    let input = |i| -> Result<_> {
        let value = function
            .get_nth_param(i)
            .or_internal("Text append operand")?
            .into_int_value();
        read(context, module, &b, value)
    };
    let out = input(0)?;
    let src = input(1)?;
    let empty = b
        .build_int_compare(IntPredicate::EQ, src.len, word.const_zero(), "empty")
        .or_llvm_err()?;
    let copy = context.append_basic_block(function, "append");
    let done = context.append_basic_block(function, "done");
    b.build_conditional_branch(empty, done, copy)
        .or_llvm_err()?;
    b.position_at_end(copy);
    // Require both the issuing receipt and sufficient space. Subtracting
    // from the checked capacity avoids accepting a wrapped new length.
    let room = b
        .build_int_sub(out.capacity, out.len, "remaining")
        .or_llvm_err()?;
    let fits = b
        .build_int_compare(IntPredicate::ULE, src.len, room, "fits")
        .or_llvm_err()?;
    let writable = b.build_and(out.owned, fits, "writable").or_llvm_err()?;
    let left = b
        .build_int_compare(IntPredicate::ULE, out.end, src.start, "before")
        .or_llvm_err()?;
    let right = b
        .build_int_compare(IntPredicate::ULE, src.end, out.start, "after")
        .or_llvm_err()?;
    let distinct = b.build_or(left, right, "nonoverlapping").or_llvm_err()?;
    let permitted = b
        .build_and(writable, distinct, "can_append")
        .or_llvm_err()?;
    require(context, &b, module, permitted, "reserved_append")?;
    let len = b
        .build_int_add(out.len, src.len, "new_length")
        .or_llvm_err()?;
    // SAFETY: both offsets are inside the same live cap+1 byte allocation,
    // and the validated source range is disjoint from the entire allocation.
    let (dst, terminator) = unsafe {
        (
            b.build_in_bounds_gep(context.i8_type(), out.bytes, &[out.len], "append_at")
                .or_llvm_err()?,
            b.build_in_bounds_gep(context.i8_type(), out.bytes, &[len], "terminator")
                .or_llvm_err()?,
        )
    };
    super::super::ffi::FfiLowering::new(context)
        .lower_memcpy(&b, module, dst, src.bytes, src.len)?;
    b.build_store(terminator, context.i8_type().const_zero())
        .or_llvm_err()?;
    b.build_store(
        slot(
            context,
            &b,
            out.descriptor,
            super::super::runtime::TEXT_LEN_OFFSET,
        )?,
        len,
    )
    .or_llvm_err()?;
    b.build_unconditional_branch(done).or_llvm_err()?;
    b.position_at_end(done);
    b.build_return(None).or_llvm_err()?;
    Ok(function)
}
