//! One immutable index per lowering input. Build it on the first lowered
//! DEBUG_DISASSEMBLE, even for an archive whose code was decoded for LLVM.
//! Taking a listing never makes the listed function a native call target.
use super::{
    context::FunctionContext,
    error::{BuildExt, CallSiteExt, LlvmLoweringError, OptionExt, Result, get_or_declare_function},
    instruction::emit_runtime_abort,
};
use verum_common::List;
use verum_llvm::{
    IntPredicate,
    module::Linkage,
    values::{BasicValueEnum, IntValue, PointerValue},
};
use verum_vbc::{
    FunctionId, VbcModule,
    disassemble::{INVALID_FUNCTION, runtime_listing},
};

#[derive(Clone, Copy)]
pub(super) struct Table<'ctx> {
    offsets: PointerValue<'ctx>,
    bytes: PointerValue<'ctx>,
}

fn install<'ctx>(ctx: &FunctionContext<'_, 'ctx>, image: &VbcModule) -> Result<Table<'ctx>> {
    let cache = ctx
        .disassembly
        .or_internal("missing module disassembly cache")?;
    if let Some(table) = cache.get() {
        return Ok(*table);
    }
    let word = ctx.types().i64_type();
    let mut bytes = List::<u8>::new();
    let mut offsets = List::new();
    offsets.push(word.const_zero());
    // Missing or bodyless slots have identical adjacent offsets.
    let too_large =
        || LlvmLoweringError::unsupported("VBC disassembly exceeds LLVM constant limits");
    u32::try_from(image.functions.len().checked_add(1).ok_or_else(too_large)?)
        .map_err(|_| too_large())?;
    for index in 0..image.functions.len() {
        if let Some(listing) = runtime_listing(image, FunctionId(index as u32))
            .map_err(|e| LlvmLoweringError::unsupported(e.to_string()))?
        {
            bytes
                .len()
                .checked_add(listing.len())
                .and_then(|n| n.checked_add(1))
                .and_then(|n| u32::try_from(n).ok())
                .ok_or_else(too_large)?;
            bytes.extend_from_slice(listing.as_bytes());
            // As with static Text literals, raw pointer consumers (e.g. DebugPrint)
            // require a terminator beyond the descriptor's logical byte length.
            bytes.push(0);
        }
        offsets.push(word.const_int(bytes.len() as u64, false));
    }
    let module = ctx.get_module();
    let indices = word.const_array(&offsets);
    let index = module.add_global(indices.get_type(), None, "verum.vbc.listing.offsets");
    index.set_initializer(&indices);
    let data = ctx.llvm_context().const_string(&bytes, false);
    let blob = module.add_global(data.get_type(), None, "verum.vbc.listing.bytes");
    blob.set_initializer(&data);
    for global in [index, blob] {
        global.set_constant(true);
        global.set_linkage(Linkage::Private);
        global.set_unnamed_addr(true);
    }
    let table = Table {
        offsets: index.as_pointer_value(),
        bytes: blob.as_pointer_value(),
    };
    cache
        .set(table)
        .map_err(|_| LlvmLoweringError::internal("duplicate disassembly index"))?;
    Ok(table)
}

pub(super) fn lower<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let image = ctx
        .vbc_module()
        .or_internal("disassembly requires a linked VBC module")?;
    if image.header.version_minor < verum_vbc::format::DISASSEMBLY_VERSION {
        return Err(LlvmLoweringError::unsupported(
            "DEBUG_DISASSEMBLE requires VBC 2.153",
        ));
    }
    let [dst, source] = verum_vbc::encoding::decode_disassembly(operands, &mut 0)
        .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
    let count = ctx
        .body_register_count
        .or_internal("missing disassembly register bounds")?;
    for reg in [dst, source] {
        if reg.0 >= count {
            return Err(LlvmLoweringError::InvalidRegister(reg.0));
        }
    }
    if ctx.is_alloca_mode() && ctx.get_alloca_ptr(source.0).is_none() {
        return Err(LlvmLoweringError::InvalidRegister(source.0));
    }
    let BasicValueEnum::IntValue(raw) = ctx.get_register(source.0)? else {
        return Err(LlvmLoweringError::unsupported(
            "DEBUG_DISASSEMBLE requires a UInt32 function ID",
        ));
    };
    let table = install(ctx, image)?;
    let word = ctx.types().i64_type();
    let b = ctx.builder();
    let id = match raw.get_type().get_bit_width() {
        32 => b
            .build_int_z_extend(raw, word, "listing_id")
            .or_llvm_err()?,
        64 => raw,
        _ => {
            return Err(LlvmLoweringError::unsupported(
                "invalid function ID register width",
            ));
        }
    };
    let block = |name| ctx.llvm_context().append_basic_block(ctx.function(), name);
    let lookup = block("listing_lookup");
    let valid = block("listing_valid");
    let missing = block("listing_invalid");
    // An unsigned comparison rejects negative values and oversized words.
    // Do not truncate them to a potentially valid 32-bit slot.
    let in_range = b
        .build_int_compare(
            IntPredicate::ULT,
            id,
            word.const_int(image.functions.len() as u64, false),
            "listing_in_range",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(in_range, lookup, missing)
        .or_llvm_err()?;
    b.position_at_end(lookup);
    let load = |slot: IntValue<'ctx>| -> Result<IntValue<'ctx>> {
        // SAFETY: the index contains one more offset than there are functions.
        // This block is reached only when id < the number of functions.
        let ptr = unsafe { b.build_in_bounds_gep(word, table.offsets, &[slot], "listing_index") }
            .or_llvm_err()?;
        Ok(b.build_load(word, ptr, "listing_offset")
            .or_llvm_err()?
            .into_int_value())
    };
    let begin = load(id)?;
    let end = load(
        b.build_int_add(id, word.const_int(1, false), "listing_next")
            .or_llvm_err()?,
    )?;
    let present = b
        .build_int_compare(IntPredicate::ULT, begin, end, "listing_present")
        .or_llvm_err()?;
    b.build_conditional_branch(present, valid, missing)
        .or_llvm_err()?;
    b.position_at_end(missing);
    emit_runtime_abort(ctx, INVALID_FUNCTION, "invalid_disassembly_id")?;
    b.build_unreachable().or_llvm_err()?;
    b.position_at_end(valid);
    // SAFETY: immutable offsets are monotone, with begin < end <= blob size.
    let pointer = unsafe {
        b.build_in_bounds_gep(ctx.types().i8_type(), table.bytes, &[begin], "listing_data")
    }
    .or_llvm_err()?;
    let padded = b.build_int_sub(end, begin, "listing_span").or_llvm_err()?;
    let len = b
        .build_int_sub(padded, word.const_int(1, false), "listing_size")
        .or_llvm_err()?;
    // Match static_text: each result has a fresh Text descriptor and a
    // borrowed-storage receipt over immutable bytes in this native image.
    let borrow = get_or_declare_function(
        ctx.get_module(),
        "verum_text_borrow",
        word.fn_type(&[ctx.types().ptr_type().into(), word.into()], false),
    );
    let result = b
        .build_call(borrow, &[pointer.into(), len.into()], "listing_text")
        .or_llvm_err()?
        .basic_value_or("DEBUG_DISASSEMBLE Text")?;
    ctx.set_register(dst.0, result);
    ctx.mark_string_register(dst.0);
    Ok(())
}
