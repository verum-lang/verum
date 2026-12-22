//! At the empty face a Glue graph has one computational field, its base.
//! The graph is immutable and may be projected more than once.
use super::super::heap_slot_registry::{self as registry, Action};
use super::*;

const SIZE: u64 = registry::REGISTER_SLOT;

fn descriptor<'ctx>(ctx: &FunctionContext<'_, 'ctx>) -> IntValue<'ctx> {
    heap_slot::descriptor(ctx, "verum.cubical.glue.empty", SIZE)
}

pub(super) fn empty<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    face: Reg,
    base: Reg,
) -> Result<()> {
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let wide = ctx.types().i128_type();
    let i0 = match ctx.get_register(face.0)? {
        BasicValueEnum::IntValue(v)
            if !ctx.is_bool_register(face.0)
                && !ctx.is_float_register(face.0)
                && v.get_type().get_bit_width() > 1 =>
        {
            // Compare at the original width. Truncating first would admit
            // invalid coordinates with zero low bits.
            b.build_int_compare(IntPredicate::EQ, v, v.get_type().const_zero(), "glue_i0")
                .or_llvm_err()?
        }
        _ => ctx.types().bool_type().const_zero(),
    };
    callable_lifecycle::guard(ctx, i0, "GlueEmpty requires the empty face i0")?;
    let input = ctx.get_register(base.0)?;
    let is_wide = input.is_int_value() && input.into_int_value().get_type() == wide;
    let payload = match input {
        BasicValueEnum::IntValue(v) if v.get_type() == wide => v,
        BasicValueEnum::IntValue(_)
        | BasicValueEnum::FloatValue(_)
        | BasicValueEnum::PointerValue(_) => {
            let bits = native_slot_value(ctx, input, "glue_base_bits")?;
            b.build_int_z_extend(bits, wide, "glue_base")
                .or_llvm_err()?
        }
        _ => {
            return Err(LlvmLoweringError::unsupported(
                "unsupported native Glue base representation",
            ));
        }
    };
    let module = ctx.get_module();
    registry::emit(module)?;
    let signature = ctx.types().ptr_type().fn_type(&[word.into()], false);
    let allocate =
        super::super::error::get_or_declare_function(module, "verum_cbgr_allocate", signature);
    let graph = b
        .build_call(
            allocate,
            &[word.const_int(SIZE, false).into()],
            "glue_graph",
        )
        .or_llvm_err()?
        .basic_value_or("Glue allocation returned no pointer")?
        .into_pointer_value();
    let allocated = b.build_is_not_null(graph, "glue_allocated").or_llvm_err()?;
    callable_lifecycle::guard(ctx, allocated, "Glue allocation failed")?;
    // Publish the private descriptor only after the whole base is present.
    b.build_store(graph, payload).or_llvm_err()?;
    // SAFETY: The checked allocation reserves REGISTER_BYTES for the full
    // payload followed by one machine word of width metadata.
    let metadata = unsafe {
        b.build_in_bounds_gep(
            ctx.types().i8_type(),
            graph,
            &[word.const_int(registry::REGISTER_BYTES, false)],
            "glue_width",
        )
        .or_llvm_err()?
    };
    b.build_store(
        metadata,
        word.const_int(if is_wide { 128 } else { 64 }, false),
    )
    .or_llvm_err()?;
    let raw = word.const_int(registry::RAW, false);
    let prior = registry::call(
        module,
        b,
        Action::Exchange,
        graph,
        raw,
        descriptor(ctx),
        SIZE,
    )?;
    let published = b
        .build_int_compare(IntPredicate::EQ, prior, raw, "glue_published")
        .or_llvm_err()?;
    callable_lifecycle::guard(ctx, published, "cannot publish the Glue graph")?;
    let handle = b
        .build_ptr_to_int(graph, word, "glue_handle")
        .or_llvm_err()?;
    ctx.set_register(dst.0, handle.into());
    Ok(())
}

pub(super) fn project<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    graph: Reg,
) -> Result<()> {
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let wide = ctx.types().i128_type();
    let input = ctx.get_register(graph.0)?;
    let invalid = "Unglue requires a live Glue graph";
    if ctx.is_bool_register(graph.0)
        || ctx.is_float_register(graph.0)
        || !(input.is_int_value() || input.is_pointer_value())
    {
        callable_lifecycle::guard(ctx, ctx.types().bool_type().const_zero(), invalid)?;
        ctx.set_register(dst.0, word.const_zero().into());
        return Ok(());
    }
    if let BasicValueEnum::IntValue(v) = input {
        if v.get_type().get_bit_width() > 64 {
            let fits = b
                .build_int_compare(
                    IntPredicate::ULE,
                    v,
                    v.get_type().const_int(u64::MAX, false),
                    "glue_address_fits",
                )
                .or_llvm_err()?;
            callable_lifecycle::guard(ctx, fits, invalid)?;
        }
    }
    let candidate = as_ptr(ctx, input, "glue_candidate")?;
    // Allocate at entry so a loop does not consume stack on each projection.
    let entry = ctx
        .function()
        .get_first_basic_block()
        .or_internal("Unglue function entry")?;
    let local = ctx.llvm_context().create_builder();
    if let Some(first) = entry.get_first_instruction() {
        local.position_before(&first);
    } else {
        local.position_at_end(entry);
    }
    let slot = local.build_alloca(wide, "unglue_slot").or_llvm_err()?;
    let out = b
        .build_ptr_to_int(slot, word, "unglue_output")
        .or_llvm_err()?;
    registry::emit(ctx.get_module())?;
    let copied = registry::call(
        ctx.get_module(),
        b,
        Action::CopyRegister,
        candidate,
        descriptor(ctx),
        out,
        SIZE,
    )?;
    let narrow = b
        .build_int_compare(
            IntPredicate::EQ,
            copied,
            word.const_int(64, false),
            "glue_word",
        )
        .or_llvm_err()?;
    let is_wide = b
        .build_int_compare(
            IntPredicate::EQ,
            copied,
            word.const_int(128, false),
            "glue_wide",
        )
        .or_llvm_err()?;
    let valid = b.build_or(narrow, is_wide, "glue_live").or_llvm_err()?;
    callable_lifecycle::guard(ctx, valid, invalid)?;
    let base = b
        .build_load(wide, slot, "unglue_base")
        .or_llvm_err()?
        .into_int_value();
    ctx.set_register(dst.0, base.into());
    ctx.write_integer_width(dst, is_wide)?;
    Ok(())
}
