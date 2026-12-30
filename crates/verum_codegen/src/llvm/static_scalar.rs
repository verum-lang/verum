//! The VBC register contains a word. The declared storage type determines the
//! width, sign and float encoding at a persistent native address.
use super::error::{BuildExt, LlvmLoweringError, OptionExt, Result};
use super::vbc_lowering::LoweringBody;
use verum_common::List;
use verum_llvm::{
    IntPredicate,
    builder::Builder,
    context::Context,
    module::Module,
    types::IntType,
    values::{BasicMetadataValueEnum, FunctionValue, IntValue, MetadataValue, PointerValue},
};
use verum_vbc::{
    TypeId,
    module::{CType, SourceStaticDeclaration},
};

type Layout = (CType, u8);
const TLS_LAYOUTS: &str = "verum.static.narrow.tls";

fn operand(node: MetadataValue<'_>, index: usize) -> Option<u32> {
    let BasicMetadataValueEnum::IntValue(value) = *node.get_node_values().get(index)? else {
        return None;
    };
    value.get_zero_extended_constant()?.try_into().ok()
}

fn tag(module: &Module<'_>, key: &str) -> Option<u32> {
    operand(*module.get_global_metadata(key).first()?, 0)
}

pub(super) fn declare(
    module: &Module<'_>,
    source: &SourceStaticDeclaration,
    id: TypeId,
) -> Result<()> {
    let ctx = module.get_context();
    let integer = ctx.i32_type();
    let slot = integer.const_int(u64::from(source.slot), false);
    let ctor_key = format!("verum.static.scalar.ctor.{}", source.constructor.0);
    if module.get_global_metadata_size(&ctor_key) == 0 {
        module
            .add_global_metadata(&ctor_key, &ctx.metadata_node(&[slot.into()]))
            .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
    }
    if CType::native_scalar(id).is_none_or(|(_, width)| width == 8) {
        return Ok(());
    }
    let key = format!("verum.static.narrow.{}", source.slot);
    if module.get_global_metadata_size(&key) == 0 {
        let ty = integer.const_int(u64::from(id.0), false);
        module
            .add_global_metadata(&key, &ctx.metadata_node(&[ty.into()]))
            .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
        if source.thread_local {
            module
                .add_global_metadata(TLS_LAYOUTS, &ctx.metadata_node(&[slot.into(), ty.into()]))
                .map_err(|e| LlvmLoweringError::internal(e.to_string()))?;
        }
    }
    Ok(())
}

pub(super) fn for_slot(module: &Module<'_>, slot: u16) -> Option<Layout> {
    CType::native_scalar(TypeId(tag(module, &format!("verum.static.narrow.{slot}"))?))
}

pub(super) fn legacy_mirror(module: &Module<'_>, function: &LoweringBody<'_>) -> Option<usize> {
    if !matches!(
        function.instructions.last(),
        Some(verum_vbc::Instruction::Ret { .. })
    ) {
        return None;
    }
    let slot = tag(
        module,
        &format!("verum.static.scalar.ctor.{}", function.descriptor.id.0),
    )?;
    verum_vbc::module::scalar_initializer_mirror(&function.instructions, slot.try_into().ok()?)
}

fn integer_type(ctx: &Context, width: u8) -> Result<IntType<'_>> {
    match width {
        1 => Ok(ctx.i8_type()),
        2 => Ok(ctx.i16_type()),
        4 => Ok(ctx.i32_type()),
        _ => Err(LlvmLoweringError::internal("invalid narrow static width")),
    }
}

pub(super) fn load<'ctx>(
    ctx: &'ctx Context,
    builder: &Builder<'ctx>,
    address: PointerValue<'ctx>,
    layout: Option<Layout>,
) -> Result<IntValue<'ctx>> {
    let word = ctx.i64_type();
    let Some((kind, width)) = layout else {
        return Ok(builder
            .build_load(word, address, "static_value")
            .or_llvm_err()?
            .into_int_value());
    };
    let value = builder
        .build_load(integer_type(ctx, width)?, address, "static_bytes")
        .or_llvm_err()?
        .into_int_value();
    let value = if kind == CType::Bool {
        builder
            .build_int_compare(
                IntPredicate::NE,
                value,
                value.get_type().const_zero(),
                "static_bool",
            )
            .or_llvm_err()?
    } else {
        value
    };
    let bits = builder
        .build_int_z_extend(value, word, "static_bits")
        .or_llvm_err()?;
    let format = word.const_int(super::element_reference::scalar_format(kind, width), false);
    super::element_reference::load_value(ctx, builder, format, bits)
}

pub(super) fn store<'ctx>(
    ctx: &'ctx Context,
    builder: &Builder<'ctx>,
    address: PointerValue<'ctx>,
    layout: Option<Layout>,
    value: IntValue<'ctx>,
) -> Result<()> {
    let value = if let Some((kind, width)) = layout {
        let word = ctx.i64_type();
        let format = word.const_int(super::element_reference::scalar_format(kind, width), false);
        let bits = super::element_reference::store_value(ctx, builder, format, value)?;
        if kind == CType::Bool {
            let yes = builder
                .build_int_compare(IntPredicate::NE, bits, word.const_zero(), "static_bool")
                .or_llvm_err()?;
            builder
                .build_int_z_extend(yes, ctx.i8_type(), "static_byte")
                .or_llvm_err()?
        } else {
            builder
                .build_int_truncate(bits, integer_type(ctx, width)?, "static_bytes")
                .or_llvm_err()?
        }
    } else {
        value
    };
    builder.build_store(address, value).or_llvm_err()?;
    Ok(())
}

/// Dynamic TLS keys and statically named TLS declarations access the same table.
pub(super) fn tls_operation<'ctx>(
    ctx: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    function: FunctionValue<'ctx>,
    slot: IntValue<'ctx>,
    address: PointerValue<'ctx>,
    value: Option<IntValue<'ctx>>,
) -> Result<()> {
    let finish = |layout| -> Result<()> {
        if let Some(value) = value {
            store(ctx, builder, address, layout, value)?;
            builder.build_return(None).or_llvm_err()?;
        } else {
            let result = load(ctx, builder, address, layout)?;
            builder.build_return(Some(&result)).or_llvm_err()?;
        }
        Ok(())
    };
    let entries = module.get_global_metadata(TLS_LAYOUTS);
    if entries.is_empty() {
        return finish(None);
    }
    let entry = builder
        .get_insert_block()
        .or_internal("missing TLS dispatch block")?;
    let ordinary = ctx.append_basic_block(function, "word_slot");
    let mut cases = List::new();
    for declaration in entries {
        let key = operand(declaration, 0).or_internal("missing TLS declaration slot")?;
        let id = operand(declaration, 1).or_internal("missing TLS declaration type")?;
        let layout = CType::native_scalar(TypeId(id)).or_internal("invalid TLS scalar layout")?;
        let block = ctx.append_basic_block(function, "declared_slot");
        builder.position_at_end(block);
        finish(Some(layout))?;
        cases.push((ctx.i64_type().const_int(u64::from(key), false), block));
    }
    builder.position_at_end(entry);
    builder.build_switch(slot, ordinary, &cases).or_llvm_err()?;
    builder.position_at_end(ordinary);
    finish(None)
}
