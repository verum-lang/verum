//! Physical storage of an indexed mutable borrow in the one-word native ABI.
//! Word slots are ordinary pointers. Sub-word references retain the selected
//! width while crossing calls or sums. Explicit native pointer conversions
//! expose the original byte address.

use super::context::FunctionContext;
use super::error::{BuildExt, CallSiteExt, Result};
use verum_llvm::IntPredicate;
use verum_llvm::values::IntValue;
use verum_llvm::{
    AddressSpace,
    builder::Builder,
    context::Context,
    module::{Linkage, Module},
};

struct TagLayout {
    shift: u64,
    mask: u64,
    base: u64,
}

impl TagLayout {
    fn for_target(module: &Module<'_>) -> Self {
        if super::target_triple::target_is_aarch64(module) {
            // Preserve the top byte of an AArch64 pointer, including an MTE tag.
            Self {
                shift: 52,
                mask: 0xf,
                base: 8,
            }
        } else {
            Self {
                shift: 56,
                mask: 0xff,
                base: 0xe0,
            }
        }
    }

    fn address_mask(&self) -> u64 {
        !(self.mask << self.shift)
    }
}

pub(super) fn address_fits<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    address: IntValue<'ctx>,
    format: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let layout = TagLayout::for_target(ctx.get_module());
    let word = ctx.types().i64_type();
    let reserved = ctx
        .builder()
        .build_and(
            address,
            word.const_int(!layout.address_mask(), false),
            "native_address_header",
        )
        .or_llvm_err()?;
    let fits = ctx
        .builder()
        .build_int_compare(
            IntPredicate::EQ,
            reserved,
            word.const_zero(),
            "address_fits_element_reference",
        )
        .or_llvm_err()?;
    // The old reference decoder understands only raw integer widths. A
    // Float32 cell may be read directly, but its scalar tag must never
    // cross an edge where it would be decoded as an untagged address.
    let fits = if supports_scalar_formats(ctx.vbc_module()) {
        fits
    } else {
        let supported = legacy_tag(ctx.builder(), format)?;
        ctx.builder()
            .build_and(fits, supported, "legacy_address_fits")
            .or_llvm_err()?
    };
    let full = ctx
        .builder()
        .build_int_compare(
            IntPredicate::EQ,
            format,
            word.const_int(8, false),
            "whole_slot",
        )
        .or_llvm_err()?;
    ctx.builder()
        .build_or(fits, full, "representable_reference")
        .or_llvm_err()
}

pub(super) fn encode<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    address: IntValue<'ctx>,
    format: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let layout = TagLayout::for_target(ctx.get_module());
    let word = ctx.types().i64_type();
    let builder = ctx.builder();
    let tag = builder
        .build_or(format, word.const_int(layout.base, false), "element_tag")
        .or_llvm_err()?;
    let high = builder
        .build_left_shift(tag, word.const_int(layout.shift, false), "element_header")
        .or_llvm_err()?;
    let encoded = builder
        .build_or(address, high, "element_reference")
        .or_llvm_err()?;
    let full = builder
        .build_int_compare(
            IntPredicate::EQ,
            format,
            word.const_int(8, false),
            "word_element",
        )
        .or_llvm_err()?;
    Ok(builder
        .build_select(full, address, encoded, "indexed_reference")
        .or_llvm_err()?
        .into_int_value())
}

pub(super) fn decode<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    reference: IntValue<'ctx>,
) -> Result<(IntValue<'ctx>, IntValue<'ctx>)> {
    if !supported(ctx) {
        return Ok((reference, ctx.types().i64_type().const_int(8, false)));
    }
    decode_at(
        ctx.llvm_context(),
        ctx.get_module(),
        ctx.builder(),
        reference,
        supports_scalar_formats(ctx.vbc_module()),
    )
}

pub(super) fn supported(ctx: &FunctionContext<'_, '_>) -> bool {
    ctx.vbc_module().is_some_and(|module| {
        module.header.version_minor >= verum_vbc::format::MUTABLE_ELEMENT_PROJECTION_VERSION
    })
}

fn supports_scalar_formats(vbc: Option<&verum_vbc::module::VbcModule>) -> bool {
    vbc.is_some_and(|module| {
        module.header.version_minor >= verum_vbc::format::RAW_SCALAR_PLACE_VERSION
    })
}

fn legacy_tag<'ctx>(builder: &Builder<'ctx>, format: IntValue<'ctx>) -> Result<IntValue<'ctx>> {
    let word = format.get_type();
    let is_width = |bytes| {
        builder
            .build_int_compare(
                IntPredicate::EQ,
                format,
                word.const_int(bytes, false),
                "narrow_element",
            )
            .or_llvm_err()
    };
    let small = builder
        .build_or(is_width(1)?, is_width(2)?, "small_element")
        .or_llvm_err()?;
    builder
        .build_or(small, is_width(4)?, "packed_element")
        .or_llvm_err()
}

fn decode_at<'ctx>(
    llvm: &'ctx Context,
    module: &Module<'ctx>,
    builder: &Builder<'ctx>,
    reference: IntValue<'ctx>,
    scalar_formats: bool,
) -> Result<(IntValue<'ctx>, IntValue<'ctx>)> {
    let layout = TagLayout::for_target(module);
    let word = llvm.i64_type();
    let tag = builder
        .build_right_shift(
            reference,
            word.const_int(layout.shift, false),
            false,
            "reference_header",
        )
        .or_llvm_err()?;
    let tag = builder
        .build_and(tag, word.const_int(layout.mask, false), "reference_tag")
        .or_llvm_err()?;
    let width = builder
        .build_xor(
            tag,
            word.const_int(layout.base, false),
            "reference_element_width",
        )
        .or_llvm_err()?;
    // Word references are always plain pointers. Only VBC 2.86 and later
    // can issue the four additional signed/Float32 storage tags.
    let tagged = if scalar_formats {
        let tagged = builder
            .build_int_compare(
                IntPredicate::ULT,
                width,
                word.const_int(8, false),
                "scalar_format",
            )
            .or_llvm_err()?;
        let nonzero = builder
            .build_int_compare(IntPredicate::NE, width, word.const_zero(), "nonzero_format")
            .or_llvm_err()?;
        builder
            .build_and(tagged, nonzero, "typed_reference")
            .or_llvm_err()?
    } else {
        legacy_tag(builder, width)?
    };
    let address = builder
        .build_and(
            reference,
            word.const_int(layout.address_mask(), false),
            "element_address",
        )
        .or_llvm_err()?;
    let selected_address = builder
        .build_select(tagged, address, reference, "reference_address")
        .or_llvm_err()?;
    let selected_width = builder
        .build_select(tagged, width, word.const_int(8, false), "reference_width")
        .or_llvm_err()?;
    Ok((
        selected_address.into_int_value(),
        selected_width.into_int_value(),
    ))
}

const SIGNED_BYTE: u64 = 3;
const SIGNED_SHORT: u64 = 5;
const SIGNED_INT: u64 = 6;
const SINGLE_FLOAT: u64 = 7;

/// A packed sequence establishes physical width. The selected signed
/// parameter supplies the interpretation of that width across a call.
/// Never rescale an address, reinterpret a float or retag a full word.
pub(super) fn bind_signed_parameter<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    value: verum_llvm::values::BasicValueEnum<'ctx>,
    declared: &verum_vbc::TypeRef,
) -> Result<verum_llvm::values::BasicValueEnum<'ctx>> {
    use verum_llvm::values::BasicValueEnum;
    use verum_vbc::{TypeId, TypeRef, types::CbgrTier};
    let TypeRef::Reference { inner, tier, .. } = declared else {
        return Ok(value);
    };
    let (width, tag) = match inner.as_ref() {
        TypeRef::Concrete(TypeId::I8) => (1, SIGNED_BYTE),
        TypeRef::Concrete(TypeId::I16) => (2, SIGNED_SHORT),
        TypeRef::Concrete(TypeId::I32) => (4, SIGNED_INT),
        _ => return Ok(value),
    };
    if *tier == CbgrTier::Tier2 || !supports_scalar_formats(ctx.vbc_module()) {
        return Ok(value);
    }
    let word = ctx.types().i64_type();
    let b = ctx.builder();
    let bits = match value {
        BasicValueEnum::IntValue(i) if i.get_type() == word => i,
        BasicValueEnum::PointerValue(p) => {
            b.build_ptr_to_int(p, word, "element_param").or_llvm_err()?
        }
        _ => return Ok(value),
    };
    let (address, format) = decode(ctx, bits)?;
    let packed = b
        .build_int_compare(
            IntPredicate::EQ,
            format,
            word.const_int(width, false),
            "signed_element_width",
        )
        .or_llvm_err()?;
    let signed = encode(ctx, address, word.const_int(tag, false))?;
    let bound = b
        .build_select(packed, signed, bits, "signed_element_param")
        .or_llvm_err()?
        .into_int_value();
    if let BasicValueEnum::PointerValue(p) = value {
        return Ok(b
            .build_int_to_ptr(bound, p.get_type(), "signed_element_pointer")
            .or_llvm_err()?
            .into());
    }
    Ok(bound.into())
}

/// Resolve an atomic operand to the integer cell it addresses. Raw addresses
/// and ordinary word slots keep their native pointer, including its low bits.
pub(super) fn integer_address<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    reference: IntValue<'ctx>,
    bytes: u8,
) -> Result<IntValue<'ctx>> {
    let (address, format) = decode(ctx, reference)?;
    let word = ctx.types().i64_type();
    let builder = ctx.builder();
    let matches = |expected| {
        builder
            .build_int_compare(
                IntPredicate::EQ,
                format,
                word.const_int(expected, false),
                "integer_cell_format",
            )
            .or_llvm_err()
    };
    let raw = matches(8)?;
    let valid = match bytes {
        1 | 2 | 4 => {
            let signed = match bytes {
                1 => SIGNED_BYTE,
                2 => SIGNED_SHORT,
                _ => SIGNED_INT,
            };
            let narrow = builder
                .build_or(
                    matches(u64::from(bytes))?,
                    matches(signed)?,
                    "integer_cell_width",
                )
                .or_llvm_err()?;
            builder
                .build_or(raw, narrow, "integer_cell_valid")
                .or_llvm_err()?
        }
        8 => raw,
        _ => {
            return Err(super::error::LlvmLoweringError::internal(format!(
                "invalid atomic width {bytes}"
            )));
        }
    };
    let llvm = ctx.llvm_context();
    let accepted = llvm.append_basic_block(ctx.function(), "atomic_address");
    let refused = llvm.append_basic_block(ctx.function(), "invalid_atomic_reference");
    builder
        .build_conditional_branch(valid, accepted, refused)
        .or_llvm_err()?;
    builder.position_at_end(refused);
    super::instruction::emit_runtime_abort(
        ctx,
        "integer width or type does not match the projected element",
        "atomic_cell_type",
    )?;
    builder.build_unreachable().or_llvm_err()?;
    builder.position_at_end(accepted);
    Ok(address)
}

pub(super) fn scalar_format(kind: verum_vbc::module::CType, bytes: u8) -> u64 {
    use verum_vbc::module::CType;
    match kind {
        CType::I8 => SIGNED_BYTE,
        CType::I16 => SIGNED_SHORT,
        CType::I32 => SIGNED_INT,
        CType::F32 => SINGLE_FLOAT,
        _ => u64::from(bytes),
    }
}

/// A tagged address carries the physical format even through an erased call.
/// Plain word slots and packed sequence references keep their original ABI.
fn physical_width<'ctx>(builder: &Builder<'ctx>, format: IntValue<'ctx>) -> Result<IntValue<'ctx>> {
    let word = format.get_type();
    let mut width = format;
    for (code, size) in [
        (SIGNED_BYTE, 1),
        (SIGNED_SHORT, 2),
        (SIGNED_INT, 4),
        (SINGLE_FLOAT, 4),
    ] {
        let matches = builder
            .build_int_compare(
                IntPredicate::EQ,
                format,
                word.const_int(code, false),
                "scalar_format",
            )
            .or_llvm_err()?;
        width = builder
            .build_select(matches, word.const_int(size, false), width, "scalar_width")
            .or_llvm_err()?
            .into_int_value();
    }
    Ok(width)
}

pub(super) fn load_value<'ctx>(
    llvm: &'ctx Context,
    builder: &Builder<'ctx>,
    format: IntValue<'ctx>,
    bits: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let word = llvm.i64_type();
    let mut value = bits;
    for (code, ty) in [
        (SIGNED_BYTE, llvm.i8_type()),
        (SIGNED_SHORT, llvm.i16_type()),
        (SIGNED_INT, llvm.i32_type()),
    ] {
        let narrow = builder
            .build_int_truncate(bits, ty, "signed_bits")
            .or_llvm_err()?;
        let extended = builder
            .build_int_s_extend(narrow, word, "signed_value")
            .or_llvm_err()?;
        let matches = builder
            .build_int_compare(
                IntPredicate::EQ,
                format,
                word.const_int(code, false),
                "signed_format",
            )
            .or_llvm_err()?;
        value = builder
            .build_select(matches, extended, value, "reference_value")
            .or_llvm_err()?
            .into_int_value();
    }
    let narrow = builder
        .build_int_truncate(bits, llvm.i32_type(), "float_bits")
        .or_llvm_err()?;
    let number = builder
        .build_bit_cast(narrow, llvm.f32_type(), "float32")
        .or_llvm_err()?
        .into_float_value();
    let wide = builder
        .build_float_ext(number, llvm.f64_type(), "promoted_float")
        .or_llvm_err()?;
    let encoded = builder
        .build_bit_cast(wide, word, "float_word")
        .or_llvm_err()?
        .into_int_value();
    let is_float = builder
        .build_int_compare(
            IntPredicate::EQ,
            format,
            word.const_int(SINGLE_FLOAT, false),
            "float_format",
        )
        .or_llvm_err()?;
    Ok(builder
        .build_select(is_float, encoded, value, "reference_word")
        .or_llvm_err()?
        .into_int_value())
}

pub(super) fn store_value<'ctx>(
    llvm: &'ctx Context,
    builder: &Builder<'ctx>,
    format: IntValue<'ctx>,
    value: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let word = llvm.i64_type();
    let number = builder
        .build_bit_cast(value, llvm.f64_type(), "float_word")
        .or_llvm_err()?
        .into_float_value();
    let narrow = builder
        .build_float_trunc(number, llvm.f32_type(), "float32")
        .or_llvm_err()?;
    let bits = builder
        .build_bit_cast(narrow, llvm.i32_type(), "float_bits")
        .or_llvm_err()?
        .into_int_value();
    let encoded = builder
        .build_int_z_extend(bits, word, "float_storage")
        .or_llvm_err()?;
    let is_float = builder
        .build_int_compare(
            IntPredicate::EQ,
            format,
            word.const_int(SINGLE_FLOAT, false),
            "float_format",
        )
        .or_llvm_err()?;
    Ok(builder
        .build_select(is_float, encoded, value, "storage_bits")
        .or_llvm_err()?
        .into_int_value())
}

/// Keep each width switch in one internal function. A reference may have
/// crossed a generic call or a sum before a consumer reads its storage.
pub(super) fn load<'ctx>(
    llvm: &'ctx Context,
    module: &Module<'ctx>,
    caller: &Builder<'ctx>,
    vbc: Option<&verum_vbc::module::VbcModule>,
    reference: IntValue<'ctx>,
    name: &str,
) -> Result<IntValue<'ctx>> {
    let scalar_formats = supports_scalar_formats(vbc);
    let word = llvm.i64_type();
    let ty = word.fn_type(&[word.into()], false);
    let function = super::error::get_or_declare_function(
        module,
        if scalar_formats {
            "verum_scalar_reference_load"
        } else {
            "verum_indexed_reference_load"
        },
        ty,
    );
    if function.count_basic_blocks() == 0 {
        function.set_linkage(Linkage::Internal);
        let builder = llvm.create_builder();
        builder.position_at_end(llvm.append_basic_block(function, "entry"));
        let reference = function
            .get_first_param()
            .ok_or_else(|| super::error::LlvmLoweringError::internal("declared reference"))?
            .into_int_value();
        let (address, format) = decode_at(llvm, module, &builder, reference, scalar_formats)?;
        let width = if scalar_formats {
            physical_width(&builder, format)?
        } else {
            format
        };
        let pointer = storage_pointer(llvm, &builder, address, width)?;
        let storage = super::slice_cell::CellEnv {
            llvm,
            heap_floor: super::target_triple::heap_floor(module),
        };
        let bits = storage.elem_load(&builder, width, pointer, "slot")?;
        let value = if scalar_formats {
            load_value(llvm, &builder, format, bits)?
        } else {
            bits
        };
        builder.build_return(Some(&value)).or_llvm_err()?;
    }
    Ok(caller
        .build_call(function, &[reference.into()], name)
        .or_llvm_err()?
        .basic_value_or("indexed reference load")?
        .into_int_value())
}

pub(super) fn storage_pointer<'ctx>(
    llvm: &'ctx Context,
    builder: &Builder<'ctx>,
    address: IntValue<'ctx>,
    width: IntValue<'ctx>,
) -> Result<verum_llvm::values::PointerValue<'ctx>> {
    let address = if super::instruction::ref_tagging_enabled() {
        let word = llvm.i64_type();
        let full = builder
            .build_int_compare(
                IntPredicate::EQ,
                width,
                word.const_int(8, false),
                "word_reference",
            )
            .or_llvm_err()?;
        let slot = builder
            .build_and(address, word.const_int(!1, false), "word_address")
            .or_llvm_err()?;
        builder
            .build_select(full, slot, address, "storage_address")
            .or_llvm_err()?
            .into_int_value()
    } else {
        address
    };
    builder
        .build_int_to_ptr(
            address,
            llvm.ptr_type(AddressSpace::default()),
            "storage_pointer",
        )
        .or_llvm_err()
}

pub(super) fn check_values<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    replacements: &[(IntValue<'ctx>, IntValue<'ctx>)],
) -> Result<()> {
    if !supported(ctx) {
        return Ok(());
    }
    let llvm = ctx.llvm_context();
    let word = llvm.i64_type();
    let builder = ctx.builder();
    let mut valid = llvm.bool_type().const_all_ones();
    for &(width, value) in replacements {
        // Native packed Bytes hold an unsigned value. An ordinary Value slot
        // accepts the complete word, including pointers and signed values.
        let byte = builder
            .build_int_compare(
                IntPredicate::EQ,
                width,
                word.const_int(1, false),
                "packed_byte",
            )
            .or_llvm_err()?;
        let fits = builder
            .build_int_compare(
                IntPredicate::ULE,
                value,
                word.const_int(255, false),
                "fits_byte",
            )
            .or_llvm_err()?;
        let slot_valid = builder
            .build_select(
                byte,
                fits,
                llvm.bool_type().const_all_ones(),
                "fits_storage",
            )
            .or_llvm_err()?
            .into_int_value();
        valid = builder
            .build_and(valid, slot_valid, "valid_replacement")
            .or_llvm_err()?;
    }
    let accepted = llvm.append_basic_block(ctx.function(), "checked_store");
    let refused = llvm.append_basic_block(ctx.function(), "invalid_packed_value");
    builder
        .build_conditional_branch(valid, accepted, refused)
        .or_llvm_err()?;
    builder.position_at_end(refused);
    super::instruction::emit_runtime_abort(
        ctx,
        "value exceeds packed byte storage",
        "packed_byte_value",
    )?;
    builder.build_unreachable().or_llvm_err()?;
    builder.position_at_end(accepted);
    Ok(())
}

pub(super) fn store<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    pointer: verum_llvm::values::PointerValue<'ctx>,
    width: IntValue<'ctx>,
    value: IntValue<'ctx>,
) -> Result<()> {
    if !supported(ctx) {
        ctx.builder().build_store(pointer, value).or_llvm_err()?;
        return Ok(());
    }
    let llvm = ctx.llvm_context();
    let module = ctx.get_module();
    let word = llvm.i64_type();
    let ptr_type = llvm.ptr_type(AddressSpace::default());
    let ty = llvm
        .void_type()
        .fn_type(&[ptr_type.into(), word.into(), word.into()], false);
    let scalar_formats = supports_scalar_formats(ctx.vbc_module());
    let function = super::error::get_or_declare_function(
        module,
        if scalar_formats {
            "verum_scalar_reference_store"
        } else {
            "verum_indexed_reference_store"
        },
        ty,
    );
    if function.count_basic_blocks() == 0 {
        function.set_linkage(Linkage::Internal);
        let builder = llvm.create_builder();
        builder.position_at_end(llvm.append_basic_block(function, "entry"));
        let [pointer, width, value] = function.get_params()[..] else {
            return Err(super::error::LlvmLoweringError::internal(
                "declared store signature",
            ));
        };
        let storage = super::slice_cell::CellEnv {
            llvm,
            heap_floor: super::target_triple::heap_floor(module),
        };
        let format = width.into_int_value();
        let (physical, bits) = if scalar_formats {
            (
                physical_width(&builder, format)?,
                store_value(llvm, &builder, format, value.into_int_value())?,
            )
        } else {
            (format, value.into_int_value())
        };
        storage.elem_store(
            &builder,
            physical,
            pointer.into_pointer_value(),
            bits,
            "slot",
        )?;
        builder.build_return(None).or_llvm_err()?;
    }
    ctx.builder()
        .build_call(
            function,
            &[pointer.into(), width.into(), value.into()],
            "indexed_store",
        )
        .or_llvm_err()?;
    Ok(())
}
