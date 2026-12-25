//! One target-aware scalar ABI for foreign calls, fields and callbacks.
use super::{
    BasicMetadataTypeEnum, BasicTypeEnum, BasicValueEnum, BuildExt, CType, FunctionContext,
    LlvmLoweringError, OptionExt, Result, as_i64,
};
use crate::llvm::target_settings::TargetSettings;
use verum_common::{List, Maybe};
use verum_llvm::AddressSpace;
use verum_vbc::module::FfiSymbol;

/// Bytecode callback carriers currently transport an address-space-zero
/// pointer. Refuse to reinterpret a distinct code pointer even if it has
/// the same bit width as the data address.
pub(super) fn require_flat_program(ctx: &FunctionContext<'_, '_>) -> Result<()> {
    let data = ctx
        .target_machine
        .or_internal("function pointer needs a target machine")?
        .get_target_data();
    if TargetSettings::program_address_space(&data)? != AddressSpace::default() {
        return Err(LlvmLoweringError::unsupported(format!(
            "FFI function pointer on {} requires a separate program address space",
            ctx.get_module().get_triple().as_str().to_string_lossy()
        )));
    }
    Ok(())
}

pub(super) fn llvm_type<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    kind: CType,
) -> Result<Maybe<BasicTypeEnum<'ctx>>> {
    let llvm = ctx.llvm_context();
    Ok(Some(match kind {
        CType::Void => return Ok(None),
        CType::Bool | CType::I8 | CType::U8 => llvm.i8_type().into(),
        CType::I16 | CType::U16 => llvm.i16_type().into(),
        CType::I32 | CType::U32 => llvm.i32_type().into(),
        CType::I64 | CType::U64 => llvm.i64_type().into(),
        CType::F32 => llvm.f32_type().into(),
        CType::F64 => llvm.f64_type().into(),
        CType::Size | CType::Ssize => {
            let bits = ctx
                .target_layout
                .or_internal("size_t needs a target layout")?
                .pointer_bits();
            llvm.custom_width_int_type(bits).into()
        }
        CType::Ptr | CType::CStr | CType::StructPtr | CType::ArrayPtr => {
            llvm.ptr_type(AddressSpace::default()).into()
        }
        CType::FnPtr => {
            require_flat_program(ctx)?;
            llvm.ptr_type(AddressSpace::default()).into()
        }
        CType::StructValue => {
            return Err(LlvmLoweringError::unsupported(
                "FFI struct by value has no scalar ABI",
            ));
        }
    }))
}

pub(super) fn signature<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    symbol: &FfiSymbol,
    fixed: usize,
) -> Result<(
    Maybe<BasicTypeEnum<'ctx>>,
    List<BasicMetadataTypeEnum<'ctx>>,
)> {
    let signature = &symbol.signature;
    let params = signature
        .param_types
        .get(..fixed)
        .or_internal("foreign signature lacks fixed arguments")?;
    let mut types = List::with_capacity(fixed);
    for &kind in params {
        types.push(
            llvm_type(ctx, kind)?
                .or_internal("void foreign argument")?
                .into(),
        );
    }
    Ok((llvm_type(ctx, signature.return_type)?, types))
}

pub(super) fn argument<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    value: BasicValueEnum<'ctx>,
    expected: BasicTypeEnum<'ctx>,
    kind: CType,
) -> Result<BasicValueEnum<'ctx>> {
    if value.get_type() == expected {
        return Ok(value);
    }
    let builder = ctx.builder();
    Ok(match (value, expected) {
        (BasicValueEnum::IntValue(word), BasicTypeEnum::IntType(ty)) => builder
            .build_int_cast_sign_flag(word, ty, kind.is_signed_integer(), "ffi_integer")
            .or_llvm_err()?
            .into(),
        (BasicValueEnum::PointerValue(ptr), BasicTypeEnum::IntType(ty))
            if matches!(kind, CType::Size | CType::Ssize) =>
        {
            builder
                .build_ptr_to_int(ptr, ty, "ffi_size")
                .or_llvm_err()?
                .into()
        }
        (BasicValueEnum::IntValue(_), BasicTypeEnum::PointerType(ty)) => {
            let word =
                crate::llvm::element_reference::decode(ctx, as_i64(ctx, value, "ffi_address")?)?.0;
            builder
                .build_int_to_ptr(word, ty, "ffi_inttoptr")
                .or_llvm_err()?
                .into()
        }
        (BasicValueEnum::IntValue(_), BasicTypeEnum::FloatType(ty)) => builder
            .build_bit_cast(value, ty, "ffi_bitcast_f")
            .or_llvm_err()?,
        _ => {
            return Err(LlvmLoweringError::unsupported(format!(
                "FFI {kind:?}: incompatible machine argument"
            )));
        }
    })
}
