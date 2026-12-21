//! Physical storage for an address-taken scalar. Native code and ordinary VBC
//! register operations share the same bytes across calls and control-flow joins.
use super::{
    context::FunctionContext,
    error::{BuildExt, LlvmLoweringError, Result},
};
use verum_llvm::{
    IntPredicate,
    types::BasicTypeEnum,
    values::{BasicValueEnum, PointerValue},
};
use verum_vbc::module::CType;

#[derive(Clone, Copy)]
pub(super) struct AddressedScalar<'ctx> {
    pub(super) address: PointerValue<'ctx>,
    pub(super) kind: CType,
    width: u8,
}

impl<'ctx> AddressedScalar<'ctx> {
    pub(super) fn allocate(
        ctx: &FunctionContext<'_, 'ctx>,
        register: u16,
        kind: CType,
        width: u8,
    ) -> Result<Self> {
        // Word alignment also permits old ordinary-reference consumers to use
        // their word slot. Only the declared low-address bytes belong to T.
        let word = ctx.types().i64_type();
        let address = ctx
            .builder()
            .build_alloca(word, &format!("r{register}_native"))
            .or_llvm_err()?;
        ctx.builder()
            .build_store(address, word.const_zero())
            .or_llvm_err()?;
        Ok(Self {
            address,
            kind,
            width,
        })
    }

    pub(super) fn at(address: PointerValue<'ctx>, kind: CType, width: u8) -> Self {
        Self { address, kind, width }
    }

    pub(super) fn reference(
        self,
        ctx: &FunctionContext<'_, 'ctx>,
    ) -> Result<verum_llvm::values::IntValue<'ctx>> {
        let word = ctx.types().i64_type();
        let address = ctx
            .builder()
            .build_ptr_to_int(self.address, word, "local_address")
            .or_llvm_err()?;
        let format = word.const_int(
            super::element_reference::scalar_format(self.kind, self.width),
            false,
        );
        let valid = super::element_reference::address_fits(ctx, address, format)?;
        let ok = ctx
            .llvm_context()
            .append_basic_block(ctx.function(), "addressable_local");
        let bad = ctx
            .llvm_context()
            .append_basic_block(ctx.function(), "unrepresentable_local");
        ctx.builder()
            .build_conditional_branch(valid, ok, bad)
            .or_llvm_err()?;
        ctx.builder().position_at_end(bad);
        super::instruction::emit_runtime_abort(
            ctx,
            "local address exceeds the native reference representation",
            "local_address",
        )?;
        ctx.builder().build_unreachable().or_llvm_err()?;
        ctx.builder().position_at_end(ok);
        super::element_reference::encode(ctx, address, format)
    }

    fn storage_type(self, ctx: &FunctionContext<'_, 'ctx>) -> Result<BasicTypeEnum<'ctx>> {
        match (self.kind, self.width) {
            (CType::F32, _) => Ok(ctx.types().f32_type().into()),
            (_, 1) => Ok(ctx.types().i8_type().into()),
            (_, 2) => Ok(ctx.llvm_context().i16_type().into()),
            (_, 4) => Ok(ctx.types().i32_type().into()),
            _ => Err(LlvmLoweringError::internal(
                "only narrow scalar locals require a distinct native slot",
            )),
        }
    }

    pub(super) fn load(self, ctx: &FunctionContext<'_, 'ctx>) -> Result<BasicValueEnum<'ctx>> {
        let storage_type = self.storage_type(ctx)?;
        let v = ctx
            .builder()
            .build_load(storage_type, self.address, "native_local")
            .or_llvm_err()?;
        if self.kind == CType::F32 {
            return Ok(ctx
                .builder()
                .build_float_ext(v.into_float_value(), ctx.types().f64_type(), "local_float")
                .or_llvm_err()?
                .into());
        }
        let v = v.into_int_value();
        if self.kind == CType::Bool {
            return Ok(ctx
                .builder()
                .build_int_compare(IntPredicate::NE, v, v.get_type().const_zero(), "local_bool")
                .or_llvm_err()?
                .into());
        }
        Ok(if self.kind.is_signed_integer() {
            ctx.builder()
                .build_int_s_extend(v, ctx.types().i64_type(), "signed_local")
        } else {
            ctx.builder()
                .build_int_z_extend(v, ctx.types().i64_type(), "unsigned_local")
        }
        .or_llvm_err()?
        .into())
    }

    pub(super) fn store(
        self,
        ctx: &FunctionContext<'_, 'ctx>,
        value: BasicValueEnum<'ctx>,
    ) -> Result<()> {
        let ty = self.storage_type(ctx)?;
        let value: BasicValueEnum<'ctx> = if self.kind == CType::F32 {
            let input = match value {
                BasicValueEnum::FloatValue(v) => v,
                // An ordinary, erased register carries the bits of the promoted double.
                BasicValueEnum::IntValue(v) if v.get_type().get_bit_width() == 64 => ctx
                    .builder()
                    .build_bit_cast(v, ctx.types().f64_type(), "local_float_word")
                    .or_llvm_err()?
                    .into_float_value(),
                _ => {
                    return Err(LlvmLoweringError::unsupported(
                        "invalid Float32 local carrier",
                    ));
                }
            };
            if input.get_type() == ctx.types().f32_type() {
                input.into()
            } else {
                ctx.builder()
                    .build_float_trunc(input, ctx.types().f32_type(), "local_float32")
                    .or_llvm_err()?
                    .into()
            }
        } else {
            let BasicValueEnum::IntValue(v) = value else {
                return Err(LlvmLoweringError::unsupported(
                    "invalid integer local carrier",
                ));
            };
            let target = ty.into_int_type();
            if self.kind == CType::Bool {
                let b = ctx
                    .builder()
                    .build_int_compare(
                        IntPredicate::NE,
                        v,
                        v.get_type().const_zero(),
                        "local_truth",
                    )
                    .or_llvm_err()?;
                ctx.builder()
                    .build_int_z_extend(b, target, "local_bool_byte")
                    .or_llvm_err()?
                    .into()
            } else if v.get_type() == target {
                v.into()
            } else if v.get_type().get_bit_width() > target.get_bit_width() {
                ctx.builder()
                    .build_int_truncate(v, target, "local_trunc")
                    .or_llvm_err()?
                    .into()
            } else {
                ctx.builder()
                    .build_int_z_extend(v, target, "local_extend")
                    .or_llvm_err()?
                    .into()
            }
        };
        ctx.builder()
            .build_store(self.address, value)
            .or_llvm_err()?;
        Ok(())
    }
}
