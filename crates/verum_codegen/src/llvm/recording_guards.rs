//! Thread-local recording policies for native numerical differentiation.
use super::{
    context::FunctionContext,
    error::{BuildExt, CallSiteExt, LlvmLoweringError, Result},
    instruction::as_i64,
};
use verum_llvm::{context::Context, memory_buffer::MemoryBuffer, module::Module, values::IntValue};
use verum_vbc::instruction::MlSubOpcode;

pub(super) fn operation(data: &[u8]) -> bool {
    matches!(
        data.first().copied().and_then(MlSubOpcode::from_byte),
        Some(
            MlSubOpcode::GradScopePush
                | MlSubOpcode::GradScopeInference
                | MlSubOpcode::GradScopePop
        )
    )
}

pub(super) fn install<'ctx>(context: &'ctx Context, module: &Module<'ctx>) -> Result<()> {
    let limit = verum_vbc::instruction::MAX_RECORDING_GUARDS;
    let ir = include_str!("recording_guards.ll")
        .replace("GUARD_SLOTS", &(limit + 1).to_string())
        .replace("GUARD_LIMIT", &limit.to_string());
    let buffer =
        MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "gradient recording guards");
    let guards = context
        .create_module_from_ir(buffer)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    guards.set_triple(&module.get_triple());
    guards.set_data_layout(&module.get_data_layout());
    if super::target_triple::target_is_linux(module) {
        for global in guards
            .get_globals()
            .filter(|global| global.is_thread_local())
        {
            global.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
        }
    }
    module
        .link_in_module(guards)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))
}

pub(super) fn enabled<'ctx>(ctx: &FunctionContext<'_, 'ctx>) -> Result<IntValue<'ctx>> {
    let Some(function) = ctx.get_module().get_function("__verum_grad_guard_enabled") else {
        return Ok(ctx.llvm_context().bool_type().const_int(1, false));
    };
    Ok(ctx
        .builder()
        .build_call(function, &[], "grad_policy")
        .or_llvm_err()?
        .basic_value_or("missing gradient policy")?
        .into_int_value())
}

pub(super) fn lower<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, data: &[u8]) -> Result<()> {
    use MlSubOpcode::{GradScopeInference, GradScopePop, GradScopePush};
    let (op, dst, source) = verum_vbc::encoding::decode_grad_guard(data)
        .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
    let word = ctx.types().i64_type();
    let value = match (op, source) {
        (GradScopeInference, None) => word.const_int(2, false),
        (GradScopePush, Some(reg)) => {
            if !ctx.is_bool_register(reg.0)
                && !ctx.reg_types().get(reg.0).is_some_and(|ty| ty.is_bool())
            {
                return Err(LlvmLoweringError::unsupported(
                    "gradient recording guard requires a Bool",
                ));
            }
            as_i64(ctx, ctx.get_register(reg.0)?, "grad_enabled")?
        }
        (GradScopePop, Some(reg)) => as_i64(ctx, ctx.get_register(reg.0)?, "grad_token")?,
        _ => {
            return Err(LlvmLoweringError::unsupported(
                "invalid gradient guard operation",
            ));
        }
    };
    let name = if op == GradScopePop {
        "__verum_grad_guard_exit"
    } else {
        "__verum_grad_guard_enter"
    };
    let function = ctx
        .get_module()
        .get_function(name)
        .ok_or_else(|| LlvmLoweringError::internal("gradient recording guard runtime missing"))?;
    let result = ctx
        .builder()
        .build_call(function, &[value.into()], "grad_guard")
        .or_llvm_err()?
        .basic_value_or("missing recording guard result")?
        .into_int_value();
    let (valid, value) = if op == GradScopePop {
        (result, word.const_zero())
    } else {
        let valid = ctx
            .builder()
            .build_int_compare(
                verum_llvm::IntPredicate::NE,
                result,
                word.const_zero(),
                "grad_guard_valid",
            )
            .or_llvm_err()?;
        (valid, result)
    };
    super::forward_tangents::guard(
        ctx,
        valid,
        "invalid gradient recording guard token or nesting",
    )?;
    ctx.set_register(dst.0, value.into());
    Ok(())
}
