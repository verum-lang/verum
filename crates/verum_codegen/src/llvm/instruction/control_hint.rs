//! Control operations with no runtime-library dependency.
use super::super::error::get_or_declare_function;
use super::{BuildExt, FunctionContext, IntValue, OptionExt, Reg, Result, as_ptr, coerce_to_bool};
use verum_common::List;
use verum_llvm::intrinsics::Intrinsic;

pub(super) fn trap(ctx: &FunctionContext<'_, '_>, debug: bool) -> Result<()> {
    let name = if debug { "llvm.debugtrap" } else { "llvm.trap" };
    let callee = get_or_declare_function(
        ctx.get_module(),
        name,
        ctx.llvm_context().void_type().fn_type(&[], false),
    );
    ctx.builder().build_call(callee, &[], "").or_llvm_err()?;
    if !debug {
        ctx.builder().build_unreachable().or_llvm_err()?;
    }
    Ok(())
}

pub(super) fn assume(ctx: &mut FunctionContext<'_, '_>, cond: Reg) -> Result<()> {
    let value = coerce_to_bool(ctx, ctx.get_register(cond.0)?, "assumption")?;
    let ty = ctx
        .llvm_context()
        .void_type()
        .fn_type(&[value.get_type().into()], false);
    let assume = get_or_declare_function(ctx.get_module(), "llvm.assume", ty);
    ctx.builder()
        .build_call(assume, &[value.into()], "")
        .or_llvm_err()?;
    Ok(())
}

pub(super) enum Locality<'ctx> {
    Immediate(u8),
    Register(IntValue<'ctx>),
}

pub(super) fn prefetch<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    address: Reg,
    read: bool,
    locality: Locality<'ctx>,
) -> Result<()> {
    let ptr = as_ptr(ctx, ctx.get_register(address.0)?, "prefetch_ptr")?;
    let function = Intrinsic::find("llvm.prefetch")
        .and_then(|op| op.get_declaration(ctx.get_module(), &[ptr.get_type().into()]))
        .or_internal("missing LLVM prefetch intrinsic")?;
    let word = ctx.types().i32_type();
    let emit = |level: u64| -> Result<()> {
        let rw = word.const_int(u64::from(!read), false);
        let loc = word.const_int(level, false);
        let data = word.const_int(1, false);
        ctx.builder()
            .build_call(
                function,
                &[ptr.into(), rw.into(), loc.into(), data.into()],
                "",
            )
            .or_llvm_err()?;
        Ok(())
    };
    match locality {
        Locality::Immediate(level) => {
            if level <= 3 {
                emit(level.into())?;
            }
        }
        Locality::Register(level) => {
            // Locality is an LLVM immarg. Select a literal call site for
            // each legal value. Out-of-range hints have no memory effect.
            let block = |name| ctx.llvm_context().append_basic_block(ctx.function(), name);
            let done = block("prefetch_done");
            let cases: List<_> = (0..=3)
                .map(|i| (level.get_type().const_int(i, false), block("prefetch_hint")))
                .collect();
            ctx.builder()
                .build_switch(level, done, &cases)
                .or_llvm_err()?;
            for (i, (_, case)) in cases.iter().enumerate() {
                ctx.builder().position_at_end(*case);
                emit(i as u64)?;
                ctx.builder()
                    .build_unconditional_branch(done)
                    .or_llvm_err()?;
            }
            ctx.builder().position_at_end(done);
        }
    }
    Ok(())
}
