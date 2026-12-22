//! Scalar reverse mode shares the actual call, register and node transfers
//! with the dense Hessian recorder. Only the lifetime of the tape differs.
use super::{Frame, FunctionContext, as_f64, guard};
use crate::llvm::{
    error::{BuildExt, CallSiteExt, LlvmLoweringError, Result},
    instruction::as_i64,
    recording_guards,
};
use verum_llvm::{
    IntPredicate,
    values::{FloatValue, IntValue},
};
use verum_vbc::{Reg, instruction::GradMode};

const NESTED: &str = "nested gradient recordings require higher-order differentiation";

impl<'ctx> Frame<'ctx> {
    /// Unsupported operations and missing return metadata must also be
    /// rejected in a scalar reverse callback, including callees on that path.
    pub(super) fn scalar_inactive(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
    ) -> Result<IntValue<'ctx>> {
        let b = ctx.builder();
        let forward_closed = b
            .build_int_compare(
                IntPredicate::EQ,
                self.scope(ctx)?,
                ctx.types().i64_type().const_zero(),
                "jvp_inactive",
            )
            .or_llvm_err()?;
        let Some(reverse) = ctx.get_module().get_function("__verum_reverse_active") else {
            return Ok(forward_closed);
        };
        let live = b
            .build_call(reverse, &[], "vjp_active")
            .or_llvm_err()?
            .basic_value_or("missing reverse recording status")?
            .into_int_value();
        let closed = b.build_not(live, "vjp_inactive").or_llvm_err()?;
        b.build_and(forward_closed, closed, "scalar_inactive")
            .or_llvm_err()
    }

    fn require_reverse_register(&self, r: Reg) -> Result<()> {
        if r.0 >= self.count {
            return Err(LlvmLoweringError::unsupported(
                "reverse-mode register outside its frame",
            ));
        }
        Ok(())
    }

    pub(in crate::llvm) fn begin_reverse(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        scope: u32,
        mode: GradMode,
        wrt: &[Reg],
    ) -> Result<()> {
        let [input] = wrt else {
            return Err(LlvmLoweringError::unsupported(
                "a scalar pullback requires one recorded input",
            ));
        };
        if !matches!(mode, GradMode::Reverse | GradMode::Auto) {
            return Err(LlvmLoweringError::unsupported(
                "use a seeded forward scope for forward mode",
            ));
        }
        self.require_reverse_register(*input)?;
        guard(
            ctx,
            recording_guards::enabled(ctx)?,
            "numerical differentiation is disabled in this recording scope",
        )?;
        self.refuse_active(ctx, NESTED)?;
        self.require_scalar(ctx, *input, "expected a Float primal")?;
        let begin = ctx
            .get_module()
            .get_function("__verum_reverse_begin")
            .ok_or_else(|| LlvmLoweringError::internal("missing scalar reverse recorder"))?;
        let scope = ctx
            .llvm_context()
            .i32_type()
            .const_int(u64::from(scope), false);
        let b = ctx.builder();
        let token = b
            .build_call(begin, &[scope.into()], "vjp_open")
            .or_llvm_err()?
            .basic_value_or("missing live reverse scope")?
            .into_int_value();
        let word = ctx.types().i64_type();
        let ok = b
            .build_int_compare(IntPredicate::NE, token, word.const_zero(), "vjp_opened")
            .or_llvm_err()?;
        guard(
            ctx,
            ok,
            "cannot open a scalar reverse tape inside an active recording or beyond storage limits",
        )?;
        b.build_store(self.owned, token).or_llvm_err()?;
        let leaf = self.hessian_cell(ctx, self.constant(ctx)?, word.const_int(1, false))?;
        self.write(ctx, self.local, u32::from(input.0), leaf)
    }

    pub(in crate::llvm) fn end_reverse(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        scope: u32,
        output: Reg,
        dst: Reg,
        eager: &[Reg],
    ) -> Result<()> {
        self.require_reverse_register(output)?;
        self.require_reverse_register(dst)?;
        if eager.len() > 1 {
            return Err(LlvmLoweringError::unsupported(
                "expected one gradient destination per recorded input",
            ));
        }
        self.require_scalar(ctx, output, "expected a Float output")?;
        let finish = ctx
            .get_module()
            .get_function("__verum_reverse_finish")
            .ok_or_else(|| LlvmLoweringError::internal("missing scalar tape retention"))?;
        let scope = ctx
            .llvm_context()
            .i32_type()
            .const_int(u64::from(scope), false);
        let args = [
            self.owner(ctx)?.into(),
            scope.into(),
            self.hessian_id(ctx, output)?.into(),
        ];
        let handle = ctx
            .builder()
            .build_call(finish, &args, "vjp_tape")
            .or_llvm_err()?
            .basic_value_or("missing reverse tape handle")?
            .into_int_value();
        let zero = ctx.types().i64_type().const_zero();
        let ok = ctx
            .builder()
            .build_int_compare(IntPredicate::NE, handle, zero, "vjp_retained")
            .or_llvm_err()?;
        guard(
            ctx,
            ok,
            "expected the matching live reverse scope and space to retain the tape",
        )?;
        ctx.builder().build_store(self.owned, zero).or_llvm_err()?;
        ctx.set_register(dst.0, handle.into());
        if let [gradient] = eager {
            self.apply_reverse(
                ctx,
                *gradient,
                handle,
                ctx.types().f64_type().const_float(1.0),
            )?;
        }
        Ok(())
    }

    pub(in crate::llvm) fn backward(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        operands: &[u8],
    ) -> Result<()> {
        // Register numbers are variable-width even in a fixed-arity TensorExtended.
        let mut regs = [Reg(0); 3];
        let mut cursor = 0;
        for reg in &mut regs {
            let start = cursor;
            *reg = verum_vbc::encoding::decode_reg(operands, &mut cursor)
                .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
            if reg.0 > Reg::MAX || cursor - start != verum_vbc::encoding::reg_size(*reg) {
                return Err(LlvmLoweringError::unsupported(
                    "invalid reverse-mode register encoding",
                ));
            }
            self.require_reverse_register(*reg)?;
        }
        if cursor != operands.len() {
            return Err(LlvmLoweringError::unsupported(
                "unexpected pullback operands",
            ));
        }
        let [dst, tape, seed] = regs;
        self.require_scalar(ctx, seed, "expected a Float cotangent seed")?;
        // Do not let a true Bool (or the bit pattern of a Float)
        // impersonate handle one after a real tape has been retained.
        let b = ctx.builder();
        let integer = if ctx.is_bool_register(tape.0)
            || ctx.reg_types().get(tape.0).is_some_and(|ty| ty.is_bool())
        {
            ctx.llvm_context().bool_type().const_zero()
        } else {
            let real = b
                .build_extract_value(self.reg(ctx, tape)?, 2, "vjp_handle_is_float")
                .or_llvm_err()?
                .into_int_value();
            b.build_not(real, "vjp_handle_type").or_llvm_err()?
        };
        let handle = as_i64(ctx, ctx.get_register(tape.0)?, "vjp_handle")?;
        let word = ctx.types().i64_type();
        let prior = b
            .build_int_sub(handle, word.const_int(1, false), "vjp_handle_index")
            .or_llvm_err()?;
        let valid = b
            .build_int_compare(
                IntPredicate::ULT,
                prior,
                word.const_int(u64::from(u32::MAX), false),
                "vjp_handle_in_range",
            )
            .or_llvm_err()?;
        let typed = b
            .build_and(integer, valid, "vjp_typed_handle")
            .or_llvm_err()?;
        guard(ctx, typed, "expected a live reverse tape handle")?;
        let weight = as_f64(ctx, ctx.get_register(seed.0)?, "vjp_seed")?;
        self.apply_reverse(ctx, dst, handle, weight)
    }

    fn apply_reverse(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        dst: Reg,
        handle: IntValue<'ctx>,
        seed: FloatValue<'ctx>,
    ) -> Result<()> {
        self.require_reverse_register(dst)?;
        let b = ctx.builder();
        let closed = b
            .build_int_compare(
                IntPredicate::EQ,
                self.hessian_scope(ctx)?,
                ctx.types().i64_type().const_zero(),
                "vjp_not_recording",
            )
            .or_llvm_err()?;
        let idle = b
            .build_and(closed, self.scalar_inactive(ctx)?, "vjp_idle")
            .or_llvm_err()?;
        guard(ctx, idle, NESTED)?;
        let apply = ctx
            .get_module()
            .get_function("__verum_reverse_apply")
            .ok_or_else(|| LlvmLoweringError::internal("missing scalar reverse sweep"))?;
        let result = b
            .build_call(apply, &[handle.into(), seed.into()], "vjp_result")
            .or_llvm_err()?
            .basic_value_or("missing pullback result")?
            .into_struct_value();
        let live = b
            .build_extract_value(result, 0, "vjp_live")
            .or_llvm_err()?
            .into_int_value();
        guard(ctx, live, "cannot evaluate the recorded pullback")?;
        let value = b
            .build_extract_value(result, 1, "vjp_gradient")
            .or_llvm_err()?;
        ctx.set_register(dst.0, value);
        ctx.mark_float_register(dst.0);
        self.write(ctx, self.local, u32::from(dst.0), self.constant(ctx)?)
    }
}
