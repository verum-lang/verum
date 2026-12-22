//! Directional derivatives follow the actual scalar instructions and VBC calls.
//! Each live function owns its tangent registers. A thread-local argument and
//! result area hands those values across existing native calling conventions.
use super::{
    context::FunctionContext,
    error::{BuildExt, CallSiteExt, LlvmLoweringError, Result},
    instruction::{as_f64, emit_runtime_abort},
};
use verum_llvm::{
    FloatPredicate, IntPredicate,
    context::Context,
    module::{Linkage, Module},
    types::StructType,
    values::{FloatValue, GlobalValue, IntValue, PointerValue, StructValue},
};
use verum_vbc::{
    Instruction, Reg, VbcModule,
    instruction::{BinaryFloatOp, MlSubOpcode, Opcode, UnaryFloatOp},
    module::{Constant, FunctionDescriptor},
    types::{TypeId, TypeRef},
};

#[path = "reverse_tape.rs"]
mod reverse_tape;

const ACTIVE: &str = "__verum_forward_active";
const LAST: &str = "__verum_forward_last";
const CALL: &str = "__verum_forward_call";
// RegRange carries an eight-bit count. A method can supply one more receiver.
const CALL_CELLS: u32 = u8::MAX as u32 + 2;

pub(super) fn operation(data: &[u8]) -> Option<MlSubOpcode> {
    data.first()
        .and_then(|byte| MlSubOpcode::from_byte(*byte))
        .filter(|op| matches!(op, MlSubOpcode::JvpSeed | MlSubOpcode::JvpFinish))
}

fn cell_type(context: &Context, hessian: bool) -> StructType<'_> {
    if hessian {
        return context.struct_type(
            &[
                context.f64_type().into(),
                context.i64_type().into(),
                context.bool_type().into(),
                context.i64_type().into(),
                context.i64_type().into(),
            ],
            false,
        );
    }
    context.struct_type(
        &[
            context.f64_type().into(),
            context.i64_type().into(),
            context.bool_type().into(),
        ],
        false,
    )
}

fn local_to_thread(module: &Module<'_>, global: GlobalValue<'_>) {
    global.set_linkage(Linkage::Internal);
    global.set_thread_local(true);
    if super::target_triple::target_is_linux(module) {
        global.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
    }
}

pub(super) fn install<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    source: &VbcModule,
    reachable: impl Fn(u32) -> bool,
) -> Result<()> {
    if source.header.version_minor < verum_vbc::format::FORWARD_TANGENT_VERSION {
        return Ok(());
    }
    let mut needed = false;
    let mut guards = false;
    let mut hessian = false;
    let mut reverse = false;
    for function in source.functions.iter().filter(|f| reachable(f.id.0)) {
        let mut observe = |instruction: &Instruction| {
            reverse |= matches!(instruction, Instruction::GradBegin { .. } | Instruction::GradEnd { .. })
                || matches!(instruction, Instruction::TensorExtended { sub_op, .. }
                    if *sub_op == verum_vbc::instruction::TensorSubOpcode::ModuleBackward as u8);
            if let Instruction::Raw { opcode: Opcode::MlExtended, data } = instruction {
                needed |= operation(data).is_some();
                hessian |= super::dense_hessian::operation(data);
                guards |= super::recording_guards::operation(data);
            }
        };
        if let Some(instructions) = &function.instructions {
            for instruction in instructions { observe(instruction); }
        } else if function.bytecode_length != 0 {
            let start = function.bytecode_offset as usize;
            let end = start.checked_add(function.bytecode_length as usize)
                .and_then(|end| source.bytecode.get(start..end))
                .ok_or_else(|| LlvmLoweringError::unsupported("invalid function bytecode range"))?;
            let mut cursor = 0;
            while cursor < end.len() {
                let instruction = verum_vbc::bytecode::decode_instruction(end, &mut cursor)
                    .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
                observe(&instruction);
            }
        }
        if needed && guards && hessian && reverse { break; }
    }
    if guards {
        if source.header.version_minor < verum_vbc::format::GRAD_RECORDING_GUARD_VERSION {
            return Err(LlvmLoweringError::unsupported("gradient recording guards require VBC 2.123"));
        }
        super::recording_guards::install(context, module)?;
    }
    if hessian {
        if source.header.version_minor < verum_vbc::format::VECTOR_HESSIAN_VERSION {
            return Err(LlvmLoweringError::unsupported(
                "vector Hessian operations require VBC 2.125",
            ));
        }
    }
    if hessian || reverse {
        super::dense_hessian::install(context, module, reverse)?;
    }
    if needed || hessian || reverse {
        let word = context.i64_type();
        for name in [ACTIVE, LAST] {
            let global = module.add_global(word, None, name);
            global.set_initializer(&word.const_zero());
            local_to_thread(module, global);
        }
        let cells = cell_type(context, hessian || reverse).array_type(CALL_CELLS);
        let global = module.add_global(cells, None, CALL);
        global.set_initializer(&cells.const_zero());
        local_to_thread(module, global);
        for item in source
            .source_static_declarations()
            .map_err(LlvmLoweringError::unsupported)?
        {
            if !item.thread_local && item.scalar.is_some_and(TypeId::is_integer) {
                let key = format!("verum.forward.integer_static.{}", item.slot);
                module
                    .add_global_metadata(&key, &context.metadata_node(&[]))
                    .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct Frame<'ctx> {
    active: PointerValue<'ctx>,
    pub(super) owned: PointerValue<'ctx>,
    last: PointerValue<'ctx>,
    call: PointerValue<'ctx>,
    local: PointerValue<'ctx>,
    count: u16,
    cell: StructType<'ctx>,
}

pub(super) enum Transfer<'ctx> {    None,
    Register(Reg, StructValue<'ctx>),
    Returned(Reg),
    HessianIndexed(Reg, PointerValue<'ctx>, IntValue<'ctx>),
    HessianUnary(
        Reg,
        UnaryFloatOp,
        IntValue<'ctx>,
        FloatValue<'ctx>,
        StructValue<'ctx>,
    ),
}

impl<'ctx> Frame<'ctx> {
    pub(super) fn prepare(
        ctx: &FunctionContext<'_, 'ctx>,
        desc: &FunctionDescriptor,
    ) -> Result<Option<Self>> {
        let m = ctx.get_module();
        let Some(active) = m.get_global(ACTIVE) else {
            return Ok(None);
        };
        let cell = cell_type(
            ctx.llvm_context(),
            m.get_global("__verum_hessian_id").is_some(),
        );
        let cells = cell.array_type(u32::from(desc.register_count.max(1)));
        let local = ctx
            .builder()
            .build_alloca(cells, "jvp_registers")
            .or_llvm_err()?;
        ctx.builder()
            .build_store(local, cells.const_zero())
            .or_llvm_err()?;
        let word = ctx.types().i64_type();
        let owned = ctx
            .builder()
            .build_alloca(word, "jvp_owned_scope")
            .or_llvm_err()?;
        ctx.builder()
            .build_store(owned, word.const_zero())
            .or_llvm_err()?;
        let last = m
            .get_global(LAST)
            .ok_or_else(|| LlvmLoweringError::internal("missing forward tangent LAST global"))?
            .as_pointer_value();
        let call = m
            .get_global(CALL)
            .ok_or_else(|| LlvmLoweringError::internal("missing forward tangent CALL global"))?
            .as_pointer_value();
        let frame = Self {
            active: active.as_pointer_value(),
            owned,
            last,
            call,
            local,
            count: desc.register_count,
            cell,
        };
        let captures = desc.closure_capture_count.unwrap_or(0);
        for (i, p) in desc
            .params
            .iter()
            .skip(usize::from(desc.closure_capture_count.is_some()))
            .enumerate()
        {
            if i + 1 >= CALL_CELLS as usize || i + usize::from(captures) >= usize::from(frame.count)
            {
                return Err(LlvmLoweringError::unsupported(
                    "forward-mode parameter exceeds its frame",
                ));
            }
            let mut arg = frame.read(ctx, frame.call, i as u32 + 1)?;
            if p.type_ref == TypeRef::Concrete(TypeId::F64) {
                arg = ctx
                    .builder()
                    .build_insert_value(
                        arg,
                        ctx.llvm_context().bool_type().const_int(1, false),
                        2,
                        "float_argument",
                    )
                    .or_llvm_err()?
                    .into_struct_value();
            }
            frame.write(ctx, frame.local, u32::from(captures) + i as u32, arg)?;
        }
        Ok(Some(frame))
    }

    fn address(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        base: PointerValue<'ctx>,
        index: u32,
    ) -> Result<PointerValue<'ctx>> {
        // SAFETY: local indices are validated VBC registers. Call indices are
        // bounded by RegRange and the extra receiver and result cells.
        unsafe {
            ctx.builder()
                .build_in_bounds_gep(
                    self.cell,
                    base,
                    &[ctx.types().i64_type().const_int(u64::from(index), false)],
                    "jvp_slot",
                )
                .or_llvm_err()
        }
    }
    fn read(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        base: PointerValue<'ctx>,
        i: u32,
    ) -> Result<StructValue<'ctx>> {
        Ok(ctx
            .builder()
            .build_load(self.cell, self.address(ctx, base, i)?, "jvp_slot_value")
            .or_llvm_err()?
            .into_struct_value())
    }
    fn write(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        base: PointerValue<'ctx>,
        i: u32,
        value: StructValue<'ctx>,
    ) -> Result<()> {
        ctx.builder()
            .build_store(self.address(ctx, base, i)?, value)
            .or_llvm_err()?;
        Ok(())
    }
    fn reg(&self, ctx: &FunctionContext<'_, 'ctx>, r: Reg) -> Result<StructValue<'ctx>> {
        self.read(ctx, self.local, u32::from(r.0))
    }
    pub(super) fn clear(&self, ctx: &FunctionContext<'_, 'ctx>, r: Reg) -> Result<()> {
        if r.0 < self.count {
            self.write(ctx, self.local, u32::from(r.0), self.cell.const_zero())?;
        }
        Ok(())
    }
    fn scope(&self, ctx: &FunctionContext<'_, 'ctx>) -> Result<IntValue<'ctx>> {
        Ok(ctx
            .builder()
            .build_load(ctx.types().i64_type(), self.active, "jvp_scope")
            .or_llvm_err()?
            .into_int_value())
    }
    fn owner(&self, ctx: &FunctionContext<'_, 'ctx>) -> Result<IntValue<'ctx>> {
        Ok(ctx
            .builder()
            .build_load(ctx.types().i64_type(), self.owned, "jvp_owner")
            .or_llvm_err()?
            .into_int_value())
    }
    fn check_return(&self, ctx: &FunctionContext<'_, 'ctx>) -> Result<()> {
        let owner = self.owner(ctx)?;
        let closed = ctx
            .builder()
            .build_int_compare(
                IntPredicate::EQ,
                owner,
                owner.get_type().const_zero(),
                "jvp_owner_closed",
            )
            .or_llvm_err()?;
        guard(
            ctx,
            closed,
            "gradient scope left its owning frame before completion",
        )
    }
    fn package(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        dx: FloatValue<'ctx>,
        stamp: IntValue<'ctx>,
    ) -> Result<StructValue<'ctx>> {
        let b = ctx.builder();
        let result = b
            .build_insert_value(self.cell.const_zero(), dx, 0, "jvp_value")
            .or_llvm_err()?
            .into_struct_value();
        let result = b
            .build_insert_value(result, stamp, 1, "jvp_origin")
            .or_llvm_err()?
            .into_struct_value();
        Ok(b.build_insert_value(
            result,
            ctx.llvm_context().bool_type().const_int(1, false),
            2,
            "jvp_float",
        )
        .or_llvm_err()?
        .into_struct_value())
    }
    fn constant(&self, ctx: &FunctionContext<'_, 'ctx>) -> Result<StructValue<'ctx>> {
        self.package(
            ctx,
            ctx.types().f64_type().const_zero(),
            ctx.types().i64_type().const_zero(),
        )
    }
    fn tangent(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        value: StructValue<'ctx>,
        active: IntValue<'ctx>,
    ) -> Result<(IntValue<'ctx>, FloatValue<'ctx>)> {
        let b = ctx.builder();
        let stamp = b
            .build_extract_value(value, 1, "jvp_stamp")
            .or_llvm_err()?
            .into_int_value();
        let same = b
            .build_int_compare(IntPredicate::EQ, stamp, active, "jvp_same_scope")
            .or_llvm_err()?;
        let open = b
            .build_int_compare(
                IntPredicate::NE,
                active,
                active.get_type().const_zero(),
                "jvp_open",
            )
            .or_llvm_err()?;
        let live = b.build_and(same, open, "jvp_live").or_llvm_err()?;
        let slope = b
            .build_extract_value(value, 0, "jvp_direction")
            .or_llvm_err()?
            .into_float_value();
        Ok((live, self.term(ctx, live, slope)?))
    }
    fn term(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        used: IntValue<'ctx>,
        value: FloatValue<'ctx>,
    ) -> Result<FloatValue<'ctx>> {
        Ok(ctx
            .builder()
            .build_select(
                used,
                value,
                ctx.types().f64_type().const_zero(),
                "jvp_contribution",
            )
            .or_llvm_err()?
            .into_float_value())
    }
    fn require_float(&self, ctx: &FunctionContext<'_, 'ctx>, r: Reg) -> Result<()> {
        self.require_scalar(ctx, r, "forward-mode differentiation requires a Float primal, tangent and output")
    }
    fn require_scalar(&self, ctx: &FunctionContext<'_, 'ctx>, r: Reg, reason: &str) -> Result<()> {
        let real = ctx
            .builder()
            .build_extract_value(self.reg(ctx, r)?, 2, "jvp_is_float")
            .or_llvm_err()?
            .into_int_value();
        guard(ctx, real, reason)
    }
    fn refuse_active(&self, ctx: &FunctionContext<'_, 'ctx>, reason: &str) -> Result<()> {
        let inactive = self.scalar_inactive(ctx)?;
        let disabled = ctx.builder().build_not(super::recording_guards::enabled(ctx)?, "grad_disabled").or_llvm_err()?;
        let allowed = ctx.builder().build_or(inactive, disabled, "jvp_suspended_or_inactive").or_llvm_err()?;
        guard(ctx, allowed, reason)
    }
    pub(super) fn lower_scope(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        op: MlSubOpcode,
        [dst, a, b]: [Reg; 3],
    ) -> Result<()> {
        let word = ctx.types().i64_type();
        if op == MlSubOpcode::JvpSeed {
            if ctx.get_module().get_global("__verum_hessian_id").is_some() {
                let h=self.hessian_scope(ctx)?;
                guard(ctx,ctx.builder().build_int_compare(IntPredicate::EQ,h,word.const_zero(),"jvp_outside_hessian").or_llvm_err()?,"nested numerical recording is unsupported for a vector Hessian")?;
            }
            guard(ctx, super::recording_guards::enabled(ctx)?, "numerical differentiation is disabled in this recording scope")?;
            self.refuse_active(
                ctx,
                "nested gradient recordings require higher-order differentiation",
            )?;
            self.require_float(ctx, a)?;
            self.require_float(ctx, b)?;
            let previous = ctx
                .builder()
                .build_load(word, self.last, "jvp_last")
                .or_llvm_err()?
                .into_int_value();
            let available = ctx
                .builder()
                .build_int_compare(
                    IntPredicate::ULT,
                    previous,
                    word.const_int(u64::MAX - 1, false),
                    "jvp_id_available",
                )
                .or_llvm_err()?;
            guard(ctx, available, "forward-mode scope identifiers exhausted")?;
            let id = ctx
                .builder()
                .build_int_add(previous, word.const_int(1, false), "jvp_new_scope")
                .or_llvm_err()?;
            let seed = as_f64(ctx, ctx.get_register(b.0)?, "jvp_seed")?;
            ctx.builder().build_store(self.last, id).or_llvm_err()?;
            ctx.builder().build_store(self.active, id).or_llvm_err()?;
            ctx.builder().build_store(self.owned, id).or_llvm_err()?;
            self.write(
                ctx,
                self.local,
                u32::from(a.0),
                self.package(ctx, seed, id)?,
            )?;
            ctx.set_register(dst.0, id.into());
        } else {
            let active = self.scope(ctx)?;
            let handle = super::instruction::as_i64(ctx, ctx.get_register(a.0)?, "jvp_handle")?;
            let same = ctx
                .builder()
                .build_int_compare(IntPredicate::EQ, active, handle, "jvp_matching_scope")
                .or_llvm_err()?;
            let owned = ctx
                .builder()
                .build_int_compare(IntPredicate::EQ, self.owner(ctx)?, handle, "jvp_same_frame")
                .or_llvm_err()?;
            let same = ctx
                .builder()
                .build_and(same, owned, "jvp_matching_owner")
                .or_llvm_err()?;
            let open = ctx
                .builder()
                .build_int_compare(
                    IntPredicate::NE,
                    active,
                    word.const_zero(),
                    "jvp_scope_open",
                )
                .or_llvm_err()?;
            guard(
                ctx,
                ctx.builder()
                    .build_and(same, open, "jvp_live_scope")
                    .or_llvm_err()?,
                "expected the matching live forward scope",
            )?;
            self.require_float(ctx, b)?;
            let (_, slope) = self.tangent(ctx, self.reg(ctx, b)?, active)?;
            ctx.builder()
                .build_store(self.active, word.const_zero())
                .or_llvm_err()?;
            ctx.builder()
                .build_store(self.owned, word.const_zero())
                .or_llvm_err()?;
            ctx.set_register(dst.0, slope.into());
            ctx.mark_float_register(dst.0);
            self.write(ctx, self.local, u32::from(dst.0), self.constant(ctx)?)?;
        }
        Ok(())
    }
    fn binary(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        op: BinaryFloatOp,
        a: Reg,
        b: Reg,
    ) -> Result<StructValue<'ctx>> {
        let ir = ctx.builder();
        let scope = self.scope(ctx)?;
        let (left, dx) = self.tangent(ctx, self.reg(ctx, a)?, scope)?;
        let (right, dy) = self.tangent(ctx, self.reg(ctx, b)?, scope)?;
        let x = as_f64(ctx, ctx.get_register(a.0)?, "jvp_x")?;
        let y = as_f64(ctx, ctx.get_register(b.0)?, "jvp_y")?;
        let slope = match op {
            BinaryFloatOp::Add => ir.build_float_add(dx, dy, "jvp_sum").or_llvm_err()?,
            BinaryFloatOp::Sub => ir.build_float_sub(dx, dy, "jvp_difference").or_llvm_err()?,
            BinaryFloatOp::Mul => {
                let a = self.term(
                    ctx,
                    left,
                    ir.build_float_mul(dx, y, "jvp_dx_y").or_llvm_err()?,
                )?;
                let b = self.term(
                    ctx,
                    right,
                    ir.build_float_mul(x, dy, "jvp_x_dy").or_llvm_err()?,
                )?;
                ir.build_float_add(a, b, "jvp_product").or_llvm_err()?
            }
            BinaryFloatOp::Div => {
                let a = self.term(
                    ctx,
                    left,
                    ir.build_float_div(dx, y, "jvp_dx_over_y").or_llvm_err()?,
                )?;
                let dy_x = ir.build_float_mul(dy, x, "jvp_dy_x").or_llvm_err()?;
                let yy = ir.build_float_mul(y, y, "jvp_y_squared").or_llvm_err()?;
                let b = self.term(
                    ctx,
                    right,
                    ir.build_float_div(dy_x, yy, "jvp_dy_over_yy")
                        .or_llvm_err()?,
                )?;
                ir.build_float_sub(a, b, "jvp_quotient").or_llvm_err()?
            }
            _ => {
                self.refuse_active(
                    ctx,
                    "missing a scalar forward rule for this float operation",
                )?;
                return self.constant(ctx);
            }
        };
        let any = ir
            .build_or(left, right, "jvp_depends_on_input")
            .or_llvm_err()?;
        let stamp = ir
            .build_select(
                any,
                scope,
                scope.get_type().const_zero(),
                "jvp_result_scope",
            )
            .or_llvm_err()?
            .into_int_value();
        let active = super::recording_guards::enabled(ctx)?;
        let stamp = ctx.builder().build_select(active, stamp, stamp.get_type().const_zero(), "grad_result_scope").or_llvm_err()?.into_int_value();
        self.package(ctx, slope, stamp)
    }
    fn unary(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        op: UnaryFloatOp,
        src: Reg,
    ) -> Result<StructValue<'ctx>> {
        let b = ctx.builder();
        let scope = self.scope(ctx)?;
        let (live, dx) = self.tangent(ctx, self.reg(ctx, src)?, scope)?;
        let slope = match op {
            UnaryFloatOp::Neg => b.build_float_neg(dx, "jvp_neg").or_llvm_err()?,
            UnaryFloatOp::Abs => {
                let x = as_f64(ctx, ctx.get_register(src.0)?, "jvp_abs_input")?;
                let zero = x.get_type().const_zero();
                let positive = b
                    .build_float_compare(FloatPredicate::OGT, x, zero, "positive_input")
                    .or_llvm_err()?;
                let negative = b
                    .build_float_compare(FloatPredicate::OLT, x, zero, "negative_input")
                    .or_llvm_err()?;
                let neg = b.build_float_neg(dx, "jvp_negative_dx").or_llvm_err()?;
                let branch = b
                    .build_select(negative, neg, zero, "negative_or_zero")
                    .or_llvm_err()?
                    .into_float_value();
                b.build_select(positive, dx, branch, "jvp_abs")
                    .or_llvm_err()?
                    .into_float_value()
            }
            _ => {
                self.refuse_active(
                    ctx,
                    "missing a scalar forward rule for this unary operation",
                )?;
                return self.constant(ctx);
            }
        };
        let stamp = b
            .build_select(
                live,
                scope,
                scope.get_type().const_zero(),
                "jvp_result_scope",
            )
            .or_llvm_err()?
            .into_int_value();
        let active = super::recording_guards::enabled(ctx)?;
        let stamp = ctx.builder().build_select(active, stamp, stamp.get_type().const_zero(), "grad_result_scope").or_llvm_err()?.into_int_value();
        self.package(ctx, slope, stamp)
    }
    fn arguments(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        regs: impl Iterator<Item = Reg>,
    ) -> Result<()> {
        let sentinel = ctx
            .builder()
            .build_insert_value(
                self.cell.const_zero(),
                ctx.types().i64_type().const_all_ones(),
                1,
                "jvp_no_return",
            )
            .or_llvm_err()?
            .into_struct_value();
        self.write(ctx, self.call, 0, sentinel)?;
        for (i, reg) in regs.enumerate() {
            if i + 1 >= CALL_CELLS as usize {
                return Err(LlvmLoweringError::unsupported("invalid tangent call arity"));
            }
            self.write(ctx, self.call, i as u32 + 1, self.reg(ctx, reg)?)?;
        }
        Ok(())
    }
    fn hessian_scope(&self, ctx: &FunctionContext<'_, 'ctx>) -> Result<IntValue<'ctx>> {
        let id = ctx
            .get_module()
            .get_global("__verum_hessian_id")
            .ok_or_else(|| LlvmLoweringError::internal("missing __verum_hessian_id global"))?;
        Ok(ctx
            .builder()
            .build_load(
                ctx.types().i64_type(),
                id.as_pointer_value(),
                "hessian_active",
            )
            .or_llvm_err()?
            .into_int_value())
    }

    fn hessian_id(&self, ctx: &FunctionContext<'_, 'ctx>, reg: Reg) -> Result<IntValue<'ctx>> {
        let b = ctx.builder();
        let value = self.reg(ctx, reg)?;
        let stamp = b
            .build_extract_value(value, 4, "hessian_stamp")
            .or_llvm_err()?
            .into_int_value();
        let id = b
            .build_extract_value(value, 3, "hessian_node")
            .or_llvm_err()?
            .into_int_value();
        let scope = self.hessian_scope(ctx)?;
        let same = b
            .build_int_compare(IntPredicate::EQ, scope, stamp, "same_hessian")
            .or_llvm_err()?;
        let open = b
            .build_int_compare(
                IntPredicate::NE,
                scope,
                scope.get_type().const_zero(),
                "open_hessian",
            )
            .or_llvm_err()?;
        let live = b.build_and(same, open, "hessian_current").or_llvm_err()?;
        let recording = b
            .build_and(
                live,
                super::recording_guards::enabled(ctx)?,
                "hessian_enabled",
            )
            .or_llvm_err()?;
        Ok(
            b.build_select(recording, id, id.get_type().const_zero(), "hessian_operand")
                .or_llvm_err()?
                .into_int_value(),
        )
    }

    fn hessian_cell(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        cell: StructValue<'ctx>,
        id: IntValue<'ctx>,
    ) -> Result<StructValue<'ctx>> {
        let good = ctx
            .builder()
            .build_int_compare(
                IntPredicate::NE,
                id,
                id.get_type().const_all_ones(),
                "hessian_rule_available",
            )
            .or_llvm_err()?;
        guard(
            ctx,
            good,
            "no second-order rule or storage for the reached scalar operation",
        )?;
        let b = ctx.builder();
        let cell = b
            .build_insert_value(cell, id, 3, "hessian_node")
            .or_llvm_err()?
            .into_struct_value();
        Ok(
            b.build_insert_value(cell, self.hessian_scope(ctx)?, 4, "hessian_generation")
                .or_llvm_err()?
                .into_struct_value(),
        )
    }

    fn hessian_binary(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        op: BinaryFloatOp,
        a: Reg,
        b: Reg,
        cell: StructValue<'ctx>,
    ) -> Result<StructValue<'ctx>> {
        let Some(function) = ctx.get_module().get_function("__verum_hessian_binary") else {
            return Ok(cell);
        };
        let opcode = match op {
            BinaryFloatOp::Add => 0,
            BinaryFloatOp::Sub => 1,
            BinaryFloatOp::Mul => 2,
            BinaryFloatOp::Div => 3,
            _ => 255,
        };
        let op = ctx.llvm_context().i32_type().const_int(opcode, false);
        let x = as_f64(ctx, ctx.get_register(a.0)?, "hess_x")?;
        let y = as_f64(ctx, ctx.get_register(b.0)?, "hess_y")?;
        let args = [
            op.into(),
            self.hessian_id(ctx, a)?.into(),
            self.hessian_id(ctx, b)?.into(),
            x.into(),
            y.into(),
        ];
        let node = ctx
            .builder()
            .build_call(function, &args, "hessian_binary")
            .or_llvm_err()?
            .basic_value_or("Hessian rule returned void")?
            .into_int_value();
        self.hessian_cell(ctx, cell, node)
    }

    pub(super) fn hessian_load(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        dst: u16,
        owner: PointerValue<'ctx>,
        index: IntValue<'ctx>,
    ) -> Result<()> {
        let Some(function) = ctx.get_module().get_function("__verum_hessian_coordinate") else {
            return Ok(());
        };
        let id = ctx
            .builder()
            .build_call(
                function,
                &[owner.into(), index.into()],
                "hessian_coordinate",
            )
            .or_llvm_err()?
            .basic_value_or("missing Hessian coordinate")?
            .into_int_value();
        let zero = ctx.types().i64_type().const_zero();
        let id = ctx
            .builder()
            .build_select(
                super::recording_guards::enabled(ctx)?,
                id,
                zero,
                "hessian_load_enabled",
            )
            .or_llvm_err()?
            .into_int_value();
        let dynamic_float = ctx
            .builder()
            .build_int_compare(IntPredicate::NE, id, zero, "hessian_coordinate_is_float")
            .or_llvm_err()?;
        let declared_float = ctx.is_float_register(dst) || ctx.is_prescan_float_register(dst);
        let float = if declared_float {
            ctx.types().bool_type().const_int(1, false)
        } else {
            dynamic_float
        };
        let cell = ctx
            .builder()
            .build_insert_value(self.cell.const_zero(), float, 2, "hessian_slot_float")
            .or_llvm_err()?
            .into_struct_value();
        let cell = self.hessian_cell(ctx, cell, id)?;
        self.write(ctx, self.local, u32::from(dst), cell)
    }

    pub(super) fn lower_hessian(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        data: &[u8],
    ) -> Result<()> {
        let (dst, arg, output, direction) = verum_vbc::encoding::decode_hessian_operands(data)
            .map_err(|e| LlvmLoweringError::unsupported(e.to_string()))?;
        let word = ctx.types().i64_type();
        if let Some(output) = output {
            let token = super::instruction::as_i64(ctx, ctx.get_register(arg.0)?, "hessian_token")?;
            let owned = ctx
                .builder()
                .build_load(word, self.owned, "hessian_owned")
                .or_llvm_err()?
                .into_int_value();
            guard(
                ctx,
                ctx.builder()
                    .build_int_compare(IntPredicate::EQ, token, owned, "owns_hessian")
                    .or_llvm_err()?,
                "expected the matching live Hessian scope",
            )?;
            self.require_float(ctx, output)?;
            let value = as_f64(ctx, ctx.get_register(output.0)?, "hessian_output")?;
            let finite = ctx
                .get_module()
                .get_function("hess_finite")
                .ok_or_else(|| LlvmLoweringError::internal("missing finite Float check"))?;
            let finite = ctx
                .builder()
                .build_call(finite, &[value.into()], "finite_hessian_output")
                .or_llvm_err()?
                .basic_value_or("missing Float check")?
                .into_int_value();
            guard(ctx, finite, "expected a finite Hessian output")?;
            let id = self.hessian_id(ctx, output)?;
            let mut args = verum_common::List::<verum_llvm::values::BasicMetadataValueEnum>::new();
            args.push(token.into());
            args.push(id.into());
            let symbol = if let Some(direction) = direction {
                let source =
                    ctx.reference_value_view(direction.0, ctx.get_register(direction.0)?)?;
                let owner = super::instruction::as_ptr(ctx, source, "hessian_direction_list")?;
                let shape = ctx
                    .get_module()
                    .get_function("__verum_hessian_direction_shape")
                    .ok_or_else(|| LlvmLoweringError::internal("missing Hessian direction layout check"))?;
                let valid = ctx
                    .builder()
                    .build_call(shape, &[owner.into()], "hessian_direction_matches")
                    .or_llvm_err()?
                    .basic_value_or("missing Hessian direction shape")?
                    .into_int_value();
                guard(
                    ctx,
                    valid,
                    "expected one Hessian direction per input coordinate",
                )?;
                args.push(owner.into());
                "__verum_hessian_product"
            } else {
                "__verum_hessian_end"
            };
            let function = ctx
                .get_module()
                .get_function(symbol)
                .ok_or_else(|| LlvmLoweringError::internal("missing Hessian finalizer function"))?;
            let list = ctx
                .builder()
                .build_call(function, &args, "hessian_matrix_storage")
                .or_llvm_err()?
                .basic_value_or("missing Hessian matrix")?
                .into_pointer_value();
            guard(
                ctx,
                ctx.builder()
                    .build_is_not_null(list, "valid_hessian_matrix")
                    .or_llvm_err()?,
                "invalid Hessian result or scope",
            )?;
            ctx.builder()
                .build_store(self.owned, word.const_zero())
                .or_llvm_err()?;
            ctx.set_register(dst.0, list.into());
            ctx.mark_list_register(dst.0);
        } else {
            self.refuse_active(
                ctx,
                "nested numerical recording is unsupported for a vector Hessian",
            )?;
            guard(
                ctx,
                super::recording_guards::enabled(ctx)?,
                "numerical differentiation is disabled in this recording scope",
            )?;
            let src = ctx.reference_value_view(arg.0, ctx.get_register(arg.0)?)?;
            let owner = super::instruction::as_ptr(ctx, src, "hessian_list_owner")?;
            let function = ctx
                .get_module()
                .get_function("__verum_hessian_begin")
                .ok_or_else(|| LlvmLoweringError::internal("missing __verum_hessian_begin function"))?;
            let token = ctx
                .builder()
                .build_call(function, &[owner.into()], "hessian_open")
                .or_llvm_err()?
                .basic_value_or("missing Hessian scope")?
                .into_int_value();
            guard(
                ctx,
                ctx.builder()
                    .build_int_compare(
                        IntPredicate::NE,
                        token,
                        word.const_zero(),
                        "valid_hessian_point",
                    )
                    .or_llvm_err()?,
                "invalid Hessian input, scope or allocation",
            )?;
            ctx.builder().build_store(self.owned, token).or_llvm_err()?;
            ctx.set_register(dst.0, token.into());
        }
        Ok(())
    }

    pub(super) fn reject_hessian_store(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        src: Reg,
    ) -> Result<()> {
        if ctx.get_module().get_global("__verum_hessian_id").is_none() {
            return Ok(());
        }
        let id = self.hessian_id(ctx, src)?;
        let safe = ctx
            .builder()
            .build_int_compare(
                IntPredicate::EQ,
                id,
                id.get_type().const_zero(),
                "independent_storage_value",
            )
            .or_llvm_err()?;
        guard(
            ctx,
            safe,
            "cannot carry a differentiated Float through this storage operation",
        )
    }

    // An ordinary record may carry control data (for example an integer
    // recording token). Without field-level adjoints, a live scalar may
    // not enter that storage. A zero tangent still has an active origin.
    fn require_untracked(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        src: Reg,
    ) -> Result<()> {
        self.reject_hessian_store(ctx, src)?;
        let (live, _) = self.tangent(ctx, self.reg(ctx, src)?, self.scope(ctx)?)?;
        let recording = ctx.builder().build_and(
            live, super::recording_guards::enabled(ctx)?, "tracked_storage_source"
        ).or_llvm_err()?;
        let safe = ctx.builder().build_not(recording, "untracked_storage_source").or_llvm_err()?;
        guard(ctx, safe, "cannot carry a differentiated Float through this storage operation")
    }

    pub(super) fn before(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        op: &Instruction,
    ) -> Result<Transfer<'ctx>> {
        use Instruction::*;
        if ctx.get_module().get_global("__verum_hessian_id").is_some() {
            match op {
                SetE { value, .. }
                | ProgramStaticSet { value, .. }
                | SetVariantData { value, .. }
                | ListPush { val: value, .. } => self.reject_hessian_store(ctx, *value)?,
                NewClosure { captures, .. } => {
                    for reg in captures {
                        self.reject_hessian_store(ctx, *reg)?;
                    }
                }
                MathExtended { sub_op, operands }
                    if super::dense_hessian::unary(*sub_op).is_none() =>
                {
                    let mut pos = 0;
                    let _dst = verum_vbc::encoding::decode_reg(operands, &mut pos)
                        .map_err(|e| LlvmLoweringError::unsupported(e.to_string()))?;
                    while pos < operands.len() {
                        let reg = verum_vbc::encoding::decode_reg(operands, &mut pos)
                            .map_err(|e| LlvmLoweringError::unsupported(e.to_string()))?;
                        let id = self.hessian_id(ctx, reg)?;
                        guard(
                            ctx,
                            ctx.builder()
                                .build_int_compare(
                                    IntPredicate::EQ,
                                    id,
                                    id.get_type().const_zero(),
                                    "hessian_missing_rule",
                                )
                                .or_llvm_err()?,
                            "no second-order rule for the reached scalar operation",
                        )?;
                    }
                }
                _ => {}
            }
        }
        Ok(match op {
            GradBegin { .. } | GradEnd { .. } => Transfer::None,
            // New allocates empty storage. The paired write cannot silently
            // drop a dependency, and the read must have a non-scalar owner.
            New { .. } => Transfer::None,
            SetF { value, .. } | SetFieldNamed { value, .. } => {
                self.require_untracked(ctx, *value)?;
                Transfer::None
            }
            GetF { obj, .. } | GetFieldNamed { obj, .. } => {
                self.require_untracked(ctx, *obj)?;
                Transfer::None
            }
            // A user destructor enters a real call frame, even though VBC has
            // no Call here. Its receiver must not inherit an earlier argument.
            DropTyped { src, type_ref }
                if !verum_vbc::drop_plan::has_trivial_cleanup(type_ref) =>
            {
                self.arguments(ctx, std::iter::once(*src))?;
                Transfer::None
            }
            TensorExtended { sub_op, .. }
                if *sub_op == verum_vbc::instruction::TensorSubOpcode::ModuleBackward as u8 =>
            {
                Transfer::None
            }
            GetE{dst,arr,idx} if ctx.get_module().get_global("__verum_hessian_id").is_some() => {
                let receiver=ctx.reference_value_view(arr.0,ctx.get_register(arr.0)?)?;
                let owner=super::instruction::as_ptr(ctx,receiver,"hessian_index_owner")?;
                let index=super::instruction::as_i64(ctx,ctx.get_register(idx.0)?,"hessian_index")?;
                Transfer::HessianIndexed(*dst,owner,index)
            }
            Mov { dst, src } | Clone { dst, src } | CloneTyped { dst, src, .. } => {
                Transfer::Register(*dst, self.reg(ctx, *src)?)
            }
            LoadF { dst, .. } => Transfer::Register(*dst, self.constant(ctx)?),
            LoadK { dst, const_id }
                if matches!(
                    ctx.vbc_module()
                        .and_then(|m| m.constants.get(*const_id as usize)),
                    Some(Constant::Float(_))
                ) =>
            {
                Transfer::Register(*dst, self.constant(ctx)?)
            }
            BinaryF { op, dst, a, b } => Transfer::Register(*dst,self.hessian_binary(ctx,*op,*a,*b,self.binary(ctx,*op,*a,*b)?)?),
            UnaryF { op, dst, src } if ctx.get_module().get_function("__verum_hessian_unary").is_some() => {
                let cell=self.unary(ctx,*op,*src)?;
                let id=self.hessian_id(ctx,*src)?;
                let primal=as_f64(ctx,ctx.get_register(src.0)?,"hess_unary_input")?;
                Transfer::HessianUnary(*dst,*op,id,primal,cell)
            }
            UnaryF { op, dst, src } => Transfer::Register(*dst, self.unary(ctx, *op, *src)?),
            MathExtended { sub_op, operands }
                if ctx.get_module().get_function("__verum_hessian_unary").is_some() && super::dense_hessian::unary(*sub_op).is_some() => {
                let Some(op) = super::dense_hessian::unary(*sub_op) else {
                    return Err(LlvmLoweringError::internal("missing Hessian unary op"));
                };
                let mut pos=0;
                let dst=verum_vbc::encoding::decode_reg(operands,&mut pos).map_err(|e|LlvmLoweringError::unsupported(e.to_string()))?;
                let src=verum_vbc::encoding::decode_reg(operands,&mut pos).map_err(|e|LlvmLoweringError::unsupported(e.to_string()))?;
                if pos!=operands.len() { return Err(LlvmLoweringError::unsupported("invalid unary numeric operand count")); }
                let cell=self.unary(ctx,op,src)?;
                Transfer::HessianUnary(dst,op,self.hessian_id(ctx,src)?,as_f64(ctx,ctx.get_register(src.0)?,"hess_unary_input")?,cell)
            }
            Call { dst, args, .. }
            | CallG { dst, args, .. }
            | CallClosure { dst, args, .. }
            | CallClosureTyped { dst, args, .. } => {
                self.arguments(ctx, args.iter())?;
                Transfer::Returned(*dst)
            }
            CallM {
                dst,
                receiver,
                args,
                ..
            } => {
                self.arguments(ctx, std::iter::once(*receiver).chain(args.iter()))?;
                Transfer::Returned(*dst)
            }
            TailCall { args, .. } => {
                self.check_return(ctx)?;
                self.arguments(ctx, args.iter())?;
                Transfer::None
            }
            Ret { value } => {
                self.check_return(ctx)?;
                self.write(ctx, self.call, 0, self.reg(ctx, *value)?)?;
                Transfer::None
            }
            RetV => {
                self.check_return(ctx)?;
                self.write(ctx, self.call, 0, self.cell.const_zero())?;
                Transfer::None
            }
            Raw {
                opcode: Opcode::MlExtended,
                data,
            } if operation(data).is_some() || super::recording_guards::operation(data) || super::dense_hessian::operation(data) => Transfer::None,
            NewClosure { captures, .. } if captures.is_empty() => Transfer::None,
            ProgramStaticGet { slot, .. } | ProgramStaticSet { slot, .. }
                if ctx
                    .get_module()
                    .get_global_metadata_size(&format!("verum.forward.integer_static.{slot}"))
                    != 0 =>
            {
                Transfer::None
            }
            LoadI { .. }
            | BinaryI { .. }
            | UnaryI { .. }
            | LoadK { .. }
            | LoadUnit { .. }
            | LoadTrue { .. }
            | LoadFalse { .. }
            | CmpI { .. }
            | CmpF { .. }
            | CmpU { .. }
            | TypeResource { .. }
            | TypeIdentity { .. }
            | Jmp { .. }
            | JmpIf { .. }
            | JmpNot { .. }
            | JmpCmp { .. }
            | Nop
            | Assert { .. }
            | TryBegin { .. }
            | TryEnd
            | DropTyped { .. }
            | DropRef { .. } => Transfer::None,
            _ => {
                self.refuse_active(ctx, "no forward differentiation rule for this instruction")?;
                Transfer::None
            }
        })
    }
    pub(super) fn after(
        &self,
        ctx: &FunctionContext<'_, 'ctx>,
        transfer: Transfer<'ctx>,
    ) -> Result<()> {
        match transfer {
            Transfer::None => {}
            Transfer::HessianIndexed(dst,owner,index) => self.hessian_load(ctx,dst.0,owner,index)?,
            Transfer::HessianUnary(dst,op,input,x,cell) => {
                let y=as_f64(ctx,ctx.get_register(dst.0)?,"hess_primal_output")?;
                let func=ctx.get_module().get_function("__verum_hessian_unary")
                    .ok_or_else(|| LlvmLoweringError::internal("missing __verum_hessian_unary function"))?;
                let opcode=ctx.llvm_context().i32_type().const_int(u64::from(op as u8),false);
                let args=[opcode.into(),input.into(),x.into(),y.into()];
                let id=ctx.builder().build_call(func,&args,"hessian_unary").or_llvm_err()?.basic_value_or("missing Hessian unary result")?.into_int_value();
                let attached=self.hessian_cell(ctx,cell,id)?;
                self.write(ctx,self.local,u32::from(dst.0),attached)?;
            }
            Transfer::Register(dst, value) => {
                self.write(ctx, self.local, u32::from(dst.0), value)?
            }
            Transfer::Returned(dst) if !ctx.current_block_has_terminator() => {
                let value = self.read(ctx, self.call, 0)?;
                let stamp = ctx
                    .builder()
                    .build_extract_value(value, 1, "jvp_return_stamp")
                    .or_llvm_err()?
                    .into_int_value();
                let returned = ctx
                    .builder()
                    .build_int_compare(
                        IntPredicate::NE,
                        stamp,
                        stamp.get_type().const_all_ones(),
                        "jvp_selected_return",
                    )
                    .or_llvm_err()?;
                let inactive = self.scalar_inactive(ctx)?;
                guard(
                    ctx,
                    ctx.builder()
                        .build_or(returned, inactive, "jvp_known_return")
                        .or_llvm_err()?,
                    "selected function has no forward differentiation rule",
                )?;
                self.write(ctx, self.local, u32::from(dst.0), value)?;
            }
            Transfer::Returned(_) => {}
        }
        Ok(())
    }
}

pub(super) fn guard(ctx: &FunctionContext<'_, '_>, valid: IntValue<'_>, reason: &str) -> Result<()> {
    let good = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "jvp_continue");
    let bad = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "jvp_refuse");
    ctx.builder()
        .build_conditional_branch(valid, good, bad)
        .or_llvm_err()?;
    ctx.builder().position_at_end(bad);
    emit_runtime_abort(ctx, reason, "jvp_error")?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    ctx.builder().position_at_end(good);
    Ok(())
}
