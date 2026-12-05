//! Directional derivatives follow the actual scalar instructions and VBC calls.
//! Each live function owns its tangent registers. A thread-local argument and
//! result area hands those values across existing native calling conventions.
use super::{
    context::FunctionContext,
    error::{BuildExt, LlvmLoweringError, Result},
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

fn cell_type(context: &Context) -> StructType<'_> {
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
    for function in source.functions.iter().filter(|f| reachable(f.id.0)) {
        let mut observe = |instruction: &Instruction| {
            if let Instruction::Raw { opcode: Opcode::MlExtended, data } = instruction {
                needed |= operation(data).is_some();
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
        if needed && guards { break; }
    }
    if guards {
        if source.header.version_minor < verum_vbc::format::GRAD_RECORDING_GUARD_VERSION {
            return Err(LlvmLoweringError::unsupported("gradient recording guards require VBC 2.123"));
        }
        super::recording_guards::install(context, module)?;
    }
    if needed {
        let word = context.i64_type();
        for name in [ACTIVE, LAST] {
            let global = module.add_global(word, None, name);
            global.set_initializer(&word.const_zero());
            local_to_thread(module, global);
        }
        let cells = cell_type(context).array_type(CALL_CELLS);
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
    owned: PointerValue<'ctx>,
    last: PointerValue<'ctx>,
    call: PointerValue<'ctx>,
    local: PointerValue<'ctx>,
    count: u16,
    cell: StructType<'ctx>,
}

pub(super) enum Transfer<'ctx> {
    None,
    Register(Reg, StructValue<'ctx>),
    Returned(Reg),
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
        let cell = cell_type(ctx.llvm_context());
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
        let frame = Self {
            active: active.as_pointer_value(),
            owned,
            last: m.get_global(LAST).unwrap().as_pointer_value(),
            call: m.get_global(CALL).unwrap().as_pointer_value(),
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
            "forward scope left its owning frame before completion",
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
        let real = ctx
            .builder()
            .build_extract_value(self.reg(ctx, r)?, 2, "jvp_is_float")
            .or_llvm_err()?
            .into_int_value();
        guard(
            ctx,
            real,
            "forward-mode differentiation requires a Float primal, tangent and output",
        )
    }
    fn refuse_active(&self, ctx: &FunctionContext<'_, 'ctx>, reason: &str) -> Result<()> {
        let inactive = ctx
            .builder()
            .build_int_compare(
                IntPredicate::EQ,
                self.scope(ctx)?,
                ctx.types().i64_type().const_zero(),
                "jvp_inactive",
            )
            .or_llvm_err()?;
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
    pub(super) fn before(
        &self,
        ctx: &mut FunctionContext<'_, 'ctx>,
        op: &Instruction,
    ) -> Result<Transfer<'ctx>> {
        use Instruction::*;
        Ok(match op {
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
            BinaryF { op, dst, a, b } => Transfer::Register(*dst, self.binary(ctx, *op, *a, *b)?),
            UnaryF { op, dst, src } => Transfer::Register(*dst, self.unary(ctx, *op, *src)?),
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
            } if operation(data).is_some() || super::recording_guards::operation(data) => Transfer::None,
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
                let inactive = ctx
                    .builder()
                    .build_int_compare(
                        IntPredicate::EQ,
                        self.scope(ctx)?,
                        stamp.get_type().const_zero(),
                        "jvp_return_inactive",
                    )
                    .or_llvm_err()?;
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
