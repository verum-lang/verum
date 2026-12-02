use super::*;
use verum_common::{Map, OrderedSet, Text};
use verum_vbc::instruction::RegRange;
use verum_vbc::module::VbcModule;

fn native_method(
    module: &VbcModule,
    context: u32,
    member: usize,
    receiver: &TypeRef,
    target: FunctionId,
) -> Result<FunctionId> {
    module
        .specialized_context_method(context, member, receiver, target)
        .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?
        .ok_or_else(|| {
            LlvmLoweringError::unsupported("missing specialized structural context method")
        })
}

pub(super) fn provide<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    context: u32,
    value: Reg,
    receiver: &TypeRef,
    methods: &[FunctionId],
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("structural context requires its VBC module")?;
    module
        .validate_context_methods(context, receiver, methods)
        .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
    let word = ctx.llvm_context().i32_type();
    let mut ids = Vec::with_capacity(methods.len() + 1);
    ids.push(word.const_int(methods.len() as u64, false));
    for (member, target) in methods.iter().enumerate() {
        let id = native_method(module, context, member, receiver, *target)?;
        ids.push(word.const_int(u64::from(id.0), false));
    }
    let array = word.const_array(&ids);
    let llvm = ctx.get_module();
    let table = llvm.add_global(array.get_type(), None, "context.method.table");
    table.set_initializer(&array);
    table.set_constant(true);
    table.set_linkage(verum_llvm::module::Linkage::Private);
    lower_ctx_provide(ctx, context, value)?;
    let slot = ctx_bridge_slot(ctx, context)?;
    let bind = llvm
        .get_function("verum_ctx_bind_methods")
        .unwrap_or_else(|| {
            let signature = ctx.llvm_context().void_type().fn_type(
                &[word.into(), table.as_pointer_value().get_type().into()],
                false,
            );
            llvm.add_function("verum_ctx_bind_methods", signature, None)
        });
    ctx.builder()
        .build_call(
            bind,
            &[
                word.const_int(u64::from(slot), false).into(),
                table.as_pointer_value().into(),
            ],
            "",
        )
        .or_llvm_err()?;
    Ok(())
}

fn collect_targets(module: &VbcModule) -> Result<Map<(u32, u16), OrderedSet<u32>>> {
    let mut targets = Map::new();
    for owner in &module.functions {
        if !owner.type_params.is_empty() {
            continue;
        }
        let decoded;
        let body = if let Some(instructions) = &owner.instructions {
            instructions.as_slice()
        } else {
            let bytes = module
                .bytecode
                .get(owner.bytecode_offset as usize..)
                .and_then(|bytes| bytes.get(..owner.bytecode_length as usize))
                .or_internal("invalid structural provider body range")?;
            decoded = verum_vbc::bytecode::decode_instructions(bytes)
                .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
            &decoded
        };
        for instruction in body {
            if let Instruction::ProvideContextMethods {
                ctx_type,
                receiver,
                methods,
                ..
            } = instruction
            {
                for (ordinal, target) in methods.iter().enumerate() {
                    let member = u16::try_from(ordinal).map_err(|_| {
                        LlvmLoweringError::unsupported("too many structural context methods")
                    })?;
                    let selected = native_method(module, *ctx_type, ordinal, receiver, *target)?;
                    targets
                        .entry((*ctx_type, member))
                        .or_insert_with(OrderedSet::new)
                        .insert(selected.0);
                }
            }
        }
    }
    Ok(targets)
}

pub(super) fn call<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    receiver: Reg,
    context: u32,
    member: u16,
    args: &RegRange,
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("structural context requires its VBC module")?;
    let collect = || collect_targets(module).map_err(|error| Text::from(error.to_string()));
    let fallback;
    let targets = if let Some(index) = ctx.func_name_index() {
        index.structural_context_targets.get_or_init(collect)
    } else {
        fallback = collect();
        &fallback
    }
    .as_ref()
    .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
    let targets: Vec<_> = targets
        .get(&(context, member))
        .into_iter()
        .flat_map(|ids| ids.iter().copied().map(FunctionId))
        .collect();
    let llvm = ctx.get_module();
    let llvm_ctx = ctx.llvm_context();
    let word = llvm_ctx.i32_type();
    let lookup = llvm.get_function("verum_ctx_method").unwrap_or_else(|| {
        llvm.add_function(
            "verum_ctx_method",
            word.fn_type(
                &[word.into(), llvm_ctx.i64_type().into(), word.into()],
                false,
            ),
            None,
        )
    });
    let slot = ctx_bridge_slot(ctx, context)?;
    let supplied = as_i64(ctx, ctx.get_register(receiver.0)?, "context.receiver")?;
    let selector = ctx
        .builder()
        .build_call(
            lookup,
            &[
                word.const_int(u64::from(slot), false).into(),
                supplied.into(),
                word.const_int(u64::from(member), false).into(),
            ],
            "context.method",
        )
        .or_llvm_err()?
        .basic_value_or("missing selected context method")?
        .into_int_value();
    let absent = llvm_ctx.append_basic_block(ctx.function(), "context.missing");
    let join = llvm_ctx.append_basic_block(ctx.function(), "context.result");
    let cases: Vec<_> = targets
        .iter()
        .map(|id| {
            (
                word.const_int(u64::from(id.0), false),
                llvm_ctx.append_basic_block(ctx.function(), "context.target"),
            )
        })
        .collect();
    ctx.builder()
        .build_switch(selector, absent, &cases)
        .or_llvm_err()?;
    ctx.position_at_end(absent);
    emit_runtime_abort(
        ctx,
        "missing checked structural context provider",
        "context_method",
    )?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    let mut incoming = Vec::new();
    for (id, (_, block)) in targets.iter().zip(cases) {
        ctx.position_at_end(block);
        let target = module
            .get_function(*id)
            .or_internal("context method lost its declaration")?;
        let name = module
            .get_string(target.name)
            .or_internal("context method lost its name")?;
        lower_selected_method(
            ctx,
            dst,
            receiver,
            args,
            name,
            Some(target),
            Some(target.return_type.clone()),
            None,
            false,
        )?;
        let result = ctx.get_register(dst.0)?;
        let exit = ctx
            .builder()
            .get_insert_block()
            .or_internal("missing structural context return block")?;
        ctx.builder()
            .build_unconditional_branch(join)
            .or_llvm_err()?;
        incoming.push((result, exit));
    }
    ctx.position_at_end(join);
    let Some((first, _)) = incoming.first() else {
        ctx.set_register(dst.0, llvm_ctx.i64_type().get_undef().into());
        return Ok(());
    };
    let phi = ctx
        .builder()
        .build_phi(first.get_type(), "context.value")
        .or_llvm_err()?;
    for (value, block) in &incoming {
        if value.get_type() != first.get_type() {
            return Err(LlvmLoweringError::unsupported(
                "context methods return incompatible native representations",
            ));
        }
        phi.add_incoming(&[(value, *block)]);
    }
    ctx.set_register(dst.0, phi.as_basic_value());
    Ok(())
}
