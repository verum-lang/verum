use super::context::FunctionContext;
use super::error::{BuildExt, CallSiteExt, LlvmLoweringError, OptionExt, Result};
use verum_common::{List, Map, Set};
use verum_llvm::context::Context;
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::module::{Linkage, Module};
use verum_llvm::values::{FunctionValue, PointerValue};
use verum_vbc::{FunctionId, VbcModule};

/// Recover a declaration's final storage write. An initializer expression may
/// itself assign other statics before it publishes its own result.
pub(super) fn thread_declarations(module: &VbcModule) -> Result<Map<FunctionId, u16>> {
    let constructors: Set<_> = module.global_ctors.iter().map(|(id, _)| *id).collect();
    let mut declarations = Map::new();
    for function in &module.functions {
        if !constructors.contains(&function.id)
            || !module
                .get_string(function.name)
                .is_some_and(|name| name.starts_with("__tls_init_"))
        {
            continue;
        }
        let decoded;
        let body = if let Some(instructions) = &function.instructions {
            instructions.as_slice()
        } else {
            let bytes = module
                .bytecode
                .get(function.bytecode_offset as usize..)
                .and_then(|tail| tail.get(..function.bytecode_length as usize))
                .or_internal("invalid static initializer bytecode range")?;
            decoded = verum_vbc::bytecode::decode_instructions(bytes)
                .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
            decoded.as_slice()
        };
        if let Some(destination) = verum_vbc::module::static_initializer_destination(body)
            && destination.thread_local
        {
            let slot = u16::try_from(destination.slot)
                .map_err(|_| LlvmLoweringError::internal("invalid declared TLS slot"))?;
            declarations.insert(function.id, slot);
        }
    }
    Ok(declarations)
}

pub(super) fn install_thread_slots(
    module: &Module<'_>,
    declarations: &Map<FunctionId, u16>,
) -> Result<()> {
    for slot in declarations.values() {
        let name = format!("verum.static.thread.{slot}");
        if module.get_global_metadata_size(&name) == 0 {
            let node = module.get_context().metadata_node(&[]);
            module
                .add_global_metadata(&name, &node)
                .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
        }
    }
    Ok(())
}

/// A scalar's raw view addresses the same native word as ordinary assignment.
/// A flat wide static owns inline storage of its declared byte width.
pub(super) fn raw_address<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    slot: u16,
    width: Option<u16>,
) -> Result<PointerValue<'ctx>> {
    let module = ctx.get_module();
    let thread = module.get_global_metadata_size(&format!("verum.static.thread.{slot}")) != 0;
    let thread_word = if thread {
        let address = module
            .get_function("verum_tls_slot_address")
            .or_missing_fn("verum_tls_slot_address")?;
        let id = ctx.types().i64_type().const_int(u64::from(slot), false);
        Some(
            ctx.builder()
                .build_call(address, &[id.into()], "thread_static")
                .or_llvm_err()?
                .basic_value_or("missing thread static address")?
                .into_pointer_value(),
        )
    } else {
        None
    };
    match width {
        Some(0) => Err(LlvmLoweringError::internal("empty raw static storage")),
        None | Some(1..=8) => Ok(
            thread_word.unwrap_or_else(|| super::instruction::program_static_address(ctx, slot))
        ),
        Some(size) => {
            let name = format!("__verum_wide_static_{slot}");
            let storage = ctx.llvm_context().i8_type().array_type(u32::from(size));
            let cell = module.get_global(&name).unwrap_or_else(|| {
                let cell = module.add_global(storage, None, &name);
                cell.set_initializer(&storage.const_zero());
                cell.set_alignment(16);
                cell.set_linkage(Linkage::Internal);
                if thread {
                    cell.set_thread_local(true);
                    if super::target_triple::target_is_linux(module) {
                        cell.set_thread_local_mode(Some(
                            verum_llvm::ThreadLocalMode::InitialExecTLSModel,
                        ));
                    }
                }
                cell
            });
            if cell.get_value_type() != storage.into() {
                return Err(LlvmLoweringError::internal(
                    "inconsistent raw static storage width",
                ));
            }
            Ok(cell.as_pointer_value())
        }
    }
}

/// A successful constructor belongs to its storage scope. Both the ordered
/// program bootstrap and later workers enter through the same completion cell.
fn once<'ctx>(
    ctx: &'ctx Context,
    module: &Module<'ctx>,
    target: FunctionValue<'ctx>,
    id: FunctionId,
    thread: bool,
) -> Result<FunctionValue<'ctx>> {
    let bit = ctx.bool_type();
    let completed = module.add_global(bit, None, &format!("__verum_static_done_{}", id.0));
    completed.set_initializer(&bit.const_zero());
    completed.set_linkage(Linkage::Internal);
    if thread {
        completed.set_thread_local(true);
        if super::target_triple::target_is_linux(module) {
            completed.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
        }
    }
    let wrapper = module.add_function(
        &format!("__verum_init_static_{}", id.0),
        ctx.void_type().fn_type(&[], false),
        Some(Linkage::Internal),
    );
    let entry = ctx.append_basic_block(wrapper, "entry");
    let call = ctx.append_basic_block(wrapper, "initialize");
    let done = ctx.append_basic_block(wrapper, "done");
    let builder = ctx.create_builder();
    builder.position_at_end(entry);
    let ready = builder
        .build_load(bit, completed.as_pointer_value(), "completed")
        .or_llvm_err()?
        .into_int_value();
    builder
        .build_conditional_branch(ready, done, call)
        .or_llvm_err()?;
    builder.position_at_end(call);
    builder.build_call(target, &[], "").or_llvm_err()?;
    builder
        .build_store(completed.as_pointer_value(), bit.const_all_ones())
        .or_llvm_err()?;
    builder.build_unconditional_branch(done).or_llvm_err()?;
    builder.position_at_end(done);
    builder.build_return(None).or_llvm_err()?;
    Ok(wrapper)
}

fn dispatch<'ctx>(
    ctx: &'ctx Context,
    module: &Module<'ctx>,
    name: &str,
    targets: &[FunctionValue<'ctx>],
) -> Result<()> {
    let word = ctx.i32_type();
    let bit = ctx.bool_type();
    let function = module.add_function(name, bit.fn_type(&[word.into()], false), None);
    let builder = ctx.create_builder();
    let entry = ctx.append_basic_block(function, "entry");
    let end = ctx.append_basic_block(function, "end");
    let mut cases = List::with_capacity(targets.len());
    for (index, target) in targets.iter().enumerate() {
        let block = ctx.append_basic_block(function, "constructor");
        cases.push((word.const_int(index as u64, false), block));
        builder.position_at_end(block);
        builder.build_call(*target, &[], "").or_llvm_err()?;
        builder
            .build_return(Some(&bit.const_all_ones()))
            .or_llvm_err()?;
    }
    builder.position_at_end(entry);
    let index = function
        .get_first_param()
        .or_internal("missing constructor index")?
        .into_int_value();
    builder.build_switch(index, end, &cases).or_llvm_err()?;
    builder.position_at_end(end);
    builder
        .build_return(Some(&bit.const_zero()))
        .or_llvm_err()?;
    Ok(())
}

pub(super) fn emit<'ctx>(
    ctx: &'ctx Context,
    module: &Module<'ctx>,
    constructors: &[(FunctionId, FunctionValue<'ctx>)],
    threads: &Map<FunctionId, u16>,
) -> Result<()> {
    let mut all = List::with_capacity(constructors.len());
    let mut local = List::new();
    let mut seen = Set::new();
    for &(id, target) in constructors {
        if !seen.insert(id) {
            continue;
        }
        let thread = threads.contains_key(&id);
        let wrapper = once(ctx, module, target, id, thread)?;
        all.push(wrapper);
        if thread {
            local.push(wrapper);
        }
    }
    dispatch(ctx, module, "__verum_invoke_static", &all)?;
    dispatch(ctx, module, "__verum_invoke_thread_static", &local)?;
    let bytes = MemoryBuffer::create_from_memory_range_copy(
        include_bytes!("static_initialization.ll"),
        "VBC static initialization",
    );
    let ir = ctx
        .create_module_from_ir(bytes)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    ir.set_triple(&module.get_triple());
    ir.set_data_layout(&module.get_data_layout());
    if super::target_triple::target_is_linux(module) {
        for global in ir.get_globals().filter(|global| global.is_thread_local()) {
            global.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
        }
    }
    module
        .link_in_module(ir)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    if !local.is_empty() {
        let address = module
            .get_function("verum_tls_slot_address")
            .or_missing_fn("verum_tls_slot_address")?;
        let dynamic = address
            .get_first_basic_block()
            .or_internal("missing dynamic TLS address body")?;
        let entry = ctx.prepend_basic_block(dynamic, "declared");
        let value = address
            .get_first_param()
            .or_internal("missing TLS slot id")?
            .into_int_value();
        let ready = module
            .get_function("__verum_ensure_thread_statics")
            .or_missing_fn("__verum_ensure_thread_statics")?;
        let builder = ctx.create_builder();
        let mut slots: List<_> = threads.values().copied().collect();
        slots.sort_unstable();
        slots.dedup();
        let mut cases = List::with_capacity(slots.len());
        let word = ctx.i64_type();
        for slot in slots {
            let block = ctx.append_basic_block(address, "thread_static");
            let cell = module.add_global(word, None, &format!("__verum_thread_static_{slot}"));
            cell.set_initializer(&word.const_zero());
            cell.set_linkage(Linkage::Internal);
            cell.set_thread_local(true);
            if super::target_triple::target_is_linux(module) {
                cell.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
            }
            builder.position_at_end(block);
            builder.build_call(ready, &[], "").or_llvm_err()?;
            builder
                .build_return(Some(&cell.as_pointer_value()))
                .or_llvm_err()?;
            cases.push((word.const_int(u64::from(slot), false), block));
        }
        builder.position_at_end(entry);
        builder.build_switch(value, dynamic, &cases).or_llvm_err()?;
    }
    Ok(())
}
