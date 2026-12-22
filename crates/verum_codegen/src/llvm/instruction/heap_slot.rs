//! Native lowering for language values in Heap and Shared allocations.
use super::super::heap_slot_registry as registry;
use super::*;
use verum_vbc::instruction::HeapSlotAction;

fn require<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    valid: IntValue<'ctx>,
    layout: Layout,
) -> Result<()> {
    let yes = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "heap_owned");
    let no = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "heap_refused");
    ctx.builder()
        .build_conditional_branch(valid, yes, no)
        .or_llvm_err()?;
    ctx.builder().position_at_end(no);
    emit_runtime_abort(
        ctx,
        match layout {
            Layout::Shared => {
                "Shared requires a live allocation with the expected payload type and ownership state"
            }
            Layout::Heap => "Heap requires a live allocation and its matching initialized element",
        },
        "heap_ownership",
    )?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    ctx.builder().position_at_end(yes);
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Layout {
    Heap,
    Shared,
}

impl Layout {
    fn offset(self) -> u64 {
        match self {
            Self::Heap => 0,
            Self::Shared => verum_vbc::shared_payload::VALUE_OFFSET,
        }
    }

    fn payload<'ctx>(
        self,
        ctx: &FunctionContext<'_, 'ctx>,
        base: PointerValue<'ctx>,
    ) -> Result<PointerValue<'ctx>> {
        if self == Self::Heap {
            return Ok(base);
        }
        // SAFETY: The caller has claimed the live base and checked its complete extent.
        unsafe {
            ctx.builder()
                .build_in_bounds_gep(
                    ctx.llvm_context().i8_type(),
                    base,
                    &[ctx.types().i64_type().const_int(self.offset(), false)],
                    "shared_value",
                )
                .or_llvm_err()
        }
    }
}

fn element_tag<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    ty: &TypeRef,
    layout: Layout,
) -> Result<IntValue<'ctx>> {
    let declarations = ctx
        .vbc_module()
        .or_internal("owned storage requires its issuing module")?;
    let id = declarations
        .heap_element_identity(ty)
        .map_err(LlvmLoweringError::UnprovenOwnedDestruction)?;
    let name = match layout {
        Layout::Heap => format!("verum.heap.element.{id:016x}"),
        Layout::Shared => format!("verum.shared.element.{id:016x}"),
    };
    let minimum = match layout {
        Layout::Heap => verum_vbc::type_layout::query(
            declarations,
            ty,
            verum_vbc::instruction::LayoutProperty::Size,
        )
        .unwrap_or(u64::MAX)
        .max(payload_width(declarations, ty)),
        Layout::Shared => layout.offset() + payload_width(declarations, ty),
    };
    Ok(descriptor(ctx, &name, minimum))
}

// Every published descriptor is private to this linked program. The allocation
// registry also uses its contents to reject a relocation that would truncate it.
pub(super) fn descriptor<'ctx>(ctx: &FunctionContext<'_, 'ctx>, name: &str, minimum: u64) -> IntValue<'ctx> {
    let word = ctx.types().i64_type();
    let module = ctx.get_module();
    let global = module.get_global(name).unwrap_or_else(|| {
        let value = module.add_global(word, None, name);
        value.set_initializer(&word.const_int(minimum, false));
        value.set_constant(true);
        value.set_alignment(8);
        // The allocating type identity and the ownership registry both belong
        // to this assembled program. Keep descriptors local to the same image.
        value.set_linkage(verum_llvm::module::Linkage::Private);
        value
    });
    global.as_pointer_value().const_to_int(word)
}

/// Each arm corresponds to a concrete allocating instruction in this linked
/// image. Methods, protocol arguments and equalities are resolved by the VBC
/// declaration registry; a same-shaped value supplies no evidence.
fn allocating_elements(
    module: &verum_vbc::VbcModule,
    requested: &TypeRef,
    layout: Layout,
) -> Result<verum_common::List<TypeRef>> {
    let mut found = verum_common::List::new();
    for function in &module.functions {
        let decoded;
        let body = if let Some(instructions) = &function.instructions {
            instructions.as_slice()
        } else {
            let bytes = module
                .bytecode
                .get(function.bytecode_offset as usize..)
                .and_then(|b| b.get(..function.bytecode_length as usize))
                .or_internal("Heap allocating body range")?;
            decoded = verum_vbc::bytecode::decode_instructions(bytes)
                .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
            &decoded
        };
        for ins in body {
            let Instruction::HeapSlot {
                action, type_ref, ..
            } = ins
            else {
                continue;
            };
            if action.initializer().is_none() || action.is_shared() != (layout == Layout::Shared) {
                continue;
            }
            if type_ref.is_generic()
                || matches!(type_ref, TypeRef::Dynamic(_))
                || found.contains(type_ref)
            {
                continue;
            }
            if module
                .heap_element_matches(type_ref, requested)
                .map_err(|e| LlvmLoweringError::unsupported(e.to_string()))?
            {
                found.push(type_ref.clone());
            }
        }
    }
    Ok(found)
}

fn exchange<'ctx>(
    layout: Layout,
    ctx: &FunctionContext<'_, 'ctx>,
    pointer: PointerValue<'ctx>,
    expected: IntValue<'ctx>,
    next: IntValue<'ctx>,
    bytes: u64,
    allow_revoked: bool,
) -> Result<()> {
    let prior = registry::call(
        ctx.get_module(),
        ctx.builder(),
        if allow_revoked {
            registry::Action::DropExchange
        } else {
            registry::Action::Exchange
        },
        pointer,
        expected,
        next,
        bytes,
    )?;
    let same = ctx
        .builder()
        .build_int_compare(
            verum_llvm::IntPredicate::EQ,
            prior,
            expected,
            "heap_exclusive",
        )
        .or_llvm_err()?;
    require(ctx, same, layout)
}

fn payload_width(module: &verum_vbc::VbcModule, ty: &TypeRef) -> u64 {
    match verum_vbc::type_layout::numeric_representation_with(ty, |id| module.get_type(id)) {
        Some(verum_vbc::type_layout::NumericRepresentation::Integer { bits: 128, .. }) => 16,
        _ => verum_common::layout::VALUE_SLOT_SIZE,
    }
}

fn take<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    pointer: PointerValue<'ctx>,
    issued: IntValue<'ctx>,
    ty: &TypeRef,
    layout: Layout,
    allow_revoked: bool,
) -> Result<BasicValueEnum<'ctx>> {
    let word = ctx.types().i64_type();
    let bytes = payload_width(
        ctx.vbc_module().or_internal("owned element declaration")?,
        ty,
    );
    let storage = if bytes == 16 {
        ctx.llvm_context().i128_type()
    } else {
        word
    };
    let busy = word.const_int(registry::BUSY, false);
    let extent = layout.offset() + bytes;
    let vacant = match layout {
        Layout::Heap => word.const_int(registry::TAKEN, false),
        // A vacant Shared payload can still have live weak owners. Reinitializing
        // it at the same address would give them authority over a new allocation.
        Layout::Shared => descriptor(
            ctx,
            "verum.shared.vacant",
            layout.offset() + verum_common::layout::VALUE_SLOT_SIZE,
        ),
    };
    exchange(layout, ctx, pointer, issued, busy, extent, allow_revoked)?;
    let payload = layout.payload(ctx, pointer)?;
    let value = ctx
        .builder()
        .build_load(storage, payload, "heap_payload")
        .or_llvm_err()?;
    ctx.builder()
        .build_store(payload, storage.const_zero())
        .or_llvm_err()?;
    exchange(layout, ctx, pointer, busy, vacant, extent, allow_revoked)?;
    Ok(value)
}

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    address: Reg,
    action: HeapSlotAction,
    requested: &TypeRef,
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("owned slot requires its issuing module")?;
    let word = ctx.types().i64_type();
    if requested.is_generic() {
        emit_runtime_abort(
            ctx,
            if action.is_shared() {
                "unresolved Shared payload declaration"
            } else {
                "unresolved Heap payload declaration"
            },
            "heap_slot_unresolved",
        )?;
        ctx.builder().build_unreachable().or_llvm_err()?;
        ctx.builder().position_at_end(
            ctx.llvm_context()
                .append_basic_block(ctx.function(), "heap_slot_dead"),
        );
        ctx.set_register(dst.0, word.get_undef().into());
        return Ok(());
    }
    registry::emit(ctx.get_module())?;
    let pointer = as_ptr(ctx, ctx.get_register(address.0)?, "heap_slot")?;
    let layout = if action.is_shared() {
        Layout::Shared
    } else {
        Layout::Heap
    };
    let bytes = payload_width(module, requested);
    let extent = layout.offset() + bytes;
    let storage = if bytes == 16 {
        ctx.llvm_context().i128_type()
    } else {
        word
    };
    let raw = word.const_int(registry::RAW, false);
    let vacant = word.const_int(registry::TAKEN, false);
    let busy = word.const_int(registry::BUSY, false);
    let is_drop = matches!(action, HeapSlotAction::Drop | HeapSlotAction::SharedDrop);
    let issued = registry::call(
        ctx.get_module(),
        ctx.builder(),
        if is_drop {
            registry::Action::DropRead
        } else {
            registry::Action::Read
        },
        pointer,
        word.const_zero(),
        word.const_zero(),
        extent,
    )?;
    let is = |tag| {
        ctx.builder()
            .build_int_compare(verum_llvm::IntPredicate::EQ, issued, tag, "heap_is")
            .or_llvm_err()
    };
    if let Some(src) = action.initializer() {
        if matches!(requested, TypeRef::Dynamic(_)) {
            return Err(LlvmLoweringError::unsupported(match layout {
                Layout::Shared => "Shared initialization requires its concrete allocating type",
                Layout::Heap => "Heap initialization requires its concrete allocating type",
            }));
        }
        let tag = element_tag(ctx, requested, layout)?;
        let allowed = match layout {
            Layout::Shared => is(raw)?,
            Layout::Heap => ctx
                .builder()
                .build_or(is(raw)?, is(vacant)?, "heap_can_initialize")
                .or_llvm_err()?,
        };
        require(ctx, allowed, layout)?;
        exchange(layout, ctx, pointer, issued, busy, extent, false)?;
        if layout == Layout::Shared {
            // SAFETY: The exclusive claim covers both counter slots and the payload.
            let weak = unsafe {
                ctx.builder()
                    .build_in_bounds_gep(word, pointer, &[word.const_int(1, false)], "weak_count")
                    .or_llvm_err()?
            };
            for counter in [pointer, weak] {
                ctx.builder()
                    .build_store(counter, word.const_zero())
                    .or_llvm_err()?;
                ctx.builder()
                    .build_store(counter, ctx.llvm_context().i32_type().const_int(1, false))
                    .or_llvm_err()?;
            }
        }
        let value = ctx.get_register(src.0)?;
        let value = if bytes == 16 {
            coerce_value(ctx, value, storage.into(), "heap_wide")?
        } else {
            native_slot_value(ctx, value, "heap_value")?.into()
        };
        ctx.builder()
            .build_store(layout.payload(ctx, pointer)?, value)
            .or_llvm_err()?;
        exchange(layout, ctx, pointer, busy, tag, extent, false)?;
        ctx.set_register(dst.0, word.const_zero().into());
        return Ok(());
    }
    let erased = matches!(requested, TypeRef::Dynamic(_));
    let elements = if erased {
        allocating_elements(module, requested, layout)?
    } else {
        verum_common::List::from_single(requested.clone())
    };
    let mut accepted = ctx.llvm_context().bool_type().const_zero();
    if layout == Layout::Heap && !erased && action != HeapSlotAction::TryReleaseCallable {
        accepted = is(raw)?;
    }
    for ty in &elements {
        let matches = is(element_tag(ctx, ty, layout)?)?;
        accepted = ctx
            .builder()
            .build_or(accepted, matches, "heap_element_matches")
            .or_llvm_err()?;
    }
    require(ctx, accepted, layout)?;
    if matches!(action, HeapSlotAction::Borrow { .. }) {
        ctx.set_register(dst.0, ctx.get_register(address.0)?);
        ctx.record_reference_site(super::super::native_call::ReferenceSiteKind::SlotOutput(
            dst.0,
        ));
        return Ok(());
    }
    if action == HeapSlotAction::TryReleaseCallable {
        exchange(layout, ctx, pointer, issued, busy, bytes, false)?;
        let released = super::callable_lifecycle::try_release_slot(ctx, pointer, requested)?;
        let done = ctx
            .builder()
            .build_int_compare(
                verum_llvm::IntPredicate::NE,
                released,
                released.get_type().const_zero(),
                "released",
            )
            .or_llvm_err()?;
        let next = ctx
            .builder()
            .build_select(done, vacant, issued, "heap_callable_owner")
            .or_llvm_err()?
            .into_int_value();
        exchange(layout, ctx, pointer, busy, next, bytes, false)?;
        ctx.set_register(dst.0, released.into());
        return Ok(());
    }
    if matches!(action, HeapSlotAction::Take | HeapSlotAction::SharedTake) {
        if erased {
            // A bare dynamic result occupies one native word. A wider issuing
            // type needs a dynamic value carrier before its storage can move.
            for ty in &elements {
                if payload_width(module, ty) > bytes {
                    let fits = ctx
                        .builder()
                        .build_int_compare(
                            verum_llvm::IntPredicate::NE,
                            issued,
                            element_tag(ctx, ty, layout)?,
                            "heap_result_fits",
                        )
                        .or_llvm_err()?;
                    require(ctx, fits, layout)?;
                }
            }
        }
        let value = take(ctx, pointer, issued, requested, layout, false)?;
        ctx.set_register(dst.0, value);
        return Ok(());
    }
    if erased {
        let end = ctx
            .llvm_context()
            .append_basic_block(ctx.function(), "heap_drop_done");
        for ty in &elements {
            let selected = ctx
                .llvm_context()
                .append_basic_block(ctx.function(), "heap_drop_element");
            let next = ctx
                .llvm_context()
                .append_basic_block(ctx.function(), "heap_next_element");
            let matches = ctx
                .builder()
                .build_int_compare(
                    verum_llvm::IntPredicate::EQ,
                    issued,
                    element_tag(ctx, ty, layout)?,
                    "heap_drop_tag",
                )
                .or_llvm_err()?;
            ctx.builder()
                .build_conditional_branch(matches, selected, next)
                .or_llvm_err()?;
            ctx.builder().position_at_end(selected);
            let plan = verum_vbc::drop_plan::build(module, ty)
                .map_err(LlvmLoweringError::UnprovenOwnedDestruction)?;
            let value = take(ctx, pointer, issued, ty, layout, true)?;
            super::drop_typed::emit(ctx, value, &plan)?;
            ctx.builder()
                .build_unconditional_branch(end)
                .or_llvm_err()?;
            ctx.builder().position_at_end(next);
        }
        ctx.builder().build_unreachable().or_llvm_err()?;
        ctx.builder().position_at_end(end);
    } else {
        let plan = verum_vbc::drop_plan::build(module, requested)
            .map_err(LlvmLoweringError::UnprovenOwnedDestruction)?;
        let value = take(ctx, pointer, issued, requested, layout, true)?;
        super::drop_typed::emit(ctx, value, &plan)?;
    }
    ctx.set_register(dst.0, word.const_zero().into());
    Ok(())
}
