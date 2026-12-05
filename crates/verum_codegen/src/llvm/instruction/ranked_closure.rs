//! A rank-2 carrier owns one environment. Each typed activation selects its
//! concrete function from that original formation and the complete call type.
use super::*;
use verum_common::List;
use verum_vbc::instruction::RegRange;

// Normal function IDs are u32. The registration table reserves bit 63 for
// borrowed carriers and strips only that bit when authenticating a call.
const RANKED: u64 = 1 << 62;

pub(super) fn token(index: usize) -> u64 {
    RANKED | index as u64
}

pub(super) fn formation_token(
    ctx: &FunctionContext<'_, '_>,
    target: FunctionId,
    lexical: &[TypeRef],
) -> Result<u64> {
    let entries = ctx
        .callable_entries
        .or_internal("ranked closure requires a native formation registry")?
        .borrow();
    entries
        .ranked
        .iter()
        .position(|f| f.target == target && f.lexical.as_slice() == lexical)
        .map(token)
        .or_internal("ranked closure has no closed lexical formation")
}

/// Unannotated calls cannot authenticate a locally quantified activation.
/// The opaque slot ABI consequently points to a real trap in the target image.
pub(super) fn unapplied_entry<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    arity: usize,
) -> Result<FunctionValue<'ctx>> {
    let name = format!("verum.closure.unapplied.{arity}");
    let module = ctx.get_module();
    let function = if let Some(entry) = module.get_function(&name) {
        entry
    } else {
        let c = ctx.llvm_context();
        let word = c.i64_type();
        let mut params = List::from_iter([c.ptr_type(Default::default()).into()]);
        params.extend((0..arity).map(|_| word.into()));
        let entry = module.add_function(
            &name,
            word.fn_type(&params, false),
            Some(verum_llvm::module::Linkage::Private),
        );
        let trap = super::super::error::get_or_declare_function(
            module,
            "llvm.trap",
            c.void_type().fn_type(&[], false),
        );
        let builder = c.create_builder();
        builder.position_at_end(c.append_basic_block(entry, "unapplied"));
        builder.build_call(trap, &[], "").or_llvm_err()?;
        builder.build_unreachable().or_llvm_err()?;
        entry
    };
    Ok(function)
}

pub(super) fn compatible(
    ctx: &FunctionContext<'_, '_>,
    expected: &TypeRef,
    invoking: bool,
) -> List<u64> {
    let Some(entries) = ctx.callable_entries else {
        return List::new();
    };
    let Some(module) = ctx.vbc_module() else {
        return List::new();
    };
    entries
        .borrow()
        .ranked
        .iter()
        .enumerate()
        .filter_map(|(index, family)| {
            let admitted = if invoking {
                family.activation(module, expected).is_some()
            } else {
                module
                    .validate_callable_contract(&family.signature, expected)
                    .is_ok()
            };
            admitted.then_some(token(index))
        })
        .collect()
}

fn call_body<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    id: FunctionId,
    captured: super::super::callable_entries::Inputs,
    carrier: PointerValue<'ctx>,
    registers: &RegRange,
    words: &[IntValue<'ctx>],
) -> Result<IntValue<'ctx>> {
    let module = ctx
        .vbc_module()
        .or_internal("ranked activation requires VBC declarations")?;
    let callee = module
        .get_function(id)
        .or_internal("ranked activation has no concrete declaration")?;
    let captures = callee
        .closure_capture_count
        .or_internal("ranked activation has no closure environment")?;
    let params = callee
        .semantic_parameter_types()
        .or_internal("ranked activation requires its semantic signature")?;
    let mut inputs = captured;
    let mut places = List::new();
    let entries = ctx
        .callable_entries
        .or_internal("ranked activation requires callable entries")?;
    for (index, (reg, parameter)) in registers.iter().zip(params.iter().skip(1)).enumerate() {
        let register = captures
            .checked_add(index as u16)
            .map(Reg)
            .or_internal("ranked parameter outside frame")?;
        match parameter {
            Some(signature @ (TypeRef::Function { .. } | TypeRef::Rank2Function { .. })) => {
                if let Some(actual) = ctx.callable_producer(reg) {
                    ctx.require_callable_copy(reg, signature)?;
                    inputs.push((register, entries.borrow_mut().intern(actual)));
                } else {
                    let argument = as_ptr(ctx, ctx.get_register(reg.0)?, "ranked_stored_argument")?;
                    super::check_stored_contract(ctx, argument, signature, None)?;
                }
            }
            Some(TypeRef::Reference { inner, .. })
                if ctx.current_indexed_places.contains(&reg)
                    && inner
                        .base_type_id()
                        .and_then(|id| module.get_type(id))
                        .is_some_and(|ty| {
                            matches!(
                                ty.kind,
                                verum_vbc::types::TypeKind::Record
                                    | verum_vbc::types::TypeKind::Sum
                            )
                        }) =>
            {
                places.push(register)
            }
            _ => (),
        }
    }
    let original = ctx.resolve_declared_function(callee)?;
    let selected =
        entries
            .borrow_mut()
            .select(ctx.get_module(), callee, original, inputs, places)?;
    let types = selected.get_type().get_param_types();
    if types.len() != words.len() + 1 {
        return Err(LlvmLoweringError::unsupported(
            "ranked activation ABI arity differs from its declaration",
        ));
    }
    let mut args = List::new();
    args.push(
        RuntimeLowering::closure_environment(ctx.llvm_context(), ctx.builder(), carrier)?.into(),
    );
    for (word, ty) in words.iter().zip(types.iter().skip(1)) {
        let native =
            meta_type_to_basic(*ty).or_internal("ranked activation has a metadata argument")?;
        args.push(coerce_value(ctx, (*word).into(), native, "ranked_argument")?.into());
    }
    let call = ctx
        .builder()
        .build_call(selected, &args, "ranked_activation")
        .or_llvm_err()?;
    call.set_call_convention(selected.get_call_conventions());
    match call.try_as_basic_value().basic() {
        Some(value) => native_slot_value(ctx, value, "ranked_result"),
        None => Ok(ctx.types().i64_type().const_zero()),
    }
}

pub(super) fn call<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    reg: Reg,
    carrier: PointerValue<'ctx>,
    expected: &TypeRef,
    registers: &RegRange,
    words: &[IntValue<'ctx>],
) -> Result<Option<IntValue<'ctx>>> {
    let Some(entries) = ctx.callable_entries else {
        return Ok(None);
    };
    let module = ctx
        .vbc_module()
        .or_internal("typed closure requires declarations")?;
    if let Some(producer) = ctx.callable_producer(reg) {
        if module
            .get_function(producer.target)
            .is_none_or(|f| f.invocation_type_params == 0)
        {
            return Ok(None);
        }
        let id = entries
            .borrow()
            .ranked
            .iter()
            .find(|f| f.target == producer.target && f.lexical == producer.lexical)
            .and_then(|family| family.activation(module, expected))
            .or_internal("ranked closure lacks its selected activation")?;
        return call_body(ctx, id, producer.captured, carrier, registers, words).map(Some);
    }
    let candidates: List<_> = entries
        .borrow()
        .ranked
        .iter()
        .enumerate()
        .filter_map(|(index, family)| Some((token(index), family.activation(module, expected)?)))
        .collect();
    if candidates.is_empty() {
        return Ok(None);
    }
    let c = ctx.llvm_context();
    let registry = entries
        .borrow()
        .registry
        .or_internal("ranked invocation requires a native formation registry")?;
    let token = ctx
        .builder()
        .build_call(registry.lookup, &[carrier.into()], "ranked_formation")
        .or_llvm_err()?
        .basic_value_or("ranked formation identity")?
        .into_int_value();
    let ordinary = c.append_basic_block(ctx.function(), "ordinary_closure");
    let done = c.append_basic_block(ctx.function(), "closure_invocation_result");
    let cases: List<_> = candidates
        .iter()
        .map(|(token, _)| {
            (
                c.i64_type().const_int(*token, false),
                c.append_basic_block(ctx.function(), "ranked_closure"),
            )
        })
        .collect();
    ctx.builder()
        .build_switch(token, ordinary, &cases)
        .or_llvm_err()?;
    let mut results = List::new();
    for ((_, id), (_, block)) in candidates.into_iter().zip(&cases) {
        ctx.position_at_end(*block);
        let value = call_body(ctx, id, Default::default(), carrier, registers, words)?;
        results.push((
            value,
            ctx.builder()
                .get_insert_block()
                .or_internal("ranked activation block")?,
        ));
        ctx.builder()
            .build_unconditional_branch(done)
            .or_llvm_err()?;
    }
    ctx.position_at_end(ordinary);
    let value = super::call_ordinary_closure(ctx, reg, carrier, registers, words)?;
    results.push((
        value,
        ctx.builder()
            .get_insert_block()
            .or_internal("ordinary invocation block")?,
    ));
    ctx.builder()
        .build_unconditional_branch(done)
        .or_llvm_err()?;
    ctx.position_at_end(done);
    let phi = ctx
        .builder()
        .build_phi(ctx.types().i64_type(), "closure_result")
        .or_llvm_err()?;
    for (value, block) in &results {
        phi.add_incoming(&[(value, *block)]);
    }
    Ok(Some(phi.as_basic_value().into_int_value()))
}
