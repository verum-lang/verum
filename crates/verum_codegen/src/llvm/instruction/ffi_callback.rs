//! A C callback has its declared foreign signature for its entire lifetime.
//! A named source function supplies a static entry, independent of the calling thread.
use super::{BuildExt, FunctionContext, OptionExt, Result, ctype_to_llvm_type};
use crate::llvm::target_triple::{
    target_is_aarch64, target_is_darwin, target_is_windows, target_is_x86_64,
};
use verum_ast::decl::FunctionParamKind;
use verum_ast::ty::TypeKind;
use verum_common::{List, well_known_types::type_names};
use verum_llvm::{
    attributes::{Attribute, AttributeLoc},
    builder::Builder,
    module::{Linkage, Module},
    types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum},
    values::{BasicMetadataValueEnum, BasicValueEnum, FunctionValue},
};
use verum_vbc::{
    FunctionId, TypeId, TypeRef,
    module::{CType, CallingConvention, FfiSymbolId},
};

// The foreign type alone cannot distinguish a managed record or a checked reference
// from an actual raw pointer. Require the selected source declaration as well.
fn matches_scalar(ty: &TypeRef, source: Option<&TypeKind>, foreign: CType) -> bool {
    if matches!(source, Some(TypeKind::Pointer { .. })) {
        return matches!(foreign, CType::Ptr | CType::StructPtr)
            && matches!(
                ty,
                TypeRef::Concrete(TypeId::PTR)
                    | TypeRef::Reference {
                        tier: verum_vbc::types::CbgrTier::Tier2,
                        ..
                    }
            );
    }
    let TypeRef::Concrete(id) = ty else {
        return false;
    };
    if *id == TypeId::UNIT {
        return foreign == CType::Void;
    }
    // Both pointer-sized integer kinds share the same VBC carrier with raw pointers.
    if *id == TypeId::PTR
        && let Some(TypeKind::Path(path)) = source
        && let Some(name) = path.as_ident()
    {
        let name = name.as_str();
        return type_names::is_pointer_width_integer_type(name)
            && matches!(foreign, CType::Size | CType::Ssize)
            && foreign.is_signed_integer() == type_names::is_signed_integer_type(name);
    }
    CType::native_scalar(*id).is_some_and(|(kind, _)| kind == foreign)
}

// A C _Bool is stored in a byte but passed as i1. Only the return/parameter
// boundary of a C function uses these extension attributes.
fn foreign_type<'ctx>(ctx: &FunctionContext<'_, 'ctx>, kind: CType) -> Option<BasicTypeEnum<'ctx>> {
    let llvm = ctx.llvm_context();
    match kind {
        CType::Bool => Some(llvm.bool_type().into()),
        CType::Size | CType::Ssize => {
            let bytes = ctx
                .target_machine?
                .get_target_data()
                .get_pointer_byte_size(None);
            Some(llvm.custom_width_int_type(bytes * 8).into())
        }
        _ => ctype_to_llvm_type(llvm, kind),
    }
}

fn narrow(kind: CType) -> bool {
    matches!(
        kind,
        CType::Bool | CType::I8 | CType::U8 | CType::I16 | CType::U16
    )
}

fn set_extension(
    module: &Module<'_>,
    thunk: FunctionValue<'_>,
    location: AttributeLoc,
    kind: CType,
) {
    if !narrow(kind) {
        return;
    }
    let extend = target_is_darwin(module)
        || target_is_x86_64(module) && (!target_is_windows(module) || kind == CType::Bool);
    if extend {
        let name = if kind.is_signed_integer() {
            "signext"
        } else {
            "zeroext"
        };
        let id = Attribute::get_named_enum_kind_id(name);
        thunk.add_attribute(location, module.get_context().create_enum_attribute(id, 0));
    }
}

fn compatible<'ctx>(foreign: BasicTypeEnum<'ctx>, native: BasicTypeEnum<'ctx>) -> bool {
    if foreign == native {
        return true;
    }
    let (BasicTypeEnum::IntType(external), BasicTypeEnum::IntType(internal)) = (foreign, native)
    else {
        return false;
    };
    let bits = internal.get_bit_width();
    external.get_bit_width() <= bits && bits <= 64
}

fn convert<'ctx>(
    builder: &Builder<'ctx>,
    value: BasicValueEnum<'ctx>,
    ty: BasicTypeEnum<'ctx>,
    kind: CType,
) -> Result<BasicValueEnum<'ctx>> {
    if value.get_type() == ty {
        return Ok(value);
    }
    Ok(builder
        .build_int_cast_sign_flag(
            value.into_int_value(),
            ty.into_int_type(),
            kind.is_signed_integer(),
            "callback_integer",
        )
        .or_llvm_err()?
        .into())
}

pub(super) fn adapter<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    id: FunctionId,
    signature: FfiSymbolId,
) -> Result<Option<FunctionValue<'ctx>>> {
    let Some(module) = ctx.vbc_module() else {
        return Ok(None);
    };
    let (Some(decl), Some(symbol), Some(target), Some(entries)) = (
        module.get_function(id).filter(|function| function.id == id),
        module.get_ffi_symbol(signature),
        ctx.resolve_func_id(id.0),
        ctx.callable_entries,
    ) else {
        return Ok(None);
    };
    let sig = &symbol.signature;
    let (Some(source), Some(parameters), Some(result)) = (
        &decl.source_signature,
        decl.semantic_parameter_types(),
        &decl.semantic_return,
    ) else {
        return Ok(None);
    };
    if !decl.has_source_body
        || !decl.has_definition()
        || decl.closure_capture_count.is_some()
        || !decl.type_params.is_empty()
        || !decl.contexts.is_empty()
        || source.is_async
        || source.is_generator
        || source.is_variadic
        || source.throws_clause.is_some()
        || symbol.convention != CallingConvention::C
        || symbol.library_idx != -1
        || symbol.wrapper_fn.is_some()
        || sig.return_layout_idx.is_some()
        || sig.param_layout_indices.len() != sig.param_types.len()
        || sig.param_layout_indices.iter().any(Option::is_some)
        || sig.is_variadic
        || sig.fixed_param_count as usize != sig.param_types.len()
        || source.params.len() != sig.param_types.len()
        || parameters.len() != source.params.len()
        || target.get_type().is_var_arg()
        || target.count_params() as usize != source.params.len()
    {
        return Ok(None);
    }

    let llvm = ctx.llvm_context();
    let ir = ctx.get_module();
    if (narrow(sig.return_type) || sig.param_types.iter().copied().any(narrow))
        && !target_is_x86_64(ir)
        && !target_is_aarch64(ir)
    {
        return Ok(None);
    }
    let mut args = List::new();
    let native_params = target.get_type().get_param_types();
    for (index, (&kind, parameter)) in sig.param_types.iter().zip(parameters).enumerate() {
        let FunctionParamKind::Regular { ty, .. } = &source.params[index].kind else {
            return Ok(None);
        };
        let Some(declared) = parameter else {
            return Ok(None);
        };
        let Some(foreign) = foreign_type(ctx, kind) else {
            return Ok(None);
        };
        let Ok(native) = BasicTypeEnum::try_from(native_params[index]) else {
            return Ok(None);
        };
        if !matches_scalar(declared, Some(&ty.kind), kind) || !compatible(foreign, native) {
            return Ok(None);
        }
        args.push((kind, foreign, native));
    }
    let source_result = source.return_type.as_ref().map(|ty| &ty.kind);
    let foreign_result = foreign_type(ctx, sig.return_type);
    let result_matches = match (foreign_result, target.get_type().get_return_type()) {
        (Some(foreign), Some(native)) => compatible(foreign, native),
        // Verum source functions can return Unit in a machine word.
        (None, Some(BasicTypeEnum::IntType(word))) => {
            sig.return_type == CType::Void && word.get_bit_width() == 64
        }
        (None, None) => sig.return_type == CType::Void,
        _ => false,
    };
    if !result_matches || !matches_scalar(result, source_result, sig.return_type) {
        return Ok(None);
    }
    let key = (
        id,
        sig.param_types.iter().copied().collect(),
        sig.return_type,
    );
    if let Some(&known) = entries.borrow().ffi_callbacks.get(&key) {
        return Ok(Some(known));
    }

    let param_types: List<BasicMetadataTypeEnum<'ctx>> =
        args.iter().map(|(_, ty, _)| (*ty).into()).collect();
    let abi = match foreign_result {
        Some(ty) => ty.fn_type(&param_types, false),
        None => llvm.void_type().fn_type(&param_types, false),
    };
    let thunk = ctx
        .get_module()
        .add_function("verum.ffi.callback", abi, Some(Linkage::Internal));
    set_extension(ir, thunk, AttributeLoc::Return, sig.return_type);
    for (index, (kind, _, _)) in args.iter().enumerate() {
        set_extension(ir, thunk, AttributeLoc::Param(index as u32), *kind);
    }
    let builder = llvm.create_builder();
    builder.position_at_end(llvm.append_basic_block(thunk, "entry"));
    let mut inputs: List<BasicMetadataValueEnum<'ctx>> = List::new();
    for (param, (kind, _, native)) in thunk.get_param_iter().zip(args) {
        inputs.push(convert(&builder, param, native, kind)?.into());
    }
    let call = builder
        .build_call(target, &inputs, "callback")
        .or_llvm_err()?;
    call.set_call_convention(target.get_call_conventions());
    if let Some(ty) = foreign_result {
        let value = call
            .try_as_basic_value()
            .basic()
            .or_internal("callback result is absent")?;
        let result = convert(&builder, value, ty, sig.return_type)?;
        builder.build_return(Some(&result)).or_llvm_err()?;
    } else {
        builder.build_return(None).or_llvm_err()?;
    }
    entries.borrow_mut().ffi_callbacks.insert(key, thunk);
    Ok(Some(thunk))
}
