//! Ordinary local producers and read-only observers have an exact
//! source implementation. A host operation with the same suffix cannot
//! substitute its result or keep a reference to the argument.
use crate::{
    module::{FunctionDescriptor, VbcModule},
    types::{CbgrTier, Mutability, TypeId, TypeKind, TypeRef},
};
use verum_ast::method_dispatch::ReceiverKind;
use verum_common::Maybe;

struct LocalSource<'a> {
    origin: &'a str,
    linkage: &'a str,
    name: &'a str,
    receiver: ReceiverKind,
}

fn local_source<'a>(module: &'a VbcModule, f: &FunctionDescriptor) -> Maybe<LocalSource<'a>> {
    if !f.has_source_body
        || f.intrinsic_name.is_some()
        || !f.type_params.is_empty()
        || !f.contexts.is_empty()
        || f.closure_capture_count.is_some()
        || f.is_generator
    {
        return None;
    }
    let origin = module.strings.get(f.origin_module?)?;
    if origin == "core" || origin.starts_with("core.") {
        return None;
    }
    let identity = f.declaration_identity.as_ref()?;
    let name = module.strings.get(identity.source_name)?;
    let source = f.source_signature.as_deref()?;
    if identity.lexical_parent.is_some()
        || source.name.name.as_str() != name
        || f.source_definition.is_none()
    {
        return None;
    }
    // A script declares an explicit anonymous root. It has no separator.
    // Missing origins still fail here and on the owning type below.
    let full = module.strings.get(f.name)?;
    let linkage = if origin.is_empty() {
        full
    } else {
        full.strip_prefix(origin)?.strip_prefix('.')?
    };
    Some(LocalSource {
        origin,
        linkage,
        name,
        receiver: ReceiverKind::from_declaration(source),
    })
}

/// Shared by the linker and the initial direct-call dispatch. This proves
/// selection only. Ownership additionally requires the actual body proof.
pub(crate) fn source_record(module: &VbcModule, f: &FunctionDescriptor) -> Maybe<TypeId> {
    let LocalSource {
        origin,
        name,
        linkage,
        receiver,
    } = local_source(module, f)?;
    let (record, method) = match (f.params.len(), receiver) {
        (0, ReceiverKind::None) if f.parent_type.is_none() && linkage == name => {
            (f.semantic_return.as_ref()?, None)
        }
        (1, ReceiverKind::SelfRef) => {
            let (owner, member) = linkage.rsplit_once('.')?;
            if member != name {
                return None;
            }
            (f.source_receiver.as_ref()?, Some(owner))
        }
        _ => return None,
    };
    let TypeRef::Concrete(id) = record else {
        return None;
    };
    if id.is_builtin() || id.is_semantic_type() {
        return None;
    }
    let ty = module.get_type(*id)?;
    if ty.kind != TypeKind::Record
        || ty.is_transparent_wrapper
        || module.strings.get(ty.origin_module?)? != origin
        || module.declared_runtime_carrier(*id).is_some()
    {
        return None;
    }
    if let Some(owner) = method {
        if f.parent_type != Some(*id) || ty.source_declaration.as_ref()?.name.name.as_str() != owner
        {
            return None;
        }
    }
    Some(*id)
}

/// Only qualified free functions with an ordinary linkage can use the
/// declaration ABI in both tiers. Bare names, raw stubs and nominal paths
/// can be intercepted during native lowering. No body walk at dispatch.
pub(crate) fn source_text(module: &VbcModule, f: &FunctionDescriptor) -> bool {
    use verum_common::well_known_types::WellKnownType;
    if f.parent_type.is_some()
        || f.source_receiver.is_some()
        || f.is_generic
        || f.is_const
        || f.invocation_type_params != 0
        || f.source_signature
            .as_ref()
            .is_none_or(|s| s.is_async || s.extern_abi.is_some())
    {
        return false;
    }
    let signature = match f.params.len() {
        0 => f.semantic_return == Some(TypeRef::Concrete(TypeId::TEXT)),
        1 => {
            f.semantic_return
                .as_ref()
                .is_some_and(crate::iteration_step::scalar)
                && matches!(f.semantic_params.as_deref(), Some([Some(TypeRef::Reference {
                inner, tier: CbgrTier::Tier0, mutability: Mutability::Immutable,
            })]) if **inner == TypeRef::Concrete(TypeId::TEXT))
        }
        _ => false,
    };
    signature
        && local_source(module, f).is_some_and(|source| {
            source.receiver == ReceiverKind::None
            && source.name == source.linkage
            && !source.origin.is_empty()
            && !source.name.starts_with("__")
            // Native lower_call still reserves these nominal call paths.
            && source.origin != WellKnownType::Text.as_str()
            && !source.origin.contains(WellKnownType::Channel.as_str())
            && !source.name.contains(WellKnownType::Channel.as_str())
        })
}
