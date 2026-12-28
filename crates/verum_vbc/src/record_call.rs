//! Ordinary local record producers and read-only observers have an exact
//! source implementation. A host operation with the same suffix cannot
//! substitute its result or keep a reference to the argument.
use crate::{
    module::{FunctionDescriptor, VbcModule},
    types::{TypeId, TypeKind, TypeRef},
};
use verum_ast::method_dispatch::ReceiverKind;
use verum_common::Maybe;

/// Shared by the linker and the initial direct-call dispatch. This proves
/// selection only. Ownership additionally requires the actual body proof.
pub(crate) fn source_record(module: &VbcModule, f: &FunctionDescriptor) -> Maybe<TypeId> {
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
    let (record, method) = match (f.params.len(), ReceiverKind::from_declaration(source)) {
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
