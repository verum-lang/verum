//! Structural contract for the standard Shared allocation.
use crate::{
    VbcModule,
    types::{CbgrTier, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
};
use verum_common::{Text, layout::VALUE_SLOT_SIZE, well_known_types::WellKnownType};

/// Both counts precede the payload in the headerless allocation.
pub(crate) const VALUE_SLOT: usize = 2;
/// Byte offset from the allocation base used by native payload reads.
pub const VALUE_OFFSET: u64 = VALUE_SLOT as u64 * VALUE_SLOT_SIZE;

/// Validate the source handle before the destruction planner selects its body.
/// A bare record walk would discard the raw pointer without releasing its owner.
/// The payload parameter can be existential. Only a concrete producer can
/// authorize cleanup of the hidden value, independently of this layout check.

pub(crate) fn validate(module: &VbcModule, owner: &TypeDescriptor) -> Result<(), Text> {
    if module.declared_runtime_carrier(owner.id) != Some(WellKnownType::Shared) {
        return Ok(());
    }
    if owner.drop_fn.is_none() {
        return Err("Shared destruction requires the declared Drop implementation".into());
    }
    let ([parameter], [pointer, generation, epoch]) =
        (owner.type_params.as_slice(), owner.fields.as_slice())
    else {
        return Err("Shared destruction requires the declared handle fields".into());
    };
    let slot = |field: &crate::types::FieldDescriptor, name: &str, index: u64| {
        module.get_string(field.name) == Some(name)
            && u64::from(field.offset) == index * VALUE_SLOT_SIZE
    };
    if !slot(pointer, "ptr", 0)
        || !slot(generation, "generation", 1)
        || !slot(epoch, "epoch", 2)
        || generation.declaration_type != Some(TypeRef::Concrete(TypeId::U32))
        || epoch.declaration_type != Some(TypeRef::Concrete(TypeId::U16))
    {
        return Err("Shared destruction requires its declared allocation identity".into());
    }
    let Some(TypeRef::Reference {
        inner,
        tier: CbgrTier::Tier2,
        mutability: Mutability::Mutable,
    }) = &pointer.declaration_type
    else {
        return Err("Shared destruction requires a mutable raw allocation pointer".into());
    };
    let TypeRef::Instantiated { base, args } = inner.as_ref() else {
        return Err("Shared allocation pointer lacks its applied owner".into());
    };
    let storage = module
        .get_type(*base)
        .filter(|candidate| {
            candidate.kind == TypeKind::Record
                && candidate.origin_module == owner.origin_module
                && args.as_slice() == [TypeRef::Generic(parameter.id)]
        })
        .ok_or_else(|| {
            Text::from("Shared allocation pointer does not preserve its payload parameter")
        })?;
    let ([item], [strong, weak, value]) =
        (storage.type_params.as_slice(), storage.fields.as_slice())
    else {
        return Err("Shared allocation requires its two counters and value".into());
    };
    if !slot(strong, "strong_count", 0)
        || !slot(weak, "weak_count", 1)
        || strong.declaration_type != Some(TypeRef::Concrete(TypeId::U32))
        || weak.declaration_type != Some(TypeRef::Concrete(TypeId::U32))
        || module.get_string(value.name) != Some("value")
        || u64::from(value.offset) != VALUE_OFFSET
        || value.declaration_type != Some(TypeRef::Generic(item.id))
    {
        return Err("Shared allocation fields disagree with the payload declaration".into());
    }
    Ok(())
}
