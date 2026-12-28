//! Nominal error payloads of the fallible allocation operations.
use crate::module::VbcModule;
use crate::types::{TypeId, TypeKind, TypeRef, VariantKind};
use verum_common::{Maybe, Text, well_known_types::WellKnownType};

/// Semantic failure reported by allocation and reallocation.
#[derive(Clone, Copy, Debug)]
pub enum AllocationFailure {
    /// The arguments violate the allocation contract.
    InvalidSize,
    /// The requested storage could not be acquired.
    OutOfMemory,
}

/// The declaration that owns the operation's Result error type.
#[derive(Clone, Copy, Debug)]
pub enum AllocatingOperation<'a> {
    /// Registered intrinsic identity.
    Intrinsic(&'a str),
    /// Operation on the standard Map declaration.
    MapMethod(&'a str),
}

fn result_owner(result: &TypeRef) -> Maybe<TypeId> {
    let TypeRef::Instantiated {
        base: TypeId::RESULT,
        args,
    } = result
    else {
        return None;
    };
    let [_, TypeRef::Concrete(owner)] = args.as_slice() else {
        return None;
    };
    Some(*owner)
}

/// Compare only relocated IDs in the consuming module. A malformed declaration
/// with the same intrinsic marker cannot be masked by another valid candidate.
fn unique_owner(module: &VbcModule, operation: AllocatingOperation<'_>) -> Result<TypeId, Text> {
    let mut owner = None;
    let mut matched = false;
    for function in &module.functions {
        let marker = match operation {
            AllocatingOperation::Intrinsic(name) => {
                function.intrinsic_name.and_then(|id| module.get_string(id)) == Some(name)
            }
            AllocatingOperation::MapMethod(method) => {
                if module
                    .get_string(function.name)
                    .and_then(|s| s.rsplit('.').next())
                    != Some(method)
                {
                    continue;
                }
                let Some(parent) = function.parent_type.and_then(|id| module.get_type(id)) else {
                    continue;
                };
                let Some(name) = module.get_string(parent.name) else {
                    continue;
                };
                let origin = parent
                    .origin_module
                    .and_then(|id| module.get_string(id))
                    .unwrap_or(&module.name);
                WellKnownType::from_declaration(name, origin) == Some(WellKnownType::Map)
            }
        };
        if !marker {
            continue;
        }
        matched = true;
        let Some(candidate) = result_owner(&function.return_type) else {
            if matches!(operation, AllocatingOperation::MapMethod(_)) {
                continue;
            }
            return Err(format!(
                "{operation:?} lacks a concrete Result error in ABI #{}",
                function.id.0
            )
            .into());
        };
        // The success tuple can legitimately carry a pointer where the
        // source declares a reference. Only compare the nominal error.
        if matches!(operation, AllocatingOperation::Intrinsic(_))
            && let Some(semantic) = &function.semantic_return
            && result_owner(semantic) != Some(candidate)
        {
            return Err(format!(
                "{operation:?} has inconsistent Result source and ABI error owners in #{}",
                function.id.0
            )
            .into());
        }
        if let Some(prior) = owner
            && prior != candidate
        {
            return Err(format!(
                "{operation:?} has conflicting Result error owners {prior:?} and {candidate:?}"
            )
            .into());
        }
        owner = Some(candidate);
    }
    owner.ok_or_else(|| {
        let reason = if matched {
            "no concrete Result error"
        } else {
            "no retained declaration"
        };
        Text::from(format!("{operation:?} has {reason}"))
    })
}

/// Resolve E and its discriminant from the selected operation's Result<_, E>.
pub fn error_variant(
    module: &VbcModule,
    operation: AllocatingOperation<'_>,
    error: AllocationFailure,
) -> Result<(TypeId, u32), Text> {
    let (variant, field) = match error {
        AllocationFailure::InvalidSize => ("InvalidSize", "size"),
        AllocationFailure::OutOfMemory => ("OutOfMemory", "requested"),
    };
    let owner = unique_owner(module, operation)?;
    let invalid = || {
        Text::from(format!(
            "{operation:?} error {owner:?} lacks a unique {variant} {{ {field}: Int }}"
        ))
    };
    let declaration = module.get_type(owner).ok_or_else(|| {
        Text::from(format!(
            "{operation:?} has missing Result error owner {owner:?}"
        ))
    })?;
    if declaration.kind != TypeKind::Sum {
        return Err(format!("{operation:?} Result error owner {owner:?} is not a sum").into());
    }
    let mut cases = declaration
        .variants
        .iter()
        .filter(|case| module.get_string(case.name) == Some(variant));
    let case = cases.next().ok_or_else(invalid)?;
    if cases.next().is_some()
        || declaration
            .variants
            .iter()
            .filter(|other| other.tag == case.tag)
            .count()
            != 1
    {
        return Err(invalid());
    }
    let [payload] = case.fields.as_slice() else {
        return Err(invalid());
    };
    if case.kind != VariantKind::Record
        || module.get_string(payload.name) != Some(field)
        || payload.type_ref != TypeRef::Concrete(TypeId::INT)
    {
        return Err(invalid());
    }
    Ok((owner, case.tag))
}
