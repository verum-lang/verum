//! Local storage evidence that needs the completed declaration index.
//! Module-local TypeIds do not survive relocation. Compare the declaring
//! key and the selected layout with the published declaration before
//! admitting a body. This proves no calls, including a nearby direct call.
use crate::core_metadata::{
    CoreMetadata, TypeDescriptorKind, VariantPayload, nominal_declaring_key,
};
use verum_ast::Span;
use verum_common::{List, ResourceDiscipline, Text};
use verum_vbc::{
    Instruction, TypeId, TypeRef, VbcModule,
    copy_plan::{self, CopyNode, NodeId},
    drop_plan::{self, DropPlan},
    module::declaration_origin,
    source_declaration_integrity::{transparent_value_type, validate_type_descriptor},
    types::{TypeDescriptor, TypeKind, VariantKind},
};

pub(super) struct Owner {
    key: Text,
    shape: Shape,
}

enum Shape {
    Record {
        source: Span,
        transparent: bool,
        fields: List<(Text, TypeId)>,
    },
    Sum {
        cases: List<(Text, Text, u16)>,
    },
}

impl Owner {
    pub(super) fn verified(&self, metadata: &CoreMetadata) -> bool {
        let Some(d) = metadata.types.get(&self.key) else {
            return false;
        };
        if nominal_declaring_key(d) != self.key
            || d.resource_discipline != ResourceDiscipline::Unrestricted
        {
            return false;
        }
        match (&self.shape, &d.kind) {
            (
                Shape::Record {
                    source,
                    transparent,
                    fields,
                },
                TypeDescriptorKind::Record { fields: published },
            ) => {
                *transparent == d.is_transparent_wrapper
                    && d.source_declaration
                        .as_ref()
                        .is_some_and(|s| s.span == *source)
                    && d.generic_params.is_empty()
                    && fields.len() == published.len()
                    && fields.iter().zip(published).all(|((name, ty), field)| {
                        field.name == *name
                            && TypeId::from_well_known_scalar_name(&field.ty) == Some(*ty)
                    })
            }
            (Shape::Sum { cases }, TypeDescriptorKind::Variant { cases: published }) => {
                if d.is_transparent_wrapper
                    || cases.len() != published.len()
                    || cases.len() != d.generic_params.len()
                {
                    return false;
                }
                let mut entries = cases.iter().zip(published).zip(&d.generic_params);
                entries.all(|(((name, binder, id), case), param)| {
                    let Some(VariantPayload::Tuple(args)) = &case.payload else {
                        return false;
                    };
                    case.name == *name
                        && param.name == *binder
                        && param.pid == Some(*id)
                        && matches!(args.as_slice(), [only] if only == binder)
                })
            }
            _ => false,
        }
    }
}

fn key(module: &VbcModule, d: &TypeDescriptor) -> Option<Text> {
    if d.drop_fn.is_some() || d.resource_discipline != ResourceDiscipline::Unrestricted {
        return None;
    }
    let owner =
        declaration_origin(&module.name, d.origin_module, |id| module.get_string(id)).ok()?;
    let name = module.get_string(d.name)?;
    if owner.is_empty() || name.is_empty() || name.contains('.') {
        return None;
    }
    Some(verum_common::qualified_name::qualify_module_name(
        owner, name,
    ))
}

fn record(module: &VbcModule, id: TypeId) -> Option<Owner> {
    let d = module.get_type(id)?;
    if d.id != id
        || d.kind != TypeKind::Record
        || d.clone_fn.is_some()
        || !d.type_params.is_empty()
        || !d.variants.is_empty()
    {
        return None;
    }
    let source = d.source_declaration.as_ref()?;
    if source.span.is_empty() || source.span.file_id.is_dummy() {
        return None;
    }
    let mut fields = List::new();
    for f in &d.fields {
        let TypeRef::Concrete(ty) = f.type_ref else {
            return None;
        };
        if f.declaration_type.as_ref() != Some(&f.type_ref) {
            return None;
        }
        fields.push((Text::from(module.get_string(f.name)?), ty));
    }
    Some(Owner {
        key: key(module, d)?,
        shape: Shape::Record {
            source: source.span,
            transparent: d.is_transparent_wrapper,
            fields,
        },
    })
}

/// Check both selected plans on either use. A transparent scalar is
/// erased to its payload. An opaque tensor handle retains or releases a
/// runtime lease directly in both tiers, with no user lifecycle calls.
fn direct_storage(module: &VbcModule, ty: &TypeRef, id: TypeId) -> Option<Owner> {
    let d = module.get_type(id)?;
    if !d.is_transparent_wrapper {
        if id.is_builtin() || drop_plan::builtin_drop_plan(id).is_some() || !d.fields.is_empty() {
            return None;
        }
        validate_type_descriptor(d, &module.strings).ok()?;
        let copy = copy_plan::build(module, ty).ok()?;
        if !matches!(copy.nodes.as_slice(), [CopyNode::TensorStorage])
            || !matches!(drop_plan::build(module, ty).ok()?, DropPlan::TensorStorage)
        {
            return None;
        }
        return record(module, id);
    }
    let TypeRef::Concrete(payload) = transparent_value_type(d, &module.strings).ok()?? else {
        return None;
    };
    if !payload.is_numeric() && !matches!(*payload, TypeId::BOOL | TypeId::CHAR) {
        return None;
    }
    let copy = copy_plan::build(module, ty).ok()?;
    if !matches!(
        copy.nodes.as_slice(),
        [CopyNode::Alias(NodeId(1)), CopyNode::Identity]
    ) || !matches!(drop_plan::build(module, ty).ok()?, DropPlan::Ignore)
    {
        return None;
    }
    record(module, id)
}

/// One tuple payload per case, bound to its own type parameter. Match every
/// tag, binding and component before admitting any of the cleanup paths.
/// Only the selected Drop plan executes here. An unrelated Clone
/// implementation on the sum does not establish a copy bound.
fn sum(module: &VbcModule, ty: &TypeRef, owners: &mut List<Owner>) -> Option<()> {
    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    let d = module.get_type(*base)?;
    if d.kind != TypeKind::Sum
        || d.id != *base
        || d.is_transparent_wrapper
        || args.is_empty()
        || args.len() != d.type_params.len()
        || args.len() != d.variants.len()
    {
        return None;
    }
    let DropPlan::Sum { owner, variants } = drop_plan::build(module, ty).ok()? else {
        return None;
    };
    if owner != *base || variants.len() != args.len() {
        return None;
    }
    let mut cases = List::new();
    for (index, (tag, components)) in variants.iter().enumerate() {
        let variant = &d.variants[index];
        let binder = &d.type_params[index];
        let [field] = variant.fields.as_slice() else {
            return None;
        };
        let [cleanup] = components.as_slice() else {
            return None;
        };
        if *tag != variant.tag
            || *tag as usize != index
            || binder.id.0 as usize != index
            || variant.kind != VariantKind::Tuple
            || variant.arity != 1
            || variant.payload.is_some()
            || variant.method_dispatch.is_some()
            || field.type_ref != TypeRef::Generic(binder.id)
            || field.declaration_type.as_ref() != Some(&field.type_ref)
        {
            return None;
        }
        let arg = &args[index];
        let TypeRef::Concrete(id) = arg else {
            return None;
        };
        match cleanup {
            DropPlan::Ignore if drop_plan::has_trivial_cleanup(arg) => {}
            DropPlan::Text if *id == TypeId::TEXT => {}
            DropPlan::Record { .. } if super::record::local_cleanup(module, arg, cleanup) => {
                let nested = module.get_type(*id)?;
                validate_type_descriptor(nested, &module.strings).ok()?;
                owners.push(record(module, *id)?);
            }
            _ => return None,
        }
        cases.push((
            Text::from(module.get_string(variant.name)?),
            Text::from(module.get_string(binder.name)?),
            binder.id.0,
        ));
    }
    owners.push(Owner {
        key: key(module, d)?,
        shape: Shape::Sum { cases },
    });
    Some(())
}

pub(super) fn collect(
    module: &VbcModule,
    limit: u16,
    op: &Instruction,
    owners: &mut List<Owner>,
) -> Option<()> {
    match op {
        Instruction::CloneTyped { src, dst, .. } if src.0 >= limit || dst.0 >= limit => None,
        Instruction::DropTyped { src, .. } if src.0 >= limit => None,
        Instruction::CloneTyped {
            type_ref: ty @ TypeRef::Concrete(id),
            ..
        }
        | Instruction::DropTyped {
            type_ref: ty @ TypeRef::Concrete(id),
            ..
        } => {
            owners.push(direct_storage(module, ty, *id)?);
            Some(())
        }
        Instruction::DropTyped { type_ref, .. } => sum(module, type_ref, owners),
        _ => None,
    }
}
