//! Bounded specialization of the two typed destruction walks. Only a fully
//! resolved, callback-free record can use a single owner release. All dynamic
//! evidence (including work limits and allocation membership) stays per drop.

use crate::{
    drop_plan::DropPlan,
    module::VbcModule,
    types::{TypeId, TypeKind, TypeRef},
};
use std::sync::{Arc, Weak};
use verum_common::{Maybe, well_known_types::WellKnownType};

/// One slot bounds retention even when a program generates many different
/// instantiations. Restrict both the key and the plan to shallow, small types.
pub(in crate::interpreter) struct Record {
    image: Weak<VbcModule>,
    ty: TypeRef,
    work: usize,
    plan: DropPlan,
}

impl Record {
    pub(super) fn accepts(module: &VbcModule, ty: &TypeRef, plan: &DropPlan) -> Maybe<usize> {
        let DropPlan::Record {
            owner,
            owner_args,
            fields,
        } = plan
        else {
            return None;
        };
        let direct = |args: &[TypeRef]| {
            args.len() <= 8 && args.iter().all(|arg| matches!(arg, TypeRef::Concrete(_)))
        };
        if *owner == TypeId::TUPLE
            || module.get_type(*owner)?.kind != TypeKind::Record
            || fields.len() > 16
            || !fields.iter().all(|p| matches!(p, DropPlan::Ignore))
            || !direct(owner_args)
            || !match ty {
                TypeRef::Concrete(id) => id == owner,
                TypeRef::Instantiated { base, args } => base == owner && direct(args),
                _ => false,
            }
        {
            return None;
        }
        // These records can own storage outside the declared field graph.
        for kind in [WellKnownType::Heap, WellKnownType::List, WellKnownType::Map] {
            if plan.standard_record_arguments(module, kind).is_some() {
                return None;
            }
        }
        // Each independent walk charges the root, every field and the free.
        Some(fields.len() + 2)
    }

    pub(super) fn new(module: &Arc<VbcModule>, ty: TypeRef, plan: DropPlan, work: usize) -> Self {
        Self {
            image: Arc::downgrade(module),
            ty,
            plan,
            work,
        }
    }

    #[inline]
    pub(super) fn lookup(
        &self,
        module: &Arc<VbcModule>,
        ty: &TypeRef,
        budget: usize,
    ) -> Maybe<&DropPlan> {
        (budget >= self.work && self.image.as_ptr() == Arc::as_ptr(module) && self.ty == *ty)
            .then_some(&self.plan)
    }
}
