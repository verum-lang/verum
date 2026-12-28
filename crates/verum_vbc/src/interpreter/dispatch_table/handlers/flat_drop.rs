//! VM-local immutable plans for typed destruction. Only a fully
//! resolved, callback-free record can use a single owner release. All dynamic
//! evidence (including work limits and allocation membership) stays per drop.

use crate::{
    drop_plan::DropPlan,
    module::VbcModule,
    types::{TypeId, TypeKind, TypeRef},
};
use std::sync::{Arc, Weak};
use verum_common::{Maybe, Shared, well_known_types::WellKnownType};

pub(super) fn flat_work(module: &VbcModule, ty: &TypeRef, plan: &DropPlan) -> Maybe<usize> {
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

// A weak module identity prevents pointer reuse and causes Arc::make_mut
// to detach. Even a live old module does not authorize reuse under a new
// declaration table. Cache neither object identity nor the runtime budget.
const ENTRIES: usize = 16;
const MAX_PLAN: usize = 64;

pub(super) struct Prepared {
    pub ty: TypeRef,
    pub plan: DropPlan,
    pub flat: Maybe<usize>,
}

pub(in crate::interpreter) struct Plans {
    image: Weak<VbcModule>,
    entries: [Maybe<Shared<Prepared>>; ENTRIES],
    next: usize,
}

impl Plans {
    fn new(module: &Arc<VbcModule>) -> Self {
        Self {
            image: Arc::downgrade(module),
            entries: [const { None }; ENTRIES],
            next: 0,
        }
    }

    // A hit on a raw operand is possible only for a closed key containing
    // no binders, projections or context-sensitive witnesses. A changed
    // frame must resolve any other operand before the second lookup.
    pub(super) fn find(&self, module: &Arc<VbcModule>, ty: &TypeRef) -> Maybe<Shared<Prepared>> {
        if self.image.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        self.entries
            .iter()
            .map_while(Option::as_ref)
            .find(|p| p.ty == *ty)
            .cloned()
    }

    pub(super) fn remember(
        cache: &mut Maybe<Box<Self>>,
        module: &Arc<VbcModule>,
        prepared: Prepared,
    ) -> Shared<Prepared> {
        let cache = cache.get_or_insert_with(|| Box::new(Self::new(module)));
        if cache.image.as_ptr() != Arc::as_ptr(module) {
            **cache = Self::new(module);
        }
        let plan = Shared::new(prepared);
        cache.entries[cache.next] = Some(plan.clone());
        cache.next = (cache.next + 1) % ENTRIES;
        plan
    }
}

// Bound both the cache key and the storage reachable from a plan. The
// declaration builder also limits depth, but even a single variant or
// signature could otherwise retain a large input in every slot.
pub(super) fn simple(ty: &TypeRef) -> bool {
    match ty {
        TypeRef::Concrete(_) => true,
        TypeRef::Instantiated { args, .. } | TypeRef::Tuple(args) => {
            args.len() <= 8 && args.iter().all(|t| matches!(t, TypeRef::Concrete(_)))
        }
        _ => false,
    }
}

impl Prepared {
    pub(super) fn reusable(&self) -> bool {
        if !simple(&self.ty)
            || matches!(
                self.plan,
                DropPlan::Ignore
                    | DropPlan::Text
                    | DropPlan::TensorStorage
                    | DropPlan::Callable { .. }
            )
        {
            return false;
        }
        let mut pending = smallvec::SmallVec::<[&DropPlan; 8]>::new();
        pending.push(&self.plan);
        let mut left = MAX_PLAN - 1;
        let mut charge = |n: usize| {
            if n > left {
                return false;
            }
            left -= n;
            true
        };
        while let Some(plan) = pending.pop() {
            match plan {
                DropPlan::Ignore | DropPlan::Text | DropPlan::TensorStorage => {}
                DropPlan::Callable { .. } => return false,
                DropPlan::Record {
                    owner_args, fields, ..
                } => {
                    if !charge(owner_args.len())
                        || !charge(fields.len())
                        || !owner_args.iter().all(simple)
                    {
                        return false;
                    }
                    pending.extend(fields.iter());
                }
                DropPlan::Sum { variants, .. } => {
                    if !charge(variants.len()) {
                        return false;
                    }
                    for (_, fields) in variants {
                        if !charge(fields.len()) {
                            return false;
                        }
                        pending.extend(fields.iter());
                    }
                }
                DropPlan::Glue {
                    owner_args,
                    type_args,
                    ..
                } => {
                    if !charge(owner_args.len())
                        || !charge(type_args.len())
                        || !owner_args.iter().chain(type_args.iter()).all(simple)
                    {
                        return false;
                    }
                }
                DropPlan::SequenceStorage {
                    element_type,
                    element,
                    ..
                } => {
                    if !charge(2) || !simple(element_type) {
                        return false;
                    }
                    pending.push(element);
                }
            }
        }
        true
    }
}
