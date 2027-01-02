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
    let direct = |args: &[TypeRef]| {
        args.len() <= 8 && args.iter().all(|arg| matches!(arg, TypeRef::Concrete(_)))
    };
    let ty_matches = |owner: TypeId| match ty {
        TypeRef::Concrete(id) => *id == owner,
        TypeRef::Instantiated { base, args } => *base == owner && direct(args),
        _ => false,
    };
    match plan {
        DropPlan::Record {
            owner,
            owner_args,
            fields,
            ..
        } => {
            if *owner == TypeId::TUPLE
                || module.get_type(*owner)?.kind != TypeKind::Record
                || fields.len() > 16
                || !fields.iter().all(|p| matches!(p, DropPlan::Ignore))
                || !direct(owner_args)
                || !ty_matches(*owner)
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
            Some(DropPlan::flat_owner_work(fields.len()))
        }
        DropPlan::Sum { owner, variants } => {
            if *owner == TypeId::TUPLE
                || module.get_type(*owner)?.kind != TypeKind::Sum
                || variants.is_empty()
                || variants.len() > 16
                || !ty_matches(*owner)
            {
                return None;
            }
            let mut max_fields = 0usize;
            for (_, fields) in variants {
                if fields.len() > 16 || !fields.iter().all(|p| matches!(p, DropPlan::Ignore)) {
                    return None;
                }
                max_fields = max_fields.max(fields.len());
            }
            // Conservative upper bound across all variants (root + max_fields + free).
            // Tight budgets below this bound fall back to `validate_typed_drop` so
            // exact per-variant work limits remain preserved.
            Some(DropPlan::flat_owner_work(max_fields))
        }
        _ => None,
    }
}

// A weak module identity prevents pointer reuse and causes Arc::make_mut
// to detach. Even a live old module does not authorize reuse under a new
// declaration table. Cache neither object identity nor the runtime budget.
const ENTRIES: usize = 16;
// Keep the original working set intact during a stream of distinct composite
// operands. A cold composite can evict only another composite.
const COMPOSITES: usize = 4;
// Previously the largest retained key was one root and eight concrete children.
// Count all descendants against that same bound, including reference targets.
const MAX_CHILDREN: usize = 8;
const MAX_PLAN: usize = 64;

pub(super) struct Prepared {
    pub ty: TypeRef,
    pub plan: DropPlan,
    pub flat: Maybe<usize>,
}

struct Window<const N: usize> {
    entries: [Maybe<Shared<Prepared>>; N],
    next: usize,
}

impl<const N: usize> Window<N> {
    fn new() -> Self {
        Self {
            entries: [const { None }; N],
            next: 0,
        }
    }

    fn remember(&mut self, plan: Shared<Prepared>) {
        self.entries[self.next] = Some(plan);
        self.next = (self.next + 1) % N;
    }
}

pub(in crate::interpreter) struct Plans {
    image: Weak<VbcModule>,
    direct: Window<ENTRIES>,
    composite: Window<COMPOSITES>,
}

impl Plans {
    fn new(module: &Arc<VbcModule>) -> Self {
        Self {
            image: Arc::downgrade(module),
            direct: Window::new(),
            composite: Window::new(),
        }
    }

    // A hit on a raw operand is possible only for a closed key containing
    // no binders, projections or context-sensitive witnesses. A changed
    // frame must resolve any other operand before the second lookup.
    pub(super) fn find(&self, module: &Arc<VbcModule>, ty: &TypeRef) -> Maybe<Shared<Prepared>> {
        if self.image.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let entries = if direct_key(ty) {
            self.direct.entries.as_slice()
        } else {
            self.composite.entries.as_slice()
        };
        entries
            .iter()
            .map_while(Option::as_ref)
            .find(|p| p.ty == *ty)
            .cloned()
    }

    /// Zero-allocation lookup for `TypeRef::Instantiated { base, args }` whose
    /// resolved type arguments are all `TypeRef::Concrete(id)`.
    pub(super) fn find_instantiated_concrete(
        &self,
        module: &Arc<VbcModule>,
        base: TypeId,
        arg_ids: &[TypeId],
    ) -> Maybe<Shared<Prepared>> {
        if self.image.as_ptr() != Arc::as_ptr(module)
            || arg_ids.len() > MAX_CHILDREN
            || (base == TypeId::ARRAY && arg_ids.len() != 1)
        {
            return None;
        }
        self.direct
            .entries
            .iter()
            .map_while(Option::as_ref)
            .find(|p| {
                matches!(
                    &p.ty,
                    TypeRef::Instantiated { base: b, args }
                        if *b == base
                            && args.len() == arg_ids.len()
                            && args
                                .iter()
                                .zip(arg_ids)
                                .all(|(a, id)| matches!(a, TypeRef::Concrete(c) if *c == *id))
                )
            })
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
        if direct_key(&plan.ty) {
            cache.direct.remember(plan.clone());
        } else {
            cache.composite.remember(plan.clone());
        }
        plan
    }
}

// Bound both the cache key and the storage reachable from a plan. The
// declaration builder also limits depth, but even a single variant or
// signature could otherwise retain a large input in every slot.
fn direct_key(ty: &TypeRef) -> bool {
    match ty {
        TypeRef::Concrete(_) => true,
        TypeRef::Array { element, .. } => matches!(element.as_ref(), TypeRef::Concrete(_)),
        TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args,
        } if args.len() != 1 => false,
        TypeRef::Instantiated { args, .. } | TypeRef::Tuple(args) => {
            args.len() <= MAX_CHILDREN && args.iter().all(|t| matches!(t, TypeRef::Concrete(_)))
        }
        _ => false,
    }
}

/// The raw-operand lookup precedes witness substitution. Every admitted
/// constructor must therefore be unchanged by frame substitution and
/// projection normalization. In particular, a reference is not opaque here:
/// its target can contain a binder, projection or a fallible array extent.
pub(super) fn simple(ty: &TypeRef) -> bool {
    if direct_key(ty) {
        return true;
    }
    let mut left = MAX_CHILDREN;
    let mut pending = smallvec::SmallVec::<[&TypeRef; MAX_CHILDREN]>::new();
    let mut current = ty;
    loop {
        let children = match current {
            TypeRef::Concrete(_) => &[][..],
            TypeRef::Reference { inner, .. } => std::slice::from_ref(inner.as_ref()),
            TypeRef::Array { element, .. } => std::slice::from_ref(element.as_ref()),
            TypeRef::Instantiated {
                base: TypeId::ARRAY,
                ..
            } => return false,
            TypeRef::Instantiated { args, .. } | TypeRef::Tuple(args) => args.as_slice(),
            _ => return false,
        };
        if children.len() > left {
            return false;
        }
        left -= children.len();
        pending.extend(children);
        let Some(next) = pending.pop() else {
            return true;
        };
        current = next;
    }
}

/// Bounded shape check for caching an immutable generic `TypeRef` operand at a
/// `DropTyped` site so generic frames skip repeated bytecode decoding.
pub(super) fn simple_generic_template(ty: &TypeRef) -> bool {
    let mut left = MAX_CHILDREN;
    let mut pending = smallvec::SmallVec::<[&TypeRef; MAX_CHILDREN]>::new();
    let mut current = ty;
    loop {
        let children = match current {
            TypeRef::Concrete(_) | TypeRef::Generic(_) => &[][..],
            TypeRef::Reference { inner, .. } => std::slice::from_ref(inner.as_ref()),
            TypeRef::Array { element, .. } => std::slice::from_ref(element.as_ref()),
            TypeRef::Instantiated {
                base: TypeId::ARRAY,
                ..
            } => return false,
            TypeRef::Instantiated { args, .. } | TypeRef::Tuple(args) => args.as_slice(),
            _ => return false,
        };
        if children.len() > left {
            return false;
        }
        left -= children.len();
        pending.extend(children);
        let Some(next) = pending.pop() else {
            return true;
        };
        current = next;
    }
}

// An allocation supplies the declaration. Hold only the resulting plan
// across publication of the empty slot and any reentrant user destructor.
// Builtins and plans outside the existing retention bounds stay local.
pub(super) enum PayloadPlan {
    Local(DropPlan),
    Linked(Shared<Prepared>),
}

impl PayloadPlan {
    pub(super) fn resolve(
        cache: &mut Maybe<Box<Plans>>,
        module: &Arc<VbcModule>,
        ty: &TypeRef,
    ) -> crate::interpreter::InterpreterResult<Self> {
        if let TypeRef::Concrete(id) = ty
            && let Some(leaf) = crate::drop_plan::builtin_drop_plan(*id)
        {
            return Ok(Self::Local(leaf));
        }
        // Exactly the DropTyped key policy. Never cache a raw frame
        // parameter or replace an issuing witness with a requested type.
        let closed = simple(ty);
        if closed && let Some(bound) = cache.as_deref().and_then(|plans| plans.find(module, ty)) {
            return Ok(Self::Linked(bound));
        }
        let plan = crate::drop_plan::build(module, ty).map_err(|message| {
            crate::interpreter::InterpreterError::InvalidOperand {
                message: message.into_string(),
            }
        })?;
        if !closed || !Prepared::fits(ty, &plan) {
            return Ok(Self::Local(plan));
        }
        let prepared = Prepared {
            ty: ty.clone(),
            flat: flat_work(module, ty, &plan),
            plan,
        };
        Ok(Self::Linked(Plans::remember(cache, module, prepared)))
    }

    pub(super) fn plan(&self) -> &DropPlan {
        match self {
            Self::Local(plan) => plan,
            Self::Linked(bound) => &bound.plan,
        }
    }
}

impl Prepared {
    pub(super) fn reusable(&self) -> bool {
        simple(&self.ty) && Self::fits(&self.ty, &self.plan)
    }

    fn fits(ty: &TypeRef, plan: &DropPlan) -> bool {
        if matches!(
            plan,
            DropPlan::Ignore | DropPlan::Text | DropPlan::TensorStorage | DropPlan::Callable { .. }
        ) {
            return false;
        }
        // Preserve the direct window's original retention policy for metadata
        // reached only through a declaration (e.g. an expanded alias).
        let composite = !direct_key(ty);
        let accepts = |ty: &TypeRef| direct_key(ty) || (composite && simple(ty));
        let mut pending = smallvec::SmallVec::<[&DropPlan; 8]>::new();
        pending.push(plan);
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
                        || !owner_args.iter().all(accepts)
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
                        || !owner_args.iter().chain(type_args.iter()).all(accepts)
                    {
                        return false;
                    }
                }
                DropPlan::SequenceStorage {
                    element_type,
                    element,
                    ..
                } => {
                    if !charge(2) || !accepts(element_type) {
                        return false;
                    }
                    pending.push(element);
                }
            }
        }
        true
    }
}
