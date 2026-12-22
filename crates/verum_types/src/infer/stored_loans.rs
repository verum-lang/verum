//! Stored references follow declaration-owned fields and parameter bindings.
//! Inspect borrowed semantic nodes without materializing recursive type instances.
use super::TypeChecker;
use crate::Type;
use verum_common::{List, Map, Set, Text};

const MAX_LOAN_SHAPE_STEPS: usize = 4096;

#[derive(Clone, Copy)]
struct Node<'a> {
    ty: &'a Type,
    scope: usize,
}

impl Node<'_> {
    fn key(self) -> (usize, usize) {
        (std::ptr::from_ref(self.ty).addr(), self.scope)
    }
}

#[derive(Default)]
struct StorageScope<'a> {
    bindings: List<(&'a Type, Node<'a>)>,
    declaration: Option<Text>,
    namespace: Option<Text>,
    raw_owner: bool,
}

type ScopeKey = (Option<Text>, Option<Text>, bool, List<(usize, (usize, usize))>);

impl<'a> StorageScope<'a> {
    fn intern(self, scopes: &mut List<Self>, ids: &mut Map<ScopeKey, usize>) -> usize {
        if self.bindings.is_empty() && self.declaration.is_none() && self.namespace.is_none() && !self.raw_owner {
            return 0;
        }
        let parameters = self.bindings.iter().map(|(slot, argument)| {
            (std::ptr::from_ref(*slot).addr(), argument.key())
        }).collect();
        let key = (self.declaration.clone(), self.namespace.clone(), self.raw_owner, parameters);
        *ids.entry(key).or_insert_with(|| {
            let id = scopes.len();
            scopes.push(self);
            id
        })
    }
}

fn queue<'a>(
    pending: &mut List<Node<'a>>,
    children: impl IntoIterator<Item = &'a Type>,
    scope: usize,
    remaining: usize,
) -> bool {
    for ty in children {
        if pending.len() >= remaining {
            return false;
        }
        pending.push(Node { ty, scope });
    }
    true
}

#[derive(Clone, Copy, PartialEq)]
enum StorageInspection {
    Stored,
    RawOwnerLayout,
    Exposable,
    ReturnedFromOwnedInput,
    Writable,
    SharedRetention,
    ReachableExclusive,
    DeclaredLinear,
}

fn immediate(ty: &Type, inspection: StorageInspection) -> Option<bool> {
    if inspection == StorageInspection::RawOwnerLayout
        && matches!(ty, Type::UnsafeReference { .. } | Type::Function { .. })
    {
        // These slots are covered by the defining module's unsafe invariant.
        // Managed references elsewhere in the same record still carry loans.
        return Some(false);
    }
    if inspection == StorageInspection::DeclaredLinear {
        // Borrowing a value or retaining a callable signature does not transfer
        // ownership of the referent or of the signature's input/output types.
        return match ty {
            Type::Named { .. } | Type::Generic { .. } | Type::Var(_)
            | Type::Tuple(_) | Type::Record(_) | Type::Variant(_) | Type::ExtensibleRecord { .. }
            | Type::Array { .. } | Type::Refined { .. } | Type::CapabilityRestricted { .. }
            | Type::Ownership { .. } => None,
            _ => Some(false),
        };
    }
    match ty {
        Type::Reference { mutable, .. }
        | Type::CheckedReference { mutable, .. }
        | Type::UnsafeReference { mutable, .. } => {
            if inspection == StorageInspection::ReachableExclusive {
                // A shared reference cannot provide exclusive access to its
                // slot. Its contents can still hold an independent capability.
                return (*mutable).then_some(true);
            }
            if inspection == StorageInspection::SharedRetention && *mutable {
                // An exclusive slot cannot hold a shared loan. Its referent
                // may itself have writable fields that can hold one, however.
                None
            } else {
                Some(inspection != StorageInspection::Writable || *mutable)
            }
        }
        Type::GenRef { .. } => Some(true),
        Type::Tensor { .. } if inspection == StorageInspection::ReachableExclusive => Some(true),
        Type::Pointer { mutable, .. } | Type::VolatilePointer { mutable, .. }
            if matches!(inspection, StorageInspection::Writable | StorageInspection::SharedRetention) =>
        {
            Some(*mutable)
        }
        Type::Pointer { .. } | Type::VolatilePointer { .. } | Type::Slice { .. }
            if matches!(inspection, StorageInspection::Exposable | StorageInspection::ReturnedFromOwnedInput | StorageInspection::ReachableExclusive) =>
        {
            Some(true)
        }
        Type::Unit
        | Type::Never
        | Type::Bool
        | Type::Int
        | Type::Float
        | Type::Char
        | Type::Text
        | Type::Pointer { .. }
        | Type::VolatilePointer { .. }
        | Type::Meta { .. }
        | Type::Universe { .. }
        | Type::Prop
        | Type::Interval
        | Type::Lifetime { .. } => Some(false),
        Type::Named { path, args }
            if args.is_empty()
                && path
                    .as_ident()
                    .is_some_and(|id| matches!(id.as_str(), "Path" | "Glue")) =>
        {
            Some(false)
        }
        _ => None,
    }
}

fn same_parameter(parameter: &Type, candidate: &Type) -> bool {
    match (parameter, candidate) {
        (Type::Var(left), Type::Var(right)) => left == right,
        // Legacy declaration metadata can retain a named lexical parameter.
        // Only a recorded empty argument slot may bind such a spelling.
        (
            Type::Named {
                path: left,
                args: a,
            },
            Type::Named {
                path: right,
                args: b,
            },
        ) if a.is_empty() && b.is_empty() => left == right,
        _ => false,
    }
}

impl TypeChecker {
    fn loan_node<'a>(
        &'a self,
        mut node: Node<'a>,
        scopes: &[StorageScope<'a>],
        remaining: &mut usize,
    ) -> Option<Node<'a>> {
        loop {
            *remaining = remaining.checked_sub(1)?;
            let bound = scopes[node.scope].bindings
                .iter()
                .find(|(parameter, _)| same_parameter(parameter, node.ty))
                .map(|(_, value)| *value)
                .or_else(|| match node.ty {
                    Type::Var(variable) => {
                        self.unifier
                            .get_substitution()
                            .get(variable)
                            .map(|ty| Node {
                                ty,
                                scope: node.scope,
                            })
                    }
                    // A forward field has an owner but no arguments. Interpret
                    // a completed, closed declaration in its own lexical scope.
                    Type::Placeholder { name, .. } => self
                        .source_type_registration
                        .completed_declaration(name)
                        .filter(|decl| decl.generics.is_empty() && decl.value_params.is_empty())
                        .and_then(|_| self.ctx.type_defs.get(name))
                        .map(|ty| Node { ty, scope: 0 }),
                    _ => None,
                });
            let Some(next) = bound else {
                return Some(node);
            };
            if next.key() == node.key() {
                return Some(node);
            }
            node = next;
        }
    }

    /// Only value-bearing positions retain loans. Parameter names are bound by
    /// their exact declaration roster; phantom arguments are not stored fields.
    /// A callable signature does not describe its captures, so callable storage
    /// remains unknown, like any other missing layout evidence.
    pub(super) fn carries_stored_loan(&self, ty: &Type) -> bool {
        self.stored_loan_shape(ty, StorageInspection::Stored)
    }

    /// Positive evidence that an element stores a reference. An opaque
    /// callable or parameter alone proves neither presence nor absence.
    pub(super) fn has_declared_stored_loan(&self, ty: &Type) -> bool {
        self.storage_shape(ty, StorageInspection::Stored) == Some(true)
    }

    /// An opaque call can re-expose a raw address or a borrowed view even if
    /// reading its elements would yield only scalars.
    pub(super) fn may_supply_call_borrow(&self, ty: &Type) -> bool {
        self.stored_loan_shape(ty, StorageInspection::Exposable)
    }

    /// A safe function cannot return a reference to backing storage that it
    /// owns by value. References inside that storage, raw address inputs,
    /// borrowed slices and opaque closures can still reach caller storage.
    pub(super) fn may_return_input_loan(&self, ty: &Type) -> bool {
        self.stored_loan_shape(ty, StorageInspection::ReturnedFromOwnedInput)
    }

    pub(super) fn may_store_writable_reference(&self, ty: &Type) -> bool {
        self.stored_loan_shape(ty, StorageInspection::Writable)
    }

    /// Can an existing payload expose writable storage outside its own place?
    pub(super) fn may_expose_external_exclusive(&self, ty: &Type) -> bool {
        self.stored_loan_shape(ty, StorageInspection::ReachableExclusive)
    }

    /// A shared loan cannot be installed in an exclusively borrowed slot.
    /// Follow the same declaration-owned layout and its writable referents;
    /// unknown layouts still admit either permission conservatively. This is
    /// only a disjointness proof, not proof that two referent types coincide.
    pub(super) fn may_retain_shared_loan(&self, destination: &Type) -> bool {
        self.stored_loan_shape(destination, StorageInspection::SharedRetention)
    }

    /// Use the same exact runtime declaration authority as VBC. A short name,
    /// archive bundle name or unresolved forward declaration owns no storage.
    pub(super) fn declared_runtime_storage_carrier(
        &self, name: &verum_common::Text,
    ) -> Option<verum_common::well_known_types::WellKnownType> {
        let (owner, _) = name.rsplit_once('.')?;
        let declaration = self.source_type_registration.completed_declaration(name)?;
        if !matches!(declaration.body, verum_ast::TypeDeclBody::Record(_))
            || !declaration.value_params.is_empty()
            || declaration.generics.iter().any(|parameter|
                !matches!(parameter.kind, verum_ast::ty::GenericParamKind::Type { .. }))
        {
            return None;
        }
        let carrier = verum_common::well_known_types::WellKnownType::from_declaration(
            declaration.name.name.as_str(), owner,
        )?;
        let positions = carrier.retained_storage_parameters();
        (!positions.is_empty() && positions.len() == declaration.generics.len()).then_some(carrier)
    }

    /// A primitive carrier is established by the language registrar, never by
    /// a source declaration that happens to use the same spelling.
    pub(super) fn has_registered_scalar_storage(&self, ty: &Type) -> bool {
        self.conversion_nominal_head(ty).is_some_and(|(name, args)| {
            args.is_empty()
                && self.ctx.builtin_type_definition(&name) == Some(ty)
                && verum_common::well_known_types::type_names::is_primitive_value_type(&name)
        })
    }

    /// Every implementation of the canonical Integer protocol has a primitive
    /// integer carrier. A lexical premise about this exact binder extends
    /// that fact to its generic body.
    pub(super) fn has_integer_representation_bound(&self, var: crate::ty::TypeVar) -> bool {
        self.integer_representation_bound(var, None)
    }

    fn integer_representation_bound(
        &self, var: crate::ty::TypeVar, active: Option<&crate::protocol::ProtocolChecker>,
    ) -> bool {
        use crate::protocol::{MACHINE_INTEGER_PROTOCOL, ProtocolBound, WhereClause};
        if !self.unifier.is_rigid(var) { return false; }
        let Some(bounds) = self.type_var_bounds.get(&var) else { return false; };
        let ty = Type::Var(var);
        let premise = WhereClause { ty: ty.clone(), bounds: bounds.clone() };
        let integer = ProtocolBound::object(MACHINE_INTEGER_PROTOCOL);
        let callables = Default::default();
        let environment = self.source_type_registration.proof_environment(
            std::slice::from_ref(&premise), &callables,
        );
        // A loan walk may already hold the protocol read lock. Reuse that view
        // even when a writer is waiting, and lock only for a standalone query.
        let guard;
        let protocols = match active {
            Some(registry) => registry,
            None => {
                guard = self.protocol_checker.read();
                &*guard
            }
        };
        protocols.bound_follows_from_assumptions(&ty, &integer, environment).unwrap_or(false)
    }

    /// A sum's payload and its positional binders come from the same
    /// declaration. An importer may never have installed a flat type binding
    /// for the qualified name used in a method's return type.
    fn declared_loan_layout<'a>(
        &'a self,
        name: &Text,
        arity: usize,
    ) -> Option<(&'a Type, impl Iterator<Item = &'a Type> + use<'a>, bool)> {
        let fields = self.ctx.lookup_type(&format!("__struct_fields_{name}"))
            .or_else(|| self.ctx.lookup_type(&format!("__newtype_inner_{name}")))
            .or_else(|| self.ctx.lookup_type(&format!("__tuple_fields_{name}")))
            .or_else(|| self.ctx.type_aliases.get(name));
        let (body, slots, named, is_declared_sum) = if fields.is_none() && name.contains(".")
            && let Some((slots, body)) = self.unifier.declared_variant_template(name)
        {
            if !matches!(body, Type::Variant(_)) || slots.len() != arity {
                return None;
            }
            (body, slots.as_slice(), None, true)
        } else {
            let body = fields.or_else(|| self.ctx.lookup_type(name))?;
            if self.conversion_nominal_head(body).is_some_and(|(owner, body_args)| {
                owner == *name || (fields.is_none() && arity > 0 && body_args.is_empty())
            }) {
                return None;
            }
            let parameters = match self.ctx.lookup_type(&format!("__type_params_{name}")) {
                Some(Type::Record(parameters)) if parameters.len() == arity => Some(parameters),
                None if arity == 0 => None,
                _ => return None,
            };
            let is_sum = fields.is_none() && name.contains(".") && matches!(body, Type::Variant(_));
            (body, &[][..], parameters, is_sum)
        };
        let parameters = slots.iter().chain(named.into_iter().flat_map(|fields| fields.values()));
        Some((body, parameters, is_declared_sum))
    }

    fn stored_loan_shape(&self, ty: &Type, inspection: StorageInspection) -> bool {
        self.storage_shape(ty, inspection).unwrap_or(true)
    }

    /// A declaration can require consumption through its actual unique fields,
    /// even if its own handle is affine or unrestricted. A free type variable
    /// does not supply a declaration. Exhausting the traversal is a distinct
    /// outcome and cannot authorize discarding the value.
    pub(super) fn contains_declared_linear(&self, ty: &Type) -> Option<bool> {
        self.storage_shape(ty, StorageInspection::DeclaredLinear)
    }

    /// A record's parameter bound selects the associated field type, even if a
    /// different protocol on that same concrete receiver uses the same member.
    fn closed_storage_projection<'a>(
        &'a self,
        protocols: &'a crate::protocol::ProtocolChecker,
        input: Node<'a>,
        member: &str,
        declaration_key: &Text,
        scopes: &[StorageScope<'a>],
        budget: &mut usize,
    ) -> Option<(Text, &'a Type)> {
        use verum_ast::ty::{GenericParamKind, TypeBoundKind};
        let declaration = self.source_type_registration.completed_declaration(declaration_key)?;
        if declaration.generic_where_clause.is_some() || declaration.meta_where_clause.is_some() {
            return None;
        }
        let Type::Record(slots) = self.ctx.lookup_type(&format!("__type_params_{declaration_key}"))? else {
            return None;
        };
        let mut names = slots.iter().filter(|(_, slot)| same_parameter(slot, input.ty));
        let parameter = names.next()?.0;
        if names.next().is_some() {
            return None;
        }
        let bounds = declaration.generics.iter().find_map(|parameter_decl| {
            match &parameter_decl.kind {
                GenericParamKind::Type { name, bounds, .. } if &name.name == parameter => Some(bounds),
                _ => None,
            }
        })?;
        let [bound] = bounds.as_slice() else { return None };
        let TypeBoundKind::Protocol(path) = &bound.kind else { return None };
        let (module, _) = declaration_key.rsplit_once('.')?;
        let key = if let Some(short) = path.as_ident() {
            Self::source_type_declaration_key(module, &short.name)
        } else {
            self.path_to_string(path)
        };
        let source = self.source_type_registration.completed_declaration(&key)?;
        if !matches!(&source.body, verum_ast::TypeDeclBody::Protocol(_)) {
            return None;
        }
        let actual = self.loan_node(input, scopes, budget)?;
        let (owner, args) = self.conversion_nominal_head(actual.ty)?;
        if !owner.contains(".") || !args.is_empty() {
            return None;
        }
        let path = Self::text_to_path(&key);
        let member = Text::from(member);
        if !protocols.lookup_protocol(&path)?.associated_types.contains_key(&member) {
            return None;
        }
        let (selected, _) = protocols.find_impl_for_instantiation(actual.ty, &path, &[])?;
        if !selected.parameters.is_empty() || !selected.where_clauses.is_empty() {
            return None;
        }
        let (module, _) = protocols.source_for_selected_implementation(selected)?;
        Some((module, selected.ordinary_associated_type(&member).ok()??))
    }

    fn storage_shape(&self, ty: &Type, inspection: StorageInspection) -> Option<bool> {
        let linear = inspection == StorageInspection::DeclaredLinear;
        if let Some(present) = immediate(ty, inspection) {
            return Some(present);
        }
        let mut pending = List::from_iter([Node { ty, scope: 0 }]);
        let mut scopes = List::from_single(StorageScope::default());
        let protocols: std::cell::OnceCell<parking_lot::RwLockReadGuard<'_, crate::protocol::ProtocolChecker>> =
            std::cell::OnceCell::new();
        let mut scope_ids = Map::new();
        let mut visited = Set::new();
        // Non-regular recursive applications can keep constructing distinct
        // environments. Exhaustion means unknown, never reference-free storage.
        let mut remaining = MAX_LOAN_SHAPE_STEPS;
        while let Some(node) = pending.pop() {
            let Some(node) = self.loan_node(node, &scopes, &mut remaining) else {
                return None;
            };
            if !visited.insert(node.key()) {
                continue;
            }
            let inspection = if scopes[node.scope].raw_owner { StorageInspection::RawOwnerLayout } else { inspection };
            if let Some(present) = immediate(node.ty, inspection) {
                if present {
                    return Some(true);
                }
                continue;
            }
            let child = |ty| Node {
                ty,
                scope: node.scope,
            };
            match node.ty {
                Type::Var(var) if self.integer_representation_bound(*var, protocols.get().map(|guard| &**guard)) => continue,
                Type::Reference { mutable: false, inner } | Type::CheckedReference { mutable: false, inner }
                    if inspection == StorageInspection::ReachableExclusive => pending.push(child(inner)),
                Type::Reference { mutable: true, inner }
                | Type::CheckedReference { mutable: true, inner }
                | Type::UnsafeReference { mutable: true, inner }
                    if inspection == StorageInspection::SharedRetention =>
                {
                    pending.push(child(inner));
                }
                Type::Var(_) if linear => continue,
                Type::Array { size: Some(crate::ty::ArrayLength::Known(0)), .. } if linear => continue,
                Type::Tuple(parts) => {
                    if !queue(&mut pending, parts, node.scope, remaining) {
                        return None;
                    }
                }
                Type::Record(fields) | Type::Variant(fields) => {
                    if !queue(&mut pending, fields.values(), node.scope, remaining) {
                        return None;
                    }
                }
                Type::ExtensibleRecord { fields, row_var } => {
                    if row_var.is_some() && !linear {
                        return None;
                    }
                    if !queue(&mut pending, fields.values(), node.scope, remaining) {
                        return None;
                    }
                }
                Type::Array { element, .. }
                | Type::Slice { element }
                | Type::Tensor { element, .. } => pending.push(child(element)),
                // Path application can recover a value of the carrier. Retain
                // its loans through the witness, including through generic
                // substitution. The endpoint terms are indices, not storage.
                Type::Eq { ty: carrier, .. } | Type::PathType { space: carrier, .. } => {
                    pending.push(child(carrier));
                }
                Type::Refined { base, .. } | Type::CapabilityRestricted { base, .. } => {
                    pending.push(child(base))
                }
                Type::Ownership { inner, .. }
                | Type::Quantified { inner, .. }
                | Type::Exists { body: inner, .. }
                | Type::Forall { body: inner, .. } => pending.push(child(inner)),
                Type::Generic { name, args } if name.starts_with("::") && args.len() == 1 => {
                    let result = scopes[node.scope].declaration.as_ref().and_then(|owner| {
                        self.closed_storage_projection(
                            protocols.get_or_init(|| self.protocol_checker.read()),
                            child(&args[0]), &name[2..], owner, &scopes, &mut remaining,
                        )
                    });
                    if let Some((module, result)) = result {
                        // An imported associated assignment may use a sibling
                        // type's local spelling. Resolve it in the implementation.
                        let scope = StorageScope {
                            namespace: Some(module),
                            raw_owner: inspection == StorageInspection::RawOwnerLayout,
                            ..StorageScope::default()
                        }.intern(&mut scopes, &mut scope_ids);
                        pending.push(Node { ty: result, scope });
                    } else if !linear {
                        return None;
                    }
                }
                Type::Named { .. } | Type::Generic { .. } => {
                    let Some((mut name, args)) = self.conversion_nominal_head(node.ty) else {
                        return None;
                    };
                    if let Some(module) = &scopes[node.scope].namespace
                        && !name.contains(".")
                    {
                        // Compact archive payloads may spell a sibling type
                        // without its module. The flat alias can belong to a
                        // different module in the importing program.
                        let declared = |key: &Text| {
                            self.source_type_registration.completed_declaration(key).is_some()
                                || self.core_metadata.as_ref().is_some_and(|metadata|
                                    Self::metadata_type_with_declaring_key(metadata, key).is_some())
                        };
                        let qualified: Text = format!("{module}.{name}").into();
                        if declared(&qualified) {
                            name = qualified;
                        } else if let Some(binding) = self.core_metadata.as_ref()
                            .and_then(|metadata| metadata.get_declaration_type_bindings(module.as_str()))
                            .and_then(|bindings| bindings.get(&name))
                        {
                            let Some(target) = binding.as_ref().filter(|target| declared(target)) else {
                                return None;
                            };
                            name = target.clone();
                        } else if self.has_registered_scalar_storage(node.ty) {
                            continue;
                        } else {
                            return None;
                        }
                    } else if self.has_registered_scalar_storage(node.ty) {
                        continue;
                    }
                    if scopes[node.scope].namespace.is_none() && !name.contains(".") {
                        // A mounted or renamed sum/record (e.g. prelude `Result` or
                        // `mount core.base.result.Result as Res`) is stored in `ctx`
                        // as an argless nominal redirect (`Named("core.base.result.Result", [])`).
                        // Follow the redirect chain while retaining the caller's type arguments.
                        while self.ctx.lookup_type(&format!("__struct_fields_{name}")).is_none()
                            && self.ctx.lookup_type(&format!("__newtype_inner_{name}")).is_none()
                            && self.ctx.lookup_type(&format!("__tuple_fields_{name}")).is_none()
                            && !self.ctx.type_aliases.contains_key(&name)
                            && let Some(redirect) = self.ctx.lookup_type(&name)
                            && let Some((target, redirect_args)) = self.conversion_nominal_head(redirect)
                            && redirect_args.is_empty()
                            && target != name
                        {
                            remaining = remaining.checked_sub(1)?;
                            name = target;
                            if name.contains(".") {
                                break;
                            }
                        }
                    }
                    if linear && !name.contains(".") {
                        if let Some((declaration, owner)) = self.declaring_source_type_declaration(&name) {
                            name = Self::source_type_declaration_key(&owner, &declaration.name.name);
                        } else if let Some((_, key)) = self.lookup_type_mount_scoped_with_key(&name, "") {
                            name = key;
                        }
                    }
                    if linear && self.affine_tracker.is_linear_type(&name) {
                        return Some(true);
                    }
                    let layout = self.declared_loan_layout(&name, args.len());
                    if !linear && layout.is_none() { return None; }
                    if let Some(carrier) = self.declared_runtime_storage_carrier(&name)
                        && let positions = carrier.retained_storage_parameters()
                        && positions.len() == args.len()
                        && positions.iter().all(|position| *position < args.len())
                    {
                        // This exact runtime declaration owns or retains its
                        // backing allocation. Payloads still carry their actual
                        // nested references; allocation ownership erases none.
                        // Its buffer can be exposed by an opaque call even when
                        // the elements themselves contain no references.
                        if matches!(inspection, StorageInspection::Exposable | StorageInspection::ReachableExclusive) {
                            return Some(true);
                        }
                        let positions = if linear { carrier.structural_child_parameters() } else { positions };
                        if !queue(
                            &mut pending,
                            positions.iter().map(|position| &args[*position]),
                            node.scope,
                            remaining,
                        ) {
                            return None;
                        }
                        continue;
                    }
                    let Some((body, parameters, is_declared_sum)) = layout else {
                        if linear { continue; }
                        return None;
                    };
                    let mut bindings = List::new();
                    for (parameter, argument) in parameters.zip(args) {
                        let Some(argument) = self.loan_node(child(argument), &scopes, &mut remaining)
                        else {
                            return None;
                        };
                        bindings.push((parameter, argument));
                    }
                    let namespace = is_declared_sum.then(|| name.rsplit_once('.'))
                        .flatten().map(|(module, _)| Text::from(module));
                    let raw_owner = inspection == StorageInspection::RawOwnerLayout
                        || inspection == StorageInspection::Stored && args.is_empty() && self.has_raw_storage_owner(&name);
                    let declaration = (!bindings.is_empty()).then_some(name);
                    let scope = StorageScope { bindings, declaration, namespace, raw_owner }
                        .intern(&mut scopes, &mut scope_ids);
                    if !queue(&mut pending, [body], scope, remaining) {
                        return None;
                    }
                }
                _ if linear => continue,
                _ => return None,
            }
        }
        Some(false)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/stored_loans.rs"]
mod tests;
