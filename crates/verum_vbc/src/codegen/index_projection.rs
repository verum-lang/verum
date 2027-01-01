//! Resolve record and index projections against the declarations that own their storage.
use super::*;
use crate::types::{TypeDescriptor, TypeId, TypeRef};

pub(in crate::codegen) enum DeclaredReceiverMethod<'a> {
    Function(&'a FunctionInfo, crate::types::TypeRef),
    Protocol(crate::codegen::protocol_results::ProtocolMethod),
    Application(crate::codegen::receiver_specialization::AppliedReceiverMethod),
}

pub(super) struct ProjectionMethod {
    name: String,
    id: crate::module::FunctionId,
    witnesses: Vec<crate::types::TypeRef>,
    pub(super) result: crate::types::TypeRef,
    index_implementation: Option<IndexImplementation>,
}

struct IndexImplementation {
    source: verum_ast::source_implementation::AssociatedImplementationSource,
    owner: TypeRef,
    key: TypeRef,
    protocol: TypeId,
    index_protocol: TypeId,
}

enum ReceiverAdjustment {
    Native(usize),
    Method(ProjectionMethod),
}

struct FieldProjection {
    owner: crate::types::TypeRef,
    ordinal: u32,
    adjustments: Vec<ReceiverAdjustment>,
}

struct IndexProjection {
    adjustments: Vec<ReceiverAdjustment>,
    element: Option<crate::types::TypeRef>,
    method: Option<ProjectionMethod>,
}

impl VbcCodegen {
    /// A receiver expression can name a receiverless associated function. Its
    /// nominal owner selects the declaration, but supplies no runtime argument.
    pub(in crate::codegen) fn declared_static_receiver_method(
        &self, receiver: &crate::types::TypeRef, method: &str, arity: impl Into<Option<usize>>,
    ) -> CodegenResult<verum_common::Maybe<(&FunctionInfo, crate::types::TypeRef)>> {
        let Some(owner) = self.body_declaration_type(receiver)
            .and_then(|ty| self.expand_declared_alias(ty)) else { return Ok(None); };
        let owner = crate::receiver_methods::pointee(&owner);
        let Some(descriptor) = owner.base_type_id().and_then(|id| self.type_by_id(id)) else { return Ok(None); };
        let Some(name) = self.type_declaration_identity(descriptor) else { return Ok(None); };
        let Some(key) = self.registered_receiver_method(&name, method) else { return Ok(None); };
        let accepts_owner = |function: &FunctionInfo| {
            function.variant_tag.is_none() && !function.is_const && self.bind_static_receiver_declaration(
                function, owner, &mut crate::mono::TypeSubstitution::empty(),
            ).is_some()
        };
        let function = if let Some(arity) = arity.into() {
            let selected = self.static_receiver_specialization(&key, owner, arity)?;
            let Some(function) = selected.or_else(|| self.ctx.lookup_function_with_arity(&key, arity))
                else { return Ok(None); };
            if function.param_count != arity || self.has_declared_method_receiver(function)? || !accepts_owner(function) {
                return Ok(None);
            }
            function
        } else {
            let mut matches = self.receiver_implementations(&key).filter(|function| accepts_owner(function));
            let Some(function) = matches.next() else { return Ok(None); };
            if matches.any(|other| other.id != function.id) {
                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                    format!("ambiguous static method value `{key}` requires a callable context"),
                )));
            }
            function
        };
        Ok(Some((function, owner.clone())))
    }

    /// Select the method using the declared receiver, retaining every argument
    /// through alias expansion and Deref. Rendered names identify declarations;
    /// they never carry the receiver's generic evidence.
    pub(in crate::codegen) fn declared_receiver_call(
        &self, receiver: &crate::types::TypeRef, method: &str, operands: &[Expr],
        explicit: &[verum_ast::ty::GenericArg], depth: usize,
    ) -> CodegenResult<verum_common::Maybe<DeclaredReceiverMethod<'_>>> {
        use crate::codegen::protocol_results::MethodCall;
        let call = MethodCall { operands, explicit, depth };
        let arity = operands.len() + 1;
        let mut owner = self.body_declaration_type(receiver).ok_or_else(|| CodegenError::new(
            CodegenErrorKind::InvalidSourceSignature("receiver has no consistent declaration under the callable's equalities".into()),
        ))?;
        let mut seen = verum_common::List::new();
        for _ in 0..64 {
            if let Some(member) = self.declared_bound_method(&owner, method, operands.len(), call) {
                return member.map(|member| Some(DeclaredReceiverMethod::Protocol(member)));
            }
            let pointee = crate::receiver_methods::pointee(&owner);
            if pointee != &owner {
                owner = pointee.clone();
                continue;
            }
            if !explicit.is_empty() && (matches!(owner, crate::types::TypeRef::Dynamic(_))
                || owner.base_type_id().and_then(|id| self.type_by_id(id))
                    .is_some_and(|declaration| declaration.kind == crate::types::TypeKind::Protocol))
            {
                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
                    "the erased protocol method `{method}` has no declared method argument binding"
                ))));
            }
            if let crate::types::TypeRef::Dynamic(object) = &owner {
                return self.declared_dynamic_method(object, method, arity.saturating_sub(1))
                    .map(|member| member.map(DeclaredReceiverMethod::Protocol));
            }
            if owner.base_type_id().and_then(|id| self.type_by_id(id))
                .is_some_and(|declaration| declaration.kind == crate::types::TypeKind::Protocol)
            {
                return self.nominal_protocol_method(owner, method, arity.saturating_sub(1))
                    .map(|member| member.map(DeclaredReceiverMethod::Protocol));
            }
            if matches!(owner, crate::types::TypeRef::Generic(_)
                | crate::types::TypeRef::AssociatedProjection { .. }) {
                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
                    "no declared protocol method `{method}` for parametric receiver {owner:?}"
                ))));
            }
            if let Some(key) = self.structural_receiver_method_key(&owner, method, arity, None)? {
                let function = self.receiver_specialization(&key, Some(&owner), arity, None)?
                    .or_else(|| self.ctx.lookup_qualified_function(&key));
                return Ok(function.map(|function| DeclaredReceiverMethod::Function(function, owner)));
            }
            let Some(owner_id) = owner.base_type_id() else {
                return Ok(None);
            };
            let resolved_key = self.registered_owner_receiver_method(owner_id, method, arity);
            if let Some(key) = resolved_key {
                if let Some(application) = self.applied_receiver_method(&key, &owner, call, false)? {
                    return Ok(Some(DeclaredReceiverMethod::Application(application)));
                }
                let selected = self.receiver_specialization(&key, Some(&owner), arity, None)?;
                let Some(function) = selected.or_else(|| self.ctx.lookup_qualified_function(&key)) else { return Ok(None); };
                return Ok((function.param_count == arity
                    && function.param_names.first().is_some_and(|name| name == "self"))
                    .then_some(DeclaredReceiverMethod::Function(function, owner)));
            }
            if seen.contains(&owner) { return Ok(None); }
            seen.push(owner.clone());
            let Some(expanded) = self.expand_declared_alias(owner.clone()) else { return Ok(None); };
            if expanded != owner { owner = expanded; continue; }
            let Some((_, next)) = self.dereference_projection(&owner, false) else { return Ok(None); };
            owner = next;
        }
        Ok(None)
    }

    /// Resolve a receiver method key for a declaration with no source spelling.
    /// An explicit scalar binding or cast is selected by `scalar_operand_method`.
    pub(super) fn registered_owner_receiver_method(
        &self,
        owner_id: crate::types::TypeId,
        method: &str,
        arity: usize,
    ) -> Option<String> {
        let descriptor = self.type_by_id(owner_id)?;
        let name = self.type_declaration_identity(descriptor)?;
        let direct = self.registered_receiver_method(&name, method);
        // A primitive descriptor can belong to the module that registered the
        // first protocol implementation. Its inherent method can live elsewhere.
        // Prefer the canonical declaration over an unrelated spelling sharing
        // the ID, but never promote a short import without its exact linkage.
        if owner_id.is_numeric() && descriptor.kind == crate::types::TypeKind::Primitive
            && let Some(scalar) = owner_id.well_known_name()
            && (direct.is_none() || name.as_str().rsplit('.').next() != Some(scalar))
            && let Some(key) = self.registered_receiver_method(scalar, method)
            && let Some(info) = self.ctx.lookup_qualified_function(&key)
            && info.param_count == arity && info.param_names.first().is_some_and(|name| name == "self")
            && let Some(decl) = self.declared_callable_descriptors.get(&info.id)
            && decl.parent_type == Some(owner_id) && decl.has_source_body
            && let Some(origin) = decl.origin_module.and_then(|id| self.ctx.strings.get(id.0 as usize))
            && let Some(linkage) = self.declared_callable_name(info.id)
            && verum_common::qualified_name::is_qualified_module_name(origin, &key, &linkage)
            && self.ctx.lookup_qualified_function(&linkage).is_some_and(|exact| exact.id == info.id)
        {
            return Some(linkage.into_string());
        }
        direct.or_else(|| {
            if !owner_id.is_builtin() {
                return None;
            }
            for other in &self.types {
                if other.id != owner_id || other.kind != crate::types::TypeKind::Primitive {
                    continue;
                }
                let Some(other_name) = self.type_declaration_identity(other) else {
                    continue;
                };
                if other_name == name {
                    continue;
                }
                if let Some(found) = self.registered_receiver_method(&other_name, method) {
                    return Some(found);
                }
            }
            owner_id
                .well_known_name()
                .and_then(|scalar| self.registered_receiver_method(scalar, method))
        })
    }

    /// Runtime carrier identity follows the defining descriptor, even when a
    /// source producer assigned a local ID. Foreign same-leaf declarations do
    /// not inherit a carrier merely by resembling its name or layout.
    pub(in crate::codegen) fn declared_runtime_carrier(
        &self,
        id: crate::types::TypeId,
    ) -> Option<WKT> {
        if let Some(carrier) = id.well_known_name().and_then(WKT::from_name) {
            return Some(carrier);
        }
        if let Some(declaration) = self.type_by_id(id) {
            if declaration.kind != crate::types::TypeKind::Record {
                return None;
            }
            let identity = self.type_declaration_identity(declaration)?;
            let (owner, name) = identity.rsplit_once('.')?;
            return WKT::from_declaration(name, owner);
        }
        // Mounted signatures can precede layout collection. The selected
        // source header already establishes both the record kind and its owner.
        self.source_generic_rosters.get(&id)?.record_carrier
    }

    pub(in crate::codegen) fn projection_operand_declaration(&self, base: &Expr) -> Option<crate::types::TypeRef> {
        let declared = self
            .declared_expression_result(base, None, 0, 0)
            .or_else(|| self.source_call_declaration(base, None, 0));
        if let Some(declared) = declared {
            return self.expand_declared_alias(declared);
        }
        // Parameters carry explicit source declarations. Their legacy display
        // hint can erase wrappers and is never a replacement for a missing one.
        // Refined locals also retain storage-only scalar carriers without
        // exposing a plain declaration_type to generic transfer checks.
        if let Some(binding) = Self::expr_ident_name(base)
            .and_then(|name| self.ctx.lookup_var(&name))
        {
            if let Some(fact) = self.ctx.registers.value_uses.active.get(&binding.reg)
                && fact.id == binding.binding_id
                && let Some(storage) = fact.refinement_storage.as_deref()
            {
                return self.expand_declared_alias(storage.clone());
            }
            if binding.kind == crate::codegen::RegisterKind::Parameter {
                return None;
            }
        }
        self.extract_expr_type_name(base)
            .and_then(|name| self.semantic_type_in_current_scope(&name))
            .and_then(|ty| self.expand_declared_alias(ty))
    }

    /// A field/index does not discard the access capability of its owner.
    /// Mutable references authorize reborrows; owned bindings need mutation
    /// permission. Layout knowledge cannot turn a shared path into a mutable one.
    pub(super) fn mutable_projection_place(&self, base: &Expr, depth: usize) -> bool {
        use crate::types::{Mutability, TypeRef};
        let mut place = base;
        let mut writes_referent = false;
        for _ in depth..64 {
            place = Self::normalized_place(place);
            let Some(mut owner) = self.projection_operand_declaration(place) else {
                return false;
            };
            while let TypeRef::Reference { inner, mutability, .. } = owner {
                if mutability != Mutability::Mutable {
                    return false;
                }
                let Some(next) = self.expand_declared_alias(*inner) else {
                    return false;
                };
                owner = next;
                writes_referent = true;
            }
            match &place.kind {
                ExprKind::Field { expr, field } => {
                    if self.projection_operand_declaration(expr)
                        .and_then(|owner| self.field_projection(owner, &field.name, true))
                        .is_none()
                    {
                        return false;
                    }
                    place = expr;
                }
                ExprKind::TupleIndex { expr, .. } => place = expr,
                ExprKind::Index { expr, index } => {
                    return self.index_projection(expr, index, true).is_some();
                }
                ExprKind::Unary { op: UnOp::Deref, expr } => {
                    match self.projection_operand_declaration(expr) {
                        Some(TypeRef::Reference { mutability: Mutability::Mutable, .. }) => {}
                        Some(TypeRef::Reference { .. }) | None => return false,
                        Some(owner) if self.declared_deref_method(&owner, true).is_some() => {}
                        _ => return false,
                    }
                    // A DerefMut impl still needs a writable receiver. Continue
                    // through every field and borrow back to the original place.
                    place = expr;
                }
                ExprKind::Path(path) => {
                    let name = match path.segments.as_slice() {
                        [verum_ast::PathSegment::Name(name)] => Some(name.name.as_str()),
                        [verum_ast::PathSegment::SelfValue] => Some("self"),
                        _ => None,
                    };
                    // The referenced storage can be changed without replacing the
                    // binding holding its owner. Every intervening borrow was checked.
                    return writes_referent || name.and_then(|name| self.ctx.lookup_var(name))
                        .is_some_and(|binding| binding.is_mutable);
                }
                ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Record { .. }
                | ExprKind::Array(_) | ExprKind::Block(_) | ExprKind::Cast { .. } => return true,
                _ => return writes_referent,
            }
        }
        false
    }

    pub(super) fn require_mutable_index_projection(
        &self,
        base: &Expr,
        index: &Expr,
    ) -> CodegenResult<()> {
        self.index_projection(base, index, true)
            .map(|_| ())
            .ok_or_else(|| {
                CodegenError::with_span(
                    CodegenErrorKind::TypeInference(
                        "cannot index through this place mutably: no declared mutable projection"
                            .into(),
                    ),
                    base.span,
                )
            })
    }

    /// Select a projection on this exact owner, retaining the method's binder
    /// roster and reference result. This lookup never searches through Deref.
    fn projection_method(
        &self,
        owner: &crate::types::TypeRef,
        method: &str,
        index: Option<&Expr>,
    ) -> Option<ProjectionMethod> {
        // The nominal declaration selects the method even when an argument
        // is an associated type that the caller will supply at runtime.
        let owner_name = owner.base_type_id().and_then(|id| self.type_by_id(id))
            .and_then(|declaration| self.type_declaration_identity(declaration))
            .map(|name| name.into_string())
            .or_else(|| self.declaration_type_name(owner, 0))?;
        let key = match index {
            Some(index) => Some(self.projection_operand_declaration(index).or_else(|| {
                Self::literal_default_type_name(index)
                    .and_then(|name| self.semantic_type_in_current_scope(&name))
            })?),
            None => None,
        };
        if let Some(key) = &key
            && let Some(indexed) = owner.base_type_id().and_then(|id| self.type_by_id(id))
        {
            let protocol_name = if method == "index_mut" {
                "core.base.protocols.IndexMut"
            } else {
                "core.base.protocols.Index"
            };
            if let Some(protocol) = self.nominal_type_id_in_scope(protocol_name, "core.base.protocols")
                && indexed.protocols.iter().any(|row| row.protocol.0 == protocol.0)
            {
                return self.protocol_index_method(indexed, owner, method, key, protocol);
            }
        }
        let name = self.registered_receiver_method(&owner_name, method)?;
        let info = self.ctx.lookup_qualified_function(&name)?;
        self.bind_projection_method(info, name, owner, key.as_ref(), None)
    }

    fn protocol_index_method(
        &self, indexed: &TypeDescriptor, owner: &TypeRef, method: &str, key: &TypeRef, protocol: TypeId,
    ) -> Option<ProjectionMethod> {
        // IndexMut inherits its Output from Index applied to the same key.
        let index_protocol = self.nominal_type_id_in_scope("core.base.protocols.Index", "core.base.protocols")?;
        let output = self.projected_protocol_member(owner, index_protocol, std::slice::from_ref(key), "Output")?;
        let mut selected: Option<ProjectionMethod> = None;
        for row in indexed.protocols.iter().filter(|row| row.protocol.0 == protocol.0) {
            let application = row.application.as_ref()?;
            let [formal_key] = application.arguments.as_slice() else { return None; };
            for raw in &row.methods {
                let id = crate::module::FunctionId(*raw);
                let Some(declaration) = self.declared_callable_descriptors.get(&id) else { continue; };
                let scope = declaration.source_definition.and_then(|source| source.implementation_scope);
                if scope != Some(application.scope)
                    || declaration.source_signature.as_ref().is_none_or(|source| source.name.as_str() != method)
                {
                    continue;
                }
                if declaration.id != id { return None; }
                let name = self.declared_callable_name(id)?.into_string();
                // Filtered imports can retain the implementation without a
                // lexical binding. Only the matched slot may supply its own
                // declaration. Never introduce it as an unqualified name.
                let retained;
                let info = match self.ctx.lookup_function_by_id(id) {
                    Some(info) => info,
                    None => {
                        if self.lookup_archive_function_name(&name) != Some(id) { return None; }
                        retained = Self::retained_implicit_method(declaration)?;
                        &retained
                    }
                };
                let Some(mut candidate) = self.bind_projection_method(
                    info, name, owner, Some(key), Some((formal_key, &output)),
                ) else { continue; };
                if selected.as_ref().is_some_and(|previous| previous.id != id) { return None; }
                candidate.index_implementation = Some(IndexImplementation {
                    source: row.source_implementation.clone()?,
                    owner: owner.clone(),
                    key: key.clone(),
                    protocol,
                    index_protocol,
                });
                selected = Some(candidate);
            }
        }
        selected
    }

    fn bind_projection_method(
        &self, info: &FunctionInfo, name: String, owner: &TypeRef, key: Option<&TypeRef>,
        application: Option<(&TypeRef, &TypeRef)>,
    ) -> Option<ProjectionMethod> {
        let TypeRef::Function {
            params,
            return_type,
            ..
        } = info.callable_signature.as_ref()?
        else {
            return None;
        };
        if params.len() != 1 + usize::from(key.is_some()) {
            return None;
        }
        let TypeRef::Reference {
            inner: formal_owner,
            ..
        } = params.first()?
        else {
            return None;
        };
        let mut bindings = crate::mono::TypeSubstitution::empty();
        if !self.bind_source_declaration(formal_owner, owner, &mut bindings) {
            return None;
        }
        if let Some(key) = key
            && (!self.bind_source_declaration(&params[1], key, &mut bindings)
                || application.is_some_and(|(formal, _)| !self.bind_source_declaration(formal, key, &mut bindings)))
        {
            return None;
        }
        if !crate::codegen::constructor_types::fully_bound(return_type, &bindings) {
            return None;
        }
        let result = bindings.apply(return_type).ok()?;
        let result = if let Some((_, output)) = application {
            let TypeRef::Reference { inner, mutability, tier } = result else { return None; };
            let is_output = matches!(inner.as_ref(),
                TypeRef::AssociatedProjection { base, qualifier: None, assoc, args }
                    if base.as_ref() == owner && assoc == "Output" && args.is_empty());
            if !is_output && self.resolve_declared_associated_types(&inner)?.ne(output) {
                return None;
            }
            TypeRef::Reference { inner: Box::new(output.clone()), mutability, tier }
        } else if key.is_some() {
            self.resolve_declared_associated_types(&result)?
        } else {
            self.body_declaration_type(&result)?
        };
        Some(ProjectionMethod {
            name,
            id: info.id,
            index_implementation: None,
            witnesses: info
                .type_param_ids
                .iter()
                .map(|id| bindings.get(*id).cloned())
                .collect::<Option<_>>()?,
            result,
        })
    }

    /// A canonical Heap borrows the value stored in its allocation. The
    /// nominal receiver and the method signature must identify the same T.
    pub(super) fn heap_borrow_projection(
        &self, owner: &crate::types::TypeRef, mutable: bool,
    ) -> Option<ProjectionMethod> {
        use crate::types::{Mutability, TypeId, TypeRef};
        let TypeRef::Instantiated { base: TypeId::HEAP, args } = owner else {
            return None;
        };
        let [target] = args.as_slice() else { return None };
        let method_name = if mutable { "as_mut" } else { "as_ref" };
        let mut method = self.projection_method(owner, method_name, None)?;
        let TypeRef::Reference { inner, mutability, .. } = &method.result else {
            return None;
        };
        if inner.as_ref() != target || mutable != (*mutability == Mutability::Mutable) {
            return None;
        }
        method.name = self.declared_callable_name(method.id)?.into_string();
        Some(method)
    }

    pub(super) fn declared_deref_method(&self, owner: &TypeRef, mutable: bool) -> Option<ProjectionMethod> {
        self.heap_borrow_projection(owner, mutable)
            .or_else(|| self.dereference_projection(owner, mutable).map(|(method, _)| method))
    }

    /// Resolve `&*owner` or `&mut *owner` to the actual implementing function
    /// and its type arguments before emitting the borrow.
    pub(super) fn explicit_deref_reborrow(
        &self, place: &Expr, mutable: bool,
    ) -> CodegenResult<Option<ProjectionMethod>> {
        let Some(owner) = self.projection_operand_declaration(place) else {
            return Ok(None);
        };
        let selected = self.declared_deref_method(&owner, mutable);
        if mutable {
            let denied = match &selected {
                Some(_) => !self.mutable_projection_place(place, 0),
                None => self.dereference_projection(&owner, false).is_some(),
            };
            if denied {
                return Err(CodegenError::with_span(CodegenErrorKind::TypeInference(
                    "mutable reborrow requires a mutable place and a declared mutable dereference".into(),
                ), place.span));
            }
        }
        Ok(selected)
    }

    /// A user projection used for mutation must return a mutable reference.
    /// The callable and its witnesses come from the same declaration as the
    /// selected target, including inherited owner parameters.
    pub(super) fn dereference_projection(
        &self,
        owner: &crate::types::TypeRef,
        mutable: bool,
    ) -> Option<(ProjectionMethod, crate::types::TypeRef)> {
        use crate::types::{Mutability, TypeRef};
        let method = self.projection_method(
            owner, if mutable { "deref_mut" } else { "deref" }, None,
        )?;
        let TypeRef::Reference { inner, mutability, .. } = &method.result else {
            return None;
        };
        use verum_common::well_known_types::WellKnownProtocol;
        if mutable && *mutability != Mutability::Mutable {
            return None;
        }
        let protocol = if mutable { WellKnownProtocol::DerefMut } else { WellKnownProtocol::Deref };
        let descriptor = owner.base_type_id().and_then(|id| self.type_by_id(id))?;
        let implements_projection = descriptor.protocols.iter().any(|row| {
            row.methods.contains(&method.id.0)
                && self.declared_protocol_role(crate::types::TypeId(row.protocol.0)) == Some(protocol)
        });
        if !implements_projection {
            return None;
        }
        // DerefMut inherits Target from Deref. Agreement includes every nested
        // argument and reference capability; equal nominal carriers alone are
        // not evidence that the method borrows the declared target.
        let expected = self.declared_protocol_member(owner, WellKnownProtocol::Deref, "Target")?;
        let expected = self.body_declaration_type(&expected)?;
        let target = (**inner).clone();
        if expected != target {
            return None;
        }
        Some((method, target))
    }

    /// A record's own field takes precedence over implicit dereference. The
    /// declaration supplies both the final field slot and every storage step.
    fn field_projection(
        &self,
        mut owner: crate::types::TypeRef,
        field: &str,
        mutable: bool,
    ) -> Option<FieldProjection> {
        use crate::types::{Mutability, TypeRef};
        let mut adjustments = Vec::new();
        let mut seen = Vec::new();
        for _ in 0..64 {
            owner = self.expand_declared_alias(owner)?;
            let mut references = 0;
            while let TypeRef::Reference { inner, mutability, .. } = owner {
                if mutable && mutability != Mutability::Mutable {
                    return None;
                }
                owner = self.expand_declared_alias(*inner)?;
                references += 1;
            }
            let id = owner.base_type_id()?;
            let descriptor = self.type_by_id(id)?;
            if let Some(ordinal) = descriptor.fields.iter().position(|member| {
                self.ctx.strings.get(member.name.0 as usize).is_some_and(|name| name == field)
            }) {
                return Some(FieldProjection {
                    owner,
                    ordinal: ordinal.try_into().ok()?,
                    adjustments,
                });
            }
            if seen.contains(&owner) {
                return None;
            }
            seen.push(owner.clone());
            if let Some(carrier) = self.declared_runtime_carrier(id).filter(|kind| kind.is_smart_pointer()) {
                if mutable && carrier != WKT::Heap {
                    return None;
                }
                if let Some(borrow) = self.heap_borrow_projection(&owner, mutable) {
                    let TypeRef::Reference { inner, .. } = &borrow.result else { return None };
                    owner = (**inner).clone();
                    adjustments.push(ReceiverAdjustment::Method(borrow));
                    continue;
                }
                let TypeRef::Instantiated { args, .. } = owner else { return None };
                let [target] = args.as_slice() else { return None };
                owner = target.clone();
                adjustments.push(ReceiverAdjustment::Native(references + 1));
            } else {
                let (method, target) = self.dereference_projection(&owner, mutable)?;
                owner = target;
                if self.declaration_type_name(&owner, 0)?.len() > 65536 {
                    return None;
                }
                adjustments.push(ReceiverAdjustment::Method(method));
            }
        }
        None
    }

    pub(in crate::codegen) fn projected_field_declaration(
        &self, owner: crate::types::TypeRef, field: &str,
    ) -> Option<crate::types::TypeRef> {
        let projection = self.field_projection(owner, field, false)?;
        self.declared_field_at(&projection.owner, projection.ordinal as usize)
    }

    pub(in crate::codegen) fn declared_field_at(
        &self, owner: &crate::types::TypeRef, ordinal: usize,
    ) -> Option<crate::types::TypeRef> {
        let descriptor = self.type_by_id(owner.base_type_id()?)?;
        let arguments = match owner {
            crate::types::TypeRef::Instantiated { args, .. } => args.as_slice(),
            _ => &[],
        };
        if descriptor.type_params.len() != arguments.len() {
            return None;
        }
        let member = descriptor.fields.get(ordinal)?.declaration_type.as_ref()?;
        let ids: verum_common::List<_> = descriptor.type_params.iter().map(|parameter| parameter.id).collect();
        if !crate::codegen::formal_parameters::resolved(member, &ids, 0) {
            return None;
        }
        crate::mono::TypeSubstitution::new(&descriptor.type_params, arguments).apply(member).ok()
    }

    /// Positional products have either a tuple signature or fields from the
    /// selected nominal declaration. A named record's layout is insufficient.
    pub(in crate::codegen) fn positional_arity(&self, owner: &TypeRef) -> Option<usize> {
        if let TypeRef::Tuple(fields) = owner { return Some(fields.len()); }
        let descriptor = self.type_by_id(owner.base_type_id()?)?;
        let positional = descriptor.is_transparent_wrapper || descriptor.source_declaration.as_ref()
            .is_some_and(|decl| matches!(decl.body,
                verum_ast::TypeDeclBody::Tuple(_) | verum_ast::TypeDeclBody::SigmaTuple(_)));
        positional.then_some(descriptor.fields.len())
    }

    pub(in crate::codegen) fn positional_field(&self, owner: &TypeRef, ordinal: usize) -> Option<TypeRef> {
        match owner {
            TypeRef::Tuple(fields) => fields.get(ordinal).cloned(),
            _ if ordinal < self.positional_arity(owner)? => self.declared_field_at(owner, ordinal),
            _ => None,
        }
    }

    pub(super) fn compile_field_storage(
        &mut self, base: &Expr, field: &str, mutable: bool,
    ) -> CodegenResult<(Reg, crate::types::TypeRef, u32)> {
        let refusal = || CodegenError::with_span(CodegenErrorKind::TypeInference(format!(
            "cannot access field `{field}`: no declared {} projection",
            if mutable { "mutable" } else { "read" },
        )), base.span);
        if mutable && !self.mutable_projection_place(base, 0) { return Err(refusal()); }
        let owner = self.projection_operand_declaration(base).ok_or_else(refusal)?;
        let projection = self.field_projection(owner, field, mutable).ok_or_else(refusal)?;
        let value = self.compile_projection_base(base, mutable, projection.adjustments.is_empty())?;
        let value = self.emit_receiver_adjustments(value, projection.adjustments, true);
        Ok((value, projection.owner, projection.ordinal))
    }

    fn compile_projection_base(
        &mut self, mut base: &Expr, mutable: bool, keep_final_reference: bool,
    ) -> CodegenResult<Reg> {
        // An explicit dereference in a place selects storage, just like an
        // implicit adjustment. Compiling it as a value would call shared Deref
        // even on a write. Resolve the chain before evaluating the receiver.
        let mut steps = Vec::new();
        for _ in 0..64 {
            let ExprKind::Unary { op: UnOp::Deref, expr } = &Self::normalized_place(base).kind else { break };
            let Some(owner) = self.projection_operand_declaration(expr) else { break };
            let Some(method) = self.declared_deref_method(&owner, mutable) else { break };
            steps.push(ReceiverAdjustment::Method(method));
            base = expr;
        }
        let value = self.compile_projection_origin(base, mutable)?;
        steps.reverse();
        Ok(self.emit_receiver_adjustments(value, steps, keep_final_reference))
    }

    fn compile_projection_origin(&mut self, base: &Expr, mutable: bool) -> CodegenResult<Reg> {
        if let Some((pointer, _)) = self.record_pointer_base(base) {
            return self.compile_expr(pointer)?.or_internal("record pointer has no value");
        }
        if mutable && let ExprKind::Field { expr, field } = &Self::normalized_place(base).kind {
            // Reborrowing a reference field reads that field's slot. Replacing
            // an owned field still needs writable storage all the way to its owner.
            let writes_field = !matches!(self.projection_operand_declaration(base),
                Some(crate::types::TypeRef::Reference { .. }));
            let (owner, declaration, ordinal) =
                self.compile_field_storage(expr, &field.name, writes_field)?;
            let value = self.ctx.alloc_temp();
            let instruction = match self.foreign_scalar_field(
                expr, owner, declaration.base_type_id(), &field.name, ordinal,
            )? {
                Some(field) => field.load(value, owner),
                None => Instruction::GetF { dst: value, obj: owner, field_idx: ordinal },
            };
            self.ctx.emit(instruction);
            self.ctx.free_temp(owner);
            Ok(value)
        } else {
            self.compile_expr(base)?.or_internal("projection base has no value")
        }
    }

    /// Resolve the complete receiver before emitting any adjustment. Element
    /// identity and physical projection must come from this same finite plan.
    fn index_projection(
        &self,
        base: &Expr,
        index: &Expr,
        mutable: bool,
    ) -> Option<IndexProjection> {
        use crate::types::{Mutability, TypeId, TypeRef};
        if mutable && !self.mutable_projection_place(base, 0) {
            return None;
        }
        let mut owner = self.projection_operand_declaration(base)?;
        let mut adjustments = Vec::new();
        let mut seen = Vec::new();
        for _ in 0..64 {
            owner = self.expand_declared_alias(owner)?;
            let mut references = 0;
            while let TypeRef::Reference {
                inner, mutability, ..
            } = owner
            {
                if mutable && mutability != Mutability::Mutable {
                    return None;
                }
                owner = self.expand_declared_alias(*inner)?;
                references += 1;
            }
            if seen.contains(&owner) {
                return None;
            }
            seen.push(owner.clone());
            let nominal = owner
                .base_type_id()
                .and_then(|id| self.declared_runtime_carrier(id));
            let args = match &owner {
                TypeRef::Instantiated { args, .. } => args.as_slice(),
                _ => &[],
            };
            let range = matches!(index.kind, ExprKind::Range { .. });
            let native = match &owner {
                TypeRef::Array { element, .. } | TypeRef::Slice(element) => {
                    Some(Some((**element).clone()))
                }
                TypeRef::Instantiated { base, args } if *base == TypeId::ARRAY => {
                    Some(args.first().cloned())
                }
                TypeRef::Concrete(TypeId::ARRAY) => Some(None),
                TypeRef::Concrete(TypeId::BYTE_LIST) => Some(Some(TypeRef::Concrete(TypeId::U8))),
                _ => match nominal {
                    Some(WKT::List) => Some(args.first().cloned()),
                    Some(WKT::Text) if !range => Some(Some(TypeRef::Concrete(TypeId::CHAR))),
                    _ => None,
                },
            };
            if let Some(element) = native {
                return Some(IndexProjection {
                    adjustments,
                    element,
                    method: None,
                });
            }
            // A Map key is never a physical slot. A missing Index application
            // (in particular IndexMut) cannot be supplied by an unrelated
            // method of the same name or by dereferencing the backing store.
            let method = self.projection_method(
                &owner,
                if mutable { "index_mut" } else { "index" },
                Some(index),
            );
            if nominal == Some(WKT::Map) && method.as_ref()?.index_implementation.is_none() {
                return None;
            }
            if let Some(method) = method && let TypeRef::Reference {
                inner, mutability, ..
            } = &method.result
                && (!mutable || *mutability == Mutability::Mutable)
            {
                return Some(IndexProjection {
                    adjustments,
                    element: Some((**inner).clone()),
                    method: Some(method),
                });
            }
            if nominal.is_some_and(|kind| kind.is_smart_pointer())
                && (!mutable || nominal == Some(WKT::Heap))
            {
                if let Some(borrow) = self.heap_borrow_projection(&owner, mutable) {
                    let TypeRef::Reference { inner, .. } = &borrow.result else { return None };
                    owner = (**inner).clone();
                    adjustments.push(ReceiverAdjustment::Method(borrow));
                    continue;
                }
                let [target] = args else {
                    return None;
                };
                let target = target.clone();
                adjustments.push(ReceiverAdjustment::Native(references + 1));
                owner = target;
                continue;
            }
            let (method, target) = self.dereference_projection(&owner, mutable)?;
            owner = target;
            // Expanding declarations must not allocate an exponential type tree.
            if self.declaration_type_name(&owner, 0)?.len() > 65536 {
                return None;
            }
            adjustments.push(ReceiverAdjustment::Method(method));
        }
        None
    }

    pub(in crate::codegen) fn indexed_element_declaration(
        &self,
        base: &Expr,
        index: &Expr,
    ) -> Option<crate::types::TypeRef> {
        use crate::types::{CbgrTier, Mutability, TypeRef};
        let projection = self.index_projection(base, index, false)?;
        let element = projection.element?;
        if projection.method.is_none() && matches!(index.kind, ExprKind::Range { .. }) {
            Some(TypeRef::Reference {
                inner: Box::new(TypeRef::Slice(Box::new(element))),
                mutability: Mutability::Immutable,
                tier: CbgrTier::Tier0,
            })
        } else {
            Some(element)
        }
    }

    pub(in crate::codegen) fn indexed_borrow_declaration(
        &self,
        base: &Expr,
        index: &Expr,
        mutable: bool,
    ) -> Option<crate::types::TypeRef> {
        use crate::types::{CbgrTier, Mutability, TypeRef};
        let projection = self.index_projection(base, index, mutable)?;
        let element = projection.element?;
        let inner = if projection.method.is_none() && matches!(index.kind, ExprKind::Range { .. }) {
            TypeRef::Slice(Box::new(element))
        } else {
            element
        };
        Some(TypeRef::Reference {
            inner: Box::new(inner),
            mutability: if mutable {
                Mutability::Mutable
            } else {
                Mutability::Immutable
            },
            tier: CbgrTier::Tier0,
        })
    }

    pub(super) fn emit_projection_method(
        &mut self,
        receiver: Reg,
        method: ProjectionMethod,
        index: Option<Reg>,
    ) -> Reg {
        let result = self.ctx.alloc_temp();
        let method_id = self.intern_string(&method.name);
        if !method.witnesses.is_empty() {
            self.ctx.emit(Instruction::SetCallWitness {
                type_args: method.witnesses,
            });
        }
        // bind_projection_method requires a reference to the selected owner.
        self.ctx.emit_borrowed_projection(Instruction::CallM {
            dst: result,
            receiver,
            method_id,
            args: RegRange::new(index.unwrap_or(receiver), u8::from(index.is_some())),
        });
        result
    }

    pub(super) fn compile_index_receiver(
        &mut self,
        base: &Expr,
        index: &Expr,
        mutable: bool,
    ) -> CodegenResult<(Reg, Option<ProjectionMethod>)> {
        let projection = self.index_projection(base, index, mutable).ok_or_else(|| {
            let owner = self
                .projection_operand_declaration(base)
                .and_then(|owner| self.declaration_type_name(&owner, 0))
                .unwrap_or_else(|| "receiver with unavailable declaration".into());
            CodegenError::with_span(CodegenErrorKind::TypeInference(format!(
                "cannot index {owner}: no declared {} projection",
                if mutable { "mutable" } else { "read" },
            )), base.span)
        })?;
        if let Some(method) = &projection.method
            && let Some(implementation) = &method.index_implementation
        {
            let arguments = std::slice::from_ref(&implementation.key);
            let mut remaining = crate::types::MAX_TYPE_REF_NODES;
            let output = self.proven_protocol_member(
                &implementation.owner, implementation.index_protocol, arguments, "Output", 0, &mut remaining,
            );
            let writable = implementation.protocol != implementation.index_protocol;
            if output.is_none() || output != projection.element || (writable && self.proven_member_bounds(
                &implementation.source, &implementation.owner, implementation.protocol, arguments,
            )?.is_none()) {
                return Err(CodegenError::with_span(CodegenErrorKind::TypeInference(
                    "cannot index this receiver: the selected protocol application is not proven".into(),
                ), base.span));
            }
        }
        let value = self.compile_projection_base(base, mutable, false)?;
        Ok((self.emit_receiver_adjustments(value, projection.adjustments, false), projection.method))
    }

    fn emit_receiver_adjustments(
        &mut self, mut value: Reg, adjustments: Vec<ReceiverAdjustment>, keep_final_reference: bool,
    ) -> Reg {
        let count = adjustments.len();
        for (index, adjustment) in adjustments.into_iter().enumerate() {
            match adjustment {
                ReceiverAdjustment::Native(count) => {
                    for _ in 0..count {
                        let next = self.ctx.alloc_temp();
                        self.ctx.emit(Instruction::Deref {
                            dst: next,
                            ref_reg: value,
                        });
                        self.ctx.free_temp(value);
                        value = next;
                    }
                }
                ReceiverAdjustment::Method(method) => {
                    let reference = self.emit_projection_method(value, method, None);
                    self.ctx.free_temp(value);
                    if keep_final_reference && index + 1 == count {
                        value = reference;
                    } else {
                        value = self.ctx.alloc_temp();
                        self.ctx.emit(Instruction::Deref { dst: value, ref_reg: reference });
                        self.ctx.free_temp(reference);
                    }
                }
            }
        }
        value
    }
}
