//! Method declarations selected through protocol objects and constrained type parameters.
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::types::{TypeId, TypeRef};
use verum_ast::{Expr, ExprKind};
use verum_common::{List, Map, Maybe};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct BoundProtocol {
    pub(super) application: TypeRef,
    pub(super) associated: std::collections::BTreeMap<String, TypeRef>,
}

impl From<TypeRef> for BoundProtocol {
    fn from(application: TypeRef) -> Self {
        Self { application, associated: Default::default() }
    }
}

impl BoundProtocol {
    /// The component types still live under the object's hidden Self binder.
    pub(super) fn dynamic_rows(object: &crate::types::DynamicProtocolType) -> List<Self> {
        object.bounds.iter().map(|bound| {
            let owner = TypeId(bound.protocol.0);
            let application = if bound.args.is_empty() { TypeRef::Concrete(owner) }
                else { TypeRef::instantiated(owner, bound.args.iter().cloned()) };
            let associated = object.bindings.iter().filter(|binding| &binding.owner == bound)
                .map(|binding| (binding.member.to_string(), binding.value.clone())).collect();
            Self { application, associated }
        }).collect()
    }
}

#[derive(Clone, Copy)]
enum Receiver<'a> {
    Value,
    Instance(&'a TypeRef, MethodCall<'a>),
    Static(&'a TypeRef, Option<MethodCall<'a>>),
    Operator { value: &'a TypeRef, owner: crate::types::TypeId },
}

#[derive(Clone, Copy)]
pub(super) struct MethodCall<'a> {
    pub(super) operands: &'a [Expr],
    pub(super) explicit: &'a [verum_ast::ty::GenericArg],
    pub(super) depth: usize,
}

pub(super) struct ProtocolMethod {
    /// Applied nominal subject selected under the callable's equalities.
    /// Erased objects retain their separate runtime dispatch convention.
    pub applied_receiver: Maybe<TypeRef>,
    pub owner: crate::types::TypeId,
    pub application: TypeRef,
    pub slot: u32,
    pub receiver: verum_ast::method_dispatch::ReceiverKind,
    pub output: TypeRef,
    pub inputs: Vec<TypeRef>,
    pub method_arguments: Vec<TypeRef>,
    pub is_async: bool,
}

impl VbcCodegen {
    /// In a protocol default, a bare `Self` in expression position denotes the
    /// implementing type. The lexical protocol selects the associated function.
    pub(super) fn default_static_member(
        &self,
        receiver: &Expr,
        method: &str,
        arity: usize,
    ) -> CodegenResult<Maybe<ProtocolMethod>> {
        if !matches!(&receiver.kind, ExprKind::Path(path)
            if path.as_ident().is_some_and(|name| name.as_str() == "Self"))
        {
            return Ok(None);
        }
        let Some(scope) = &self.current_deferred_impl else {
            return Ok(None);
        };
        let Some(application) = &scope.protocol else {
            return Ok(None);
        };
        if application.protocol.and_then(|id| self.type_by_id(id)).is_none() {
            return Ok(None);
        }
        let declared = self.declared_protocol_application(application).ok_or_else(||
            CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(format!(
                "incomplete protocol application for Self.{method}"
            )), receiver.span))?;
        self.protocol_method(
            List::from_iter([declared.into()]),
            method,
            arity,
            Receiver::Static(&scope.receiver.ty, None),
        )
        .transpose()
    }

    /// A named protocol receiver supplies its own application, including type
    /// arguments. Its concrete implementing type is hidden at the call site.
    pub(super) fn nominal_protocol_method(
        &self, application: TypeRef, method: &str, arity: usize,
    ) -> CodegenResult<Maybe<ProtocolMethod>> {
        self.protocol_method(List::from_single(application.into()), method, arity, Receiver::Value)
            .transpose()
    }

    /// Resolve an object's complete protocol applications without reparsing
    /// display names or assuming that a particular wrapper owns the object.
    pub(super) fn declared_dynamic_method(
        &self, object: &crate::types::DynamicProtocolType, method: &str, arity: usize,
    ) -> CodegenResult<Maybe<ProtocolMethod>> {
        let protocols = self.open_dynamic_protocols(object, None)?;
        self.protocol_method(protocols, method, arity, Receiver::Value).transpose()
    }

    /// Open the existential telescope for dispatch or for introduction of a
    /// concrete implementation. Only introduction supplies its hidden Self.
    pub(super) fn open_dynamic_protocols(
        &self, object: &crate::types::DynamicProtocolType, subject: Option<&TypeRef>,
    ) -> CodegenResult<List<BoundProtocol>> {
        use crate::types::TypeParamId;
        let invalid = |message: &str| CodegenError::new(
            CodegenErrorKind::InvalidSourceSignature(message.into()));
        let mut outer_ids = List::new();
        let mut opening = crate::mono::TypeSubstitution::empty();
        for &id in self.ctx.current_generic_param_ids.values() {
            let shifted = id.checked_add(1).ok_or_else(|| invalid(
                "dynamic method argument exceeds the binder index space"))?;
            outer_ids.push(TypeParamId(shifted));
            opening.bind(TypeParamId(shifted), TypeRef::Generic(TypeParamId(id)));
        }
        if let Some(subject) = subject {
            outer_ids.push(TypeParamId(0));
            opening.bind(TypeParamId(0), subject.clone());
        }
        let open = |ty: &TypeRef| -> CodegenResult<TypeRef> {
            if !super::formal_parameters::resolved(ty, &outer_ids, 0) {
                return Err(invalid(
                    "dynamic method exposes an unresolved existential subject"));
            }
            opening.apply(ty).map_err(|error| invalid(&error.to_string()))
        };
        BoundProtocol::dynamic_rows(object).into_iter().map(|mut bound| {
            bound.application = open(&bound.application)?;
            for target in bound.associated.values_mut() { *target = open(target)?; }
            Ok(bound)
        }).collect()
    }

    /// Retain positive, nominal constraints on their complete declared subjects.
    /// A projection or a conditional nominal Self has the same authority as a
    /// bare type parameter; sharing a member name does not establish a bound.
    pub(super) fn collect_receiver_protocols(
        &self,
        generics: &[verum_ast::ty::GenericParam],
        where_clause: Option<&verum_ast::ty::WhereClause>,
        scope: &std::collections::HashMap<String, u16>,
        declared_ids: &[crate::types::TypeParamId],
        declaration: &super::formal_parameters::DeclarationTypeScope<'_>,
        output: &mut Map<TypeRef, List<BoundProtocol>>,
        declaring_default: Option<&super::FunctionInfo>,
    ) {
        self.visit_declared_protocol_bounds(generics, where_clause, scope, declared_ids, declaration,
            |subject| self.protocol_bound_subject(subject), |subject, mut bound| {
            // A materialized default's obligation still belongs to the declaring
            // protocol even when its concrete receiver has another member of the same name.
            if let Some(method) = declaring_default
                && let Some(application) = self.callable_declaration_type(method, &bound.application)
            {
                bound.application = application;
            }
            for target in bound.associated.values_mut() {
                let Some(known) = self.protocol_bound_subject(target) else { return; };
                *target = known;
            }
            output.entry(subject.clone()).or_default().push(bound);
        });
    }

    pub(super) fn visit_declared_protocol_bounds(
        &self, generics: &[verum_ast::ty::GenericParam], where_clause: Option<&verum_ast::ty::WhereClause>,
        scope: &std::collections::HashMap<String, u16>, declared_ids: &[crate::types::TypeParamId],
        declaration: &super::formal_parameters::DeclarationTypeScope<'_>,
        subject_in_scope: impl Fn(&TypeRef) -> Option<TypeRef>,
        mut visit: impl FnMut(&TypeRef, BoundProtocol),
    ) {
        use verum_ast::ty::{
            GenericParamKind, TypeBound, TypeBoundKind, TypeKind, WherePredicateKind,
        };
        let mut collect = |subject: TypeRef, bounds: &[TypeBound]| {
            let Some(subject) = subject_in_scope(&subject) else { return; };
            for bound in bounds {
                let path;
                let ty = match &bound.kind {
                    TypeBoundKind::Protocol(p) => {
                        path = verum_ast::Type::new(TypeKind::Path(p.clone()), bound.span);
                        &path
                    }
                    TypeBoundKind::GenericProtocol(ty) => ty,
                    _ => continue,
                };
                if let Some(bound) = self.declaration_protocol_bound(ty, &subject, scope, declared_ids, declaration) {
                    visit(&subject, bound);
                }
            }
        };
        for param in generics {
            if let GenericParamKind::Type { name, bounds, .. } = &param.kind
                && let Some(&id) = scope.get(name.as_str()) {
                collect(TypeRef::Generic(crate::types::TypeParamId(id)), bounds);
            }
        }
        for predicate in where_clause
            .into_iter()
            .flat_map(|clause| &clause.predicates)
        {
            if let WherePredicateKind::Type { ty, bounds } = &predicate.kind
                && let Some(subject) = self.semantic_formal_type_in_declaration(ty, scope, declared_ids, &Default::default(), declaration)
            {
                collect(subject, bounds);
            }
        }
    }

    /// Elaborate a bound in its declaring telescope. Its associated bindings
    /// are still callee terms here; caller premises must not rewrite them.
    fn declaration_protocol_bound(
        &self, ty: &verum_ast::Type, subject: &TypeRef,
        scope: &std::collections::HashMap<String, u16>,
        ids: &[crate::types::TypeParamId],
        declaration: &super::formal_parameters::DeclarationTypeScope<'_>,
    ) -> Maybe<BoundProtocol> {
        use verum_ast::{GenericArg, TypeKind};
        let semantic = |ty: &verum_ast::Type| self.semantic_formal_type_in_declaration(
            ty, scope, ids, &Default::default(), declaration);
        let (head, args) = match &ty.kind {
            TypeKind::Generic { base, args } => (base.as_ref(), args.as_slice()),
            _ => (ty, &[][..]),
        };
        let protocol = semantic(head)?.base_type_id()?;
        let descriptor = self.type_by_id(protocol)?;
        if descriptor.kind != crate::types::TypeKind::Protocol { return None; }
        if !args.iter().any(|arg| matches!(arg, GenericArg::Binding(_)))
            && let Some(application) = semantic(ty)
        {
            let arity = match &application { TypeRef::Instantiated { args, .. } => args.len(), _ => 0 };
            if arity == descriptor.type_params.len() { return Some(application.into()); }
        }
        let mut positional = Vec::new();
        let mut associated = std::collections::BTreeMap::new();
        for arg in args {
            match arg {
                GenericArg::Binding(equation) => {
                    if associated.insert(equation.name.name.to_string(), semantic(&equation.ty)?).is_some() {
                        return None;
                    }
                }
                _ => positional.push(semantic(&arg.type_for_declared_slot()?)?),
            }
        }
        let args = self.complete_nominal_arguments(protocol, positional, ty.span, &[], Some(subject)).ok()?;
        let application = if args.is_empty() { TypeRef::Concrete(protocol) }
            else { TypeRef::Instantiated { base: protocol, args } };
        Some(BoundProtocol { application, associated })
    }

    /// Implementation and callable equations use separate lexical scopes.
    /// Either can supply an argument absent from the operands of the call.
    pub(super) fn complete_declared_associated_arguments(
        &self, function: &super::FunctionInfo, descriptor: &crate::module::FunctionDescriptor,
        bindings: &mut crate::mono::TypeSubstitution,
    ) -> Maybe<()> {
        use super::formal_parameters::DeclarationTypeScope;
        let Some(roster) = self.callable_generic_roster(function) else { return Some(()); };
        let scope = self.callable_owner_generic_scope(function, descriptor)?;
        let retained: List<_> = roster.iter().filter(|parameter|
            parameter.witness_slot.is_some_and(|id| scope.get(&parameter.name) == Some(&id.0))).collect();
        let owner = match descriptor.origin_module {
            Some(id) => self.ctx.strings.get(id.0 as usize)?.as_str(),
            None => self.config.module_name.as_str(),
        };
        let receiver = descriptor.source_receiver.as_ref().map(|ty|
            super::ImplReceiverWitness { ty: ty.clone(), semantic: true });
        let empty = super::source_substitution::SourceTypeSubstitution::default();
        let declaration = DeclarationTypeScope { owner, substitution: &empty, receiver: receiver.as_ref() };
        self.bind_associated_equations(retained, None, &scope, &declaration, bindings)?;
        // A protocol default also needs the selected row's protocol arguments.
        // Its method equations are opened in bind_overloaded_method_equations.
        if descriptor.source_signature.is_some() && !self.default_method_protocols.contains_key(&function.id) {
            self.bind_signature_equations(function, descriptor, &declaration, bindings)?;
        }
        Some(())
    }

    fn bind_associated_equations<'a>(
        &self, parameters: impl IntoIterator<Item = &'a super::impl_generic_rosters::DeclaredGenericParameter>,
        where_clause: Option<&'a verum_ast::ty::WhereClause>,
        scope: &std::collections::HashMap<String, u16>, declaration: &super::formal_parameters::DeclarationTypeScope<'_>,
        bindings: &mut crate::mono::TypeSubstitution,
    ) -> Maybe<()> {
        use super::constructor_types::fully_bound;
        use verum_ast::ty::{GenericParamKind, TypeBoundKind, WherePredicateKind};
        let equation = |bound: &'a verum_ast::ty::TypeBound| match &bound.kind {
            TypeBoundKind::GenericProtocol(ty) if matches!(&ty.kind, verum_ast::TypeKind::Generic { args, .. }
                if args.iter().any(|arg| matches!(arg, verum_ast::GenericArg::Binding(_)))) => Some(ty),
            _ => None,
        };
        let ids: List<_> = scope.values().copied().map(crate::types::TypeParamId).collect();
        let mut premises = List::new();
        for parameter in parameters {
            let Some(source) = parameter.source.as_deref() else { continue; };
            let GenericParamKind::Type { bounds, .. } = &source.kind else { continue; };
            let Some(id) = parameter.witness_slot else { continue; };
            premises.extend(bounds.iter().filter_map(equation).map(|bound| (TypeRef::Generic(id), bound)));
        }
        for predicate in where_clause.into_iter().flat_map(|clause| &clause.predicates) {
            if let WherePredicateKind::Type { ty, bounds } = &predicate.kind {
                for bound in bounds.iter().filter_map(equation) {
                    let subject = self.semantic_formal_type_in_declaration(ty, scope, &ids, &Default::default(), declaration)?;
                    premises.push((subject, bound));
                }
            }
        }
        for (formal_subject, ty) in premises {
            if fully_bound(&formal_subject, bindings) {
                let subject = bindings.apply(&formal_subject).ok()?;
                let required = self.declaration_protocol_bound(
                    ty, &formal_subject, scope, &ids, declaration)?;
                if !fully_bound(&required.application, bindings) { continue; }
                let application = bindings.apply(&required.application).ok()?;
                for (member, formal) in required.associated {
                    let actual = self.declared_bound_associated_target(&subject, &application, &member)?;
                    if !self.bind_source_declaration(&formal, &actual, bindings) { return None; }
                }
            }
        }
        Some(())
    }

    /// Bounds written on a method use its own telescope. They can distinguish
    /// otherwise identical operands, such as Iterator<Item = Char> and Iterator<Item = Text>.
    pub(super) fn bind_overloaded_method_equations(
        &self, function: &super::FunctionInfo, row: &crate::types::ProtocolImpl,
        bindings: &mut crate::mono::TypeSubstitution,
    ) -> Maybe<()> {
        let descriptor = self.declared_callable_descriptors.get(&function.id)?;
        let source = descriptor.source_signature.as_ref()?;
        if source.generics.is_empty() && source.generic_where_clause.is_none() { return Some(()); }
        let mut substitution = super::source_substitution::SourceTypeSubstitution::default();
        let owner = if let Some(protocol) = self.default_method_protocols.get(&function.id).and_then(|application| application.protocol) {
            let declaration = self.type_by_id(protocol)?;
            let arguments = &row.application.as_ref()?.arguments;
            if protocol != TypeId(row.protocol.0) || declaration.type_params.len() != arguments.len() { return None; }
            for (parameter, ty) in declaration.type_params.iter().zip(arguments) {
                substitution.insert(self.ctx.strings.get(parameter.name.0 as usize)?.clone(),
                    super::ImplReceiverWitness { ty: ty.clone(), semantic: true });
            }
            substitution = substitution.for_function(source);
            self.ctx.strings.get(declaration.origin_module?.0 as usize)?.as_str()
        } else {
            row.source_implementation.as_ref()?.origin_module()
        };
        let receiver = descriptor.source_receiver.as_ref().map(|ty| super::ImplReceiverWitness { ty: ty.clone(), semantic: true });
        let declaration = super::formal_parameters::DeclarationTypeScope { owner, substitution: &substitution, receiver: receiver.as_ref() };
        self.bind_signature_equations(function, descriptor, &declaration, bindings)
    }

    fn bind_signature_equations(
        &self, function: &super::FunctionInfo, descriptor: &crate::module::FunctionDescriptor,
        declaration: &super::formal_parameters::DeclarationTypeScope<'_>,
        bindings: &mut crate::mono::TypeSubstitution,
    ) -> Maybe<()> {
        let source = descriptor.source_signature.as_ref()?;
        if source.generics.is_empty() && source.generic_where_clause.is_none() { return Some(()); }
        let locals = Self::descriptor_generic_roster(descriptor, |id| self.ctx.strings.get(id.0 as usize).map(String::as_str))?;
        let mut scope = self.callable_owner_generic_scope(function, descriptor)?;
        for parameter in &locals {
            if let Some(slot) = parameter.witness_slot { scope.insert(parameter.name.clone(), slot.0); }
        }
        self.bind_associated_equations(&locals, source.generic_where_clause.as_ref(), &scope, declaration, bindings)
    }

    pub(super) fn forward_protocol_method_output(
        &self, function: &super::FunctionInfo, row: &crate::types::ProtocolImpl,
        arguments: &[TypeRef], receiver: &TypeRef, call: MethodCall<'_>,
    ) -> Maybe<TypeRef> {
        let declaration = self.declared_callable_descriptors.get(&function.id)?.source_signature.as_ref()?;
        if declaration.return_type.is_some() || !function.has_source_body || declaration.is_generator
            || !declaration.contexts.is_empty() || declaration.throws_clause.is_some() { return None; }
        let protocol = TypeId(row.protocol.0);
        let application = TypeRef::instantiated(protocol, arguments.to_vec());
        let member = self.protocol_method(List::from_single(application.into()), declaration.name.as_str(),
            call.operands.len(), Receiver::Instance(receiver, call))?.ok()?;
        (member.owner == protocol && row.methods.get(member.slot as usize) == Some(&function.id.0)).then_some(member.output)
    }

    pub(super) fn bound_member_owner(
        &self, bounds: List<BoundProtocol>, subject: &TypeRef, member: &str,
    ) -> Maybe<TypeRef> {
        let hierarchy = self.protocol_hierarchy(bounds, Some(subject))?;
        let mut member_owner = None;
        for bound in &hierarchy {
            let owner = self.type_by_id(bound.application.base_type_id()?)?;
            if crate::associated_types::declared_members(owner)?.any(|entry| entry == (member, 0)) {
                if member_owner.as_ref().is_some_and(|prior| prior != &bound.application) { return None; }
                member_owner = Some(bound.application.clone());
            }
        }
        member_owner
    }

    /// Infer an unqualified nominal member's owner only when its declaration
    /// is unique and its application requires no missing protocol arguments.
    fn nominal_member_owner(&self, subject: &TypeRef, member: &str) -> Maybe<crate::types::ProtocolApplication> {
        let mut selected = None;
        for row in &self.type_by_id(subject.base_type_id()?)?.protocols {
            let owner = self.type_by_id(TypeId(row.protocol.0))?;
            let Some((_, arity)) = crate::associated_types::declared_members(owner)?.find(|(name, _)| *name == member)
                else { continue; };
            if arity != 0 || !owner.type_params.is_empty() || selected.is_some_and(|prior| prior != row.protocol) {
                return None;
            }
            selected = Some(row.protocol);
        }
        selected.map(|protocol| crate::types::ProtocolApplication { protocol, args: Vec::new() })
    }

    /// Discharge concrete projections before serializing a frame operation.
    /// Open projections keep their exact declaring application for substitution.
    pub(super) fn runtime_member_witness(&mut self, ty: TypeRef) -> TypeRef {
        fn qualify(
            cg: &mut VbcCodegen, ty: &TypeRef, depth: usize, remaining: &mut usize,
        ) -> CodegenResult<TypeRef> {
            if depth >= crate::types::MAX_TYPE_REF_DEPTH || *remaining == 0 {
                return Err(CodegenError::internal("runtime member witness exceeds its type budget"));
            }
            *remaining -= 1;
            let mut ty = super::type_equalities::map_children(ty, 0, &mut |part, binders| {
                if binders == 0 { qualify(cg, part, depth + 1, remaining) } else { Ok(part.clone()) }
            })?;
            if let TypeRef::AssociatedProjection { base, qualifier, assoc, args } = &mut ty && args.is_empty() {
                if qualifier.is_none() {
                    *qualifier = match cg.current_protocol_bounds.get(base.as_ref()) {
                        Some(bounds) => cg.bound_member_owner(bounds.clone(), base, assoc).and_then(|application| {
                            let (owner, args) = match application {
                                TypeRef::Concrete(owner) => (owner, Vec::new()),
                                TypeRef::Instantiated { base, args } => (base, args),
                                _ => return None,
                            };
                            Some(crate::types::ProtocolApplication { protocol: crate::types::ProtocolId(owner.0), args })
                        }),
                        None => cg.nominal_member_owner(base, assoc),
                    };
                }
                if let Some(application) = qualifier && crate::mono::is_concrete_type(base)
                    && let Some(value) = cg.proven_protocol_member(base, TypeId(application.protocol.0),
                        &application.args, assoc, depth + 1, remaining)
                { return Ok(value); }
            }
            Ok(ty)
        }
        if matches!(ty, TypeRef::Generic(_) | TypeRef::Concrete(_)) || crate::mono::is_concrete_type(&ty) {
            return ty;
        }
        let mut remaining = crate::types::MAX_TYPE_REF_NODES;
        qualify(self, &ty, 0, &mut remaining).unwrap_or(ty)
    }

    /// Select a member through a language protocol in the subject's own bounds.
    /// Without a concrete equality, retain the projection with its declaring application.
    pub(super) fn bounded_protocol_member(
        &self, subject: &TypeRef,
        role: verum_common::well_known_types::WellKnownProtocol, member: &str,
    ) -> Maybe<(TypeId, TypeRef)> {
        use crate::types::{ProtocolApplication, ProtocolId};
        let subject = self.body_declaration_type(subject)?;
        let bounds = self.current_protocol_bounds.get(&subject)?;
        let hierarchy = self.protocol_hierarchy(bounds.clone(), Some(&subject))?;
        let mut application = None;
        let mut target = None;
        for bound in &hierarchy {
            let id = bound.application.base_type_id()?;
            if self.declared_protocol_role(id) != Some(role) { continue; }
            if application.is_some_and(|prior| prior != &bound.application) { return None; }
            application = Some(&bound.application);
            if let Some(value) = bound.associated.get(member) {
                let value = self.body_declaration_type(value)?;
                if target.as_ref().is_some_and(|prior| prior != &value) { return None; }
                target = Some(value);
            }
        }
        let application = application?;
        let id = application.base_type_id()?;
        let declared = self.type_by_id(id)?;
        if !crate::associated_types::declared_members(declared)?.any(|entry| entry == (member, 0)) { return None; }
        let item = target.unwrap_or_else(|| TypeRef::AssociatedProjection {
            base: Box::new(subject), qualifier: Some(ProtocolApplication {
                protocol: ProtocolId(id.0), args: match application {
                    TypeRef::Instantiated { args, .. } => args.clone(), _ => Default::default(),
                },
            }), assoc: member.to_owned(), args: Default::default(),
        });
        Some((id, item))
    }

    /// A same-named member of another protocol is not an equality witness.
    /// Keep both the entire application and the caller's actual subject.
    pub(super) fn declared_bound_associated_target(
        &self, subject: &TypeRef, application: &TypeRef, member: &str,
    ) -> Maybe<TypeRef> {
        let subject = self.body_declaration_type(subject)?;
        let application = self.body_declaration_type(application)?;
        let (owner, args) = match &application {
            TypeRef::Concrete(id) => (*id, &[][..]),
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            _ => return None,
        };
        let member_owner = self.bound_member_owner(List::from_iter([application.clone().into()]), &subject, member)?;
        let mut selected = None;
        let mut proved_in_bounds = false;
        if let Some(bounds) = self.receiver_protocol_bounds(&subject) {
            for bound in bounds {
                let hierarchy = self.protocol_hierarchy(List::from_iter([bound]), Some(&subject))?;
                if !hierarchy.iter().any(|bound| bound.application == application) { continue; }
                proved_in_bounds = true;
                for bound in hierarchy.iter().filter(|bound| bound.application == member_owner) {
                    let Some(target) = bound.associated.get(member) else { continue; };
                    let target = self.body_declaration_type(target)?;
                    if selected.as_ref().is_some_and(|prior| prior != &target) { return None; }
                    selected = Some(target);
                }
            }
        }
        if selected.is_some() { return selected; }
        let inherited = self.selected_protocol_implementation_member(&subject, owner, args, member);
        let concrete = if member_owner == application {
            inherited
        } else if inherited.is_none() && !self.has_unconditional_implementation(&subject, owner, args) {
            None
        } else {
            let (declaring, arguments) = match &member_owner {
                TypeRef::Concrete(id) => (*id, &[][..]),
                TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                _ => return None,
            };
            let parent = self.selected_protocol_implementation_member(&subject, declaring, arguments, member);
            match (inherited, parent) {
                (Some(child), Some(parent)) if child != parent => return None,
                (child, parent) => parent.or(child),
            }
        };
        if concrete.is_some() {
            return concrete;
        }
        if proved_in_bounds {
            let (declaring, arguments) = match &member_owner {
                TypeRef::Concrete(id) => (*id, Default::default()),
                TypeRef::Instantiated { base, args } => (*base, args.clone()),
                _ => return None,
            };
            let projection = TypeRef::AssociatedProjection {
                base: Box::new(subject),
                qualifier: Some(crate::types::ProtocolApplication {
                    protocol: crate::types::ProtocolId(declaring.0),
                    args: arguments,
                }),
                assoc: member.to_owned(),
                args: Default::default(),
            };
            return self.body_declaration_type(&projection);
        }
        None
    }

    /// A retained implementation equation can identify a projected subject
    /// with its declared target. Otherwise the projection remains symbolic:
    /// failure to resolve it supplies neither a replacement type nor a bound.
    fn protocol_bound_subject(&self, subject: &TypeRef) -> Maybe<TypeRef> {
        self.body_declaration_type(subject)
    }

    pub(super) fn declared_bound_method(
        &self, receiver: &TypeRef, method: &str, arity: usize, call: MethodCall,
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        let subject = self.protocol_bound_subject(receiver)?;
        let protocols = self.receiver_protocol_bounds(&subject)?;
        self.protocol_method(protocols, method, arity, Receiver::Instance(&subject, call))
    }

    /// Walk outward from the generic subject. Each projected member can use
    /// only the requirements of its own declaration in the proven hierarchy.
    pub(super) fn receiver_protocol_bounds(&self, receiver: &TypeRef) -> Maybe<List<BoundProtocol>> {
        let mut projections = List::new();
        let mut root = receiver;
        while let TypeRef::AssociatedProjection { base, .. } = root {
            if projections.len() >= crate::types::MAX_TYPE_REF_DEPTH { return None; }
            projections.push(root);
            root = base;
        }
        let mut known = self.current_protocol_bounds.get(root).cloned().unwrap_or_default();
        while let Some(projected) = projections.pop() {
            let explicit = self.current_protocol_bounds.get(projected).cloned().unwrap_or_default();
            let inherited = self.associated_member_requirements(projected, known);
            known = explicit;
            if let Some(inherited) = inherited {
                for bound in inherited {
                    if !known.contains(&bound) { known.push(bound); }
                }
            }
        }
        (!known.is_empty()).then_some(known)
    }

    fn associated_member_requirements(
        &self, projected: &TypeRef, parents: List<BoundProtocol>,
    ) -> Maybe<List<BoundProtocol>> {
        let TypeRef::AssociatedProjection { base, qualifier, assoc, args } = projected else { return None; };
        if !args.is_empty() { return None; }
        let hierarchy = self.protocol_hierarchy(parents, Some(base))?;
        let mut selected = None;
        for parent in &hierarchy {
            let (id, arguments) = match &parent.application {
                TypeRef::Concrete(id) => (*id, &[][..]),
                TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                _ => return None,
            };
            if qualifier.as_ref().is_some_and(|required|
                required.protocol.0 != id.0 || required.args.as_slice() != arguments)
            { continue; }
            let descriptor = self.type_by_id(id)?;
            if !crate::associated_types::declared_members(descriptor)?
                .any(|(name, arity)| name == assoc && arity == 0) { continue; }
            if selected.is_some() { return None; }
            selected = Some((descriptor, parent, arguments));
        }
        let (descriptor, parent, arguments) = selected?;
        self.protocol_requirements(descriptor, arguments, parent, Some(base), Some(assoc))
    }

    /// An async protocol method declares the value produced by await. Resolve
    /// the member through the receiver's own bounds before crossing the await.
    pub(super) fn bound_async_method_output(&self, call: &Expr) -> Maybe<CodegenResult<TypeRef>> {
        let ExprKind::MethodCall {
            receiver,
            method,
            type_args,
            args,
        } = &call.kind
        else {
            return None;
        };
        let selected = if let Some(declaration) = self.source_expression_declaration(receiver, None, 0) {
            match self.declared_receiver_call(&declaration, method.as_str(), args, type_args, 0) {
                Ok(Some(super::expressions::index_projection::DeclaredReceiverMethod::Protocol(member))) => Ok(member),
                Ok(_) => return None,
                Err(error) => Err(error),
            }
        } else if type_args.is_empty() && let Some(name) = self.extract_expr_type_name(receiver)
            && Self::dyn_receiver_bounds(&name).is_some()
        {
            self.dynamic_method(&name, method.as_str(), args.len())?
        } else {
            return None;
        };
        match selected {
            Ok(member) if member.is_async => Some(Ok(member.output)),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        }
    }

    /// A dynamic receiver with no usable source declaration has no known
    /// result. Other receiver families retain their own method-resolution path.
    pub(super) fn dynamic_call_result(
        &self,
        receiver: &str,
        method: &str,
        arity: usize,
        type_args: &[verum_ast::ty::GenericArg],
    ) -> Option<Option<TypeRef>> {
        Self::dyn_receiver_bounds(receiver)?;
        let result = if type_args.is_empty() {
            self.dynamic_method(receiver, method, arity)
                .and_then(Result::ok)
                .filter(|member| !member.is_async)
                .map(|member| member.output)
        } else {
            None
        };
        Some(result)
    }

    /// Look up a dynamic call in the receiver's declared protocol hierarchy.
    /// The selected owner also supplies the runtime dispatch key.
    pub(super) fn dynamic_method(
        &self,
        receiver: &str,
        method: &str,
        arity: usize,
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        let protocols = Self::dyn_receiver_bounds(receiver)?
            .split('+')
            .map(|name| self.nominal_type_id(name).map(|id| BoundProtocol::from(TypeRef::Concrete(id))))
            .collect::<Option<List<_>>>()?;
        self.protocol_method(protocols, method, arity, Receiver::Value)
    }

    /// Synchronous static members return a type instantiated with the actual
    /// caller's binder, including occurrences of Self inside the result.
    pub(super) fn bounded_static_method(
        &self, receiver: &TypeRef, member: &str, operands: &[Expr],
        explicit: &[verum_ast::ty::GenericArg], depth: usize,
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        if depth >= 64 { return None; }
        let subject = self.protocol_bound_subject(receiver)?;
        let bounds = self.current_protocol_bounds.get(&subject)?.clone();
        let call = MethodCall { operands, explicit, depth };
        self.protocol_method(bounds, member, operands.len(), Receiver::Static(&subject, Some(call)))
    }

    pub(super) fn bounded_binary_method(
        &self, left: &TypeRef, protocol: &str, method: &str, right: &TypeRef,
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        let owner = self.nominal_type_id(protocol)?;
        self.bounded_protocol_operation(left, owner, method, std::slice::from_ref(right))
    }

    pub(super) fn bounded_protocol_operation(
        &self, receiver: &TypeRef, owner: TypeId, method: &str, inputs: &[TypeRef],
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        let subject = self.protocol_bound_subject(receiver)?;
        let protocols = self.current_protocol_bounds.get(&subject)?.clone();
        self.applied_operator_method(receiver, owner, method, inputs, protocols)
    }

    pub(super) fn declared_negation_method(&self, operand: &TypeRef) -> Maybe<CodegenResult<ProtocolMethod>> {
        let subject = self.protocol_bound_subject(operand)?;
        if matches!(&subject, TypeRef::Concrete(id) if id.is_numeric()) { return None; }
        let owner = self.nominal_type_id("core.base.protocols.Neg").or_else(|| self.nominal_type_id("Neg"))?;
        if let Some(bounds) = self.receiver_protocol_bounds(&subject)
            && let Some(method) = self.applied_operator_method(&subject, owner, "neg", &[], bounds)
        {
            return Some(method);
        }
        let output = self.selected_protocol_implementation_member(&subject, owner, &[], "Output")?;
        let mut applied = BoundProtocol::from(TypeRef::Concrete(owner));
        applied.associated.insert("Output".into(), output);
        self.applied_operator_method(&subject, owner, "neg", &[], List::from_single(applied))
    }

    pub(super) fn proven_negation_method(&mut self, operand: &TypeRef) -> Maybe<CodegenResult<ProtocolMethod>> {
        let subject = self.protocol_bound_subject(operand)?;
        if matches!(&subject, TypeRef::Concrete(id) if id.is_numeric()) { return None; }
        let owner = self.nominal_type_id("core.base.protocols.Neg").or_else(|| self.nominal_type_id("Neg"))?;
        if let Some(bounds) = self.receiver_protocol_bounds(&subject)
            && let Some(method) = self.applied_operator_method(&subject, owner, "neg", &[], bounds)
        {
            return Some(method);
        }
        let mut remaining = crate::types::MAX_TYPE_REF_NODES;
        let output = self.proven_protocol_member(&subject, owner, &[], "Output", 0, &mut remaining)?;
        let mut applied = BoundProtocol::from(TypeRef::Concrete(owner));
        applied.associated.insert("Output".into(), output);
        self.applied_operator_method(&subject, owner, "neg", &[], List::from_single(applied))
    }

    fn applied_operator_method(
        &self, receiver: &TypeRef, owner: TypeId, method: &str, inputs: &[TypeRef], bounds: List<BoundProtocol>,
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        let selected = self.protocol_method(bounds, method, inputs.len(), Receiver::Operator { value: receiver, owner })?;
        match selected {
            Ok(selected) if !selected.is_async && selected.inputs.as_slice() == inputs => Some(Ok(selected)),
            Ok(_) => None,
            Err(error) => Some(Err(error)),
        }
    }

    pub(super) fn bounded_binary_output(&self, left: &TypeRef, protocol: &str, method: &str, right: &TypeRef) -> Option<TypeRef> {
        self.bounded_binary_method(left, protocol, method, right)?.ok().map(|selected| selected.output)
    }

    /// Interpret written parent and associated-type requirements in their
    /// declaring protocol's generic and Self telescope before substitution.
    fn protocol_requirements(
        &self, descriptor: &crate::types::TypeDescriptor, args: &[TypeRef],
        protocol: &BoundProtocol, subject: Maybe<&TypeRef>, member: Maybe<&str>,
    ) -> Maybe<List<BoundProtocol>> {
        use super::formal_parameters::DeclarationTypeScope;
        use crate::{mono::TypeSubstitution, types::{ProtocolApplication, ProtocolId, TypeParamId}};
        use verum_ast::{TypeDeclBody, decl::ProtocolItemKind, ty::{TypeBoundKind, TypeKind}};

        let source = descriptor.source_declaration.as_ref()?;
        let body = match &source.body {
            TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body) => body,
            _ => return None,
        };
        let owner = match descriptor.origin_module {
            Some(id) => self.ctx.strings.get(id.0 as usize)?.as_str(),
            None => self.config.module_name.as_str(),
        };
        let mut scope = std::collections::HashMap::new();
        let mut ids = List::new();
        for parameter in &descriptor.type_params {
            let name = self.ctx.strings.get(parameter.name.0 as usize)?.clone();
            if scope.insert(name, parameter.id.0).is_some() { return None; }
            ids.push(parameter.id);
        }
        let self_id = TypeParamId::protocol_self(source.generics.len())?;
        ids.push(self_id);
        let receiver = super::ImplReceiverWitness { ty: TypeRef::Generic(self_id), semantic: true };
        let empty = super::source_substitution::SourceTypeSubstitution::default();
        let lexical = DeclarationTypeScope { owner, substitution: &empty, receiver: Some(&receiver) };
        let mut substitution = TypeSubstitution::new(&descriptor.type_params, args);
        if let Some(subject) = subject { substitution.bind(self_id, subject.clone()); }
        let specialize = |ty: &TypeRef| match member {
            Some(_) => substitution.apply_with_members(ty, Some((self_id, &protocol.associated))).ok(),
            None => substitution.apply(ty).ok(),
        };
        let elaborate = |ty: &verum_ast::Type, formal_subject: &TypeRef| {
            let mut bound = self.declaration_protocol_bound(ty, formal_subject, &scope, &ids, &lexical)?;
            bound.application = specialize(&bound.application)?;
            for target in bound.associated.values_mut() { *target = specialize(target)?; }
            Some(bound)
        };
        let Some(member) = member else {
            return body.extends.iter().map(|parent| elaborate(parent, &receiver.ty)).collect();
        };
        let bounds = body.items.iter().find_map(|item| match &item.kind {
            ProtocolItemKind::Type { name, bounds, type_params, where_clause, .. }
                if name.as_str() == member && type_params.is_empty() && where_clause.is_none() => Some(bounds),
            _ => None,
        })?;
        let projected = TypeRef::AssociatedProjection {
            base: Box::new(receiver.ty.clone()), assoc: member.to_owned(), args: Default::default(),
            qualifier: Some(ProtocolApplication { protocol: ProtocolId(descriptor.id.0),
                args: descriptor.type_params.iter().map(|param| TypeRef::Generic(param.id)).collect() }),
        };
        let mut requirements = List::new();
        for bound in bounds {
            let path;
            let ty = match &bound.kind {
                TypeBoundKind::Protocol(p) => { path = verum_ast::Type::new(TypeKind::Path(p.clone()), bound.span); &path },
                TypeBoundKind::GenericProtocol(ty) => ty,
                _ => continue,
            };
            requirements.push(elaborate(ty, &projected)?);
        }
        Some(requirements)
    }

    /// Traverse the declared applications shared by method and associated-member
    /// selection. Inherited arguments stay in their owner's telescope until the
    /// complete application is substituted; bare parent IDs cannot supply them.
    pub(super) fn protocol_hierarchy(
        &self, protocols: List<BoundProtocol>, subject: Maybe<&TypeRef>,
    ) -> Maybe<List<BoundProtocol>> {
        let mut pending = protocols;
        let mut selected = List::new();
        while let Some(protocol) = pending.pop() {
            if selected.contains(&protocol) { continue; }
            if selected.len() >= 256 || pending.len() >= 256 { return None; }
            let (owner, args) = match &protocol.application {
                TypeRef::Concrete(owner) => (*owner, &[][..]),
                TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                _ => return None,
            };
            let descriptor = self.type_by_id(owner)?;
            if descriptor.kind != crate::types::TypeKind::Protocol
                || args.len() != descriptor.type_params.len() { return None; }
            if descriptor.source_declaration.is_some() {
                for mut parent in self.protocol_requirements(descriptor, args, &protocol, subject, None)? {
                    for (member, target) in &protocol.associated {
                        if parent.associated.get(member).is_some_and(|prior| prior != target) { return None; }
                        parent.associated.insert(member.clone(), target.clone());
                    }
                    pending.push(parent);
                }
            } else {
                // Old nonparametric descriptors carry exact parent identities.
                // An erased generic application does not acquire arguments here.
                if !descriptor.type_params.is_empty() && !descriptor.protocols.is_empty() { return None; }
                for parent in &descriptor.protocols {
                    let id = crate::types::TypeId(parent.protocol.0);
                    if !self.type_by_id(id)?.type_params.is_empty() { return None; }
                    pending.push(BoundProtocol { application: TypeRef::Concrete(id), associated: protocol.associated.clone() });
                }
            }
            selected.push(protocol);
        }
        Some(selected)
    }

    /// Bind the method's own parameters in its protocol telescope before
    /// substituting caller types. An implementation can choose different names
    /// and witness slots for the same positional parameters.
    fn bind_protocol_method_arguments(
        &self,
        protocol: &crate::types::TypeDescriptor,
        member: &crate::types::VariantDescriptor,
        name: &str,
        formals: &[TypeRef],
        call: MethodCall<'_>,
        bindings: &mut crate::mono::TypeSubstitution,
    ) -> CodegenResult<Vec<(crate::types::TypeParamId, TypeRef)>> {
        use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};
        use crate::types::TypeParamId;

        let invalid = |reason: &str| CodegenError::new(CodegenErrorKind::TypeInference(
            format!("protocol method `{name}`: {reason}")));
        let source = protocol.source_declaration.as_ref().ok_or_else(|| invalid("missing protocol source declaration"))?;
        let TypeDeclBody::Protocol(body) = &source.body else { return Err(invalid("invalid protocol declaration")); };
        let declaration = body.items.iter().filter_map(|item| match &item.kind {
            ProtocolItemKind::Function { decl, .. } => Some(decl), _ => None,
        }).nth(member.tag as usize).filter(|decl| decl.name.as_str() == name)
            .ok_or_else(|| invalid("source declaration differs from selected slot"))?;
        let mut owner = std::collections::HashMap::new();
        for parameter in &protocol.type_params {
            let key = self.ctx.strings.get(parameter.name.0 as usize).ok_or_else(|| invalid("missing protocol binder"))?;
            owner.insert(key.to_string(), parameter.id.0);
        }
        let self_id = TypeParamId::protocol_self(source.generics.len()).ok_or_else(|| invalid("invalid Self binder"))?;
        owner.insert("Self".into(), self_id.0);
        if declaration.generics.iter().any(|p| p.is_implicit || !matches!(p.kind, verum_ast::ty::GenericParamKind::Type { .. })) {
            return Err(invalid("method parameter requires a declaration-owned non-type or implicit witness"));
        }
        let (dense, shadow) = crate::types::TypeParamId::extend_function_scope(declaration, owner);
        let slots = Self::explicit_generic_param_ids(declaration, &dense, &shadow)
            .into_iter().collect::<Option<Vec<_>>>().ok_or_else(|| invalid("unsupported method binder"))?;
        if call.explicit.len() > slots.len() { return Err(invalid("too many explicit arguments")); }
        for (id, argument) in slots.iter().zip(call.explicit) {
            let ty = argument.type_for_declared_slot().ok_or_else(|| invalid("expected a declared type argument"))?;
            if !matches!(ty.kind, verum_ast::TypeKind::Inferred) {
                let actual = self.explicit_type_witness(&ty, None).ok_or_else(|| invalid("unresolved explicit argument"))?;
                if !self.bind_source_declaration(&TypeRef::Generic(*id), &actual, bindings) {
                    return Err(invalid("conflicting explicit argument"));
                }
            }
        }
        for (formal, operand) in formals.iter().zip(call.operands) {
            let expected = super::constructor_types::fully_bound(formal, bindings)
                .then(|| bindings.apply(formal).ok()).flatten();
            let actual = self.source_expression_declaration(operand, expected.as_ref(), call.depth + 1);
            if !actual.is_some_and(|actual| self.bind_source_declaration(formal, &actual, bindings)) {
                return Err(invalid("operand does not establish its declared type").at_source(operand.span));
            }
        }
        slots.into_iter().map(|id| {
            bindings.get(id).cloned().map(|ty| (id, ty)).ok_or_else(|| invalid("missing method type argument"))
        }).collect()
    }

    fn protocol_method(
        &self,
        protocols: List<BoundProtocol>,
        method: &str,
        arity: usize,
        receiver: Receiver,
    ) -> Maybe<CodegenResult<ProtocolMethod>> {
        let subject = match receiver {
            Receiver::Value => None,
            Receiver::Instance(ty, _) => Some(ty),
            Receiver::Static(ty, _) | Receiver::Operator { value: ty, .. } => Some(ty),
        };
        let protocols = self.protocol_hierarchy(protocols, subject)?;
        let mut output = None;
        for protocol in protocols {
            let (owner, arguments) = match &protocol.application {
                TypeRef::Concrete(owner) => (*owner, &[][..]),
                TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                _ => return None,
            };
            let declaration = self.type_by_id(owner)?;
            if declaration.kind != crate::types::TypeKind::Protocol
                || arguments.len() != declaration.type_params.len()
            {
                return None;
            }
            for member in declaration.variants.iter().filter(|member| {
                !matches!(receiver, Receiver::Operator { owner: required, .. } if required != owner) &&
                self.ctx
                    .strings
                    .get(member.name.0 as usize)
                    .is_some_and(|name| name == method)
            }) {
                let dispatch = member.method_dispatch?;
                if matches!(receiver, Receiver::Static(_, _))
                    != (dispatch.receiver == verum_ast::method_dispatch::ReceiverKind::None) {
                    continue;
                }
                let TypeRef::Function {
                    params,
                    return_type,
                    ..
                } = member.payload.as_ref()?
                else {
                    return None;
                };
                if params.len() != arity {
                    continue;
                }
                if output.is_some() {
                    return Some(Err(CodegenError::internal(format!(
                        "ambiguous protocol method `{method}` on the receiver"
                    ))));
                }
                let mut ids: Vec<_> = declaration
                    .type_params
                    .iter()
                    .map(|param| param.id)
                    .collect();
                let mut substitution = crate::mono::TypeSubstitution::new(&declaration.type_params, arguments);
                let actual = match receiver {
                    Receiver::Value => None,
                    Receiver::Instance(ty, _) => Some(ty),
                    Receiver::Static(ty, _) | Receiver::Operator { value: ty, .. } => Some(ty),
                };
                let self_id = declaration.source_declaration.as_ref()
                    .and_then(|source| crate::types::TypeParamId::protocol_self(source.generics.len()));
                let members = if let (Some(actual), Some(self_id)) = (actual, self_id) {
                    ids.push(self_id);
                    substitution.bind(self_id, actual.clone());
                    Some((self_id, &protocol.associated))
                } else {
                    None
                };
                let method_arguments = if dispatch.has_generics {
                    let (Receiver::Static(_, Some(call)) | Receiver::Instance(_, call)) = receiver else { return None; };
                    match self.bind_protocol_method_arguments(declaration, member, method, params, call, &mut substitution) {
                        Ok(arguments) => {
                            ids.extend(arguments.iter().map(|(id, _)| *id));
                            arguments.into_iter().map(|(_, ty)| ty).collect()
                        }
                        Err(error) => return Some(Err(error)),
                    }
                } else if matches!(receiver, Receiver::Static(_, Some(call)) | Receiver::Instance(_, call) if !call.explicit.is_empty()) {
                    return Some(Err(CodegenError::new(CodegenErrorKind::TypeInference(format!(
                        "non-generic protocol method `{method}` takes no type arguments"
                    )))));
                } else { Vec::new() };
                if !super::formal_parameters::resolved(return_type, &ids, 0) {
                    return None;
                }
                let specialize = |ty| substitution.apply_with_members(ty, members);
                let instantiated = match specialize(return_type) {
                    Ok(output) => output,
                    Err(error) => return Some(Err(CodegenError::internal(error.to_string()))),
                };
                let inputs = match params.iter().map(specialize).collect::<Result<_, _>>() {
                    Ok(inputs) => inputs,
                    Err(error) => return Some(Err(CodegenError::internal(error.to_string()))),
                };
                output = Some(ProtocolMethod {
                    applied_receiver: match receiver {
                        Receiver::Instance(ty @ TypeRef::Instantiated { .. }, _) => Some(ty.clone()),
                        _ => None,
                    },
                    owner,
                    application: protocol.application.clone(),
                    slot: member.tag,
                    receiver: dispatch.receiver,
                    inputs,
                    method_arguments,
                    output: instantiated,
                    is_async: dispatch.is_async,
                });
            }
        }
        output.map(Ok)
    }
}
