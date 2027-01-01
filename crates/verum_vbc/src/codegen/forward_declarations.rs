//! Referenced forward callables retain their declaration's contract. A name or
//! argument count is never a substitute for parameter and result types.
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen, remap_type_ref_archive};
use crate::module::{ConstId, Constant, FunctionDescriptor, FunctionId, VbcModule};
use crate::types::{ContextRef, ProtocolId, StringId, TypeId};
use verum_common::Text;

impl VbcCodegen {
    fn declared_callable_identity(&self, descriptor: &FunctionDescriptor) -> Option<Text> {
        let name = self.ctx.strings.get(descriptor.name.0 as usize)?;
        let owner = descriptor.origin_module
            .and_then(|id| self.ctx.strings.get(id.0 as usize))
            .map_or(self.config.module_name.as_str(), |owner| owner.as_str());
        Some(crate::module::qualify_module_name(owner, name).into())
    }

    /// Linkage follows the selected declaration, never a consumer's mount alias.
    pub(super) fn declared_callable_name(&self, id: FunctionId) -> Option<Text> {
        self.declared_callable_descriptors.get(&id)
            .and_then(|descriptor| self.declared_callable_identity(descriptor))
    }

    /// Emitted bodies can identify a failing edge even if its declaration is
    /// absent. Their names are diagnostic only and never select a contract.
    pub(super) fn callable_diagnostic_name(&self, id: FunctionId) -> Text {
        self.declared_callable_name(id)
            .or_else(|| {
                self.functions
                    .iter()
                    .find(|body| body.descriptor.id == id)
                    .and_then(|body| self.declared_callable_identity(&body.descriptor))
            })
            .unwrap_or_else(|| "<unknown>".into())
    }

    fn format_source_location(&self, span: Option<verum_ast::Span>) -> Option<Text> {
        let span = span.filter(|span| !span.is_dummy() && !span.is_empty())?;
        let source = self.source_files.get(&span.file_id)?;
        let location = source.span_to_line_col(span)?;
        let file = match &source.path {
            Some(path) => path.display().to_string(),
            None => source.name.to_string(),
        };
        if file.is_empty() {
            return None;
        }
        Some(format!("{file}:{}:{}", location.line, location.column).into())
    }

    fn format_conflicting_callable_declarations(
        &self,
        previous_owner: Option<&str>,
        previous_span: Option<verum_ast::Span>,
        owner: Option<&str>,
        span: Option<verum_ast::Span>,
    ) -> String {
        let previous_location = self.format_source_location(previous_span);
        let location = self.format_source_location(span);
        if let (Some(first_name), Some(second_name)) = (previous_owner, owner)
            && first_name == second_name
        {
            return match (previous_location.as_deref(), location.as_deref()) {
                (Some(first), Some(second)) if first != second => {
                    format!("conflicting callable declarations for `{first_name}`: {first} and {second}")
                }
                (Some(only), _) | (_, Some(only)) => {
                    format!("conflicting callable declarations for `{first_name}` at {only}")
                }
                (None, None) => {
                    format!("conflicting callable declarations for `{first_name}`")
                }
            };
        }
        let describe = |name: Option<&str>, loc: Option<&str>| match (name, loc) {
            (Some(name), Some(loc)) => Some(format!("`{name}` at {loc}")),
            (Some(name), None) => Some(format!("`{name}`")),
            (None, Some(loc)) => Some(loc.to_owned()),
            (None, None) => None,
        };
        match (
            describe(previous_owner, previous_location.as_deref()),
            describe(owner, location.as_deref()),
        ) {
            (Some(first), Some(second)) if first != second => {
                format!("conflicting callable declarations: {first} and {second}")
            }
            (Some(only), _) | (_, Some(only)) => {
                if previous_owner.is_some() || owner.is_some() {
                    format!("conflicting callable declarations for {only}")
                } else {
                    format!("conflicting callable declarations at {only}")
                }
            }
            (None, None) => "conflicting callable declarations".to_owned(),
        }
    }

    pub(super) fn retain_declared_callable(
        &mut self,
        descriptor: FunctionDescriptor,
        source_span: Option<verum_ast::Span>,
    ) -> CodegenResult<()> {
        let source_span = source_span.filter(|span| !span.is_dummy() && !span.is_empty());
        if let Some(previous) = self.declared_callable_descriptors.get(&descriptor.id) {
            let previous_owner = self.declared_callable_identity(previous);
            let owner = self.declared_callable_identity(&descriptor);
            if previous_owner != owner || !self.same_declared_callable_contract(previous, &descriptor)?
            {
                let previous_span = self.declared_callable_spans.get(&descriptor.id).copied();
                let message = self.format_conflicting_callable_declarations(
                    previous_owner.as_deref(),
                    previous_span,
                    owner.as_deref(),
                    source_span,
                );
                let error = match source_span.or(previous_span) {
                    Some(span) => CodegenError::with_span(
                        CodegenErrorKind::InvalidSourceSignature(message),
                        span,
                    ),
                    None => CodegenError::new(CodegenErrorKind::InvalidSourceSignature(message)),
                };
                return Err(error);
            }
        }
        if let Some(scope) = descriptor.source_definition.and_then(|identity| identity.implementation_scope)
            && let Some(declaration) = &descriptor.declaration_identity
            && declaration.lexical_parent.is_none()
            && let Some(name) = self.ctx.strings.get(declaration.source_name.0 as usize)
            && let Some(owner) = descriptor.origin_module.and_then(|id| self.ctx.strings.get(id.0 as usize))
        {
            let ids = self.declared_impl_definitions.entry((owner.as_str().into(), name.as_str().into(), scope)).or_default();
            if !ids.contains(&descriptor.id) { ids.push(descriptor.id); }
        }
        // Both source capture and remapped archive declarations enter here.
        // The family stores identities only; live declarations still own the
        // callable contract, and synthetic constructors acquire no family.
        let family = self.function_value_family_key(&descriptor);
        let previous_family = self.declared_callable_descriptors.get(&descriptor.id)
            .and_then(|previous| self.function_value_family_key(previous));
        if previous_family != family && let Some(previous) = previous_family {
            if let Some(ids) = self.declared_function_value_families.get_mut(&previous) {
                ids.retain(|id| *id != descriptor.id);
                if ids.is_empty() { self.declared_function_value_families.remove(&previous); }
            }
        }
        if let Some(family) = family {
            let ids = self.declared_function_value_families.entry(family).or_default();
            if !ids.contains(&descriptor.id) { ids.push(descriptor.id); }
        }
        let id = descriptor.id;
        // Local and relocated IDs share this entry point. File IDs are local
        // to each parse, so the caller must check the declaring module.
        if descriptor.parent_type.is_some_and(TypeId::is_numeric)
            && let Some(signature) = descriptor.source_signature.as_deref()
            && signature.is_method() && !signature.span.is_empty()
        {
            let ids = self.scalar_method_sites.entry((signature.span.start, signature.span.end)).or_default();
            if !ids.contains(&id) { ids.push(id); }
        }
        self.declared_callable_descriptors.insert(id, descriptor);
        if let Some(span) = source_span {
            self.declared_callable_spans.entry(id).or_insert(span);
        }
        Ok(())
    }

    fn same_declared_callable_contract(
        &self, left: &FunctionDescriptor, right: &FunctionDescriptor,
    ) -> CodegenResult<bool> {
        if CallableContract::from(left) != CallableContract::from(right)
            || left.params.len() != right.params.len()
            || !left.params.iter().zip(&right.params).all(|(left, right)| {
                left.name == right.name && left.type_ref == right.type_ref
                    && left.type_name == right.type_name && left.is_mut == right.is_mut
                    && self.same_declared_default(left.default, right.default)
            })
        { return Ok(false); }
        match (&left.source_signature, &right.source_signature) {
            (Some(left_sig), Some(right_sig)) => {
                let is_method = left.parent_type.is_some()
                    || left.source_receiver.is_some()
                    || left
                        .source_definition
                        .is_some_and(|d| d.implementation_scope.is_some());
                verum_ast::source_signature::semantically_equal_signatures(
                    left_sig, right_sig, is_method,
                )
                .map_err(|message| {
                    CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                        message.into_string(),
                    ))
                })
            }
            // Synthetic descriptors and legacy metadata can carry no source
            // signature; equality never upgrades that absence to source proof.
            (None, None) => Ok(true),
            _ => Ok(false),
        }
    }

    // Defaults are declarations, but pool positions are not identities. Type
    // constants in particular are relocated into fresh slots on each import.
    fn same_declared_default(&self, left: Option<ConstId>, right: Option<ConstId>) -> bool {
        use super::context::ConstantEntry;
        let (left, right) = match (left, right) {
            (None, None) => return true,
            (Some(left), Some(right)) => (left, right),
            _ => return false,
        };
        match (self.ctx.constants.get(left.0 as usize), self.ctx.constants.get(right.0 as usize)) {
            (Some(ConstantEntry::Int(a)), Some(ConstantEntry::Int(b))) => a == b,
            (Some(ConstantEntry::Int128 { raw: a, signed: sa }), Some(ConstantEntry::Int128 { raw: b, signed: sb })) => a == b && sa == sb,
            (Some(ConstantEntry::Float(a)), Some(ConstantEntry::Float(b))) => a.to_bits() == b.to_bits(),
            (Some(ConstantEntry::String(a)), Some(ConstantEntry::String(b))) => {
                matches!((self.ctx.strings.get(*a as usize), self.ctx.strings.get(*b as usize)), (Some(a), Some(b)) if a == b)
            }
            (Some(ConstantEntry::Bytes(a)), Some(ConstantEntry::Bytes(b))) => {
                matches!((self.ctx.bytes.get(*a as usize), self.ctx.bytes.get(*b as usize)), (Some(a), Some(b)) if a == b)
            }
            (Some(ConstantEntry::Type(a)), Some(ConstantEntry::Type(b))) => a == b,
            _ => false,
        }
    }

    /// Only walk the emitted instructions after a forward has failed. A
    /// missing source body may have come from an inherited implementation,
    /// not from syntax in the entry module. CallM strings are not direct IDs.
    #[cold]
    pub(super) fn describe_direct_dependency(
        &self, target: FunctionId, error: CodegenError,
    ) -> CodegenError {
        let mut first = None;
        let mut sites = 0usize;
        for body in &self.functions {
            let caller = body.descriptor.id;
            let inherited = self.default_method_origins.contains_key(&caller);
            for (ordinal, op) in body.instructions.iter().enumerate() {
                if op.direct_callable_operands().any(|&id| id == target.0) {
                    sites += 1;
                    let key = (inherited, caller.0, ordinal);
                    if first.is_none_or(|previous| key < previous) {
                        first = Some(key);
                    }
                }
            }
        }
        let Some((inherited, caller, ordinal)) = first else { return error };
        let caller = FunctionId(caller);
        let reason = if inherited { "inherited default" } else { "body" };
        let name = self.callable_diagnostic_name(caller);
        let mut context = format!(
            "direct dependency from {reason} {name} at instruction #{ordinal}, {sites} referencing site(s)",
        );
        if let Some(location) = self.format_source_location(self.declared_callable_spans.get(&target).copied()) {
            context.push_str(&format!(", target declared at {location}"));
        }
        error.with_context(context)
    }

    pub(super) fn referenced_forward_descriptor(&self, id: FunctionId, name: &str) -> CodegenResult<FunctionDescriptor> {
        let mut descriptor = self.declared_callable_descriptors.get(&id).cloned()
            .ok_or_else(|| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
                "referenced callable `{name}` has no declaration-owned forward contract",
            ))))?;
        // Source bodies must be loaded and compiled through their ordinary
        // dependency path. Only an actual bodyless intrinsic declaration owns
        // a runtime implementation boundary; empty generated returns do not.
        if descriptor.has_source_body || descriptor.intrinsic_name.is_none() {
            return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
                "referenced callable `{name}` has no loaded implementation",
            ))));
        }
        descriptor.register_count = u16::try_from(descriptor.params.len().max(1))
            .map_err(|_| CodegenError::internal("forward callable exceeds register space"))?;
        descriptor.locals_count = descriptor.register_count;
        descriptor.bytecode_offset = 0;
        descriptor.bytecode_length = 0;
        descriptor.instructions = None;
        descriptor.value_uses = None;
        descriptor.owned_value_parameters = false;
        Ok(descriptor)
    }

    /// Import only declaration metadata, with every retained ID translated into
    /// this pool. Body receipts, offsets and register hints are not declarations.
    pub(super) fn import_forward_declaration(
        &mut self,
        module: &VbcModule,
        source: &FunctionDescriptor,
        id: FunctionId,
        types: &std::collections::HashMap<u32, u32>,
        lexical_parent: Option<FunctionId>,
    ) -> CodegenResult<FunctionDescriptor> {
        let mut descriptor = source.clone();
        descriptor.id = id;
        descriptor.declaration_identity = source.declaration_identity.as_ref().map(|identity| {
            if identity.lexical_parent.is_some() != lexical_parent.is_some() {
                return Err(CodegenError::internal("imported callable lexical parent has no relocation"));
            }
            Ok(crate::module::CallableDeclarationIdentity {
                source_name: self.import_forward_string(module, identity.source_name, "source declaration name")?,
                lexical_parent,
            })
        }).transpose()?;
        descriptor.name = self.import_forward_string(module, source.name, "callable name")?;
        descriptor.origin_module = Some(match source.origin_module {
            Some(owner) => self.import_forward_string(module, owner, "declaration owner")?,
            None => StringId(self.ctx.intern_string_raw(&module.name)),
        });
        descriptor.return_type_name = source.return_type_name
            .map(|name| self.import_forward_string(module, name, "return type name")).transpose()?;
        descriptor.intrinsic_name = source.intrinsic_name
            .map(|name| self.import_forward_string(module, name, "intrinsic name")).transpose()?;
        descriptor.parent_type = source.parent_type.map(|parent| TypeId(*types.get(&parent.0).unwrap_or(&parent.0)));
        for parameter in &mut descriptor.params {
            parameter.name = self.import_forward_string(module, parameter.name, "parameter name")?;
            if parameter.type_name != StringId::EMPTY {
                parameter.type_name = self.import_forward_string(module, parameter.type_name, "parameter type name")?;
            }
            parameter.type_ref = remap_type_ref_archive(&parameter.type_ref, types);
            parameter.default = parameter.default
                .map(|value| self.import_forward_default(module, value, types)).transpose()?;
        }
        for parameter in &mut descriptor.type_params {
            if parameter.name != StringId::EMPTY {
                parameter.name = self.import_forward_string(module, parameter.name, "parameter name")?;
            }
            for bound in &mut parameter.bounds {
                *bound = ProtocolId(*types.get(&bound.0).unwrap_or(&bound.0));
            }
            parameter.default = parameter.default.as_ref().map(|ty| remap_type_ref_archive(ty, types));
            for bound in &mut parameter.type_bounds {
                *bound = remap_type_ref_archive(bound, types);
            }
        }
        descriptor.semantic_params = super::formal_parameters::remapped_parameters(source, types);
        descriptor.semantic_return = super::formal_parameters::remapped_result(source, types);
        descriptor.source_receiver = super::formal_parameters::remapped_receiver(source, types);
        descriptor.return_type = remap_type_ref_archive(&source.return_type, types);
        descriptor.yield_type = source.yield_type.as_ref().map(|ty| remap_type_ref_archive(ty, types));
        for context in &mut descriptor.contexts {
            let name = module.context_names.get(context.0 as usize)
                .and_then(|id| module.strings.get(*id))
                .ok_or_else(|| CodegenError::internal("missing forward callable context declaration"))?;
            *context = ContextRef(self.intern_context_name(name));
        }
        descriptor.bytecode_offset = 0;
        descriptor.bytecode_length = 0;
        descriptor.instructions = None;
        descriptor.value_uses = None;
        descriptor.owned_value_parameters = false;
        descriptor.debug_variables.clear();
        descriptor.register_type_hints.clear();
        descriptor.func_id_base = 0;
        Ok(descriptor)
    }

    fn import_forward_string(
        &mut self, module: &VbcModule, id: StringId, role: &str,
    ) -> CodegenResult<StringId> {
        let name = module.strings.get(id).ok_or_else(|| {
            CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
                "imported callable from '{}': invalid {role} string #{}", module.name, id.0,
            )))
        })?;
        Ok(StringId(self.ctx.intern_string_raw(name)))
    }

    fn import_forward_default(
        &mut self,
        module: &VbcModule,
        id: crate::module::ConstId,
        types: &std::collections::HashMap<u32, u32>,
    ) -> CodegenResult<crate::module::ConstId> {
        let value = module.constants.get(id.0 as usize)
            .ok_or_else(|| CodegenError::internal("missing forward callable default constant"))?;
        Ok(match value {
            Constant::Int(value) => self.ctx.add_const_int(*value),
            Constant::Int128 { raw, signed } => self.ctx.add_const_i128(*raw, *signed),
            Constant::Float(value) => self.ctx.add_const_float(*value),
            Constant::String(name) => {
                let value = module.strings.get(*name)
                    .ok_or_else(|| CodegenError::internal("missing forward callable default text"))?;
                self.ctx.add_const_string(value)
            }
            Constant::Bytes(value) => self.ctx.add_const_bytes(value.clone()),
            Constant::Type(value) => {
                let id = crate::module::ConstId(u32::try_from(self.ctx.constants.len())
                    .map_err(|_| CodegenError::internal("forward default exceeds constant space"))?);
                self.ctx.constants.push(super::context::ConstantEntry::Type(remap_type_ref_archive(value, types)));
                id
            },
            Constant::Function(_) | Constant::Protocol(_) | Constant::Array(_) => {
                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                    "forward callable default requires an unsupported constant relocation".into(),
                )));
            }
        })
    }
}

/// All remapped declaration/ABI facts, independent of the source carrier.
/// Exhaustive destructuring makes new descriptor fields require classification.
#[derive(PartialEq)]
struct CallableContract<'a> {
    closure_capture_count: Option<u16>,
    invocation_type_params: u16,
    declaration_identity: &'a Option<crate::module::CallableDeclarationIdentity>,
    parent_type: Option<TypeId>,
    type_params: &'a [crate::types::TypeParamDescriptor],
    return_type: &'a crate::types::TypeRef,
    contexts: &'a [ContextRef],
    properties: crate::types::PropertySet,
    is_generic: bool,
    visibility: crate::types::Visibility,
    is_generator: bool,
    yield_type: &'a Option<crate::types::TypeRef>,
    calling_convention: crate::module::CallingConvention,
    optimization_hints: &'a crate::module::OptimizationHints,
    is_test: bool,
    is_gpu_only: bool,
    intrinsic_name: Option<StringId>,
    is_const: bool,
    return_type_name: Option<StringId>,
    explicit_type_param_ids: &'a [Option<crate::types::TypeParamId>],
    semantic_params: &'a Option<verum_common::List<Option<crate::types::TypeRef>>>,
    semantic_return: &'a Option<crate::types::TypeRef>,
    source_receiver: &'a Option<crate::types::TypeRef>,
    has_source_body: bool,
    source_definition: Option<crate::module::SourceDefinitionIdentity>,
}
impl<'a> From<&'a FunctionDescriptor> for CallableContract<'a> {
    fn from(descriptor: &'a FunctionDescriptor) -> Self {
        let FunctionDescriptor {
            // These identities and semantic values have their own comparison.
            id: _, name: _, origin_module: _, params: _, source_signature: _,
            // Body layout, diagnostics and optimization receipts are not declarations.
            owned_value_parameters: _, value_uses: _, bytecode_offset: _, bytecode_length: _, locals_count: _,
            closure_capture_count, invocation_type_params,
            register_count: _, max_stack: _, is_inline_candidate: _, suspend_point_count: _,
            instructions: _, func_id_base: _, debug_variables: _, register_type_hints: _,
            parent_type, type_params, return_type, contexts, properties, is_generic,
            visibility, is_generator, yield_type, calling_convention, optimization_hints,
            is_test, is_gpu_only, intrinsic_name, is_const, return_type_name,
            explicit_type_param_ids, semantic_params, semantic_return, source_receiver, has_source_body, source_definition, declaration_identity,
        } = descriptor;
        Self {
            closure_capture_count: *closure_capture_count,
            invocation_type_params: *invocation_type_params,
            parent_type: *parent_type, type_params, return_type, contexts, properties: *properties,
            is_generic: *is_generic, visibility: *visibility, is_generator: *is_generator,
            yield_type, calling_convention: *calling_convention, optimization_hints,
            is_test: *is_test, is_gpu_only: *is_gpu_only, intrinsic_name: *intrinsic_name,
            is_const: *is_const, return_type_name: *return_type_name, explicit_type_param_ids,
            semantic_params, semantic_return, source_receiver, has_source_body: *has_source_body, source_definition: *source_definition, declaration_identity,
        }
    }
}
