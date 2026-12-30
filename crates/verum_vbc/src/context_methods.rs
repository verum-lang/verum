use crate::module::{FunctionId, VbcModule};
use crate::types::{StringId, TypeDescriptor, TypeRef};
use verum_common::{List, Text};

impl VbcModule {
    /// Resolve the native specialization of the source method kept by this provision.
    /// Before monomorphization the generic body and its checked arguments still exist.
    pub fn specialized_context_method(
        &self,
        context: u32,
        member: usize,
        receiver: &TypeRef,
        target: FunctionId,
    ) -> Result<Option<FunctionId>, Text> {
        let declaration = self.structural_context(context)?;
        let arguments = self.context_method_arguments(declaration, member, receiver, target)?;
        Ok(self.specialized_function_id(target, &arguments))
    }

    /// Resolve a string-pool index to a unique structural context declaration.
    /// An unknown name or a declaration without a method table is an error.
    pub fn structural_context(&self, name: u32) -> Result<&TypeDescriptor, Text> {
        let name = self
            .get_string(StringId(name))
            .ok_or_else(|| Text::from("unknown context slot name"))?;
        self.qualified_declaration_id(name)
            .flatten()
            .and_then(|id| self.get_type(id))
            .filter(|context| context.structural_context_methods.is_some())
            .ok_or_else(|| format!("no declaration for structural context {name}").into())
    }

    /// Validate an executable target against one context operation and the provider's source type.
    /// The returned witnesses follow the target function's own binder order.
    pub fn context_method_arguments(
        &self,
        context: &TypeDescriptor,
        ordinal: usize,
        receiver: &TypeRef,
        target: FunctionId,
    ) -> Result<List<TypeRef>, Text> {
        let headers = context
            .structural_context_methods
            .as_ref()
            .ok_or_else(|| Text::from("missing structural context declaration"))?;
        let required = headers
            .get(ordinal)
            .ok_or_else(|| Text::from("context method ordinal exceeds its declaration"))?;
        let slot = context
            .variants
            .get(ordinal)
            .ok_or_else(|| Text::from("missing context method slot"))?;
        let fail = || {
            Text::from(format!(
                "context method {} has an incompatible provider declaration",
                required.name
            ))
        };
        let function = self.get_function(target).ok_or_else(fail)?;
        let actual = function.source_signature.as_ref().ok_or_else(fail)?;
        let permission = required
            .params
            .first()
            .and_then(|p| p.kind.receiver_type_spelling())
            .unwrap_or("&Self");
        if self.get_string(slot.name) != Some(required.name.as_str())
            || actual.name.name != required.name.name
            || actual
                .params
                .first()
                .and_then(|p| p.kind.receiver_type_spelling())
                != Some(permission)
            || actual.is_async != required.is_async
            || actual.is_unsafe && !required.is_unsafe
            || actual.is_meta != required.is_meta
            || actual.is_variadic != required.is_variadic
            || actual.extern_abi != required.extern_abi
            || !function.has_source_body
            || function.parent_type.is_none()
        {
            return Err(fail());
        }
        let pattern = function.source_receiver.as_ref().ok_or_else(fail)?;
        let mut candidate = receiver;
        let mut binding = loop {
            let mut binding = crate::mono::TypeSubstitution::empty();
            if crate::mono::unify_declared_types(pattern, candidate, &mut binding) {
                break binding;
            }
            match candidate {
                TypeRef::Reference {
                    mutability, inner, ..
                } if permission == "&Self"
                    || permission == "&mut Self"
                        && *mutability == crate::types::Mutability::Mutable =>
                {
                    candidate = inner
                }
                _ => return Err(fail()),
            }
        };
        let Some(TypeRef::Function {
            params,
            return_type,
            contexts,
            ..
        }) = &slot.payload
        else {
            return Err(fail());
        };
        if function
            .contexts
            .iter()
            .any(|context| !contexts.contains(context))
        {
            return Err(fail());
        }
        let collected = function.semantic_parameter_types().ok_or_else(fail)?;
        if collected.len() != params.len() + 1 {
            return Err(fail());
        }
        for (parameter, expected) in collected.iter().skip(1).zip(params) {
            let parameter = parameter.as_ref().ok_or_else(fail)?;
            if !crate::mono::unify_declared_types(parameter, expected, &mut binding) {
                return Err(fail());
            }
        }
        if !crate::mono::unify_declared_types(
            function.semantic_return.as_ref().ok_or_else(fail)?,
            return_type,
            &mut binding,
        ) {
            return Err(fail());
        }
        function
            .type_params
            .iter()
            .map(|p| binding.get(p.id).cloned().ok_or_else(fail))
            .collect()
    }

    /// Check the provider table against the context identified by the name index.
    /// Each target must match the receiver and the operation at its declaration
    /// ordinal. Reject incomplete, oversized or incompatible tables.
    pub fn validate_context_methods(
        &self,
        name: u32,
        receiver: &TypeRef,
        methods: &[FunctionId],
    ) -> Result<(), Text> {
        let context = self.structural_context(name)?;
        if methods.len() != context.variants.len()
            || methods.len() > crate::module::MAX_CONTEXT_METHODS
        {
            return Err("structural method table differs from its declaration".into());
        }
        for (index, target) in methods.iter().enumerate() {
            self.context_method_arguments(context, index, receiver, *target)?;
        }
        Ok(())
    }

    pub(crate) fn validate_context_target_owner(
        &self,
        caller: &crate::module::FunctionDescriptor,
        target: FunctionId,
    ) -> Result<(), Text> {
        let target = self
            .get_function(target)
            .ok_or_else(|| Text::from("unknown structural provider method"))?;
        let name = target
            .source_signature
            .as_ref()
            .ok_or_else(|| Text::from("missing structural provider declaration"))?;
        let declaring = target
            .origin_module
            .and_then(|id| self.get_string(id))
            .unwrap_or(&self.name);
        let installing = caller
            .origin_module
            .and_then(|id| self.get_string(id))
            .unwrap_or(&self.name);
        if !name
            .visibility
            .visible_from(declaring.split('.'), installing.split('.'))
        {
            return Err(
                "structural provider method is inaccessible to the installing module".into(),
            );
        }
        let owner = target
            .parent_type
            .and_then(|id| self.get_type(id))
            .ok_or_else(|| Text::from("structural method has no declaring receiver"))?;
        for implementation in &owner.source_inherent_implementations {
            if implementation.origin_module() != declaring {
                continue;
            }
            let declaration = implementation.declaration_ref()?;
            if declaration.items.iter().any(|item| matches!(&item.kind,
                verum_ast::decl::ImplItemKind::Function(function) if function.name.name == name.name.name
                    && function.span.start == name.span.start && function.span.end == name.span.end)) {
                return Ok(());
            }
        }
        Err("structural context target does not belong to an inherent source declaration for this receiver".into())
    }
}
