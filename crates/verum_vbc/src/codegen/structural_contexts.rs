use super::error::CodegenOptionExt;
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::instruction::{Instruction, Reg, RegRange};
use crate::module::FunctionId;
use crate::types::TypeId;
use verum_ast::stmt::ProvidedValue;
use verum_common::List;

impl VbcCodegen {
    pub(super) fn finish_structural_context_interfaces(&mut self) -> CodegenResult<()> {
        let mut owners: Vec<_> = self.source_context_declarations.keys().cloned().collect();
        owners.sort_unstable();
        for owner in owners {
            self.structural_context_interface(&owner)?;
        }
        Ok(())
    }

    pub(super) fn callable_context_names(
        &self,
        declaration: &verum_ast::FunctionDecl,
    ) -> Vec<String> {
        let mut names = Vec::new();
        for requirement in &declaration.contexts {
            if requirement.is_negative
                || requirement.condition.as_ref().is_some_and(|condition| {
                    !Self::evaluate_context_condition(condition, self.cfg_evaluator.config())
                })
            {
                continue;
            }
            let name = requirement.path.to_string();
            if let Some(group) = self.context_groups.get(&name) {
                names.extend(group.iter().cloned());
            } else {
                names.push(name);
            }
        }
        names
    }

    /// Resolve method types after every source declaration in the unit is registered.
    fn structural_context_interface(&mut self, owner: &str) -> CodegenResult<Option<TypeId>> {
        let declared_id = self.type_name_to_id.get(owner).copied();
        if let Some(id) = declared_id
            && self
                .type_by_id(id)
                .is_some_and(|descriptor| descriptor.structural_context_methods.is_some())
        {
            return Ok(Some(id));
        }
        let Some(declaration) = self.source_context_declarations.get(owner) else {
            return Ok(None);
        };
        let id = declared_id.ok_or_else(|| {
            CodegenError::internal(format!("missing descriptor for context {owner}"))
        })?;
        let position = self
            .types
            .iter()
            .position(|descriptor| descriptor.id == id)
            .ok_or_else(|| {
                CodegenError::internal(format!("missing interface for context {owner}"))
            })?;
        let declaration = declaration.clone();
        let module = owner.rsplit_once('.').map_or("", |(module, _)| module);
        let mut binders = std::collections::HashMap::new();
        for parameter in &declaration.generics {
            use verum_ast::ty::GenericParamKind::*;
            if let Type { name, .. } | Meta { name, .. } | Const { name, .. } = &parameter.kind {
                let id = u16::try_from(binders.len())
                    .map_err(|_| CodegenError::internal("too many context binders"))?;
                binders.insert(name.name.to_string(), id);
            }
        }
        let mut headers = List::new();
        let mut signatures = List::new();
        self.with_protocol_source_scope(Some(module.to_owned()), Default::default(), None, |cg| {
            for method in &declaration.methods {
                headers.push(
                    verum_ast::source_signature::capture_source_signature(method, true).map_err(
                        |message| {
                            CodegenError::with_span(
                                CodegenErrorKind::InvalidSourceSignature(message.to_string()),
                                method.span,
                            )
                        },
                    )?,
                );
                let mut signature = cg.protocol_member_signature(method, &binders)?;
                if let crate::types::TypeRef::Function { contexts, .. } = &mut signature {
                    for name in cg.callable_context_names(method) {
                        contexts.push(cg.declared_context_ref(&name)?);
                    }
                }
                signatures.push(signature);
            }
            Ok(())
        })?;
        let descriptor = &mut self.types[position];
        if descriptor.variants.len() != signatures.len() {
            return Err(CodegenError::internal(format!(
                "context {owner} lost its declared method order"
            )));
        }
        for (slot, signature) in descriptor.variants.iter_mut().zip(signatures) {
            slot.payload = Some(signature);
        }
        descriptor.structural_context_methods = Some(headers);
        Ok(Some(id))
    }

    pub(super) fn context_provision(
        &mut self,
        name: &str,
        value: &ProvidedValue,
        register: Reg,
    ) -> CodegenResult<Instruction> {
        let owner = self.declared_context_owner(name)?;
        let ctx_type = self.intern_string(&owner);
        let invalid = |reason: &str| {
            CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(format!(
                    "{reason} for structural provider of {owner}"
                )),
                value.span,
            )
        };
        let interface = self.structural_context_interface(&owner)?;
        let Some(selected) = &value.selected else {
            // Raw value contexts have no dispatch table. The checker
            // must resolve every method-bearing structural provider
            // before we can emit a usable binding, even in an inner scope.
            if interface
                .and_then(|id| self.type_by_id(id))
                .and_then(|descriptor| descriptor.structural_context_methods.as_ref())
                .is_some_and(|methods| !methods.is_empty())
            {
                return Err(invalid("missing checked method selection"));
            }
            return Ok(Instruction::CtxProvide {
                ctx_type,
                value: register,
                body_offset: 0,
            });
        };
        if selected.context.as_str() != owner || interface.is_none() {
            return Err(invalid("checked context declaration is missing"));
        }
        let receiver = self
            .resolve_signature_type_ref(&selected.receiver, &self.ctx.current_generic_param_ids)?;
        let declaration = self
            .type_name_to_id
            .get(&owner)
            .and_then(|id| self.type_by_id(*id))
            .and_then(|descriptor| descriptor.structural_context_methods.as_ref())
            .ok_or_else(|| invalid("missing context header"))?;
        if selected.methods.len() != declaration.len()
            || selected.methods.len() > crate::module::MAX_CONTEXT_METHODS
        {
            return Err(invalid("incomplete method table"));
        }
        let mut methods = List::new();
        for (slot, method) in declaration.iter().zip(&selected.methods) {
            if method.member != slot.name.name {
                return Err(invalid("member differs from context declaration"));
            }
            let mut candidates =
                self.declared_callable_descriptors
                    .iter()
                    .filter_map(|(id, descriptor)| {
                        let origin = descriptor
                            .origin_module
                            .and_then(|id| self.ctx.strings.get(id.0 as usize))?;
                        let signature = descriptor.source_signature.as_ref()?;
                        (origin.as_str() == method.owner.as_str()
                            && signature.is_method()
                            && signature.name.name == method.member
                            && signature.span.start == method.span.start
                            && signature.span.end == method.span.end)
                            .then_some(FunctionId(id.0))
                    });
            let target = candidates
                .next()
                .ok_or_else(|| invalid("selected inherent declaration has no body descriptor"))?;
            if candidates.next().is_some() {
                return Err(invalid("selected inherent declaration is ambiguous"));
            }
            methods.push(target);
        }
        Ok(Instruction::ProvideContextMethods {
            ctx_type,
            value: register,
            body_offset: 0,
            receiver,
            methods,
        })
    }

    pub(super) fn compile_context_member_call(
        &mut self,
        owner: &str,
        member: &str,
        arguments: &[verum_ast::Expr],
    ) -> CodegenResult<Reg> {
        let count = u8::try_from(arguments.len())
            .map_err(|_| CodegenError::internal("context call exceeds the bytecode argument limit"))?;
        let ctx_type = self.context_operand(owner)?;
        let receiver = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::CtxGet { dst: receiver, ctx_type });

        // Each argument can allocate or recycle temporaries while evaluating.
        // Reserve the entire encoded range before evaluating the first one.
        let start = if count == 0 { Reg(0) } else { self.ctx.registers.alloc_fresh() };
        for _ in 1..count {
            self.ctx.registers.alloc_fresh();
        }
        let range = RegRange::new(start, count);
        for (dst, argument) in range.iter().zip(arguments) {
            let src = self.compile_expr(argument)?.or_internal("context method argument has no value")?;
            self.ctx.emit(Instruction::Mov { dst, src });
            self.ctx.free_temp(src);
        }

        let result = self.ctx.alloc_temp();
        self.emit_context_member(owner, member, result, receiver, range)?;
        self.ctx.free_temp(receiver);
        for register in range.iter() {
            self.ctx.free_temp(register);
        }
        Ok(result)
    }

    // A context protocol uses dynamic dispatch, but its result still belongs
    // to the declared protocol. In particular a transparent scalar returned by
    // value needs a real borrow before it can be used as an &self receiver.
    pub(super) fn context_protocol_result(
        &self,
        owner: &str,
        member: &str,
        arity: usize,
    ) -> Option<crate::types::TypeRef> {
        let id = *self.type_name_to_id.get(owner)?;
        let interface = self.type_by_id(id)?;
        if interface.kind != crate::types::TypeKind::Protocol
            || self.type_declaration_identity(interface)?.as_str() != owner
        {
            return None;
        }
        let mut members = interface.variants.iter().filter(|slot| {
            self.ctx.strings.get(slot.name.0 as usize).is_some_and(|name| name == member)
        });
        let slot = members.next()?;
        if members.next().is_some()
            || slot.method_dispatch?.receiver != verum_ast::method_dispatch::ReceiverKind::None
        {
            return None;
        }
        match slot.payload.as_ref()? {
            crate::types::TypeRef::Function { is_async: false, params, return_type, .. }
                if params.len() == arity && !return_type.is_generic() =>
            {
                Some((**return_type).clone())
            }
            _ => None,
        }
    }

    fn emit_context_member(
        &mut self,
        name: &str,
        member: &str,
        dst: Reg,
        receiver: Reg,
        args: RegRange,
    ) -> CodegenResult<()> {
        let owner = self.declared_context_owner(name)?;
        let instruction = if let Some(id) = self.structural_context_interface(&owner)? {
            let position = self
                .type_by_id(id)
                .and_then(|descriptor| descriptor.structural_context_methods.as_ref())
                .and_then(|methods| {
                    methods
                        .iter()
                        .position(|method| method.name.as_str() == member)
                })
                .and_then(|index| u16::try_from(index).ok())
                .ok_or_else(|| {
                    CodegenError::internal(format!("no declared context member {owner}.{member}"))
                })?;
            if let Some(span) = self.ctx.selected_call_result_span {
                let result = self
                    .type_by_id(id)
                    .and_then(|context| context.variants.get(usize::from(position)))
                    .and_then(|slot| slot.payload.as_ref())
                    .and_then(|signature| match signature {
                        crate::types::TypeRef::Function {
                            is_async: false,
                            return_type,
                            ..
                        } if !return_type.is_generic() => Some((**return_type).clone()),
                        _ => None,
                    });
                self.ctx.declared_result_types.insert(span, result);
            }
            Instruction::CallContextMethod {
                dst,
                receiver,
                ctx_type: self.intern_string(&owner),
                member: position,
                args,
            }
        } else {
            let selector = match self.context_protocol_result(&owner, member, args.count as usize) {
                Some(result) => {
                    if let Some(span) = self.ctx.selected_call_result_span {
                        self.ctx.declared_result_types.insert(span, Some(result));
                    }
                    owner.as_str()
                }
                None => name,
            };
            Instruction::CallM {
                dst,
                receiver,
                method_id: self.intern_string(&format!("dyn:{selector}.{member}")),
                args,
            }
        };
        self.ctx.emit(instruction);
        Ok(())
    }
}
