//! Source declaration interfaces for bootstrap dependencies whose bodies are not
//! compiled yet. Each interface owns its type IDs; the normal dependency importer
//! remaps them. These modules contain no executable function implementations.
use super::{CodegenResult, FunctionInfo, VbcCodegen};
use crate::module::{ParamDescriptor, VbcFunction, VbcModule};
use crate::types::{StringId, TypeId, TypeParamDescriptor, TypeRef};
use verum_ast::{FunctionDecl, FunctionParamKind, Module};
use verum_common::List;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParameterAbi {
    Lowered,
    FixedOpcode,
    RuntimeForward,
}

impl VbcCodegen {
    // Classify once per callable. Both declaration capture and body emission
    // must agree on the boundary used for each parameter.
    pub(super) fn parameter_abi(&self, source: &FunctionDecl, info: &FunctionInfo) -> ParameterAbi {
        if source.body.is_none()
            && self.extract_intrinsic_name(source)
                .is_some_and(|name| crate::intrinsics::lookup_intrinsic(&name).is_none())
        {
            ParameterAbi::RuntimeForward
        } else if info.intrinsic_name.as_deref()
            .and_then(crate::intrinsics::lookup_intrinsic)
            .is_some_and(|entry| entry.intrinsic.opcode_signature().is_some())
        {
            ParameterAbi::FixedOpcode
        } else {
            ParameterAbi::Lowered
        }
    }

    /// Collect source signatures and nominal layouts without lowering bodies or
    /// global initializers. Import this metadata through the same scoped-ID path
    /// as already compiled dependencies; never merge it as executable bytecode.
    pub fn collect_declaration_interface(
        &mut self,
        sources: &[&Module],
    ) -> CodegenResult<VbcModule> {
        let parent = self.config.module_name.clone();
        let owned: Vec<_> = sources.iter().map(|module| (parent.as_str(), *module)).collect();
        self.collect_owned_declaration_interface(&owned)
    }

    /// Elaborate a whole declaration graph after claiming all source-owned
    /// nominal identities. A parent supplies context for short or absent module
    /// headers; it is never substituted for an explicit qualified source owner.
    pub fn collect_owned_declaration_interface(
        &mut self,
        sources: &[(&str, &Module)],
    ) -> CodegenResult<VbcModule> {
        self.collect_owned_declaration_interface_with_blankets(sources, false)
    }

    /// Elaborate a whole declaration graph with explicit control over whether
    /// blanket protocol rows & default-method declarations are materialized
    /// into the interface (enabled for frozen parallel stdlib bootstrap, T5581).
    pub fn collect_owned_declaration_interface_with_blankets(
        &mut self,
        sources: &[(&str, &Module)],
        include_blankets: bool,
    ) -> CodegenResult<VbcModule> {
        self.collecting_declaration_interface = true;
        let collected = self
            .collect_owned_unit_declarations(sources)
            .and_then(|()| self.register_pending_default_methods(include_blankets));
        self.collecting_declaration_interface = false;
        collected?;
        let mut module = self.build_module()?;
        module.bytecode.clear();
        module.global_ctors.clear();
        for function in &mut module.functions {
            function.bytecode_offset = 0;
            function.bytecode_length = 0;
            function.value_uses = None;
        }
        Ok(module)
    }

    pub(super) fn resolve_callable_parent_type(
        &self,
        parent: Option<&str>,
        func_id: crate::module::FunctionId,
    ) -> Option<TypeId> {
        let name = parent?;
        match &self.current_impl_receiver {
            Some(receiver) => {
                let target = crate::receiver_methods::pointee(&receiver.ty);
                match target.structural_receiver_kind() {
                    Some(kind) => self
                        .declared_callable_descriptors
                        .get(&func_id)
                        .and_then(|declaration| declaration.parent_type)
                        .filter(|parent| {
                            self.type_by_id(*parent)
                                .and_then(|catalogue| catalogue.structural_method_kind())
                                == Some(kind)
                        })
                        .or_else(|| {
                            let owner = self
                                .ctx
                                .current_source_module
                                .as_deref()
                                .unwrap_or(&self.config.module_name);
                            self.nominal_type_id(&format!("{owner}.{name}"))
                                .or_else(|| self.nominal_type_id(name))
                                .filter(|parent| {
                                    self.type_by_id(*parent)
                                        .and_then(|catalogue| catalogue.structural_method_kind())
                                        == Some(kind)
                                })
                        }),
                    None => target.base_type_id(),
                }
            }
            None => self
                .type_name_to_id
                .get(name)
                .copied()
                .or_else(|| self.get_well_known_type_id(name))
                .or_else(|| {
                    let owner = self
                        .ctx
                        .current_source_module
                        .as_deref()
                        .unwrap_or(&self.config.module_name);
                    self.nominal_type_id(&format!("{owner}.{name}"))
                        .or_else(|| self.nominal_type_id(name))
                }),
        }
    }

    /// Unfold a transparent fixed-byte-array alias (`type Alias is [Byte; N]`)
    /// so VBC parameter and return descriptors carry `TypeRef::Array { U8, N }`
    /// for AOT `byte_borrows` and `packed_returns` contracts (T5575).
    fn expand_transparent_byte_array(&self, ty: TypeRef) -> TypeRef {
        let expanded = self.expand_declared_alias_while(ty.clone(), |d| {
            d.source_declaration.is_none()
                && !matches!(
                    d.resource_discipline,
                    verum_common::ResourceDiscipline::Affine
                        | verum_common::ResourceDiscipline::Linear
                )
        });
        match expanded {
            Some(ref e @ TypeRef::Array { ref element, length })
                if **element == TypeRef::Concrete(TypeId::U8) && length > 0 =>
            {
                e.clone()
            }
            _ => ty,
        }
    }

    pub(super) fn resolve_descriptor_param_type_ref(
        &self,
        param: &verum_ast::FunctionParam,
        func: &FunctionDecl,
        render_generic_param_map: &std::collections::HashMap<String, u16>,
        self_type_ref: &TypeRef,
        abi: ParameterAbi,
    ) -> CodegenResult<TypeRef> {
        use crate::types::{CbgrTier, Mutability};
        match &param.kind {
            FunctionParamKind::Regular { ty, .. }
                if abi == ParameterAbi::FixedOpcode
                    || (abi == ParameterAbi::RuntimeForward
                        && crate::intrinsics::runtime_forward_borrow(param).is_some()) =>
            {
                self.resolve_signature_type_ref(ty, render_generic_param_map)
            }
            FunctionParamKind::Regular { ty, .. } => {
                let resolved = self.resolve_field_type_ref(ty, render_generic_param_map)?;
                let resolved = self.substitute_fn_bound_for_generic(
                    resolved,
                    ty,
                    func,
                    render_generic_param_map,
                )?;
                let resolved = self.expand_transparent_byte_array(resolved);
                let should_wrap_ref =
                    if matches!(&ty.kind, verum_ast::ty::TypeKind::Reference { .. }) {
                        match &resolved {
                            TypeRef::Concrete(tid) => matches!(
                                *tid,
                                TypeId::INT
                                    | TypeId::FLOAT
                                    | TypeId::BOOL
                                    | TypeId::U8
                                    | TypeId::I8
                                    | TypeId::U16
                                    | TypeId::I16
                                    | TypeId::U32
                                    | TypeId::I32
                                    | TypeId::U64
                                    | TypeId::F32
                            ),
                            TypeRef::Generic(_) => true,
                            _ => false,
                        }
                    } else {
                        false
                    };
                Ok(if should_wrap_ref {
                    TypeRef::reference(resolved, Mutability::Immutable, CbgrTier::default())
                } else {
                    resolved
                })
            }
            FunctionParamKind::SelfRef | FunctionParamKind::SelfRefMut => Ok(TypeRef::Reference {
                inner: Box::new(self_type_ref.clone()),
                mutability: if matches!(param.kind, FunctionParamKind::SelfRefMut) {
                    Mutability::Mutable
                } else {
                    Mutability::Immutable
                },
                tier: CbgrTier::Tier0,
            }),
            FunctionParamKind::SelfRefChecked | FunctionParamKind::SelfRefCheckedMut => {
                Ok(TypeRef::Reference {
                    inner: Box::new(self_type_ref.clone()),
                    mutability: if matches!(param.kind, FunctionParamKind::SelfRefCheckedMut) {
                        Mutability::Mutable
                    } else {
                        Mutability::Immutable
                    },
                    tier: CbgrTier::Tier1,
                })
            }
            FunctionParamKind::SelfRefUnsafe | FunctionParamKind::SelfRefUnsafeMut => {
                Ok(TypeRef::Reference {
                    inner: Box::new(self_type_ref.clone()),
                    mutability: if matches!(param.kind, FunctionParamKind::SelfRefUnsafeMut) {
                        Mutability::Mutable
                    } else {
                        Mutability::Immutable
                    },
                    tier: CbgrTier::Tier2,
                })
            }
            FunctionParamKind::SelfValue
            | FunctionParamKind::SelfValueMut
            | FunctionParamKind::SelfOwn
            | FunctionParamKind::SelfOwnMut => Ok(self_type_ref.clone()),
        }
    }

    pub(super) fn resolve_descriptor_param_type_name(
        &mut self,
        param: &verum_ast::FunctionParam,
    ) -> StringId {
        match &param.kind {
            FunctionParamKind::Regular { ty, .. } => self
                .extract_type_name_at(ty, false)
                .map(|n| StringId(self.intern_string(&n)))
                .unwrap_or(StringId::EMPTY),
            kind => kind
                .receiver_type_spelling()
                .map(|ty| StringId(self.intern_string(ty)))
                .unwrap_or(StringId::EMPTY),
        }
    }

    pub(super) fn resolve_descriptor_return_type(
        &self,
        func: &FunctionDecl,
        render_generic_param_map: &std::collections::HashMap<String, u16>,
        intrinsic_name: Option<&str>,
        semantic_return: Option<&TypeRef>,
        fallback: Option<&TypeRef>,
    ) -> CodegenResult<TypeRef> {
        let resolved = if let verum_common::Maybe::Some(ref ret_ty_ast) = func.return_type {
            self.resolve_callable_result_type(ret_ty_ast, render_generic_param_map, intrinsic_name)?
        } else if let Some(result) = semantic_return {
            result.clone()
        } else if let Some(ret_type) = fallback {
            ret_type.clone()
        } else {
            TypeRef::Concrete(TypeId::UNIT)
        };
        Ok(self.expand_transparent_byte_array(resolved))
    }

    pub(super) fn capture_declaration_interface(
        &mut self,
        source: &FunctionDecl,
        source_signature: Option<FunctionDecl>,
        info: &FunctionInfo,
        name: &str,
        parent: Option<&str>,
        dense: &std::collections::HashMap<String, u16>,
        shadow: &std::collections::HashMap<String, u16>,
    ) -> CodegenResult<()> {
        self.claim_callable_generic_roster(info.id, source, parent, dense, shadow)?;
        let mut scope = dense.clone();
        scope.extend(shadow.clone());
        let name_id = StringId(self.intern_string(name));
        let mut descriptor = self.new_fn_descriptor(name_id);
        descriptor.source_signature = self.retain_callable_owner_signature(
            source, source_signature, parent, dense,
        )?;
        descriptor.id = info.id;
        descriptor.declaration_identity = Some(crate::module::CallableDeclarationIdentity {
            source_name: StringId(self.intern_string(source.name.name.as_str())),
            lexical_parent: self.current_source_callable_parent,
        });
        descriptor.has_source_body = info.has_source_body;
        descriptor.source_definition = self.callable_source_definition(source, self.current_source_callable_parent)?;
        descriptor.source_receiver = parent.and(self.current_impl_receiver.as_ref()).filter(|receiver| receiver.semantic).map(|receiver| receiver.ty.clone());
        let saved_impl = if let Some(parent_name) = parent {
            Some(self.ctx.current_impl_type_name.replace(parent_name.to_owned()))
        } else {
            None
        };
        let result = (|| -> CodegenResult<()> {
            descriptor.parent_type = self.resolve_callable_parent_type(parent, info.id);
            descriptor.type_params = self.declared_callable_type_parameters(source, dense, shadow)?;
            descriptor.is_generic = !descriptor.type_params.is_empty();
            descriptor.explicit_type_param_ids = Self::explicit_generic_param_ids(source, dense, shadow);
            let declared_ids: List<_> = descriptor.type_params.iter().map(|p| p.id).collect();
            descriptor.return_type_name = info
                .return_type_name
                .as_ref()
                .map(|name| StringId(self.intern_string(name)));
            descriptor.semantic_return = self.source_semantic_result(source, &scope, &declared_ids);
            descriptor.return_type = self.resolve_descriptor_return_type(
                source,
                &scope,
                info.intrinsic_name.as_deref(),
                descriptor.semantic_return.as_ref(),
                info.return_type.as_ref(),
            )?;
            let semantic = self
                .ctx
                .semantic_fn_params
                .get(&info.id)
                .cloned()
                .unwrap_or_else(|| (0..source.params.len()).map(|_| None).collect());
            descriptor.semantic_params = Some(semantic);
            let parent_tid: TypeId = parent
                .and_then(|n| self.type_name_to_id.get(n).copied())
                .or_else(|| parent.and_then(|n| self.get_well_known_type_id(n)))
                .unwrap_or(TypeId::UNIT);
            let self_type_ref = self
                .impl_self_type_ref(dense)
                .unwrap_or(TypeRef::Concrete(parent_tid));
            let parameter_abi = self.parameter_abi(source, info);
            for (index, parameter) in source.params.iter().enumerate() {
                let type_ref = self.resolve_descriptor_param_type_ref(
                    parameter,
                    source,
                    &scope,
                    &self_type_ref,
                    parameter_abi,
                )?;
                let semantic_ty = descriptor
                    .semantic_params
                    .as_ref()
                    .and_then(|params| params.get(index))
                    .and_then(Option::as_ref);
                let default = self.param_default_const_id(parameter, semantic_ty, &type_ref)?;
                let type_name = self.resolve_descriptor_param_type_name(parameter);
                descriptor.params.push(ParamDescriptor {
                    name: StringId(self.intern_string(&info.param_names[index])),
                    type_ref,
                    type_name,
                    default,
                    is_mut: self
                        .extract_param_name_and_mutable(parameter)
                        .is_some_and(|(_, mutable)| mutable),
                    ..Default::default()
                });
            }
            Ok(())
        })();
        if let Some(previous) = saved_impl {
            self.ctx.current_impl_type_name = previous;
        }
        result?;
        descriptor.is_generator = info.is_generator;
        if info.is_generator {
            descriptor.properties |= crate::types::PropertySet::GENERATOR;
            descriptor.yield_type = info.yield_type.clone();
        }
        if parent.is_none() {
            descriptor.visibility = if matches!(source.visibility, verum_ast::Visibility::Public) {
                crate::types::Visibility::Public
            } else { crate::types::Visibility::Private };
        }
        descriptor.optimization_hints = self.extract_optimization_hints(source);
        descriptor.is_test = self.propagate_test_attr && source.attributes.iter().any(|attribute| attribute.is_named("test"));
        descriptor.is_gpu_only = source.attributes.iter().any(verum_ast::Attribute::targets_gpu);
        if info.is_async { descriptor.properties |= crate::types::PropertySet::ASYNC; }
        descriptor.intrinsic_name = info.intrinsic_name.as_ref().map(|name| StringId(self.intern_string(name)));
        for context in &info.contexts {
            descriptor.contexts.push(self.declared_context_ref(context)?);
        }
        let default_owner = self
            .ctx
            .current_source_module
            .clone()
            .or_else(|| (!self.config.module_name.is_empty()).then(|| self.config.module_name.clone()));
        self.declared_callable_defaults.insert(
            info.id,
            super::default_arguments::DeclaredDefaultScope {
                owner_module: default_owner,
                callable_parent: self.current_source_callable_parent,
                lexical_constants: self.lexical_constant_scopes.clone(),
                impl_receiver: self.current_impl_receiver.clone(),
                impl_type_name: parent
                    .map(str::to_owned)
                    .or_else(|| self.ctx.current_impl_type_name.clone()),
                source_substitution: self.current_source_substitution.clone(),
                defaults: source
                    .params
                    .iter()
                    .map(|parameter| match &parameter.kind {
                        FunctionParamKind::Regular { default_value, .. } => default_value.clone(),
                        _ => None,
                    })
                    .collect(),
            },
        );
        let source_span = if self.current_deferred_impl.is_some()
            && self
                .ctx
                .lexical_source_module
                .as_deref()
                .is_some_and(|owner| !self.unit_module_paths.contains(owner))
        {
            None
        } else {
            [source.name.span, source.span]
                .into_iter()
                .find(|span| !span.is_dummy() && !span.is_empty())
        };
        self.retain_declared_callable(descriptor.clone(), source_span)?;
        if self.collecting_declaration_interface {
            self.push_function_dedup(VbcFunction::new(descriptor, List::new().into()));
        }
        Ok(())
    }

    /// The interface and executable descriptor share the same layered ABI slots.
    pub(super) fn declared_callable_type_parameters(
        &mut self, func: &FunctionDecl,
        method_generic_param_map: &std::collections::HashMap<String, u16>,
        method_shadow_band: &std::collections::HashMap<String, u16>,
    ) -> CodegenResult<smallvec::SmallVec<[TypeParamDescriptor; 2]>> {
        let mut parameters = smallvec::SmallVec::new();
        let mut render_generic_param_map = method_generic_param_map.clone();
        render_generic_param_map.extend(method_shadow_band.clone());
            // Include the SHADOWED impl slots (layered-map): the map
            // keeps only the winner per name, but the descriptor's
            // pid-vector must stay dense — a hole at the displaced
            // impl pid would desync mono's by-entry binding.
            let mut pid_ordered: Vec<(String, u16)> = method_generic_param_map
                .iter()
                .map(|(n, pid)| (n.clone(), *pid))
                // VARIANT C: band entries are published AFTER the dense
                // vector (sort puts 0x8000+ last) so the typechecker's
                // scheme birth sees the method generic's DECLARED name
                // and the `__generic_{0x8000+k}` placeholders in bound
                // strings resolve; dense consumers (mono by-entry
                // binding, positional carries) filter the band range.
                .chain(method_shadow_band.iter().map(|(n, pid)| (n.clone(), *pid)))
                .collect();
            pid_ordered.sort_unstable_by_key(|(_, pid)| *pid);
            // FN-BOUND-CARRY (T0701): serialise each generic's
            // Function-typed bound (`F: fn(I.Item) -> B`) into
            // `type_bounds`.  An impl-level existential (`B` in
            // `implement<I, B, F: fn(I.Item) -> B>` — in the impl list
            // but NOT in the for-type args) is determined ONLY through
            // a sibling's fn-bound; without this carry the reader's
            // scheme leaves it a forever-free var (`m.next()` judged
            // `Some(_)` E404 while the receiver was fully concrete).
            // Method-level (incl. band) bounds render in the METHOD
            // scope; impl-level bounds render in the DENSE scope —
            // same layering as the signature rendering above.
            let fn_bound_for = |gname: &str,
                                is_method_level: bool,
                                name_is_banded: bool|
             -> CodegenResult<Option<TypeRef>> {
                use verum_ast::ty::{GenericParamKind, TypeBoundKind, TypeKind, WhereClause, WherePredicateKind};
                let probe_bounds = |bounds: &verum_common::List<verum_ast::ty::TypeBound>|
                 -> Option<verum_ast::ty::Type> {
                    for b in bounds.iter() {
                        let TypeBoundKind::Callable(bound_ty) = &b.kind else { continue };
                        if matches!(
                            bound_ty.kind.callable_form(),
                            TypeKind::Function { .. } | TypeKind::Rank2Function { .. }
                        ) {
                            return Some(bound_ty.clone());
                        }
                    }
                    None
                };
                let probe = |gps: &verum_common::List<verum_ast::ty::GenericParam>|
                 -> Option<verum_ast::ty::Type> {
                    for gp in gps.iter() {
                        let (n, bounds) = match &gp.kind {
                            GenericParamKind::Type { name, bounds, .. } => {
                                (name.name.as_str(), bounds)
                            }
                            GenericParamKind::HigherKinded { name, bounds, .. } => {
                                (name.name.as_str(), bounds)
                            }
                            GenericParamKind::KindAnnotated { name, bounds, .. } => {
                                (name.name.as_str(), bounds)
                            }
                            _ => continue,
                        };
                        if n != gname {
                            continue;
                        }
                        if let Some(found) = probe_bounds(bounds) {
                            return Some(found);
                        }
                    }
                    None
                };
                let probe_where = |clause: Option<&WhereClause>|
                 -> Option<verum_ast::ty::Type> {
                    let clause = clause?;
                    for pred in clause.predicates.iter() {
                        let WherePredicateKind::Type { ty, bounds } = &pred.kind else { continue };
                        let TypeKind::Path(path) = &ty.kind else { continue };
                        if path.as_ident().is_some_and(|ident| ident.name.as_str() == gname)
                            && let Some(found) = probe_bounds(bounds)
                        {
                            return Some(found);
                        }
                    }
                    None
                };
                let ast_bound = if is_method_level {
                    probe(&func.generics).or_else(|| probe_where(func.generic_where_clause.as_ref()))
                } else if name_is_banded {
                    // T0701 (inspect leg): the dense slot of a
                    // COLLIDING name must never read the method's
                    // bound — with no impl-scope generics in reach
                    // (materialised protocol default methods) it
                    // carries NO bound rather than the wrong one.
                    self.current_impl_ast_generics
                        .as_ref()
                        .and_then(|gps| probe(gps))
                        .or_else(|| probe_where(self.current_impl_where_clause.as_ref()))
                } else {
                    self.current_impl_ast_generics
                        .as_ref()
                        .and_then(|gps| probe(gps))
                        .or_else(|| probe_where(self.current_impl_where_clause.as_ref()))
                        .or_else(|| probe(&func.generics))
                        .or_else(|| probe_where(func.generic_where_clause.as_ref()))
                };
                ast_bound.map(|ty| {
                    let map = if is_method_level {
                        &render_generic_param_map
                    } else {
                        &method_generic_param_map
                    };
                    self.resolve_signature_type_ref(&ty, map)
                }).transpose()
            };
            let fn_own_names: std::collections::HashSet<String> = func
                .generics
                .iter()
                .filter_map(|gp| match &gp.kind {
                    verum_ast::ty::GenericParamKind::Type { name, .. }
                    | verum_ast::ty::GenericParamKind::HigherKinded { name, .. } => {
                        Some(name.name.to_string())
                    }
                    _ => None,
                })
                .collect();
            // Two phases: bound rendering borrows `self` immutably
            // (resolve_field_type_ref), interning needs `&mut self`.
            // T0701 (inspect leg): a DENSE pid whose name has a shadow-band
            // twin is the IMPL-level param BY CONSTRUCTION — the band exists
            // exactly because the method redeclared the name.  The bare
            // `fn_own_names.contains` test marked impl-F#1 method-level too,
            // so BOTH F slots serialised the METHOD's `fn(..) -> B` bound;
            // the extraction rule then pulled B from the RECEIVER'S stored
            // impl-F value (`inspect`'s `fn(&Item) -> Unit` closure) and
            // every `.inspect(..).map(|x| ..)` failed "expected Unit".
            let banded_names: std::collections::HashSet<&str> = method_shadow_band
                .iter()
                .map(|(n, _)| n.as_str())
                .collect();
            let rendered: Vec<(String, u16, Option<TypeRef>)> = pid_ordered
                .into_iter()
                .map(|(gname, pid)| {
                    let name_is_banded = banded_names.contains(gname.as_str());
                    let is_method_level = pid >= 0x8000
                        || (fn_own_names.contains(&gname) && !name_is_banded);
                    let tb = fn_bound_for(&gname, is_method_level, name_is_banded)?;
                    Ok((gname, pid, tb))
                })
                .collect::<CodegenResult<_>>()?;
            for (gname, pid, tb) in rendered {
                let mut type_bounds: smallvec::SmallVec<[TypeRef; 1]> =
                    smallvec::SmallVec::new();
                if let Some(tb) = tb {
                    type_bounds.push(tb);
                }
                let name_id = StringId(self.intern_string(&gname));
                parameters.push(crate::types::TypeParamDescriptor {
                        name: name_id,
                        id: crate::types::TypeParamId(pid),
                        bounds: smallvec::SmallVec::new(),
                        default: None,
                        variance: crate::types::Variance::Invariant,
                        type_bounds,
                    });
            }
        Ok(parameters)
    }
}
