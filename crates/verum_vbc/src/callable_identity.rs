//! Source callable ownership, independent of linkage names and bytecode bases.
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_common::{Map, Text};

/// Linked images normally store functions in consecutive ID order. Prove that
/// property from all descriptors before using the slice as its own index.
/// Unlinked, sparse and reordered tables still use their absolute IDs.
enum CallableIndex<'a> {
    Consecutive {
        first: u32,
        functions: &'a [FunctionDescriptor],
    },
    Sparse(Map<u32, &'a FunctionDescriptor>),
}

impl<'a> CallableIndex<'a> {
    fn new(functions: &'a [FunctionDescriptor]) -> Result<Self, Text> {
        let first = functions.first().map_or(0, |function| function.id.0);
        if functions.iter().enumerate().all(|(slot, function)| {
            function.id.0.checked_sub(first).map(|id| id as usize) == Some(slot)
        }) {
            return Ok(Self::Consecutive { first, functions });
        }

        let mut by_id = Map::new();
        for function in functions {
            if let Some(previous) = by_id.insert(function.id.0, function)
                && (previous.declaration_identity.is_some() || function.declaration_identity.is_some())
            {
                return Err("duplicate callable ID in declaration graph".into());
            }
        }
        Ok(Self::Sparse(by_id))
    }

    fn get(&self, id: FunctionId) -> Option<&'a FunctionDescriptor> {
        match self {
            Self::Consecutive { first, functions } => functions.get(id.0.checked_sub(*first)? as usize),
            Self::Sparse(by_id) => by_id.get(&id.0).copied(),
        }
    }
}

/// Validate the typed lexical graph. Legacy descriptors without this carrier do
/// not acquire source identity from their linkage spelling. Parent IDs are
/// absolute IDs in the containing module, never relative to `func_id_base`.
pub fn validate_module(module: &VbcModule) -> Result<(), Text> {
    // Only construct `pure_outputs` (which re-parses archived type spellings)
    // when at least one function retains a `source_signature` to validate
    // against it. Runtime-stripped script-cache modules carry no source
    // signatures and skip this work in O(1).
    let need_pure_outputs = module
        .functions
        .iter()
        .any(|f| f.source_signature.is_some());
    let mut pure_outputs =
        verum_ast::source_signature::NominalPureOutputs::new(&module.declaration_type_bindings, false);
    if need_pure_outputs {
        for descriptor in &module.types {
            let owner = crate::module::declaration_origin(&module.name, descriptor.origin_module, |id| module.strings.get(id))?;
            if let Some(declaration) = &descriptor.source_declaration {
                let key = verum_common::qualified_name::qualify_module_name(owner, declaration.name.as_str());
                pure_outputs.add(key, declaration);
            } else {
                use crate::types::{TypeKind, TypeRef};
                let Some(name) = module.strings.get(descriptor.name) else { continue; };
                let mut fields = verum_common::List::new();
                let mut complete = true;
                let mut add = |source: Option<&str>, storage: Option<&TypeRef>| {
                    // Generic arguments have already been visited at the application.
                    if matches!(storage, Some(TypeRef::Generic(_))) { return; }
                    let recovered;
                    let spelling = match source.filter(|s| !s.is_empty()) {
                        Some(source) => source,
                        None => {
                            let Some(ty) = storage else { complete = false; return; };
                            recovered = module.display_type_ref(ty);
                            &recovered
                        }
                    };
                    match verum_fast_parser::FastParser::new().parse_descriptor_type_str(spelling, verum_ast::FileId::new(0)) {
                        Ok(ty) => fields.push(ty),
                        Err(_) => complete = false,
                    }
                };
                match descriptor.kind {
                    TypeKind::Alias => add(descriptor.alias_target_name.and_then(|id| module.strings.get(id)), descriptor.alias_target.as_ref()),
                    TypeKind::Sum => {
                        for variant in &descriptor.variants {
                            if variant.fields.is_empty() && variant.kind != crate::types::VariantKind::Unit { add(None, variant.payload.as_ref()); }
                            for field in &variant.fields {
                                add(module.strings.get(field.type_name), field.declaration_type.as_ref().or(Some(&field.type_ref)));
                            }
                        }
                    }
                    _ => continue,
                }
                pure_outputs.add_archived_storage(verum_common::qualified_name::qualify_module_name(owner, name), fields,
                    descriptor.type_params.iter().filter_map(|p| module.strings.get(p.name).map(Text::from)).collect(), complete);
            }
        }
    }
    let functions = CallableIndex::new(&module.functions)?;
    for function in &module.functions {
        if function.optimization_hints.is_pure && !function.source_signature.as_ref().is_some_and(|signature|
            signature.is_pure && verum_ast::source_signature::pure_write_evidence(signature)
                == Some(verum_ast::source_signature::PureWriteEvidence::Body)) {
            return Err("a pure optimization hint lacks checked pure write evidence; rebuild from source".into());
        }
        if let Some(signature) = function.source_signature.as_deref() {
            let parent_type = function.parent_type.and_then(|id| module.get_type(id));
            let abstract_requirement = parent_type
                .and_then(|ty| ty.source_declaration.as_ref())
                .is_some_and(|ty| {
                    use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};
                    let (TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body)) = &ty.body else { return false; };
                    !body.declared_default_methods.contains(&signature.name.name) && body.items.iter().any(|item|
                        matches!(&item.kind, ProtocolItemKind::Function { decl, .. } if decl == signature))
                });
            verum_ast::source_signature::check_pure_write_evidence(signature, abstract_requirement)?;
            let receiver = || {
                let ty = parent_type?;
                let owner = crate::module::declaration_origin(&module.name, ty.origin_module, |id| module.strings.get(id)).ok()?;
                Some(verum_common::qualified_name::qualify_module_name(owner, module.strings.get(ty.name)?))
            };
            pure_outputs.check_with_receiver(declaring_module(module, function)?, signature, receiver, abstract_requirement)?;
        }
        let Some(identity) = &function.declaration_identity else { continue; };
        let signature = function.source_signature.as_ref()
            .ok_or_else(|| Text::from("callable declaration identity has no source signature"))?;
        let name = module.strings.get(identity.source_name)
            .ok_or_else(|| Text::from("callable declaration identity has invalid source name"))?;
        if name != signature.name.name.as_str() || name.is_empty()
            || signature.params.len() != function.params.len()
        {
            return Err("callable declaration identity disagrees with source signature".into());
        }
        let owner = declaring_module(module, function)?;
        let mut parent = identity.lexical_parent;
        let mut depth = 0;
        while let Some(id) = parent {
            depth += 1;
            if depth > 128 || id == function.id {
                return Err("cyclic or excessive callable lexical scope".into());
            }
            let ancestor = functions.get(id)
                .ok_or_else(|| Text::from("dangling callable lexical parent"))?;
            if declaring_module(module, ancestor)? != owner {
                return Err("callable lexical parent belongs to another source module".into());
            }
            let ancestor_identity = ancestor.declaration_identity.as_ref()
                .ok_or_else(|| Text::from("callable lexical parent has no declaration identity"))?;
            if ancestor.source_signature.is_none() {
                return Err("callable lexical parent has no source signature".into());
            }
            parent = ancestor_identity.lexical_parent;
        }
    }
    Ok(())
}

pub(crate) fn declaring_module<'a>(module: &'a VbcModule, function: &FunctionDescriptor) -> Result<&'a str, Text> {
    // Only an absent origin inherits the containing archive entry.
    match function.origin_module {
        None => Ok(module.name.as_str()),
        origin => crate::module::declaration_origin(&module.name, origin, |id| module.strings.get(id)),
    }
}
