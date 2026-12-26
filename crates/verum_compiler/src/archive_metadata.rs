//! T2-extended: VbcArchive → CoreMetadata converter (precompile-time).
//!
//! Pairs with [`archive_ctx_loader`](crate::archive_ctx_loader) to
//! complete the single-path archive-driven epic.  T1 +
//! `populate_types_from_archive` populate the VBC codegen ctx;
//! THIS module produces the [`verum_types::CoreMetadata`] that the
//! typecheck phase consumes via `TypeChecker::new_with_core`.
//!
//! # When this runs
//!
//! At PRECOMPILE time (`verum stdlib precompile`).  The output —
//! the [`CoreMetadata`] struct — is serialised to bincode and
//! written next to `runtime.vbca` so build.rs can embed both bytes
//! into the compiler binary.  At runtime the embedded bytes
//! deserialise once into `Arc<CoreMetadata>` and feed straight
//! into `self.stdlib_metadata` — no AST walking, no per-module
//! parse, no source-driven fallback.
//!
//! # Why CoreMetadata
//!
//! `pipeline/phases_orchestration.rs::phase_type_check` already
//! has two modes:
//!
//! ```text
//! match &self.stdlib_metadata {
//!     Some(metadata) => TypeChecker::new_with_core(metadata),
//!     None => TypeChecker::with_minimal_context(), // bootstrap only
//! }
//! ```
//!
//! When `stdlib_metadata` is `Some`, the AST-walking stdlib
//! registration block (lines 608-681 in phases_orchestration.rs)
//! is gated `is_none()` and entirely skipped.  Populating
//! `stdlib_metadata` from the archive therefore makes the
//! typecheck phase archive-driven by construction — no surgery
//! in `verum_types` required, just precompile-side data plumbing.

use indexmap::IndexSet;
use std::collections::HashMap;

use verum_common::{List, Map, Maybe, OrderedMap, Text};
use verum_types::core_metadata::{
    CoreMetadata, FieldDescriptor, FunctionDescriptor, GenericParam,
    ImplementationDescriptor, MethodSignature, ParamDescriptor, ProtocolDescriptor,
    TypeDescriptor, TypeDescriptorKind, VariantCase, VariantPayload,
};
use verum_vbc::archive::VbcArchive;
use verum_vbc::module::VbcModule;
use verum_vbc::types::{TypeKind, TypeParamDescriptor, TypeRef, VariantKind};

fn is_structural_method_owner(ty: &verum_vbc::types::TypeDescriptor, name: &str) -> bool {
    match ty.structural_method_kind() {
        Some(TypeKind::Slice) => name == "Slice",
        Some(TypeKind::Array) => name == "Array",
        Some(TypeKind::Tuple) => verum_ast::source_implementation::product_method_arity(name).is_some(),
        Some(TypeKind::Function) => verum_ast::source_implementation::function_method_arity(name).is_some(),
        _ => false,
    }
}

/// VBC uses the protocol's own table for `extends` edges. Such an edge
/// carries only a protocol ID. An actual implementation has its own header.
fn is_superprotocol_edge(
    target: &verum_vbc::types::TypeDescriptor,
    entry: &verum_vbc::types::ProtocolImpl,
) -> bool {
    target.kind == TypeKind::Protocol
        && entry.source_implementation.is_none()
        && entry.methods.is_empty()
        && entry.associated_types.is_empty()
        && entry.protocol_args_text.is_empty()
        && entry.type_param_fn_bounds.is_empty()
}

/// Bootstrap interfaces can omit function bodies. When an implementation
/// names a materialized source member, its ID must select that declaration,
/// including the receiver's specialization and lexical module.
fn validate_implementation_method_ids(module: &VbcModule) -> Result<verum_common::Set<u32>, Text> {
    use verum_ast::decl::ImplItemKind;
    let mut open_methods = verum_common::Set::new();
    let functions: HashMap<_, _> = module.functions.iter().map(|f| (f.id.0, f)).collect();
    for target in &module.types {
        for (is_open_blanket, implementation) in target
            .protocols
            .iter()
            .map(|entry| (false, entry))
            .chain(target.blanket_implementations.iter().map(|entry| (true, entry)))
            .filter(|(_, entry)| !entry.methods.is_empty())
        {
            let Some(source) = &implementation.source_implementation else { continue };
            let declaration = source.declaration_ref()?;
            let members: HashMap<_, _> = declaration.items.iter().filter_map(|item| match &item.kind {
                ImplItemKind::Function(method) => Some((&method.name.name, method)),
                _ => None,
            }).collect();
            let materialized_blanket = !is_open_blanket && source.blanket_receiver().is_some();
            for id in &implementation.methods {
                let Some(function) = functions.get(id) else { continue };
                let Some(signature) = function.source_signature.as_deref() else { continue };
                // A default supplied by the protocol has its own declaration.
                let Some(member) = members.get(&signature.name.name) else {
                    if materialized_blanket
                        && module.implementation_owns_method_receiver(target, implementation, function)
                    {
                        open_methods.insert(*id);
                    }
                    continue;
                };
                let owner = function.origin_module.and_then(|id| module.get_string(id)).unwrap_or(&module.name);
                // Materialized blanket methods are compiled in their trigger impl's
                // module and tied to `(trigger, blanket)` by the BLAKE3-hashed
                // `implementation_scope` carried on both `application` and `function`.
                let owner_matches = if materialized_blanket {
                    implementation.application.as_ref().is_some_and(|head| {
                        function.source_definition.and_then(|identity| identity.implementation_scope)
                            == Some(head.scope)
                    })
                } else {
                    owner == source.origin_module()
                };
                let owns_receiver = module.implementation_owns_method_receiver(target, implementation, function);
                let sig_matches = *member == signature;
                if !owns_receiver || !owner_matches || !sig_matches {
                    let target_name = module.get_string(target.name).unwrap_or("?");
                    let fn_name = module.get_string(function.name).unwrap_or("?");
                    return Err(format!(
                        "implementation signature for {} on its declared receiver disagrees with method ID {id} (module={}, target={}[{:?}], fn={}, parent={:?}, owner={}, source_owner={}, blanket={}, owns_receiver={}, owner_matches={}, sig_matches={})",
                        signature.name.name,
                        module.name,
                        target_name,
                        target.id,
                        fn_name,
                        function.parent_type,
                        owner,
                        source.origin_module(),
                        materialized_blanket,
                        owns_receiver,
                        owner_matches,
                        sig_matches,
                    ).into());
                }
                if (is_open_blanket && source.unconstrained_receiver().is_some()) || materialized_blanket {
                    open_methods.insert(*id);
                }
            }
        }
    }
    Ok(open_methods)
}

/// Executable ABI entries are not all module-level source declarations. These
/// roles are explicit producer carriers; linkage names and format versions
/// cannot establish that a missing source header had no call obligations.
/// Returns the set of validated non-declaration executable helper IDs that
/// must stay in the runtime archive without being published into `CoreMetadata`.
fn validate_callable_publication_authority(
    module: &VbcModule,
) -> Result<verum_common::Set<u32>, Text> {
    use verum_vbc::instruction::Instruction;

    let global_ctors: verum_common::Set<u32> =
        module.global_ctors.iter().map(|(id, _)| id.0).collect();

    // Scan module bytecode once to classify internal `Spawn` / `GenCreate`
    // synthetic helper targets and reject any function also reached by an
    // ordinary direct call or closure constructor.
    let mut spawn_targets: verum_common::Map<u32, Option<(usize, usize)>> = verum_common::Map::new();
    let mut gen_targets: verum_common::Map<u32, Option<usize>> = verum_common::Map::new();
    let mut direct_call_targets: verum_common::Set<u32> = verum_common::Set::new();
    fn record_arity<T: PartialEq>(
        map: &mut verum_common::Map<u32, Option<T>>,
        id: u32,
        arity: T,
    ) {
        map.entry(id)
            .and_modify(|slot| {
                if slot.as_ref() != Some(&arity) {
                    *slot = None;
                }
            })
            .or_insert(Some(arity));
    }
    for function in &module.functions {
        let decoded;
        let instrs = if let Some(body) = function.instructions.as_deref() {
            body
        } else if function.bytecode_length == 0 {
            &[]
        } else {
            let end = function
                .bytecode_offset
                .checked_add(function.bytecode_length)
                .ok_or_else(|| Text::from("function bytecode range overflows"))?;
            let bytes = module
                .bytecode
                .get(function.bytecode_offset as usize..end as usize)
                .ok_or_else(|| Text::from("function bytecode range out of bounds"))?;
            decoded = verum_vbc::bytecode::decode_instructions(bytes)
                .map_err(|err| Text::from(format!("failed to decode function bytecode: {err}")))?;
            decoded.as_slice()
        };
        for instr in instrs {
            match instr {
                Instruction::Spawn {
                    func_id,
                    lexical_types,
                    args,
                    ..
                } => {
                    record_arity(
                        &mut spawn_targets,
                        *func_id,
                        (usize::from(args.count), lexical_types.len()),
                    );
                }
                Instruction::GenCreate { func_id, args, .. } => {
                    record_arity(&mut gen_targets, *func_id, usize::from(args.count));
                }
                Instruction::Call { func_id, .. }
                | Instruction::TailCall { func_id, .. }
                | Instruction::CallG { func_id, .. }
                | Instruction::NewClosure { func_id, .. } => {
                    direct_call_targets.insert(*func_id);
                }
                Instruction::ProvideContextMethods { methods, .. } => {
                    for target in methods {
                        direct_call_targets.insert(target.0);
                    }
                }
                _ => {}
            }
        }
    }

    let mut non_exported_helpers = verum_common::Set::new();
    for function in &module.functions {
        let has_source = function.source_signature.is_some();
        let has_identity = function.declaration_identity.is_some();
        let is_closure = function.closure_capture_count.is_some();
        let is_global_ctor = global_ctors.contains(&function.id.0);
        let is_spawn_helper = !has_source
            && !has_identity
            && !is_closure
            && !function.is_const
            && !function.is_generator
            && function.parent_type.is_none()
            && !direct_call_targets.contains(&function.id.0)
            && spawn_targets.get(&function.id.0)
                == Some(&Some((function.params.len(), function.type_params.len())));
        let is_gen_helper = !has_source
            && !has_identity
            && !is_closure
            && !function.is_const
            && function.is_generator
            && function.parent_type.is_none()
            && function.type_params.is_empty()
            && !direct_call_targets.contains(&function.id.0)
            && gen_targets.get(&function.id.0) == Some(&Some(function.params.len()));
        let valid = if function.is_const {
            // Value initializers are registered as values, never callable
            // schemes. Generic value domains still need a source carrier.
            !has_source && !has_identity && !is_closure && !is_global_ctor
                && function.params.is_empty() && function.type_params.is_empty()
        } else if is_closure {
            // The generated closure ABI has an environment parameter. Its
            // body stays executable but is not a module source export.
            !has_source && !has_identity && !is_global_ctor && !function.params.is_empty()
        } else if is_global_ctor {
            // Static cell initializers run before `main` via `global_ctors`;
            // they are runtime startup entries, never module-callable exports.
            let ok = !has_source
                && !has_identity
                && !direct_call_targets.contains(&function.id.0)
                && function.parent_type.is_none()
                && function.params.is_empty()
                && function.type_params.is_empty();
            if ok {
                non_exported_helpers.insert(function.id.0);
            }
            ok
        } else if is_spawn_helper || is_gen_helper {
            // Internal bodies materialized exclusively for `spawn { ... }` or
            // generator comprehension expressions stay executable without
            // publishing a module-level declaration.
            non_exported_helpers.insert(function.id.0);
            true
        } else {
            has_source && has_identity
        };
        if !valid {
            let name = module.get_string(function.name).unwrap_or("<unnamed>");
            return Err(format!(
                "callable {name} lacks consistent declaration-owned source signature and identity or an explicit non-declaration role; rebuild the archive"
            ).into());
        }
    }
    Ok(non_exported_helpers)
}

fn type_ref_contains_qualified_projection(ty: &TypeRef) -> bool {
    let mut pending = verum_common::List::from_iter([ty]);
    let mut remaining = verum_vbc::types::MAX_TYPE_REF_NODES;
    while let Some(current) = pending.pop() {
        if remaining == 0 {
            return true;
        }
        remaining -= 1;
        if let TypeRef::AssociatedProjection { qualifier: Some(_), .. } = current {
            return true;
        }
        current.for_each_child(|child| pending.push(child));
    }
    false
}

fn protocol_declares_associated_type(protocol: &verum_vbc::types::TypeDescriptor, assoc: &str) -> bool {
    let Some(source) = &protocol.source_declaration else {
        return false;
    };
    let body = match &source.body {
        verum_ast::TypeDeclBody::Protocol(body) | verum_ast::TypeDeclBody::Coinductive(body) => body,
        _ => return false,
    };
    body.items.iter().any(|item| match &item.kind {
        verum_ast::decl::ProtocolItemKind::Type { name, .. } => name.as_str() == assoc,
        _ => false,
    })
}

fn protocol_hierarchy_declares_associated_type(
    root: verum_vbc::types::ProtocolId,
    qualifier: verum_vbc::types::ProtocolId,
    assoc: &str,
    protocols: &HashMap<verum_vbc::types::TypeId, &verum_vbc::types::TypeDescriptor>,
) -> bool {
    let mut queue = verum_common::List::from_iter([verum_vbc::types::TypeId(root.0)]);
    let mut visited = verum_common::Set::new();
    while let Some(id) = queue.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(desc) = protocols.get(&id).copied() else {
            continue;
        };
        if id.0 == qualifier.0 && protocol_declares_associated_type(desc, assoc) {
            return true;
        }
        for edge in &desc.protocols {
            if is_superprotocol_edge(desc, edge) {
                queue.push(verum_vbc::types::TypeId(edge.protocol.0));
            }
        }
    }
    false
}

fn validate_projection_metadata_carriers(module: &VbcModule) -> Result<(), Text> {
    fn contains(ty: &TypeRef, depth: usize, qualified_only: bool) -> bool {
        if depth > 128 { return true; }
        let nested = |ty: &TypeRef| contains(ty, depth + 1, qualified_only);
        match ty {
            TypeRef::AssociatedProjection { base, qualifier, args, .. } => qualifier.is_some()
                || (!qualified_only && !args.is_empty()) || nested(base) || args.iter().any(nested),
            TypeRef::Dynamic(object) => object.types().any(nested),
            TypeRef::Instantiated { args, .. } | TypeRef::Tuple(args) => args.iter().any(nested),
            TypeRef::Reference { inner, .. } | TypeRef::Slice(inner) | TypeRef::Array { element: inner, .. } => nested(inner),
            TypeRef::Function { params, return_type, .. } | TypeRef::Rank2Function { params, return_type, .. } => params.iter().any(nested) || nested(return_type),
            _ => false,
        }
    }
    let protocols: HashMap<_, _> = module
        .types
        .iter()
        .filter(|ty| ty.kind == TypeKind::Protocol)
        .map(|ty| (ty.id, ty))
        .collect();
    // Map each method FunctionId to the source-backed ProtocolImpl rows that
    // own it on its receiver type (including open protocol templates).
    let mut method_protocols: HashMap<u32, verum_common::List<(verum_vbc::types::TypeId, verum_vbc::types::ProtocolId)>> =
        HashMap::new();
    for descriptor in &module.types {
        for implementation in descriptor
            .protocols
            .iter()
            .chain(&descriptor.blanket_implementations)
            .filter(|entry| !is_superprotocol_edge(descriptor, entry))
        {
            if implementation.source_implementation.is_none() {
                continue;
            }
            for &method_id in &implementation.methods {
                if method_id != u32::MAX {
                    method_protocols
                        .entry(method_id)
                        .or_default()
                        .push((descriptor.id, implementation.protocol));
                }
            }
        }
    }
    let check_common = |ty: &TypeRef, has_source: bool| -> Result<(), Text> {
        let mut pending = verum_common::List::from_iter([ty]);
        let mut remaining = verum_vbc::types::MAX_TYPE_REF_NODES;
        while let Some(ty) = pending.pop() {
            if remaining == 0 {
                return Err(Text::from("metadata type resource limit exceeded"));
            }
            remaining -= 1;
            if let TypeRef::Dynamic(object) = ty
                && !has_source
                && (!object.bindings.is_empty()
                    || object.bounds.iter().any(|bound| !bound.args.is_empty()))
            {
                return Err(Text::from(
                    "applied dynamic contract lacks its declaration-owned source signature; publication refused",
                ));
            }
            ty.for_each_child(|child| pending.push(child));
        }
        Ok(())
    };
    let check = |ty: &TypeRef, has_source: bool| -> Result<(), Text> {
        check_common(ty, has_source)?;
        if contains(ty, 0, true) {
            Err(Text::from("qualified associated projection requires a typed metadata carrier; publication refused"))
        } else if !has_source && contains(ty, 0, false) {
            Err(Text::from("applied associated projection lacks its declaration-owned source signature; publication refused"))
        } else { Ok(()) }
    };
    let check_semantic_return = |function: &verum_vbc::FunctionDescriptor, ty: &TypeRef| -> Result<(), Text> {
        let has_source = function.source_signature.is_some();
        check_common(ty, has_source)?;
        if !has_source && contains(ty, 0, false) {
            return Err(Text::from("applied associated projection lacks its declaration-owned source signature; publication refused"));
        }
        if !contains(ty, 0, true) {
            return Ok(());
        }
        // T3352 `deferred_protocol_result` attaches the declaring protocol onto
        // `semantic_return` for materialized protocol default methods so VBC
        // specialization keeps exact associated-type ownership across archives.
        // CoreMetadata replays the declaration-owned `source_signature` directly,
        // so permit such qualifiers only when backed by both `source_signature`
        // and a matching protocol implementation slot whose hierarchy declares
        // the projected associated member on the method's own receiver.
        if !has_source {
            return Err(Text::from("qualified associated projection requires a typed metadata carrier; publication refused"));
        }
        let owners = method_protocols
            .get(&function.id.0)
            .filter(|entries| !entries.is_empty())
            .ok_or_else(|| Text::from("qualified associated projection requires a typed metadata carrier; publication refused"))?;
        let mut pending = verum_common::List::from_iter([ty]);
        let mut remaining = verum_vbc::types::MAX_TYPE_REF_NODES;
        while let Some(current) = pending.pop() {
            if remaining == 0 {
                return Err(Text::from("metadata type resource limit exceeded"));
            }
            remaining -= 1;
            if let TypeRef::AssociatedProjection { base, qualifier: Some(app), assoc, .. } = current {
                let receiver_matches = function
                    .source_receiver
                    .as_ref()
                    .is_some_and(|recv| base.as_ref() == recv)
                    || (function.parent_type.is_some()
                        && base.base_type_id() == function.parent_type);
                let protocol_matches = owners.iter().any(|(owner_ty, root_proto)| {
                    (function.parent_type.is_none_or(|parent| parent == *owner_ty)
                        || protocols.contains_key(owner_ty))
                        && protocol_hierarchy_declares_associated_type(
                            *root_proto,
                            app.protocol,
                            assoc.as_str(),
                            &protocols,
                        )
                });
                if !receiver_matches || !protocol_matches {
                    return Err(Text::from("qualified associated projection requires a typed metadata carrier; publication refused"));
                }
            }
            current.for_each_child(|child| pending.push(child));
        }
        Ok(())
    };
    for function in &module.functions {
        let has_source = function.source_signature.is_some();
        for ty in function
            .params
            .iter()
            .map(|parameter| &parameter.type_ref)
            .chain(std::iter::once(&function.return_type))
            .chain(function.yield_type.iter())
            .chain(function.source_receiver.iter())
            .chain(
                function
                    .semantic_params
                    .iter()
                    .flat_map(|parameters| parameters.iter().filter_map(Option::as_ref)),
            )
            .chain(
                function
                    .type_params
                    .iter()
                    .flat_map(|parameter| parameter.default.iter().chain(parameter.type_bounds.iter())),
            )
        {
            check(ty, has_source)?;
        }
        if let Some(semantic_return) = &function.semantic_return {
            check_semantic_return(function, semantic_return)?;
        }
    }
    for descriptor in &module.types {
        let types = descriptor.fields.iter().flat_map(|field| std::iter::once(&field.type_ref).chain(field.declaration_type.iter()))
            .chain(descriptor.variants.iter().flat_map(|variant| variant.payload.iter().chain(variant.fields.iter().map(|field| &field.type_ref))))
            .chain(descriptor.alias_target.iter());
        for ty in types { check(ty, descriptor.source_declaration.is_some())?; }
        // An owner's type declaration is not its implementations' local scope.
        for implementation in descriptor.protocols.iter().chain(&descriptor.blanket_implementations) {
            for (_, body) in &implementation.associated_types { check(body, implementation.source_implementation.is_some())?; }
        }
    }
    Ok(())
}

/// Decode a full declaration policy. Missing/invalid scoped evidence stays Unknown;
/// neither the coarse visibility nor the importing module can replace it.
fn field_declared_visibility(
    field: &verum_vbc::types::FieldDescriptor,
    module: &VbcModule,
) -> Maybe<verum_ast::Visibility> {
    use verum_ast::{Ident, Path, PathSegment, Span, Visibility};
    use verum_vbc::types::DeclaredFieldVisibility as Policy;
    Some(match field.declared_visibility? {
        Policy::Private => Visibility::Private,
        Policy::Public => Visibility::Public,
        Policy::Cog => Visibility::PublicCrate,
        Policy::Super => Visibility::PublicSuper,
        Policy::Internal => Visibility::Internal,
        Policy::Protected => Visibility::Protected,
        Policy::In(scope) => {
            let scope = module.strings.get(scope)?;
            let names: List<Text> = scope.split('.').map(Text::from).collect();
            if names.is_empty() || names.iter().any(|name| name.is_empty()) {
                return None;
            }
            Visibility::PublicIn(Path::new(names.into_iter().map(|name| {
                PathSegment::Name(Ident::new(name, Span::dummy()))
            }).collect(), Span::dummy()))
        }
    })
}

/// BAKED-DEFAULT-ARG-1: render a parameter's default (carried through
/// the VBC descriptor's `default: Option<ConstId>` channel) back to a
/// SOURCE-TEXT literal for the typecheck metadata. Int/Float/Text
/// consts render exactly; anything else degrades to `Maybe::None`
/// (the arity relaxation still applies via `has_default`).
fn render_param_default(
    module: &VbcModule,
    cid: verum_vbc::ConstId,
) -> Maybe<Text> {
    use verum_vbc::module::Constant;
    match module.constants.get(cid.0 as usize) {
        Some(Constant::Int(v)) => Maybe::Some(Text::from(v.to_string().as_str())),
        // `{:?}` keeps the trailing `.0` so the round-tripped token
        // re-parses as a FLOAT literal, not an Int.
        Some(Constant::Float(v)) => Maybe::Some(Text::from(format!("{:?}", v).as_str())),
        Some(Constant::String(sid)) => module
            .get_string(*sid)
            .map(|s| Maybe::Some(Text::from(format!("{:?}", s).as_str())))
            .unwrap_or(Maybe::None),
        _ => Maybe::None,
    }
}

/// Convert a precompiled stdlib `VbcArchive` into a
/// [`CoreMetadata`] suitable for `TypeChecker::new_with_core`.
///
/// Publication requires every module and semantic signature to validate.
/// A failed decode cannot silently publish an incomplete declaration set.
/// Only the embedded archive has authenticated source evidence.
/// Independent archives must supply their own owner evidence.
pub fn archive_to_core_metadata(archive: &VbcArchive) -> Result<CoreMetadata, Text> {
    let mut meta = archive_to_core_metadata_raw(archive)?;
    if crate::embedded_stdlib_vbc::is_embedded_runtime_archive(archive) {
        // Public mounts and checked array counts are source facts absent
        // from VBCA 1.2. The build verifies both artifacts against one
        // receipt. Replay just those tables, then validate the declarations
        // decoded from this archive.
        let published = crate::embedded_stdlib_metadata::get_runtime_metadata_index()
            .ok_or_else(|| Text::from("embedded archive lacks verified stdlib metadata"))?;
        meta.module_reexports = published.module_reexports().clone();
        meta.count_constants = published.count_constants().clone();
    }
    validate_core_metadata_implementations(meta)
}

struct PreparedArchiveModule<'a> {
    entry: &'a verum_vbc::archive::ModuleEntry,
    module: VbcModule,
    owners: std::collections::BTreeSet<Text>,
    non_exported_helpers: verum_common::Set<u32>,
    open_methods: verum_common::Set<u32>,
    synchrony: verum_types::core_metadata::ArchiveSynchrony,
    exchanges: verum_types::core_metadata::ArchiveExchanges,
}

fn prepare_archive_module<'a>(
    archive: &'a VbcArchive,
    entry_idx: usize,
    entry: &'a verum_vbc::archive::ModuleEntry,
) -> Result<PreparedArchiveModule<'a>, Text> {
    let module = archive.load_module_by_index(entry_idx)
        .map_err(|error| Text::from(format!("cannot publish module {}: {error}", entry.name)))?;
    if module.header.version_minor < 33 {
        return Err(format!("module {} predates declaration-owned protocol dispatch; rebuild the archive", entry.name).into());
    }
    validate_projection_metadata_carriers(&module)
        .map_err(|error| Text::from(format!("module {}: {error}", entry.name)))?;
    let descriptors: HashMap<_, _> = module.types.iter().map(|ty| (ty.id, ty)).collect();
    for ty in &module.types {
        for implementation in ty.protocols.iter().chain(&ty.blanket_implementations).filter(|entry| !is_superprotocol_edge(ty, entry)) {
            if implementation.source_implementation.is_none()
                && verum_vbc::types::protocol_uses_associated_families(implementation.protocol, |id| descriptors.get(&id).copied()) {
                return Err("associated family implementation lacks its declaration-owned source telescope".into());
            }
            if implementation.source_implementation.is_none() {
                return Err("implementation lacks its declaration-owned source telescope; rebuild the archive".into());
            }
        }
    }
    // Absence is evidence too: a copy without a declaration environment
    // cannot borrow one from another archive entry during map merging.
    let mut owners = std::collections::BTreeSet::new();
    for ty in &module.types {
        owners.extend(verum_vbc::module::declaration_type_scope_owners(ty, &module.name, |id| module.strings.get(id))?);
    }
    for function in module.functions.iter().filter(|function| function.source_signature.is_some()) {
        owners.insert(verum_vbc::module::declaration_origin(&module.name, function.origin_module, |id| module.strings.get(id))?.into());
    }
    verum_vbc::callable_identity::validate_module(&module)?;
    let non_exported_helpers = validate_callable_publication_authority(&module)?;
    let open_methods = validate_implementation_method_ids(&module)?;
    for function in &module.functions {
        if let Some(signature) = &function.source_signature {
            verum_ast::source_signature::validate_published_source_signature(signature, function.parent_type.is_some() || open_methods.contains(&function.id.0))?;
            let name = module.strings.get(function.name)
                .ok_or_else(|| Text::from("universe signature descriptor has no name"))?;
            let owner = match function.origin_module {
                Some(id) => module.strings.get(id).ok_or_else(||
                    Text::from("universe signature descriptor has invalid declaring module"))?,
                None => module.name.as_str(),
            };
            let owns_name = if function.declaration_identity.as_ref()
                .is_some_and(|identity| identity.lexical_parent.is_some()) {
                // The validated typed parent supplies lexical ownership;
                // backend linkage names are not source declaration names.
                true
            } else if function.parent_type.is_none() && !open_methods.contains(&function.id.0) {
                free_function_name_matches_declaration(name, owner, signature.name.name.as_str())
            } else if function.declaration_identity.is_some() {
                // validate_module checked the actual FunctionDecl name and
                // arity. Sibling implementations have distinct linkage
                // names for the same source member. Their signatures are
                // checked against the receiver's implementation headers.
                true
            } else {
                name.rsplit('.').next() == Some(signature.name.name.as_str())
            };
            if !owns_name
                || signature.params.len() != function.params.len()
            {
                return Err(format!("semantic universe signature does not belong to descriptor {name}").into());
            }
        }
    }
    for t in module.types.iter() {
        if t.kind == verum_vbc::types::TypeKind::Protocol
            && t.variants.iter().any(|slot| slot.method_dispatch.is_none())
        {
            return Err(format!("module {} lacks a protocol method declaration; rebuild the archive", entry.name).into());
        }
        verum_vbc::source_declaration_integrity::validate_type_descriptor(t, &module.strings)?;
        if let Some(owner) = t.origin_module
            && module.strings.get(owner).is_none()
        {
            return Err(Text::from("type descriptor has invalid declaring module"));
        }
    }
    let mut synchrony = verum_types::core_metadata::ArchiveSynchrony::default();
    let mut exchanges = verum_types::core_metadata::ArchiveExchanges::default();
    synchrony.observe(&module);
    exchanges.observe(&module);
    Ok(PreparedArchiveModule {
        entry,
        module,
        owners,
        non_exported_helpers,
        open_methods,
        synchrony,
        exchanges,
    })
}

pub(crate) fn archive_to_core_metadata_raw(archive: &VbcArchive) -> Result<CoreMetadata, Text> {
    let mut meta = CoreMetadata {
        types: OrderedMap::new(),
        type_declaration_order: List::new(),
        protocols: OrderedMap::new(),
        functions: OrderedMap::new(),
        implementations: List::new(),
        monomorphizations: OrderedMap::new(),
        version: verum_types::core_metadata::CORE_METADATA_VERSION,
        content_hash: [0u8; 32],
        context_declarations: List::new(),
        context_decl_nodes: OrderedMap::new(),
        context_declaring_modules: OrderedMap::new(),
        // Supply public routes from source during publication or from the
        // matched embedded graph during replay, before validating owners.
        module_reexports: OrderedMap::new(),
        declaration_type_bindings: OrderedMap::new(),
        inherent_implementations: OrderedMap::new(),
        nullary_record_factories: OrderedMap::new(),
        // Module-level statics are captured at archive precompile time
        // (T1088), from a source walk in `precompile.rs`. This
        // archive→metadata convert path has no source to walk, so it
        // leaves the map empty — the module-surface query degrades to
        // exactly its pre-T1088 behaviour, which is what every other
        // source-walk field here does.
        statics: OrderedMap::new(),
        // T1071: filled by `precompile.rs::scan_blanket_impls`, which
        // recovers the blankets from source — the archive itself carries
        // no blanket descriptor to convert here.
        blanket_impls: List::new(),
        declared_context_owners: Default::default(),
        declaration_context_bindings: OrderedMap::new(),
        count_constants: OrderedMap::new(),
        synchronous_bodies: OrderedMap::new(),
        receiver_exchanges: OrderedMap::new(),
        receiver_projections: OrderedMap::new(),
        receiver_projection_members: List::new(),
        runtime_archive: None,
    };

    // METADATA-DETERMINISM-1 (the live #17-ph2 root): the archive index
    // order follows the BAKE's (rayon-parallel) write order, and the
    // simple-name `meta.types.insert` below was last-wins — every
    // rebake ROLLED DICE on which same-name descriptor owned the
    // simple slot. Concretely: core.meta.token's `Span` ALIAS record
    // vs core.tracing's / sqlite-meta's `Span` records — when the
    // alias lost, the checker's lazy alias registration never ran and
    // 42 unmounted-alias tests failed E400 'expected Span found
    // MetaSpan' (bake-dependent, code-independent). Sort the walk for
    // determinism; the collision POLICY lives at the insert.
    let mut sorted_index: Vec<(usize, _)> = archive.index.iter().enumerate().collect();
    sorted_index.sort_by(|a, b| a.1.name.cmp(&b.1.name));
    // T0525 — ARCHIVE-WIDE TypeId → name index, harvested during the
    // same single decode pass the walk already performs.  `Some(name)`
    // = exactly one type carries that id archive-wide; `None` = the id
    // is ambiguous (two modules disagree) and must stay opaque.
    // See `resolve_opaque_type_ids_in_alias_targets` for what it fixes.
    let mut archive_type_names: HashMap<u32, Option<String>> = HashMap::new();
    let mut declarations = std::collections::BTreeMap::new();
    // Bootstrap carriers replay complete implementations across archive modules.
    // Preserve the first occurrence of each exact descriptor, including its bounds,
    // together with its nominal declaring owner keys so homonym types and protocols
    // qualify cleanly after declaration reconciliation.
    let mut implementations = IndexSet::<CollectedImplementation>::new();
    // A repeated owner is a replay only if its complete semantic declaration
    // agrees. Check before descriptor selection can enrich or replace its ABI.
    let mut semantic_declarations = std::collections::BTreeMap::new();
    let mut semantic_scopes = std::collections::BTreeMap::<String, Option<OrderedMap<Text, Option<Text>>>>::new();
    let mut exchanges = verum_types::core_metadata::ArchiveExchanges::default();
    let mut synchrony = verum_types::core_metadata::ArchiveSynchrony::default();
    // M2C-3 (T5591): Decode, validate, and observe each archive module in parallel
    // in bounded 32-module chunks, then merge in exact `sorted_index` order so
    // output and first-error behavior remain 100% deterministic without retaining
    // all 587 decoded `VbcModule`s simultaneously in RAM.
    const METADATA_CHUNK_SIZE: usize = 32;
    for chunk in sorted_index.chunks(METADATA_CHUNK_SIZE) {
        use rayon::prelude::*;
        let prepared: Vec<Result<PreparedArchiveModule<'_>, Text>> = chunk
            .par_iter()
            .map(|&(entry_idx, entry)| prepare_archive_module(archive, entry_idx, entry))
            .collect();
        for result in prepared {
            let PreparedArchiveModule {
                entry,
                module,
                owners,
                non_exported_helpers,
                open_methods,
                synchrony: mod_synchrony,
                exchanges: mod_exchanges,
            } = result?;
            for owner in owners {
                let scope = module.declaration_type_bindings.get(&owner);
                if let Some(previous) = semantic_scopes.get(owner.as_str()) {
                    if previous.as_ref() != scope {
                        return Err(format!("conflicting declaration type bindings for {owner}").into());
                    }
                } else {
                    semantic_scopes.insert(owner.into_string(), scope.cloned());
                }
            }
            for ty in &module.types {
                if ty.source_inherent_implementations.is_empty() { continue; }
                let name = module.strings.get(ty.name).ok_or_else(|| Text::from("inherent implementation target has no name"))?;
                let owner = ty.origin_module.and_then(|id| module.strings.get(id)).unwrap_or(&entry.name);
                let key: Text = if ty.canonical_scalar_type_id(name).is_some() || is_structural_method_owner(ty, name) { name.into() }
                    else { verum_vbc::module::qualify_module_name(owner, name).into() };
                let target = meta.inherent_implementations.entry(key).or_default();
                for source in &ty.source_inherent_implementations {
                    if !target.contains(source) { target.push(source.clone()); }
                }
            }
            for (owner, bindings) in &module.declaration_type_bindings {
                if let Some(previous) = meta.declaration_type_bindings.get(owner) {
                    if previous != bindings {
                        return Err(format!("conflicting declaration type bindings for {owner}").into());
                    }
                } else {
                    meta.declaration_type_bindings.insert(owner.clone(), bindings.clone());
                }
            }
            for t in module.types.iter() {
                let Some(n) = module.strings.get(t.name) else {
                    continue;
                };
                let owner = match t.origin_module {
                    Some(owner) => module.strings.get(owner)
                        .ok_or_else(|| Text::from("type descriptor has invalid declaring module"))?,
                    None => entry.name.as_str(),
                };
                let key = verum_vbc::module::qualify_module_name(owner, n);
                if let Some(existing) = semantic_declarations.get(&key) {
                    match (existing, &t.source_declaration) {
                        (Some(previous), Some(current)) if previous != current => {
                            return Err(format!("conflicting semantic type declarations for {key}").into());
                        }
                        (Some(_), None) | (None, Some(_)) => {
                            // The wire format has no trusted import-stub marker.
                            // An ABI-only claim cannot establish correspondence
                            // with a universe-bearing source declaration.
                            return Err(format!("semantic and ABI-only declarations disagree for {key}; rebuild the archive").into());
                        }
                        _ => {}
                    }
                } else {
                    semantic_declarations.insert(key, t.source_declaration.clone());
                }
                let (known, conflicting) = match archive_type_names.get(&t.id.0) {
                    None => (false, false),
                    Some(None) => (true, true),
                    Some(Some(existing)) => (true, existing.as_str() != n),
                };
                if conflicting {
                    archive_type_names.insert(t.id.0, None);
                } else if !known {
                    archive_type_names.insert(t.id.0, Some(n.to_string()));
                }
            }
            synchrony.merge(mod_synchrony);
            exchanges.merge(mod_exchanges);
            register_module_metadata(
                &module,
                &entry.name,
                &mut meta,
                &mut declarations,
                &mut implementations,
                &open_methods,
                &non_exported_helpers,
            );
        }
    }
    reconcile_type_declarations(&mut meta, &declarations);
    resolve_opaque_type_ids_in_alias_targets(&mut meta, &archive_type_names);
    meta.implementations = resolve_implementation_owners(implementations, &meta);
    attach_declared_methods(&mut meta);
    synchrony.publish(&mut meta);
    exchanges.publish(&mut meta);
    // Shared by all lazily verified operations, even in a library without receivers.
    meta.receiver_projection_members = archive.index.iter()
        .map(|entry| (Text::from(entry.name.as_str()), entry.content_hash))
        .collect();
    verum_types::core_metadata::validate_source_callable_owners(&meta)?;
    Ok(meta)
}

pub(crate) fn validate_core_metadata_implementations(meta: CoreMetadata) -> Result<CoreMetadata, Text> {
    if !meta.inherent_implementations.is_empty() || meta.implementations.iter().any(|implementation| implementation.source_implementation.is_some()) {
        let shared = std::sync::Arc::new(meta);
        verum_types::TypeChecker::validate_source_implementation_metadata(shared.clone())
            .map_err(|error| Text::from(format!("source implementation metadata: {error:?}")))?;
        return std::sync::Arc::try_unwrap(shared)
            .map_err(|_| Text::from("source implementation validation retained the metadata snapshot"));
    }
    Ok(meta)
}

fn record_declared_context_bindings(
    owner: &Text,
    written: &[verum_ast::context::ContextRequirement],
    resolved: &[Text],
    bindings: &mut OrderedMap<Text, OrderedMap<Text, Option<Text>>>,
) {
    let positive: Vec<&verum_ast::context::ContextRequirement> = written
        .iter()
        .filter(|req| !req.is_negative && req.condition.is_none())
        .collect();
    if positive.len() != resolved.len() {
        return;
    }
    let scope = bindings.entry(owner.clone()).or_default();
    for (req, target) in positive.into_iter().zip(resolved.iter()) {
        let Some(ident) = req.path.as_ident() else {
            continue;
        };
        let key = ident.name.clone();
        match scope.get_mut(&key) {
            Some(existing) => {
                if existing.as_ref() != Some(target) {
                    *existing = None;
                }
            }
            None => {
                scope.insert(key, Some(target.clone()));
            }
        }
    }
}

/// Imported carriers can precede their source declaration, including inside
/// the owning bundle. Every binding of one declaration must expose the same
/// signature; a qualified spelling is not evidence of greater authority.
/// Keep the existing binding keys (and homonym policy), but select their body
/// from the declaration's owner using the same order as bootstrap linking.
#[derive(PartialEq, Eq, Hash)]
struct CollectedImplementation {
    descriptor: ImplementationDescriptor,
    target_declaring_key: Option<Text>,
    protocol_declaring_key: Option<Text>,
}

/// Qualify an implementation's target or protocol only when the bare simple
/// name in `meta.types` belongs to a different nominal homonym. Unambiguous
/// types, scalars, structural owners, and blanket parameters preserve their
/// canonical bare spelling while colliding nominal types resolve to their
/// exact declaration owner.
fn resolve_implementation_owner_name(
    current: &Text,
    declaring_key: Option<&Text>,
    meta: &CoreMetadata,
) -> Text {
    let Some(key) = declaring_key else {
        return current.clone();
    };
    let Some(resolved) = meta.types.get(key) else {
        return current.clone();
    };
    let canonical = type_declaration_key(resolved);
    if meta.types.get(current).map(type_declaration_key).as_ref() == Some(&canonical) {
        return current.clone();
    }
    if meta.types.contains_key(&canonical) {
        canonical
    } else {
        key.clone()
    }
}

fn resolve_implementation_owners(
    implementations: IndexSet<CollectedImplementation>,
    meta: &CoreMetadata,
) -> List<ImplementationDescriptor> {
    let mut resolved = IndexSet::with_capacity(implementations.len());
    for CollectedImplementation {
        mut descriptor,
        target_declaring_key,
        protocol_declaring_key,
    } in implementations
    {
        descriptor.target_type = resolve_implementation_owner_name(
            &descriptor.target_type,
            target_declaring_key.as_ref(),
            meta,
        );
        descriptor.protocol = resolve_implementation_owner_name(
            &descriptor.protocol,
            protocol_declaring_key.as_ref(),
            meta,
        );
        resolved.insert(descriptor);
    }
    resolved.into_iter().collect()
}

/// Render a source-declaration field type onto the textual ABI channel.
/// Concrete checked array counts normalize to nonnegative decimal literals;
/// symbolic or dependent extents (`[T; N]`, `[Byte; SIZE]`) erase to `[T]`
/// because the full dependent extent lives in `source_declaration`.
/// Unqualified associated projections (`I.Item`) use descriptor form
/// (`::Item<I>`) so archive callable and extent validators parse them cleanly.
fn format_source_abi_type(ty: &verum_ast::Type) -> String {
    let normalized = normalize_source_abi_type(ty, 0);
    verum_ast::pretty::format_descriptor_type(&normalized).to_string()
}

fn eval_abi_array_extent(expr: &verum_ast::Expr) -> Option<i128> {
    use verum_ast::checked_const::{Scalar, evaluate};
    match evaluate(expr, 0, &mut |_, _| Ok::<_, ()>(None)) {
        Ok(Scalar::Int(n)) if usize::try_from(n).is_ok() => Some(i128::from(n)),
        _ => None,
    }
}

fn normalize_abi_const_array_expr(expr: &verum_ast::Expr, depth: usize) -> verum_ast::Expr {
    use verum_ast::expr::{ArrayExpr, Expr, ExprKind};
    use verum_ast::literal::Literal;
    if depth >= 128 {
        return expr.clone();
    }
    match &expr.kind {
        ExprKind::Array(ArrayExpr::Repeat { value, count }) => {
            let value = normalize_abi_const_array_expr(value, depth + 1);
            if let Some(n) = eval_abi_array_extent(count) {
                Expr::new(
                    ExprKind::Array(ArrayExpr::Repeat {
                        value: verum_common::Heap::new(value),
                        count: verum_common::Heap::new(Expr::literal(Literal::int(n, count.span))),
                    }),
                    expr.span,
                )
            } else {
                Expr::new(
                    ExprKind::Array(ArrayExpr::List(List::from_single(value))),
                    expr.span,
                )
            }
        }
        ExprKind::Array(ArrayExpr::List(items)) => Expr::new(
            ExprKind::Array(ArrayExpr::List(
                items
                    .iter()
                    .map(|item| normalize_abi_const_array_expr(item, depth + 1))
                    .collect(),
            )),
            expr.span,
        ),
        _ => expr.clone(),
    }
}

fn normalize_source_abi_type(ty: &verum_ast::Type, depth: usize) -> verum_ast::Type {
    use verum_ast::expr::Expr;
    use verum_ast::literal::Literal;
    use verum_ast::ty::{GenericArg, Type, TypeBinding, TypeKind};
    if depth >= 128 {
        return ty.clone();
    }
    let next = depth + 1;
    let rec = |t: &Type| normalize_source_abi_type(t, next);
    let rec_box = |t: &verum_common::Heap<Type>| verum_common::Heap::new(rec(t));
    let kind = match &ty.kind {
        TypeKind::Array { element, size } => {
            let elem = rec_box(element);
            match size.as_deref().and_then(eval_abi_array_extent) {
                Some(n) => TypeKind::Array {
                    element: elem,
                    size: Maybe::Some(verum_common::Heap::new(Expr::literal(Literal::int(
                        n,
                        size.as_deref().map_or(ty.span, |e| e.span),
                    )))),
                },
                None => TypeKind::Slice(elem),
            }
        }
        TypeKind::Slice(inner) => TypeKind::Slice(rec_box(inner)),
        TypeKind::Tuple(items) => TypeKind::Tuple(items.iter().map(rec).collect()),
        TypeKind::PathType { carrier, lhs, rhs } => TypeKind::PathType {
            carrier: rec_box(carrier),
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        },
        TypeKind::DependentApp { carrier, value_args } => TypeKind::DependentApp {
            carrier: rec_box(carrier),
            value_args: value_args.clone(),
        },
        TypeKind::Function {
            is_async,
            params,
            return_type,
            calling_convention,
            contexts,
        } => TypeKind::Function {
            is_async: *is_async,
            params: params.iter().map(rec).collect(),
            return_type: rec_box(return_type),
            calling_convention: calling_convention.clone(),
            contexts: contexts.clone(),
        },
        TypeKind::Rank2Function {
            is_async,
            type_params,
            params,
            return_type,
            calling_convention,
            contexts,
            where_clause,
        } => TypeKind::Rank2Function {
            is_async: *is_async,
            type_params: type_params.clone(),
            params: params.iter().map(rec).collect(),
            return_type: rec_box(return_type),
            calling_convention: calling_convention.clone(),
            contexts: contexts.clone(),
            where_clause: where_clause.clone(),
        },
        TypeKind::Reference { mutable, inner } => TypeKind::Reference {
            mutable: *mutable,
            inner: rec_box(inner),
        },
        TypeKind::CheckedReference { mutable, inner } => TypeKind::CheckedReference {
            mutable: *mutable,
            inner: rec_box(inner),
        },
        TypeKind::UnsafeReference { mutable, inner } => TypeKind::UnsafeReference {
            mutable: *mutable,
            inner: rec_box(inner),
        },
        TypeKind::Ownership { mutable, inner } => TypeKind::Ownership {
            mutable: *mutable,
            inner: rec_box(inner),
        },
        TypeKind::Pointer { mutable, inner } => TypeKind::Pointer {
            mutable: *mutable,
            inner: rec_box(inner),
        },
        TypeKind::VolatilePointer { mutable, inner } => TypeKind::VolatilePointer {
            mutable: *mutable,
            inner: rec_box(inner),
        },
        TypeKind::Generic { base, args } => TypeKind::Generic {
            base: rec_box(base),
            args: args
                .iter()
                .map(|arg| match arg {
                    GenericArg::Type(t) => GenericArg::Type(rec(t)),
                    GenericArg::Const(e) => {
                        GenericArg::Const(verum_common::Heap::new(
                            normalize_abi_const_array_expr(e, next),
                        ))
                    }
                    GenericArg::Lifetime(l) => GenericArg::Lifetime(l.clone()),
                    GenericArg::Binding(b) => GenericArg::Binding(TypeBinding {
                        name: b.name.clone(),
                        ty: rec(&b.ty),
                        span: b.span,
                    }),
                })
                .collect(),
        },
        TypeKind::Qualified {
            self_ty,
            trait_ref,
            assoc_name,
        } => TypeKind::Qualified {
            self_ty: rec_box(self_ty),
            trait_ref: trait_ref.clone(),
            assoc_name: assoc_name.clone(),
        },
        TypeKind::Refined { base, predicate } => TypeKind::Refined {
            base: rec_box(base),
            predicate: predicate.clone(),
        },
        TypeKind::Bounded { base, bounds } => TypeKind::Bounded {
            base: rec_box(base),
            bounds: bounds.clone(),
        },
        TypeKind::DynProtocol { bounds, bindings } => TypeKind::DynProtocol {
            bounds: bounds.clone(),
            bindings: bindings.as_ref().map(|items| {
                items
                    .iter()
                    .map(|b| TypeBinding {
                        name: b.name.clone(),
                        ty: rec(&b.ty),
                        span: b.span,
                    })
                    .collect()
            }),
        },
        TypeKind::GenRef { inner } => TypeKind::GenRef {
            inner: rec_box(inner),
        },
        TypeKind::Tensor {
            element,
            shape,
            layout,
        } => TypeKind::Tensor {
            element: rec_box(element),
            shape: shape.clone(),
            layout: *layout,
        },
        TypeKind::AssociatedType { base, assoc } => TypeKind::AssociatedType {
            base: rec_box(base),
            assoc: assoc.clone(),
        },
        TypeKind::CapabilityRestricted { base, capabilities } => TypeKind::CapabilityRestricted {
            base: rec_box(base),
            capabilities: capabilities.clone(),
        },
        TypeKind::Record { fields, row_var } => TypeKind::Record {
            fields: fields
                .iter()
                .map(|f| {
                    let mut cloned = f.clone();
                    cloned.ty = rec(&f.ty);
                    cloned
                })
                .collect(),
            row_var: row_var.clone(),
        },
        TypeKind::Meta { inner } => TypeKind::Meta {
            inner: rec_box(inner),
        },
        TypeKind::PureCallable(inner) => TypeKind::PureCallable(rec_box(inner)),
        TypeKind::CallableInput { name, domain } => TypeKind::CallableInput {
            name: name.clone(),
            domain: rec_box(domain),
        },
        TypeKind::TypeLambda { params, body } => TypeKind::TypeLambda {
            params: params.clone(),
            body: rec_box(body),
        },
        TypeKind::Unit
        | TypeKind::Never
        | TypeKind::Unknown
        | TypeKind::Inferred
        | TypeKind::Bool
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::Char
        | TypeKind::Text
        | TypeKind::Path(_)
        | TypeKind::TypeConstructor { .. }
        | TypeKind::Existential { .. }
        | TypeKind::Universe { .. } => ty.kind.clone(),
    };
    Type::new(kind, ty.span)
}

fn reconcile_type_declarations(
    meta: &mut CoreMetadata,
    declarations: &std::collections::BTreeMap<Text, TypeDescriptor>,
) {
    for ty in meta.types.values_mut() {
        if let Some(declaration) = declarations.get(&type_declaration_key(ty))
            && (type_declaration_priority(declaration) > type_declaration_priority(ty)
                || (type_declaration_priority(declaration) == type_declaration_priority(ty)
                    && declaration.source_declaration.is_some()
                    && ty.source_declaration.is_none()))
        {
            ty.clone_from(declaration);
        }
    }
}

fn type_declaration_key(ty: &TypeDescriptor) -> Text {
    let owner = ty.origin_module_path.as_ref().unwrap_or(&ty.module_path);
    if owner.is_empty() { return ty.name.clone(); }
    verum_common::qualified_name::qualify_module_name(owner.as_str(), ty.name.as_str())
}

fn type_declaration_priority(ty: &TypeDescriptor) -> u8 {
    let owner = ty.origin_module_path.as_ref().unwrap_or(&ty.module_path);
    verum_common::qualified_name::declaration_priority(
        ty.module_path.as_str(), owner.as_str(), ty.name.as_str(),
    )
}

/// Write an exact declaration over a compatibility binding left by an earlier
/// module. Peers that describe the same declaration retain first-wins order.
fn register_declared_function(meta: &mut CoreMetadata, key: Text, function: &FunctionDescriptor) {
    let is_exact = |existing: &FunctionDescriptor| {
        let path = if let Some(parent) = &existing.parent_type {
            let method = existing.name.as_str().rsplit('.').next().unwrap_or(existing.name.as_str());
            join_module_path(parent.as_str(), method)
        } else {
            let owner = existing.origin_module_path.as_ref().unwrap_or(&existing.module_path);
            join_module_path(owner.as_str(), existing.name.as_str())
        };
        path == key.as_str()
    };
    if !meta.functions.get(&key).is_some_and(is_exact) {
        meta.functions.insert(key, function.clone());
    }
}

fn builtin_record_declaration(ty: &TypeDescriptor) -> bool {
    let owner = ty.origin_module_path.as_ref().unwrap_or(&ty.module_path);
    matches!(ty.kind, TypeDescriptorKind::Record { .. })
        && verum_common::well_known_types::WellKnownType::declaring_source_module(ty.name.as_str())
            == Some(owner.as_str())
}

/// Assemble rosters after every declaration has arrived. Imported descriptors
/// and lookup aliases share methods only when their declaring owner agrees.
fn attach_declared_methods(meta: &mut CoreMetadata) {
    let mut methods = std::collections::BTreeMap::<Text, std::collections::BTreeSet<Text>>::new();
    let mut shadowed = Vec::new();
    for (key, function) in meta.functions.iter() {
        // Once a global scalar is known, Scalar.member is its method namespace.
        // Nominal homonyms retain their declaration-qualified method keys.
        if let Some((name, _)) = key.as_str().rsplit_once('.')
            && verum_vbc::types::TypeId::from_well_known_scalar_name(name).is_some()
            && meta.types.get(&Text::from(name)).is_some_and(|ty| ty.module_path.is_empty() && ty.origin_module_path.is_none())
            && function.parent_type.as_ref().is_none_or(|owner| owner.as_str() != name)
        {
            shadowed.push(key.clone());
            continue;
        }
        if let Some(parent) = &function.parent_type {
            let name = function.name.as_str().rsplit('.').next().unwrap_or(function.name.as_str());
            methods.entry(parent.clone()).or_default().insert(name.into());
        }
    }
    for key in shadowed { meta.functions.remove(&key); }
    for ty in meta.types.values_mut() {
        let owner = ty.origin_module_path.as_ref().unwrap_or(&ty.module_path);
        let key: Text = join_module_path(owner.as_str(), ty.name.as_str()).into();
        ty.methods = methods.get(&key).map(|names| names.iter().cloned().collect()).unwrap_or_default();
    }
}

/// T0525 — restore the NAME of a cross-module alias target.
///
/// `register_module_metadata` renders every `TypeRef` through a
/// **per-module** `type_id_to_name` map, so an alias whose target is
/// declared in a DIFFERENT module of the same archive
/// (`core/io/mod.vr`'s `public type IoError is StreamError;` →
/// `StreamError` lives in `core/io/protocols.vr`) rendered as the
/// placeholder `__opaque_type_<id>`.  The typechecker's
/// `parse_descriptor_type_string` maps that placeholder to a FRESH
/// `Type::Var` — i.e. the alias ends up with no type identity at all.
///
/// Measured consequences before this pass (Tier 0, shipped stdlib):
///   * `mount core.io.{IoError}; fn f(x: IoError) -> Int { 1 }` then
///     `f(42)` COMPILED AND RAN — a type-safety hole, the annotation
///     unified with anything.  The same file's same-module alias
///     (`core.meta.span.Span is MetaSpan`) correctly rejected `42`.
///   * `IoError { kind, message }` in a user module failed
///     `Expected record type, found: _` (the `_` IS that fresh var),
///     and `ctx.lookup_type("IoError")` returning `Type::Var`
///     disarmed the mount-authority lexical guard, handing
///     `IoError.WouldBlock` to the ambient bare variant-constructor
///     table (`fn(Text) -> CompressError`).
///
/// The pass rewrites `__opaque_type_<id>` tokens ANYWHERE inside an
/// alias target string, so generic-instantiated targets
/// (`Result<T, __opaque_type_1234>`) are repaired too.  Ids that are
/// ambiguous archive-wide keep the placeholder — never guess.
///
/// Scope note: the same per-module rendering limitation also affects
/// record FIELD types and function param/return types; those carriers
/// are a wider surface and are tracked separately.
fn resolve_opaque_type_ids_in_alias_targets(
    meta: &mut CoreMetadata,
    archive_type_names: &HashMap<u32, Option<String>>,
) {
    if archive_type_names.is_empty() {
        return;
    }
    for desc in meta.types.values_mut() {
        let TypeDescriptorKind::Alias { target } = &mut desc.kind else {
            continue;
        };
        if let Some(fixed) =
            substitute_opaque_type_ids(target.as_str(), archive_type_names)
        {
            *target = Text::from(fixed.as_str());
        }
    }
}

/// T0525 helper — replace every `__opaque_type_<digits>` token in
/// `raw` whose id resolves to exactly one archive-wide type name.
/// Returns `None` when nothing was substituted, so callers can skip
/// the write.
fn substitute_opaque_type_ids(
    raw: &str,
    archive_type_names: &HashMap<u32, Option<String>>,
) -> Option<String> {
    const MARKER: &str = "__opaque_type_";
    if !raw.contains(MARKER) {
        return None;
    }
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    let mut changed = false;
    while let Some(pos) = rest.find(MARKER) {
        let (head, tail) = rest.split_at(pos);
        out.push_str(head);
        let after = &tail[MARKER.len()..];
        let digits_len = after
            .bytes()
            .take_while(|b| b.is_ascii_digit())
            .count();
        if digits_len == 0 {
            // Malformed placeholder — emit verbatim and move past
            // the marker so the scan always makes progress.
            out.push_str(MARKER);
            rest = after;
            continue;
        }
        let (digits, remainder) = after.split_at(digits_len);
        match digits
            .parse::<u32>()
            .ok()
            .and_then(|id| archive_type_names.get(&id))
        {
            Some(Some(name)) => {
                out.push_str(name);
                changed = true;
            }
            _ => {
                out.push_str(MARKER);
                out.push_str(digits);
            }
        }
        rest = remainder;
    }
    out.push_str(rest);
    if changed { Some(out) } else { None }
}

/// Join a module path and a (possibly already-qualified) item name into ONE
/// canonical dotted key, merging any overlapping segment run.
///
/// The archive's string table stores some item names already qualified —
/// `sys.linux.syscall.TCGETS` — while the module they arrive under is
/// `core.sys.linux`. A plain `format!("{module}.{name}")` then produced
/// `core.sys.linux.sys.linux.syscall.TCGETS`, doubling the shared
/// `sys.linux` run. The canonical key was therefore never registered and
/// every lookup of `core.sys.linux.syscall.TCGETS` missed. 720 keys in the
/// baked archive carried that shape (T0669).
///
/// Merging on the longest suffix-of-module / prefix-of-name segment run
/// yields `core.sys.linux.syscall.TCGETS`. With no overlap this is exactly
/// the old concatenation, so unqualified names are unaffected.
fn join_module_path(module_path: &str, item_name: &str) -> String {
    if module_path.is_empty() {
        return item_name.to_string();
    }
    let m: Vec<&str> = module_path.split('.').collect();
    let n: Vec<&str> = item_name.split('.').collect();
    // Longest k where the last k segments of the module path equal the
    // first k segments of the item name. Never consume the whole item name
    // (k < n.len()), or the simple name itself would be swallowed.
    let max_k = m.len().min(n.len().saturating_sub(1));
    let mut overlap = 0;
    for k in (1..=max_k).rev() {
        if m[m.len() - k..] == n[..k] {
            overlap = k;
            break;
        }
    }
    let mut out: Vec<&str> = m;
    out.extend_from_slice(&n[overlap..]);
    out.join(".")
}

/// Free-function interfaces store a leaf; compiled bodies may store its full
/// declaring path. Both spellings denote the same declaration only under the
/// exact owner. A matching suffix under a different prefix is not evidence.
pub(crate) fn free_function_name_matches_declaration(name: &str, owner: &str, leaf: &str) -> bool {
    !leaf.is_empty() && !leaf.contains('.') && (name == leaf
        || name.strip_prefix(owner).and_then(|tail| tail.strip_prefix('.')) == Some(leaf))
}

/// Raw VBC spellings belong to one module. Resolve only the names needed
/// by rendered references and keep the separate qualified declaration map.
struct ModuleTypeNames<'a> {
    module: &'a VbcModule,
    names: std::cell::OnceCell<Map<u32, &'a str>>,
}

impl<'a> ModuleTypeNames<'a> {
    fn get(&self, id: u32) -> Maybe<&'a str> {
        self.names.get_or_init(|| {
            self.module.types.iter().filter_map(|ty| {
                self.module.get_string(ty.name).map(|name| (ty.id.0, name))
            }).collect()
        }).get(&id).copied()
    }
}

/// A declaration owns its parameter IDs. Share their spellings between
/// fields, aliases, defaults and function bounds, even for shadow slots.
struct GenericParameters<'a> {
    src: &'a [TypeParamDescriptor],
    module: &'a VbcModule,
    names: std::cell::OnceCell<Map<u16, &'a str>>,
}

impl<'a> GenericParameters<'a> {
    fn new(src: &'a [TypeParamDescriptor], module: &'a VbcModule) -> Self {
        Self { src, module, names: Default::default() }
    }

    fn names(&self) -> &Map<u16, &'a str> {
        self.names.get_or_init(|| {
            self.src.iter().filter_map(|tp| {
                self.module.get_string(tp.name).map(|name| (tp.id.0, name))
            }).collect()
        })
    }
}

fn register_module_metadata(
    module: &VbcModule,
    module_name: &str,
    meta: &mut CoreMetadata,
    declarations: &mut std::collections::BTreeMap<Text, TypeDescriptor>,
    implementations: &mut IndexSet<CollectedImplementation>,
    open_methods: &verum_common::Set<u32>,
    non_exported_helpers: &verum_common::Set<u32>,
) {
    let type_id_to_name = ModuleTypeNames { module, names: Default::default() };
    let declaration_names: verum_common::Map<u32, Text> = module.types.iter()
        .filter_map(|ty| {
            let name = module.get_string(ty.name)?;
            let declared = if ty.canonical_scalar_type_id(name).is_some() || is_structural_method_owner(ty, name) {
                Text::from(name)
            } else {
                let owner = ty.origin_module.and_then(|id| module.get_string(id)).unwrap_or(module_name);
                verum_common::qualified_name::qualify_module_name(owner, name)
            };
            Some((ty.id.0, declared))
        }).collect();
    let module_path = Text::from(module_name);
    // O(1) first-wins function-ID → name table for `collect_type_impls` (T5591).
    let mut fn_names_by_id: HashMap<u32, &str> = HashMap::with_capacity(module.functions.len());
    for f in &module.functions {
        if let Some(name) = module.strings.get(f.name) {
            fn_names_by_id.entry(f.id.0).or_insert(name);
        }
    }

    // Pass 1: types + protocol-types.
    for ty in &module.types {
        let type_name = match module.strings.get(ty.name) {
            Some(s) => Text::from(s),
            None => continue,
        };
        // v2.12 TYPE-ORIGIN-MODULE (T0555): archive entries are DIRECTORY
        // modules; the descriptor carries the declaring FILE submodule
        // (`...native.ext.hooks`) when one exists. Without this, every
        // type in a multi-file stdlib module claimed the directory path,
        // `metadata_known_module_items(<file submodule>)` matched nothing
        // of the module's own, and mounts of its payload-variant
        // constructors died E401. Pre-2.12 archives decode `None` and
        // keep the entry-name behaviour.
        let ty_module_path: Text = ty
            .origin_module
            .and_then(|sid| module.strings.get(sid))
            .map(Text::from)
            .unwrap_or_else(|| module_path.clone());

        // MOUNT-TYPE-AUTHORITY-1: a colliding simple name must NOT
        // skip descriptor construction.  The historic early-continue
        // here (`if meta.types.contains_key(&type_name) { … continue; }`)
        // made the collision policy at the insert below unreachable
        // for every cross-module same-name pair (only the first
        // sorted-walk registrant ever built a descriptor), and —
        // worse — dropped the collision loser's QUALIFIED
        // `<module>.<Name>` key entirely, so mount-scoped consumers
        // had NO collision-immune slot to resolve through.  Live
        // regression: `core.action.effects` `EffectKind` (variant,
        // sorts first) vs `core.meta.diakrisis_attrs` `EffectKind`
        // (alias, sorts second) — the alias vanished from metadata
        // and every file that explicitly mounted it type-checked
        // against the action enum.  Fall through instead: both the
        // qualified key and the simple slot apply the RANKED
        // collision policy documented at the insert below.
        let simple_slot_was_occupied = meta.types.contains_key(&type_name);

        let generics = GenericParameters::new(&ty.type_params, module);
        let kind = match ty.kind {
            TypeKind::Record => {
                let fields: List<FieldDescriptor> = ty
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(ordinal, f)| {
                        // UNIFIED-CROSS-MODULE-TYPE-IDENTITY (T0533/T0109):
                        // a cross-module field type that codegen collapsed to
                        // `TypeRef::Concrete(TypeId::PTR)` renders
                        // `__opaque_type_14` (PTR is the shared unknown-carrier
                        // sentinel, never in the per-module `type_id_to_name`,
                        // so no id->name rewrite recovers it — why leg-3 was
                        // inert here).  Prefer the source-verbatim name codegen
                        // carried so the typechecker gets a rigid `Type::Named`
                        // instead of a fresh Var (the fresh Var makes records
                        // swallow every field and a stored-variant
                        // `match e.status` hash-fall-back to a wrong tag).
                        let rendered = type_ref_to_text_with_params(
                            f.declaration_type.as_ref().unwrap_or(&f.type_ref),
                            &type_id_to_name,
                            generics.names(),
                        );
                        // `__opaque_typeref` joins the list, and not as
                        // tidiness: it is what a `TypeRef::Rank2Function`
                        // renders to, and the verbatim carrier is the ONLY
                        // channel that keeps `fn<R>(Reducer<B, R>) ->
                        // Reducer<A, R>` apart from `fn(Reducer<B, R>) ->
                        // Reducer<A, R>`. Rendering from the TypeRef cannot:
                        // the local `R` and the enclosing `A`/`B` share one
                        // index space there (T0997).
                        let source_field = ty.source_declaration.as_ref().and_then(|declaration| {
                            if let verum_ast::TypeDeclBody::Record(fields) = &declaration.body {
                                fields.get(ordinal)
                            } else { None }
                        });
                        // The validated AST binds dependent field names and
                        // universes. Text is a display channel, not a substitute
                        // for that semantic declaration — symbolic array extents
                        // (`[T; N]`, `[Byte; SIZE]`) erase to slice shape on the
                        // ABI display channel while checked constant expressions
                        // (`[Byte; 2 + 2]`) normalize to decimal literals.
                        let ty = if let Some(field) = source_field {
                            format_source_abi_type(&field.ty)
                        } else if rendered.contains("__opaque_type_")
                            || rendered == "__opaque_typeref"
                        {
                            match module.strings.get(f.type_name) {
                                Some(carried) if !carried.is_empty() => carried.to_string(),
                                _ => rendered,
                            }
                        } else {
                            rendered
                        };
                        FieldDescriptor {
                            name: module
                                .strings
                                .get(f.name)
                                .map(Text::from)
                                .unwrap_or_default(),
                            ty: Text::from(ty),
                            declared_visibility: field_declared_visibility(f, module),
                            is_public: matches!(
                                f.visibility,
                                verum_vbc::types::Visibility::Public
                            ),
                        }
                    })
                    .collect();
                TypeDescriptorKind::Record { fields }
            }
            TypeKind::Sum => {
                let cases: List<VariantCase> = ty
                    .variants
                    .iter()
                    .map(|v| {
                        let payload = match v.kind {
                            VariantKind::Unit => Maybe::None,
                            VariantKind::Tuple => {
                                let mut tys: List<Text> = List::new();
                                if let Some(p) = &v.payload {
                                    tys.push(Text::from(type_ref_to_text_with_params(
                                        p,
                                        &type_id_to_name,
                                        generics.names(),
                                    )));
                                }
                                for f in v.fields.iter() {
                                    tys.push(Text::from(type_ref_to_text_with_params(
                                        f.declaration_type.as_ref().unwrap_or(&f.type_ref),
                                        &type_id_to_name,
                                        generics.names(),
                                    )));
                                }
                                // Generic-payload fallback: stale
                                // archives compiled before tuple-
                                // variant fields/payload were
                                // populated may still have empty
                                // `fields`/`payload` despite arity>0.
                                // Pad with the parent type's
                                // positional generic-param names so
                                // the descriptor lands at the correct
                                // arity.  Note: this fallback only
                                // works correctly for variants whose
                                // payloads happen to match positional
                                // params (rare); the field-populated
                                // path above is the load-bearing one
                                // for fresh archives.
                                if tys.is_empty() && v.arity > 0 {
                                    let arity = v.arity as usize;
                                    let mut filled = 0;
                                    for gp in ty.type_params.iter() {
                                        if filled >= arity {
                                            break;
                                        }
                                        if let Some(name) = module.strings.get(gp.name) {
                                            tys.push(Text::from(name));
                                            filled += 1;
                                        }
                                    }
                                    while filled < arity {
                                        tys.push(Text::from("_"));
                                        filled += 1;
                                    }
                                }
                                Maybe::Some(VariantPayload::Tuple(tys))
                            }
                            VariantKind::Record => {
                                let fields: List<FieldDescriptor> = v
                                    .fields
                                    .iter()
                                    .map(|f| FieldDescriptor {
                                        name: module
                                            .strings
                                            .get(f.name)
                                            .map(Text::from)
                                            .unwrap_or_default(),
                                        ty: Text::from(type_ref_to_text_with_params(
                                            f.declaration_type.as_ref().unwrap_or(&f.type_ref),
                                            &type_id_to_name,
                                            generics.names(),
                                        )),
                                        declared_visibility: field_declared_visibility(f, module),
                                        is_public: matches!(
                                            f.visibility,
                                            verum_vbc::types::Visibility::Public
                                        ),
                                    })
                                    .collect();
                                Maybe::Some(VariantPayload::Record(fields))
                            }
                        };
                        VariantCase {
                            name: module
                                .strings
                                .get(v.name)
                                .map(Text::from)
                                .unwrap_or_default(),
                            payload,
                        }
                    })
                    .collect();
                TypeDescriptorKind::Variant { cases }
            }
            TypeKind::Protocol => {
                // #130 Layer D — extract method signatures from the
                // protocol type's `variants` field.  Codegen at
                // `verum_vbc/src/codegen/mod.rs:8326-8367` encodes
                // each protocol method as a `VariantDescriptor`
                // whose `name` is the method name and whose `payload`
                // is `Some(TypeRef::Function { params, return_type, contexts })`.
                // Pre-fix `meta.protocols[name].required_methods` +
                // `default_methods` were hardcoded `List::new()` so
                // the eager `load_stdlib_from_metadata` path
                // (infer.rs:2178+) registered every protocol with an
                // empty methods map — `xs.into_iter().map(f)` then
                // failed at typecheck because `map` couldn't be
                // resolved as an Iterator method.
                //
                // We can't distinguish required vs default methods
                // from the VBC archive (codegen drops the
                // distinction at line 8326 — both default-body and
                // required-no-body items become variants with the
                // same shape).  Routing every method through
                // `required_methods` is correct for typecheck: the
                // `is_default` flag in `ProtocolMethod` only affects
                // whether the method is callable without an impl
                // override at compile time, and the typechecker's
                // `methods.get(name).map(|m| m.ty.clone())` lookup
                // ignores it — see infer.rs:#129 fallback branch at
                // ~line 47680.  Stdlib-agnostic per
                // `crates/verum_types/src/AGENTS.md`: every method
                // signature comes from the protocol's own variants,
                // not a hardcoded list.
                let required_methods: List<MethodSignature> = ty
                    .variants
                    .iter()
                    .filter_map(|v| {
                        let method_name = module
                            .strings
                            .get(v.name)
                            .map(Text::from)?;
                        let payload = v.payload.as_ref()?;
                        let (param_refs, ret_ref, ctx_refs) = match payload {
                            // Declaration flags, including async, come from
                            // method_dispatch below. The payload supplies the ABI.
                            TypeRef::Function {
                                params,
                                return_type,
                                contexts,
                                ..
                            } => (params.as_slice(), return_type.as_ref(), contexts.as_slice()),
                            _ => return None,
                        };
                        let params: List<ParamDescriptor> = param_refs
                            .iter()
                            .enumerate()
                            .map(|(idx, p_ref)| ParamDescriptor {
                                // VBC drops protocol-method param
                                // names at codegen time; positional
                                // synthetic names round-trip enough
                                // info for the typechecker (which
                                // matches by ordinal position, not
                                // name).
                                name: Text::from(format!("p{}", idx)),
                                ty: Text::from(type_ref_to_text_with_params(
                                    p_ref,
                                    &type_id_to_name,
                                    generics.names(),
                                )),
                                // Protocol-method payloads are bare
                                // TypeRefs — no default channel and
                                // no declared-spelling carry.
                                has_default: false,
                                default_literal: Maybe::None,
                                declared_ty: Text::default(),
                            })
                            .collect();
                        let return_type = Text::from(type_ref_to_text_with_params(
                            ret_ref,
                            &type_id_to_name,
                            generics.names(),
                        ));
                        let contexts: List<Text> = ctx_refs
                            .iter()
                            .filter_map(|cref| {
                                module
                                    .context_names
                                    .get(cref.0 as usize)
                                    .and_then(|sid| module.strings.get(*sid))
                                    .map(Text::from)
                            })
                            .collect();
                        Some(MethodSignature {
                            dispatch: v.method_dispatch?,
                            name: method_name,
                            params,
                            return_type,
                            contexts,
                        })
                    })
                    .collect();
                let default_method_names = match ty.source_declaration.as_ref().map(|declaration| &declaration.body) {
                    Some(verum_ast::TypeDeclBody::Protocol(body)) => body.declared_default_methods.clone(),
                    _ => List::new(),
                };

                // Resolve super-protocol names via type_id_to_name
                // (VBC encodes super-protocol references in
                // protocol-types' own `protocols` field per
                // codegen/mod.rs:8316-8322).  Stdlib-agnostic — names
                // come from the type table.
                let super_protocols: List<Text> = ty
                    .protocols
                    .iter()
                    .filter(|entry| is_superprotocol_edge(ty, entry))
                    .filter_map(|pi| {
                        type_id_to_name.get(pi.protocol.0).map(Text::from)
                    })
                    .collect();

                // A DEFINITION must not lose the name to a SHELL.
                //
                // The map is keyed by simple name, and a protocol is
                // re-exported under many module paths: `core::Debug`,
                // `core.sys::Debug`, `core.mem::Debug`, … each arrive as
                // a type descriptor with ZERO variants, while the one
                // real declaration (`core.base::Debug`) carries
                // `fmt_debug`. First-wins therefore parked an empty
                // shell in the slot, and EVERY protocol in the baked
                // metadata reported zero methods — measured across
                // Debug, Display, Iterator, Read, Write, Clone and Ord.
                //
                // Downstream that looked like unrelated defects: the
                // type checker had no protocol signatures at all, so
                // `e.fmt_debug(f)?` came back typed as a bare `Result`
                // and `?` rejected it with "`Result` does not implement
                // `Try`".
                //
                // The rule is structural, not a list of names: an entry
                // that carries methods replaces one that carries none.
                // Two entries that both carry methods keep first-wins,
                // which is the existing behaviour for genuine
                // duplicates.
                let protocol = ProtocolDescriptor {
                    name: type_name.clone(),
                    module_path: module_path.clone(),
                    // Same carry as the type branch above — a
                    // protocol IS a VBC type, so `ty.origin_module`
                    // is already decoded into `ty_module_path`.
                    origin_module_path: if ty_module_path.as_str()
                        != module_path.as_str()
                    {
                        Maybe::Some(ty_module_path.clone())
                    } else {
                        Maybe::None
                    },
                    generic_params: convert_generic_params(&generics, &type_id_to_name),
                    super_protocols: super_protocols.clone(),
                    associated_types: List::new(),
                    required_methods: required_methods.clone(),
                    default_methods: required_methods.iter().filter(|method| default_method_names.contains(&method.name)).cloned().collect(),
                    // #101 — span population deferred to a source-walk
                    // pass in `precompile.rs::write_core_metadata_alongside_archive`.
                    decl_span: verum_common::Maybe::None,
                };
                let mut register = |key: Text| {
                    let entry = meta.protocols.entry(key).or_insert_with(|| protocol.clone());
                    if entry.required_methods.is_empty() && !protocol.required_methods.is_empty() {
                        *entry = protocol.clone();
                    }
                };
                register(type_name.clone());
                if !protocol.required_methods.is_empty() {
                    register(verum_common::qualified_name::qualify_module_name(
                        ty_module_path.as_str(), type_name.as_str(),
                    ).into());
                }
                if ty.structural_context_methods.is_some() {
                    meta.declared_context_owners.insert(
                        verum_common::qualified_name::qualify_module_name(
                            ty_module_path.as_str(),
                            type_name.as_str(),
                        ),
                    );
                }
                if let Some(verum_ast::TypeDeclBody::Protocol(body)) =
                    ty.source_declaration.as_ref().map(|decl| &decl.body)
                {
                    for item in &body.items {
                        let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &item.kind else {
                            continue;
                        };
                        if decl.contexts.is_empty() {
                            continue;
                        }
                        if let Some(method) = required_methods
                            .iter()
                            .find(|m| m.name == decl.name.name && !m.contexts.is_empty())
                        {
                            record_declared_context_bindings(
                                &ty_module_path,
                                &decl.contexts,
                                &method.contexts,
                                &mut meta.declaration_context_bindings,
                            );
                        }
                    }
                }
                TypeDescriptorKind::Protocol {
                    super_protocols,
                    associated_types: List::new(),
                    required_methods,
                    default_methods: default_method_names,
                }
            }
            TypeKind::Newtype | TypeKind::Tuple | TypeKind::Unit | TypeKind::Function
            | TypeKind::Primitive | TypeKind::Array | TypeKind::Slice | TypeKind::Tensor => {
                TypeDescriptorKind::Opaque
            }
            TypeKind::Alias => {
                let target = ty
                    .alias_target
                    .as_ref()
                    .map(|target| Text::from(render_type_ref(
                        target,
                        &|id| {
                            let declaration = module.get_type(verum_vbc::types::TypeId(id))?;
                            let name = module.get_string(declaration.name)?;
                            let owner = declaration.origin_module.and_then(|sid| module.get_string(sid))
                                .unwrap_or(ty_module_path.as_str());
                            Some(verum_common::qualified_name::qualify_module_name(owner, name).to_string())
                        },
                        generics.names(),
                    )))
                    .unwrap_or_default();
                // T0533 — the alias TypeRef render is opaque
                // (`__opaque_type_<PTR>`) exactly when the target is a
                // cross-module type codegen collapsed to
                // `TypeRef::Concrete(TypeId::PTR)`.  Id PTR(14) is the
                // shared "unknown carrier" sentinel, never in the
                // per-module `type_id_to_name`, so no id->name rewrite can
                // recover it (why T0525 leg-3 / the first T0533 were
                // inert).  Prefer the source-verbatim name codegen carried:
                // `IoError` -> "StreamError", which
                // `parse_descriptor_type_string` turns into a rigid
                // `Type::Named` instead of a fresh var — closing the hole.
                let target = if ty.alias_target.is_none() || target.as_str().contains("__opaque_type_") {
                    match ty.alias_target_name.and_then(|sid| module.strings.get(sid)) {
                        Some(carried) => Text::from(carried),
                        None => target,
                    }
                } else {
                    target
                };
                TypeDescriptorKind::Alias { target }
            }
        };

        // #130 — populate `implements` from the VBC type
        // descriptor's `protocols` table.  Each entry's
        // `ProtocolImpl.protocol: ProtocolId` is an index into the
        // same module's type table (protocols ARE types).  Resolve
        // each ProtocolId → protocol name and gather them so the
        // typechecker's protocol-impl registration path
        // (`metadata.implementations` consumer at infer.rs:2401) and
        // dispatcher (`get_implementations(receiver)`) can see the
        // impl.  Pre-fix this list was hardcoded empty so every
        // `xs.into_iter().map(f)` chain failed at type-check.
        let implements: List<Text> = ty
            .protocols
            .iter()
            .filter(|entry| !is_superprotocol_edge(ty, entry))
            .filter_map(|pi| {
                type_id_to_name.get(pi.protocol.0).map(Text::from)
            })
            .collect();

        // A built-in scalar can carry protocol implementations from many files.
        // Those files own the implementations, never the scalar declaration.
        let builtin = ty.canonical_scalar_type_id(type_name.as_str()).is_some()
            || is_structural_method_owner(ty, type_name.as_str());
        let descriptor = TypeDescriptor {
            source_declaration: ty.source_declaration.clone(),
            is_public: matches!(
                ty.visibility,
                verum_vbc::types::Visibility::Public
            ),
            name: type_name.clone(),
            module_path: if builtin { Text::default() } else { module_path.clone() },
            // v2.12: the precise declaring file submodule rides in its own
            // field — `module_path` stays the entry path every existing
            // resolver route (variant registration, protocol loading,
            // reexport chains) keys on. Only module-surface queries read
            // the origin.
            origin_module_path: if !builtin && ty_module_path.as_str() != module_path.as_str() {
                Maybe::Some(ty_module_path.clone())
            } else {
                Maybe::None
            },
            generic_params: convert_generic_params(&generics, &type_id_to_name),
            kind,
            size: if ty.size > 0 {
                Maybe::Some(ty.size as usize)
            } else {
                Maybe::None
            },
            alignment: if ty.alignment > 0 {
                Maybe::Some(ty.alignment as usize)
            } else {
                Maybe::None
            },
            methods: List::new(),
            implements,
            // #101 — span population deferred to source-walk pass.
            decl_span: Maybe::None,
            // FUNDAMENTAL #3 — propagate the transparent-wrapper flag
            // from the VBC type descriptor.  Downstream typechecker
            // lazy loader keys `__newtype_inner_X` registration on this
            // bit; without the propagation, archive-loaded `type
            // FileDesc is (Int);` lost its newtype identity at the
            // typechecker boundary and every `FileDesc.STDIN.0` site
            // failed with `cannot index type 'FileDesc'`.
            is_transparent_wrapper: ty.is_transparent_wrapper,
            resource_discipline: ty.resource_discipline,
        };
        // Collision policy (deterministic, documented):
        //
        // * SIMPLE slot — strict FIRST-WINS in sorted-walk order,
        //   byte-identical to the pre-MOUNT-TYPE-AUTHORITY-1
        //   behavior (the early-continue skipped every repeat, so
        //   the first registrant always owned the slot).  The simple
        //   slot is the global last-resort surface for UNMOUNTED
        //   files; scores of suites pin its historic owners, so its
        //   occupancy must not change.  Files that MOUNT a collision
        //   loser resolve through the qualified keys instead — that
        //   is the fix.
        //
        // * QUALIFIED `<module>.<Name>` key — RANKED, order-
        //   independent within the module walk:
        //     2  forward alias  (`type Span is MetaSpan;` — target's
        //        base name differs from the alias's own name; a
        //        deliberate name-forward)
        //     1  structural     (record / variant / protocol / …)
        //     0  self-forward alias (`Ordering` →
        //        `core.base.Ordering` — re-export plumbing emitted
        //        alongside the real declaration in the SAME archive
        //        module; its target renders as a DOTTED name the
        //        checker cannot chase, so it must never own the
        //        qualified slot when the module also carries the
        //        structural descriptor)
        //   A slot is replaced only by a STRICTLY higher-ranked
        //   incoming descriptor; ties keep the first occupant.
        let rank = |kind: &TypeDescriptorKind, name: &Text| -> u8 {
            match kind {
                TypeDescriptorKind::Alias { target } => {
                    let base = target
                        .as_str()
                        .split('<')
                        .next()
                        .unwrap_or("");
                    let last_seg =
                        base.rsplit('.').next().unwrap_or(base).trim();
                    if last_seg == name.as_str() { 0 } else { 2 }
                }
                _ => 1,
            }
        };
        // T0724: how much TYPE information a record descriptor carries.
        //
        // The archive holds SEVERAL descriptors per type name: the declaring
        // module's, with real field types, and one per CONSUMING module,
        // whose fields all carry `Concrete(TypeId::UNIT)` — the
        // `FieldDescriptor::default()` type_ref. Both are `Record`, so
        // `rank` above scores them equal and the sorted-walk order decides.
        // When a consumer sorted first, `meta.types` ended up holding the
        // degraded copy, and user code constructing that stdlib record got
        // `E400: field 'n' ... expected 'Unit'` — measured on RsaPublicKey,
        // TableStats and Cost, against the SHIPPED archive only (the library
        // bakes itself from source and never sees it).
        let field_fidelity = |kind: &TypeDescriptorKind| -> usize {
            match kind {
                TypeDescriptorKind::Record { fields } => fields
                    .iter()
                    .filter(|f| !f.ty.is_empty() && f.ty.as_str() != "Unit")
                    .count(),
                _ => 0,
            }
        };
        // Strictly repairing: replaces ONLY an entry that carries no type
        // information at all, and only with one that carries some. It cannot
        // change which type owns a contested simple name — both candidates
        // here are the same name — so the first-wins occupancy the suites
        // pin is preserved.
        let repairs_degraded = |existing: &TypeDescriptor, incoming: &TypeDescriptor| -> bool {
            matches!(existing.kind, TypeDescriptorKind::Record { .. })
                && matches!(incoming.kind, TypeDescriptorKind::Record { .. })
                && field_fidelity(&existing.kind) == 0
                && field_fidelity(&incoming.kind) > 0
        };
        let incoming_rank = rank(&descriptor.kind, &type_name);
        // Capture source authority before any compatibility binding can
        // discard a candidate. The ambient simple slot may belong to a
        // homonym while a qualified slot already contains an imported copy.
        let declaration_key = type_declaration_key(&descriptor);
        let score = |ty: &TypeDescriptor| (
            type_declaration_priority(ty),
            ty.source_declaration.is_some(),
            rank(&ty.kind, &ty.name),
            field_fidelity(&ty.kind),
        );
        if declarations.get(&declaration_key).is_none_or(|known| score(&descriptor) > score(known)) {
            declarations.insert(declaration_key, descriptor.clone());
        }
        let qualified_key: Text =
            format!("{}.{}", module_name, type_name).into();
        let prefer_qualified = |key: &Text, existing: &TypeDescriptor| {
            let incoming_owns_key = type_declaration_key(&descriptor) == *key;
            let existing_owns_key = type_declaration_key(existing) == *key;
            if incoming_owns_key != existing_owns_key {
                incoming_owns_key
            } else {
                incoming_rank > rank(&existing.kind, &type_name)
                    || repairs_degraded(existing, &descriptor)
            }
        };
        let is_archive_owner_module = |archive_module: &str, origin_module: &str| -> bool {
            let matches_prefix = |parent: &str, child: &str| {
                child == parent
                    || child
                        .strip_prefix(parent)
                        .is_some_and(|rest| rest.starts_with('.'))
            };
            let norm_archive = archive_module.strip_prefix("core.").unwrap_or(archive_module);
            let norm_origin = origin_module.strip_prefix("core.").unwrap_or(origin_module);
            matches_prefix(archive_module, origin_module) || matches_prefix(norm_archive, norm_origin)
        };
        // Only publish `<module_name>.<Type>` when `module_name` actually owns
        // `ty` (directly or as its directory bundle). Imported prelude/foreign
        // copies carried in a consumer VBC module's type table belong to their
        // declaring `ty_module_path`, never to the importing consumer module;
        // publishing them under every consumer's prefix bloats `CoreMetadata`
        // by ~180k duplicate AST entries (~600 MB) and exceeds the byte budget.
        if !builtin && is_archive_owner_module(module_name, ty_module_path.as_str()) {
            let insert_qualified = meta.types.get(&qualified_key)
                .is_none_or(|existing| prefer_qualified(&qualified_key, existing));
            if insert_qualified {
                meta.types.insert(qualified_key, descriptor.clone());
            }
        }
        // v2.12 TYPE-ORIGIN-MODULE (T0555): ALSO register under the FILE
        // submodule's qualified key (`...native.ext.hooks.AuthAction`) so
        // mount-scoped consumers of the file submodule resolve; the
        // entry-level key above stays for compatibility. Same ranked
        // collision policy.
        if !builtin && ty_module_path.as_str() != module_name {
            let file_qualified: Text =
                format!("{}.{}", ty_module_path, type_name).into();
            let insert_file_q = meta.types.get(&file_qualified)
                .is_none_or(|existing| prefer_qualified(&file_qualified, existing));
            if insert_file_q {
                meta.types.insert(file_qualified, descriptor.clone());
            }
        }
        let simple_needs_repair = meta
            .types
            .get(&type_name)
            .is_some_and(|existing| repairs_degraded(existing, &descriptor));
        // A built-in record's declared owner outranks an impl-only scalar
        // carrier or a foreign same-spelled type in its unqualified slot.
        let existing = meta.types.get(&type_name);
        let canonical_record = builtin_record_declaration(&descriptor)
            && !existing.is_some_and(builtin_record_declaration);
        let canonical_scalar = builtin && existing.is_some_and(|other|
            !other.module_path.is_empty() && !builtin_record_declaration(other));
        if !simple_slot_was_occupied || simple_needs_repair || canonical_record || canonical_scalar {
            meta.types.insert(type_name.clone(), descriptor);
        }
        // Declaration-order list records each SIMPLE name once —
        // collision repeats (which now fall through to here for
        // their qualified insert) must not duplicate the entry the
        // first registrant already pushed.
        if !simple_slot_was_occupied {
            meta.type_declaration_order.push(type_name);
        }

        collect_type_impls(
            ty,
            module,
            module_name,
            implementations,
            &type_id_to_name,
            &fn_names_by_id,
        );
    }

    // Pass 2: functions.
    //
    // Task #16 reland blocker #3: filter out stage-1/stage-2 stub
    // FunctionDescriptors so they don't propagate into
    // `metadata.functions`.  Stubs live in two sentinel FunctionId
    // ranges reserved by `stdlib_bootstrap::pre_register_canonical_*`:
    //
    //   * Stage 1 (canonical-type static-method stubs):
    //        [STAGE1_BASE - WIDTH, STAGE1_BASE] where
    //        STAGE1_BASE = u32::MAX - 0x40_0000 (0xFFBF_FFFF).
    //   * Stage 2 (stdlib variant-constructor stubs):
    //        [STAGE2_BASE - WIDTH, STAGE2_BASE] where
    //        STAGE2_BASE = u32::MAX - 0xC0_0000 (0xFF3F_FFFF).
    //
    // Stubs are codegen-context entries only — they should NEVER
    // appear in the per-module compiled bytecode set.  When they
    // leaked into `module.functions` during the first reland
    // attempt, the typechecker's lazy-load (`register_inherent_methods_from_metadata`)
    // saw them as real descriptors with `parent_type_name` that
    // disrupted the canonical lookup (`Int.checked_add` regressed
    // at typecheck despite Int not being in the stage-1
    // canonical-types set — stubs for OTHER canonical types' static
    // methods polluted the metadata function table and the
    // typechecker mis-attributed methods across types).
    //
    // The runtime sentinel handler at
    // `verum_vbc::interpreter::dispatch_table::handlers::calls::handle_call`
    // (commit `b5f5462d4`) catches stuck stubs at the dispatch
    // boundary; THIS filter catches them at the metadata-emission
    // boundary so they never reach the typechecker's lazy-load
    // path either.  Both gates together make stage-1+2 reland
    // safe.
    // Filter STUBS only — `bytecode_length == 0` AND sentinel-range
    // ID together identify unresolved stage-1/2 stubs.  Real bodies
    // assigned a sentinel ID by the stub-overwrite-gate overlay path
    // have `bytecode_length > 0` and pass through.  See the matching
    // empty-body gate in `verum_vbc::codegen::push_function_dedup`
    // (commit history under task #16) for the rationale that closed
    // the `f98f7ea49` revert's `Int.checked_add` regression.
    const STAGE1_STUB_BASE: u32 = u32::MAX - 0x40_0000;
    const STAGE2_STUB_BASE: u32 = u32::MAX - 0xC0_0000;
    const STUB_RANGE_WIDTH: u32 = 0x10_0000;
    let is_stub_id = |id: u32| -> bool {
        let in_stage1 = id <= STAGE1_STUB_BASE && id >= STAGE1_STUB_BASE - STUB_RANGE_WIDTH;
        let in_stage2 = id <= STAGE2_STUB_BASE && id >= STAGE2_STUB_BASE - STUB_RANGE_WIDTH;
        in_stage1 || in_stage2
    };
    let mut scalar_method_owners = std::collections::BTreeSet::new();
    // Several primitive spellings may share an ABI slot. Conflicting nominal
    // declarations at the same numeric ID do not identify a method receiver.
    let scalar_id = |ty: &verum_vbc::types::TypeDescriptor|
        module.get_string(ty.name).and_then(|name| ty.canonical_scalar_type_id(name));
    let mut parent_by_id = HashMap::new();
    let mut first_type_by_id: HashMap<u32, &verum_vbc::types::TypeDescriptor> =
        HashMap::with_capacity(module.types.len());
    for ty in &module.types {
        first_type_by_id.entry(ty.id.0).or_insert(ty);
        let slot = parent_by_id.entry(ty.id).or_insert(Some(ty));
        if let Some(previous) = *slot
            && (previous.kind != ty.kind || previous.name != ty.name || previous.origin_module != ty.origin_module)
            && !(scalar_id(previous) == Some(ty.id) && scalar_id(ty) == Some(ty.id))
        {
            *slot = None;
        }
    }
    for fn_desc in &module.functions {
        // The implementation telescope publishes its generic member. No
        // nominal type or module-level declaration owns this executable slot.
        if open_methods.contains(&fn_desc.id.0) || non_exported_helpers.contains(&fn_desc.id.0) {
            continue;
        }
        if fn_desc.closure_capture_count.is_some() {
            // Generated closure bodies have no module-level declaration. The
            // validated role does not remove them from the executable archive.
            continue;
        }
        if fn_desc.declaration_identity.as_ref().is_some_and(|identity| identity.lexical_parent.is_some()) {
            continue;
        }
        if is_stub_id(fn_desc.id.0) && fn_desc.bytecode_length == 0 {
            continue;
        }
        let simple_name = match module.strings.get(fn_desc.name) {
            Some(s) => Text::from(s),
            None => continue,
        };
        // Diagnostic (VERUM_TRACE_ITERFN, T0665): every function descriptor
        // this loop actually sees, with the module it arrives under. Five
        // PUBLIC core.math.elementary fns carry only one metadata
        // registration where their siblings carry two; the one they lack is
        // written from this loop. If they never appear here they are absent
        // from the archive's function table altogether.
        if std::env::var("VERUM_TRACE_ITERFN").is_ok() {
            eprintln!("[iterfn] {}|{}", module_name, simple_name.as_str());
        }
        let simple_already_registered = meta.functions.contains_key(&simple_name);

        // Built-in receivers share ABI IDs (e.g. Byte/UInt8). Keep the
        // declared spelling only when its ABI identity agrees with the
        // method's actual receiver. Free functions never acquire an owner.
        let receiver = match fn_desc.parent_type.and_then(|id| parent_by_id.get(&id)) {
            Some(None) => continue,
            slot => slot.copied().flatten(),
        };
        let fn_origin = fn_desc
            .origin_module
            .and_then(|sid| module.strings.get(sid));
        let spelled_scalar = simple_name
            .as_str()
            .rsplit_once('.')
            .and_then(|(owner_prefix, _)| {
                let scalar_leaf = match owner_prefix.rsplit_once('.') {
                    None => owner_prefix,
                    Some((mod_prefix, leaf))
                        if Some(mod_prefix) == fn_origin || mod_prefix == module_name =>
                    {
                        leaf
                    }
                    Some(_) => return None,
                };
                verum_vbc::types::TypeId::from_well_known_scalar_name(scalar_leaf)
                    .map(|id| (scalar_leaf, id))
            });
        let receiver_name = receiver.and_then(|ty| module.get_string(ty.name));
        let scalar_receiver = spelled_scalar.and_then(|(name, id)| {
            // Pointer-sized integers (`ISize`/`USize`) share ABI carrier
            // `TypeId::PTR (14)`, while declaration-interface receivers lower
            // them to their signed/unsigned numeric identity (`I64`/`U64`).
            let declared_id = if id == verum_vbc::types::TypeId::PTR {
                verum_vbc::types::TypeId::from_well_known_scalar_name(
                    verum_common::well_known_types::type_names::canonical_identity_name(name),
                )
                .unwrap_or(id)
            } else {
                id
            };
            let matching_id =
                fn_desc.parent_type.filter(|&pid| pid == id || pid == declared_id)?;
            receiver
                .is_none_or(|ty| {
                    receiver_name.and_then(|declared| ty.canonical_scalar_type_id(declared))
                        == Some(matching_id)
                })
                .then_some(name)
        });
        let parent_type: Maybe<Text> = scalar_receiver.map(Text::from).or_else(|| {
            let receiver = receiver?;
            let name = receiver_name?;
            // A genuine nominal homonym still owns its module-qualified
            // methods. A contradictory scalar descriptor cannot grant either
            // spelling the method.
            (receiver.kind != TypeKind::Primitive
                && spelled_scalar.is_none_or(|(spelling, _)| spelling == name)).then(|| name.into())
        });
        if spelled_scalar.is_some() && fn_desc.parent_type.is_some() && parent_type.is_none() {
            continue;
        }
        let declaring_parent = parent_type.as_ref().map(|parent| {
            if scalar_receiver.is_some() {
                scalar_method_owners.insert(parent.clone());
                parent.clone()
            } else if receiver.is_some_and(|ty| is_structural_method_owner(ty, parent.as_str())) {
                parent.clone()
            } else {
                let owner = receiver.and_then(|ty| ty.origin_module)
                    .and_then(|id| module.get_string(id)).unwrap_or(module_name);
                Text::from(join_module_path(owner, parent.as_str()))
            }
        });

        let params: List<ParamDescriptor> = fn_desc
            .params
            .iter()
            .enumerate()
            .map(|(index, p)| {
                let semantic = fn_desc.semantic_parameter_types()
                    .and_then(|params| params[index].as_ref())
                    .and_then(|ty| {
                        // A bare callable generic retains its structural bound
                        // in the ABI descriptor; declared_ty reconnects its result.
                        let ty = match (ty, &p.type_ref) {
                            (TypeRef::Generic(_), bound @ TypeRef::Function { .. }) => bound,
                            _ => ty,
                        };
                        declaration_type_to_text(ty, &declaration_names)
                    });
                let rendered = type_ref_to_text(&p.type_ref, &type_id_to_name);
                // PARAMNAME-CARRY (T0701): the v2.10 source-verbatim
                // declared spelling.  Two uses:
                //  * `declared_ty` — always surfaced so the scheme
                //    builder can reconnect a fn-bounded generic
                //    (`f: F`, expanded structurally in `ty`) with a
                //    return type that names `F`;
                //  * `ty` REPAIR — when the TypeRef render is lossy
                //    (`__opaque_type_` = PTR-collapsed identity), the
                //    carried spelling is strictly better.  Mirrors the
                //    record-FIELD repair in `register_module_metadata`.
                // T1543: this optional channel uses EMPTY as absence.
                // String-table slot zero itself holds the module name;
                // reading it would invent a declaration and could replace
                // an opaque-returning Function with that nominal string.
                let carried = if p.type_name == verum_vbc::types::StringId::EMPTY {
                    None
                } else {
                    module.strings.get(p.type_name)
                }
                .filter(|s| !s.is_empty())
                .map(|s| s.to_string());
                let ty = match (semantic, &carried) {
                    (Some(semantic), _) => semantic.to_string(),
                    (_, Some(v)) if rendered.contains("__opaque_type_") => v.clone(),
                    // Legacy or unsupported declarations lack semantic types.
                    // Their ABI descriptors can erase the reference wrapper.
                    (_, Some(v)) if v.as_str().starts_with('&') && !rendered.starts_with('&') => {
                        v.clone()
                    }
                    // T0108/T0188/T0133: RAW-POINTER spellings are the same
                    // lossy class — VBC TypeRefs have no pointer form, so a
                    // `*const Byte` param renders through whatever type-id
                    // the codegen pinned (measured: the MODULE-named
                    // descriptor — the checker then demanded
                    // 'core.intrinsics' as the param type and every mounted
                    // pointer intrinsic failed its pin). The carried
                    // declared spelling is the truth.
                    (_, Some(v))
                        if (v.as_str().starts_with("*const ")
                            || v.as_str().starts_with("*mut "))
                            && !rendered.starts_with('*') =>
                    {
                        v.clone()
                    }
                    _ => rendered,
                };
                ParamDescriptor {
                    name: module
                        .strings
                        .get(p.name)
                        .map(Text::from)
                        .unwrap_or_default(),
                    ty: Text::from(ty),
                    // BAKED-DEFAULT-ARG-1: surface the descriptor's
                    // default channel to the typechecker.
                    has_default: p.default.is_some(),
                    default_literal: p
                        .default
                        .map(|cid| render_param_default(module, cid))
                        .unwrap_or(Maybe::None),
                    declared_ty: carried
                        .map(|s| Text::from(s.as_str()))
                        .unwrap_or_default(),
                }
            })
            .collect();
        // SLICE-METHOD-TYPECHECK-E400 (#51): VBC TypeRefs have NO
        // slice form — `slice() -> &[T]` degrades to bare "List"
        // through the render, and the typechecker's metadata-loaded
        // scheme then types chained-slice receivers as List<_>.
        // RETNAME-CARRY (v2.6) holds the source-verbatim return name;
        // prefer it EXACTLY for the lossy class (slice/array spellings
        // containing '[') — broader verbatim use would leak `Self` /
        // local aliases that the TypeRef render correctly normalises.
        let rendered_return = type_ref_to_text(&fn_desc.return_type, &type_id_to_name);
        // T0701 widening: ALSO prefer the carried verbatim when the
        // TypeRef render is `__opaque_type_`-lossy — there the render
        // has already LOST the identity (PTR-collapsed `Self` /
        // cross-module type), so "would leak Self" flips from a risk
        // into the point: `MappedIter<Self, F>` reaches the scheme
        // builder, which substitutes Self with the parent type and
        // reconnects `F` via the param carry.  Renders without either
        // marker keep the normalised TypeRef spelling as before.
        let carried_return = fn_desc
            .return_type_name
            .and_then(|sid| module.strings.get(sid))
            .filter(|s| {
                // The legacy display spelling erases fixed array extents.
                // A positive VBC extent is exact; zero can also mean unresolved.
                (s.contains('[') && !matches!(fn_desc.return_type, TypeRef::Array { length: 1.., .. }))
                    || rendered_return.contains("__opaque_type_")
                    // T0108: raw-pointer returns are the param-side class
                    // exactly (`ptr_offset -> *const T` rendered through
                    // the module-named descriptor id).
                    || ((s.starts_with("*const ") || s.starts_with("*mut "))
                        && !rendered_return.starts_with('*'))
                    // T0705: tiered-reference returns are the SAME lossy
                    // class. `core.base.memory.alloc_zeroed` is declared
                    // `-> &unsafe Byte`, but the TypeRef render collapses
                    // the reference wrapper and the baked descriptor said
                    // `-> Byte` — so the checker typed the call's result
                    // as the POINTEE, and every
                    // `ptr_offset(alloc_zeroed(..), i)` died with
                    // "expected '*const _', found 'UInt8'", killing all
                    // 61 base/memory/cbgr_test siblings at typecheck. The
                    // verbatim source string carries the full spelling;
                    // admit it exactly as the raw-pointer arm above does.
                    || ((s.starts_with("&unsafe ")
                        || s.starts_with("&checked ")
                        || s.starts_with("&mut ")
                        || (s.starts_with('&') && !s.starts_with("&<")))
                        && !rendered_return.starts_with('&'))
                    // T0701: a NESTED reference the TypeRef render
                    // collapsed (`-> Maybe<&mut I.Item>` renders as
                    // `Maybe<::Item<_>>`) is the same lossy class as
                    // the top-level T0705 arm above — the scheme
                    // consumer needs the `&mut` to type the payload as
                    // a slot, and only the verbatim spelling still has
                    // it.
                    || (s.contains('&') && !rendered_return.contains('&'))
                    // R3/T0707: THE PTR CARRIER IS THE SAME LOSSY CLASS,
                    // and the guard above tested for the SPELLING of the
                    // loss rather than the loss itself. `Self` that the
                    // self-aware mapper failed to resolve becomes
                    // `TypeRef::Concrete(TypeId::PTR)`, and `PTR`,
                    // `USize` and `ISize` are the SAME id (14,
                    // `types.rs:390`). When nothing NAMES 14 the render
                    // says `__opaque_type_14` and the arm above already
                    // prefers the verbatim — which is why a bake without
                    // any id-14 impl looked correct. The moment
                    // `core/base/primitives.vr` declares
                    // `implement Eq for ISize` the id acquires a name,
                    // the render says `PeekableIter<ISize>`, the
                    // `__opaque_type_` test fails, and the WRONG half
                    // wins: 56 adapter entries in the shipped archive.
                    // Measured by swapping that one block — `USize` in
                    // its place renders `PeekableIter<USize>`, `Int8`
                    // (a different id) shows nothing.
                    //
                    // A genuine `-> USize` return is safe here: its
                    // carried spelling is `USize` too, so preferring it
                    // changes nothing.
                    || type_ref_mentions_ptr_carrier(&fn_desc.return_type)
            });
        let semantic_return = fn_desc.semantic_return.as_ref()
            .and_then(|ty| declaration_type_to_text(ty, &declaration_names));
        let return_type = match (semantic_return, carried_return) {
            (Some(semantic), _) => semantic,
            (_, Some(verbatim)) => {
                // The carried spelling wins because the RENDER lost
                // something — but it can be lossy in the other
                // direction: it is a bare name, while the descriptor
                // still holds the instantiation.
                //
                // `StreamError.fmt_debug` is declared
                // `-> Result<(), FormatError>`. The descriptor records
                // `Instantiated { base, args: [Unit, FormatError] }`,
                // the render came back `__opaque_type_516<…>` (the base
                // id is not in this module's name table), so the filter
                // above preferred the carried `Result` — and the type
                // arguments were dropped on the floor. The checker then
                // typed every such call as a bare `Result`, and `?`
                // rejected it: "`Result` does not implement `Try`".
                //
                // When both halves are lossy, take the good half of
                // each: the carried BASE name with the rendered ARGS.
                // Structural — it reads the descriptor's own shape and
                // names no type.
                let args_suffix = rendered_return
                    .find('<')
                    .filter(|_| rendered_return.ends_with('>'))
                    .map(|i| &rendered_return[i..]);
                match args_suffix {
                    Some(args) if !verbatim.contains('<') && !verbatim.contains('[') => {
                        Text::from(format!("{verbatim}{args}"))
                    }
                    _ => Text::from(verbatim),
                }
            }
            (_, None) => Text::from(rendered_return),
        };

        // Task #21 — disambiguate aliased-TypeId types in param /
        // return rendering using the (just-resolved) parent_type as
        // the user-visible context.  For `UInt8.wrapping_add`, the
        // `Byte` rendered text gets rewritten to `UInt8` so the
        // typechecker's `register_inherent_methods_from_metadata`
        // builds the function signature with the correct
        // user-visible types and the call-site `v: UInt8;
        // v.wrapping_add(b: UInt8)` unifies.
        //
        // The rewrite is bidirectional: a `Byte.<m>` method's
        // `UInt8` references get rewritten to `Byte`.  Other
        // aliased pairs (e.g. USize / ISize / Ptr share TypeId(14)
        // but live in distinct user-facing namespaces) are NOT
        // rewritten because the spec separates them — only Byte
        // and UInt8 are spec-aliased via `public type Byte is
        // UInt8;` in `core/base/mod.vr`.
        let rewrite_aliased_typeid = |s: &Text, target: &str, alias: &str| -> Text {
            if !s.as_str().contains(alias) {
                return s.clone();
            }
            // Word-bounded replace: only swap "Byte" tokens, not
            // "Bytes" (List<Byte>) or "ByteCount" or similar.
            let mut out = String::with_capacity(s.as_str().len());
            let bytes = s.as_str().as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                if bytes[i..].starts_with(alias.as_bytes()) {
                    let end = i + alias.len();
                    let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_';
                    let after_ok = end == bytes.len()
                        || !bytes[end].is_ascii_alphanumeric() && bytes[end] != b'_';
                    if before_ok && after_ok {
                        out.push_str(target);
                        i = end;
                        continue;
                    }
                }
                out.push(bytes[i] as char);
                i += 1;
            }
            Text::from(out.as_str())
        };
        let (params, return_type) = if let Some(parent_name) = scalar_receiver {
            let (target, alias) = match parent_name {
                "UInt8" => Some(("UInt8", "Byte")),
                "Byte" => Some(("Byte", "UInt8")),
                _ => None,
            }
            .unwrap_or(("", ""));
            if !target.is_empty() {
                let params: List<ParamDescriptor> = params
                    .into_iter()
                    .map(|p| ParamDescriptor {
                        name: p.name.clone(),
                        ty: rewrite_aliased_typeid(&p.ty, target, alias),
                        has_default: p.has_default,
                        default_literal: p.default_literal.clone(),
                        declared_ty: rewrite_aliased_typeid(
                            &p.declared_ty,
                            target,
                            alias,
                        ),
                    })
                    .collect();
                let return_type = rewrite_aliased_typeid(&return_type, target, alias);
                (params, return_type)
            } else {
                (params, return_type)
            }
        } else {
            (params, return_type)
        };

        // Pillar-3 increment 1 (ARRAY-ITER-CONCRETIZE-1) — CARRY the
        // impl-block generic names on method descriptors.  The parent
        // type's `type_params` ARE the impl-block generics: the
        // type-decl pass registers `implement<T> [T]`'s `<T>` into the
        // parent TypeDescriptor, and `compile_function`'s
        // `method_generic_param_map` numbers exactly those params
        // FIRST (ids `0..k`) when resolving method param/return
        // TypeRefs — so the serialised `__generic_i` placeholders
        // with `i < k` are impl-level BY CONSTRUCTION.  The
        // typechecker's metadata scheme-birth site uses this to
        // order impl-level TypeVars first and set `impl_var_count`
        // (the split is unrecoverable from the strings alone —
        // see the field's doc in `verum_types::core_metadata`).
        let impl_generic_names: List<Text> = fn_desc
            .parent_type
            .and_then(|tid| first_type_by_id.get(&tid.0).copied())
            .map(|parent_ty| {
                parent_ty
                    .type_params
                    .iter()
                    .filter_map(|tp| module.strings.get(tp.name).map(Text::from))
                    .collect()
            })
            .unwrap_or_default();

        // v2.13 FN-ORIGIN-MODULE: the declaring FILE submodule, the
        // free-function twin of the type branch's `ty_module_path`.
        // Pre-2.13 archives decode `origin_module = None` and this
        // falls back to the entry path — the previous behaviour.
        let fn_module_path: Text = fn_desc
            .origin_module
            .and_then(|sid| module.strings.get(sid))
            .map(Text::from)
            .unwrap_or_else(|| module_path.clone());

        // Type checking consumes source member names. The original VBC name
        // remains an index key for impl records that refer to this exact body.
        let source_member = declaring_parent.as_ref().and_then(|_| fn_desc.declaration_identity.as_ref())
            .and_then(|identity| module.get_string(identity.source_name));
        let descriptor_name = match (&declaring_parent, source_member) {
            (Some(parent), Some(member)) if simple_name.as_str().rsplit('.').next() != Some(member) =>
                format!("{parent}.{member}").into(),
            _ => simple_name.clone(),
        };
        let contexts: List<Text> = fn_desc
            .contexts
            .iter()
            .filter_map(|cref| {
                module
                    .context_names
                    .get(cref.0 as usize)
                    .and_then(|sid| module.strings.get(*sid))
                    .map(Text::from)
            })
            .collect();
        if !contexts.is_empty()
            && let Some(sig) = fn_desc.source_signature.as_ref()
        {
            record_declared_context_bindings(
                &fn_module_path,
                &sig.contexts,
                &contexts,
                &mut meta.declaration_context_bindings,
            );
        }
        let descriptor = FunctionDescriptor {
            source_signature: fn_desc.source_signature.clone(),
            is_public: matches!(
                fn_desc.visibility,
                verum_vbc::types::Visibility::Public
            ),
            name: descriptor_name,
            module_path: module_path.clone(),
            origin_module_path: if fn_module_path.as_str() != module_path.as_str() {
                Maybe::Some(fn_module_path.clone())
            } else {
                Maybe::None
            },
            generic_params: convert_generic_params(
                &GenericParameters::new(&fn_desc.type_params, module),
                &type_id_to_name,
            ),
            params,
            return_type,
            contexts,
            is_async: fn_desc
                .properties
                .contains(verum_vbc::types::PropertySet::ASYNC),
            is_unsafe: fn_desc.source_signature.as_ref().is_some_and(|source| source.is_unsafe),
            intrinsic_id: Maybe::None,
            parent_type: declaring_parent.clone(),
            impl_generic_names,
            // Empty legacy VBC rosters do not prove a declaration slot kind.
            explicit_type_param_ids: (!fn_desc.explicit_type_param_ids.is_empty()).then(||
                fn_desc.explicit_type_param_ids.iter().map(|id| id.map(|id| id.0)).collect()),
            // #97 — round-trip the const-storage marker.
            is_const: fn_desc.is_const,
            // #101 — span population deferred to source-walk pass.
            decl_span: Maybe::None,
        };

        // Mirror the SIMPLE method name (no `Type.` prefix) into
        // the parent type's `methods` list, and ALSO register the
        // descriptor under the simple name as a fallback lookup
        // key for `register_inherent_methods_from_metadata`.
        // Pre-fix the methods list contained `"Text.with_capacity"`
        // (the qualified VBC function name as-stored) but the
        // typechecker dispatches methods by simple name
        // (`with_capacity`), so the inherent_methods bucket lookup
        // never matched — every `text.with_capacity(n)` call site
        // failed `no method named with_capacity found for type Text`.
        let mut stored_under_declared = false;
        if let (Some(parent_name), Some(declaring_parent)) = (&parent_type, &declaring_parent) {
            let simple_method_name: Text = source_member
                .unwrap_or_else(|| simple_name.as_str().rsplit('.').next().unwrap_or(simple_name.as_str())).into();
            // Preserve the declaring type in a collision-immune method key.
            // A bare Container.new slot cannot distinguish alpha.Container from
            // beta.Container, even when both type descriptors survived import.
            let declaring_key: Text = format!("{declaring_parent}.{simple_method_name}").into();
            register_declared_function(meta, declaring_key.clone(), &descriptor);
            stored_under_declared = meta.functions.get(&declaring_key).is_some_and(|existing| {
                existing.source_signature == descriptor.source_signature
                    && existing.origin_module_path == descriptor.origin_module_path
                    && existing.module_path == descriptor.module_path
            });
            // Also alias the descriptor under the qualified key so
            // `register_inherent_methods_from_metadata`'s
            // `metadata.functions.get("Text.with_capacity")` finds it.
            // Keep the simple-name slot first-wins for free fns.
            // The archive strips bodies from source signatures. Retain the
            // presence of the selected definition independently of that
            // signature. A forward declaration can also contain a return stub.
            if stored_under_declared && fn_desc.params.is_empty()
                && fn_desc.has_source_body && fn_desc.has_definition()
                && fn_desc.intrinsic_name.is_none() && !fn_desc.is_generator
                && let (Some(parent), Some(source)) = (receiver, fn_desc.source_signature.as_deref())
                && parent.kind == TypeKind::Record && parent.type_params.is_empty()
                && fn_desc.semantic_return.as_ref().unwrap_or(&fn_desc.return_type)
                    == &TypeRef::Concrete(parent.id)
                && meta.matches_nullary_record_factory(declaring_parent, &fn_module_path, source)
                && parent.source_inherent_implementations.iter().any(|header|
                    header.origin_module() == fn_module_path.as_str()
                        && header.declaration_ref().is_ok_and(|block| block.items.iter().any(|item|
                            matches!(&item.kind, verum_ast::decl::ImplItemKind::Function(function) if function == source))))
            {
                meta.nullary_record_factories.insert(declaring_key.clone(), source.span);
            }
            let qualified_key: Text =
                format!("{}.{}", parent_name, simple_method_name).into();
            if !meta.functions.contains_key(&qualified_key) {
                meta.functions.insert(qualified_key, descriptor.clone());
            }
        } else if !module_path.is_empty() {
            // The archive entry may aggregate several source files. Preserve
            // the declaring file and inline-module owner as a lookup key.
            let declaring_key: Text =
                join_module_path(fn_module_path.as_str(), simple_name.as_str()).into();
            register_declared_function(meta, declaring_key, &descriptor);
            // Free function — register under MODULE-qualified key
            // ALWAYS, even when the simple-name slot is taken by an
            // earlier first-wins registration.  Required so
            // `core.shell.exec.run` and `core.sys.process_ops.run`
            // both have unambiguous qualified slots — the typechecker's
            // mount-import shadowing fallback then disambiguates by
            // walking the user's mount tree's prefix to construct
            // the right qualified key.
            let qualified_key: Text =
                join_module_path(module_path.as_str(), simple_name.as_str()).into();
            if !meta.functions.contains_key(&qualified_key) {
                meta.functions.insert(qualified_key, descriptor.clone());
            } else if std::env::var("VERUM_TRACE_QKEYSKIP").is_ok() {
                // Diagnostic (T0665): this module-qualified slot is
                // first-wins too. If an earlier, thinner descriptor already
                // claimed the key, the real one is dropped here — which
                // would match the measured 1-versus-3 writer count for the
                // five core.math names whose qualified calls return nil.
                eprintln!("[qkeyskip] {}", qualified_key.as_str());
            }
        } else if std::env::var("VERUM_TRACE_NOMODPATH").is_ok() {
            // Diagnostic (T0665): a FREE function (no parent_type) whose
            // descriptor carries an EMPTY module_path takes neither branch
            // above, so it never receives a module-qualified key and is
            // left with only precompile.rs's single registration. That is
            // the measured signature of the five core.math names whose
            // qualified calls return nil.
            eprintln!("[nomodpath] {}", simple_name.as_str());
        }

        // Simple-name slot is first-wins (preserves the existing
        // discipline; collisions are resolved at use-sites via the
        // qualified key registered above).
        if !simple_already_registered
            && (scalar_receiver.is_none() || !stored_under_declared)
            && (spelled_scalar.is_none() || parent_type.is_some())
        {
            meta.functions.entry(simple_name).or_insert(descriptor);
        }
    }

    // A scalar with methods need not have a nominal declaration in this unit.
    // Publish only witnessed receivers. The archive-wide pass assembles their
    // method rosters after seeing all implementations.
    for parent_name in scalar_method_owners {
        let previous = meta.types.get(&parent_name);
        if previous.is_some_and(|existing| existing.module_path.is_empty() || builtin_record_declaration(existing)) {
            continue;
        }
        if previous.is_none() {
            meta.type_declaration_order.push(parent_name.clone());
        }
        let descriptor = TypeDescriptor {
            source_declaration: None,
            is_public: true,
            name: parent_name.clone(),
            module_path: Text::from(""),
            origin_module_path: Maybe::None,
            generic_params: List::new(),
            kind: TypeDescriptorKind::Opaque,
            size: Maybe::None,
            alignment: Maybe::None,
            methods: List::new(),
            implements: List::new(),
            decl_span: Maybe::None,
            is_transparent_wrapper: false,
            resource_discipline: verum_common::ResourceDiscipline::Unknown,
        };
        meta.types.insert(parent_name, descriptor);
    }
}

fn convert_generic_params(
    generics: &GenericParameters<'_>,
    type_id_to_name: &ModuleTypeNames<'_>,
) -> List<GenericParam> {
    let module = generics.module;
    generics.src.iter()
        .map(|tp| GenericParam {
            name: module
                .strings
                .get(tp.name)
                .map(Text::from)
                .unwrap_or_default(),
            bounds: List::new(),
            // The DEFAULT, carried through. `TypeParamDescriptor.default`
            // is populated by codegen and written by the serialiser, and
            // this converter dropped it on the floor — so a stdlib type
            // declaring `<E = Error>` arrived from the archive with the
            // parameter bare, and every use had to supply what the
            // declaration had already answered.
            //
            // Rendered the same way `type_bounds` are, one line down: the
            // descriptor's currency is text, and the two must agree or the
            // reader parses one of them wrong (same-name-is-not-same-format).
            default: match &tp.default {
                Some(tr) => Maybe::Some(Text::from(type_ref_to_text_with_params(
                    tr,
                    type_id_to_name,
                    generics.names(),
                ))),
                None => Maybe::None,
            },
            type_bounds: tp
                .type_bounds
                .iter()
                .map(|tr| {
                    Text::from(type_ref_to_text_with_params(
                        tr,
                        type_id_to_name,
                        generics.names(),
                    ))
                })
                .collect(),
            // T0701 band-PID carry: the declared TypeParamId, verbatim.
            // Band membership (shadow pids 0x8000+) is decided from
            // this field alone — see the doc on GenericParam::pid.
            pid: verum_common::Maybe::Some(tp.id.0),
        })
        .collect()
}

fn collect_type_impls(
    ty: &verum_vbc::types::TypeDescriptor,
    module: &VbcModule,
    module_name: &str,
    impls: &mut IndexSet<CollectedImplementation>,
    type_id_to_name: &ModuleTypeNames<'_>,
    fn_names_by_id: &HashMap<u32, &str>,
) {
    let target_name = match module.strings.get(ty.name) {
        Some(s) => Text::from(s),
        None => return,
    };
    let nominal_target_key = if ty.canonical_scalar_type_id(target_name.as_str()).is_some()
        || is_structural_method_owner(ty, target_name.as_str())
    {
        None
    } else {
        let owner = ty
            .origin_module
            .and_then(|id| module.strings.get(id))
            .unwrap_or(module_name);
        Some(verum_common::qualified_name::qualify_module_name(
            owner,
            target_name.as_str(),
        ))
    };
    for (is_open_blanket, proto_impl) in ty
        .protocols
        .iter()
        .map(|entry| (false, entry))
        .chain(ty.blanket_implementations.iter().map(|entry| (true, entry)))
        .filter(|(_, entry)| !is_superprotocol_edge(ty, entry))
    {
        // #130 — resolve ProtocolId → protocol name via the
        // module's type table.  Pre-fix this was hardcoded empty
        // and the typechecker's `metadata.implementations` consumer
        // at infer.rs:2401 silently registered every impl under a
        // blank protocol name.
        let (protocol_name, is_shadow_proto) = match type_id_to_name.get(proto_impl.protocol.0) {
            // Canonicalize the bake-internal shadow-stub spelling
            // (`shadowed$FromResidual$137` — a foreign protocol
            // referenced by an impl before/without its declaring
            // module in the compile unit) back to the protocol's
            // real name. The metadata is the PUBLIC contract: the
            // typechecker's FromResidual/Try/marker scans match on
            // canonical names, so a shadow-spelled row is invisible
            // (`Result?` inside a Maybe-returning fn kept failing
            // E0203 because Maybe's two FromResidual rows carried
            // the shadow name; #47 tail).
            Some(s) => match s
                .strip_prefix("shadowed$")
                .and_then(|rest| rest.rsplit_once('$'))
            {
                Some((canon, _id)) => (Text::from(canon), true),
                None => (Text::from(s), false),
            },
            None => continue,
        };
        let protocol_declaring_key = module
            .get_type(verum_vbc::types::TypeId(proto_impl.protocol.0))
            .and_then(|proto_ty| {
                let origin = proto_ty
                    .origin_module
                    .and_then(|id| module.strings.get(id));
                let owner = match origin {
                    Some(owner) => owner,
                    None if !is_shadow_proto => module_name,
                    None => return None,
                };
                Some(verum_common::qualified_name::qualify_module_name(
                    owner,
                    protocol_name.as_str(),
                ))
            });
        // Pillar-3 increment 1 (ARRAY-ITER-CONCRETIZE-1) — render the
        // impl block's carried associated-type bindings (`type Item =
        // &T;` → `"&__generic_0"`).  The `__generic_i` ids follow the
        // parent type's `type_params` order (codegen's binding-time
        // param map), so the typechecker's metadata reader can link
        // them to the receiver's type args positionally.
        let associated_types: OrderedMap<Text, Text> = {
            let mut m = OrderedMap::new();
            for (name_sid, tref) in proto_impl.associated_types.iter() {
                if let Some(n) = module.strings.get(*name_sid) {
                    m.insert(
                        Text::from(n),
                        Text::from(type_ref_to_text(tref, type_id_to_name)),
                    );
                }
            }
            m
        };
        // The impl's generic params, carried for the ones whose bound is a
        // FUNCTION type. Only those are emitted: they are what lets the
        // typechecker recover an associated type declared as a bare impl
        // parameter (`type Item = B` under `F: fn(I.Item) -> B`), and
        // without them that associated type never reduces and the
        // parameter it sits in accepts anything (T0997). This list was
        // `List::new()` for every archived impl, so the recovery stage was
        // unreachable for the whole baked stdlib.
        let generic_params: List<verum_types::core_metadata::GenericParam> = proto_impl
            .type_param_fn_bounds
            .iter()
            .filter_map(|(name_sid, bound_sid)| {
                let name = module.strings.get(*name_sid)?;
                let bound = module.strings.get(*bound_sid)?;
                // `type_bounds`, not `bounds`: the field doc separates them
                // deliberately — `bounds` holds nominal protocol names
                // ("Eq", "Hash"), `type_bounds` holds a structural type
                // rendered as `fn(arg, …) -> ret` text, which is exactly
                // what this carries.
                let mut type_bounds: List<Text> = List::new();
                type_bounds.push(Text::from(bound));
                Some(verum_types::core_metadata::GenericParam {
                    name: Text::from(name),
                    bounds: List::new(),
                    default: Maybe::None,
                    type_bounds,
                    pid: Maybe::None,
                })
            })
            .collect();
        let blanket_target = proto_impl
            .source_implementation
            .as_ref()
            .and_then(|source| source.blanket_receiver())
            .map(|(_, name)| Text::from(name));
        // A constrained blanket implementation (`implement<T: Display> ToString for T`)
        // is materialized onto each concrete receiver in `ty.protocols` for VBC
        // runtime dispatch, but its declaration-owned `CoreMetadata` row belongs to
        // the blanket's own type parameter under the declaring protocol. Dropping the
        // per-concrete specialized bindings and method names lets all materialized
        // instances deduplicate into one canonical blanket descriptor.
        let target_declaring_key = if blanket_target.is_some() {
            None
        } else {
            nominal_target_key.clone()
        };
        let is_materialized_blanket = !is_open_blanket && blanket_target.is_some();
        let descriptor = ImplementationDescriptor {
            source_implementation: proto_impl.source_implementation.clone(),
            protocol: protocol_name,
            target_type: blanket_target.unwrap_or_else(|| target_name.clone()),
            generic_params,
            where_clause: List::new(),
            associated_types: if is_materialized_blanket {
                OrderedMap::new()
            } else {
                associated_types
            },
            methods: if is_materialized_blanket {
                List::new()
            } else {
                proto_impl
                    .methods
                    .iter()
                    .filter_map(|fn_id| fn_names_by_id.get(fn_id).map(|name| Text::from(*name)))
                    .collect()
            },
            // Per-impl carry (ProtocolImpl.protocol_args_text, VBC
            // v2.7): source-rendered protocol type-args straight from
            // the archive record. The post-archive source-walk
            // (`precompile::scan_implementation_protocol_args`)
            // remains a FALLBACK for pre-carry archives only — its
            // (target, protocol) first-wins key collapsed sibling
            // impls (three `FromResidual<…> for Result` rows all
            // claimed `Result<Never, E>`; `m?` in a Result fn then
            // failed E0203).
            protocol_args: proto_impl
                .protocol_args_text
                .iter()
                .filter_map(|sid| module.strings.get(*sid).map(Text::from))
                .collect(),
        };
        impls.insert(CollectedImplementation {
            descriptor,
            target_declaring_key,
            protocol_declaring_key,
        });
    }
}

/// Walk a [`TypeRef`] down to a bare nominal name for
/// [`CoreMetadata`]'s `Text`-typed fields.
fn type_ref_to_text(
    ty: &TypeRef,
    type_id_to_name: &ModuleTypeNames<'_>,
) -> String {
    type_ref_to_text_with_params(ty, type_id_to_name, &Map::new())
}

/// Like `type_ref_to_text` but maps `TypeRef::Generic(idx)` back to
/// a meaningful parameter name (`T`, `E`, `K`, `V`, …) instead of
/// the opaque `__generic_{idx}` placeholder.  Required for alias
/// targets so `type IoResult<T> is Result<T, StreamError>;` lands
/// in CoreMetadata as `"Result<T, StreamError>"` — parseable by the
/// typechecker's structural parser — instead of the un-parseable
/// `"Result<__generic_0, StreamError>"`.
fn type_ref_to_text_with_params(
    ty: &TypeRef,
    type_id_to_name: &ModuleTypeNames<'_>,
    param_id_to_name: &Map<u16, &str>,
) -> String {
    render_type_ref(ty, &|id| type_id_to_name.get(id).map(str::to_owned), param_id_to_name)
}

/// Semantic types name the declaration, never its private import alias. Keep
/// generic slot IDs (including method shadow slots) intact across serialization.
/// An absent nominal owner cannot establish a semantic metadata signature.
fn declaration_type_to_text(
    ty: &TypeRef,
    names: &verum_common::Map<u32, Text>,
) -> Maybe<Text> {
    if ty.contains_record_field_projection() || type_ref_contains_qualified_projection(ty) {
        return Maybe::None;
    }
    let complete = std::cell::Cell::new(true);
    let rendered = render_type_ref(ty, &|id| {
        let name = names.get(&id).map(|name| name.to_string());
        if name.is_none() { complete.set(false); }
        name
    }, &Map::new());
    complete.get().then(|| Text::from(rendered))
}

/// One structural renderer; callers select the exact declaration-name authority.
fn render_type_ref(
    ty: &TypeRef,
    declared_name: &impl Fn(u32) -> Option<String>,
    param_id_to_name: &Map<u16, &str>,
) -> String {
    match ty {
        TypeRef::Concrete(tid) => {
            if let Some(name) = builtin_type_name(tid) {
                return name.to_string();
            }
            declared_name(tid.0)
                .unwrap_or_else(|| format!("__opaque_type_{}", tid.0))
        }
        TypeRef::Generic(pid) => {
            // Look up the param's source-level name (T, E, …) via
            // the caller's param_id_to_name; fall back to the
            // opaque placeholder if no mapping is available.
            param_id_to_name
                .get(&pid.0)
                .map(|name| (*name).to_owned())
                .unwrap_or_else(|| format!("__generic_{}", pid.0))
        }
        TypeRef::Instantiated { base, args } => {
            let base_name = builtin_type_name(base)
                .map(|n| n.to_string())
                .or_else(|| declared_name(base.0))
                .unwrap_or_else(|| format!("__opaque_type_{}", base.0));
            let arg_strings: Vec<String> = args
                .iter()
                .map(|a| render_type_ref(a, declared_name, param_id_to_name))
                .collect();
            if arg_strings.is_empty() {
                base_name
            } else {
                format!("{}<{}>", base_name, arg_strings.join(", "))
            }
        }
        TypeRef::Function { is_async,
            params,
            return_type,
            ..
        } => {
            let p: Vec<String> = params
                .iter()
                .map(|t| render_type_ref(t, declared_name, param_id_to_name))
                .collect();
            format!(
                "{}fn({}) -> {}",
                if *is_async { "async " } else { "" },
                p.join(", "),
                render_type_ref(return_type, declared_name, param_id_to_name)
            )
        }
        TypeRef::Dynamic(object) => {
            let mut inner = Map::new();
            for (index, name) in param_id_to_name {
                if let Some(index) = index.checked_add(1) { inner.insert(index, *name); }
            }
            inner.insert(0, "Self");
            let render = |ty| render_type_ref(ty, declared_name, &inner);
            let bounds: verum_common::List<_> = object.bounds.iter().map(|application| {
                let name = declared_name(application.protocol.0)
                    .unwrap_or_else(|| format!("__opaque_type_{}", application.protocol.0));
                let mut arguments: verum_common::List<_> = application.args.iter().map(render).collect();
                arguments.extend(object.bindings.iter().filter(|binding| &binding.owner == application)
                    .map(|binding| format!("{}={}", binding.member, render(&binding.value))));
                if arguments.is_empty() { name } else { format!("{name}<{}>", arguments.join(",")) }
            }).collect();
            format!("dyn {}", bounds.join(" + "))
        }
        TypeRef::Reference {
            inner,
            mutability,
            tier,
        } => {
            // ARCHIVE-REF-TIER-DROP-1: render the CBGR tier and the
            // mutability faithfully (grammar: `&[checked|unsafe] [mut] T`).
            // The previous `{ inner, .. }` render collapsed every
            // reference to `&T`, so every baked stdlib signature lost
            // its tier — `List.as_mut_ptr() -> &unsafe T` came back as
            // `&T`, the method-result auto-deref then stripped it to
            // bare `T`, and `cell.as_mut_ptr() as *mut UInt32` failed
            // E401 the moment the (Named, Pointer) cast arm stopped
            // being a blanket accept (A13).
            let tier_kw = match tier {
                verum_vbc::types::CbgrTier::Tier0 => "",
                verum_vbc::types::CbgrTier::Tier1 => "checked ",
                verum_vbc::types::CbgrTier::Tier2 => "unsafe ",
            };
            let mut_kw = match mutability {
                verum_vbc::types::Mutability::Mutable => "mut ",
                verum_vbc::types::Mutability::Immutable => "",
            };
            format!(
                "&{}{}{}",
                tier_kw,
                mut_kw,
                render_type_ref(inner, declared_name, param_id_to_name)
            )
        }
        // Associated-type projection `F.Output` → `::Output<F>` (parseable back
        // into `Type::Generic { name: "::Output", args: [F] }` by
        // parse_descriptor_type_string).
        TypeRef::AssociatedProjection { base, qualifier, assoc, args } => {
            let mut arguments = vec![render_type_ref(base, declared_name, param_id_to_name)];
            arguments.extend(args.iter().map(|ty| render_type_ref(ty, declared_name, param_id_to_name)));
            // Publication rejects qualified projections before this legacy
            // textual channel can erase their protocol selection.
            debug_assert!(qualifier.is_none());
            format!("::{assoc}<{}>", arguments.join(", "))
        }
        // CONST-GENERIC-VALUE-CARRY-1: const-generic VALUE argument renders
        // as its literal so `StackAllocator<256>` round-trips through the
        // metadata text form instead of degrading to `__opaque_typeref`.
        TypeRef::ConstValue(v) => v.to_string(),
            TypeRef::ConstSequence(values) => values.to_string(),
        TypeRef::RecordFieldProjection { owner, ordinal } =>
            format!("<record-field {}#{ordinal}>", owner.0),
        // T0190 (same root as the TypeId table below, structural half):
        // these three shapes have exact spellings that
        // `parse_descriptor_type_string` already parses back — `(A, B)` to
        // `Type::Tuple`, `[T]` / `[T; N]` to `Type::Slice` — yet they fell
        // through to `__opaque_typeref`, which that parser interns as a
        // FRESH TYPE VARIABLE.  3567 descriptor slots in the baked stdlib
        // were affected (Slice 1574, Tuple 1453, Array 540): `VERSION_INFO`
        // returned an existential instead of `(Int, Int, Int)`, and
        // `from_be_bytes(bytes: [Byte; 8])` took one instead of a byte array.
        TypeRef::Tuple(elems) => {
            let rendered: Vec<String> = elems
                .iter()
                .map(|e| render_type_ref(e, declared_name, param_id_to_name))
                .collect();
            format!("({})", rendered.join(", "))
        }
        // Length is rendered even though the parser drops it (metadata keeps
        // no array length): the spelling stays faithful to the descriptor,
        // and a future length-aware parser needs no re-bake to read it.
        TypeRef::Array { element, length } => format!(
            "[{}; {}]",
            render_type_ref(element, declared_name, param_id_to_name),
            length
        ),
        TypeRef::Slice(inner) => format!(
            "[{}]",
            render_type_ref(inner, declared_name, param_id_to_name)
        ),
        // `TypeRef::Rank2Function` keeps the placeholder: its spelling
        // `fn<N>(…) -> R` does NOT round-trip — the parser's function arm
        // matches the `fn(` prefix only, so `fn<` would fall through to the
        // generic-instantiation arm and land as a rigid
        // `Type::Named { "fn<2>(A) -> B" }`, which is strictly worse than an
        // honest existential.  Rendering it as a rank-1 `fn(…)` instead
        // would silently drop the universal quantifier.  Giving it a real
        // spelling is a parser-side change first.
        //
        // THIS DECISION HAD A CONDITION, AND THE CONDITION EXPIRED. It read
        // "Zero occurrences in the shipped archive, so the placeholder costs
        // nothing today". True when written. Measured 2026-08-30:
        //
        //     grep -rcE ': *fn<[A-Z]' core --include='*.vr'   ->  4
        //
        // all four in `core/base/iterator.vr` (3956, 4250, 4260, 4311):
        // `Transducer` and `StatefulTransducer` with their iterator forms.
        // The placeholder is therefore NOT free — the archive bakes ONE
        // instantiation of the quantified variable, so a second use of such
        // a type at a different element type inherits the first one's and
        // fails `E400: expected 'Int', found 'Text'` (T0997).
        //
        // The count above is the whole check; it is written here so the next
        // reader can re-test the condition in one command instead of
        // trusting a sentence.
        _ => "__opaque_typeref".to_string(),
    }
}

/// Canonical Verum surface name for a reserved VBC `TypeId`.
///
/// T0190: this used to be an 11-entry table local to this file, which named
/// `Int`/`Float`/`Text`/`List`/… but NOT the width-tagged integers, `Float32`,
/// or the semantic carriers — so `UInt8.wrapping_add`'s `TypeId(6)` return
/// fell through to `__opaque_type_6` (4348 sites in the baked stdlib
/// metadata; 11963 across all nameable ids).  A `__opaque_type_N` string is
/// interned by `parse_descriptor_type_string` as an EXISTENTIAL type
/// variable, so every one of those concrete signatures reached the
/// typechecker as "unifies with anything".
///
/// The table now lives with the ids it names — `TypeId::well_known_name`,
/// the canonical inverse of codegen's `type_name_to_id` map — so a new
/// reserved id is named once, for every consumer, at the point of
/// declaration.  See that method for the ids that stay deliberately unnamed
/// (`PTR` above all: it is the shared unknown-carrier sentinel).
/// Does this TypeRef mention the PTR carrier (`TypeId::PTR`, which is the
/// same id as `USize` and `ISize`) anywhere inside it?
///
/// `ast_type_to_type_ref`'s documented unknown-type fallback is
/// `TypeRef::Concrete(TypeId::PTR)`, so a `Self` — or any other name — the
/// mapper could not resolve arrives here wearing that id. Whether the
/// metadata then PRINTS the loss (`__opaque_type_14`) or hides it behind a
/// real name depends only on whether some type has claimed 14 in this
/// build, which is not a property of the return type at all. This asks the
/// structural question instead of the textual one.
fn type_ref_mentions_ptr_carrier(tr: &verum_vbc::types::TypeRef) -> bool {
    use verum_vbc::types::{TypeId, TypeRef};
    match tr {
        TypeRef::Concrete(tid) => *tid == TypeId::PTR,
        TypeRef::Instantiated { base, args } => {
            *base == TypeId::PTR || args.iter().any(type_ref_mentions_ptr_carrier)
        }
        TypeRef::Function {
            params,
            return_type,
            ..
        } => {
            params.iter().any(type_ref_mentions_ptr_carrier)
                || type_ref_mentions_ptr_carrier(return_type)
        }
        _ => false,
    }
}

fn builtin_type_name(tid: &verum_vbc::types::TypeId) -> Option<&'static str> {
    tid.well_known_name()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// T0724 gate: a stdlib record's field TYPES must survive into the
    /// metadata the typechecker reads.
    ///
    /// The archive holds several descriptors per type name — the declaring
    /// module's, carrying real field types, and one per CONSUMING module,
    /// whose fields all hold the `FieldDescriptor::default()` type_ref
    /// (`Concrete(TypeId::UNIT)`). Both are `Record`, so the kind-only rank
    /// scored them equal and sorted-walk order decided the winner. When a
    /// consumer won, `RsaPublicKey.n` reached the checker as `Unit` and user
    /// code constructing that record got `E400: expected 'Unit'` — against
    /// the SHIPPED archive only, which is why the whole bake-from-source
    /// corpus was blind to it.
    ///
    /// Pins the observable, not the mechanism: these fields have types, and
    /// `Unit` is not one of them.
    #[test]
    fn stdlib_record_field_types_survive_the_archive() {
        let archive = match crate::embedded_stdlib_vbc::get_runtime_archive() {
            Some(a) => a,
            None => return,
        };
        let meta = archive_to_core_metadata(archive).expect("valid archive metadata");
        // Three records whose declared field types are all non-Unit, spread
        // across unrelated subsystems so a single module's regression cannot
        // hide behind another's.
        for (ty_name, field) in [
            ("RsaPublicKey", "n"),
            ("TableStats", "table_name"),
            ("Cost", "rows"),
        ] {
            let Some(desc) = meta.types.get(&Text::from(ty_name)) else {
                continue; // type absent from this build — not this gate's business
            };
            let TypeDescriptorKind::Record { fields } = &desc.kind else {
                panic!("{ty_name} is not a Record in archive metadata");
            };
            let Some(f) = fields.iter().find(|f| f.name.as_str() == field) else {
                panic!("{ty_name} has no field '{field}' in archive metadata");
            };
            assert!(
                !f.ty.is_empty() && f.ty.as_str() != "Unit",
                "{ty_name}.{field} lost its type crossing the archive: got {:?}. \
                 A consumer module's degraded descriptor won the name slot; see \
                 `repairs_degraded` in this file.",
                f.ty.as_str()
            );
        }
    }

    /// Smoke test: archive → CoreMetadata produces non-trivial
    /// type and function tables.
    #[test]
    fn converts_embedded_archive_to_metadata() {
        let archive = match crate::embedded_stdlib_vbc::get_runtime_archive() {
            Some(a) => a,
            None => return,
        };
        let meta = archive_to_core_metadata(archive).expect("valid archive metadata");
        assert!(
            meta.types.len() > 100,
            "expected >100 types, got {}",
            meta.types.len()
        );
        assert!(
            meta.functions.len() > 1000,
            "expected >1000 functions, got {}",
            meta.functions.len()
        );
    }

    /// Bincode round-trip: serialise CoreMetadata → bytes → back.
    /// Confirms the serde derives produce a valid round-trip
    /// format for build.rs / runtime embedding.  Uses bincode 1.3
    /// API (`serialize`/`deserialize`), the workspace-pinned version.
    #[test]
    fn metadata_bincode_round_trip() {
        let archive = match crate::embedded_stdlib_vbc::get_runtime_archive() {
            Some(a) => a,
            None => return,
        };
        let meta = archive_to_core_metadata(archive).expect("valid archive metadata");
        let bytes = bincode::serialize(&meta).expect("encode");
        let decoded: CoreMetadata = bincode::deserialize(&bytes).expect("decode");
        assert_eq!(meta.types.len(), decoded.types.len());
        assert_eq!(meta.functions.len(), decoded.functions.len());
        assert_eq!(meta.protocols.len(), decoded.protocols.len());
    }

    /// MOUNT-TYPE-AUTHORITY-1 regression contract, name-agnostic:
    ///
    /// 1. **No descriptor is ever lost** — every named type in every
    ///    archive module's type table has its qualified
    ///    `<module>.<Name>` key in `meta.types`.  The historic
    ///    early-continue on a taken simple slot dropped the
    ///    collision loser's qualified key entirely, so a file that
    ///    explicitly mounted the losing type had no
    ///    collision-immune slot to resolve through.
    /// 2. **Qualified slot never trades structure for a
    ///    self-forward alias** — when an archive module's type table
    ///    carries BOTH a structural descriptor and a self-forward
    ///    re-export alias for the same name (declaration + re-export
    ///    plumbing in one directory-granular module), the qualified
    ///    slot must hold the structural one.  A self-forward alias's
    ///    target renders as a DOTTED name the checker cannot chase —
    ///    letting it own `core.base.Ordering` broke every mounted
    ///    `Ordering` annotation.
    ///
    /// The SIMPLE slot is deliberately NOT asserted here: it is
    /// strict first-wins (sorted-walk order), byte-identical to the
    /// pre-fix behavior, and pinned by the existing suite corpus.
    #[test]
    fn collision_keeps_qualified_keys_and_structural_qualified_slot() {
        let archive = match crate::embedded_stdlib_vbc::get_runtime_archive() {
            Some(a) => a,
            None => return,
        };
        let meta = archive_to_core_metadata(archive).expect("valid archive metadata");

        let mut checked = 0usize;
        let mut has_structural: std::collections::HashSet<String> =
            std::collections::HashSet::new();
        for entry in archive.index.iter() {
            let module = match archive.load_module(&entry.name) {
                Ok(m) => m,
                Err(_) => continue,
            };
            for ty in &module.types {
                let Some(type_name) = module.strings.get(ty.name) else {
                    continue;
                };
                let qualified = format!("{}.{}", entry.name, type_name);
                assert!(
                    meta.types.contains_key(&Text::from(qualified.as_str())),
                    "qualified key '{}' missing from metadata.types — a \
                     collision dropped a descriptor",
                    qualified
                );
                if !matches!(ty.kind, TypeKind::Alias) {
                    has_structural.insert(qualified.clone());
                }
                checked += 1;
            }
        }
        assert!(checked > 100, "expected >100 archive types, got {checked}");

        for (key, desc) in meta.types.iter() {
            let Some((_, simple)) = key.as_str().rsplit_once('.') else {
                continue;
            };
            if simple.is_empty() || !has_structural.contains(key.as_str()) {
                continue;
            }
            if let TypeDescriptorKind::Alias { target } = &desc.kind {
                let base = target.as_str().split('<').next().unwrap_or("");
                let last_seg = base.rsplit('.').next().unwrap_or(base).trim();
                assert!(
                    last_seg != simple,
                    "qualified slot '{}' holds a SELF-FORWARD alias \
                     ('{}' -> '{}') while the module also declares the \
                     structural type — the ranked qualified policy \
                     regressed",
                    key,
                    simple,
                    target,
                );
            }
        }
    }
}
