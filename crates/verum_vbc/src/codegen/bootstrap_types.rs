//! Nominal dependencies of a source unit compiled against earlier bootstrap units.

use super::{
    CodegenError, CodegenResult, FunctionInfo, VbcCodegen,
    remap_type_ref_archive,
};
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use crate::types::{TypeDescriptor, TypeId, TypeKind, TypeRef};
use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};
use std::sync::atomic::{AtomicBool, Ordering};
use verum_ast::{ItemKind, Visitor};
use super::source_mounts::{visit_named_mounts, mount_path_parts};
use verum_common::{Map, Set, Text};

pub(super) fn identity(module: &VbcModule, ty: &TypeDescriptor) -> Option<String> {
    let name = module.strings.get(ty.name)?;
    let owner = ty
        .origin_module
        .and_then(|id| module.strings.get(id))
        .unwrap_or(&module.name);
    Some(crate::module::qualify_module_name(owner, name))
}

/// A declaration in its owning bundle outranks transitive copies. Within that
/// bundle, collection retains an imported carrier under its qualified name
/// when installing the source declaration under its unqualified name.
pub(super) fn declaration_priority(module: &VbcModule, ty: &TypeDescriptor) -> u8 {
    let owner = ty.origin_module
        .and_then(|id| module.strings.get(id))
        .unwrap_or(&module.name);
    let name = module.strings.get(ty.name).unwrap_or("");
    verum_common::qualified_name::declaration_priority(&module.name, owner, name)
}

// Shadowed imports retain their fully qualified declared name. Normalize only
// against that descriptor's own owner, exactly as archive type import does.
// Otherwise preallocation can invent a nominal ID for a canonical carrier while
// descriptor import installs the reserved ID, leaving every copied reference dangling.
pub(super) fn declared_name<'a>(module: &'a VbcModule, ty: &TypeDescriptor) -> Option<&'a str> {
    let name = module.strings.get(ty.name)?;
    let owner = ty.origin_module
        .and_then(|id| module.strings.get(id))
        .unwrap_or(&module.name);
    Some(name.strip_prefix(owner).and_then(|tail| tail.strip_prefix('.')).unwrap_or(name))
}

fn type_ids(ty: &TypeRef, ids: &mut Vec<TypeId>) {
    match ty {
        TypeRef::Concrete(id) => ids.push(*id),
        TypeRef::RecordFieldProjection { owner, .. } => ids.push(*owner),
        TypeRef::Instantiated { base, args } => {
            ids.push(*base);
            for arg in args {
                type_ids(arg, ids);
            }
        }
        TypeRef::Function {
            params,
            return_type,
            ..
        }
        | TypeRef::Rank2Function {
            params,
            return_type,
            ..
        } => {
            for param in params {
                type_ids(param, ids);
            }
            type_ids(return_type, ids);
        }
        TypeRef::Reference { inner, .. }
        | TypeRef::Slice(inner)
        | TypeRef::Array { element: inner, .. } => type_ids(inner, ids),
        TypeRef::AssociatedProjection { base, qualifier, args, .. } => {
            type_ids(base, ids);
            for argument in args { type_ids(argument, ids); }
            if let Some(application) = qualifier {
                ids.push(TypeId(application.protocol.0));
                for argument in &application.args { type_ids(argument, ids); }
            }
        },
        TypeRef::Tuple(elements) => {
            for element in elements {
                type_ids(element, ids);
            }
        }
        TypeRef::Dynamic(object) => {
            ids.extend(
                object.bounds.iter()
                    .chain(object.bindings.iter().map(|binding| &binding.owner))
                    .map(|application| TypeId(application.protocol.0)),
            );
            for ty in object.types() {
                type_ids(ty, ids);
            }
        }
        TypeRef::Generic(_) | TypeRef::ConstValue(_) | TypeRef::ConstSequence(_) => {}
    }
}

fn descriptor_ids(ty: &TypeDescriptor) -> Vec<TypeId> {
    let mut ids = Vec::new();
    for field in &ty.fields {
        type_ids(&field.type_ref, &mut ids);
        if let Some(ty) = &field.declaration_type { type_ids(ty, &mut ids); }
    }
    for variant in &ty.variants {
        if let Some(payload) = &variant.payload {
            type_ids(payload, &mut ids);
        }
        for field in &variant.fields {
            type_ids(&field.type_ref, &mut ids);
        if let Some(ty) = &field.declaration_type { type_ids(ty, &mut ids); }
        }
    }
    for param in &ty.type_params {
        ids.extend(param.bounds.iter().map(|id| TypeId(id.0)));
        if let Some(default) = &param.default {
            type_ids(default, &mut ids);
        }
        for bound in &param.type_bounds {
            type_ids(bound, &mut ids);
        }
    }
    if let Some(target) = &ty.alias_target {
        type_ids(target, &mut ids);
    }
    for implementation in ty.protocols.iter().chain(&ty.blanket_implementations) {
        ids.push(TypeId(implementation.protocol.0));
        if let Some(head) = &implementation.application {
            for argument in &head.arguments { type_ids(argument, &mut ids); }
        }
        for (_, target) in &implementation.associated_types {
            type_ids(target, &mut ids);
        }
    }
    ids
}

fn function_ids(function: &FunctionDescriptor) -> Vec<TypeId> {
    let mut ids = Vec::new();
    type_ids(&function.return_type, &mut ids);
    if let Some(result) = &function.semantic_return { type_ids(result, &mut ids); }
    if let Some(receiver) = &function.source_receiver { type_ids(receiver, &mut ids); }
    if let Some(yield_type) = &function.yield_type {
        type_ids(yield_type, &mut ids);
    }
    for param in &function.params {
        type_ids(&param.type_ref, &mut ids);
    }
    if let Some(params) = function.semantic_parameter_types() {
        for ty in params.iter().flatten() { type_ids(ty, &mut ids); }
    }
    for param in &function.type_params {
        ids.extend(param.bounds.iter().map(|id| TypeId(id.0)));
        if let Some(default) = &param.default {
            type_ids(default, &mut ids);
        }
        for bound in &param.type_bounds {
            type_ids(bound, &mut ids);
        }
    }
    ids
}

fn function_identity(module: &VbcModule, function: &FunctionDescriptor) -> Option<String> {
    let name = module.strings.get(function.name)?;
    let owner = function
        .origin_module
        .and_then(|id| module.strings.get(id))
        .unwrap_or(&module.name);
    Some(crate::module::qualify_module_name(owner, name))
}

struct SourceNames<'a> {
    names: BTreeSet<String>,
    /// Structural method families referenced by the source declarations.
    structural_kinds: Set<TypeKind>,
    /// Tracks built-in scalar `TypeId` raw values referenced in source AST.
    scalar_ids: BTreeSet<u32>,
    codegen: Option<&'a VbcCodegen>,
}
impl Visitor for SourceNames<'_> {
    fn visit_path(&mut self, path: &verum_ast::Path) {
        let rendered = path.to_string().replace("::", ".");
        if let Some(last) = rendered.rsplit('.').next()
            && let Some(id) = TypeId::from_well_known_scalar_name(last)
            && id.is_builtin()
        {
            self.scalar_ids.insert(id.0);
        }
        self.names.insert(rendered);
    }

    fn visit_type(&mut self, ty: &verum_ast::Type) {
        match &ty.kind {
            verum_ast::TypeKind::Int => {
                self.scalar_ids.insert(TypeId::INT.0);
            }
            verum_ast::TypeKind::Float => {
                self.scalar_ids.insert(TypeId::FLOAT.0);
            }
            verum_ast::TypeKind::Bool => {
                self.scalar_ids.insert(TypeId::BOOL.0);
            }
            verum_ast::TypeKind::Char => {
                self.scalar_ids.insert(TypeId::CHAR.0);
            }
            verum_ast::TypeKind::Text => {
                self.scalar_ids.insert(TypeId::TEXT.0);
            }
            verum_ast::TypeKind::Slice(_) => { self.structural_kinds.insert(TypeKind::Slice); }
            verum_ast::TypeKind::Array { .. } => { self.structural_kinds.insert(TypeKind::Array); }
            verum_ast::TypeKind::Tuple(elements) if !elements.is_empty() => {
                self.structural_kinds.insert(TypeKind::Tuple);
            }
            verum_ast::TypeKind::Function { .. } => { self.structural_kinds.insert(TypeKind::Function); }
            _ => {}
        }
        verum_ast::visitor::walk_type(self, ty);
    }

    fn visit_expr(&mut self, expr: &verum_ast::Expr) {
        // The parser represents dotted free calls as MethodCall/Field. Reuse
        // the call lowering's module-path interpretation before matching the
        // exact source-owned function catalog.
        let Some(codegen) = self.codegen else {
            return verum_ast::visitor::walk_expr(self, expr);
        };
        match &expr.kind {
            verum_ast::ExprKind::Await(_) => {
                // `compile_protocol_future_await` synthesizes calls and typed drops
                // for these canonical runtime driver helpers even when the source
                // AST never names them. Import their remapped return types whenever
                // the corresponding driver is already registered in this context.
                for (probe, import) in [
                    ("core.async.waker.noop_waker", "core.async.waker.noop_waker"),
                    ("core.async.waker.Context.from_waker", "core.async.waker.Context"),
                    (
                        "core.async.executor.register_protocol_await",
                        "core.async.executor.register_protocol_await",
                    ),
                    (
                        "core.async.executor.register_protocol_await",
                        "core.async.executor.protocol_await_waker",
                    ),
                    (
                        "core.async.executor.register_protocol_await",
                        "core.async.executor.service_protocol_await",
                    ),
                ] {
                    if codegen.ctx.lookup_function_in_scope(probe).is_some() {
                        self.names.insert(import.to_owned());
                    }
                }
            }
            verum_ast::ExprKind::Select { .. } => {
                for (probe, import) in [
                    ("core.async.waker.noop_waker", "core.async.waker.noop_waker"),
                    ("core.async.waker.Context.from_waker", "core.async.waker.Context"),
                ] {
                    if codegen.ctx.lookup_function_in_scope(probe).is_some() {
                        self.names.insert(import.to_owned());
                    }
                }
            }
            verum_ast::ExprKind::MethodCall {
                receiver, method, ..
            } => {
                if let Some(mut path) = codegen.try_flatten_module_path_resolved(receiver) {
                    path.push(method.name.to_string());
                    self.names.insert(path.join("."));
                }
            }
            verum_ast::ExprKind::Field { .. } => {
                if let Some(path) = codegen.try_flatten_module_path_resolved(expr) {
                    self.names.insert(path.join("."));
                }
            }
            _ => {}
        }
        verum_ast::visitor::walk_expr(self, expr);
    }
}

type TypeRank = (
    bool,
    u8,
    bool,
    bool,
    (bool, usize, String),
    bool,
    bool,
);

type FnRank = (bool, bool, (bool, usize, String), bool);

/// Pre-validated, incrementally updatable nominal and callable index over a
/// set of bootstrap `VbcModule`s.
///
/// Building this catalog once before a multi-module bootstrap loop (and calling
/// [`Self::add_module`] as each module finishes) eliminates repeated per-module
/// validation, full-catalog ranking, method-owner indexing, `source_keys`
/// remapping scans, and linear `bootstrap_function` scans — reducing bootstrap
/// dependency import from quadratic O(M² · T) to linear O(M · T) while keeping
/// identical descriptor selection and error semantics.
#[derive(Debug)]
pub struct BootstrapNominalCatalog<M = Arc<VbcModule>> {
    modules: Vec<(M, bool)>,
    authored_fn_ids: Vec<Set<u32>>,
    owned_method_counts: Vec<Map<TypeId, (usize, bool)>>,
    catalog: BTreeMap<String, (usize, usize, Option<TypeRank>)>,
    functions: BTreeMap<String, (usize, usize, Option<FnRank>)>,
    source_keys: Vec<HashMap<TypeId, String>>,
    source_ids_by_key: Vec<HashMap<String, Vec<TypeId>>>,
    bare: HashMap<String, Option<String>>,
    structural_by_kind: HashMap<TypeKind, BTreeSet<String>>,
    core_base_keys: BTreeSet<String>,
    methods_by_owner: Vec<OnceLock<HashMap<String, Vec<usize>>>>,
    methods_pending_builtin: Vec<AtomicBool>,
    type_id_to_index: Vec<HashMap<TypeId, usize>>,
    fn_id_to_index: Vec<HashMap<u32, usize>>,
    fn_id_to_lookup_name: Vec<HashMap<u32, Option<String>>>,
}

impl<M> Default for BootstrapNominalCatalog<M> {
    fn default() -> Self {
        Self {
            modules: Vec::new(),
            authored_fn_ids: Vec::new(),
            owned_method_counts: Vec::new(),
            catalog: BTreeMap::new(),
            functions: BTreeMap::new(),
            source_keys: Vec::new(),
            source_ids_by_key: Vec::new(),
            bare: HashMap::new(),
            structural_by_kind: HashMap::new(),
            core_base_keys: BTreeSet::new(),
            methods_by_owner: Vec::new(),
            methods_pending_builtin: Vec::new(),
            type_id_to_index: Vec::new(),
            fn_id_to_index: Vec::new(),
            fn_id_to_lookup_name: Vec::new(),
        }
    }
}

impl<M: Borrow<VbcModule>> BootstrapNominalCatalog<M> {
    /// Create an empty catalog ready to index modules with [`Self::add_module`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Validate and incrementally index `module` into this catalog.
    pub fn add_module(&mut self, module: M) -> CodegenResult<()> {
        let has_bytecode = !module.borrow().bytecode.is_empty();
        self.add_module_with_has_bytecode(module, has_bytecode)
    }

    /// Validate and index `module` with an explicit `has_bytecode` flag (allows
    /// callers to strip raw bytecode buffers from metadata-only copies without
    /// changing rank tie-breaking).
    pub fn add_module_with_has_bytecode(
        &mut self,
        module: M,
        has_bytecode: bool,
    ) -> CodegenResult<()> {
        {
            let m = module.borrow();
            if let Err(message) = crate::declaration_bindings_codec::validate_module(m) {
                return Err(CodegenError::new(
                    super::CodegenErrorKind::InvalidSourceSignature(message.into_string()),
                ));
            }
            for ty in &m.types {
                if identity(m, ty).is_none() {
                    return Err(CodegenError::internal("bootstrap type has no source name"));
                }
            }
        }

        let mi = self.modules.len();
        let (fn_ids, methods, fn_id_to_index, fn_id_to_lookup_name) = {
            let m = module.borrow();
            let mut fn_ids = Set::with_capacity(m.functions.len());
            let mut methods = Map::<TypeId, (usize, bool)>::new();
            let mut id_to_index = HashMap::with_capacity(m.functions.len());
            let mut id_to_name =
                HashMap::with_capacity(m.functions.len() + m.external_function_names.len());
            for &(source, name_id) in &m.external_function_names {
                id_to_name
                    .entry(source.0)
                    .or_insert_with(|| m.strings.get(name_id).map(str::to_owned));
            }
            for (fi, function) in m.functions.iter().enumerate() {
                if function.source_signature.is_some() {
                    fn_ids.insert(function.id.0);
                }
                if let Some(parent) = function.parent_type {
                    let entry = methods.entry(parent).or_insert((0, false));
                    entry.0 += 1;
                    entry.1 |= function.bytecode_length > 0;
                }
                id_to_index.entry(function.id.0).or_insert(fi);
                id_to_name
                    .entry(function.id.0)
                    .or_insert_with(|| function_identity(m, function));
            }
            (fn_ids, methods, id_to_index, id_to_name)
        };

        self.modules.push((module, has_bytecode));
        self.authored_fn_ids.push(fn_ids);
        self.owned_method_counts.push(methods);
        self.fn_id_to_index.push(fn_id_to_index);
        self.fn_id_to_lookup_name.push(fn_id_to_lookup_name);
        self.methods_by_owner.push(OnceLock::new());
        self.methods_pending_builtin.push(AtomicBool::new(false));

        let mut mod_source_keys = HashMap::<TypeId, String>::new();
        let mut catalog_grew = false;

        let type_count = self.modules[mi].0.borrow().types.len();
        let mut mod_type_id_to_index = HashMap::<TypeId, usize>::with_capacity(type_count);
        for ti in 0..type_count {
            let (key, ty_id, is_canonical_scalar, new_structural_kind) = {
                let m = self.modules[mi].0.borrow();
                let ty = &m.types[ti];
                let key = identity(m, ty).expect("validated above");
                let is_canonical_scalar =
                    ty.id.is_builtin() && declared_name(m, ty) == ty.id.well_known_name();
                (key, ty.id, is_canonical_scalar, ty.structural_method_kind())
            };
            mod_type_id_to_index.entry(ty_id).or_insert(ti);
            if !mod_source_keys.contains_key(&ty_id) || is_canonical_scalar {
                mod_source_keys.insert(ty_id, key.clone());
            }

            if !self.catalog.contains_key(&key) {
                catalog_grew = true;
                let leaf = key.rsplit('.').next().unwrap().to_owned();
                self.bare
                    .entry(leaf)
                    .and_modify(|value| *value = None)
                    .or_insert(Some(key.clone()));
                if key.starts_with("core.base.") {
                    self.core_base_keys.insert(key.clone());
                }
                if let Some(kind) = new_structural_kind {
                    self.structural_by_kind
                        .entry(kind)
                        .or_default()
                        .insert(key.clone());
                }
                self.catalog.insert(key, (mi, ti, None));
            } else {
                let (old, old_type, cached) = {
                    let entry = self.catalog.get(&key).unwrap();
                    (entry.0, entry.1, entry.2.clone())
                };
                let best = cached.unwrap_or_else(|| {
                    let old_mod = self.modules[old].0.borrow();
                    self.type_rank(old, &old_mod.types[old_type], &key)
                });
                let candidate = {
                    let cur_mod = self.modules[mi].0.borrow();
                    self.type_rank(mi, &cur_mod.types[ti], &key)
                };
                if candidate > best {
                    let old_structural_kind =
                        self.modules[old].0.borrow().types[old_type].structural_method_kind();
                    if old_structural_kind != new_structural_kind {
                        if let Some(old_kind) = old_structural_kind
                            && let Some(set) = self.structural_by_kind.get_mut(&old_kind)
                        {
                            set.remove(&key);
                        }
                        if let Some(new_kind) = new_structural_kind {
                            self.structural_by_kind
                                .entry(new_kind)
                                .or_default()
                                .insert(key.clone());
                        }
                    }
                    self.catalog.insert(key, (mi, ti, Some(candidate)));
                } else if let Some(slot) = self.catalog.get_mut(&key)
                    && slot.2.is_none()
                {
                    slot.2 = Some(best);
                }
            }
        }

        let mut mod_ids_by_key = HashMap::<String, Vec<TypeId>>::with_capacity(mod_source_keys.len());
        for (&ty_id, key) in &mod_source_keys {
            mod_ids_by_key.entry(key.clone()).or_default().push(ty_id);
        }
        self.type_id_to_index.push(mod_type_id_to_index);
        self.source_keys.push(mod_source_keys);
        self.source_ids_by_key.push(mod_ids_by_key);

        let fn_count = self.modules[mi].0.borrow().functions.len();
        for fi in 0..fn_count {
            let key = {
                let m = self.modules[mi].0.borrow();
                let function = &m.functions[fi];
                if function.parent_type.is_some() {
                    continue;
                }
                match function_identity(m, function) {
                    Some(k) => k,
                    None => continue,
                }
            };
            if !self.functions.contains_key(&key) {
                self.functions.insert(key, (mi, fi, None));
            } else {
                let (old, old_fn, cached) = {
                    let entry = self.functions.get(&key).unwrap();
                    (entry.0, entry.1, entry.2.clone())
                };
                let best = cached.unwrap_or_else(|| {
                    let old_mod = self.modules[old].0.borrow();
                    self.fn_rank(old, &old_mod.functions[old_fn], &key)
                });
                let candidate = {
                    let cur_mod = self.modules[mi].0.borrow();
                    self.fn_rank(mi, &cur_mod.functions[fi], &key)
                };
                if candidate > best {
                    self.functions.insert(key, (mi, fi, Some(candidate)));
                } else if let Some(slot) = self.functions.get_mut(&key)
                    && slot.2.is_none()
                {
                    slot.2 = Some(best);
                }
            }
        }

        if catalog_grew {
            for (slot, pending) in self
                .methods_by_owner
                .iter_mut()
                .zip(&self.methods_pending_builtin)
            {
                if pending.swap(false, Ordering::Relaxed) {
                    *slot = OnceLock::new();
                }
            }
        }

        Ok(())
    }

    #[inline]
    fn module(&self, index: usize) -> &VbcModule {
        self.modules[index].0.borrow()
    }

    fn score(&self, index: usize, key: &str) -> (bool, usize, String) {
        let name = self.modules[index].0.borrow().name.as_str();
        (
            key.strip_prefix(name).is_some_and(|tail| tail.starts_with('.')),
            name.len(),
            name.to_owned(),
        )
    }

    fn type_rank(&self, index: usize, ty: &TypeDescriptor, key: &str) -> TypeRank {
        let module = self.module(index);
        let fn_ids = &self.authored_fn_ids[index];
        let mut total_slots = 0usize;
        let mut witnessed_slots = 0usize;
        for id in ty
            .protocols
            .iter()
            .chain(&ty.blanket_implementations)
            .flat_map(|row| row.methods.iter().copied())
            .chain(ty.drop_fn)
            .chain(ty.clone_fn)
            .filter(|&id| id != u32::MAX)
        {
            total_slots += 1;
            if fn_ids.contains(&id) {
                witnessed_slots += 1;
            }
        }
        let (owned_methods, has_compiled_methods) = self.owned_method_counts[index]
            .get(&ty.id)
            .copied()
            .unwrap_or((0, false));
        let all_slots_witnessed = total_slots == witnessed_slots;
        let has_local_members = owned_methods > 0 || witnessed_slots > 0;
        (
            ty.source_declaration.is_some(),
            declaration_priority(module, ty),
            all_slots_witnessed,
            has_local_members,
            self.score(index, key),
            has_compiled_methods,
            self.modules[index].1,
        )
    }

    fn fn_rank(&self, index: usize, function: &FunctionDescriptor, key: &str) -> FnRank {
        (
            function.source_signature.is_some(),
            function.has_source_body,
            self.score(index, key),
            function.bytecode_length > 0,
        )
    }

    fn source_key(&self, module: usize, id: TypeId) -> Option<&String> {
        if let Some(key) = self.source_keys[module].get(&id) {
            return Some(key);
        }
        if id.is_builtin() {
            return None;
        }
        let name = id.well_known_name()?;
        let owner = verum_common::well_known_types::WellKnownType::from_name(name)?
            .canonical_archive_modules()
            .first()?;
        self.catalog
            .get_key_value(&format!("{owner}.{name}"))
            .map(|(key, _)| key)
    }

    fn methods_for_module(&self, mi: usize) -> &HashMap<String, Vec<usize>> {
        self.methods_by_owner[mi].get_or_init(|| {
            let module = self.module(mi);
            let mut methods = HashMap::<String, Vec<usize>>::new();
            for (fi, function) in module.functions.iter().enumerate() {
                let Some(parent_id) = function.parent_type else {
                    continue;
                };
                let owner_key = if parent_id.is_builtin() {
                    let fn_owner = function
                        .origin_module
                        .and_then(|sid| module.strings.get(sid))
                        .unwrap_or(&module.name);
                    let fn_name = module.strings.get(function.name).unwrap_or("");
                    let rel = fn_name
                        .strip_prefix(fn_owner)
                        .and_then(|rest| rest.strip_prefix('.'))
                        .unwrap_or(fn_name);
                    let receiver = rel.rsplit_once('.').map(|(recv, _)| recv);
                    let candidate = receiver.map(|recv| crate::module::qualify_module_name(fn_owner, recv));
                    if let Some(cand) = candidate {
                        if self.catalog.contains_key(&cand) {
                            Some(cand)
                        } else {
                            self.methods_pending_builtin[mi].store(true, Ordering::Relaxed);
                            self.source_key(mi, parent_id).cloned()
                        }
                    } else {
                        self.source_key(mi, parent_id).cloned()
                    }
                } else {
                    self.source_key(mi, parent_id).cloned()
                };
                if let Some(owner) = owner_key {
                    methods.entry(owner).or_default().push(fi);
                }
            }
            methods
        })
    }

    #[inline]
    fn type_by_id(&self, mi: usize, id: TypeId) -> Option<&TypeDescriptor> {
        let &ti = self.type_id_to_index[mi].get(&id)?;
        self.module(mi).types.get(ti)
    }

    #[inline]
    fn bootstrap_function_name(&self, mi: usize, id: u32) -> Option<&str> {
        self.fn_id_to_lookup_name[mi]
            .get(&id)
            .and_then(Option::as_deref)
    }

    #[inline]
    fn function_by_id(&self, mi: usize, id: u32) -> Option<&FunctionDescriptor> {
        let &fi = self.fn_id_to_index[mi].get(&id)?;
        self.module(mi).functions.get(fi)
    }
}

impl VbcCodegen {
    /// Import the nominal dependency closure of source types, their methods,
    /// and free functions referenced by qualified paths or explicit mounts. Source module identities and source string pools remain the
    /// authority; unrelated same-leaf types never share a consumer identity.
    /// All ids are allocated before any structural TypeRef is copied.
    pub fn import_bootstrap_nominal_dependencies(
        &mut self,
        sources: &[&verum_ast::Module],
        available: &[&VbcModule],
    ) -> CodegenResult<usize> {
        self.import_bootstrap_nominal_dependencies_with_resolver(
            sources, available, |name| Some(Text::from(name)),
        )
    }

    /// Resolve written type export paths through the caller's source module
    /// authority before selecting descriptors. Resolutions are carried into
    /// the same ID table used by field and declaration TypeRefs; source text
    /// is never substituted for a lost ID after serialization.
    pub fn import_bootstrap_nominal_dependencies_with_resolver(
        &mut self,
        sources: &[&verum_ast::Module],
        available: &[&VbcModule],
        resolve_export: impl Fn(&str) -> Option<Text>,
    ) -> CodegenResult<usize> {
        let parent = self.config.module_name.clone();
        let owned: Vec<_> = sources.iter().map(|source| (parent.as_str(), *source)).collect();
        self.import_owned_bootstrap_nominal_dependencies_with_resolver(&owned, available, resolve_export)
    }

    /// Import dependencies in the same per-file lexical scopes used by the
    /// declaration and body passes. Preserve the caller's archive configuration.
    pub fn import_owned_bootstrap_nominal_dependencies_with_resolver(
        &mut self,
        sources: &[(&str, &verum_ast::Module)],
        available: &[&VbcModule],
        resolve_export: impl Fn(&str) -> Option<Text>,
    ) -> CodegenResult<usize> {
        // Reserve local identities first so validation failures preserve the
        // existing ordering of side effects on `self`.
        for (parent, source) in sources {
            let previous = std::mem::replace(&mut self.config.module_name, (*parent).to_owned());
            let result = self.claim_unit_source_type_identities(&[*source]);
            self.config.module_name = previous;
            result?;
        }
        let mut catalog = BootstrapNominalCatalog::<&VbcModule>::new();
        for &module in available {
            if let Err(err) = catalog.add_module(module) {
                if let super::CodegenErrorKind::InvalidSourceSignature(message) = err.kind {
                    self.reject_source_declaration(message.into())?;
                } else {
                    return Err(err);
                }
            }
        }
        self.import_owned_bootstrap_nominal_dependencies_from_catalog(
            sources,
            &catalog,
            resolve_export,
            true,
        )
    }

    /// Import dependencies using a pre-built [`BootstrapNominalCatalog`].
    /// Avoids re-validating and re-indexing all prior bootstrap modules on
    /// every consumer module.
    pub fn import_owned_bootstrap_nominal_dependencies_with_catalog<M: Borrow<VbcModule>>(
        &mut self,
        sources: &[(&str, &verum_ast::Module)],
        catalog: &BootstrapNominalCatalog<M>,
        resolve_export: impl Fn(&str) -> Option<Text>,
    ) -> CodegenResult<usize> {
        self.import_owned_bootstrap_nominal_dependencies_from_catalog(
            sources,
            catalog,
            resolve_export,
            false,
        )
    }

    fn import_owned_bootstrap_nominal_dependencies_from_catalog<M: Borrow<VbcModule>>(
        &mut self,
        sources: &[(&str, &verum_ast::Module)],
        nom_catalog: &BootstrapNominalCatalog<M>,
        resolve_export: impl Fn(&str) -> Option<Text>,
        identities_claimed: bool,
    ) -> CodegenResult<usize> {
        // Reserve all local identities before importing any dependency ID.
        if !identities_claimed {
            for (parent, source) in sources {
                let previous =
                    std::mem::replace(&mut self.config.module_name, (*parent).to_owned());
                let result = self.claim_unit_source_type_identities(&[*source]);
                self.config.module_name = previous;
                result?;
            }
        }
        let catalog = &nom_catalog.catalog;
        let functions = &nom_catalog.functions;
        let bare = &nom_catalog.bare;
        let mut names = BTreeSet::new();
        let mut scoped_value_names: BTreeSet<(String, String)> = BTreeSet::new();
        let mut local_owners: BTreeSet<String> = BTreeSet::new();
        let mut local_free_fns: BTreeSet<(String, String)> = BTreeSet::new();
        let mut structural_kinds = Set::new();
        let mut scalar_ids: BTreeSet<u32> = BTreeSet::new();
        let mut scopes: Vec<_> = sources.iter().map(|(parent, source)| {
            let owner = self.source_file_owner(source, parent);
            (owner, source.items.as_slice(), verum_ast::prelude::implicit_prelude_path(source))
        }).collect();
        while let Some((owner, items, prelude)) = scopes.pop() {
            local_owners.insert(owner.clone());
            let qualify = |written: String| {
                // Path's Relative segment renders as `.::`, hence `..`
                // after the same separator normalization used by mounts.
                let parts = mount_path_parts(&written);
                Self::resolve_module_path_head_in_scope(&parts, &owner)
                    .map(|parts| parts.join(".")).unwrap_or(written)
            };
            // Resolve dotted `super.*` / `.*` / `cog.*` expression paths against
            // this file or inline module's own lexical owner rather than the
            // enclosing directory unit (`config.module_name`).
            let previous_source_module = self.ctx.current_source_module.replace(owner.clone());
            let mut paths = SourceNames {
                names: BTreeSet::new(),
                structural_kinds: Set::new(),
                scalar_ids: BTreeSet::new(),
                codegen: Some(self),
            };
            let mut bindings = HashMap::new();
            let mut globs = Vec::new();
            let mut body_mount_targets = Vec::new();
            let mut body_mount_globs = Vec::new();
            for item in items {
                if !self.should_compile_item(item) { continue; }
                if let ItemKind::Module(child) = &item.kind && let Some(items) = &child.items {
                    let scope = crate::module::qualify_module_name(&owner, child.name.name.as_str());
                    scopes.push((scope, items.as_slice(), prelude));
                    continue;
                }
                if let ItemKind::Function(func) = &item.kind {
                    local_free_fns.insert((owner.clone(), func.name.name.to_string()));
                }
                paths.visit_item(item);
                if let ItemKind::Mount(decl) = &item.kind {
                    visit_named_mounts(&decl.tree, decl.alias.as_ref(), &mut |alias, target| {
                        bindings.insert(alias.to_owned(), target);
                    });
                    globs.extend(Self::extract_glob_mount_paths(&decl.tree)
                        .into_iter().map(|parts| {
                            Self::resolve_module_path_head_in_scope(&parts, &owner)
                                .unwrap_or(parts).join(".")
                        }));
                } else {
                    self.collect_body_mounts(item, &owner, &mut body_mount_targets, &mut body_mount_globs);
                }
            }
            let discovered_names = paths.names;
            structural_kinds.extend(paths.structural_kinds);
            scalar_ids.extend(paths.scalar_ids);
            self.ctx.current_source_module = previous_source_module;
            for target in bindings.values().chain(body_mount_targets.iter()) {
                let qualified = qualify(target.clone());
                scoped_value_names.insert((owner.clone(), qualified.clone()));
                names.insert(qualified);
            }
            for name in discovered_names {
                let (head, tail) = name.split_once('.').unwrap_or((&name, ""));
                if !bindings.contains_key(head) && (!globs.is_empty() || !body_mount_globs.is_empty() || prelude.is_some()) {
                    if tail.is_empty() {
                        for glob in globs.iter().chain(body_mount_globs.iter()).map(String::as_str).chain(prelude) {
                            scoped_value_names.insert((owner.clone(), format!("{glob}.{head}")));
                        }
                    }
                    // Resolve only the written glob's public exports. Retain
                    // its source authority so semantic signatures see the
                    // same binding while collecting and compiling this file.
                    let candidates: BTreeSet<_> = globs.iter().chain(body_mount_globs.iter()).map(String::as_str).chain(prelude).filter_map(|glob| {
                        let written = format!("{glob}.{head}");
                        let declared = resolve_export(&written)
                            .or_else(|| resolve_export(&format!("core.{written}")))?;
                        // The source unit owns its local declarations and does
                        // not import its own provisional header. Its exported
                        // types still participate in glob and prelude lookup.
                        let public = |key: &str| {
                            if let Some(visibility) = self.source_type_visibility.get(key) {
                                return visibility.is_public();
                            }
                            catalog.get(key).is_some_and(|&(mi, ti, _)| {
                                matches!(nom_catalog.module(mi).types[ti].visibility, crate::types::Visibility::Public)
                            })
                        };
                        if public(declared.as_str()) {
                            Some(declared.into_string())
                        } else {
                            let rooted = format!("core.{declared}");
                            public(&rooted).then_some(rooted)
                        }
                    }).collect();
                    if !candidates.is_empty() {
                        let selected = (candidates.len() == 1)
                            .then(|| candidates.first().unwrap().clone());
                        // Record glob/prelude resolutions separately from explicit
                        // named mounts so `definition_lexical_scopes` hashes the
                        // identical source lexical inputs in Pass 1 and Pass 2.
                        self.bootstrap_glob_type_mounts
                            .entry(owner.as_str().into())
                            .or_default()
                            .insert(head.into(), selected.clone().map(Text::from));
                        if let Some(selected) = selected {
                            names.insert(if tail.is_empty() { selected }
                                else { format!("{selected}.{tail}") });
                        }
                        continue;
                    }
                    if tail.is_empty() && !globs.is_empty() {
                        // A glob miss cannot borrow an unrelated globally
                        // unique leaf. Local declarations are collected later.
                        continue;
                    }
                }
                let qualified = qualify(match bindings.get(head) {
                    Some(owner) if tail.is_empty() => owner.clone(),
                    Some(owner) => format!("{owner}.{tail}"),
                    None => name,
                });
                if qualified.contains('.') {
                    scoped_value_names.insert((owner.clone(), qualified.clone()));
                }
                names.insert(qualified);
            }
        }
        let mut selected = BTreeSet::new();
        // import_protocols reserves protocol IDs in the emitted type table. A
        // reserved ID refers to its declaration even if no source item names it.
        // Complete semantic protocols through the normal descriptor+bindings path.
        for protocol in self.protocol_registry.values() {
            let key = crate::module::qualify_module_name(&protocol.source_module, &protocol.name);
            if self.type_name_to_id.contains_key(&key)
                && catalog.get(&key).is_some_and(|&(mi, ti, _)| {
                    nom_catalog.module(mi).types[ti].source_declaration.is_some()
                })
            {
                selected.insert(key);
            }
        }

        for kind in &structural_kinds {
            if let Some(keys) = nom_catalog.structural_by_kind.get(kind) {
                for key in keys {
                    selected.insert(key.clone());
                }
            }
        }
        // Built-in scalar types (Int, Float, Bool, Char, ...) and their
        // language scalar aliases (Byte -> UInt8, Int64 -> Int, Float64 -> Float,
        // ISize -> Int, ...) are parser-level primitives whose methods live in
        // `core.base.primitives`. Select one canonical scalar carrier per
        // distinct primitive spelling mapping to each referenced built-in ID so
        // downstream modules inherit all protocol-impl method descriptors
        // (e.g. `Int.cmp`, `Byte.fmt_debug`, `Float.partial_cmp`) independently
        // of compile order.
        for &raw_scalar_id in &scalar_ids {
            let scalar_id = TypeId(raw_scalar_id);
            let mut best_by_spelling: BTreeMap<String, _> = BTreeMap::new();
            for key in &nom_catalog.core_base_keys {
                let &(mi, ti, ref cached_rank) = &catalog[key];
                let module = nom_catalog.module(mi);
                let ty = &module.types[ti];
                let owner = ty
                    .origin_module
                    .and_then(|id| module.strings.get(id))
                    .unwrap_or(&module.name);
                if local_owners.contains(owner) {
                    continue;
                }
                let Some(spelling) = declared_name(module, ty) else {
                    continue;
                };
                if ty.canonical_scalar_type_id(spelling) != Some(scalar_id) {
                    continue;
                }
                let rank = cached_rank
                    .clone()
                    .unwrap_or_else(|| nom_catalog.type_rank(mi, ty, key));
                let score = (
                    key.as_str() == format!("core.base.primitives.{spelling}"),
                    rank,
                );
                let replace = best_by_spelling
                    .get(spelling)
                    .is_none_or(|(_, old_score)| score > *old_score);
                if replace {
                    best_by_spelling.insert(spelling.to_owned(), (key.clone(), score));
                }
            }
            for (_, (key, _)) in best_by_spelling {
                selected.insert(key);
            }
        }
        let is_local_free_fn = |mi: usize, fi: usize| -> bool {
            let module = nom_catalog.module(mi);
            let function = &module.functions[fi];
            let owner = function
                .origin_module
                .and_then(|id| module.strings.get(id))
                .unwrap_or(&module.name);
            let source_name = function
                .declaration_identity
                .as_ref()
                .and_then(|id| module.strings.get(id.source_name))
                .or_else(|| module.strings.get(function.name).and_then(|n| n.rsplit('.').next()));
            source_name.is_some_and(|leaf| {
                local_free_fns.contains(&(owner.to_owned(), leaf.to_owned()))
            })
        };
        let mut resolved_exports = Map::<Text, Text>::new();
        let mut function_sites = BTreeSet::new();
        let mut free_callable_exports: Vec<(String, String)> = Vec::new();
        for (consumer_owner, candidate_name) in scoped_value_names {
            if !candidate_name.contains('.') {
                continue;
            }
            if let Some(&(mi, fi, _)) = functions
                .get(&candidate_name)
                .or_else(|| functions.get(&format!("core.{candidate_name}")))
            {
                if !is_local_free_fn(mi, fi) {
                    function_sites.insert((mi, fi));
                }
                continue;
            }
            let mut targets = self.bootstrap_value_export_targets(&candidate_name, &consumer_owner);
            if targets.is_empty() && !candidate_name.starts_with("core.") {
                targets = self.bootstrap_value_export_targets(
                    &format!("core.{candidate_name}"),
                    &consumer_owner,
                );
            }
            for target in targets {
                if let Some(&(mi, fi, _)) = functions
                    .get(&target)
                    .or_else(|| functions.get(&format!("core.{target}")))
                {
                    if is_local_free_fn(mi, fi) {
                        continue;
                    }
                    function_sites.insert((mi, fi));
                    let canonical = if functions.contains_key(&target) {
                        target
                    } else {
                        format!("core.{target}")
                    };
                    if candidate_name != canonical {
                        free_callable_exports.push((candidate_name.clone(), canonical));
                    }
                }
            }
        }
        for name in names {
            // Free-function roots require a written module path or an exact
            // mount binding. An unrelated bare registry alias is not authority.
            if name.contains('.') {
                if let Some(&(mi, fi, _)) = functions
                    .get(&name)
                    .or_else(|| functions.get(&format!("core.{name}")))
                {
                    if !is_local_free_fn(mi, fi) {
                        function_sites.insert((mi, fi));
                    }
                }
            }
            let resolved = if name.contains('.') {
                resolve_export(&name).or_else(|| {
                    // The source callback adds type re-exports. An already
                    // exact archive declaration (including restricted
                    // exports) keeps the original import contract on a miss.
                    // Never broaden this to a same-leaf lookup.
                    (catalog.contains_key(&name)
                        || catalog.contains_key(&format!("core.{name}")))
                        .then(|| Text::from(name.as_str()))
                })
            } else {
                Some(Text::from(name.as_str()))
            };
            let Some(resolved) = resolved else { continue; };
            let key = if catalog.contains_key(resolved.as_str()) {
                Some(resolved.to_string())
            } else if catalog.contains_key(&format!("core.{resolved}")) {
                Some(format!("core.{resolved}"))
            } else if !resolved.contains(".") {
                bare.get(resolved.as_str()).cloned().flatten()
            } else {
                None
            };
            if let Some(key) = key {
                if name.contains('.') {
                    resolved_exports.insert(name.into(), Text::from(key.as_str()));
                }
                selected.insert(key);
            }
        }
        let mut pending: Vec<_> = selected.iter().cloned().collect();
        let mut referenced = HashMap::new();
        let mut add_dependencies = |mi: usize,
                                key: &str,
                                ids: Vec<TypeId>,
                                selected: &mut BTreeSet<String>,
                                pending: &mut Vec<String>|
         -> CodegenResult<()> {
            for id in ids {
                if let Some(dependency) = nom_catalog.source_key(mi, id) {
                    if !nom_catalog.source_keys[mi].contains_key(&id) {
                        referenced.insert((mi, id), dependency);
                    }
                    if selected.insert(dependency.clone()) {
                        pending.push(dependency.clone());
                    }
                } else if !id.is_builtin() && id.well_known_name().is_none() {
                    return Err(CodegenError::internal(format!(
                        "bootstrap nominal dependency {key} references unknown source TypeId {} in {}",
                        id.0, nom_catalog.module(mi).name
                    )));
                }
            }
            Ok(())
        };
        for &(mi, fi) in &function_sites {
            let module = nom_catalog.module(mi);
            let function = &module.functions[fi];
            let key = function_identity(module, function).ok_or_else(|| {
                CodegenError::internal(format!(
                    "bootstrap function {} has no source identity in {}",
                    function.id.0, module.name
                ))
            })?;
            add_dependencies(
                mi,
                &key,
                function_ids(function),
                &mut selected,
                &mut pending,
            )?;
        }
        while let Some(key) = pending.pop() {
            let (mi, ti, _) = catalog[&key];
            let module = nom_catalog.module(mi);
            let ty = &module.types[ti];
            // Inherited default bodies and their where-clauses carry source
            // paths beyond the protocol's runtime TypeRefs. Select those
            // dependencies from the declaring file, even if the implementor
            // never names them.
            if ty.kind == TypeKind::Protocol
                && let Some((owner, _)) = key.rsplit_once('.')
                && let Some(protocol) = self.protocol_registry.get(&key)
                && protocol.source_module == owner && !protocol.default_methods.is_empty()
            {
                let mounts = module.declaration_type_bindings.get(&Text::from(owner));
                let mut paths = SourceNames {
                    names: BTreeSet::new(),
                    structural_kinds: Set::new(),
                    scalar_ids: BTreeSet::new(),
                    codegen: None,
                };
                for method in protocol.default_methods.values() {
                    paths.visit_function(method);
                }
                for name in paths.names {
                    let local = crate::module::qualify_module_name(owner, &name);
                    let dependency = if catalog.contains_key(&local) {
                        Some(local.clone())
                    } else if let Some(mount) = mounts.and_then(|scope| scope.get(&Text::from(name.as_str()))) {
                        mount.as_ref().map(|path| path.to_string())
                    } else if name.contains('.') {
                        Some(name.clone())
                    } else {
                        None
                    };
                    if let Some(ref dependency) = dependency
                        && catalog.contains_key(dependency) && selected.insert(dependency.clone())
                    {
                        pending.push(dependency.clone());
                    }
                    // Protocol default bodies can also call sibling, mounted,
                    // glob-imported, or prelude free functions (e.g.
                    // `Iterator.advance_by` -> `range`, `Iterator.chunks` /
                    // `Ord.clamp` -> `core.base.panic.assert`). Import their
                    // remapped signature and nominal dependencies.
                    let mut fn_sites_for_name = Vec::new();
                    if let Some(&(fmi, ffi, _)) = functions.get(&local).or_else(|| {
                        dependency.as_deref().and_then(|dep| {
                            functions
                                .get(dep)
                                .or_else(|| functions.get(&format!("core.{dep}")))
                        })
                    }) {
                        fn_sites_for_name.push((fmi, ffi));
                    } else if !name.contains('.') {
                        for target in self.bootstrap_scope_value_targets(owner, &name) {
                            if let Some(&(fmi, ffi, _)) = functions
                                .get(&target)
                                .or_else(|| functions.get(&format!("core.{target}")))
                            {
                                fn_sites_for_name.push((fmi, ffi));
                            }
                        }
                    }
                    for (fmi, ffi) in fn_sites_for_name {
                        if !is_local_free_fn(fmi, ffi) && function_sites.insert((fmi, ffi)) {
                            let fn_mod = nom_catalog.module(fmi);
                            let fn_desc = &fn_mod.functions[ffi];
                            let fn_key = function_identity(fn_mod, fn_desc).ok_or_else(|| {
                                CodegenError::internal("bootstrap default dependency has no source identity")
                            })?;
                            add_dependencies(fmi, &fn_key, function_ids(fn_desc), &mut selected, &mut pending)?;
                        }
                    }
                }
                self.retain_declaration_type_scope(module, owner)?;
            }
            add_dependencies(mi, &key, descriptor_ids(ty), &mut selected, &mut pending)?;
            let methods = nom_catalog.methods_for_module(mi);
            if let Some(methods) = methods.get(key.as_str()) {
                for &fi in methods {
                    let function = &module.functions[fi];
                    function_sites.insert((mi, fi));
                    let method = function_identity(module, function).ok_or_else(|| {
                        CodegenError::internal("bootstrap method has no source identity")
                    })?;
                    add_dependencies(mi, &method, function_ids(function), &mut selected, &mut pending)?;
                }
            }
        }
        let mut target_ids = HashMap::new();
        for key in &selected {
            let (mi, ti, _) = catalog[key];
            let module = nom_catalog.module(mi);
            let source = &module.types[ti];
            let leaf = declared_name(module, source).unwrap();
            let id = source.canonical_scalar_type_id(leaf)
                .or_else(|| source.canonical_record_type_id(
                    leaf,
                    source.origin_module.and_then(|owner| module.strings.get(owner)),
                ))
                .or_else(|| source.canonical_structural_type_id(leaf))
                .or_else(|| self.type_name_to_id.get(key).copied())
                .unwrap_or_else(|| {
                    self.type_name_to_id
                        .get(leaf)
                        .copied()
                        .filter(|id| {
                            source.permits_reserved_collection_id(*id, leaf,
                                source.origin_module.and_then(|owner| module.strings.get(owner)))
                                && id.well_known_name() == Some(leaf)
                                // This legacy ABI allocation guard is separate
                                // from export resolution above. Even canonical
                                // source descriptors have module-local IDs; only
                                // their declaring owner may complete a reserved
                                // carrier, never an unrelated same-leaf type.
                                && verum_common::well_known_types::WellKnownType::from_name(leaf)
                                    .and_then(|known| known.canonical_archive_modules().first().copied())
                                    == key.rsplit_once('.').map(|(owner, _)| owner)
                                // A same-named nominal is not a scalar. Genuine
                                // scalar carriers were selected above by kind+ID.
                                && TypeId::from_well_known_scalar_name(leaf).is_none()
                                && self.type_by_id(*id).is_none()
                                && (!verum_common::well_known_types::BUILTIN_VARIANT_CARRIERS
                                    .iter()
                                    .any(|(name, _)| *name == leaf)
                                    || key.rsplit_once('.').is_some_and(|(owner, name)| {
                                        Self::canonical_sum_type_id(owner, name) == Some(*id)
                                    }))
                        })
                        .unwrap_or_else(|| self.alloc_user_type_id())
                });
            self.type_name_to_id.insert(key.clone(), id);
            if let Some(short) = key.strip_prefix("core.") {
                self.type_name_to_id.insert(short.to_owned(), id);
            }
            target_ids.insert(key.clone(), id);
        }
        let mut method_exports = HashMap::<String, Vec<String>>::new();
        for (written, declared) in resolved_exports {
            if let Some(id) = target_ids.get(declared.as_str()) {
                self.type_name_to_id.insert(written.to_string(), *id);
                if written != declared {
                    self.retain_nominal_reexport(&written, &declared);
                    method_exports.entry(declared.into_string()).or_default()
                        .push(written.into_string());
                }
            }
        }
        // Build source→target remap tables ONLY for modules actually touched by
        // `selected` or `function_sites`, using each module's pre-inverted
        // `source_ids_by_key` map instead of scanning every module's full table.
        let mut touched_modules = BTreeSet::<usize>::new();
        for key in &selected {
            touched_modules.insert(catalog[key].0);
        }
        for &(mi, _) in &function_sites {
            touched_modules.insert(mi);
        }
        let mut maps = HashMap::<usize, HashMap<u32, u32>>::with_capacity(touched_modules.len());
        for &mi in &touched_modules {
            let mut remap = HashMap::<u32, u32>::new();
            let by_key = &nom_catalog.source_ids_by_key[mi];
            for (key, &target) in &target_ids {
                if let Some(source_ids) = by_key.get(key) {
                    for &source in source_ids {
                        remap.insert(source.0, target.0);
                    }
                }
            }
            maps.insert(mi, remap);
        }
        for ((owner, source), key) in referenced {
            if let Some(remap) = maps.get_mut(&owner) {
                remap.insert(source.0, target_ids[key].0);
            }
        }
        let protocol_maps: HashMap<usize, HashMap<TypeId, TypeId>> = maps
            .iter()
            .map(|(&mi, remap)| {
                (
                    mi,
                    remap
                        .iter()
                        .map(|(&src, &dst)| (TypeId(src), TypeId(dst)))
                        .collect(),
                )
            })
            .collect();
        for key in &selected {
            let (mi, ti, _) = catalog[key];
            let module = nom_catalog.module(mi);
            self.retain_type_declaration_scopes(module, &module.types[ti])?;
            let mut ty = module.types[ti].clone();
            // Retain this fact from the original descriptor: unresolved glue
            // becomes None below, but that loss cannot authorize absorption.
            let carrier_eligible = declared_name(module, &module.types[ti])
                .is_some_and(|name| module.types[ti].is_impl_only_scalar_carrier(name));
            let remap = &maps[&mi];
            let tr = |value: &TypeRef| remap_type_ref_archive(value, remap);
            for implementation in ty.protocols.iter_mut().chain(&mut ty.blanket_implementations) {
                implementation.methods = self.import_protocol_slots_indexed(
                    nom_catalog,
                    mi,
                    &module.types[ti],
                    implementation,
                )?;
                if let Some(head) = &mut implementation.application {
                    for argument in &mut head.arguments { *argument = tr(argument); }
                }
                for (_, target) in &mut implementation.associated_types {
                    *target = tr(target);
                }
            }
            ty.drop_fn = ty.drop_fn.and_then(|id| {
                let name = nom_catalog.bootstrap_function_name(mi, id)?;
                let target = self.ctx.functions.get(name)?;
                self.ctx
                    .resolved_name_by_id
                    .borrow_mut()
                    .entry(target.id.0)
                    .or_insert_with(|| name.to_owned());
                Some(target.id.0)
            });
            ty.clone_fn = ty.clone_fn.and_then(|id| {
                let name = nom_catalog.bootstrap_function_name(mi, id)?;
                let target = self.ctx.functions.get(name)?;
                self.ctx
                    .resolved_name_by_id
                    .borrow_mut()
                    .entry(target.id.0)
                    .or_insert_with(|| name.to_owned());
                Some(target.id.0)
            });
            let owner = ty
                .origin_module
                .and_then(|id| module.strings.get(id))
                .unwrap_or(&module.name);
            // Keep `implementation.protocol` and field/alias/projection TypeRefs
            // in the source module's ID space so `import_archive_type_with_carrier_eligibility`
            // validates `ty` against its archive-local `ty.id` (including open blanket
            // `row.protocol.0 == descriptor.id.0` and `RecordFieldProjection.owner == descriptor.id`)
            // before remapping them into local codegen ID space.
            self.import_archive_type_with_carrier_eligibility(
                &ty,
                &module.strings,
                &protocol_maps[&mi],
                Some(remap),
                Some(owner),
                Some(carrier_eligible),
                super::ArchiveProtocols::Relocated,
            );
            self.check_source_declaration_error()?;
            if self.source_type_visibility.contains_key(key) {
                self.bootstrap_local_forwards.insert(Text::from(key.as_str()));
            }
            let local = target_ids[key];
            // Old descriptors without origin still have a known owning unit.
            // Carry it now so a second import cannot attribute them to us.
            let origin = crate::types::StringId(self.ctx.intern_string_raw(owner));
            // Scalar aliases share an ID, but their named carriers retain
            // separate source metadata (for example Byte and UInt8).
            let scalar_name = declared_name(module, &ty)
                .filter(|name| ty.canonical_scalar_type_id(name).is_some())
                .map(|name| crate::types::StringId(self.ctx.intern_string_raw(name)));
            if let Some(imported) = self.types.iter_mut().find(|imported| {
                imported.id == local && scalar_name.is_none_or(|name| {
                    imported.name == name && imported.kind == ty.kind
                })
            }) {
                imported.origin_module = Some(origin);
                // Unlike a general archive import, these two fields have
                // already been translated through the bootstrap registry.
                imported.drop_fn = ty.drop_fn;
                imported.clone_fn = ty.clone_fn;
            }
            let params = ty
                .type_params
                .iter()
                .filter_map(|param| module.strings.get(param.name).map(str::to_owned))
                .collect::<Vec<_>>();
            self.ctx
                .type_generic_params
                .insert(key.clone(), params.clone());
            let leaf = declared_name(module, &ty).unwrap();
            if self.type_name_to_id.get(leaf) == Some(&local) {
                self.ctx.type_generic_params.insert(leaf.to_owned(), params);
            }
            // Register consumer-local nominal value constructors (`Newtype`,
            // `Tuple`, `Unit`) so imported value types like `FileDesc(fd)` bind
            // to this consumer's remapped `TypeId` rather than a producer-pool
            // `TypeId` or a missing `global_function_registry` entry across a
            // cycle. Mirrors `archive_ctx_loader::register_nominal_constructors`.
            if let Some(local_desc) = self.type_by_id(local).cloned()
                && local_desc.exports_value_constructor()
            {
                let info = FunctionInfo::for_nominal_constructor(
                    &local_desc,
                    Text::from(key.as_str()),
                    |id| self.ctx.strings.get(id.0 as usize).map(String::as_str),
                );
                let is_replaceable_nominal_ctor = |existing: &FunctionInfo| {
                    existing.nominal_constructor_type().is_some()
                        || (!existing.has_source_body
                            && existing.variant_tag.is_none()
                            && existing.id == FunctionId(u32::MAX / 2))
                };
                let replace_canonical = self
                    .ctx
                    .lookup_function(key)
                    .is_none_or(is_replaceable_nominal_ctor);
                if replace_canonical {
                    self.ctx.register_function_authoritative(key.clone(), info.clone());
                }
                let bind_leaf = self.type_name_to_id.get(leaf) == Some(&local)
                    && self
                        .ctx
                        .lookup_function(leaf)
                        .is_none_or(is_replaceable_nominal_ctor);
                if bind_leaf {
                    self.ctx.register_function_authoritative(leaf.to_owned(), info);
                }
                if local_desc.is_transparent_wrapper {
                    self.ctx.newtype_names.insert(key.clone());
                    if bind_leaf {
                        self.ctx.newtype_names.insert(leaf.to_owned());
                    }
                    if let Some(inner_name) = local_desc
                        .fields
                        .first()
                        .and_then(|field| self.scoped_callable_type_name(&field.type_ref, None))
                        .map(Text::into_string)
                    {
                        self.ctx
                            .newtype_inner_type
                            .insert(key.clone(), inner_name.clone());
                        if bind_leaf {
                            self.ctx
                                .newtype_inner_type
                                .insert(leaf.to_owned(), inner_name);
                        }
                    }
                }
            }
        }
        // FunctionInfo is another pool-owned TypeRef carrier: leaving its
        // return in the source pool would undo the type import on a call chain.
        let mut signatures = Map::new();
        let mut callable_exports = free_callable_exports;
        let mut scoped_free_declarations: Vec<(String, String, FunctionId)> = Vec::new();
        let mut spawned = Map::new();
        let mut declarations = super::callable_owner_rosters::ImportedImplementations::default();
        for (mi, fi) in function_sites {
            let module = nom_catalog.module(mi);
            let function = &module.functions[fi];
            if function.source_signature.is_some() {
                let owner = function.origin_module.and_then(|id| module.strings.get(id))
                    .unwrap_or(&module.name);
                self.retain_declaration_type_scope(module, owner)?;
            }
            if let Some(id) = nom_catalog
                .bootstrap_function_name(mi, function.id.0)
                .and_then(|name| self.ctx.functions.get(name))
                .map(|info| info.id)
            {
                if function.parent_type.is_none()
                    && let Some(identity) = &function.declaration_identity
                    && identity.lexical_parent.is_none()
                    && let Some(source_name) = module.strings.get(identity.source_name)
                    && let Some(signature) = &function.source_signature
                    && signature.name.name == source_name
                {
                    let owner = function
                        .origin_module
                        .and_then(|sid| module.strings.get(sid))
                        .unwrap_or(&module.name);
                    scoped_free_declarations.push((
                        owner.to_owned(),
                        source_name.to_owned(),
                        id,
                    ));
                }
                let parent = function
                    .declaration_identity
                    .as_ref()
                    .and_then(|identity| identity.lexical_parent)
                    .and_then(|parent| {
                        nom_catalog
                            .bootstrap_function_name(mi, parent.0)
                            .and_then(|name| self.ctx.functions.get(name))
                            .map(|info| info.id)
                    });
                let remap = &maps[&mi];
                let descriptor = self.import_forward_declaration(module, function, id, remap, parent)?;
                // The forward descriptor already owns consumer-pool types. Reuse its
                // projections for the lookup tables rather than walking the producer's
                // type graph again. Keep ABI slots distinct from semantic parameters.
                let result = descriptor.binding_result_type().clone();
                let yielded = descriptor.yield_type.clone();
                let parameters = descriptor.params.iter().map(|param| param.type_ref.clone()).collect();
                let semantic_params = descriptor.semantic_params.clone();
                let remapped_semantic_return = descriptor.semantic_return.clone();
                self.retain_declared_callable(descriptor, None)?;
                let roster = self.imported_callable_generic_roster(
                    module, function, remap, spawned.entry(mi).or_default(), &mut declarations,
                );
                self.source_callable_rosters.insert(id, roster);
                // Forward registrations may have no source signature yet, or
                // may have been seeded from another compilation unit's TypeId
                // pool. The selected module's declaration owns the exact
                // semantic result and parameters; never remap another pool's
                // `info.callable_signature` through `maps[mi]`.
                let callable = super::formal_parameters::remapped_callable(function, remap);
                // Pattern and overload lookup still consume a type spelling.
                // Derive it from the remapped source signature (or semantic_return
                // for contextual `using [...]` callables), so an optional forward
                // hint cannot lose or substitute the payload's owner.
                let result_type = callable
                    .as_ref()
                    .and_then(|signature| match signature {
                        TypeRef::Function { return_type, .. } => Some(return_type.as_ref()),
                        _ => None,
                    })
                    .or(remapped_semantic_return.as_ref());
                let result_name = result_type.and_then(|return_type| {
                    let scope = function.type_params.iter().filter_map(|parameter|
                        module.strings.get(parameter.name).map(|name| (name.to_owned(), parameter.id.0)))
                        .collect();
                    self.scoped_callable_type_name(return_type, Some(&scope)).map(Text::into_string)
                });
                // A type re-export also names its declaration-owned methods.
                // Keep their actual FunctionInfo identity and generic roster;
                // synthesizing an external stub here would erase CallG witnesses.
                if let Some(parent_tid) = function.parent_type
                    && let Some(canonical) = function_identity(module, function)
                {
                    if let Some(parent) = nom_catalog.source_key(mi, parent_tid)
                        && let Some(exports) = method_exports.get(parent)
                        && let Some(member) = canonical.strip_prefix(&format!("{parent}."))
                    {
                        for written in exports {
                            callable_exports.push((format!("{written}.{member}"), canonical.clone()));
                        }
                    }
                    if parent_tid.is_builtin()
                        && let Some(leaf) = parent_tid.well_known_name()
                        && canonical.starts_with("core.base.")
                    {
                        let prim_parts = canonical
                            .strip_prefix("core.base.primitives.")
                            .and_then(|rest| rest.split_once('.'))
                            .filter(|(alias, _)| TypeId::from_well_known_scalar_name(alias) == Some(parent_tid));
                        let member = prim_parts
                            .map(|(_, member)| member)
                            .or_else(|| {
                                nom_catalog
                                    .source_key(mi, parent_tid)
                                    .and_then(|p| canonical.strip_prefix(&format!("{p}.")))
                            });
                        if let Some(member) = member {
                            let short = format!("{leaf}.{member}");
                            if self
                                .ctx
                                .lookup_function(&short)
                                .is_none_or(|existing| crate::stub_ranges::is_stub_id(existing.id.0))
                            {
                                callable_exports.push((short, canonical.clone()));
                            }
                            if let Some((alias, _)) = prim_parts
                                && alias != leaf
                            {
                                let alias_short = format!("{alias}.{member}");
                                if self
                                    .ctx
                                    .lookup_function(&alias_short)
                                    .is_none_or(|existing| crate::stub_ranges::is_stub_id(existing.id.0))
                                {
                                    callable_exports.push((alias_short, canonical));
                                }
                            }
                        }
                    }
                }
                // Bootstrap consumers compile before imported bodies exist in
                // `self.functions`. Preserve the same declaration-owned input
                // facts used by ordinary archive call lowering, in this pool.
                self.ctx.archive_fn_param_types.insert(id.0, parameters);
                self.ctx.semantic_fn_params.remove(&id);
                if let Some(params) = semantic_params {
                    self.ctx.semantic_fn_params.insert(id, params);
                }
                self.ctx.archive_fn_parameter_generics.insert(
                    id.0,
                    (0..function.params.len()).map(|index|
                        function.parameter_generic_id(index, |name| module.strings.get(name))).collect(),
                );
                // Preserve the ordered sites' last update for a shared ID.
                // Resolution reads names/IDs only, so signatures can be applied
                // together after all source-owned parameter facts are carried.
                signatures.insert(id, ImportedSignature {
                    result,
                    yielded,
                    callable,
                    result_name,
                    intrinsic_name: function
                        .intrinsic_name
                        .and_then(|sid| module.strings.get(sid))
                        .map(str::to_owned),
                    parameter_names: function.params.iter().map(|parameter|
                        module.strings.get(parameter.name).map(str::to_owned))
                        .collect::<Option<_>>()
                        .ok_or_else(|| CodegenError::internal("missing source parameter name"))?,
                });
            }
        }
        apply_function_signatures_indexed(&mut self.ctx.functions, &signatures);
        for (owner, source_name, id) in scoped_free_declarations {
            if let Some(info) = self.ctx.lookup_function_by_id(id).cloned() {
                self.ctx
                    .register_function_declaration(&owner, &source_name, &info);
            }
        }
        for (export, canonical) in callable_exports {
            if let Some(info) = self.ctx.lookup_qualified_function(&canonical).cloned() {
                self.ctx.register_function_authoritative(export, info);
            }
        }
        Ok(selected.len())
    }

    /// A selected source binding is authoritative even when it cannot resolve.
    /// Walk actual lexical parents, never namespace prefixes or sibling aliases.
    pub(super) fn source_nominal_type_id(&self, name: &str) -> Option<Option<TypeId>> {
        self.source_nominal_type_id_in_scope(name, self.lexical_type_scope())
    }

    pub(super) fn source_nominal_type_id_in_scope(&self, name: &str, scope: &str) -> Option<Option<TypeId>> {
        if let Some((head, tail)) = name.split_once('.') {
            return Some(self.qualified_source_type_id(name, head, tail, scope));
        }
        let mut owner = scope;
        loop {
            if let Some(local) = self.type_name_to_id.get(&format!("{owner}.{name}")) {
                return Some(Some(*local));
            }
            let binding = self.source_type_binding(owner, name);
            if let Some(binding) = binding {
                return Some(binding.as_deref().and_then(|mounted|
                    self.canonical_source_export_type_id(mounted, owner)));
            }
            if let Some(selected) = self.source_glob_type_id(name, owner) { return Some(selected); }
            if let Some(binding) = self.bootstrap_glob_type_binding(owner, name) {
                return Some(binding.and_then(|mounted|
                    self.canonical_source_export_type_id(mounted, owner)));
            }
            owner = match self.lexical_type_parent(owner)? {
                Some(parent) => parent,
                None => return Some(None),
            };
        }
    }

    pub(super) fn bootstrap_glob_type_binding(&self, owner: &str, name: &str) -> Option<Option<&Text>> {
        self.bootstrap_glob_type_mounts
            .get(&Text::from(owner))
            .and_then(|scope| scope.get(&Text::from(name)))
            .map(Option::as_ref)
    }

    pub(super) fn source_type_binding(&self, owner: &str, name: &str) -> Option<Option<&Text>> {
        let owner = Text::from(owner);
        let name = Text::from(name);
        match self.source_type_mounts.get(&owner) {
            Some(scope) => scope.get(&name).and_then(|binding| self.select_type_mount(binding, &owner)),
            None => self.imported_declaration_type_bindings.get(&owner)
                .and_then(Option::as_ref).and_then(|scope| scope.get(&name)).map(Option::as_ref),
        }
    }

    /// A qualified use selects its written namespace before following exports.
    /// Imported namespace aliases and real lexical children are authoritative;
    /// an unbound relative head cannot borrow a sibling under the cog root.
    fn qualified_source_type_id(&self, name: &str, head: &str, tail: &str, scope: &str) -> Option<TypeId> {
        let mut owner = scope;
        loop {
            if let Some(binding) = self.source_type_binding(owner, head) {
                return binding.as_deref().and_then(|mounted|
                    self.canonical_source_export_type_id(&format!("{mounted}.{tail}"), scope));
            }
            let namespace = crate::module::qualify_module_name(owner, head);
            match self.declared_namespace_mount(&namespace, owner) {
                Ok(true) => return self.canonical_source_export_type_id(&format!("{namespace}.{tail}"), scope),
                Err(_) => return None,
                Ok(false) => {}
            }
            if let Some(binding) = self.bootstrap_glob_type_binding(owner, head) {
                return binding.and_then(|mounted|
                    self.canonical_source_export_type_id(&format!("{mounted}.{tail}"), scope));
            }
            owner = match self.lexical_type_parent(owner) {
                Some(Some(parent)) => parent,
                Some(None) => return None,
                None => break,
            };
        }
        // The checker spells the anonymous unit's root `cog` when publishing
        // closed local applications. Only an actual claim in this lexical
        // tree can supply that identity. A named or imported cog namespace
        // keeps authority over misses and visibility failures as well.
        if owner.is_empty() && head == "cog"
            && self.source_type_visibility.contains_key(tail)
            && self.source_module_owners.namespace(head, owner, owner).is_none()
            && !self.type_name_to_id.contains_key(name)
            && !name.match_indices('.').any(|(end, _)|
                self.imported_declaration_type_bindings.get_borrowed(&name[..end]).is_some())
        {
            let Some((mut child, _)) = tail.rsplit_once('.') else {
                // The bare slot may have been rebound by a same-named child.
                return self.type_name_to_id.get(&format!(".{tail}")).copied();
            };
            // A file with the same dotted owner is not an inline child.
            while !child.is_empty() {
                let parent = child.rsplit_once('.').map_or("", |(parent, _)| parent);
                if self.lexical_type_parent(child) != Some(Some(parent)) {
                    return None;
                }
                child = parent;
            }
            return self.canonical_source_export_type_id(tail, scope);
        }
        // The export graph and imported descriptors already carry exact owners,
        // including inline modules and bootstrap dependencies. No namespace
        // prefix may be invented for an otherwise unbound qualified spelling.
        self.canonical_source_export_type_id(name, scope)
    }

    fn exact_nominal_type_id(&self, name: &str) -> Option<TypeId> {
        self.type_name_to_id.get(name).copied().or_else(|| {
            // Bootstrap can compile an intrinsic before core.base. Its
            // explicit mount still denotes the reserved canonical sum;
            // an unrelated same-leaf mount has no such authority.
            let (owner, leaf) = name.rsplit_once('.')?;
            Self::canonical_sum_type_id(owner, leaf)
        })
    }

    /// Select a language alias only after the written source scope has no
    /// binding for that name. A failed explicit mount still owns its spelling.
    pub(super) fn selected_language_alias(
        &self, name: &str,
    ) -> Option<&'static verum_ast::language_aliases::LanguageTypeAlias> {
        self.selected_language_alias_in_scope(name, self.lexical_type_scope())
    }

    pub(super) fn selected_language_alias_in_scope(
        &self, name: &str, owner: &str,
    ) -> Option<&'static verum_ast::language_aliases::LanguageTypeAlias> {
        let declaration = verum_ast::language_aliases::lookup(name)?;
        if self.source_nominal_type_id_in_scope(name, owner).is_some()
            || self.mounted_type_path_in_scope(name, owner).is_some()
            || self.source_glob_type_id(name, owner).is_some()
        {
            return None;
        }
        Some(declaration)
    }

    /// A language declaration's primitive target cannot capture a same-named
    /// source type in the caller. Raw pointers retain the existing opaque ABI
    /// lowering, which does not establish a semantic ownership witness.
    pub(super) fn language_alias_type_ref(
        &self, declaration: &verum_ast::language_aliases::LanguageTypeAlias,
    ) -> CodegenResult<TypeRef> {
        if let verum_ast::TypeKind::Path(path) = &declaration.target.kind {
            return TypeId::from_well_known_scalar_name(&path.to_string())
                .map(TypeRef::Concrete)
                .ok_or_else(|| CodegenError::internal(format!(
                    "language alias '{}' has no declared primitive target", declaration.name)));
        }
        self.ast_type_to_type_ref(&declaration.target)
    }

    pub(super) fn nominal_type_id(&self, name: &str) -> Option<TypeId> {
        self.nominal_type_id_in_scope(name, self.lexical_type_scope())
    }

    pub(super) fn nominal_type_id_in_scope(&self, name: &str, owner: &str) -> Option<TypeId> {
        if let Some(selected) = self.source_nominal_type_id_in_scope(name, owner) { return selected; }
        if let Some(mounted) = self.mounted_type_path_in_scope(name, owner) {
            return self.source_export_type_id(mounted, owner);
        }
        if let Some(selected) = self.source_glob_type_id(name, owner) { return selected; }
        // A language scalar spelling has declaration authority in every scope.
        // An unrelated module's bare compatibility entry cannot shadow it.
        TypeId::from_well_known_scalar_name(name).or_else(|| self.exact_nominal_type_id(name))
    }

    /// One ownership check for restoring dispatch slots and recovering the
    /// binders of a method with no nominal parent. A numeric slot alone is
    /// insufficient: interface and executable IDs live in separate pools.
    pub(super) fn implementation_declares_slot(
        module: &VbcModule, receiver: &TypeDescriptor, row: &crate::types::ProtocolImpl,
        member: &crate::types::VariantDescriptor, declaration: &verum_ast::decl::ImplDecl,
        function: &FunctionDescriptor,
    ) -> bool {
        Self::implementation_declares_slot_with_protocol(
            module, receiver, row, member, declaration, function, None,
        )
    }

    fn implementation_declares_slot_with_protocol(
        module: &VbcModule, receiver: &TypeDescriptor, row: &crate::types::ProtocolImpl,
        member: &crate::types::VariantDescriptor, declaration: &verum_ast::decl::ImplDecl,
        function: &FunctionDescriptor, protocol_desc: Option<&TypeDescriptor>,
    ) -> bool {
        let Some(signature) = function.source_signature.as_deref() else { return false };
        let Some(identity) = &function.declaration_identity else { return false };
        let Some(source) = &row.source_implementation else { return false };
        let name = &signature.name.name;
        if row.methods.get(member.tag as usize) != Some(&function.id.0)
            || !module.implementation_owns_method_receiver(receiver, row, function)
            || identity.lexical_parent.is_some()
            || module.strings.get(identity.source_name) != Some(name.as_str())
            || function.origin_module.and_then(|owner| module.strings.get(owner)) != Some(source.origin_module())
            || module.strings.get(member.name) != Some(name.as_str())
        {
            return false;
        }
        // A declared override is authoritative even when its body is absent
        // or belongs to a different instantiation of the same receiver.
        let mut overrides = declaration.items.iter().filter_map(|item| match &item.kind {
            verum_ast::decl::ImplItemKind::Function(declared) if &declared.name.name == name => Some(declared),
            _ => None,
        });
        if let Some(first) = overrides.next() {
            return first == signature || overrides.any(|declared| declared == signature);
        }

        // A materialized default has its implementation's owner and scope
        // but the protocol's retained signature, including the source span.
        // Never reconstruct a missing method by matching its name alone.
        if !function.has_source_body || !function.has_definition() || function.source_receiver.is_none()
            || !row.application.as_ref().is_some_and(|head|
                function.source_definition.and_then(|d| d.implementation_scope) == Some(head.scope))
        {
            return false;
        }
        use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};
        let Some(protocol) = protocol_desc
            .or_else(|| module.get_type(TypeId(row.protocol.0)))
            .filter(|ty| ty.kind == TypeKind::Protocol)
            .and_then(|ty| ty.source_declaration.as_ref()) else { return false };
        let (TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body)) = &protocol.body
            else { return false };
        body.declared_default_methods.contains(name)
            && body.items.iter().any(|item| matches!(&item.kind,
                ProtocolItemKind::Function { decl, .. } if decl == signature))
    }

    fn import_protocol_slots_indexed<M: Borrow<VbcModule>>(
        &self,
        nom_catalog: &BootstrapNominalCatalog<M>,
        mi: usize,
        receiver: &TypeDescriptor,
        row: &crate::types::ProtocolImpl,
    ) -> CodegenResult<Vec<u32>> {
        let module = nom_catalog.module(mi);
        let Some(source) = row.source_implementation.as_ref().filter(|_| !row.methods.is_empty()) else {
            return Ok(Vec::new());
        };
        let Some(protocol) = nom_catalog
            .type_by_id(mi, TypeId(row.protocol.0))
            .filter(|ty| ty.kind == TypeKind::Protocol)
        else {
            return Ok(Vec::new());
        };
        let declaration = source.declaration_ref().map_err(|message|
            CodegenError::new(super::CodegenErrorKind::InvalidSourceSignature(message.to_string())))?;
        let mut slots = vec![u32::MAX; row.methods.len()];
        for member in &protocol.variants {
            let slot = member.tag as usize;
            let Some(&id) = row.methods.get(slot).filter(|id| **id != u32::MAX) else { continue };
            if let Some(function) = nom_catalog.function_by_id(mi, id) {
                if !Self::implementation_declares_slot_with_protocol(
                    module, receiver, row, member, declaration, function, Some(protocol),
                ) {
                    continue;
                }
                if let Some(key) = function_identity(module, function)
                    && let Some(target) = self.ctx.functions.get(&key)
                {
                    self.ctx
                        .resolved_name_by_id
                        .borrow_mut()
                        .entry(target.id.0)
                        .or_insert_with(|| key.clone());
                    slots[slot] = target.id.0;
                }
            } else if let Some(ext_name) = nom_catalog.bootstrap_function_name(mi, id)
                && Self::external_slot_matches_receiver_member(module, receiver, member, ext_name)
                && let Some(target) = self.ctx.functions.get(ext_name)
            {
                self.ctx
                    .resolved_name_by_id
                    .borrow_mut()
                    .entry(target.id.0)
                    .or_insert_with(|| ext_name.to_owned());
                slots[slot] = target.id.0;
            }
        }
        if slots.iter().all(|&slot| slot == u32::MAX) { slots.clear(); }
        Ok(slots)
    }

    fn external_slot_matches_receiver_member(
        module: &VbcModule,
        receiver: &TypeDescriptor,
        member: &crate::types::VariantDescriptor,
        ext_name: &str,
    ) -> bool {
        let Some(member_name) = module.strings.get(member.name) else {
            return false;
        };
        let Some(receiver_name) = module.strings.get(receiver.name) else {
            return false;
        };
        let suffix = format!(".{member_name}");
        let Some(prefix) = ext_name.strip_suffix(&suffix) else {
            return false;
        };
        if prefix == receiver_name {
            return true;
        }
        let owner = receiver
            .origin_module
            .and_then(|id| module.strings.get(id))
            .unwrap_or(&module.name);
        !owner.is_empty()
            && !receiver_name.contains('.')
            && prefix == format!("{owner}.{receiver_name}")
    }

    /// A source-local function ID is only a hint. Transfer a slot
    /// when its protocol member, owning implementation and retained callable
    /// signature identify the same declaration in the producer.
    pub(super) fn import_protocol_slots(
        &self, module: &VbcModule, receiver: &TypeDescriptor, row: &crate::types::ProtocolImpl,
    ) -> CodegenResult<Vec<u32>> {
        let Some(source) = row.source_implementation.as_ref().filter(|_| !row.methods.is_empty()) else {
            return Ok(Vec::new());
        };
        let Some(protocol) = module.get_type(TypeId(row.protocol.0)).filter(|ty| ty.kind == TypeKind::Protocol) else {
            return Ok(Vec::new());
        };
        let declaration = source.declaration_ref().map_err(|message|
            CodegenError::new(super::CodegenErrorKind::InvalidSourceSignature(message.to_string())))?;
        let mut slots = vec![u32::MAX; row.methods.len()];
        for member in &protocol.variants {
            let slot = member.tag as usize;
            let Some(&id) = row.methods.get(slot).filter(|id| **id != u32::MAX) else { continue };
            if let Some(function) = module.get_function(FunctionId(id)).filter(|f| f.id.0 == id)
                .or_else(|| module.functions.iter().find(|f| f.id.0 == id))
            {
                if !Self::implementation_declares_slot_with_protocol(
                    module, receiver, row, member, declaration, function, Some(protocol),
                ) {
                    continue;
                }
                if let Some(key) = function_identity(module, function)
                    && let Some(target) = self.ctx.functions.get(&key)
                {
                    self.ctx
                        .resolved_name_by_id
                        .borrow_mut()
                        .entry(target.id.0)
                        .or_insert_with(|| key.clone());
                    slots[slot] = target.id.0;
                }
            } else if let Some(ext_name) = module
                .external_function_names
                .iter()
                .find(|(fid, _)| fid.0 == id)
                .and_then(|(_, sid)| module.strings.get(*sid))
                && Self::external_slot_matches_receiver_member(module, receiver, member, ext_name)
                && let Some(target) = self.ctx.functions.get(ext_name)
            {
                self.ctx
                    .resolved_name_by_id
                    .borrow_mut()
                    .entry(target.id.0)
                    .or_insert_with(|| ext_name.to_owned());
                slots[slot] = target.id.0;
            }
        }
        if slots.iter().all(|&slot| slot == u32::MAX) { slots.clear(); }
        Ok(slots)
    }

    /// Extract block-local `ItemKind::Mount` declarations nested inside
    /// function/impl bodies using a bounded explicit worklist so bootstrap
    /// imports their nominal targets and free functions (respecting `@cfg`).
    fn collect_body_mounts(
        &self,
        root: &verum_ast::Item,
        owner: &str,
        out_targets: &mut Vec<String>,
        out_globs: &mut Vec<String>,
    ) {
        use verum_ast::{
            Expr, ExprKind, Item, Stmt, StmtKind,
            decl::{FunctionBody, ImplItemKind},
        };
        enum Work<'a> {
            Item(&'a Item),
            Block(&'a verum_ast::expr::Block),
            Stmt(&'a Stmt),
            Expr(&'a Expr),
        }
        let mut stack: Vec<Work<'_>> = Vec::new();
        let mut remaining: usize = 16_384;
        stack.push(Work::Item(root));
        while let Some(node) = stack.pop() {
            if remaining == 0 {
                break;
            }
            remaining -= 1;
            match node {
                Work::Item(item) => {
                    if !self.should_compile_item(item) {
                        continue;
                    }
                    match &item.kind {
                        ItemKind::Mount(decl) => {
                            visit_named_mounts(&decl.tree, decl.alias.as_ref(), &mut |_alias, target| {
                                out_targets.push(target);
                            });
                            out_globs.extend(Self::extract_glob_mount_paths(&decl.tree).into_iter().map(
                                |parts| {
                                    Self::resolve_module_path_head_in_scope(&parts, owner)
                                        .unwrap_or(parts)
                                        .join(".")
                                },
                            ));
                        }
                        ItemKind::Function(func) => {
                            if let Some(body) = &func.body {
                                match body {
                                    FunctionBody::Block(block) => stack.push(Work::Block(block)),
                                    FunctionBody::Expr(expr) => stack.push(Work::Expr(expr)),
                                }
                            }
                        }
                        ItemKind::Impl(impl_decl) => {
                            for impl_item in &impl_decl.items {
                                if !self.cfg_evaluator.should_include(&impl_item.attributes) {
                                    continue;
                                }
                                if let ImplItemKind::Function(func) = &impl_item.kind
                                    && let Some(body) = &func.body
                                {
                                    match body {
                                        FunctionBody::Block(block) => stack.push(Work::Block(block)),
                                        FunctionBody::Expr(expr) => stack.push(Work::Expr(expr)),
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Work::Block(block) => {
                    if let Some(tail) = &block.expr {
                        stack.push(Work::Expr(tail));
                    }
                    for stmt in block.stmts.iter().rev() {
                        stack.push(Work::Stmt(stmt));
                    }
                }
                Work::Stmt(stmt) => {
                    if !self.cfg_evaluator.should_include(&stmt.attributes) {
                        continue;
                    }
                    match &stmt.kind {
                        StmtKind::Item(item) => stack.push(Work::Item(item)),
                        StmtKind::Expr { expr, .. } => stack.push(Work::Expr(expr)),
                        StmtKind::Let { value, .. } => {
                            if let Some(expr) = value {
                                stack.push(Work::Expr(expr));
                            }
                        }
                        StmtKind::LetElse { value, else_block, .. } => {
                            stack.push(Work::Block(else_block));
                            stack.push(Work::Expr(value));
                        }
                        StmtKind::Defer(expr) | StmtKind::Errdefer(expr) => {
                            stack.push(Work::Expr(expr));
                        }
                        StmtKind::Provide { value, .. } => stack.push(Work::Expr(value)),
                        StmtKind::ProvideScope { value, block, .. } => {
                            stack.push(Work::Expr(block));
                            stack.push(Work::Expr(value));
                        }
                        StmtKind::Empty => {}
                    }
                }
                Work::Expr(expr) => match &expr.kind {
                    ExprKind::Block(block)
                    | ExprKind::Unsafe(block)
                    | ExprKind::Async(block)
                    | ExprKind::Meta(block) => stack.push(Work::Block(block)),
                    ExprKind::If { then_branch, else_branch, .. } => {
                        if let Some(else_expr) = else_branch {
                            stack.push(Work::Expr(else_expr));
                        }
                        stack.push(Work::Block(then_branch));
                    }
                    ExprKind::Match { expr: scrutinee, arms } => {
                        for arm in arms {
                            stack.push(Work::Expr(&arm.body));
                        }
                        stack.push(Work::Expr(scrutinee));
                    }
                    ExprKind::Loop { body, .. }
                    | ExprKind::While { body, .. }
                    | ExprKind::For { body, .. }
                    | ExprKind::ForAwait { body, .. } => stack.push(Work::Block(body)),
                    ExprKind::Closure { body, .. }
                    | ExprKind::Spawn { expr: body, .. }
                    | ExprKind::Paren(body)
                    | ExprKind::Try(body)
                    | ExprKind::Await(body) => stack.push(Work::Expr(body)),
                    ExprKind::Return(Some(inner)) | ExprKind::Break { value: Some(inner), .. } => {
                        stack.push(Work::Expr(inner));
                    }
                    _ => {}
                },
            }
        }
    }
}

// Read current alias ownership once; a persistent reverse index could retain
// names that authoritative registration has since rebound to another ID.
struct ImportedSignature {
    result: TypeRef,
    yielded: Option<TypeRef>,
    callable: Option<TypeRef>,
    result_name: Option<String>,
    intrinsic_name: Option<String>,
    parameter_names: verum_common::List<String>,
}

fn apply_signature_to_info(info: &mut FunctionInfo, signature: &ImportedSignature) {
    info.return_type = Some(signature.result.clone());
    info.yield_type = signature.yielded.clone();
    // Stage-one placeholders do not establish receiver roles or named
    // arguments. Restore them from the same source-owned declaration
    // that supplies structural parameter and result types.
    info.param_names = signature.parameter_names.as_slice().to_vec();
    info.param_count = info.param_names.len();
    // Preserve the source signature, including reference qualifiers,
    // while translating every nominal identity into the consumer pool.
    // Reconstructing it from ABI parameters would lose those qualifiers.
    info.callable_signature = signature.callable.clone();
    if info.intrinsic_name.is_none()
        && let Some(name) = &signature.intrinsic_name
    {
        info.intrinsic_name = Some(name.clone());
    }
    if let Some(name) = &signature.result_name {
        info.return_type_name = Some(name.clone());
        info.return_type_inner = None;
    }
}

fn apply_function_signatures_indexed(
    registry: &mut super::FunctionRegistry,
    signatures: &Map<FunctionId, ImportedSignature>,
) {
    if signatures.is_empty() {
        return;
    }
    for (&id, signature) in signatures {
        registry.update_by_id(id, |info| apply_signature_to_info(info, signature));
    }
}

#[cfg_attr(not(test), allow(dead_code))]
fn apply_function_signatures<'a>(
    functions: impl Iterator<Item = &'a mut FunctionInfo>,
    signatures: &Map<FunctionId, ImportedSignature>,
) {
    if signatures.is_empty() {
        return;
    }
    for info in functions {
        if let Some(signature) = signatures.get(&info.id) {
            apply_signature_to_info(info, signature);
        }
    }
}

#[cfg(test)]
#[path = "../../tests/codegen/bootstrap_signature_updates.rs"]
mod signature_update_tests;
