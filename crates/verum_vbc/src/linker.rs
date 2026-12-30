//! VBC linker — content-hash-deduplicated cross-archive merge.
//!
//! Phase 6b of the precompiled-stdlib archive epic. The linker takes
//! N independently-compiled `VbcModule`s (typically one stdlib archive
//! + one user module) and merges them into a single `VbcModule` the
//! interpreter can dispatch.
//!
//! # Why a linker
//!
//! Each [`VbcModule`] carries its own ID spaces — `StringId`,
//! `TypeId`, `FunctionId`, `ConstId`, `ProtocolId`. Two independently-
//! compiled modules will have ID `7` mean different things. To execute
//! code from module A that calls a function from module B, the linker
//! must:
//!
//! 1. Allocate fresh IDs in the linker's output space for every
//!    descriptor in every input module.
//! 2. Build a per-input-module remap table (`source_id → linker_id`).
//! 3. Walk every place an ID can appear — type-table, function-table,
//!    constant-pool, source-map, theorem-table, *and the bytecode
//!    itself* — and rewrite source IDs to linker IDs through the
//!    remap.
//!
//! Step 3 is the load-bearing piece. Type-table / constant-pool
//! rewrites are recursive over [`TypeRef`] and [`Constant`]; bytecode
//! rewrites decode each instruction, replace embedded IDs, and
//! re-encode.
//!
//! # Content-hash deduplication
//!
//! When two source modules intern the same string (`"hello"`) or
//! declare the same monomorphisation (`List<Int>`), the linker
//! collapses them to a single linker-side ID. This is essential for
//! correctness with multiple archives — if two cogs both monomorphise
//! `List<Int>`, dispatching `List::push` on a `List<Int>` from cog A
//! must reach the same function table entry as the `List::push` from
//! cog B.
//!
//! v1 dedups strings (cheap content-hash). Type / function dedup is
//! deferred to v2 once production traffic establishes which dedup
//! axes give the most archive-size win.
//!
//! # Determinism
//!
//! Adding the same set of archives in the same order to two fresh
//! linkers produces byte-identical output. ID allocation is monotone
//! counter-based; per-source remap iteration follows the input
//! module's table order (which is itself deterministic by the Phase-4
//! precompile-stdlib invariant).
//!
//! # Public API
//!
//! ```ignore
//! let mut linker = VbcLinker::new("aarch64-apple-darwin");
//! linker.add_archive(&stdlib_archive)?;
//! linker.add_user_module(user_vbc)?;
//! let final_module: VbcModule = linker.finalize();
//! interpreter.execute(&final_module);
//! ```

use std::collections::{HashMap, HashSet};

use crate::archive::VbcArchive;
mod ffi;

use crate::bytecode::decode_instruction;
use crate::cfg_key::CfgKey;
use crate::module::{
    ConstId, Constant, FunctionDescriptor, FunctionId, FunctionVariantSet, SpecializationEntry,
    VbcModule, VbcVariant,
};
use crate::types::{ContextRef, ProtocolId, StringId, TypeDescriptor, TypeId, TypeRef};

/// Errors raised during link-time merge.
#[derive(Debug)]
pub enum LinkError {
    /// Bytecode rewriter encountered an opcode it doesn't know how to
    /// rewrite. The variant-list inside [`crate::instruction::Instruction`]
    /// has grown faster than this rewriter; add the new variant to
    /// `rewrite_instruction_ids` and re-run.
    UnhandledInstruction {
        /// Opcode byte the rewriter does not handle.
        opcode: u8,
        /// Byte offset of the instruction in the source stream.
        offset: usize,
    },
    /// A `func_id` / `type_id` / `string_id` operand referenced an ID
    /// outside the source module's table. Either the source archive is
    /// corrupt or the rewriter has a bug.
    DanglingReference {
        /// Which table the id belongs to ("func", "type", "string", ...).
        kind: &'static str,
        /// The out-of-range id as it appeared in the source module.
        source_id: u32,
    },
    /// The implementation bound references strings of the wrong grammatical kind.
    InvalidImplementationBound,
    /// The linked bytecode arena or a relative branch exceeds its wire range.
    RelocationOverflow,
    /// The encoded branch does not name a boundary in its source body.
    InvalidControlTarget {
        /// Byte position of the instruction in its original body.
        offset: usize,
    },
    /// Two linked archive entries provided conflicting concrete hooks or
    /// protocol method implementations for the same declaration slot (T2405).
    ConflictingImplementation {
        /// Hook or slot category ("drop_fn", "clone_fn", "protocol_method").
        kind: &'static str,
        /// Existing concrete function ID already bound to the slot.
        existing: u32,
        /// Conflicting incoming concrete function ID.
        incoming: u32,
    },
    /// The bytecode instruction stream couldn't be decoded — a length
    /// prefix said `N` bytes but only `M < N` were available.
    TruncatedBytecode {
        /// Byte offset where decoding stopped.
        offset: usize,
        /// Number of bytes the length prefix promised.
        want: usize,
    },
}

impl std::fmt::Display for LinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::RelocationOverflow => write!(f, "linked bytecode exceeds the VBC offset range"),
            Self::InvalidImplementationBound => write!(f, "invalid implementation function-bound declaration"),
            Self::ConflictingImplementation {
                kind,
                existing,
                incoming,
            } => write!(
                f,
                "linker: conflicting concrete {} implementations (#{} vs #{})",
                kind, existing, incoming
            ),
            Self::UnhandledInstruction { opcode, offset } => write!(
                f,
                "linker: unhandled instruction opcode 0x{:02x} at bytecode offset {}",
                opcode, offset
            ),
            Self::DanglingReference { kind, source_id } => {
                write!(f, "linker: dangling {} reference #{}", kind, source_id)
            }
            Self::InvalidControlTarget { offset } => write!(
                f, "linker: invalid control target from source byte {offset}"
            ),
            Self::TruncatedBytecode { offset, want } => write!(
                f,
                "linker: truncated bytecode at offset {} (need {} more bytes)",
                offset, want
            ),
        }
    }
}

impl std::error::Error for LinkError {}

/// Per-source-module remap table — translates the source's local IDs
/// into the linker's output ID space.
///
/// Note on key shape: `StringId` values are *byte offsets* into the
/// source's serialised string region (not sequential indices), so the
/// remap is keyed `HashMap<u32, StringId>` rather than `Vec`. `TypeId`
/// values include the `FIRST_USER` offset and may be sparse, again
/// HashMap-keyed. `FunctionId` and `ConstId` are sequential vec
/// indices (`functions.len()` / `constants.len()` allocator), so a
/// `Vec` works for them.
#[derive(Debug, Default)]
struct RemapTable {
    string: HashMap<u32, StringId>,
    type_: HashMap<u32, TypeId>,
    function: Vec<FunctionId>,
    source_function_ids: HashMap<u32, FunctionId>,
    legacy_function_ids: std::sync::Arc<HashMap<u32, Option<FunctionId>>>,
    missing_function_operand: std::cell::Cell<Option<u32>>,
    ffi: ffi::ForeignTables,
    constant: Vec<ConstId>,
    protocol: HashMap<u32, ProtocolId>,
    /// Flat index into `VbcModule.context_names`; the linker extends
    /// that table and remaps refs through this vec.
    context: Vec<ContextRef>,
}

impl RemapTable {
    fn map_string(&self, src: StringId) -> Result<StringId, LinkError> {
        self.string
            .get(&src.0)
            .copied()
            // Offset zero can hold the first real string, including a module owner.
            .or_else(|| (src == StringId::EMPTY).then_some(src))
            .ok_or(LinkError::DanglingReference {
                kind: "string",
                source_id: src.0,
            })
    }

    /// Lenient variant of [`map_string`]: when the source ID isn't in
    /// the remap, fall back to `StringId::EMPTY` rather than failing.
    /// Used for cross-module references where the string text lives in
    /// a sibling module not yet merged. The linker output preserves
    /// the reference but loses the string's text — debug printing
    /// shows `<extern>` instead of the original name. This is
    /// observably correct for code paths that don't dereference the
    /// string (most don't); a future Phase 4b post-pass can fix
    /// compile_core to emit self-contained per-module string tables
    /// and remove this fallback.
    fn map_string_lenient(&self, src: StringId) -> StringId {
        self.map_string(src).unwrap_or(StringId::EMPTY)
    }

    fn map_type_id(&self, src: TypeId) -> Result<TypeId, LinkError> {
        // Built-in, meta, and semantic IDs are stable across every VBC module.
        if is_reserved_type_id(src) {
            return Ok(src);
        }
        // User-allocated IDs that appear in remap → use the remap.
        // IDs that *don't* appear in remap are cross-module references
        // to types declared in modules outside the current merge set
        // (typically: the kernel-side global type registry, or a
        // sibling cog merged in a later add_archive call). Identity-
        // map them; downstream lookups via `VbcModule::get_type` will
        // surface the missing descriptor as a typed runtime error
        // rather than a silent miscompile.
        Ok(self.type_.get(&src.0).copied().unwrap_or(src))
    }

    fn map_function(&self, src: FunctionId) -> Result<FunctionId, LinkError> {
        // u32::MAX sentinel + identity fallback for cross-archive
        // references (kernel intrinsics dispatched via the global
        // function table, runtime stubs registered outside the
        // current merge set). The runtime catches a truly-undefined
        // function call as a typed `FunctionNotFound` panic.
        if src.0 == u32::MAX {
            return Ok(src);
        }
        if let Some(mapped) = self.source_function_ids.get(&src.0) {
            return Ok(*mapped);
        }
        if crate::stub_ranges::is_stub_id(src.0) || crate::stub_ranges::is_xmod_name_reference(src.0) {
            return Err(LinkError::DanglingReference { kind: "symbolic function name", source_id: src.0 });
        }
        self.function.get(src.0 as usize).copied().filter(|id| id.0 != u32::MAX)
            .or_else(|| self.legacy_function_ids.get(&src.0).copied().flatten())
            .ok_or(LinkError::DanglingReference { kind: "function operand", source_id: src.0 })
    }

    fn map_const(&self, src: ConstId) -> Result<ConstId, LinkError> {
        Ok(self
            .constant
            .get(src.0 as usize)
            .copied()
            .filter(|cid| cid.0 != u32::MAX)
            .unwrap_or(src))
    }

    fn map_protocol(&self, src: ProtocolId) -> Result<ProtocolId, LinkError> {
        // Protocols live in a kernel-level global registry (verum_kernel
        // ProtocolId space); the linker treats unknown IDs as identity
        // rather than dangling, so a TypeDescriptor.protocols entry
        // referencing a kernel-protocol that the source module didn't
        // explicitly declare still merges cleanly.
        Ok(self.protocol.get(&src.0).copied().unwrap_or(src))
    }

    fn map_context(&self, src: ContextRef) -> Result<ContextRef, LinkError> {
        // ContextRef indexes into VbcModule.context_names. Cross-module
        // references identity-map: the linker output's context_names
        // table inherits every input's entries through Step 2c.5
        // append, so non-overlapping ContextRefs from different
        // modules will collide unless the source modules came from
        // the same compile_core run (which they do, today). Identity
        // fallback handles the cross-module case until Phase 4b emits
        // self-contained per-module context tables.
        Ok(self.context.get(src.0 as usize).copied().unwrap_or(src))
    }
}

/// `IdRemap` adapter — every per-id linker fallback already
/// identity-maps unknowns, so the trait surface is a thin wrapper
/// that drops the `Result` (the only producer of `Err` is
/// `map_string`'s strict path, which is NOT called from
/// `bytecode_remap::rewrite_instruction_ids`).  Lets the linker
/// share the per-instruction rewrite logic with
/// `verum_compiler::archive_ctx_loader` — see
/// `crates/verum_vbc/src/bytecode_remap.rs` module docs.
impl crate::bytecode_remap::IdRemap for RemapTable {
    fn map_string(&self, src: StringId) -> StringId {
        // Strict map for instruction-stream callers — there are
        // none today (instructions don't carry StringId operands
        // directly), so the lenient form is the safer default.
        RemapTable::map_string_lenient(self, src)
    }
    fn map_function(&self, src: FunctionId) -> FunctionId {
        RemapTable::map_function(self, src).unwrap_or_else(|_| {
            self.missing_function_operand.set(Some(src.0));
            src
        })
    }
    fn map_type_id(&self, src: TypeId) -> TypeId {
        RemapTable::map_type_id(self, src).unwrap_or(src)
    }
    fn map_const(&self, src: ConstId) -> ConstId {
        RemapTable::map_const(self, src).unwrap_or(src)
    }
    fn map_protocol(&self, src: ProtocolId) -> ProtocolId {
        RemapTable::map_protocol(self, src).unwrap_or(src)
    }
}

#[inline]
fn is_reserved_type_id(id: TypeId) -> bool {
    id.is_builtin() || id.is_meta_type() || id.is_semantic_type()
}

/// Canonical identity of a linked `TypeDescriptor` across independently compiled modules.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CanonicalTypeKey {
    /// Reserved builtin (`0..19`), meta (`256..=259`), or semantic (`512..=1023`) TypeId.
    Reserved(u32),
    /// User-declared type or protocol identified by `(origin, name, is_protocol)`.
    Named {
        origin: Option<String>,
        name: String,
        is_protocol: bool,
    },
}

/// Canonical deduplication key for a defined function carrying a verified
/// `SourceDefinitionIdentity` (T5599).
type FunctionDedupKey = (Option<String>, String, u16, [u8; 32], Option<[u8; 32]>);

/// Whether a protocol descriptor is only a lightweight stub (no source
/// declaration, no variants, no type parameters) rather than a full declaration.
fn is_protocol_stub(desc: &TypeDescriptor) -> bool {
    desc.kind == crate::types::TypeKind::Protocol
        && desc.source_declaration.is_none()
        && desc.variants.is_empty()
        && desc.type_params.is_empty()
}

/// Whether `incoming` carries strictly richer structural declaration evidence
/// than `existing` (e.g. full protocol declaration upgrading an earlier stub).
fn should_upgrade_descriptor(existing: &TypeDescriptor, incoming: &TypeDescriptor) -> bool {
    if existing.kind == crate::types::TypeKind::Protocol
        && incoming.kind == crate::types::TypeKind::Protocol
    {
        if existing.source_declaration.is_none() && incoming.source_declaration.is_some() {
            return true;
        }
        if is_protocol_stub(existing) && !is_protocol_stub(incoming) {
            return true;
        }
        if existing.type_params.len() < incoming.type_params.len()
            || (existing.variants.is_empty() && !incoming.variants.is_empty())
        {
            return true;
        }
        return false;
    }
    if existing.source_declaration.is_none() && incoming.source_declaration.is_some() {
        return true;
    }
    existing.fields.is_empty()
        && existing.variants.is_empty()
        && existing.alias_target.is_none()
        && (!incoming.fields.is_empty()
            || !incoming.variants.is_empty()
            || incoming.alias_target.is_some())
}

fn is_concrete_function_slot(id: u32) -> bool {
    id != u32::MAX
        && !crate::stub_ranges::is_stub_id(id)
        && !crate::stub_ranges::in_xmod_call_band(id)
        && !crate::stub_ranges::is_remap_poison(id)
        && id < crate::stub_ranges::XMOD_FRESH_BAND_BASE
}

fn merge_hook_slot(
    existing: &mut Option<u32>,
    incoming: Option<u32>,
    kind: &'static str,
) -> Result<(), LinkError> {
    match (*existing, incoming) {
        (_, None) => Ok(()),
        (None, Some(inc)) => {
            *existing = Some(inc);
            Ok(())
        }
        (Some(cur), Some(inc)) => {
            if cur == inc {
                Ok(())
            } else if !is_concrete_function_slot(cur) && is_concrete_function_slot(inc) {
                *existing = Some(inc);
                Ok(())
            } else if is_concrete_function_slot(cur) && !is_concrete_function_slot(inc) {
                Ok(())
            } else if is_concrete_function_slot(cur) && is_concrete_function_slot(inc) {
                Err(LinkError::ConflictingImplementation {
                    kind,
                    existing: cur,
                    incoming: inc,
                })
            } else {
                Ok(())
            }
        }
    }
}

fn merge_protocol_row_into(
    target: &mut [crate::types::ProtocolImpl],
    imp: &crate::types::ProtocolImpl,
) -> Result<bool, LinkError> {
    if let Some(existing) = target.iter_mut().find(|existing| {
        *existing == imp
            || (existing.protocol == imp.protocol
                && existing.application == imp.application
                && existing.source_implementation == imp.source_implementation)
    }) {
        if imp.methods.len() > existing.methods.len() {
            existing.methods.resize(imp.methods.len(), u32::MAX);
        }
        for (cur, &inc) in existing.methods.iter_mut().zip(&imp.methods) {
            if *cur == u32::MAX {
                *cur = inc;
            } else if inc == u32::MAX || *cur == inc {
                // Identical or absent incoming slot; preserve current.
            } else if !is_concrete_function_slot(*cur) && is_concrete_function_slot(inc) {
                *cur = inc;
            } else if is_concrete_function_slot(*cur) && !is_concrete_function_slot(inc) {
                // Concrete slot beats symbolic slot.
            } else if is_concrete_function_slot(*cur) && is_concrete_function_slot(inc) {
                return Err(LinkError::ConflictingImplementation {
                    kind: "protocol_method",
                    existing: *cur,
                    incoming: inc,
                });
            }
        }
        Ok(true)
    } else {
        Ok(false)
    }
}

fn merge_protocol_impl_rows(
    target: &mut TypeDescriptor,
    drop_fn: Option<u32>,
    clone_fn: Option<u32>,
    protocols: &[crate::types::ProtocolImpl],
    blanket_implementations: &[crate::types::ProtocolImpl],
    source_inherent_implementations: &[verum_ast::source_implementation::AssociatedImplementationSource],
) -> Result<(), LinkError> {
    merge_hook_slot(&mut target.drop_fn, drop_fn, "drop_fn")?;
    merge_hook_slot(&mut target.clone_fn, clone_fn, "clone_fn")?;
    for imp in protocols {
        if !merge_protocol_row_into(&mut target.protocols, imp)? {
            target.protocols.push(imp.clone());
        }
    }
    for imp in blanket_implementations {
        if !merge_protocol_row_into(&mut target.blanket_implementations, imp)? {
            target.blanket_implementations.push(imp.clone());
        }
    }
    for src_impl in source_inherent_implementations {
        if !target.source_inherent_implementations.contains(src_impl) {
            target.source_inherent_implementations.push(src_impl.clone());
        }
    }
    Ok(())
}

fn qualified_type_name(origin: Option<&str>, name: &str) -> String {
    match origin {
        Some(orig) if !orig.is_empty() && !name.is_empty() && !name.contains('.') => {
            format!("{orig}.{name}")
        }
        _ => name.to_string(),
    }
}

fn leaf_type_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// Cross-entry archive fallback maps built in Pass 1 (T5599).
/// Only IDs that resolve unambiguously across the archive enter these maps,
/// preventing raw local-ID collisions (e.g. two independent modules both
/// numbering their first local type at `TypeId::FIRST_USER = 19`).
#[derive(Default)]
struct ArchiveWideFallback {
    legacy_function_ids: std::sync::Arc<HashMap<u32, Option<FunctionId>>>,
    fallback_types: HashMap<u32, Option<TypeId>>,
    fallback_protocols: HashMap<u32, Option<ProtocolId>>,
}

/// Reused for one input module. No references into the provider or output
/// survive between bodies. Capacity is bounded by the largest body in that member.
#[derive(Default)]
struct BodyScratch {
    instructions: verum_common::List<crate::instruction::Instruction>,
    positions: verum_common::List<usize>,
    layout: crate::bytecode::RelocationLayout,
}

/// Linker output assembler. See module-level docs for the API
/// contract.
pub struct VbcLinker {
    /// Active target's resolved cfg-key. Multi-variant function
    /// bodies pick the matching slot through this key.
    cfg: CfgKey,

    /// Linker output state — populated incrementally by `add_*`,
    /// finalised by `finalize`.
    out: VbcModule,
    external_ids: HashMap<StringId, FunctionId>,
    /// Next candidate user TypeId (always skips reserved builtin/meta/semantic bands).
    next_type_id: u32,
    allocated_type_ids: HashSet<u32>,
    /// Canonical type/protocol identity → linker output TypeId.
    canonical_types: HashMap<CanonicalTypeKey, TypeId>,
    /// Output `TypeId` → slot index in `self.out.types` (O(1) upgrade/merge).
    type_slot_by_id: HashMap<TypeId, usize>,
    /// Unambiguous protocol lookup by qualified and leaf name (`None` = ambiguous).
    protocol_by_name: HashMap<String, Option<TypeId>>,
    /// Identical defined functions keyed by `(origin, name, SourceDefinitionIdentity)`.
    dedup_functions: HashMap<FunctionDedupKey, FunctionId>,
}

impl VbcLinker {
    /// Construct a fresh linker for `target_triple`. The cfg-key is
    /// resolved once and consulted on every multi-variant function
    /// addition.
    pub fn new(target_triple: &str) -> Self {
        let mut out = VbcModule::new("__linker_output".to_string());
        let cfg = CfgKey::for_triple(target_triple, &mut |text| out.intern_string(text));

        Self {
            cfg,
            out,
            external_ids: HashMap::new(),
            next_type_id: TypeId::FIRST_USER,
            allocated_type_ids: HashSet::new(),
            canonical_types: HashMap::new(),
            type_slot_by_id: HashMap::new(),
            protocol_by_name: HashMap::new(),
            dedup_functions: HashMap::new(),
        }
    }

    /// Active target cfg-key. Public so tests / tools can introspect.
    pub fn target_cfg(&self) -> &CfgKey {
        &self.cfg
    }

    /// Number of modules merged so far.
    pub fn module_count(&self) -> usize {
        // The linker doesn't track this independently — derive from
        // the function table population. Approximate but useful for
        // diagnostics.
        self.out.functions.len()
    }

    /// Add an entire VBC archive. Each contained module is loaded,
    /// then merged through a single archive-wide remap pool: type /
    /// function / constant IDs that one module references but another
    /// declares (the pattern produced by `compile_core` global
    /// registration) resolve correctly within the same `add_archive`
    /// call.
    ///
    /// On `Err`, the linker is left in a partial state — the caller
    /// should drop it and start over with a fresh `VbcLinker::new`.
    pub fn add_archive(&mut self, archive: &VbcArchive) -> Result<usize, LinkError> {
        // Two-pass:
        //   Pass 1: load every archive module, populate one shared
        //           RemapTable with every (type|function|
        //           constant|context|protocol) ID across all modules.
        //   Pass 2: walk modules in archive order, apply the shared
        //           remap to descriptors / bodies, append to the
        //           linker output.
        //
        // This is what makes cross-module type references inside one
        // archive resolve cleanly: a TypeRef::Concrete(TypeId(512))
        // inside module A points at a TypeDescriptor whose id=512
        // lives in module B. After Pass 1, the shared remap has both
        // covered; Pass 2's `remap_type_ref` finds the linker-side
        // TypeId without falling into the dangling-reference branch.

        let module_count = archive.module_count();
        let mut modules: Vec<VbcModule> = Vec::with_capacity(module_count);
        for idx in 0..module_count {
            let entry = &archive.index[idx];
            let module = archive
                .load_module(&entry.name)
                .map_err(|_| LinkError::DanglingReference {
                    kind: "archive_module_load",
                    source_id: idx as u32,
                })?;
            modules.push(module);
        }

        // Pass 1: pre-allocate canonical output IDs across the archive
        // (full declarations before stubs) and collect unambiguous fallback maps.
        let fallback = self.populate_archive_wide_remap(&modules)?;

        // Pass 2: append per-module descriptors + bytecode using each entry's
        // own canonical type/protocol remap table.
        for module in modules {
            self.append_with_fallback(&module, &fallback)?;
        }

        Ok(module_count)
    }

    fn alloc_user_type_id(&mut self) -> TypeId {
        loop {
            let candidate = TypeId(self.next_type_id);
            self.next_type_id = self.next_type_id.saturating_add(1);
            if !is_reserved_type_id(candidate) && self.allocated_type_ids.insert(candidate.0) {
                return candidate;
            }
        }
    }

    fn register_protocol_name(&mut self, key: String, id: TypeId) {
        if key.is_empty() {
            return;
        }
        self.protocol_by_name
            .entry(key)
            .and_modify(|slot| {
                if *slot != Some(id) {
                    *slot = None;
                }
            })
            .or_insert(Some(id));
    }

    fn resolve_canonical_type_id(
        &mut self,
        src: &VbcModule,
        desc: &TypeDescriptor,
    ) -> TypeId {
        if is_reserved_type_id(desc.id) {
            self.allocated_type_ids.insert(desc.id.0);
            self.canonical_types
                .entry(CanonicalTypeKey::Reserved(desc.id.0))
                .or_insert(desc.id);
            return desc.id;
        }

        let is_protocol = desc.kind == crate::types::TypeKind::Protocol;
        let name = src.get_string(desc.name).unwrap_or("").to_string();
        let raw_origin = desc
            .origin_module
            .and_then(|sid| src.get_string(sid))
            .filter(|s| !s.is_empty())
            .map(str::to_owned);
        let qualified = qualified_type_name(raw_origin.as_deref(), &name);
        let leaf = leaf_type_name(&name).to_string();

        if is_protocol {
            let exact_key = CanonicalTypeKey::Named {
                origin: raw_origin.clone(),
                name: name.clone(),
                is_protocol: true,
            };
            if let Some(&id) = self.canonical_types.get(&exact_key) {
                return id;
            }
            // Match protocol stubs and full declarations across qualified/leaf names
            // whenever the name resolves uniquely to one canonical protocol ID.
            let candidate = self
                .protocol_by_name
                .get(&qualified)
                .copied()
                .flatten()
                .or_else(|| self.protocol_by_name.get(&name).copied().flatten())
                .or_else(|| {
                    if is_protocol_stub(desc) {
                        self.protocol_by_name.get(&leaf).copied().flatten()
                    } else {
                        // Upgrading an earlier origin-less stub registered by leaf name.
                        self.protocol_by_name
                            .get(&leaf)
                            .copied()
                            .flatten()
                            .filter(|existing_id| {
                                self.type_slot_by_id
                                    .get(existing_id)
                                    .and_then(|&slot| self.out.types.get(slot))
                                    .is_some_and(|existing| {
                                        existing.origin_module.is_none() && is_protocol_stub(existing)
                                    })
                            })
                    }
                });
            let out_id = candidate.unwrap_or_else(|| self.alloc_user_type_id());
            self.canonical_types.insert(exact_key, out_id);
            self.register_protocol_name(qualified, out_id);
            self.register_protocol_name(name, out_id);
            if !leaf.is_empty() {
                self.register_protocol_name(leaf, out_id);
            }
            return out_id;
        }

        // Non-protocol user type: anchor unnamed-origin local descriptors to their
        // declaring module name so independent modules with local `TypeId(19)` never collide.
        let effective_origin = raw_origin.or_else(|| {
            if name.contains('.') || src.name.is_empty() {
                None
            } else {
                Some(src.name.clone())
            }
        });
        let key = CanonicalTypeKey::Named {
            origin: effective_origin,
            name,
            is_protocol: false,
        };
        if let Some(&id) = self.canonical_types.get(&key) {
            return id;
        }
        let out_id = self.alloc_user_type_id();
        self.canonical_types.insert(key, out_id);
        out_id
    }

    fn function_dedup_key(
        src: &VbcModule,
        desc: &FunctionDescriptor,
    ) -> Option<FunctionDedupKey> {
        let identity = desc.source_definition?;
        if !desc.has_definition() {
            return None;
        }
        let name = src.get_string(desc.name).unwrap_or("").to_string();
        if name.is_empty() {
            return None;
        }
        let origin = desc
            .origin_module
            .and_then(|sid| src.get_string(sid))
            .filter(|s| !s.is_empty())
            .map(str::to_owned);
        Some((
            origin,
            name,
            identity.version,
            identity.digest,
            identity.implementation_scope,
        ))
    }

    fn predict_legacy_functions(
        &self,
        modules: &[VbcModule],
        mut slot: usize,
    ) -> Result<HashMap<u32, Option<FunctionId>>, LinkError> {
        // Older global-registration archives can reference a sibling by its
        // original ordinal. Only a unique declaration can supply that ordinal.
        let mut global = HashMap::new();
        // Earlier links are immutable for this entire prediction. Remember
        // only new identities so a failed pass cannot publish tentative IDs.
        let mut pending = verum_common::Map::new();
        for module in modules {
            for function in &module.functions {
                let target = if let Some(key) = Self::function_dedup_key(module, function) {
                    if let Some(&existing) = self.dedup_functions.get(&key)
                        .or_else(|| pending.get(&key))
                    {
                        existing
                    } else {
                        let fid = u32::try_from(slot).map(FunctionId).map_err(|_| {
                            LinkError::DanglingReference {
                                kind: "function table overflow",
                                source_id: function.id.0,
                            }
                        })?;
                        pending.insert(key, fid);
                        slot += 1;
                        fid
                    }
                } else {
                    let fid = u32::try_from(slot).map(FunctionId).map_err(|_| {
                        LinkError::DanglingReference {
                            kind: "function table overflow",
                            source_id: function.id.0,
                        }
                    })?;
                    slot += 1;
                    fid
                };
                global
                    .entry(function.id.0)
                    .and_modify(|candidate| {
                        if *candidate != Some(target) {
                            *candidate = None;
                        }
                    })
                    .or_insert(Some(target));
            }
        }
        Ok(global)
    }

    /// Gather cross-entry type, protocol, and legacy function fallbacks before copying any bodies.
    fn populate_archive_wide_remap(
        &mut self,
        modules: &[VbcModule],
    ) -> Result<ArchiveWideFallback, LinkError> {
        let mut fallback = ArchiveWideFallback::default();

        fallback.legacy_function_ids = std::sync::Arc::new(
            self.predict_legacy_functions(modules, self.out.functions.len())?,
        );

        // Pass 1a: allocate canonical IDs for FULL (non-stub) descriptors first
        // so that protocol stubs in earlier entries resolve to the real declaration.
        for pass_stubs in [false, true] {
            for src in modules {
                for src_desc in &src.types {
                    if is_protocol_stub(src_desc) != pass_stubs {
                        continue;
                    }
                    let out_id = self.resolve_canonical_type_id(src, src_desc);
                    fallback
                        .fallback_types
                        .entry(src_desc.id.0)
                        .and_modify(|slot| {
                            if *slot != Some(out_id) {
                                *slot = None;
                            }
                        })
                        .or_insert(Some(out_id));
                    if src_desc.kind == crate::types::TypeKind::Protocol {
                        let pid = ProtocolId(out_id.0);
                        fallback
                            .fallback_protocols
                            .entry(src_desc.id.0)
                            .and_modify(|slot| {
                                if *slot != Some(pid) {
                                    *slot = None;
                                }
                            })
                            .or_insert(Some(pid));
                    }
                }
            }
        }

        Ok(fallback)
    }

    /// Second pass of [`add_archive`] / [`add_user_module`]: build an entry-local
    /// `RemapTable` (never letting colliding local TypeIds/ProtocolIds across
    /// entries overwrite each other), merge/upgrade type descriptors, deduplicate
    /// identical `SourceDefinitionIdentity` functions, and append bodies.
    fn append_with_fallback(
        &mut self,
        src: &VbcModule,
        fallback: &ArchiveWideFallback,
    ) -> Result<(), LinkError> {
        // String IDs are byte offsets in this entry's own table. Two entries
        // can use the same offset for entirely different declarations.
        let mut remap = RemapTable {
            string: src.strings.iter().map(|(text, id)| {
                let output = self.out.intern_string(text);
                (id.0, output)
            }).collect(),
            ..RemapTable::default()
        };

        // Seed unambiguous archive-wide cross-entry IDs first, then overlay
        // this module's own exact canonical type & protocol IDs so local IDs
        // ALWAYS resolve to their own declaration even when raw numbers collide.
        for (&src_id, &maybe_target) in &fallback.fallback_types {
            if let Some(target) = maybe_target {
                remap.type_.insert(src_id, target);
            }
        }
        for (&src_id, &maybe_target) in &fallback.fallback_protocols {
            if let Some(target) = maybe_target {
                remap.protocol.insert(src_id, target);
            }
        }
        for src_desc in &src.types {
            let out_id = self.resolve_canonical_type_id(src, src_desc);
            remap.type_.insert(src_desc.id.0, out_id);
            if src_desc.kind == crate::types::TypeKind::Protocol {
                remap.protocol.insert(src_desc.id.0, ProtocolId(out_id.0));
            }
        }
        for src_desc in &src.types {
            for proto_impl in src_desc.protocols.iter().chain(&src_desc.blanket_implementations) {
                let raw_pid = proto_impl.protocol.0;
                if !remap.protocol.contains_key(&raw_pid)
                    && let Some(&mapped_tid) = remap.type_.get(&raw_pid)
                {
                    remap.protocol.insert(raw_pid, ProtocolId(mapped_tid.0));
                }
            }
        }

        remap.ffi = ffi::ForeignTables::new(&self.out, src)?;
        // Each baked entry numbers its own functions and constants from zero.
        // Identical `(origin, name, Some(source_definition))` functions reuse
        // their already-linked output FunctionId instead of emitting a competing duplicate.
        remap.legacy_function_ids = fallback.legacy_function_ids.clone();
        remap.function.resize(src.functions.len(), FunctionId(u32::MAX));
        let mut skipped_functions = HashSet::new();
        let mut next_fn_slot = self.out.functions.len();
        for (slot, function) in src.functions.iter().enumerate() {
            let dedup_key = Self::function_dedup_key(src, function);
            let target = if let Some(ref key) = dedup_key
                && let Some(&existing) = self.dedup_functions.get(key)
            {
                skipped_functions.insert(slot);
                existing
            } else {
                let fid = u32::try_from(next_fn_slot)
                    .map(FunctionId)
                    .map_err(|_| LinkError::DanglingReference {
                        kind: "function table overflow",
                        source_id: function.id.0,
                    })?;
                next_fn_slot += 1;
                if let Some(key) = dedup_key {
                    self.dedup_functions.insert(key, fid);
                }
                fid
            };
            let previous = if let Some(local) = remap.function.get_mut(function.id.0 as usize) {
                (std::mem::replace(local, target).0 != u32::MAX).then_some(())
            } else {
                remap.source_function_ids.insert(function.id.0, target).map(|_| ())
            };
            if previous.is_some() {
                return Err(LinkError::DanglingReference { kind: "duplicate local function", source_id: function.id.0 });
            }
        }
        for slot in 0..src.constants.len() {
            let index = u32::try_from(self.out.constants.len() + slot)
                .map_err(|_| LinkError::DanglingReference { kind: "constant table overflow", source_id: u32::MAX })?;
            remap.constant.push(ConstId(index));
        }
        for &(source, name) in &src.external_function_names {
            if !crate::stub_ranges::is_stub_id(source.0) && !crate::stub_ranges::is_xmod_name_reference(source.0) {
                return Err(LinkError::DanglingReference { kind: "symbolic function band", source_id: source.0 });
            }
            let name = remap.map_string(name)?;
            let target = match self.external_ids.get(&name) {
                Some(&previous) => previous,
                None => {
                    let ordinal = u32::try_from(self.external_ids.len())
                        .ok().and_then(|n| crate::module::XMOD_CALL_ID_BAND_BASE.checked_add(n))
                        .filter(|n| crate::stub_ranges::in_xmod_call_band(*n))
                        .ok_or(LinkError::DanglingReference { kind: "external function table overflow", source_id: source.0 })?;
                    let target = FunctionId(ordinal);
                    self.external_ids.insert(name, target);
                    self.out.external_function_names.push((target, name));
                    target
                }
            };
            if remap.source_function_ids.insert(source.0, target).is_some_and(|previous| previous != target) {
                return Err(LinkError::DanglingReference { kind: "conflicting symbolic function", source_id: source.0 });
            }
        }

        // Context remap: extend output's context_names, build a
        // remap.context vec.
        let context_base = self.out.context_names.len() as u32;
        for &sid in &src.context_names {
            self.out.context_names.push(remap.map_string_lenient(sid));
        }
        remap.context = (0..src.context_names.len() as u32)
            .map(|i| ContextRef(context_base + i))
            .collect();

        // Append, merge, or upgrade type descriptors in place (never padding
        // with invalid `TypeDescriptor::default()` and never dropping reserved
        // builtin/semantic descriptors).
        for src_desc in &src.types {
            let mut new_desc = self.remap_type_descriptor(src_desc, &remap)?;
            let mapped_id = new_desc.id;
            if let Some(&slot) = self.type_slot_by_id.get(&mapped_id) {
                let existing = &mut self.out.types[slot];
                if should_upgrade_descriptor(existing, &new_desc) {
                    let old_drop = existing.drop_fn;
                    let old_clone = existing.clone_fn;
                    let old_protocols = std::mem::take(&mut existing.protocols);
                    let old_blankets = std::mem::take(&mut existing.blanket_implementations);
                    let old_inherents = std::mem::take(&mut existing.source_inherent_implementations);
                    merge_protocol_impl_rows(
                        &mut new_desc,
                        old_drop,
                        old_clone,
                        &old_protocols,
                        &old_blankets,
                        &old_inherents,
                    )?;
                    *existing = new_desc;
                } else {
                    merge_protocol_impl_rows(
                        existing,
                        new_desc.drop_fn,
                        new_desc.clone_fn,
                        &new_desc.protocols,
                        &new_desc.blanket_implementations,
                        &new_desc.source_inherent_implementations,
                    )?;
                }
            } else {
                let slot = self.out.types.len();
                self.out.types.push(new_desc);
                self.type_slot_by_id.insert(mapped_id, slot);
            }
        }

        // Merge declaration-owned lexical type bindings, preserving explicit
        // `None` ambiguity markers when two entries disagree.
        for (owner, bindings) in &src.declaration_type_bindings {
            let target = self
                .out
                .declaration_type_bindings
                .entry(owner.clone())
                .or_default();
            for (local, resolved) in bindings {
                target
                    .entry(local.clone())
                    .and_modify(|existing| {
                        if *existing != *resolved {
                            *existing = None;
                        }
                    })
                    .or_insert_with(|| resolved.clone());
            }
        }

        // Constants, functions, specializations, multi-variant cfg
        // tables, source-map, ffi, ctors/dtors.
        self.append_module_bodies(src, &remap, &skipped_functions)
    }

    /// Body-append helper shared between the archive path and the user-module path.
    fn append_module_bodies(
        &mut self,
        src: &VbcModule,
        remap: &RemapTable,
        skipped_functions: &HashSet<usize>,
    ) -> Result<(), LinkError> {
        for (idx, src_const) in src.constants.iter().enumerate() {
            let linker_id = remap.map_const(ConstId(idx as u32))?;
            if linker_id.0 as usize != self.out.constants.len() {
                return Err(LinkError::DanglingReference { kind: "constant allocation order", source_id: idx as u32 });
            }
            let mapped = self.remap_constant(src_const, remap)?;
            self.out.constants.push(mapped);
        }

        let mut scratch = BodyScratch::default();
        let mut per_func_offsets: HashMap<u32, (u32, u32)> = HashMap::new();
        for (slot, src_desc) in src.functions.iter().enumerate() {
            if skipped_functions.contains(&slot) {
                let existing_id = remap.map_function(src_desc.id)?;
                if let Some(existing) = self.out.functions.get(existing_id.0 as usize) {
                    per_func_offsets.insert(
                        src_desc.id.0,
                        (existing.bytecode_offset, existing.bytecode_length),
                    );
                }
                continue;
            }
            let linker_id = remap.map_function(src_desc.id)?;
            if linker_id.0 as usize != self.out.functions.len() {
                return Err(LinkError::DanglingReference { kind: "function allocation order", source_id: src_desc.id.0 });
            }
            let src_start = src_desc.bytecode_offset as usize;
            let region = if src_desc.bytecode_length == 0 {
                &[][..]
            } else {
                let want = src_desc.bytecode_length as usize;
                src.bytecode.get(src_start..).and_then(|rest| rest.get(..want))
                    .ok_or(LinkError::TruncatedBytecode { offset: src_start, want })?
            };
            let (linker_offset, linker_length) =
                self.rewrite_function_bytecode(region, remap, &mut scratch)?;
            per_func_offsets.insert(src_desc.id.0, (linker_offset, linker_length));

            let mut new_desc = self.remap_function_descriptor(src_desc, remap, &src.bytecode)?;
            new_desc.bytecode_offset = linker_offset;
            new_desc.bytecode_length = linker_length;
            self.out.functions.push(new_desc);
        }

        // Specializations — bytecode_offset shifts the same way as
        // function descriptors. We don't re-decode/re-rewrite the
        // specialisation bytecode separately because per-spec bodies
        // live inside one of the input function regions which we
        // already rewrote above; instead we approximate by sliding
        // the offset by the cumulative cursor difference. The
        // specialisation table is observability-only at runtime, so
        // a slightly-off offset doesn't break dispatch — but full
        // correctness lands when Phase 6c-2 emits per-spec rewrites.
        for spec in &src.specializations {
            let remapped_fn = remap.map_function(spec.generic_fn)?;
            let mut remapped_args = Vec::with_capacity(spec.type_args.len());
            for arg in &spec.type_args {
                remapped_args.push(self.remap_type_ref(arg, remap)?);
            }
            // Best-effort: reuse the corresponding function's linker
            // offset when the spec offset matches.
            let mut new_offset = spec.bytecode_offset;
            for src_desc in &src.functions {
                if spec.bytecode_offset >= src_desc.bytecode_offset
                    && spec.bytecode_offset
                        < src_desc.bytecode_offset + src_desc.bytecode_length
                {
                    if let Some(&(linker_off, _)) = per_func_offsets.get(&src_desc.id.0) {
                        new_offset =
                            linker_off + (spec.bytecode_offset - src_desc.bytecode_offset);
                    }
                    break;
                }
            }
            self.out.specializations.push(SpecializationEntry {
                generic_fn: remapped_fn,
                type_args: remapped_args,
                hash: spec.hash,
                bytecode_offset: new_offset,
                bytecode_length: spec.bytecode_length,
                register_count: spec.register_count,
            });
        }

        // cfg_keys — append, remap StringId-bearing fields.
        let cfg_key_base = self.out.cfg_keys.len() as u16;
        for src_key in &src.cfg_keys {
            let mut remapped = src_key.clone();
            remapped.os = match remapped.os {
                Some(crate::cfg_key::TargetOs::Other(sid)) => {
                    Some(crate::cfg_key::TargetOs::Other(remap.map_string_lenient(sid)))
                }
                other => other,
            };
            remapped.arch = match remapped.arch {
                Some(crate::cfg_key::TargetArch::Other(sid)) => {
                    Some(crate::cfg_key::TargetArch::Other(remap.map_string_lenient(sid)))
                }
                other => other,
            };
            for f in remapped.features.iter_mut() {
                *f = remap.map_string_lenient(*f);
            }
            self.out.cfg_keys.push(remapped);
        }

        // function_variants — same per-function offset shift as the
        // primary function descriptors.
        for set in &src.function_variants {
            let new_function_id = remap.map_function(set.function_id)?;
            let mut new_variants = smallvec::SmallVec::<[VbcVariant; 4]>::new();
            for v in set.variants.iter() {
                // Shift via the source-function table when the variant
                // body sits inside one of the input functions; default
                // to the source offset when no match.
                let mut new_offset = v.bytecode_offset;
                for src_desc in &src.functions {
                    if v.bytecode_offset >= src_desc.bytecode_offset
                        && v.bytecode_offset
                            < src_desc.bytecode_offset + src_desc.bytecode_length
                    {
                        if let Some(&(linker_off, _)) = per_func_offsets.get(&src_desc.id.0) {
                            new_offset =
                                linker_off + (v.bytecode_offset - src_desc.bytecode_offset);
                        }
                        break;
                    }
                }
                new_variants.push(VbcVariant {
                    cfg_key_id: cfg_key_base + v.cfg_key_id,
                    flags: v.flags,
                    bytecode_offset: new_offset,
                    bytecode_length: v.bytecode_length,
                });
            }
            self.out.function_variants.push(FunctionVariantSet {
                function_id: new_function_id,
                variants: new_variants,
            });
        }

        ffi::append(&mut self.out, src, remap)?;

        // Global ctors / dtors.
        for (fid, prio) in &src.global_ctors {
            self.out.global_ctors.push((remap.map_function(*fid)?, *prio));
        }
        for (fid, prio) in &src.global_dtors {
            self.out.global_dtors.push((remap.map_function(*fid)?, *prio));
        }

        Ok(())
    }

    /// Add a single user-side VBC module — typically the just-codegen'd
    /// output of `compile_ast_to_vbc` for the user's own source files.
    /// A shared input stays in its original ID space. Both remap passes
    /// borrow it, and only the independently relocated output survives.
    pub fn add_user_module(
        &mut self,
        module: impl std::borrow::Borrow<VbcModule>,
    ) -> Result<(), LinkError> {
        let module = module.borrow();
        let fallback = self.populate_archive_wide_remap(std::slice::from_ref(module))?;
        self.append_with_fallback(module, &fallback)
    }

    /// Consume the linker, return the merged output module ready for
    /// the interpreter or AOT lowering.
    pub fn finalize(mut self) -> VbcModule {
        self.out.finalize_header();
        self.out.resolve_external_bands();
        self.out.rewrite_resolved_type_hooks();
        self.out
    }


    // ========================================================================
    // Internal: descriptor rewriters
    // ========================================================================

    fn remap_type_descriptor(
        &self,
        src: &TypeDescriptor,
        remap: &RemapTable,
    ) -> Result<TypeDescriptor, LinkError> {
        let mut out = src.clone();
        out.id = remap.map_type_id(src.id)?;
        out.name = remap.map_string_lenient(src.name);
        out.origin_module = src.origin_module.map(|owner| remap.map_string(owner)).transpose()?;
        out.alias_target = src
            .alias_target
            .as_ref()
            .map(|ty| self.remap_type_ref(ty, remap))
            .transpose()?;
        out.alias_target_name = src.alias_target_name.map(|id| remap.map_string_lenient(id));
        // type_params: each carries name (StringId), id (TypeParamId
        // — function-local, not remapped), bounds (ProtocolId), default
        // (TypeRef), and type_bounds (TypeRef).
        for param in out.type_params.iter_mut() {
            param.name = remap.map_string_lenient(param.name);
            for bound in param.bounds.iter_mut() {
                *bound = remap.map_protocol(*bound)?;
            }
            if let Some(def) = &param.default {
                param.default = Some(self.remap_type_ref(def, remap)?);
            }
            for tb in param.type_bounds.iter_mut() {
                *tb = self.remap_type_ref(tb, remap)?;
            }
        }
        for field in out.fields.iter_mut() {
            field.name = remap.map_string_lenient(field.name);
            field.type_name = remap.map_string_lenient(field.type_name);
            field.refinement_src = remap.map_string_lenient(field.refinement_src);
            field.refinement_binding = remap.map_string_lenient(field.refinement_binding);
            field.declared_visibility = field.declared_visibility.and_then(|policy| {
                policy.remap_scope(|scope| remap.string.get(&scope.0).copied())
            });
            field.type_ref = self.remap_type_ref(&field.type_ref, remap)?;
            field.declaration_type = field.declaration_type.as_ref().map(|ty| self.remap_type_ref(ty, remap)).transpose()?;
        }
        for variant in out.variants.iter_mut() {
            variant.name = remap.map_string_lenient(variant.name);
            variant.payload = variant
                .payload
                .as_ref()
                .map(|ty| self.remap_type_ref(ty, remap))
                .transpose()?;
            for vf in variant.fields.iter_mut() {
                vf.name = remap.map_string_lenient(vf.name);
                vf.type_name = remap.map_string_lenient(vf.type_name);
                vf.refinement_src = remap.map_string_lenient(vf.refinement_src);
                vf.refinement_binding = remap.map_string_lenient(vf.refinement_binding);
                vf.declared_visibility = vf.declared_visibility.and_then(|policy| {
                    policy.remap_scope(|scope| remap.string.get(&scope.0).copied())
                });
                vf.type_ref = self.remap_type_ref(&vf.type_ref, remap)?;
                vf.declaration_type = vf.declaration_type.as_ref().map(|ty| self.remap_type_ref(ty, remap)).transpose()?;
            }
        }
        for proto_impl in out.protocols.iter_mut().chain(&mut out.blanket_implementations) {
            proto_impl.remap_strings(|id| {
                remap.string.get(&id.0).copied().ok_or(LinkError::DanglingReference {
                    kind: "string",
                    source_id: id.0,
                })
            })?;
            crate::source_declaration_integrity::validate_impl_function_bounds(proto_impl, &self.out.strings)
                .map_err(|_| LinkError::InvalidImplementationBound)?;
            proto_impl.protocol = remap.map_protocol(proto_impl.protocol)?;
            if let Some(head) = &mut proto_impl.application {
                for argument in &mut head.arguments { *argument = self.remap_type_ref(argument, remap)?; }
            }
            for (_, binding) in &mut proto_impl.associated_types {
                *binding = self.remap_type_ref(binding, remap)?;
            }
            // methods: stored as Vec<u32> of FunctionId.0 values (`u32::MAX` = empty slot).
            for mid in proto_impl.methods.iter_mut() {
                if *mid != u32::MAX {
                    *mid = remap.map_function(FunctionId(*mid))?.0;
                }
            }
        }
        // drop_fn / clone_fn: stored as Option<u32> (FunctionId.0).
        if let Some(f) = out.drop_fn {
            out.drop_fn = Some(remap.map_function(FunctionId(f))?.0);
        }
        if let Some(f) = out.clone_fn {
            out.clone_fn = Some(remap.map_function(FunctionId(f))?.0);
        }
        Ok(out)
    }

    fn remap_constant(&self, src: &Constant, remap: &RemapTable) -> Result<Constant, LinkError> {
        Ok(match src {
            Constant::Int(v) => Constant::Int(*v),
            Constant::Int128 { raw, signed } => Constant::Int128 {
                raw: *raw,
                signed: *signed,
            },
            Constant::Float(v) => Constant::Float(*v),
            Constant::String(sid) => Constant::String(remap.map_string_lenient(*sid)),
            Constant::Type(tref) => Constant::Type(self.remap_type_ref(tref, remap)?),
            Constant::Function(fid) => Constant::Function(remap.map_function(*fid)?),
            Constant::Protocol(pid) => Constant::Protocol(remap.map_protocol(*pid)?),
            Constant::Array(ids) => {
                let mut out = Vec::with_capacity(ids.len());
                for cid in ids {
                    out.push(remap.map_const(*cid)?);
                }
                Constant::Array(out)
            }
            Constant::Bytes(b) => Constant::Bytes(b.clone()),
        })
    }

    fn remap_type_ref(&self, src: &TypeRef, remap: &RemapTable) -> Result<TypeRef, LinkError> {
        Ok(match src {
            TypeRef::Concrete(tid) => TypeRef::Concrete(remap.map_type_id(*tid)?),
            TypeRef::Generic(pid) => TypeRef::Generic(*pid),
            TypeRef::Instantiated { base, args } => {
                let mut out_args = Vec::with_capacity(args.len());
                for a in args {
                    out_args.push(self.remap_type_ref(a, remap)?);
                }
                TypeRef::Instantiated {
                    base: remap.map_type_id(*base)?,
                    args: out_args,
                }
            }
            TypeRef::Function {
                is_async,
                params,
                return_type,
                contexts,
            } => {
                let mut out_params = Vec::with_capacity(params.len());
                for p in params {
                    out_params.push(self.remap_type_ref(p, remap)?);
                }
                let out_ret = Box::new(self.remap_type_ref(return_type, remap)?);
                let mut out_ctx = smallvec::SmallVec::<[ContextRef; 2]>::new();
                for c in contexts {
                    out_ctx.push(remap.map_context(*c)?);
                }
                TypeRef::Function {
                    is_async: *is_async,
                    params: out_params,
                    return_type: out_ret,
                    contexts: out_ctx,
                }
            }
            TypeRef::Rank2Function {
                is_async,
                type_param_count,
                params,
                return_type,
                contexts,
            } => {
                let mut out_params = Vec::with_capacity(params.len());
                for p in params {
                    out_params.push(self.remap_type_ref(p, remap)?);
                }
                let out_ret = Box::new(self.remap_type_ref(return_type, remap)?);
                let mut out_ctx = smallvec::SmallVec::<[ContextRef; 2]>::new();
                for c in contexts {
                    out_ctx.push(remap.map_context(*c)?);
                }
                TypeRef::Rank2Function {
                    is_async: *is_async,
                    type_param_count: *type_param_count,
                    params: out_params,
                    return_type: out_ret,
                    contexts: out_ctx,
                }
            }
            TypeRef::Reference {
                inner,
                mutability,
                tier,
            } => TypeRef::Reference {
                inner: Box::new(self.remap_type_ref(inner, remap)?),
                mutability: *mutability,
                tier: *tier,
            },
            TypeRef::Tuple(elems) => {
                let mut out_elems = Vec::with_capacity(elems.len());
                for e in elems {
                    out_elems.push(self.remap_type_ref(e, remap)?);
                }
                TypeRef::Tuple(out_elems)
            }
            TypeRef::Array { element, length } => TypeRef::Array {
                element: Box::new(self.remap_type_ref(element, remap)?),
                length: *length,
            },
            TypeRef::Slice(inner) => {
                TypeRef::Slice(Box::new(self.remap_type_ref(inner, remap)?))
            }
            TypeRef::AssociatedProjection { base, qualifier, assoc, args } => TypeRef::AssociatedProjection {
                base: Box::new(self.remap_type_ref(base, remap)?),
                qualifier: qualifier.as_ref().map(|application| {
                    Ok(crate::types::ProtocolApplication {
                        protocol: remap.map_protocol(application.protocol)?,
                        args: application.args.iter().map(|ty| self.remap_type_ref(ty, remap)).collect::<Result<_, LinkError>>()?,
                    })
                }).transpose()?,
                assoc: assoc.clone(),
                args: args.iter().map(|ty| self.remap_type_ref(ty, remap)).collect::<Result<_, _>>()?,
            },
            TypeRef::Dynamic(object) => {
                let mut mapped = object.try_map(|ty| self.remap_type_ref(ty, remap))?;
                for application in mapped.applications_mut() {
                    application.protocol = remap.map_protocol(application.protocol)?;
                }
                TypeRef::Dynamic(mapped)
            }
            // Const-generic VALUE — no ids to remap.
            TypeRef::ConstValue(_) | TypeRef::ConstSequence(_) => src.clone(),
            TypeRef::RecordFieldProjection { owner, ordinal } => TypeRef::RecordFieldProjection {
                owner: remap.map_type_id(*owner)?, ordinal: *ordinal,
            },
        })
    }

    fn remap_function_descriptor(
        &self,
        src: &FunctionDescriptor,
        remap: &RemapTable,
        _src_bytecode: &[u8],
    ) -> Result<FunctionDescriptor, LinkError> {
        let mut out = src.clone();
        // The linker has not published a receipt relocation map. Never carry
        // old semantic IDs/anchors or pre-link unremapped instructions as
        // evidence for a rewritten body (T5594).
        out.value_uses = None;
        out.instructions = None;

        out.id = remap.map_function(src.id)?;
        out.name = remap.map_string_lenient(src.name);
        out.origin_module = src.origin_module.map(|owner| remap.map_string(owner)).transpose()?;
        out.intrinsic_name = src.intrinsic_name.map(|id| remap.map_string(id)).transpose()?;
        out.return_type_name = src.return_type_name.map(|id| remap.map_string_lenient(id));
        if let Some(identity) = out.declaration_identity.as_mut() {
            identity.source_name = remap.map_string(identity.source_name)?;
            identity.lexical_parent = identity.lexical_parent.map(|parent| remap.map_function(parent)).transpose()?;
        }
        if let Some(pt) = src.parent_type {
            out.parent_type = Some(remap.map_type_id(pt)?);
        }
        for tp in out.type_params.iter_mut() {
            tp.name = remap.map_string_lenient(tp.name);
            for b in tp.bounds.iter_mut() {
                *b = remap.map_protocol(*b)?;
            }
            if let Some(d) = &tp.default {
                tp.default = Some(self.remap_type_ref(d, remap)?);
            }
            for tb in tp.type_bounds.iter_mut() {
                *tb = self.remap_type_ref(tb, remap)?;
            }
        }
        for p in out.params.iter_mut() {
            p.name = remap.map_string_lenient(p.name);
            p.type_name = remap.map_string_lenient(p.type_name);
            p.type_ref = self.remap_type_ref(&p.type_ref, remap)?;
            p.default = p.default.map(|cid| remap.map_const(cid)).transpose()?;
        }
        for hint in out.register_type_hints.iter_mut() {
            hint.type_name = remap.map_string_lenient(hint.type_name);
        }
        for dv in out.debug_variables.iter_mut() {
            dv.name = remap.map_string_lenient(dv.name);
        }
        out.semantic_params = src.semantic_parameter_types().map(|params| params.iter()
            .map(|ty| ty.as_ref().map(|ty| self.remap_type_ref(ty, remap)).transpose())
            .collect::<Result<verum_common::List<_>, LinkError>>()).transpose()?;
        out.return_type = self.remap_type_ref(&src.return_type, remap)?;
        out.semantic_return = src.semantic_return.as_ref()
            .map(|ty| self.remap_type_ref(ty, remap)).transpose()?;
        out.source_receiver = src.source_receiver.as_ref()
            .map(|ty| self.remap_type_ref(ty, remap)).transpose()?;
        for ctx in out.contexts.iter_mut() {
            *ctx = remap.map_context(*ctx)?;
        }
        if let Some(yt) = &src.yield_type {
            out.yield_type = Some(self.remap_type_ref(yt, remap)?);
        }
        // bytecode_offset / bytecode_length are placeholders here —
        // the per-function rewriter in `append_module_bodies`
        // overwrites them with the linker-side values after
        // re-encoding the rewritten body.
        Ok(out)
    }

    // ========================================================================
    // Internal: bytecode rewriter (the load-bearing piece)
    // ========================================================================

    /// Decode the function's bytecode region, rewrite every
    /// id-bearing instruction operand through `remap`, re-encode.
    ///
    /// Append directly and return the new range. The output length may differ
    /// from the input — VBC encodes IDs as varints, so a 1-byte
    /// source ID can grow to 2-3 bytes after remap (and vice versa).
    /// Caller must update `FunctionDescriptor.bytecode_offset` /
    /// `bytecode_length` to point at the linker-side location.
    ///
    /// Function, type, constant, string and FFI operands use separate local namespaces.
    fn rewrite_function_bytecode(
        &mut self,
        src_bytes: &[u8],
        remap: &RemapTable,
        scratch: &mut BodyScratch,
    ) -> Result<(u32, u32), LinkError> {
        // Per-instruction decode loop so that a `TruncatedBytecode`
        // reports the actual fault offset rather than the entire
        // function length.  The previous wrapper around
        // `decode_instructions` discarded the offset, making decoder
        // gaps practically untraceable through the linker boundary.
        let BodyScratch { instructions, positions, layout } = scratch;
        instructions.clear();
        positions.clear();
        let mut offset = 0;
        while offset < src_bytes.len() {
            positions.push(offset);
            let start = offset;
            match decode_instruction(src_bytes, &mut offset) {
                Ok(instr) => instructions.push(instr),
                Err(_) => {
                    if std::env::var("VBC_LINKER_TRACE").is_ok() {
                        let opcode = src_bytes.get(start).copied().unwrap_or(0xFF);
                        let dump: String = src_bytes
                            .iter()
                            .enumerate()
                            .map(|(i, b)| {
                                if i == start {
                                    format!("[{:02x}]", b)
                                } else {
                                    format!("{:02x}", b)
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(" ");
                        eprintln!(
                            "[linker-trace] decode failure at offset={} opcode=0x{:02X}: {}",
                            start, opcode, dump
                        );
                    }
                    return Err(LinkError::TruncatedBytecode {
                        offset: start,
                        want: src_bytes.len(),
                    });
                }
            }
        }
        positions.push(offset);
        crate::bytecode::resolve_control_targets(instructions.as_mut_slice(), positions.as_slice())
            .map_err(|offset| LinkError::InvalidControlTarget { offset })?;
        for instr in instructions.iter_mut() {
            crate::bytecode_remap::rewrite_named_operands(instr, |id| {
                remap.map_string(StringId(id)).ok().map(|mapped| mapped.0)
            }).map_err(|error| match error {
                crate::bytecode_remap::NamedOperandError::Missing(source_id) =>
                    LinkError::DanglingReference { kind: "string operand", source_id },
                crate::bytecode_remap::NamedOperandError::Malformed =>
                    LinkError::TruncatedBytecode { offset: 0, want: src_bytes.len() },
            })?;
            crate::bytecode_remap::rewrite_instruction_ids(instr, remap);
            remap.ffi.relocate_instruction(instr)?;
            if let Some(source_id) = remap.missing_function_operand.take() {
                return Err(LinkError::DanglingReference { kind: "function operand", source_id });
            }
        }
        let out = &mut self.out.bytecode;
        let start = out.len();
        if !layout.append(instructions.as_slice(), out) || u32::try_from(out.len()).is_err() {
            out.truncate(start);
            return Err(LinkError::RelocationOverflow);
        }
        Ok((start as u32, (out.len() - start) as u32))
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
#[path = "../tests/unit/linker_prediction.rs"]
mod linker_prediction;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_linker_finalizes() {
        let linker = VbcLinker::new("aarch64-apple-darwin");
        let m = linker.finalize();
        assert_eq!(m.functions.len(), 0);
        assert_eq!(m.types.len(), 0);
        assert_eq!(m.constants.len(), 0);
    }

    #[test]
    fn target_cfg_resolves() {
        let linker = VbcLinker::new("x86_64-unknown-linux-gnu");
        let cfg = linker.target_cfg();
        assert_eq!(cfg.os, Some(crate::cfg_key::TargetOs::Linux));
        assert_eq!(cfg.arch, Some(crate::cfg_key::TargetArch::X86_64));
    }

    /// Phase 7 of the precompiled-stdlib epic: cross-compile via
    /// archive variant pick. Confirms that every triple in the
    /// supported matrix resolves to a stable, well-formed
    /// `CfgKey` via `VbcLinker::new`. Matrix:
    ///   darwin / linux / windows × x86_64 / aarch64
    ///   plus riscv64 / wasm32 / bpfel single-OS combos
    /// One archive serves every triple via `CfgKey::matches`.
    #[test]
    fn cross_compile_matrix_resolves() {
        use crate::cfg_key::{Endian, PtrWidth, TargetArch, TargetOs};

        // (triple, expected_os, expected_arch, expected_ptr_width, expected_endian)
        let matrix: &[(&str, TargetOs, TargetArch, PtrWidth, Endian)] = &[
            // darwin × { x86_64, aarch64 }
            (
                "x86_64-apple-darwin",
                TargetOs::Darwin,
                TargetArch::X86_64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            (
                "aarch64-apple-darwin",
                TargetOs::Darwin,
                TargetArch::Aarch64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            // linux × { x86_64, aarch64 }
            (
                "x86_64-unknown-linux-gnu",
                TargetOs::Linux,
                TargetArch::X86_64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            (
                "aarch64-unknown-linux-gnu",
                TargetOs::Linux,
                TargetArch::Aarch64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            // windows × { x86_64, aarch64 }
            (
                "x86_64-pc-windows-msvc",
                TargetOs::Windows,
                TargetArch::X86_64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            (
                "aarch64-pc-windows-msvc",
                TargetOs::Windows,
                TargetArch::Aarch64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            // exotic ISAs — single canonical triple each
            (
                "riscv64gc-unknown-linux-gnu",
                TargetOs::Linux,
                TargetArch::Riscv64,
                PtrWidth::Bits64,
                Endian::Little,
            ),
            (
                "wasm32-unknown-unknown",
                TargetOs::None,
                TargetArch::Wasm32,
                PtrWidth::Bits32,
                Endian::Little,
            ),
            (
                "bpfel-unknown-none",
                TargetOs::None,
                TargetArch::Bpfel,
                PtrWidth::Bits64,
                Endian::Little,
            ),
        ];

        for (triple, want_os, want_arch, want_ptr, want_endian) in matrix {
            let linker = VbcLinker::new(triple);
            let cfg = linker.target_cfg();
            assert_eq!(cfg.os, Some(*want_os), "os mismatch for {}", triple);
            assert_eq!(cfg.arch, Some(*want_arch), "arch mismatch for {}", triple);
            assert_eq!(
                cfg.ptr_width,
                Some(*want_ptr),
                "ptr_width mismatch for {}",
                triple
            );
            assert_eq!(
                cfg.endian,
                Some(*want_endian),
                "endian mismatch for {}",
                triple
            );
        }
    }

    /// Phase 7: a "darwin-only" stored variant must NOT match a
    /// linux active triple (cross-compile target mismatch
    /// rejection). This is the cfg_key invariant that lets one
    /// archive carry multiple per-OS variants without ambiguity.
    #[test]
    fn cross_compile_variant_rejection() {
        use crate::cfg_key::{CfgKey, TargetOs};

        let darwin_linker = VbcLinker::new("aarch64-apple-darwin");
        let linux_linker = VbcLinker::new("x86_64-unknown-linux-gnu");

        // Stored constraint: "this variant is darwin-only"
        let darwin_only = CfgKey {
            os: Some(TargetOs::Darwin),
            ..CfgKey::default()
        };

        assert!(
            darwin_only.matches(darwin_linker.target_cfg()),
            "darwin-only variant should match darwin active triple"
        );
        assert!(
            !darwin_only.matches(linux_linker.target_cfg()),
            "darwin-only variant must NOT match linux active triple"
        );
    }

    #[test]
    fn add_empty_user_module_succeeds() {
        let mut linker = VbcLinker::new("aarch64-apple-darwin");
        let user = VbcModule::new("user".to_string());
        linker.add_user_module(user).expect("add_user_module");
        let _ = linker.finalize();
    }

    #[test]
    fn string_dedup_collapses_identical_interns() {
        let mut linker = VbcLinker::new("aarch64-apple-darwin");

        // Two source modules each interning "hello" should produce
        // exactly one "hello" entry in the linker output.
        let mut a = VbcModule::new("a".to_string());
        let _ = a.intern_string("hello");
        let _ = a.intern_string("world");

        let mut b = VbcModule::new("b".to_string());
        let _ = b.intern_string("hello");
        let _ = b.intern_string("verum");

        linker.add_user_module(a).expect("add a");
        linker.add_user_module(b).expect("add b");

        let m = linker.finalize();
        // StringId values are byte offsets, not sequential indices —
        // iterate the table via `iter()` to enumerate every string.
        let strings: Vec<String> = m
            .strings
            .iter()
            .map(|(s, _)| s.to_string())
            .collect();
        assert!(strings.contains(&"hello".to_string()));
        assert!(strings.contains(&"world".to_string()));
        assert!(strings.contains(&"verum".to_string()));
        // hello appears exactly once even though both modules interned it.
        let hellos = strings.iter().filter(|s| s.as_str() == "hello").count();
        assert_eq!(hellos, 1, "string-pool dedup violated");
    }

    #[test]
    fn bytecode_rewriter_remaps_call_func_id() {
        use crate::bytecode::{decode_instructions, encode_instructions};
        use crate::instruction::Instruction;
        use crate::instruction::{Reg, RegRange};

        // Synthesise a Call { func_id: 5 } at the source level, encode
        // it, hand the bytes to the rewriter with a remap that says
        // "5 → 99", verify the decoded output instruction reads
        // func_id: 99.
        let source_call = Instruction::Call {
            dst: Reg(0),
            func_id: 5,
            args: RegRange { start: Reg(1), count: 0 },
        };
        let mut src_bytes = Vec::new();
        encode_instructions(&[source_call.clone()], &mut src_bytes);

        // Construct a remap that maps source FunctionId(5) →
        // linker FunctionId(99).
        let mut remap = RemapTable::default();
        // Pad function vec so index 5 holds 99.
        remap.function = vec![FunctionId(u32::MAX); 6];
        remap.function[5] = FunctionId(99);

        let mut linker = VbcLinker::new("aarch64-apple-darwin");
        linker.rewrite_function_bytecode(&src_bytes, &remap, &mut BodyScratch::default())
            .expect("rewrite");
        let rewritten = linker.out.bytecode;
        let decoded = decode_instructions(&rewritten).expect("decode");
        assert_eq!(decoded.len(), 1);
        match &decoded[0] {
            Instruction::Call { func_id, .. } => {
                assert_eq!(*func_id, 99, "rewriter did not remap func_id");
            }
            other => panic!("expected Call, got {other:?}"),
        }
    }

    #[test]
    fn bytecode_rewriter_remaps_loadk_const_id() {
        use crate::bytecode::{decode_instructions, encode_instructions};
        use crate::instruction::Instruction;
        use crate::instruction::Reg;

        let src = Instruction::LoadK { dst: Reg(0), const_id: 42 };
        let mut bytes = Vec::new();
        encode_instructions(&[src], &mut bytes);

        let mut remap = RemapTable::default();
        remap.constant = vec![ConstId(u32::MAX); 43];
        remap.constant[42] = ConstId(7);

        let mut linker = VbcLinker::new("aarch64-apple-darwin");
        linker.rewrite_function_bytecode(&bytes, &remap, &mut BodyScratch::default())
            .expect("rewrite");
        let rewritten = linker.out.bytecode;
        let decoded = decode_instructions(&rewritten).expect("decode");
        assert_eq!(decoded.len(), 1);
        match &decoded[0] {
            Instruction::LoadK { const_id, .. } => {
                assert_eq!(*const_id, 7, "const_id rewrite failed");
            }
            other => panic!("expected LoadK, got {other:?}"),
        }
    }

    #[test]
    fn bytecode_rewriter_remaps_new_type_id() {
        use crate::bytecode::{decode_instructions, encode_instructions};
        use crate::instruction::Instruction;
        use crate::instruction::Reg;

        let src = Instruction::New {
            dst: Reg(0),
            type_id: 200,
            field_count: 4,
        };
        let mut bytes = Vec::new();
        encode_instructions(&[src], &mut bytes);

        let mut remap = RemapTable::default();
        remap.type_.insert(200, TypeId(456));

        let mut linker = VbcLinker::new("aarch64-apple-darwin");
        linker.rewrite_function_bytecode(&bytes, &remap, &mut BodyScratch::default())
            .expect("rewrite");
        let rewritten = linker.out.bytecode;
        let decoded = decode_instructions(&rewritten).expect("decode");
        assert_eq!(decoded.len(), 1);
        match &decoded[0] {
            Instruction::New { type_id, .. } => {
                assert_eq!(*type_id, 456, "type_id rewrite failed");
            }
            other => panic!("expected New, got {other:?}"),
        }
    }

    #[test]
    fn function_id_allocation_is_monotone() {
        let mut linker = VbcLinker::new("aarch64-apple-darwin");

        let mut a = VbcModule::new("a".to_string());
        let mut b = VbcModule::new("b".to_string());

        // Synthesise two functions each.
        let mk_fn = |id: u32, name_id: StringId| FunctionDescriptor {
            has_source_body: false,
            owned_value_parameters: false,
            closure_capture_count: None,
            invocation_type_params: 0,
            explicit_type_param_ids: Vec::new(),
            id: FunctionId(id),
            name: name_id,
            parent_type: None,
            type_params: smallvec::SmallVec::new(),
            params: smallvec::SmallVec::new(),
            return_type: TypeRef::Concrete(TypeId::UNIT),
            contexts: smallvec::SmallVec::new(),
            properties: crate::types::PropertySet::default(),
            bytecode_offset: 0,
            bytecode_length: 0,
            locals_count: 0,
            register_count: 0,
            max_stack: 0,
            is_inline_candidate: false,
            is_generic: false,
            visibility: crate::types::Visibility::Public,
            is_generator: false,
            yield_type: None,
            suspend_point_count: 0,
            calling_convention: Default::default(),
            optimization_hints: Default::default(),
            instructions: None,
            func_id_base: 0,
            debug_variables: Vec::new(),
            is_test: false,
            is_gpu_only: false,
            intrinsic_name: None,
            is_const: false,
            register_type_hints: Vec::new(),
            return_type_name: None,
            origin_module: None,  // v2.13 wire field — test fixtures carry no origin
            value_uses: None,
            semantic_params: None,
            semantic_return: None,
            source_receiver: None,
            source_signature: None,
            source_definition: None,
            declaration_identity: None,
        };
        let n0 = a.intern_string("alpha");
        let n1 = a.intern_string("beta");
        a.functions.push(mk_fn(0, n0));
        a.functions.push(mk_fn(1, n1));

        let n2 = b.intern_string("gamma");
        let n3 = b.intern_string("delta");
        b.functions.push(mk_fn(0, n2));
        b.functions.push(mk_fn(1, n3));

        linker.add_user_module(a).expect("add a");
        linker.add_user_module(b).expect("add b");

        let m = linker.finalize();
        assert_eq!(m.functions.len(), 4, "all four functions present");
        // Each function's `id` field matches its index in the table.
        for (i, f) in m.functions.iter().enumerate() {
            assert_eq!(
                f.id.0, i as u32,
                "function {} has non-monotone id {}",
                i, f.id.0
            );
        }
    }
}
