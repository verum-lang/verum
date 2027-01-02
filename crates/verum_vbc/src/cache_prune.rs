//! Conservative fail-closed reachability compaction for cached `VEX1`
//! interpreter images (T6605).
//!
//! Linked scripts and small/medium projects frequently pull 10,000–20,000
//! standard-library functions and thousands of type descriptors into their
//! compilation assembly even when fewer than 5% are reachable from the entry
//! point. Publishing the unpruned assembly into `ScriptCache` / `ProjectCache`
//! forces every cached repeat run to decode, hash, validate, and retain ~20+ MiB
//! of dead tables and bytecode.
//!
//! This pass compacts an already-linked executable [`VbcModule`] before `VEX1`
//! publication while preserving every runtime, CBGR, context, protocol,
//! lexical-scope, and source-map invariant:
//!
//! - Uses a closed-world worklist over declarations, method requests and
//!   live types, including lexical parents and reachable lifecycle hooks.
//! - Bails out conservatively (returns `None`, falling back to unpruned
//!   serialization) when dynamic reflection/eval (`script_engine_eval`,
//!   `MetaReflect`), unverified lifecycle hooks, non-consecutive function IDs,
//!   precompiled specialization/variant tables, or missing entry roots appear.
//! - Keeps sparse `TypeId` identities. Relocates function, constant and
//!   string operands, including declaration owners and dependency names.
//! - Re-seals `ValueUsePlan::body_hash` and `TypedExecutionFacts` digests against
//!   the re-encoded bytecode, remaps `SourceMap` entries per instruction, and
//!   runs strict fail-closed validation (`bind_and_validate_projection`,
//!   `callable_identity::validate_module`, `declaration_bindings_codec::validate_module`)
//!   before returning the compacted module.

use crate::bytecode::{RelocationLayout, decode_instruction, decode_relocatable};
use crate::bytecode_remap::{IdRemap, rewrite_instruction_ids, rewrite_named_operands};
use crate::instruction::{Instruction, MemSubOpcode, SystemSubOpcode};
use crate::module::{
    ConstId, Constant, ContextIds, ExternalTarget, FunctionDescriptor, FunctionId, SourceMap,
    SourceMapEntry, StringTable, VbcModule,
};
use crate::types::{ProtocolId, StringId, TypeDescriptor, TypeId, TypeRef};
use std::collections::VecDeque;
use verum_common::{List, Map, Maybe, OrderedMap, Set, Text};

/// Minimum total function count before cache compaction is attempted.
pub const DEFAULT_MIN_PRUNE_FUNCTIONS: usize = 64;

/// Statistics reported by [`prune_for_interpreter_cache_with_stats`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CachePruneStats {
    /// Function descriptor count before pruning.
    pub functions_before: usize,
    /// Function descriptor count after pruning.
    pub functions_after: usize,
    /// Type descriptor count before pruning.
    pub types_before: usize,
    /// Type descriptor count after pruning.
    pub types_after: usize,
    /// Bytecode buffer length (bytes) before pruning.
    pub bytecode_bytes_before: usize,
    /// Bytecode buffer length (bytes) after pruning.
    pub bytecode_bytes_after: usize,
}

struct CompactRemap<'a> {
    old_to_new_fn: &'a Map<u32, u32>,
    old_to_new_const: &'a Map<u32, u32>,
}

impl IdRemap for CompactRemap<'_> {
    fn map_function(&self, src: FunctionId) -> FunctionId {
        self.old_to_new_fn
            .get(&src.0)
            .copied()
            .map(FunctionId)
            .unwrap_or(src)
    }

    fn map_const(&self, src: ConstId) -> ConstId {
        self.old_to_new_const
            .get(&src.0)
            .copied()
            .map(ConstId)
            .unwrap_or(src)
    }
}

struct StringCompactor<'a> {
    orig: &'a StringTable,
    new_table: StringTable,
    map: Map<u32, StringId>,
}

impl<'a> StringCompactor<'a> {
    fn new(orig: &'a StringTable, module_name: &str) -> Self {
        let mut new_table = StringTable::new();
        if !module_name.is_empty() {
            new_table.intern(module_name);
        }
        let mut map = Map::new();
        map.insert(StringId::EMPTY.0, StringId::EMPTY);
        Self {
            orig,
            new_table,
            map,
        }
    }

    fn map_strict(&mut self, src: StringId) -> Option<StringId> {
        if src == StringId::EMPTY {
            return Some(StringId::EMPTY);
        }
        if let Some(&dst) = self.map.get(&src.0) {
            return Some(dst);
        }
        let s = self.orig.get(src)?;
        let dst = self.new_table.intern(s);
        self.map.insert(src.0, dst);
        Some(dst)
    }

    fn map_opt_strict(&mut self, src: Option<StringId>) -> Option<Option<StringId>> {
        match src {
            None => Some(None),
            Some(sid) => Some(Some(self.map_strict(sid)?)),
        }
    }

    fn map_lenient(&mut self, src: StringId) -> StringId {
        self.map_strict(src).unwrap_or(StringId::EMPTY)
    }

    fn finish(self) -> StringTable {
        self.new_table
    }
}

/// Conservatively prune unreachable functions and type descriptors from a linked
/// executable [`VbcModule`] prior to `VEX1` interpreter-cache serialization.
///
/// Returns `None` (fail-closed fallback to unpruned serialization) whenever the
/// module is too small, uses dynamic reflection/eval, cannot be pruned by at
/// least 15%, or fails strict post-compaction validation.
pub fn prune_for_interpreter_cache(module: &VbcModule) -> Option<VbcModule> {
    checked_projection(module).map(|checked| checked.0)
}

/// Same as [`prune_for_interpreter_cache`], exposing a configurable minimum
/// function threshold and returning compaction metrics for tests and telemetry.
pub fn prune_for_interpreter_cache_with_stats(
    module: &VbcModule,
    min_functions: usize,
) -> Option<(VbcModule, CachePruneStats)> {
    project(module, min_functions).map(|(checked, stats)| (checked.0, stats))
}

/// The writer can borrow this exact projection but cannot construct or
/// mutate it. Public pruning consumes the proof when returning a VbcModule.
pub(crate) struct CheckedProjection(VbcModule);

impl CheckedProjection {
    pub(crate) fn module(&self) -> &VbcModule {
        &self.0
    }
}

pub(crate) fn checked_projection(module: &VbcModule) -> Option<CheckedProjection> {
    if std::env::var_os("VERUM_NO_CACHE_PRUNE").is_some() {
        return None;
    }
    project(module, DEFAULT_MIN_PRUNE_FUNCTIONS).map(|(checked, _)| checked)
}

fn project(
    module: &VbcModule,
    min_functions: usize,
) -> Option<(CheckedProjection, CachePruneStats)> {
    if !module.header.is_magic_valid() || !module.header.is_version_compatible() {
        return None;
    }
    if module.functions.len() < min_functions {
        return None;
    }
    // Bail out on precompiled specialization/variant tables or populated
    // framework provenance tables that carry separate string/bytecode offsets.
    if !module.specializations.is_empty()
        || !module.function_variants.is_empty()
        || !module.framework_provenance.citations.is_empty()
        || !module.framework_provenance.translations.is_empty()
    {
        return None;
    }
    // These extensions carry input function, instruction, block and value IDs.
    // Copying them through a renumbering could associate a derivative or
    // placement with the wrong code. Keep the original executable until each
    // populated section has an explicit relocation policy (T6849).
    if !module.autodiff_graph.is_empty()
        || !module.shape_metadata.is_empty()
        || !module.mlir_hints.is_empty()
        || !module.device_hints.is_empty()
        || !module.distribution.is_empty()
    {
        return None;
    }
    // Require dense consecutive FunctionIds and zero func_id_base.
    for (idx, f) in module.functions.iter().enumerate() {
        if f.id.0 as usize != idx || f.func_id_base != 0 {
            return None;
        }
    }

    // Preserve ties and explicit selections even if implicit discovery would
    // prefer a script. A qualified owner (including core.*) can select its
    // own main. Receiver and argument checks exclude methods and ABI shims.
    let entry_roots: List<u32> = module
        .functions
        .iter()
        .filter(|f| module.entry_candidate(f, None).is_some())
        .map(|f| f.id.0)
        .collect();
    if entry_roots.is_empty() {
        return None;
    }

    let trace = std::env::var_os("VERUM_TRACE_CACHE_PRUNE").is_some();
    // Closed-world live-type interpreter reachability walk (T6605).
    // Preserves every dynamic dispatch edge reachable from live types while
    // preventing generic/bare CallM sites from pulling methods of dead nominal
    // types across unrelated stdlib modules.
    let Some(mut walk) = ClosedWorldWalk::new(module, &entry_roots) else {
        return None;
    };
    if !walk.drain_queue() {
        if trace {
            eprintln!("[cache_prune] bail: dynamic reflection or eval reachable");
        }
        return None;
    }
    if trace {
        eprintln!(
            "[cache_prune] entry_roots={} round1 reachable={}/{} live_types={}/{} ctors_deferred_left={} live_slots={} all_static_live={}",
            entry_roots.len(),
            walk.reachable_ids.len(),
            module.functions.len(),
            walk.keep_types.len(),
            module.types.len(),
            walk.deferred_static_ctors.len(),
            walk.live_static_slots.len(),
            walk.all_static_slots_live,
        );
    }

    // Retain Alias/Sum/source_declaration types required by `NominalPureOutputs`
    // for pure `source_signature`s already reached in Round 1 so any lifecycle
    // hooks they carry are scanned in Round 2 below rather than discovered late.
    let mut pure_sig_types: Set<TypeId> = Set::new();
    collect_pure_signature_types(module, &walk.reachable_ids, &mut pure_sig_types);
    for tid in pure_sig_types {
        walk.mark_type_live(tid);
    }
    if !walk.drain_queue() {
        if trace {
            eprintln!("[cache_prune] bail: dynamic reflection or eval reachable via pure-signature type");
        }
        return None;
    }

    // Close types referenced by live `blanket_implementations` rows (those
    // carrying at least one reachable/external method) before lifecycle hook
    // expansion. Dead blanket rows are excluded during `drain_types` so
    // unrelated stdlib types are not dragged into the cache image.
    loop {
        let before_types = walk.keep_types.len();
        let before_funcs = walk.reachable_ids.len();
        let mut blanket_types: Set<TypeId> = Set::new();
        for td in &module.types {
            if !walk.keep_types.contains(&td.id) {
                continue;
            }
            for row in &td.blanket_implementations {
                if blanket_row_is_live(row, &walk.reachable_ids) {
                    collect_protocol_impl_type_ids(row, &mut blanket_types);
                }
            }
        }
        for tid in blanket_types {
            walk.mark_type_live(tid);
        }
        if walk.keep_types.len() == before_types {
            break;
        }
        if !walk.drain_queue() {
            if trace {
                eprintln!("[cache_prune] bail: dynamic reflection or eval reachable via live blanket impl");
            }
            return None;
        }
        if walk.keep_types.len() == before_types && walk.reachable_ids.len() == before_funcs {
            break;
        }
    }

    // Expand lifecycle roots once. The final type pass below requires every
    // retained hook to have been covered by this execution graph.
    let mut hook_roots: Vec<u32> = Vec::new();
    for td in &module.types {
        if !walk.keep_types.contains(&td.id) {
            continue;
        }
        for hook in [td.drop_fn, td.clone_fn].into_iter().flatten() {
            if hook != u32::MAX
                && (hook as usize) < module.functions.len()
                && !walk.reachable_ids.contains(&hook)
            {
                hook_roots.push(hook);
            }
        }
    }
    if !hook_roots.is_empty() {
        for hook in hook_roots {
            walk.enqueue_func(hook);
        }
        if !walk.drain_queue() {
            if trace {
                eprintln!("[cache_prune] bail: dynamic reflection or eval reachable via lifecycle hook");
            }
            return None;
        }
    }

    let external_targets = std::mem::take(&mut walk.external_targets);
    let reachable_ids = std::mem::take(&mut walk.reachable_ids);
    let mut keep_types = std::mem::take(&mut walk.keep_types);
    let mut fact_wire_bodies = walk.fact_wire_bodies;
    // Release the dispatch indices before allocating relocation tables.
    drop(walk);
    let closed_type_count = keep_types.len();

    // Close kept functions over lexical parent chains (`callable_identity` requires
    // every ancestor of a retained callable to survive in the same module).
    let mut keep_funcs: Set<u32> = Set::new();
    let mut work: Vec<u32> = Vec::with_capacity(reachable_ids.len());
    for &fid in &reachable_ids {
        if (fid as usize) < module.functions.len() && keep_funcs.insert(fid) {
            work.push(fid);
        }
    }
    while let Some(fid) = work.pop() {
        let desc = &module.functions[fid as usize];
        if let Some(identity) = &desc.declaration_identity
            && let Some(parent) = identity.lexical_parent
            && (parent.0 as usize) < module.functions.len()
            && keep_funcs.insert(parent.0)
        {
            work.push(parent.0);
        }
    }

    // Skip compaction when it removes less than 15% of functions (not worth
    // re-encoding bytecode for already-tiny modules).
    if keep_funcs.len() * 100 >= module.functions.len() * 85 {
        return None;
    }

    // Verify the original bindings before dropping any facts or stamping
    // new digests. A relocated body cannot authenticate the original one.
    module.typed_facts.verify_against(module).ok()?;

    // Parent-only declarations supply type roots but are not execution roots.
    fact_wire_bodies += collect_body_facts(
        module,
        keep_funcs.iter().filter(|id| !reachable_ids.contains(*id)),
        &mut keep_types,
        false,
    )?;
    // Retain types named in kept `source_signature`s via `NominalPureOutputs`
    // (pure alias/sum storage lookup during `callable_identity::validate_module`).
    collect_pure_signature_types(module, &keep_funcs, &mut keep_types);
    if keep_types.len() != closed_type_count || keep_funcs.len() != reachable_ids.len() {
        close_type_descriptors(module, &mut keep_types, &keep_funcs);
    }
    // Only count the reflection/type scan, excluding reachability, relocation
    // and validation of the new image.
    debug_assert_eq!(
        fact_wire_bodies,
        keep_funcs.iter().filter(|&&id| module.functions[id as usize].bytecode_length != 0).count(),
    );
    if trace {
        eprintln!(
            "[cache_prune] final funcs={}/{} types={}/{} fact_wire_bodies={fact_wire_bodies}",
            keep_funcs.len(),
            module.functions.len(),
            keep_types.len(),
            module.types.len(),
        );
    }

    // Deterministic ascending order for dense FunctionId reassignment `0..K`.
    let mut kept_fids: Vec<u32> = keep_funcs.iter().copied().collect();
    kept_fids.sort_unstable();
    let mut old_to_new: Map<u32, u32> = Map::with_capacity(kept_fids.len());
    for (new_idx, &old_fid) in kept_fids.iter().enumerate() {
        old_to_new.insert(old_fid, new_idx as u32);
    }

    // Compact `StringTable` and `constants` alongside `functions` and `types`
    // so cached `VEX1` images do not retain tens of thousands of dead stdlib
    // strings and constant entries.
    let mut str_compactor = StringCompactor::new(&module.strings, &module.name);
    let mut old_to_new_const: Map<u32, u32> = Map::new();
    let mut new_constants: Vec<Constant> = Vec::new();
    let intern_const = |old_cid: ConstId,
                            old_to_new_const: &mut Map<u32, u32>,
                            new_constants: &mut Vec<Constant>,
                            str_compactor: &mut StringCompactor<'_>|
     -> Option<ConstId> {
        let mut stack: Vec<u32> = vec![old_cid.0];
        let mut order: Vec<u32> = Vec::new();
        let mut visiting: Set<u32> = Set::new();
        while let Some(cid) = stack.pop() {
            if old_to_new_const.contains_key(&cid) {
                continue;
            }
            if !visiting.insert(cid) {
                continue;
            }
            let c = module.constants.get(cid as usize)?;
            order.push(cid);
            if let Constant::Array(elems) = c {
                for e in elems {
                    if !old_to_new_const.contains_key(&e.0) {
                        stack.push(e.0);
                    }
                }
            }
        }
        // Assign IDs for newly discovered constants in reverse post-order so
        // nested `Constant::Array` elements are mapped before their parent.
        for &cid in order.iter().rev() {
            if old_to_new_const.contains_key(&cid) {
                continue;
            }
            let new_idx = u32::try_from(new_constants.len()).ok()?;
            old_to_new_const.insert(cid, new_idx);
            let mapped = match module.constants.get(cid as usize)? {
                Constant::Int(v) => Constant::Int(*v),
                Constant::Int128 { raw, signed } => Constant::Int128 {
                    raw: *raw,
                    signed: *signed,
                },
                Constant::Float(v) => Constant::Float(*v),
                Constant::String(sid) => Constant::String(str_compactor.map_lenient(*sid)),
                Constant::Type(tr) => Constant::Type(tr.clone()),
                Constant::Function(fid) => Constant::Function(
                    old_to_new
                        .get(&fid.0)
                        .copied()
                        .map(FunctionId)
                        .unwrap_or(*fid),
                ),
                Constant::Protocol(pid) => Constant::Protocol(*pid),
                Constant::Array(elems) => {
                    let mut mapped_elems = Vec::with_capacity(elems.len());
                    for e in elems {
                        mapped_elems.push(ConstId(*old_to_new_const.get(&e.0)?));
                    }
                    Constant::Array(mapped_elems)
                }
                Constant::Bytes(b) => Constant::Bytes(b.clone()),
            };
            new_constants.push(mapped);
        }
        old_to_new_const.get(&old_cid.0).copied().map(ConstId)
    };

    // Preserve any `Constant::Function` entries (already seeded as roots).
    for (cid, c) in module.constants.iter().enumerate() {
        if matches!(c, Constant::Function(_)) {
            intern_const(
                ConstId(cid as u32),
                &mut old_to_new_const,
                &mut new_constants,
                &mut str_compactor,
            )?;
        }
    }

    // Re-encode kept function bodies, update `ValueUsePlan::body_hash`, compact
    // `StringId`/`ConstId` operands, and track instruction offsets for `SourceMap`.
    let mut new_bytecode: Vec<u8> = Vec::with_capacity(module.bytecode.len() / 8);
    let mut new_functions: List<FunctionDescriptor> = List::with_capacity(kept_fids.len());
    let mut remapped_facts = crate::typed_facts::TypedExecutionFacts::new();
    let mut referenced_ext_fids: Set<u32> = Set::new();
    let mut layout = RelocationLayout::default();
    let has_source_map = module.source_map.is_some();
    let mut offset_map: Vec<(u32, u32, Vec<(u32, u32)>)> = Vec::new();

    for (new_idx, &old_fid) in kept_fids.iter().enumerate() {
        let mut desc = module.functions[old_fid as usize].clone();
        desc.id = FunctionId(new_idx as u32);
        desc.instructions = None;
        desc.name = str_compactor.map_lenient(desc.name);
        desc.origin_module = str_compactor.map_opt_strict(desc.origin_module)?;
        desc.intrinsic_name = str_compactor.map_opt_strict(desc.intrinsic_name)?;
        desc.return_type_name = desc
            .return_type_name
            .map(|sid| str_compactor.map_lenient(sid));
        if let Some(identity) = &mut desc.declaration_identity {
            identity.source_name = str_compactor.map_strict(identity.source_name)?;
            if let Some(parent) = identity.lexical_parent {
                identity.lexical_parent = Some(FunctionId(*old_to_new.get(&parent.0)?));
            }
        }
        for tp in &mut desc.type_params {
            tp.name = str_compactor.map_lenient(tp.name);
        }
        for p in &mut desc.params {
            p.name = str_compactor.map_lenient(p.name);
            p.type_name = str_compactor.map_lenient(p.type_name);
            if let Some(def_cid) = p.default {
                p.default = Some(intern_const(
                    def_cid,
                    &mut old_to_new_const,
                    &mut new_constants,
                    &mut str_compactor,
                )?);
            }
        }
        desc.register_type_hints.clear();
        for dv in &mut desc.debug_variables {
            dv.name = str_compactor.map_lenient(dv.name);
        }

        let mut fact = module.typed_facts.get(FunctionId(old_fid)).cloned();
        if desc.bytecode_length > 0 {
            let old_start = desc.bytecode_offset as usize;
            let old_end = old_start.checked_add(desc.bytecode_length as usize)?;
            let orig_bytes = module.bytecode.get(old_start..old_end)?;

            let mut old_instr_offsets: Vec<u32> = Vec::new();
            if has_source_map {
                let mut cur = 0usize;
                while cur < orig_bytes.len() {
                    old_instr_offsets.push((old_start + cur) as u32);
                    decode_instruction(orig_bytes, &mut cur).ok()?;
                }
            }

            let mut instrs = decode_relocatable(orig_bytes).ok()?;
            // Register all constants referenced by this body before rewriting.
            for instr in &instrs {
                match instr {
                    Instruction::LoadK { const_id, .. } => {
                        intern_const(
                            ConstId(*const_id),
                            &mut old_to_new_const,
                            &mut new_constants,
                            &mut str_compactor,
                        )?;
                    }
                    Instruction::MetaQuote { bytes_const_id, .. } => {
                        intern_const(
                            ConstId(*bytes_const_id),
                            &mut old_to_new_const,
                            &mut new_constants,
                            &mut str_compactor,
                        )?;
                    }
                    _ => {}
                }
            }
            let remap = CompactRemap {
                old_to_new_fn: &old_to_new,
                old_to_new_const: &old_to_new_const,
            };
            for instr in &mut instrs {
                collect_external_func_refs(instr, &mut referenced_ext_fids);
                rewrite_instruction_ids(instr, &remap);
                rewrite_named_operands(instr, |id| {
                    str_compactor.map_strict(StringId(id)).map(|s| s.0)
                })
                .ok()?;
            }

            let new_start = new_bytecode.len();
            if !layout.append(&instrs, &mut new_bytecode) {
                return None;
            }
            if new_bytecode.len() > u32::MAX as usize {
                return None;
            }
            let new_end = new_bytecode.len();
            let new_slice = &new_bytecode[new_start..new_end];
            desc.bytecode_offset = new_start as u32;
            desc.bytecode_length = (new_end - new_start) as u32;

            // verify_against checked each input fact before relocation.
            // A plan alone carries no such proof. Never repair a stale plan
            // by stamping it with the new body's digest.
            if fact.is_some() || desc.value_uses.is_some() {
                let original = fact.as_ref().map_or_else(
                    || *blake3::hash(orig_bytes).as_bytes(),
                    |f| f.bytecode_digest,
                );
                let digest = if orig_bytes == new_slice {
                    original
                } else {
                    *blake3::hash(new_slice).as_bytes()
                };
                if let Some(plan) = &mut desc.value_uses {
                    if plan.body_hash != original {
                        return None;
                    }
                    plan.body_hash = digest;
                }
                if let Some(fact) = &mut fact {
                    fact.bytecode_digest = digest;
                }
            }

            if has_source_map {
                let mut pairs = Vec::with_capacity(old_instr_offsets.len());
                let mut cur = 0usize;
                let mut idx = 0usize;
                while cur < new_slice.len() && idx < old_instr_offsets.len() {
                    pairs.push((old_instr_offsets[idx], (new_start + cur) as u32));
                    decode_instruction(new_slice, &mut cur).ok()?;
                    idx += 1;
                }
                offset_map.push((old_start as u32, old_end as u32, pairs));
            }
        } else {
            desc.bytecode_offset = 0;
            desc.bytecode_length = 0;
        }
        if let Some(mut fact) = fact {
            // Empty bodies retain their verified empty-slice digest.
            fact.function_id = desc.id;
            remapped_facts.insert(fact).ok()?;
        }
        new_functions.push(desc);
    }

    // Compact `TypeTable`, keeping sparse `TypeId`s intact and remapping
    // `drop_fn`, `clone_fn`, protocol method vtable slots, and `StringId`s.
    let mut remap_slot_opt = |id: u32| -> Option<u32> {
        if id == u32::MAX {
            return None;
        }
        if let Some(&new_id) = old_to_new.get(&id) {
            return Some(new_id);
        }
        if crate::stub_ranges::is_stub_id(id) || crate::stub_ranges::is_xmod_name_reference(id) {
            referenced_ext_fids.insert(id);
            return Some(id);
        }
        None
    };

    let mut new_types: List<TypeDescriptor> = List::new();
    let mut kept_type_names: Set<&str> = Set::new();
    for td in &module.types {
        if !keep_types.contains(&td.id) {
            continue;
        }
        let mut cloned = td.clone();
        if let Some(name) = module.strings.get(cloned.name) {
            kept_type_names.insert(name);
        }
        cloned.name = str_compactor.map_lenient(cloned.name);
        cloned.origin_module = str_compactor.map_opt_strict(cloned.origin_module)?;
        cloned.alias_target_name = cloned
            .alias_target_name
            .map(|sid| str_compactor.map_lenient(sid));
        for tp in &mut cloned.type_params {
            tp.name = str_compactor.map_lenient(tp.name);
        }
        for field in &mut cloned.fields {
            field.name = str_compactor.map_lenient(field.name);
            field.type_name = str_compactor.map_lenient(field.type_name);
            field.refinement_src = str_compactor.map_lenient(field.refinement_src);
            field.refinement_binding = str_compactor.map_lenient(field.refinement_binding);
            field.declared_visibility = field
                .declared_visibility
                .and_then(|policy| policy.remap_scope(|scope| str_compactor.map_strict(scope)));
        }
        for variant in &mut cloned.variants {
            variant.name = str_compactor.map_lenient(variant.name);
            for vf in &mut variant.fields {
                vf.name = str_compactor.map_lenient(vf.name);
                vf.type_name = str_compactor.map_lenient(vf.type_name);
                vf.refinement_src = str_compactor.map_lenient(vf.refinement_src);
                vf.refinement_binding = str_compactor.map_lenient(vf.refinement_binding);
                vf.declared_visibility = vf
                    .declared_visibility
                    .and_then(|policy| policy.remap_scope(|scope| str_compactor.map_strict(scope)));
            }
        }
        // A hook, lexical ancestor or pure signature can introduce a type
        // with another hook. A parent-only slot is not proof of reachability.
        // Keep the original image if the new edge was never checked.
        for slot in [&mut cloned.drop_fn, &mut cloned.clone_fn] {
            let Some(id) = *slot else { continue };
            if id == u32::MAX {
                *slot = None;
                continue;
            }
            let target = if (id as usize) < module.functions.len() {
                id
            } else {
                match external_targets.get(&id)? {
                    ExternalTarget::Defined(slot) => *slot,
                    ExternalTarget::Imported | ExternalTarget::Invalid => return None,
                }
            };
            if !reachable_ids.contains(&target) || !old_to_new.contains_key(&target) {
                if trace {
                    eprintln!("[cache_prune] bail: unscanned lifecycle hook {id} on {:?}", td.id);
                }
                return None;
            }
            *slot = Some(remap_slot_opt(id)?);
        }
        for row in &mut cloned.protocols {
            row.remap_strings(|sid| str_compactor.map_strict(sid).ok_or(()))
                .ok()?;
            for slot in &mut row.methods {
                if *slot == u32::MAX {
                    continue;
                }
                *slot = remap_slot_opt(*slot).unwrap_or(u32::MAX);
            }
        }
        let mut kept_blankets: List<crate::types::ProtocolImpl> = List::new();
        for mut row in std::mem::take(&mut cloned.blanket_implementations) {
            if !blanket_row_is_live(&row, &keep_funcs) {
                continue;
            }
            row.remap_strings(|sid| str_compactor.map_strict(sid).ok_or(()))
                .ok()?;
            for slot in &mut row.methods {
                if *slot == u32::MAX {
                    continue;
                }
                *slot = remap_slot_opt(*slot).unwrap_or(u32::MAX);
            }
            kept_blankets.push(row);
        }
        cloned.blanket_implementations = kept_blankets;
        new_types.push(cloned);
    }

    // Remap ctors / dtors.
    let global_ctors = module
        .global_ctors
        .iter()
        .filter_map(|&(fid, prio)| old_to_new.get(&fid.0).map(|&n| (FunctionId(n), prio)))
        .collect();
    let global_dtors = module
        .global_dtors
        .iter()
        .filter_map(|&(fid, prio)| old_to_new.get(&fid.0).map(|&n| (FunctionId(n), prio)))
        .collect();

    // Remap context_names, mount_aliases, external_function_names, FFI, and cfg_keys.
    let mut context_names = module.context_names.clone();
    for sid in &mut context_names {
        *sid = str_compactor.map_lenient(*sid);
    }
    let mount_aliases = module
        .mount_aliases
        .iter()
        .filter_map(|&(alias, fid, target)| {
            old_to_new.get(&fid.0).map(|&n| {
                (
                    str_compactor.map_lenient(alias),
                    FunctionId(n),
                    str_compactor.map_lenient(target),
                )
            })
        })
        .collect();
    let external_function_names = module
        .external_function_names
        .iter()
        .copied()
        .filter(|(fid, _)| referenced_ext_fids.contains(&fid.0))
        .map(|(fid, sid)| Some((fid, str_compactor.map_strict(sid)?)))
        .collect::<Option<Vec<_>>>()?;
    let mut ffi_libraries = module.ffi_libraries.clone();
    for library in &mut ffi_libraries {
        library.name = str_compactor.map_strict(library.name)?;
        library.version = str_compactor.map_opt_strict(library.version)?;
    }
    let mut ffi_layouts = module.ffi_layouts.clone();
    for layout in &mut ffi_layouts {
        layout.name = str_compactor.map_strict(layout.name)?;
    }
    let mut ffi_symbols = module.ffi_symbols.clone();
    for symbol in &mut ffi_symbols {
        symbol.name = str_compactor.map_strict(symbol.name)?;
        symbol.wrapper_fn = symbol
            .wrapper_fn
            .and_then(|fid| old_to_new.get(&fid.0).copied().map(FunctionId));
    }
    let mut cfg_keys = module.cfg_keys.clone();
    for cfg in &mut cfg_keys {
        if let Some(crate::cfg_key::TargetOs::Other(sid)) = &mut cfg.os {
            *sid = str_compactor.map_lenient(*sid);
        }
        if let Some(crate::cfg_key::TargetArch::Other(sid)) = &mut cfg.arch {
            *sid = str_compactor.map_lenient(*sid);
        }
        for f in &mut cfg.features {
            *f = str_compactor.map_lenient(*f);
        }
    }

    let type_field_layouts = module.type_field_layouts.iter()
        .filter(|(name, _)| kept_type_names.contains(&name.as_str()))
        .map(|(name, fields)| (name.clone(), fields.clone()))
        .collect();

    // Remap `SourceMap` entries and file `StringId`s.
    let source_map = module.source_map.as_ref().map(|orig_sm| {
        offset_map.sort_unstable_by_key(|(start, _, _)| *start);
        let mut entries: Vec<SourceMapEntry> = Vec::new();
        for entry in &orig_sm.entries {
            let pos = offset_map.partition_point(|(_, end, _)| *end <= entry.bytecode_offset);
            if let Some((start, end, pairs)) = offset_map.get(pos)
                && entry.bytecode_offset >= *start
                && entry.bytecode_offset < *end
                && !pairs.is_empty()
            {
                let ip = pairs.partition_point(|(old_off, _)| *old_off <= entry.bytecode_offset);
                let mapped = if ip == 0 {
                    pairs[0].1
                } else {
                    pairs[ip - 1].1
                };
                entries.push(SourceMapEntry {
                    bytecode_offset: mapped,
                    ..*entry
                });
            }
        }
        entries.sort_unstable_by_key(|e| e.bytecode_offset);
        let files = orig_sm
            .files
            .iter()
            .map(|&sid| str_compactor.map_lenient(sid))
            .collect();
        SourceMap { files, entries }
    });

    // Preserve dependency order and content hashes. A dependency may be
    // the only reference to its name in the executable string pool.
    let mut dependencies = module.dependencies.clone();
    for dep in &mut dependencies {
        dep.name = str_compactor.map_strict(dep.name)?;
    }

    // Assemble the destination once. The old module remains available for
    // validation and fallback, but no copy of the original bytecode, inactive
    // descriptors, source map or compiler-only proofs is needed. Keep this
    // list exhaustive so new sections require an explicit relocation policy.
    let mut pruned = VbcModule {
        name: module.name.clone(),
        header: module.header.clone(),
        strings: str_compactor.finish(),
        functions: crate::module::FunctionTable::from(new_functions),
        types: crate::module::TypeTable::from(Vec::from(new_types)),
        bytecode: new_bytecode,
        constants: new_constants,
        source_map,
        dependencies,
        ffi_libraries,
        ffi_symbols,
        ffi_layouts,
        source_dir: module.source_dir.clone(),
        shape_metadata: module.shape_metadata.clone(),
        device_hints: module.device_hints.clone(),
        distribution: module.distribution.clone(),
        autodiff_graph: module.autodiff_graph.clone(),
        mlir_hints: module.mlir_hints.clone(),
        global_ctors,
        global_dtors,
        context_names,
        field_id_to_name: module.field_id_to_name.clone(),
        type_field_layouts,
        user_function_start: module.user_function_start,
        cfg_keys,
        mount_aliases,
        external_function_names,
        framework_provenance: module.framework_provenance.clone(),
        // Rejected at admission if non-empty.
        specializations: Default::default(),
        function_variants: Default::default(),
        // Discarded by strip_compile_only_metadata.
        theorems: Default::default(),
        discharge_receipts: Default::default(),
        // Rebuild bindings, dispatch caches and evidence in destination IDs.
        declaration_type_bindings: Default::default(),
        resolved_band_map: Default::default(),
        resolved_protocol_dispatch: Default::default(),
        clone_method_sid: None,
        type_identities: Default::default(),
        typed_facts: remapped_facts,
    };

    // Prune `declaration_type_bindings` to owners referenced by surviving types
    // or surviving functions with `source_signature`.
    if !module.declaration_type_bindings.is_empty() {
        let mut live_owners: Set<Text> = Set::new();
        for td in &pruned.types {
            if let Ok(owners) = crate::module::declaration_type_scope_owners(
                td,
                &pruned.name,
                |id| pruned.strings.get(id),
            ) {
                for owner in owners {
                    live_owners.insert(owner);
                }
            }
            if let Ok(owner) =
                crate::module::declaration_origin(&pruned.name, td.origin_module, |id| {
                    pruned.strings.get(id)
                })
            {
                live_owners.insert(Text::from(owner));
            }
        }
        for f in &pruned.functions {
            if f.source_signature.is_some()
                && let Ok(owner) =
                    crate::module::declaration_origin(&pruned.name, f.origin_module, |id| {
                        pruned.strings.get(id)
                    })
            {
                live_owners.insert(Text::from(owner));
            }
        }
        let mut new_bindings: OrderedMap<Text, OrderedMap<Text, Option<Text>>> = OrderedMap::new();
        for (owner, entries) in &module.declaration_type_bindings {
            if live_owners.contains(owner) {
                new_bindings.insert(owner.clone(), entries.clone());
            }
        }
        pruned.declaration_type_bindings = new_bindings;
    }

    pruned.strip_compile_only_metadata();
    pruned.finalize_header();
    pruned.prepare_decoded_ids();

    // Fail-closed strict validation before admitting the pruned module.
    if let Err(err) = crate::declaration_bindings_codec::validate_module(&pruned) {
        if trace {
            eprintln!("[cache_prune] bail: declaration_bindings failed: {err}");
        }
        return None;
    }
    let mut contexts = ContextIds::default();
    // Input::Existing always checks callable identity in validate_functions,
    // as well as the VBTF seals on the final relocated bodies. Keep this
    // projection immutable from here through publication.
    if let Err(err) = crate::validate::bind_and_validate_projection(&mut pruned, &mut contexts) {
        if trace {
            eprintln!("[cache_prune] bail: bind_and_validate_projection failed: {err}");
        }
        return None;
    }

    // The strict check above rejected invalid rows and unbound call operands.
    // Each surviving symbolic reference must still denote the same declaration.
    for &(reference, _) in &pruned.external_function_names {
        match (
            external_targets.get(&reference.0),
            pruned.resolve_band_id(reference.0),
        ) {
            (Some(ExternalTarget::Defined(old)), Some(new))
                if old_to_new.get(old) == Some(&new.0) => {}
            (Some(ExternalTarget::Imported), None) => {}
            _ => return None,
        }
    }

    let stats = CachePruneStats {
        functions_before: module.functions.len(),
        functions_after: pruned.functions.len(),
        types_before: module.types.len(),
        types_after: pruned.types.len(),
        bytecode_bytes_before: module.bytecode.len(),
        bytecode_bytes_after: pruned.bytecode.len(),
    };
    Some((CheckedProjection(pruned), stats))
}

#[cfg(test)]
#[path = "../tests/unit/cache_prune_queries.rs"]
mod cache_prune_queries;

/// Open call obligation. Selectors borrow the input module, never a relocated table.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum MethodQuery<'a> {
    Named { protocol: Maybe<ProtocolId>, bare: &'a str, argc: u8 },
    Virtual(u32),
}

/// Closed-world, live-type-scoped interpreter reachability walk (T6605).
///
/// Unlike whole-library [`crate::reachability::analyze_with_roots`], a cached
/// executable `VEX1` image runs from known entry roots in a closed module with
/// no precompiled specializations and no dynamic reflection/eval. Any concrete
/// receiver reaching an open generic or dynamic `CallM`/`CallV` site must belong
/// to a type that is live in this closed executable (builtins `< FIRST_USER`,
/// structural contexts, FFI layouts, types named in reachable descriptors or
/// instructions, static string-receiver type names, or types transitively
/// reachable through live `TypeDescriptor` fields/variants/aliases/protocols).
struct ClosedWorldWalk<'a> {
    module: &'a VbcModule,
    external_targets: Map<u32, ExternalTarget>,
    type_by_id: Map<TypeId, usize>,
    type_ids_by_name: Map<Text, Vec<TypeId>>,
    import_names: Map<u32, &'a str>,
    funcs_by_type_and_bare: Map<(TypeId, &'a str), Vec<u32>>,
    always_live_by_bare: Map<&'a str, Vec<u32>>,
    deref_by_type: Map<TypeId, Vec<u32>>,
    ranked_sites: Option<crate::mono::RankedClosureSites>,
    scanned_invocations: Set<TypeRef>,
    scanned_drops: Set<TypeRef>,
    reachable_ids: Set<u32>,
    func_queue: VecDeque<u32>,
    keep_types: Set<TypeId>,
    // Append-only frontiers. The processed prefix has seen every method query.
    type_order: List<TypeId>,
    scanned_types: usize,
    method_queries: Set<MethodQuery<'a>>,
    query_order: List<MethodQuery<'a>>,
    deferred_static_ctors: Map<u16, Vec<u32>>,
    live_static_slots: Set<u16>,
    all_static_slots_live: bool,
    fact_wire_bodies: usize,
}

impl<'a> ClosedWorldWalk<'a> {
    fn new(module: &'a VbcModule, entry_roots: &[u32]) -> Option<Self> {
        // project checked dense IDs, so local calls need no index. Bind
        // symbolic names against the full table before any candidate can
        // disappear. The loader map alone cannot distinguish a missing
        // definition from an ambiguous one, even for unused symbols.
        let external_targets = module.external_declaration_targets();
        if external_targets
            .values()
            .any(|t| *t == ExternalTarget::Invalid)
        {
            return None;
        }
        for (&id, &bound) in &module.resolved_band_map {
            match external_targets.get(&id) {
                Some(ExternalTarget::Defined(slot)) if *slot == bound.0 => {}
                // Dynamic wrappers are reachability hints only.
                Some(ExternalTarget::Imported) => {}
                _ => return None,
            }
        }
        let mut type_by_id: Map<TypeId, usize> = Map::with_capacity(module.types.len());
        let mut type_ids_by_name: Map<Text, Vec<TypeId>> = Map::new();
        for (idx, td) in module.types.iter().enumerate() {
            type_by_id.entry(td.id).or_insert(idx);
            if let Some(name) = module.strings.get(td.name)
                && !name.is_empty()
            {
                type_ids_by_name
                    .entry(Text::from(name))
                    .or_default()
                    .push(td.id);
                if let Ok(owner) =
                    crate::module::declaration_origin(&module.name, td.origin_module, |id| {
                        module.strings.get(id)
                    })
                    && !owner.is_empty()
                {
                    let qual = verum_common::qualified_name::qualify_module_name(owner, name);
                    type_ids_by_name.entry(qual).or_default().push(td.id);
                }
            }
        }
        let import_names: Map<u32, &'a str> = module
            .external_function_names
            .iter()
            .filter(|(fid, _)| matches!(external_targets.get(&fid.0), Some(ExternalTarget::Imported)))
            .filter_map(|(fid, sid)| module.strings.get(*sid).map(|s| (fid.0, s)))
            .collect();

        let mut funcs_by_type_and_bare: Map<(TypeId, &'a str), Vec<u32>> = Map::new();
        let mut always_live_by_bare: Map<&'a str, Vec<u32>> = Map::new();
        let mut deref_by_type: Map<TypeId, Vec<u32>> = Map::new();

        for f in &module.functions {
            let Some(name) = module.strings.get(f.name) else {
                continue;
            };
            let linkage = name.rsplit('.').next().unwrap_or(name);
            let bare = linkage.split("$mono$").next().unwrap_or(linkage);
            let extra_source = f
                .source_signature
                .as_ref()
                .map(|s| s.name.as_str())
                .filter(|&s| s != bare);

            // Classify the callable's receiver ownership once.
            let mut owner_types: Vec<TypeId> = Vec::new();
            let mut always_live = false;
            if let Some(pid) = f.parent_type {
                owner_types.push(pid);
            } else if let Some(recv) = &f.source_receiver {
                if let Some(tid) = nominal_head_type_id(recv) {
                    owner_types.push(tid);
                } else {
                    always_live = true;
                }
            } else if name == bare {
                // Exact dotless free function.
                always_live = true;
            } else {
                let prefix = name.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
                let owner_seg = prefix.rsplit('.').next().unwrap_or(prefix);
                let single_upper_blanket = owner_seg.len() == 1
                    && owner_seg
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_uppercase());
                if single_upper_blanket || is_builtin_owner_name(owner_seg) {
                    always_live = true;
                } else if let Some(tids) = type_ids_by_name
                    .get(&Text::from(prefix))
                    .or_else(|| type_ids_by_name.get(&Text::from(owner_seg)))
                {
                    owner_types.extend_from_slice(tids);
                } else if f
                    .params
                    .first()
                    .and_then(|p| module.strings.get(p.name))
                    == Some("self")
                {
                    // Unowned method taking `self`: retain conservatively.
                    always_live = true;
                }
                // Otherwise dotted module-level free function (e.g.
                // `core.security.transparency_log.new`): reachable via direct
                // calls or exact qualified selectors, never via unrelated bare CallM.
            }

            let is_deref_hook = matches!(bare, "deref" | "deref_mut") && f.params.len() == 1;
            if always_live {
                always_live_by_bare.entry(bare).or_default().push(f.id.0);
                if let Some(src) = extra_source {
                    always_live_by_bare.entry(src).or_default().push(f.id.0);
                }
            } else {
                for &tid in &owner_types {
                    funcs_by_type_and_bare
                        .entry((tid, bare))
                        .or_default()
                        .push(f.id.0);
                    if let Some(src) = extra_source {
                        funcs_by_type_and_bare
                            .entry((tid, src))
                            .or_default()
                            .push(f.id.0);
                    }
                    if is_deref_hook {
                        deref_by_type.entry(tid).or_default().push(f.id.0);
                    }
                }
            }
        }

        let ranked_sites = crate::mono::RankedClosureSites::collect(
            module,
            crate::mono::MonoPhaseConfig::default().max_instantiations,
        )
        .ok()?;

        let mut walk = Self {
            module,
            external_targets,
            type_by_id,
            type_ids_by_name,
            import_names,
            funcs_by_type_and_bare,
            always_live_by_bare,
            deref_by_type,
            ranked_sites,
            scanned_invocations: Set::new(),
            scanned_drops: Set::new(),
            reachable_ids: Set::new(),
            func_queue: VecDeque::new(),
            keep_types: Set::new(),
            type_order: List::new(),
            scanned_types: 0,
            method_queries: Set::new(),
            query_order: List::new(),
            deferred_static_ctors: Map::new(),
            live_static_slots: Set::new(),
            all_static_slots_live: false,
            fact_wire_bodies: 0,
        };

        // Seed initial always-live types (builtins, FFI layouts).
        for tid in initial_type_roots(module) {
            walk.mark_type_live(tid);
        }
        walk.drain_types();

        // Seed executable roots + implicit roots.
        // Pure single-static-slot initializers (e.g. stdlib `__tls_init_*`)
        // are deferred until reachable code touches their static slot; any
        // constructor with observable side effects, multiple slots, or unknown
        // callees is retained unconditionally.
        for &id in entry_roots {
            walk.enqueue_func(id);
        }
        for &(fid, _) in &module.global_ctors {
            if let Some(slot) = walk.classify_pure_static_slot_ctor(fid.0) {
                walk.deferred_static_ctors
                    .entry(slot)
                    .or_default()
                    .push(fid.0);
            } else {
                walk.enqueue_func(fid.0);
            }
        }
        for &(fid, _) in &module.global_dtors {
            walk.enqueue_func(fid.0);
        }
        for c in &module.constants {
            if let Constant::Function(fid) = c {
                walk.enqueue_func(fid.0);
            }
        }
        for fid in module.mount_alias_roots() {
            walk.enqueue_func(fid.0);
        }
        Some(walk)
    }

    fn resolve_fn(&self, id: u32) -> Option<u32> {
        if (id as usize) < self.module.functions.len() {
            return Some(id);
        }
        match self.external_targets.get(&id)? {
            ExternalTarget::Defined(slot) => Some(*slot),
            ExternalTarget::Imported => self
                .module
                .resolve_carried_call(self.import_names.get(&id)?)
                .map(|fid| fid.0),
            ExternalTarget::Invalid => None,
        }
    }

    // Direct calls may already name a synthesized import wrapper. Retain
    // that reachability edge without trusting it as a declaration.
    fn resolve_call(&self, id: u32) -> Option<u32> {
        if (id as usize) < self.module.functions.len() {
            return Some(id);
        }
        self.module
            .resolve_band_id(id)
            .map(|target| target.0)
            .or_else(|| self.resolve_fn(id))
    }

    fn enqueue_func(&mut self, id: u32) {
        if (id as usize) < self.module.functions.len() && self.reachable_ids.insert(id) {
            self.func_queue.push_back(id);
        }
    }

    fn mark_type_live(&mut self, tid: TypeId) {
        if self.keep_types.insert(tid) {
            self.type_order.push(tid);
        }
    }

    fn mark_type_name_live(&mut self, name: &str) {
        if let Some(tids) = self.type_ids_by_name.get(&Text::from(name)) {
            let ids: Vec<TypeId> = tids.clone();
            for tid in ids {
                self.mark_type_live(tid);
            }
        }
    }

    fn mark_static_slot_live(&mut self, slot: u16) {
        if !self.live_static_slots.insert(slot) {
            return;
        }
        if let Some(ctors) = self.deferred_static_ctors.remove(&slot) {
            for fid in ctors {
                self.enqueue_func(fid);
            }
        }
    }

    fn mark_all_static_slots_live(&mut self) {
        if self.all_static_slots_live {
            return;
        }
        self.all_static_slots_live = true;
        let remaining: Vec<Vec<u32>> = self.deferred_static_ctors.values().cloned().collect();
        self.deferred_static_ctors.clear();
        for ctors in remaining {
            for fid in ctors {
                self.enqueue_func(fid);
            }
        }
    }

    /// Classify a `global_ctor` as a strictly pure single-static-slot
    /// initializer returning `Some(slot)`. Fails closed (`None`) on any
    /// observable side effect, I/O, FFI, syscall, panic, dynamic call,
    /// multiple static slots, or impure callee.
    fn classify_pure_static_slot_ctor(&self, fid: u32) -> Option<u16> {
        let mut target_slot: Option<u16> = None;
        let mut visited: Set<u32> = Set::new();
        self.verify_pure_ctor_body(fid, true, &mut target_slot, &mut visited, 0)?;
        target_slot
    }

    fn verify_pure_ctor_body(
        &self,
        fid: u32,
        allow_slot_write: bool,
        target_slot: &mut Option<u16>,
        visited: &mut Set<u32>,
        depth: usize,
    ) -> Option<()> {
        const MAX_HELPER_DEPTH: usize = 4;
        if depth > MAX_HELPER_DEPTH {
            return None;
        }
        if !visited.insert(fid) {
            // Reject recursion inside pure ctor verification.
            return None;
        }
        let desc = self.module.get_function(FunctionId(fid))?;
        if desc.bytecode_length == 0 {
            return None;
        }
        let start = desc.bytecode_offset as usize;
        let end = start.checked_add(desc.bytecode_length as usize)?;
        let bytes = self.module.bytecode.get(start..end)?;
        let instrs = crate::bytecode::decode_instructions(bytes).ok()?;
        let mut slot_ptr_regs: Set<u16> = Set::new();
        let mut type_resource_regs: Set<u16> = Set::new();
        let mut type_resource_cond_regs: Set<u16> = Set::new();

        for instr in &instrs {
            match instr {
                Instruction::TypeResource { dst, .. } => {
                    type_resource_regs.insert(dst.0);
                }
                Instruction::CmpI { dst, a, b, .. } => {
                    if type_resource_regs.contains(&a.0) || type_resource_regs.contains(&b.0) {
                        type_resource_cond_regs.insert(dst.0);
                    }
                }
                Instruction::Assert { cond, .. }
                    if type_resource_cond_regs.contains(&cond.0) => {}
                Instruction::Nop
                | Instruction::Mov { .. }
                | Instruction::LoadI { .. }
                | Instruction::LoadF { .. }
                | Instruction::LoadTrue { .. }
                | Instruction::LoadFalse { .. }
                | Instruction::LoadNil { .. }
                | Instruction::LoadUnit { .. }
                | Instruction::LoadSmallI { .. }
                | Instruction::LoadK { .. }
                | Instruction::LoadT { .. }
                | Instruction::BinaryI { .. }
                | Instruction::BinaryF { .. }
                | Instruction::UnaryI { .. }
                | Instruction::UnaryF { .. }
                | Instruction::CmpF { .. }
                | Instruction::Not { .. }
                | Instruction::CvtIF { .. }
                | Instruction::CvtFI { .. }
                | Instruction::CvtIC { .. }
                | Instruction::CvtCI { .. }
                | Instruction::CvtBI { .. }
                | Instruction::Jmp { .. }
                | Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. }
                | Instruction::New { .. }
                | Instruction::NewG { .. }
                | Instruction::SetF { .. }
                | Instruction::GetF { .. }
                | Instruction::NewList { .. }
                | Instruction::ListPush { .. }
                | Instruction::SetE { .. }
                | Instruction::GetE { .. }
                | Instruction::MakeVariant { .. }
                | Instruction::MakeVariantTyped { .. }
                | Instruction::Pack { .. }
                | Instruction::Unpack { .. }
                | Instruction::NewClosure { .. }
                | Instruction::LocalStorage { .. }
                | Instruction::DropTyped { .. }
                | Instruction::CloneTyped { .. }
                | Instruction::RetainCopy { .. }
                | Instruction::HeapSlot { .. }
                | Instruction::RefLocal { .. }
                | Instruction::Deref { .. }
                | Instruction::DerefMut { .. }
                | Instruction::TryBegin { .. }
                | Instruction::TryEnd
                | Instruction::GetException { .. }
                | Instruction::DiscardException { .. }
                | Instruction::RethrowException
                | Instruction::Ret { .. }
                | Instruction::RetV => {}
                Instruction::ProgramStaticSet { slot, .. } if allow_slot_write => {
                    if let Some(prev) = *target_slot {
                        if prev != *slot {
                            return None;
                        }
                    } else {
                        *target_slot = Some(*slot);
                    }
                }
                Instruction::StaticSlotRef {
                    dst,
                    slot,
                    thread_local: false,
                    ..
                } if allow_slot_write => {
                    if let Some(prev) = *target_slot {
                        if prev != *slot {
                            return None;
                        }
                    } else {
                        *target_slot = Some(*slot);
                    }
                    slot_ptr_regs.insert(dst.0);
                }
                Instruction::MemExtended { sub_op, operands }
                    if allow_slot_write
                        && (*sub_op == MemSubOpcode::StaticMutAddr as u8
                            || *sub_op == MemSubOpcode::StaticMutAddrSized as u8) =>
                {
                    let (dst, slot) = decode_static_mut_slot(operands)?;
                    if let Some(prev) = *target_slot {
                        if prev != slot {
                            return None;
                        }
                    } else {
                        *target_slot = Some(slot);
                    }
                    slot_ptr_regs.insert(dst.0);
                }
                Instruction::MemExtended { sub_op, operands }
                    if allow_slot_write && *sub_op == MemSubOpcode::PtrWrite as u8 =>
                {
                    let ptr_reg = decode_ptr_write_target(operands)?;
                    if !slot_ptr_regs.contains(&ptr_reg.0) {
                        return None;
                    }
                }
                Instruction::Call { func_id, .. } | Instruction::CallG { func_id, .. } => {
                    let callee = self.resolve_call(*func_id)?;
                    // Helpers invoked by a ctor must be strictly pure with zero
                    // static writes of their own.
                    self.verify_pure_ctor_body(callee, false, target_slot, visited, depth + 1)?;
                }
                _ => return None,
            }
        }
        visited.remove(&fid);
        Some(())
    }

    fn drain_types(&mut self) {
        while let Some(&tid) = self.type_order.get(self.scanned_types) {
            // Transitively keep referenced TypeDescriptors.
            if let Some(&pos) = self.type_by_id.get(&tid) {
                let td = &self.module.types[pos];
                let mut discovered: Set<TypeId> = Set::new();
                collect_type_desc_type_ids(td, &mut discovered, |row| row.methods.is_empty());
                for next in discovered {
                    self.mark_type_live(next);
                }
            }

            // Retain 1-param `.deref`/`.deref_mut` hooks on live types so
            // one-hop Deref auto-forwarding never loses its target.
            if let Some(derefs) = self.deref_by_type.get(&tid).cloned() {
                for fid in derefs {
                    self.enqueue_func(fid);
                }
            }

            // Join a new receiver with all distinct requests seen so far. Enqueuing
            // a function never visits its body recursively or adds a new request.
            for i in 0..self.query_order.len() {
                let query = self.query_order[i];
                self.apply_method_query(tid, query);
            }
            self.scanned_types += 1;
        }
    }

    fn matches_callm_arity(&self, fid: u32, bare: &str, ac: u8) -> bool {
        let Some(f) = self.module.get_function(FunctionId(fid)) else {
            return false;
        };
        let pc = f.params.len();
        let ac_usize = ac as usize;
        let exact_free = self.module.strings.get(f.name) == Some(bare);
        pc == ac_usize
            || pc == ac_usize + 1
            || exact_free
            || f.params.iter().any(|p| p.default.is_some())
    }

    fn enqueue_type_bare_candidates(&mut self, tid: TypeId, bare: &str, ac: u8) {
        if let Some(ids) = self.funcs_by_type_and_bare.get(&(tid, bare)).cloned() {
            for fid in ids {
                if self.matches_callm_arity(fid, bare, ac) {
                    self.enqueue_func(fid);
                }
            }
        }
    }

    fn enqueue_always_live_bare_candidates(&mut self, bare: &str, ac: u8) {
        if let Some(ids) = self.always_live_by_bare.get(&bare).cloned() {
            for fid in ids {
                if self.matches_callm_arity(fid, bare, ac) {
                    self.enqueue_func(fid);
                }
            }
        }
    }

    fn enqueue_protocol_method_for_type(
        &mut self,
        tid: TypeId,
        pid: ProtocolId,
        bare: &str,
        ac: u8,
    ) {
        if let Some(&pos) = self.type_by_id.get(&tid) {
            let td = &self.module.types[pos];
            let mut to_enqueue: Vec<u32> = Vec::new();
            for row in td.protocols.iter().chain(&td.blanket_implementations) {
                if row.protocol != pid {
                    continue;
                }
                for &raw in &row.methods {
                    if raw == u32::MAX {
                        continue;
                    }
                    if let Some(resolved) = self.resolve_fn(raw)
                        && let Some(function) = self.module.get_function(FunctionId(resolved))
                        && let Some(fname) = self.module.strings.get(function.name)
                    {
                        let linkage = fname.rsplit('.').next().unwrap_or(fname);
                        let linkage = linkage.split("$mono$").next().unwrap_or(linkage);
                        let src_match = function
                            .source_signature
                            .as_ref()
                            .is_some_and(|s| s.name.as_str() == bare);
                        if (linkage == bare || src_match)
                            && self.matches_callm_arity(resolved, bare, ac)
                        {
                            to_enqueue.push(resolved);
                        }
                    }
                }
            }
            for fid in to_enqueue {
                self.enqueue_func(fid);
            }
        }
        // Also cover inherent methods / protocol defaults attached to `tid`
        // (including `tid == TypeId(pid.0)` for protocol default bodies).
        self.enqueue_type_bare_candidates(tid, bare, ac);
    }

    fn apply_method_query(&mut self, tid: TypeId, query: MethodQuery<'a>) {
        match query {
            MethodQuery::Named { protocol: Some(pid), bare, argc } => {
                self.enqueue_protocol_method_for_type(tid, pid, bare, argc);
            }
            MethodQuery::Named { protocol: None, bare, argc } => {
                self.enqueue_type_bare_candidates(tid, bare, argc);
            }
            MethodQuery::Virtual(slot) => {
                let (proto, method) = crate::instruction::virtual_dispatch_indices(slot);
                if let Some(&pos) = self.type_by_id.get(&tid)
                    && let Some(&raw) = self.module.types[pos].protocols.get(proto)
                        .and_then(|implementation| implementation.methods.get(method))
                    && let Some(resolved) = self.resolve_fn(raw)
                {
                    self.enqueue_func(resolved);
                }
            }
        }
    }

    fn record_method_query(&mut self, query: MethodQuery<'a>) {
        if !self.method_queries.insert(query) {
            return;
        }
        self.query_order.push(query);
        if let MethodQuery::Named { bare, argc, .. } = query {
            self.enqueue_always_live_bare_candidates(bare, argc);
        }
        // Pending receivers will see this query in drain_types. Visiting only
        // the completed prefix here joins each (receiver, query) exactly once.
        for i in 0..self.scanned_types {
            let tid = self.type_order[i];
            self.apply_method_query(tid, query);
        }
    }

    fn record_bare_method(&mut self, bare: &'a str, argc: u8) {
        self.record_method_query(MethodQuery::Named { protocol: None, bare, argc });
    }

    fn record_protocol_method(&mut self, pid: ProtocolId, bare: &'a str, argc: u8) {
        self.mark_type_live(TypeId(pid.0));
        self.record_method_query(MethodQuery::Named { protocol: Some(pid), bare, argc });
    }

    fn retain_formatter_write_str(&mut self) {
        if let Some(id) = self.module.find_function_by_name("Formatter.write_str") {
            self.enqueue_func(id.0);
        }
        let suffix_ids: Vec<u32> = self
            .module
            .functions_with_suffix("Formatter.write_str")
            .filter_map(|(id, f, _)| (f.bytecode_length > 0).then_some(id.0))
            .collect();
        for id in suffix_ids {
            self.enqueue_func(id);
        }
    }

    fn drain_queue(&mut self) -> bool {
        loop {
            self.drain_types();
            let Some(fid) = self.func_queue.pop_front() else {
                break;
            };
            if !self.visit_function(fid) {
                return false;
            }
        }
        self.drain_types();
        true
    }

    fn visit_function(&mut self, fid: u32) -> bool {
        let Some(desc) = self.module.get_function(FunctionId(fid)) else {
            return true;
        };
        if let Some(name) = self.module.strings.get(desc.name)
            && name.contains("script_engine_eval")
        {
            return false;
        }

        // Collect all types referenced in the function descriptor.
        let mut desc_types: Set<TypeId> = Set::new();
        collect_func_desc_type_ids(desc, self.module, &mut desc_types);
        for tid in desc_types {
            self.mark_type_live(tid);
        }

        if desc.bytecode_length == 0 {
            return true;
        }
        let start = desc.bytecode_offset as usize;
        let Some(end) = start.checked_add(desc.bytecode_length as usize) else {
            return false;
        };
        let Some(bytes) = self.module.bytecode.get(start..end) else {
            return false;
        };
        self.fact_wire_bodies += 1;

        let Ok(instrs) = crate::bytecode::decode_instructions(bytes) else {
            return false;
        };

        for (index, instr) in instrs.iter().enumerate() {
            if matches!(instr, Instruction::MetaReflect { .. }) {
                return false;
            }

            // Collect explicit type operands from this instruction.
            let mut instr_types: Set<TypeId> = Set::new();
            collect_instr_type_ids(instr, self.module, &mut instr_types);
            for tid in instr_types {
                self.mark_type_live(tid);
            }

            // Static-call string receivers (`LOAD_K "TypeName"` + `CallM "method"`).
            if let Instruction::LoadK { const_id, .. } = instr
                && let Some(Constant::String(sid)) = self.module.constants.get(*const_id as usize)
                && let Some(s) = self.module.strings.get(*sid)
            {
                self.mark_type_name_live(s);
            }

            // Destruction glue.
            if let Some(ty) = crate::drop_plan::destruction_operand(instr) {
                if self.scanned_drops.insert(ty.clone())
                    && let Ok(plan) = crate::drop_plan::build(self.module, ty)
                {
                    let mut glue_ids: Vec<u32> = Vec::new();
                    plan.visit_glue(|function, args| {
                        if let Some(target) =
                            crate::drop_plan::native_glue(self.module, function, args)
                        {
                            glue_ids.push(target.0);
                        }
                    });
                    for gid in glue_ids {
                        self.enqueue_func(gid);
                    }
                }
                if ty.is_generic() {
                    self.record_bare_method("drop", 0);
                }
            }
            if let Instruction::CloneTyped { type_ref, .. }
            | Instruction::RetainCopy { type_ref, .. } = instr
                && type_ref.is_generic()
            {
                self.record_bare_method("clone", 0);
            }

            match instr {
                Instruction::ProvideContextMethods {
                    ctx_type,
                    receiver,
                    methods,
                    ..
                } => {
                    for (member, target) in methods.iter().enumerate() {
                        let Ok(concrete) = self.module.specialized_context_method(
                            *ctx_type, member, receiver, *target,
                        ) else {
                            return false;
                        };
                        let selected = concrete.unwrap_or(*target);
                        self.enqueue_func(selected.0);
                    }
                }
                Instruction::CallClosureTyped { type_ref, .. } => {
                    if let Some(sites) = &self.ranked_sites
                        && self.scanned_invocations.insert(type_ref.clone())
                    {
                        let mut act_ids: Vec<u32> = Vec::new();
                        for family in sites.formations() {
                            if let Some(id) = family.activation(self.module, type_ref) {
                                act_ids.push(id.0);
                            }
                        }
                        for id in act_ids {
                            self.enqueue_func(id);
                        }
                    }
                }
                Instruction::Call { func_id, .. }
                | Instruction::TailCall { func_id, .. }
                | Instruction::NewClosure { func_id, .. }
                | Instruction::CallG { func_id, .. }
                | Instruction::GenCreate { func_id, .. }
                | Instruction::Spawn { func_id, .. } => {
                    if let Some(id) = self.resolve_call(*func_id) {
                        self.enqueue_func(id);
                    }
                }
                Instruction::New { type_id, .. } | Instruction::NewG { type_id, .. } => {
                    let tid = TypeId(*type_id);
                    self.mark_type_live(tid);
                    if let Some(&tpos) = self.type_by_id.get(&tid)
                        && let Some(drop_fn) = self.module.types[tpos].drop_fn
                        && drop_fn != u32::MAX
                        && let Some(resolved) = self.resolve_fn(drop_fn)
                    {
                        self.enqueue_func(resolved);
                    }
                }
                Instruction::CallV { vtable_slot, .. } => {
                    self.record_method_query(MethodQuery::Virtual(*vtable_slot));
                }
                Instruction::BinaryG { protocol_id, .. } if *protocol_id > 0 => {
                    if let Some(id) = self.resolve_fn(*protocol_id) {
                        self.enqueue_func(id);
                    }
                }
                Instruction::ProgramStaticGet { slot, .. }
                | Instruction::ProgramStaticSet { slot, .. } => {
                    self.mark_static_slot_live(*slot);
                }
                Instruction::StaticSlotRef {
                    slot,
                    thread_local: false,
                    ..
                } => {
                    self.mark_static_slot_live(*slot);
                }
                Instruction::MemExtended { sub_op, operands }
                    if *sub_op == MemSubOpcode::StaticMutAddr as u8
                        || *sub_op == MemSubOpcode::StaticMutAddrSized as u8 =>
                {
                    if let Some((_, slot)) = decode_static_mut_slot(operands) {
                        self.mark_static_slot_live(slot);
                    } else {
                        self.mark_all_static_slots_live();
                    }
                }
                Instruction::CallM {
                    method_id, args, ..
                } => {
                    self.visit_call_m(&instrs, index, StringId(*method_id), args.count);
                }
                Instruction::FfiExtended { sub_op, operands }
                    if *sub_op == SystemSubOpcode::CreateCallback as u8 =>
                {
                    let mut cursor = 0usize;
                    if let Some(&b0) = operands.first() {
                        cursor += if b0 & 0x80 != 0 { 2 } else { 1 };
                    }
                    if operands.len() >= cursor + 4 {
                        let fn_id = u32::from_le_bytes([
                            operands[cursor],
                            operands[cursor + 1],
                            operands[cursor + 2],
                            operands[cursor + 3],
                        ]);
                        if let Some(rid) = self.resolve_fn(fn_id) {
                            self.enqueue_func(rid);
                        }
                    }
                }
                _ => {}
            }
        }
        true
    }

    fn visit_call_m(
        &mut self,
        instrs: &[Instruction],
        index: usize,
        method: StringId,
        argc: u8,
    ) {
        let module: &'a VbcModule = self.module;
        let Some(name) = module.strings.get(method) else {
            return;
        };
        let bare = name.rsplit(['.', ':']).next().unwrap_or(name);

        // Implicit runtime edges triggered by specific method names.
        if bare == "collect" || bare == "from_iter" {
            self.record_bare_method("next", 0);
        }
        if bare == "fmt" || bare == "fmt_debug" {
            self.retain_formatter_write_str();
        }
        if bare == "sort" || bare == "sort_by" {
            self.record_bare_method("cmp", 1);
        }

        // Case 1: Proven closed target set (same exact authority as reachability.rs).
        if let Some(targets) =
            crate::mono::closed_method_bodies_with_defer(self.module, instrs, index, false)
        {
            for id in targets {
                self.enqueue_func(id.0);
            }
            return;
        }

        let prefix = index.checked_sub(1).and_then(|i| instrs.get(i));

        // Case 2: Open SetCallWitness on a unique qualified source declaration
        // (e.g. generic `List.push` calling `core.collections.list.List.grow`
        // with `[Generic(0)]`). Because `module.specializations` is empty, the
        // interpreter executes that exact generic declaration directly with
        // substituted runtime witnesses.
        if matches!(prefix, Some(Instruction::SetCallWitness { .. }))
            && name.contains('.')
            && !name.starts_with("dyn:")
            && let Ok(Some((target_id, _))) = self.module.witnessed_source_declaration(method, argc)
        {
            self.enqueue_func(target_id.0);
            if let Some(short) = two_segment_suffix(name)
                && let Some(short_id) = self.module.find_function_by_name(&short)
            {
                self.enqueue_func(short_id.0);
            }
            return;
        }

        // Case 3: Open BindMethodReceiver / BindProtocolReceiver whose outer
        // receiver type is a concrete non-wrapper nominal type with no Deref
        // forwarding (e.g. `List<T>`, `Map<K, V>`, `Maybe<T>`, `Range<T>`).
        if let Some(
            Instruction::BindMethodReceiver { type_ref }
            | Instruction::BindProtocolReceiver {
                receiver: type_ref, ..
            },
        ) = prefix
            && let Some(head_tid) = nominal_head_type_id(type_ref)
            && !matches!(head_tid, TypeId::HEAP | TypeId::SHARED | TypeId::PTR)
            && !self.deref_by_type.contains_key(&head_tid)
        {
            self.mark_type_live(head_tid);
            if name.contains('.') && !name.starts_with("dyn:") {
                if let Some(id) = self.module.find_function_by_name(name) {
                    self.enqueue_func(id.0);
                }
                if let Some(short) = two_segment_suffix(name)
                    && let Some(id) = self.module.find_function_by_name(&short)
                {
                    self.enqueue_func(id.0);
                }
            }
            self.enqueue_type_bare_candidates(head_tid, bare, argc);
            self.enqueue_always_live_bare_candidates(bare, argc);
            if name.starts_with("dyn:")
                && let Ok(Some(obj)) = self.module.nominal_protocol_receiver(method)
                && let Some(bound) = obj.bounds.first()
            {
                self.enqueue_protocol_method_for_type(head_tid, bound.protocol, bare, argc);
            }
            return;
        }

        // Case 4: Dynamic protocol dispatch (`dyn:Proto.method`), whether
        // preceded by an open generic receiver (`BindMethodReceiver(Generic(0))`)
        // or unwitnessed (`&Proto`). Scoped to `live_types`!
        if name.starts_with("dyn:") {
            if let Ok(Some(obj)) = self.module.nominal_protocol_receiver(method)
                && let Some(bound) = obj.bounds.first()
            {
                self.record_protocol_method(bound.protocol, bare, argc);
                return;
            }
            self.record_bare_method(bare, argc);
            return;
        }

        // Case 5: Qualified non-`dyn:` selector without a witness (e.g.
        // `core.text.text.Text.push` after `RefLocal`). Unless the qualifier is
        // a Deref-forwarding wrapper (`Heap`/`Shared`/type with `.deref`), it
        // dispatches to that qualified owner (or exact/two-segment match).
        if name.contains('.') {
            let mut matched_exact = false;
            if let Some(id) = self.module.find_function_by_name(name) {
                self.enqueue_func(id.0);
                matched_exact = true;
            }
            if let Some(short) = two_segment_suffix(name)
                && let Some(id) = self.module.find_function_by_name(&short)
            {
                self.enqueue_func(id.0);
                matched_exact = true;
            }
            let qualifier = name.rsplit_once('.').map(|(q, _)| q).unwrap_or("");
            let owner_seg = qualifier.rsplit('.').next().unwrap_or(qualifier);
            self.mark_type_name_live(qualifier);
            self.mark_type_name_live(owner_seg);
            let qual_key = Text::from(qualifier);
            let seg_key = Text::from(owner_seg);
            let is_deref_wrapper = matches!(owner_seg, "Heap" | "Shared")
                || self
                    .type_ids_by_name
                    .get(&qual_key)
                    .or_else(|| self.type_ids_by_name.get(&seg_key))
                    .is_some_and(|tids| tids.iter().any(|t| self.deref_by_type.contains_key(t)));
            if matched_exact && !is_deref_wrapper {
                if let Some(tids) = self
                    .type_ids_by_name
                    .get(&qual_key)
                    .or_else(|| self.type_ids_by_name.get(&seg_key))
                    .cloned()
                {
                    for tid in tids {
                        self.enqueue_type_bare_candidates(tid, bare, argc);
                    }
                }
                self.enqueue_always_live_bare_candidates(bare, argc);
                return;
            }
        }

        // Case 6: Unqualified bare CallM or Deref-forwarding wrapper -> scoped
        // conservatively to all live types + always-live blankets/free fns.
        self.record_bare_method(bare, argc);
    }
}

fn decode_static_mut_slot(operands: &[u8]) -> Option<(crate::instruction::Reg, u16)> {
    let mut cur = 0usize;
    let dst = crate::encoding::decode_reg(operands, &mut cur).ok()?;
    let lo = *operands.get(cur)?;
    let hi = *operands.get(cur + 1)?;
    Some((dst, u16::from_le_bytes([lo, hi])))
}

fn decode_ptr_write_target(operands: &[u8]) -> Option<crate::instruction::Reg> {
    let mut cur = 0usize;
    let ptr_reg = crate::encoding::decode_reg(operands, &mut cur).ok()?;
    let _val_reg = crate::encoding::decode_reg(operands, &mut cur).ok()?;
    Some(ptr_reg)
}

fn nominal_head_type_id(mut ty: &TypeRef) -> Option<TypeId> {
    while let TypeRef::Reference { inner, .. } = ty {
        ty = inner;
    }
    match ty {
        TypeRef::Concrete(id) => Some(*id),
        TypeRef::Instantiated { base, .. } => Some(*base),
        _ => None,
    }
}

fn two_segment_suffix(name: &str) -> Option<String> {
    let mut parts = name.rsplit('.');
    let method_seg = parts.next()?;
    let type_seg = parts.next()?;
    let _module_seg = parts.next()?;
    Some(format!("{type_seg}.{method_seg}"))
}

fn is_builtin_owner_name(owner: &str) -> bool {
    TypeId::from_well_known_scalar_name(owner).is_some()
        || matches!(
            owner,
            "Int"
                | "Float"
                | "Bool"
                | "Char"
                | "Byte"
                | "Text"
                | "List"
                | "Map"
                | "Set"
                | "Deque"
                | "Heap"
                | "Shared"
                | "Maybe"
                | "Result"
                | "Range"
                | "Slice"
                | "Unit"
                | "Ptr"
                | "Formatter"
                | "Ordering"
        )
}

fn collect_body_facts<'a>(
    module: &VbcModule,
    functions: impl IntoIterator<Item = &'a u32>,
    keep_types: &mut Set<TypeId>,
    reachable: bool,
) -> Option<usize> {
    let mut scanned = 0;
    for &fid in functions {
        let Some(desc) = module.functions.get(fid as usize) else {
            continue;
        };
        if reachable
            && let Some(name) = module.strings.get(desc.name)
            && name.contains("script_engine_eval")
        {
            return None;
        }
        collect_func_desc_type_ids(desc, module, keep_types);
        if desc.bytecode_length == 0 {
            continue;
        }
        let start = desc.bytecode_offset as usize;
        let end = start.checked_add(desc.bytecode_length as usize)?;
        let bytes = module.bytecode.get(start..end)?;
        scanned += 1;
        let mut cur = 0usize;
        while cur < bytes.len() {
            let instr = decode_instruction(bytes, &mut cur).ok()?;
            // `TypeLayout` and `TypeInspect` carry explicit `TypeRef` operands
            // already retained by `collect_instr_type_ids`; only `MetaReflect`
            // and `script_engine_eval` can reflect dynamically over arbitrary
            // unreferenced declarations.
            if reachable && matches!(instr, Instruction::MetaReflect { .. }) {
                return None;
            }
            collect_instr_type_ids(&instr, module, keep_types);
        }
    }
    Some(scanned)
}

fn initial_type_roots(module: &VbcModule) -> Set<TypeId> {
    let mut keep_types: Set<TypeId> = Set::new();

    // Always retain builtin/reserved descriptors (< FIRST_USER). Structural
    // context catalogues (`structural_context_methods`) are retained on demand
    // whenever reachable code references them via `CtxGet` / `CtxProvide` /
    // `ProvideContextMethods` / `CallContextMethod` or `FunctionDescriptor.contexts`.
    for td in &module.types {
        if td.id.0 < TypeId::FIRST_USER {
            keep_types.insert(td.id);
        }
    }

    // Retain FFI layout types if present.
    for layout in &module.ffi_layouts {
        if let Some(tid) = layout.verum_type {
            keep_types.insert(tid);
        }
    }

    keep_types
}

/// Retain any alias/sum type descriptors in `module.types` referenced by name
/// inside `declaration_type_bindings` for declaring modules of kept pure
/// `source_signature`s so `callable_identity::validate_module` stays satisfied.
fn collect_pure_signature_types(
    module: &VbcModule,
    keep_funcs: &Set<u32>,
    keep_types: &mut Set<TypeId>,
) {
    use verum_ast::source_signature::{PureWriteEvidence, pure_write_evidence};
    let mut pure_owners: Set<Text> = Set::new();
    for &fid in keep_funcs {
        let Some(desc) = module.functions.get(fid as usize) else {
            continue;
        };
        if let Some(sig) = &desc.source_signature
            && sig.is_pure
            && pure_write_evidence(sig) != Some(PureWriteEvidence::Body)
            && let Ok(owner) =
                crate::module::declaration_origin(&module.name, desc.origin_module, |id| {
                    module.strings.get(id)
                })
        {
            pure_owners.insert(Text::from(owner));
        }
    }
    if pure_owners.is_empty() {
        return;
    }
    let mut target_qualified: Set<Text> = Set::new();
    for owner in &pure_owners {
        if let Some(scope) = module.declaration_type_bindings.get(owner) {
            for target in scope.values().flatten() {
                target_qualified.insert(target.clone());
            }
        }
    }
    for td in &module.types {
        // `callable_identity::validate_module` only indexes `source_declaration`
        // records and archived `Alias`/`Sum` storage layouts into `NominalPureOutputs`.
        if td.source_declaration.is_none()
            && !matches!(
                td.kind,
                crate::types::TypeKind::Alias | crate::types::TypeKind::Sum
            )
        {
            continue;
        }
        let Ok(owner) =
            crate::module::declaration_origin(&module.name, td.origin_module, |id| {
                module.strings.get(id)
            })
        else {
            continue;
        };
        if pure_owners.contains(&Text::from(owner)) {
            keep_types.insert(td.id);
            continue;
        }
        if let Some(name) = module.strings.get(td.name) {
            let qual = verum_common::qualified_name::qualify_module_name(owner, name);
            if target_qualified.contains(&qual) {
                keep_types.insert(td.id);
            }
        }
    }
}

fn close_type_descriptors(
    module: &VbcModule,
    keep_types: &mut Set<TypeId>,
    keep_funcs: &Set<u32>,
) {
    let mut by_id: Map<TypeId, usize> = Map::with_capacity(module.types.len());
    for (idx, td) in module.types.iter().enumerate() {
        by_id.entry(td.id).or_insert(idx);
    }
    let mut work: Vec<TypeId> = keep_types.iter().copied().collect();
    while let Some(tid) = work.pop() {
        let Some(&pos) = by_id.get(&tid) else {
            continue;
        };
        let td = &module.types[pos];
        let mut discovered: Set<TypeId> = Set::new();
        collect_type_desc_type_ids(td, &mut discovered, |row| {
            blanket_row_is_live(row, keep_funcs)
        });
        for next in discovered {
            if keep_types.insert(next) {
                work.push(next);
            }
        }
    }
}

fn blanket_row_is_live(row: &crate::types::ProtocolImpl, live_funcs: &Set<u32>) -> bool {
    row.methods.is_empty()
        || row.methods.iter().any(|&slot| {
            slot != u32::MAX
                && (live_funcs.contains(&slot)
                    || crate::stub_ranges::is_stub_id(slot)
                    || crate::stub_ranges::is_xmod_name_reference(slot))
        })
}

fn collect_protocol_impl_type_ids(row: &crate::types::ProtocolImpl, out: &mut Set<TypeId>) {
    out.insert(TypeId(row.protocol.0));
    for (_, assoc) in &row.associated_types {
        collect_type_ref_ids(assoc, out);
    }
    if let Some(app) = &row.application {
        for arg in &app.arguments {
            collect_type_ref_ids(arg, out);
        }
    }
}

fn collect_context_type_id(ctx_type: u32, module: &VbcModule, out: &mut Set<TypeId>) {
    if let Ok(td) = module.structural_context(ctx_type) {
        out.insert(td.id);
        return;
    }
    if let Some(name) = module.strings.get(StringId(ctx_type)) {
        if let Some(Some(tid)) = module.qualified_declaration_id(name) {
            out.insert(tid);
        }
        for td in &module.types {
            if module.strings.get(td.name) == Some(name) {
                out.insert(td.id);
            }
        }
    }
}

fn collect_func_desc_type_ids(
    desc: &FunctionDescriptor,
    module: &VbcModule,
    out: &mut Set<TypeId>,
) {
    if let Some(parent) = desc.parent_type {
        out.insert(parent);
    }
    for &ctx in &desc.contexts {
        if let Some(&sid) = module.context_names.get(ctx.0 as usize) {
            collect_context_type_id(sid.0, module, out);
        }
    }
    for tp in &desc.type_params {
        for b in &tp.bounds {
            out.insert(TypeId(b.0));
        }
        if let Some(def) = &tp.default {
            collect_type_ref_ids(def, out);
        }
    }
    for param in &desc.params {
        collect_type_ref_ids(&param.type_ref, out);
    }
    collect_type_ref_ids(&desc.return_type, out);
    if let Some(sem_params) = &desc.semantic_params {
        for p in sem_params.iter().flatten() {
            collect_type_ref_ids(p, out);
        }
    }
    if let Some(sem_ret) = &desc.semantic_return {
        collect_type_ref_ids(sem_ret, out);
    }
    if let Some(recv) = &desc.source_receiver {
        collect_type_ref_ids(recv, out);
    }
    if let Some(yield_ty) = &desc.yield_type {
        collect_type_ref_ids(yield_ty, out);
    }
    if let Some(plan) = &desc.value_uses {
        for u in &plan.uses {
            if let Some(ty) = &u.declaration_type {
                collect_type_ref_ids(ty, out);
            }
        }
    }
}

fn collect_type_desc_type_ids(
    td: &TypeDescriptor,
    out: &mut Set<TypeId>,
    include_blanket: impl Fn(&crate::types::ProtocolImpl) -> bool,
) {
    for tp in &td.type_params {
        for b in &tp.bounds {
            out.insert(TypeId(b.0));
        }
        if let Some(def) = &tp.default {
            collect_type_ref_ids(def, out);
        }
    }
    for field in &td.fields {
        collect_type_ref_ids(&field.type_ref, out);
        if let Some(decl) = &field.declaration_type {
            collect_type_ref_ids(decl, out);
        }
    }
    for variant in &td.variants {
        if let Some(payload) = &variant.payload {
            collect_type_ref_ids(payload, out);
        }
        for field in &variant.fields {
            collect_type_ref_ids(&field.type_ref, out);
            if let Some(decl) = &field.declaration_type {
                collect_type_ref_ids(decl, out);
            }
        }
    }
    if let Some(alias) = &td.alias_target {
        collect_type_ref_ids(alias, out);
    }
    for row in &td.protocols {
        collect_protocol_impl_type_ids(row, out);
    }
    for row in &td.blanket_implementations {
        if include_blanket(row) {
            collect_protocol_impl_type_ids(row, out);
        }
    }
}

fn collect_type_ref_ids(ty: &TypeRef, out: &mut Set<TypeId>) {
    match ty {
        TypeRef::Concrete(id) => {
            out.insert(*id);
        }
        TypeRef::RecordFieldProjection { owner, .. } => {
            out.insert(*owner);
        }
        TypeRef::Instantiated { base, args } => {
            out.insert(*base);
            for arg in args {
                collect_type_ref_ids(arg, out);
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
            for p in params {
                collect_type_ref_ids(p, out);
            }
            collect_type_ref_ids(return_type, out);
        }
        TypeRef::Reference { inner, .. } | TypeRef::Slice(inner) => {
            collect_type_ref_ids(inner, out);
        }
        TypeRef::Tuple(elems) => {
            for e in elems {
                collect_type_ref_ids(e, out);
            }
        }
        TypeRef::Array { element, .. } => {
            collect_type_ref_ids(element, out);
        }
        TypeRef::AssociatedProjection {
            base,
            qualifier,
            args,
            ..
        } => {
            collect_type_ref_ids(base, out);
            if let Some(app) = qualifier {
                out.insert(TypeId(app.protocol.0));
                for arg in &app.args {
                    collect_type_ref_ids(arg, out);
                }
            }
            for arg in args {
                collect_type_ref_ids(arg, out);
            }
        }
        TypeRef::Dynamic(obj) => {
            for bound in &obj.bounds {
                out.insert(TypeId(bound.protocol.0));
            }
            for binding in &obj.bindings {
                out.insert(TypeId(binding.owner.protocol.0));
            }
            for ty in obj.types() {
                collect_type_ref_ids(ty, out);
            }
        }
        TypeRef::Generic(_) | TypeRef::ConstValue(_) | TypeRef::ConstSequence(_) => {}
    }
}

fn collect_instr_type_ids(instr: &Instruction, module: &VbcModule, out: &mut Set<TypeId>) {
    match instr {
        Instruction::ProvideContextMethods {
            ctx_type, receiver, ..
        } => {
            collect_context_type_id(*ctx_type, module, out);
            collect_type_ref_ids(receiver, out);
        }
        Instruction::CallContextMethod { ctx_type, .. }
        | Instruction::CtxGet { ctx_type, .. }
        | Instruction::CtxProvide { ctx_type, .. } => {
            collect_context_type_id(*ctx_type, module, out);
        }
        Instruction::ScalarBitcast { source, target, .. } => {
            collect_type_ref_ids(source, out);
            collect_type_ref_ids(target, out);
        }
        Instruction::BindProtocolReceiver {
            receiver,
            application,
        } => {
            collect_type_ref_ids(receiver, out);
            collect_type_ref_ids(application, out);
        }
        Instruction::CallClosureTyped { type_ref, .. }
        | Instruction::BindMethodReceiver { type_ref }
        | Instruction::RetainCopy { type_ref, .. }
        | Instruction::BoundedInteger { type_ref, .. }
        | Instruction::Exp10 { type_ref, .. }
        | Instruction::RemQuo { type_ref, .. }
        | Instruction::InitMemory { type_ref, .. }
        | Instruction::CloneTyped { type_ref, .. }
        | Instruction::PtrWriteRecord { type_ref, .. }
        | Instruction::HeapSlot { type_ref, .. }
        | Instruction::DropTyped { type_ref, .. }
        | Instruction::TypeResource { type_ref, .. }
        | Instruction::TargetHasAtomic { type_ref, .. }
        | Instruction::TypeIdentity { type_ref, .. }
        | Instruction::TypeInspect { type_ref, .. }
        | Instruction::LocalStorage { type_ref, .. }
        | Instruction::StaticSlotRef { type_ref, .. }
        | Instruction::TypeLayout { type_ref, .. }
        | Instruction::LoadT { type_ref, .. } => {
            collect_type_ref_ids(type_ref, out);
        }
        Instruction::SetCallWitness { type_args } => {
            for ty in type_args {
                collect_type_ref_ids(ty, out);
            }
        }
        Instruction::CallG { type_args, .. }
        | Instruction::Spawn {
            lexical_types: type_args,
            ..
        } => {
            for ty in type_args {
                collect_type_ref_ids(ty, out);
            }
        }
        Instruction::NewClosure {
            capture_types,
            lexical_types,
            ..
        } => {
            for ty in lexical_types {
                collect_type_ref_ids(ty, out);
            }
            if let Some(types) = capture_types {
                for ty in types.iter().flatten() {
                    collect_type_ref_ids(ty, out);
                }
            }
        }
        Instruction::New { type_id, .. }
        | Instruction::NewG { type_id, .. }
        | Instruction::IsType { type_id, .. }
        | Instruction::MetaReflect { type_id, .. }
        | Instruction::MakeVariantTyped { type_id, .. } => {
            out.insert(TypeId(*type_id));
        }
        Instruction::Spec { expected_type, .. } | Instruction::Guard { expected_type, .. } => {
            out.insert(TypeId(*expected_type));
        }
        Instruction::MakePi { return_type_id, .. } => {
            out.insert(TypeId(*return_type_id));
        }
        Instruction::BinaryG { protocol_id, .. } if *protocol_id > 0 => {
            out.insert(TypeId(ProtocolId(*protocol_id).0));
        }
        Instruction::LoadK { const_id, .. } => {
            if let Some(Constant::Type(tr)) = module.constants.get(*const_id as usize) {
                collect_type_ref_ids(tr, out);
            }
        }
        Instruction::MemExtended { sub_op, operands }
            if *sub_op == MemSubOpcode::PtrRead as u8 =>
        {
            let mut cursor = 0;
            if crate::encoding::decode_reg(operands, &mut cursor).is_ok()
                && crate::encoding::decode_reg(operands, &mut cursor).is_ok()
                && let [width, id @ ..] = &operands[cursor..]
                && !matches!(*width, 1 | 2 | 4 | 8)
                && let Ok(bytes) = <[u8; 4]>::try_from(id)
            {
                out.insert(TypeId(u32::from_le_bytes(bytes)));
            }
        }
        _ => {}
    }
}

fn collect_external_func_refs(instr: &Instruction, out: &mut Set<u32>) {
    let mut check = |id: u32| {
        if crate::stub_ranges::is_stub_id(id) || crate::stub_ranges::is_xmod_name_reference(id) {
            out.insert(id);
        }
    };
    match instr {
        Instruction::Call { func_id, .. }
        | Instruction::TailCall { func_id, .. }
        | Instruction::CallG { func_id, .. }
        | Instruction::NewClosure { func_id, .. }
        | Instruction::GenCreate { func_id, .. }
        | Instruction::Spawn { func_id, .. } => check(*func_id),
        Instruction::ProvideContextMethods { methods, .. } => {
            for m in methods {
                check(m.0);
            }
        }
        Instruction::FfiExtended { sub_op, operands } if *sub_op == 0x50 => {
            let fn_id_offset = if !operands.is_empty() && operands[0] & 0x80 != 0 {
                2
            } else {
                1
            };
            if operands.len() >= fn_id_offset + 4 {
                let id = u32::from_le_bytes([
                    operands[fn_id_offset],
                    operands[fn_id_offset + 1],
                    operands[fn_id_offset + 2],
                    operands[fn_id_offset + 3],
                ]);
                check(id);
            }
        }
        _ => {}
    }
}
