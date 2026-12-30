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
//! - Uses the canonical conservative walk [`crate::reachability::analyze_with_roots`],
//!   extended with lexical-parent chains and reachable types' `drop_fn`/`clone_fn`.
//! - Bails out conservatively (returns `None`, falling back to unpruned
//!   serialization) when dynamic reflection/eval (`script_engine_eval`,
//!   `MetaReflect`), unverified lifecycle hooks, non-consecutive function IDs,
//!   precompiled specialization/variant tables, or missing entry roots appear.
//! - Keeps `TypeId` and `StringId` values unchanged (sparse `TypeId` lookup via
//!   `TypeTable::positions()`), eliminating dead `TypeDescriptor` rows, dead
//!   `FunctionDescriptor` rows, dead bytecode, and dead `declaration_type_bindings`
//!   owners without risking named-operand string drift.
//! - Re-seals `ValueUsePlan::body_hash` and `TypedExecutionFacts` digests against
//!   the re-encoded bytecode, remaps `SourceMap` entries per instruction, and
//!   runs strict fail-closed validation (`validate_for_interpreter`,
//!   `callable_identity::validate_module`, `declaration_bindings_codec::validate_module`)
//!   before returning the compacted module.

use crate::bytecode::{RelocationLayout, decode_instruction, decode_relocatable};
use crate::bytecode_remap::{IdRemap, rewrite_instruction_ids};
use crate::instruction::{Instruction, MemSubOpcode};
use crate::module::{
    Constant, ContextIds, FunctionDescriptor, FunctionId, SourceMap, SourceMapEntry, VbcModule,
};
use crate::types::{ProtocolId, TypeDescriptor, TypeId, TypeRef};
use verum_common::{List, Map, OrderedMap, Set, Text};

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

struct FunctionIdRemap<'a> {
    old_to_new: &'a Map<u32, u32>,
}

impl IdRemap for FunctionIdRemap<'_> {
    fn map_function(&self, src: FunctionId) -> FunctionId {
        self.old_to_new
            .get(&src.0)
            .copied()
            .map(FunctionId)
            .unwrap_or(src)
    }
}

/// Conservatively prune unreachable functions and type descriptors from a linked
/// executable [`VbcModule`] prior to `VEX1` interpreter-cache serialization.
///
/// Returns `None` (fail-closed fallback to unpruned serialization) whenever the
/// module is too small, uses dynamic reflection/eval, cannot be pruned by at
/// least 15%, or fails strict post-compaction validation.
pub fn prune_for_interpreter_cache(module: &VbcModule) -> Option<VbcModule> {
    if std::env::var_os("VERUM_NO_CACHE_PRUNE").is_some() {
        return None;
    }
    prune_for_interpreter_cache_with_stats(module, DEFAULT_MIN_PRUNE_FUNCTIONS).map(|(m, _)| m)
}

/// Same as [`prune_for_interpreter_cache`], exposing a configurable minimum
/// function threshold and returning compaction metrics for tests and telemetry.
pub fn prune_for_interpreter_cache_with_stats(
    module: &VbcModule,
    min_functions: usize,
) -> Option<(VbcModule, CachePruneStats)> {
    if !module.header.is_magic_valid() || !module.header.is_version_compatible() {
        return None;
    }
    if module.functions.len() < min_functions {
        return None;
    }
    // Bail out on precompiled specialization/variant tables that carry separate
    // bytecode offsets into `module.bytecode`.
    if !module.specializations.is_empty() || !module.function_variants.is_empty() {
        return None;
    }
    // Require dense consecutive FunctionIds and zero func_id_base.
    for (idx, f) in module.functions.iter().enumerate() {
        if f.id.0 != idx as u32 || f.func_id_base != 0 {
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
    // Round 1 conservative function reachability walk.
    let mut reach = crate::reachability::analyze_with_roots(module, &entry_roots).ok()?;
    if trace {
        eprintln!(
            "[cache_prune] entry_roots={} round1 reachable={}/{}",
            entry_roots.len(),
            reach.reachable_ids.len(),
            module.functions.len()
        );
    }

    // Scan the original wire once for dynamic access and explicit type roots.
    let mut keep_types = initial_type_roots(module);
    let Some(mut fact_wire_bodies) =
        collect_body_facts(module, &reach.reachable_ids, &mut keep_types, true)
    else {
        if trace {
            eprintln!("[cache_prune] bail: dynamic reflection or eval reachable");
        }
        return None;
    };
    close_type_descriptors(module, &mut keep_types);
    let closed_type_count = keep_types.len();

    // Expand lifecycle roots once. The final type pass below requires every
    // retained hook to have been covered by this execution graph.
    let mut extra_closure_roots = entry_roots;
    let mut extra_added = false;
    for td in &module.types {
        if !keep_types.contains(&td.id) {
            continue;
        }
        for hook in [td.drop_fn, td.clone_fn].into_iter().flatten() {
            if hook != u32::MAX
                && (hook as usize) < module.functions.len()
                && !reach.reachable_ids.contains(&hook)
            {
                extra_closure_roots.push(hook);
                extra_added = true;
            }
        }
    }
    if extra_added {
        let expanded = crate::reachability::analyze_with_roots(module, &extra_closure_roots).ok()?;
        // Reuse the closed seeds only for a monotone extension of the same image.
        if !reach.reachable_ids.is_subset(&expanded.reachable_ids) {
            return None;
        }
        fact_wire_bodies += collect_body_facts(
            module,
            expanded.reachable_ids.difference(&reach.reachable_ids),
            &mut keep_types,
            true,
        )?;
        reach = expanded;
    }

    // Close kept functions over lexical parent chains (`callable_identity` requires
    // every ancestor of a retained callable to survive in the same module).
    let mut keep_funcs: Set<u32> = Set::new();
    let mut work: Vec<u32> = Vec::with_capacity(reach.reachable_ids.len());
    for &fid in &reach.reachable_ids {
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
        keep_funcs.iter().filter(|id| !reach.reachable_ids.contains(*id)),
        &mut keep_types,
        false,
    )?;
    // Retain types named in kept `source_signature`s via `NominalPureOutputs`
    // (pure alias/sum storage lookup during `callable_identity::validate_module`).
    collect_pure_signature_types(module, &keep_funcs, &mut keep_types);
    if keep_types.len() != closed_type_count {
        close_type_descriptors(module, &mut keep_types);
    }
    // Only count the reflection/type scan, excluding reachability, relocation
    // and validation of the new image.
    debug_assert_eq!(
        fact_wire_bodies,
        keep_funcs.iter().filter(|&&id| module.functions[id as usize].bytecode_length != 0).count(),
    );
    if trace {
        eprintln!("[cache_prune] fact_wire_bodies={fact_wire_bodies}");
    }

    // Deterministic ascending order for dense FunctionId reassignment `0..K`.
    let mut kept_fids: Vec<u32> = keep_funcs.iter().copied().collect();
    kept_fids.sort_unstable();
    let mut old_to_new: Map<u32, u32> = Map::with_capacity(kept_fids.len());
    for (new_idx, &old_fid) in kept_fids.iter().enumerate() {
        old_to_new.insert(old_fid, new_idx as u32);
    }
    let remap = FunctionIdRemap {
        old_to_new: &old_to_new,
    };

    // Re-encode kept function bodies, update `ValueUsePlan::body_hash`, and
    // track exact instruction-boundary byte maps for `SourceMap` relocation.
    let mut new_bytecode: Vec<u8> = Vec::with_capacity(module.bytecode.len() / 4);
    let mut new_functions: List<FunctionDescriptor> = List::with_capacity(kept_fids.len());
    let mut referenced_ext_fids: Set<u32> = Set::new();
    let mut layout = RelocationLayout::default();
    let has_source_map = module.source_map.is_some();
    let mut offset_map: Vec<(u32, u32, Vec<(u32, u32)>)> = Vec::new();

    for (new_idx, &old_fid) in kept_fids.iter().enumerate() {
        let mut desc = module.functions[old_fid as usize].clone();
        desc.id = FunctionId(new_idx as u32);
        desc.instructions = None;
        if let Some(identity) = &mut desc.declaration_identity
            && let Some(parent) = identity.lexical_parent
        {
            identity.lexical_parent = Some(FunctionId(*old_to_new.get(&parent.0)?));
        }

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
            for instr in &mut instrs {
                collect_external_func_refs(instr, &mut referenced_ext_fids);
                rewrite_instruction_ids(instr, &remap);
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

            if let Some(plan) = &mut desc.value_uses {
                plan.body_hash = *blake3::hash(new_slice).as_bytes();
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
        new_functions.push(desc);
    }

    // Compact `TypeTable`, keeping sparse `TypeId`s intact and remapping
    // `drop_fn`, `clone_fn`, and protocol method vtable slots.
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
    let mut kept_type_names: Set<String> = Set::new();
    for td in &module.types {
        if !keep_types.contains(&td.id) {
            continue;
        }
        let mut cloned = td.clone();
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
                module.resolve_band_id(id)?.0
            };
            if !reach.reachable_ids.contains(&target) || !old_to_new.contains_key(&target) {
                if trace {
                    eprintln!("[cache_prune] bail: unscanned lifecycle hook {id} on {:?}", td.id);
                }
                return None;
            }
            *slot = Some(remap_slot_opt(id)?);
        }
        for row in cloned
            .protocols
            .iter_mut()
            .chain(&mut cloned.blanket_implementations)
        {
            for slot in &mut row.methods {
                if *slot == u32::MAX {
                    continue;
                }
                *slot = remap_slot_opt(*slot).unwrap_or(u32::MAX);
            }
        }
        if let Some(name) = module.strings.get(cloned.name) {
            kept_type_names.insert(name.to_owned());
        }
        new_types.push(cloned);
    }

    // Assemble pruned module preserving untouched pools (`strings`, FFI, etc.).
    let mut pruned = module.clone();
    pruned.functions = crate::module::FunctionTable::from(new_functions);
    pruned.types = crate::module::TypeTable::from(Vec::from(new_types));
    pruned.bytecode = new_bytecode;
    pruned.resolved_band_map.clear();
    pruned.resolved_protocol_dispatch.clear();

    // Remap constants (FunctionId refs).
    for c in &mut pruned.constants {
        if let Constant::Function(fid) = c {
            *fid = remap.map_function(*fid);
        }
    }

    // Remap ctors / dtors (all are implicit roots).
    pruned.global_ctors = module
        .global_ctors
        .iter()
        .filter_map(|&(fid, prio)| old_to_new.get(&fid.0).map(|&n| (FunctionId(n), prio)))
        .collect();
    pruned.global_dtors = module
        .global_dtors
        .iter()
        .filter_map(|&(fid, prio)| old_to_new.get(&fid.0).map(|&n| (FunctionId(n), prio)))
        .collect();

    // Remap mount_aliases.
    pruned.mount_aliases = module
        .mount_aliases
        .iter()
        .filter_map(|&(alias, fid, target)| {
            old_to_new
                .get(&fid.0)
                .map(|&n| (alias, FunctionId(n), target))
        })
        .collect();

    // Keep only external_function_names actually referenced by surviving code/types.
    pruned.external_function_names = module
        .external_function_names
        .iter()
        .copied()
        .filter(|(fid, _)| referenced_ext_fids.contains(&fid.0))
        .collect();

    // Prune `type_field_layouts` to surviving types.
    if !pruned.type_field_layouts.is_empty() {
        pruned
            .type_field_layouts
            .retain(|name, _| kept_type_names.contains(name));
    }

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

    // Remap `SourceMap` entries to new instruction offsets.
    if let Some(orig_sm) = &module.source_map {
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
        pruned.source_map = Some(SourceMap {
            files: orig_sm.files.clone(),
            entries,
        });
    }

    // Remap surviving `typed_facts` entries and re-stamp bytecode digests.
    if !module.typed_facts.is_empty() {
        let mut remapped_facts = crate::typed_facts::TypedExecutionFacts::new();
        for (&old_fid, &new_fid) in &old_to_new {
            if let Some(orig_fact) = module.typed_facts.get(FunctionId(old_fid)) {
                let mut f = orig_fact.clone();
                f.function_id = FunctionId(new_fid);
                f.bytecode_digest = crate::typed_facts::TypedExecutionFacts::function_bytecode_digest(
                    &pruned,
                    f.function_id,
                )
                .ok()?;
                remapped_facts.insert(f).ok()?;
            }
        }
        pruned.typed_facts = remapped_facts;
    }

    pruned.strip_compile_only_metadata();
    pruned.finalize_header();
    pruned.prepare_decoded_ids();
    pruned.bind_external_bands(|_, _, _| {});

    // Fail-closed strict validation before admitting the pruned module.
    if let Err(err) = crate::declaration_bindings_codec::validate_module(&pruned) {
        if trace {
            eprintln!("[cache_prune] bail: declaration_bindings failed: {err}");
        }
        return None;
    }
    if let Err(err) = crate::callable_identity::validate_module(&pruned) {
        if trace {
            eprintln!("[cache_prune] bail: callable_identity failed: {err}");
        }
        return None;
    }
    let mut contexts = ContextIds::default();
    // This includes the VBTF check on the final, relocated bodies.
    if let Err(err) = crate::validate::validate_for_interpreter(&pruned, &mut contexts) {
        if trace {
            eprintln!("[cache_prune] bail: validate_for_interpreter failed: {err}");
        }
        return None;
    }

    let stats = CachePruneStats {
        functions_before: module.functions.len(),
        functions_after: pruned.functions.len(),
        types_before: module.types.len(),
        types_after: pruned.types.len(),
        bytecode_bytes_before: module.bytecode.len(),
        bytecode_bytes_after: pruned.bytecode.len(),
    };
    Some((pruned, stats))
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
        collect_func_desc_type_ids(desc, keep_types);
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

    // Always retain builtin/reserved descriptors (< FIRST_USER) and structural
    // context operation catalogues (looked up by StringId in CallContextMethod /
    // ProvideContextMethods rather than by TypeId).
    for td in &module.types {
        if td.id.0 < TypeId::FIRST_USER || td.structural_context_methods.is_some() {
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
    let mut pure_owners: Set<Text> = Set::new();
    for &fid in keep_funcs {
        let Some(desc) = module.functions.get(fid as usize) else {
            continue;
        };
        if let Some(sig) = &desc.source_signature
            && sig.is_pure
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

fn close_type_descriptors(module: &VbcModule, keep_types: &mut Set<TypeId>) {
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
        collect_type_desc_type_ids(td, &mut discovered);
        for next in discovered {
            if keep_types.insert(next) {
                work.push(next);
            }
        }
    }
}

fn collect_func_desc_type_ids(desc: &FunctionDescriptor, out: &mut Set<TypeId>) {
    if let Some(parent) = desc.parent_type {
        out.insert(parent);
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

fn collect_type_desc_type_ids(td: &TypeDescriptor, out: &mut Set<TypeId>) {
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
    for row in td.protocols.iter().chain(&td.blanket_implementations) {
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
        Instruction::ProvideContextMethods { receiver, .. } => {
            collect_type_ref_ids(receiver, out);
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
