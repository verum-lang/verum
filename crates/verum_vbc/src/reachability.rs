//! Function-level reachability analysis over a VBC module (T0103).
//!
//! Computes the closure of functions that may execute from a program's roots.
//! Native body lowering and unresolved-call reporting consume the same result.
//!
//! # Conservatism contract
//!
//! The walk over-approximates, never under-approximates:
//!
//!  * Direct calls (`Call` / `TailCall` / `CallG` / `Spawn` /
//!  `GenCreate` / `NewClosure`) follow the function id; band / stub
//!  ids are chased through `external_function_names` the same way
//!  the runtime does (exact name first).
//!  * A concrete call witness and an exact source selector can identify
//!  one already emitted body. A short scalar selector with several
//!  proven implementations retains all of them. Without receiver evidence,
//!  dispatch retains every function matching the bare method name. A
//!  candidate's declared parent identifies its implementation, not whether
//!  a receiver can arrive through a parameter, foreign call, or stored value.
//!  Absence of `New`/`NewG` cannot exclude that candidate. A constructed type
//!  also pulls its implicit drop edge. Each reachable `CallV`
//!  pulls the requested protocol slot on every possible receiver.
//!  * Function references materialised as VALUES (`Constant::Function`
//!  entries, `FfiExtended::CreateCallback` payloads) are roots —
//!  anything that can flow into an indirect call stays.
//!  * Global ctors / dtors and mount aliases are roots.
//!
//! New fn-id-bearing instructions MUST be added to `visit_function`
//! (the codegen serializer keeps the same list in its remap arm —
//! `codegen/mod.rs`, `Instruction::Call | TailCall | …` — keep the
//! two in sync).

mod trace;
use trace::{Site, Trace};
use std::collections::{HashMap, HashSet, VecDeque};

// Defer the initiating site together with its by-name selector.
type PendingMethod = (String, u8, Option<Site>);

use crate::instruction::{Instruction, SystemSubOpcode};
use crate::module::{Constant, VbcModule};
use crate::error::{VbcError, VbcResult};

/// Result of a reachability walk.
#[derive(Debug, Default)]
pub struct Reachability {
    /// Ids of functions reachable from the roots (function-table ids;
    /// band/stub ids are resolved before insertion when possible).
    pub reachable_ids: HashSet<u32>,
    /// Names of reachable functions (interned module strings) — the
    /// report layer keys unresolved-call records by LLVM symbol name,
    /// which for VBC-lowered functions is the VBC function name.
    pub reachable_names: HashSet<String>,
    /// Method names invoked via `CallM` anywhere in reachable code —
    /// used for the conservative by-name candidate closure.
    pub called_method_names: HashSet<String>,
    /// Type ids whose instances are constructed in reachable code
    /// (`New` / `NewG`). A constructed type keeps its drop glue.
    pub reachable_type_ids: HashSet<u32>,
    /// Runtime lexical installations reachable from these roots, in declared member order.
    pub structural_context_targets: verum_common::Map<(u32, u16), verum_common::OrderedSet<u32>>,
}

/// Native specialization and body emission must agree on library and
/// whole-module builds. Every export remains a potential library entry.
pub fn scope_program_bodies(has_entry: bool) -> bool {
    let whole_module = std::env::var("VERUM_NO_REACHABILITY_LOWERING").as_deref() == Ok("1");
    scoped_lowering_enabled(whole_module, has_entry)
}

/// Scope only executables with an unambiguous entry unless explicitly disabled.
pub fn scoped_lowering_enabled(whole_module: bool, has_entry: bool) -> bool {
    has_entry && !whole_module
}

/// Compute the conservative reachable set for `module`.
///
/// Roots: the entry function (named `main`, when present), global
/// ctors/dtors, every `Constant::Function` in the constant pool, and
/// mount-alias targets. Callers with additional roots (e.g. exported
/// functions in library builds) extend via `analyze_with_roots`.
pub fn analyze(module: &VbcModule) -> VbcResult<Reachability> {
    let mut roots: Vec<u32> = Vec::new();
    if let Some(main_id) = module.find_function_by_name("main") {
        roots.push(main_id.0);
    }
    analyze_with_roots(module, &roots)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiscoveryMode {
    Native,
    PostMono,
    PreMonoDeferConcrete,
}

/// Compute the conservative reachable set starting from `extra_roots`
/// plus the implicit roots (ctors, dtors, constant-pool function refs,
/// mount aliases).
pub fn analyze_with_roots(module: &VbcModule, extra_roots: &[u32]) -> VbcResult<Reachability> {
    analyze_body_roots_with_sites(
        module,
        extra_roots,
        std::iter::empty(),
        None,
        DiscoveryMode::PostMono,
        true,
        None,
    )
}

/// Same as [`analyze_with_roots`], reusing pre-collected [`crate::mono::RankedClosureSites`]
/// so callers that already scanned the module do not perform a second full-module scan (T5582).
pub fn analyze_with_roots_and_sites(
    module: &VbcModule,
    extra_roots: &[u32],
    ranked_sites: Option<&crate::mono::RankedClosureSites>,
) -> VbcResult<Reachability> {
    analyze_body_roots_with_sites(
        module,
        extra_roots,
        std::iter::empty(),
        Some(ranked_sites),
        DiscoveryMode::PostMono,
        true,
        None,
    )
}

/// Native emission after specialization. Generic templates may remain as
/// mount roots. Their still-open call witnesses abort before native dispatch.
/// Do not apply this rule to VM analysis or specialization discovery.
pub fn analyze_native_bodies(
    module: &VbcModule,
    extra_roots: &[u32],
    ranked_sites: Option<&crate::mono::RankedClosureSites>,
) -> VbcResult<Reachability> {
    analyze_body_roots_with_sites(
        module,
        extra_roots,
        std::iter::empty(),
        Some(ranked_sites),
        DiscoveryMode::Native,
        true,
        None,
    )
}

/// Native dispatch consumes staged arguments and the receiver together.
/// Match lower_call_method's early refusal only if an open part is guaranteed
/// on every path to the call. The argument witness may be bypassed at a
/// receiver binding even if CallM itself has no independent predecessor.
/// `before` is the body prefix excluding CallM. `is_entry` checks branch
/// or handler targets by function-relative instruction index.
pub fn native_open_method_witness(
    before: &[Instruction],
    mut is_entry: impl FnMut(usize) -> bool,
) -> bool {
    use crate::types::unresolved_method_witness;
    let Some((prefix, earlier)) = before.split_last() else { return false };
    let (receiver, protocol) = match prefix {
        Instruction::SetCallWitness { type_args } => {
            return unresolved_method_witness(None, None, type_args).is_some()
                && !is_entry(before.len());
        }
        Instruction::BindMethodReceiver { type_ref } => (type_ref, None),
        Instruction::BindProtocolReceiver { receiver, application } => (receiver, Some(application)),
        _ => return false,
    };
    let open = unresolved_method_witness(Some(receiver), protocol, &[]).is_some()
        || matches!(earlier.last(), Some(Instruction::SetCallWitness { type_args })
            if unresolved_method_witness(None, None, type_args).is_some()
                && !is_entry(earlier.len()));
    open && !is_entry(before.len())
}

// Use instruction-index displacements, as in LLVM InstructionFlow::build.
fn native_call_entries(body: &[Instruction]) -> verum_common::List<bool> {
    let mut entries = verum_common::List::from(vec![false; body.len()]);
    for (pc, op) in body.iter().enumerate() {
        let mut mark = |offset: i32| {
            if let Some(target) = pc.checked_add_signed(offset as isize)
                && let Some(entry) = entries.get_mut(target)
            {
                *entry = true;
            }
        };
        match op {
            Instruction::Jmp { offset }
            | Instruction::JmpIf { offset, .. }
            | Instruction::JmpNot { offset, .. }
            | Instruction::JmpCmp { offset, .. } => mark(*offset),
            Instruction::TryBegin { handler_offset } => mark(*handler_offset),
            Instruction::Guard { deopt_offset, .. } => mark(*deopt_offset),
            Instruction::CtxProvide { body_offset, .. }
            | Instruction::ProvideContextMethods { body_offset, .. } => mark(*body_offset),
            Instruction::Switch {
                default_offset,
                cases,
                ..
            } => {
                mark(*default_offset);
                for (_, offset) in cases {
                    mark(*offset);
                }
            }
            _ => {}
        }
    }
    entries
}
/// Pre-monomorphization program discovery (T5583 / M3B-1B): defers unspecialized
/// generic bodies behind concrete `CallG`/`NewClosure`/`Spawn` and concrete
/// witnessed `CallM` sites so `MonomorphizationPhase` specializes them and
/// `expand_program` traces the concrete specialized bodies without triggering
/// an unqualified bare-name `CallM` avalanche over generic placeholders.
pub(crate) fn analyze_for_program_discovery(
    module: &VbcModule,
    extra_roots: &[u32],
) -> VbcResult<Reachability> {
    analyze_body_roots_with_sites(
        module,
        extra_roots,
        std::iter::empty(),
        None,
        DiscoveryMode::PreMonoDeferConcrete,
        true,
        None,
    )
}

/// Incremental expansion from newly specialized bodies (T5583 / M3B-1B): seeds
/// only `bodies`, skips re-seeding implicit roots, and ignores bodies already in
/// `already_seen`.
pub(crate) fn analyze_body_roots_incremental<'a>(
    module: &VbcModule,
    bodies: impl IntoIterator<Item = &'a [Instruction]>,
    already_seen: &verum_common::Set<u32>,
) -> VbcResult<Reachability> {
    analyze_body_roots_with_sites(
        module,
        &[],
        bodies,
        None,
        DiscoveryMode::PreMonoDeferConcrete,
        false,
        Some(already_seen),
    )
}

fn analyze_body_roots_with_sites<'a>(
    module: &VbcModule,
    extra_roots: &[u32],
    bodies: impl IntoIterator<Item = &'a [Instruction]>,
    precomputed_sites: Option<Option<&crate::mono::RankedClosureSites>>,
    mode: DiscoveryMode,
    include_implicit_roots: bool,
    already_seen: Option<&verum_common::Set<u32>>,
) -> VbcResult<Reachability> {
    // Pre-index: id → descriptor position, name → ids, bare method
    // name (last dotted segment) → ids.
    let mut by_id: HashMap<u32, usize> = HashMap::with_capacity(module.functions.len());
    let mut by_bare_name: HashMap<&str, Vec<u32>> = HashMap::new();
    for (pos, f) in module.functions.iter().enumerate() {
        by_id.insert(f.id.0, pos);
        if let Some(name) = module.strings.get(f.name) {
            // T1214: a specialisation's bare name is its METHOD's.
            // `Range.collect$mono$2_512i2` splits to
            // `collect$mono$2_512i2`, which matches nothing in
            // `called_method_names` (that set holds `collect`), so no
            // `$mono$` body was ever a by-name candidate. The module
            // carries 441 of them — measured by the trace below — and
            // the walk indexed every one under a key nobody asks for.
            let linkage = name.rsplit('.').next().unwrap_or(name);
            let linkage = linkage.split("$mono$").next().unwrap_or(linkage);
            by_bare_name.entry(linkage).or_default().push(f.id.0);
            // Several implementations may have distinct linkage symbols for
            // the same declared member. CallM carries that source selector;
            // specializations retain the declaration of their generic body.
            if let Some(source) = &f.source_signature
                && source.name.as_str() != linkage
            {
                by_bare_name.entry(source.name.as_str()).or_default().push(f.id.0);
            }
        }
    }
    // Band/stub name table: id → qualified name.
    let external_names: HashMap<u32, &str> = module
        .external_function_names
        .iter()
        .filter_map(|(fid, sid)| module.strings.get(*sid).map(|s| (fid.0, s)))
        .collect();

    // Type table index (types are also positionally indexed by the
    // `New`/`NewG` type-table operand, but the descriptor's own id is
    // the authority the rest of the toolchain keys on).
    let type_by_id: HashMap<u32, &crate::types::TypeDescriptor> =
        module.types.iter().map(|t| (t.id.0, t)).collect();

    let mut out = Reachability::default();
    let mut queue: VecDeque<u32> = VecDeque::new();

    let push = |id: u32, out: &mut Reachability, queue: &mut VecDeque<u32>| {
        if already_seen.is_some_and(|seen| seen.contains(&id)) {
            return false;
        }
        if out.reachable_ids.insert(id) {
            queue.push_back(id);
            true
        } else {
            false
        }
    };

    let mut trace = Trace::requested(mode);
    let mut root = |id, edge| {
        if push(id, &mut out, &mut queue) && let Some(trace) = &mut trace {
            trace.add(id, None, edge);
        }
    };

    for id in extra_roots {
        root(*id, "entry/thread-static");
    }
    if include_implicit_roots {
        for (fid, _prio) in module.global_ctors.iter().chain(module.global_dtors.iter()) {
            root(fid.0, "global ctor/dtor");
        }
        for c in &module.constants {
            if let Constant::Function(fid) = c {
                root(fid.0, "function reference");
            }
        }
        for fid in module.mount_alias_roots() {
            root(fid.0, "mount alias");
        }
    }

    // Resolve a callee id the way the runtime would: direct table hit,
    // else name-chase for band/stub ids via external_function_names.
    let resolve = |id: u32| -> Option<u32> {
        if by_id.contains_key(&id) {
            return Some(id);
        }
        if crate::stub_ranges::is_xmod_name_reference(id) || crate::stub_ranges::is_stub_id(id) {
            if let Some(name) = external_names.get(&id) {
                // Use the same carried declaration as the native call.
                if let Some(fid) = module.resolve_carried_call(name) {
                    return Some(fid.0);
                }
            }
        }
        None
    };

    // Worklist pass 1: direct edges + method-name/arity collection.
    let owned_ranked_sites = match precomputed_sites {
        Some(_) => None,
        None => crate::mono::RankedClosureSites::collect(
            module,
            crate::mono::MonoPhaseConfig::default().max_instantiations,
        )
        .map_err(|err| VbcError::InvalidInstructionEncoding {
            offset: 0,
            reason: err.to_string(),
        })?,
    };
    let ranked_sites: Option<&crate::mono::RankedClosureSites> = match precomputed_sites {
        Some(provided) => provided,
        None => owned_ranked_sites.as_ref(),
    };
    let mut scanned_invocations = verum_common::Set::new();
    let mut scanned_drops = HashSet::new();
    let mut virtual_slots = verum_common::Set::new();
    let mut called_arities: HashSet<(String, u8)> = HashSet::new();
    let mut pending_methods: VecDeque<PendingMethod> = VecDeque::new();
    let mut visit_body = |owner: u32, trace: &mut Option<Trace>, instrs: &[Instruction], function_base: u32, bytecode_offset: usize,
                          out: &mut Reachability, queue: &mut VecDeque<u32>,
                          called_arities: &mut HashSet<(String, u8)>,
                          pending_methods: &mut VecDeque<PendingMethod>| -> VbcResult<()> {
        let mut entries = None;
        for (index, instr) in instrs.iter().enumerate() {
            let tracing = trace.is_some();
            let mut retain = |id, out: &mut Reachability, queue: &mut VecDeque<u32>, edge| {
                if push(id, out, queue) && let Some(trace) = trace.as_mut() {
                    trace.add(id, Some(Site::at(owner, index, instrs)), edge);
                }
            };
            if let Some(ty) = crate::drop_plan::destruction_operand(instr)
                && !scanned_drops.contains(ty)
            {
                scanned_drops.insert(ty.clone());
                if let Ok(plan) = crate::drop_plan::build(module, ty) {
                    plan.visit_glue(|function, args| {
                        if let Some(target) = crate::drop_plan::native_glue(module, function, args) {
                            retain(target.0, out, queue, "drop glue");
                        }
                    });
                }
            }
            match instr {
                Instruction::ProvideContextMethods { ctx_type, receiver, methods, .. } => {
                    for (member, target) in methods.iter().enumerate() {
                        let invalid = |reason: String| VbcError::InvalidInstructionEncoding {
                            offset: bytecode_offset, reason,
                        };
                        let ordinal = u16::try_from(member).map_err(|_| invalid("invalid context method ordinal".into()))?;
                        let concrete = module.specialized_context_method(*ctx_type, member, receiver, *target)
                            .map_err(|error| invalid(error.to_string()))?;
                        // Pre-specialization callers still need the exact generic source body.
                        let selected = concrete.unwrap_or(*target);
                        out.structural_context_targets.entry((*ctx_type, ordinal)).or_default().insert(selected.0);
                        retain(selected.0, out, queue, "context");
                    }
                }
                Instruction::CallClosureTyped { type_ref, .. } => {
                    if let Some(sites) = &ranked_sites
                        && scanned_invocations.insert(type_ref.clone())
                    {
                        for family in sites.formations() {
                            if let Some(id) = family.activation(module, type_ref) {
                                retain(id.0, out, queue, "ranked closure");
                            }
                        }
                    }
                }
                Instruction::Call { func_id, .. }
                | Instruction::TailCall { func_id, .. }
                | Instruction::NewClosure { func_id, .. }
                | Instruction::CallG { func_id, .. }
                | Instruction::GenCreate { func_id, .. }
                | Instruction::Spawn { func_id, .. } => {
                    if mode == DiscoveryMode::PreMonoDeferConcrete
                        && crate::mono::concrete_call(module, instr, function_base).is_some()
                    {
                        continue;
                    }
                    // An imported function can still carry entry-local
                    // operands before specialization rewrites its calls.
                    if let Some(id) = module.resolve_band_id(*func_id) {
                        retain(id.0, out, queue, "direct band");
                    } else if crate::stub_ranges::is_stub_id(*func_id)
                        || crate::stub_ranges::is_xmod_name_reference(*func_id)
                    {
                        if let Some(id) = resolve(*func_id) {
                            retain(id, out, queue, "direct external");
                        }
                    } else if let Some(id) = func_id.checked_add(function_base).and_then(resolve) {
                        retain(id, out, queue, "direct local");
                    }
                }
                Instruction::New { type_id, .. } | Instruction::NewG { type_id, .. } => {
                    // Construction can require destruction. A Clone descriptor
                    // also serves as evidence for a checked retain plan. Both
                    // execution tiers apply that plan directly. Only a call or
                    // function reference requires code for the Clone body.
                    if out.reachable_type_ids.insert(*type_id)
                        && let Some(drop) = type_by_id.get(type_id).and_then(|td| td.drop_fn)
                    {
                        retain(drop, out, queue, "constructed drop");
                    }
                }
                Instruction::CallV { vtable_slot, .. } => {
                    // A receiver may arrive via an argument, a foreign call or
                    // a stored value. Include all providers, even when this
                    // walk never visits an allocation of their declaring type.
                    if virtual_slots.insert(*vtable_slot) {
                        let (protocol, method) =
                            crate::instruction::virtual_dispatch_indices(*vtable_slot);
                        for td in &module.types {
                            if let Some(id) = td.protocols.get(protocol)
                                .and_then(|table| table.methods.get(method))
                                .and_then(|&id| resolve(id))
                            {
                                retain(id, out, queue, "virtual slot");
                            }
                        }
                    }
                }
                Instruction::BinaryG { protocol_id, .. } if *protocol_id > 0 => {
                    if let Some(id) = resolve(*protocol_id) {
                        retain(id, out, queue, "binary protocol");
                    }
                }
                Instruction::CallM { method_id, args, .. } => {
                    let method = crate::types::StringId(*method_id);
                    // Preserve the conservative policy for standalone argument
                    // witnesses on dynamic or bare names. A bound open receiver
                    // is refused before even looking up the method selector.
                    if mode == DiscoveryMode::Native
                        && (matches!(instrs[..index].last(), Some(
                            Instruction::BindMethodReceiver { .. }
                            | Instruction::BindProtocolReceiver { .. }
                        )) || module.strings.get(method).is_some_and(|name| {
                            name.contains('.') && !name.starts_with("dyn:")
                        }))
                        && native_open_method_witness(&instrs[..index], |pc| {
                            entries.get_or_insert_with(|| native_call_entries(instrs))[pc]
                        })
                    {
                        continue;
                    }
                    if let Some(targets) = crate::mono::closed_method_bodies_with_defer(
                        module,
                        instrs,
                        index,
                        mode == DiscoveryMode::PreMonoDeferConcrete,
                    ) {
                        for id in targets {
                            retain(id.0, out, queue, "CallM declared");
                        }
                        continue;
                    }
                    if let Some(name) = module.strings.get(method) {
                        // Dispatch tokens like `dyn:Proto.method` and
                        // qualified spellings both floor to the bare
                        // method segment.
                        let bare = name.rsplit(['.', ':']).next().unwrap_or(name);
                        out.called_method_names.insert(bare.to_string());
                        // `emit_collect_drain` invokes `<Iter>.next(&mut self)`
                        // implicitly when lowering `collect` / `from_iter`.
                        if (bare == "collect" || bare == "from_iter")
                            && called_arities.insert(("next".to_string(), 0))
                        {
                            pending_methods.push_back(("next".to_string(), 0, tracing.then(|| Site::at(owner, index, instrs))));
                        }
                        // T5635 / M3B: When an unwitnessed `dyn:Proto.method` names a
                        // unique, declared `TypeKind::Protocol`, native lowering
                        // (`instruction.rs` `nominal_protocol_receiver` +
                        // `object_method_candidates`) can ONLY dispatch to types that
                        // declare an implementation of `Proto`. Narrow to that proved
                        // protocol candidate set whenever every candidate resolves
                        // cleanly, avoiding bare-name closure over unrelated types.
                        let has_witness_prefix = index
                            .checked_sub(1)
                            .and_then(|i| instrs.get(i))
                            .is_some_and(|prev| {
                                matches!(
                                    prev,
                                    Instruction::BindMethodReceiver { .. }
                                        | Instruction::BindProtocolReceiver { .. }
                                        | Instruction::SetCallWitness { .. }
                                )
                            });
                        let narrowed_dyn_targets = if !has_witness_prefix
                            && name.starts_with("dyn:")
                        {
                            module
                                .nominal_protocol_receiver(method)
                                .ok()
                                .flatten()
                                .and_then(|object| {
                                    if let Some(rows) = module.context_method_candidates(
                                        &object, method, args.count,
                                    ).ok()? {
                                        return Some(rows.into_iter().map(|(id, body)| (id, body, Vec::new())).collect());
                                    }
                                    module
                                        .object_method_candidates(
                                            &object, method, args.count, None, &[],
                                        )
                                        .ok()
                                })
                                .filter(|candidates| !candidates.is_empty())
                                .and_then(|candidates| {
                                    let mut ids = Vec::with_capacity(candidates.len());
                                    for (_owner, body, arguments) in candidates {
                                        let id = module.specialized_function_id(body, &arguments)?;
                                        module.get_function(id)?;
                                        ids.push(id.0);
                                    }
                                    Some(ids)
                                })
                        } else {
                            None
                        };
                        if let Some(ids) = narrowed_dyn_targets {
                            for id in ids {
                                retain(id, out, queue, "CallM protocol");
                            }
                        } else if called_arities.insert((bare.to_string(), args.count)) {
                            pending_methods.push_back((bare.to_string(), args.count, tracing.then(|| Site::at(owner, index, instrs))));
                        }
                    }
                }
                Instruction::FfiExtended { sub_op, operands }
                    if *sub_op == SystemSubOpcode::CreateCallback as u8 =>
                {
                    // Operand layout (see codegen remap arm): dst reg
                    // (1-2 byte varint-reg), fn_id: u32 LE, sig_idx: u32.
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
                        if let Some(rid) = resolve(fn_id) {
                            retain(rid, out, queue, "callback");
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    };

    for body in bodies {
        visit_body(0, &mut trace, body, 0, 0, &mut out, &mut queue, &mut called_arities, &mut pending_methods)?;
    }

    let mut visit = |id: u32, trace: &mut Option<Trace>,
                     out: &mut Reachability,
                     queue: &mut VecDeque<u32>,
                     called_arities: &mut HashSet<(String, u8)>,
                     pending_methods: &mut VecDeque<PendingMethod>| -> VbcResult<()> {
        let Some(&pos) = by_id.get(&id) else { return Ok(()) };
        let f = &module.functions[pos];
        if let Some(name) = module.strings.get(f.name) {
            out.reachable_names.insert(name.to_string());
        }
        let mut decoded;
        let instrs = if let Some(body) = f.instructions.as_deref() {
            body
        } else {
            let end = f.bytecode_offset.checked_add(f.bytecode_length);
            let bytes = end.and_then(|end| module.bytecode.get(f.bytecode_offset as usize..end as usize))
                .ok_or(VbcError::InvalidBytecodeOffset {
                    func: f.id,
                    offset: end.unwrap_or(u32::MAX),
                    size: u32::try_from(module.bytecode.len()).unwrap_or(u32::MAX),
                })?;
            decoded = crate::bytecode::decode_instructions(bytes)?;
            if mode == DiscoveryMode::Native {
                crate::bytecode::checked_jump_offsets_to_instr_indices(&mut decoded)
                    .map_err(|offset| VbcError::InvalidInstructionEncoding {
                        offset,
                        reason: "invalid native branch target".into(),
                    })?;
            }
            decoded.as_slice()
        };
        visit_body(id, trace, instrs, f.func_id_base, f.bytecode_offset as usize, out, queue, called_arities, pending_methods)
    };

    while let Some(id) = queue.pop_front() {
        visit(id, &mut trace, &mut out, &mut queue, &mut called_arities, &mut pending_methods)?;
    }

    // Pass 2: by-name candidate closure for CallM dispatch. Any
    // function whose bare name matches a called method name becomes
    // reachable (its body may introduce new direct edges and new
    // method names — iterate to a fixed point).
    // This analysis records method names, not the receiver value at each
    // callsite. Without an exact receiver proof, every matching declaration
    // remains possible. In particular, absence of local construction does not
    // rule out a record supplied by a caller or external producer.
    // The by-name closure decides which same-name candidates survive,
    // and until now it printed NOTHING. Four links of T1214 were closed
    // only after a trace was added to the stage that held them; the
    // fifth stalled exactly where no trace existed, and two builds went
    // into guessing what this loop does.
    //
    // `VERUM_TRACE_MONO_ALL=1` — the same lever as the three curated
    // name filters in the mono path — reports what the closure was
    // asked and what it answered. Diagnostic only.
    if std::env::var_os("VERUM_TRACE_MONO_ALL").is_some() {
        let mut names: Vec<&str> = out.called_method_names.iter().map(|s| s.as_str()).collect();
        names.sort_unstable();
        eprintln!(
            "[reach-byname] called_method_names={} bare_name_buckets={} roots_reachable={}",
            names.len(),
            by_bare_name.len(),
            out.reachable_ids.len()
        );
        for probe in ["collect", "from_iter", "next"] {
            let called = out.called_method_names.contains(probe);
            let bucket = by_bare_name.get(probe).map(|v| v.len()).unwrap_or(0);
            eprintln!(
                "[reach-byname]   probe={probe:?} in_called={called} candidates={bucket}"
            );
        }
        // DOES THE MODULE THIS WALK SEES CARRY SPECIALISATIONS AT ALL?
        //
        // Two edits aimed at "the specialisation is in the module but
        // never marked reachable" measured inert, and the reasoning
        // behind them assumed the walk sees a merged module. That is an
        // assumption, and it is the one thing this loop can settle for
        // free: count the `$mono$` names it indexed, and show a few.
        // Zero means the walk runs BEFORE the merge and the whole
        // by-name line of enquiry is about the wrong module.
        let mono_names: Vec<&str> = module
            .functions
            .iter()
            .filter_map(|f| module.strings.get(f.name))
            .filter(|n| n.contains("$mono$"))
            .collect();
        eprintln!(
            "[reach-byname] module carries {} `$mono$` function name(s) of {}",
            mono_names.len(),
            module.functions.len()
        );
        for n in mono_names.iter().take(4) {
            eprintln!("[reach-byname]   mono={n:?}");
        }
        // Print each specialized candidate's identity and declared parent.
        // Its parent alone cannot establish the receiver at a CallM site.
        // How many `$mono$` bodies end up reachable AT ALL. The
        // lowering counts what it skips (`skipped_unreachable` in
        // `llvm/vbc_lowering.rs`) but reports it through `tracing::info!`,
        // which does not reach stderr in a normal run — so the one
        // number that would say "was this body lowered" is unavailable.
        // This is the same quantity one stage earlier, and it prints.
        let mono_reachable = mono_names
            .iter()
            .filter_map(|n| {
                module
                    .functions
                    .iter()
                    .find(|f| module.strings.get(f.name) == Some(*n))
                    .map(|f| f.id.0)
            })
            .filter(|id| out.reachable_ids.contains(id))
            .count();
        eprintln!(
            "[reach-byname] `$mono$` bodies reachable BEFORE the by-name closure: {} of {}",
            mono_reachable,
            mono_names.len()
        );
        if let Some(ids) = by_bare_name.get("collect") {
            for id in ids {
                let Some(&pos) = by_id.get(id) else { continue };
                let name = module.strings.get(module.functions[pos].name).unwrap_or("?");
                if !name.contains("$mono$") {
                    continue;
                }
                eprintln!(
                    "[reach-collect] id={} parent_type={:?} name={:?}",
                    id,
                    module.functions[pos].parent_type.map(|t| t.0),
                    name
                );
            }
        }
    }
    // Pass 2: arity-filtered worklist for conservative CallM by-name closure (T5582).
    // Each `(bare, arg_count)` pair is processed once instead of rescanning all
    // buckets on every iteration, and retains every candidate matching Strategy 1/2
    // (`pc == ac || pc == ac + 1`), default-parameter functions, or Strategy 3 exact
    // dotless free functions.
    while let Some((bare, ac, site)) = pending_methods.pop_front() {
        if let Some(ids) = by_bare_name.get(bare.as_str()) {
            let ac_usize = ac as usize;
            for &id in ids {
                if out.reachable_ids.contains(&id)
                    || already_seen.is_some_and(|seen| seen.contains(&id))
                {
                    continue;
                }
                let Some(&pos) = by_id.get(&id) else { continue };
                let f = &module.functions[pos];
                let pc = f.params.len();
                let exact_free = module.strings.get(f.name) == Some(bare.as_str());
                let matches_arity = pc == ac_usize
                    || pc == ac_usize + 1
                    || exact_free
                    || f.params.iter().any(|p| p.default.is_some());
                if matches_arity && push(id, &mut out, &mut queue)
                    && let Some(trace) = trace.as_mut()
                {
                    trace.add(id, site, "CallM by-name");
                }
            }
        }
        while let Some(id) = queue.pop_front() {
            visit(id, &mut trace, &mut out, &mut queue, &mut called_arities, &mut pending_methods)?;
        }
    }

    if let Some(trace) = trace {
        trace.emit(module);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
    use crate::types::StringId;

    fn module_with(funcs: Vec<(&str, Vec<Instruction>)>) -> VbcModule {
        let mut m = VbcModule::new("reach_test".to_string());
        for (name, instrs) in funcs {
            let sid = m.intern_string(name);
            let id = FunctionId(m.functions.len() as u32);
            let mut d = FunctionDescriptor::new(sid);
            d.id = id;
            d.instructions = Some(instrs);
            m.functions.push(d);
        }
        m
    }

    fn call(target: u32) -> Instruction {
        Instruction::Call {
            dst: crate::instruction::Reg(0),
            func_id: target,
            args: crate::instruction::RegRange {
                start: crate::instruction::Reg(0),
                count: 0,
            },
        }
    }

    #[test]
    fn direct_call_chain_reachable_dead_excluded() {
        let m = module_with(vec![
            ("main", vec![call(1)]),
            ("helper", vec![call(2)]),
            ("leaf", vec![]),
            ("dead", vec![call(2)]),
        ]);
        let r = analyze(&m).unwrap();
        assert!(r.reachable_ids.contains(&0));
        assert!(r.reachable_ids.contains(&1));
        assert!(r.reachable_ids.contains(&2));
        assert!(
            !r.reachable_ids.contains(&3),
            "dead fn must not be reachable"
        );
    }

    #[test]
    fn callm_by_name_closure_keeps_all_candidates() {
        let mut m = module_with(vec![
            ("main", vec![]),
            ("TypeA.tick", vec![]),
            ("TypeB.tick", vec![call(3)]),
            ("tick_leaf", vec![]),
            ("dead", vec![]),
        ]);
        let mid = m.intern_string("tick");
        if let Some(instrs) = m.functions[0].instructions.as_mut() {
            instrs.push(Instruction::CallM {
                dst: crate::instruction::Reg(0),
                receiver: crate::instruction::Reg(0),
                method_id: mid.0,
                args: crate::instruction::RegRange {
                    start: crate::instruction::Reg(0),
                    count: 0,
                },
            });
        }
        let r = analyze(&m).unwrap();
        assert!(r.reachable_ids.contains(&1), "candidate A kept");
        assert!(r.reachable_ids.contains(&2), "candidate B kept");
        assert!(
            r.reachable_ids.contains(&3),
            "candidate body edges followed"
        );
        assert!(!r.reachable_ids.contains(&4), "dead stays dead");
    }

    #[test]
    fn record_method_candidates_do_not_require_local_construction() {
        use crate::types::{TypeDescriptor, TypeId, TypeKind};
        // main CallM's "tick"; Gadget.tick is a RECORD-parented method.
        // Either a local New or an externally supplied receiver can reach
        // the method. Construction absence is not a negative receiver proof.
        let build = |construct: bool| {
            let mut m = module_with(vec![("main", vec![]), ("Gadget.tick", vec![])]);
            let tname = m.intern_string("Gadget");
            let mut td = TypeDescriptor::default();
            td.id = TypeId(7);
            td.name = tname;
            td.kind = TypeKind::Record;
            m.types.push(td);
            m.functions[1].parent_type = Some(TypeId(7));
            let mid = m.intern_string("tick");
            let instrs = m.functions[0].instructions.as_mut().unwrap();
            if construct {
                instrs.push(Instruction::New {
                    dst: crate::instruction::Reg(0),
                    type_id: 7,
                    field_count: 0,
                });
            }
            instrs.push(Instruction::CallM {
                dst: crate::instruction::Reg(0),
                receiver: crate::instruction::Reg(0),
                method_id: mid.0,
                args: crate::instruction::RegRange {
                    start: crate::instruction::Reg(0),
                    count: 0,
                },
            });
            m
        };
        let without = analyze(&build(false)).unwrap();
        assert!(
            without.reachable_ids.contains(&1),
            "unknown receiver keeps the record method without local construction"
        );
        let with = analyze(&build(true)).unwrap();
        assert!(
            with.reachable_ids.contains(&1),
            "record method included once New{{Gadget}} is reachable"
        );
    }

    #[test]
    fn reachable_type_pulls_drop_glue() {
        use crate::types::{TypeDescriptor, TypeId, TypeKind};
        let mut m = module_with(vec![
            (
                "main",
                vec![Instruction::New {
                    dst: crate::instruction::Reg(0),
                    type_id: 3,
                    field_count: 0,
                }],
            ),
            ("Gadget.drop", vec![]),
        ]);
        let tname = m.intern_string("Gadget");
        let mut td = TypeDescriptor::default();
        td.id = TypeId(3);
        td.name = tname;
        td.kind = TypeKind::Record;
        td.drop_fn = Some(1);
        m.types.push(td);
        let r = analyze(&m).unwrap();
        assert!(
            r.reachable_ids.contains(&1),
            "drop glue of a constructed type is an implicit edge"
        );
        assert!(r.reachable_type_ids.contains(&3));
    }

    #[test]
    fn constant_function_refs_are_roots() {
        let mut m = module_with(vec![("main", vec![]), ("via_ref", vec![])]);
        m.constants.push(Constant::Function(FunctionId(1)));
        let r = analyze(&m).unwrap();
        assert!(r.reachable_ids.contains(&1));
    }

    #[test]
    fn band_id_resolves_via_ranked_suffix() {
        // Recorded name is the SHORT spelling; the table registers the
        // fully-qualified key — the ranked suffix chase must connect
        // them (the `Mutex.new` class from the T0103 measurement).
        let mut m = module_with(vec![
            ("main", vec![call(crate::module::XMOD_CALL_ID_BAND_BASE)]),
            ("core.sync.mutex.Mutex.new", vec![]),
        ]);
        let sid: StringId = m.intern_string("Mutex.new");
        m.external_function_names
            .push((FunctionId(crate::module::XMOD_CALL_ID_BAND_BASE), sid));
        let r = analyze(&m).unwrap();
        assert!(
            r.reachable_ids.contains(&1),
            "short-spelled band name chases to the qualified body"
        );
    }

    #[test]
    fn band_id_resolves_by_external_name() {
        let mut m = module_with(vec![
            ("main", vec![call(crate::module::XMOD_CALL_ID_BAND_BASE)]),
            ("core.time.Instant.now", vec![]),
        ]);
        let sid: StringId = m.intern_string("core.time.Instant.now");
        m.external_function_names
            .push((FunctionId(crate::module::XMOD_CALL_ID_BAND_BASE), sid));
        let r = analyze(&m).unwrap();
        assert!(
            r.reachable_ids.contains(&1),
            "band id chases to the named body"
        );
    }
}
