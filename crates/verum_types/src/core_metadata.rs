//! Stdlib type metadata definitions
//!
//! This module defines data structures for representing stdlib type information
//! that can be loaded from pre-compiled stdlib.vbc archives.
//!
//! Stdlib type metadata definitions extracted from core .vr files during compilation pipeline.

use serde::{Deserialize, Serialize};
use verum_common::{List, Maybe, OrderedMap, Text};

#[path = "core_metadata_source_extents.rs"]
mod source_extents;

#[path = "core_metadata_array_extents.rs"]
mod array_extents;
pub use array_extents::{parse_archive_array_extent, validate_archive_array_extents, validate_archive_array_spelling};

#[path = "core_metadata_callable.rs"]
mod callable;
pub use callable::validate_archive_callable_spelling;

#[path = "core_metadata_source_signature.rs"]
mod source_signature_wire;

/// Current sidecar schema; bincode archives must be rebuilt when this changes.
// Source callable equations must survive signature publication. Older sidecars
// may have erased them and cannot establish that a missing constraint is empty.
// Schema 11 also separates directional Callable bounds from exact Equality;
// the old Equality(Function) payload cannot establish which was authored.
// Schema 12 carries inferred obligations on results of bound receiver methods.
// A legacy body-free header cannot establish that its obligation set is empty.
// Schema 13 preserves callable-result storage conditions across independent imports.
// Schema 15 retains consuming result obligations at calls with value arguments.
// Schema 16 records results that must outlive a mapper's ordinary argument.
// Schema 17 records the selected borrowed methods of owned function parameters.
// Schema 19 distinguishes checked inherent static inputs from older headers.
// Schema 20 records the selected protocol implementation’s owned input obligations.
// Schema 21 preserves checked field projections of selected implementation calls.
// Schema 24 retains poll obligations for futures produced by an input factory.
// Schema 28 preserves the origin of the result of a selected shared receiver method.
// Schema 33 retains poll obligations for futures moved out of owned nominal inputs.
// Schema 37 records which first-class function inputs bind later domains and the result.
// Schema 38 retains explicit purity contracts of first-class callable types.
// Schema 39 enforces scoped input borrows when replaying protocol declarations.
// Schema 40 checks receiver borrow contracts when replaying declarations.
// Schema 41 enforces result storage requirements inferred for pure callbacks.
// Schema 42 requires checked assignment storage on exported purity contracts.
// Schema 43 carries archive-owned context declaration identities for lexical using-clause validation.
// Schema 44 publishes evaluated integer module constants used by archived array extents.
// Schema 45 distinguishes defined nullary record factories from declaration-only slots.
// Schema 46 carries closed synchronous VBC call graphs through signature replay.
// Schema 47 retains declaration-owned receiver exchanges proved from VBC.
// Schema 48 retains private callback aliases that require synchronous capture cleanup.
// Older descriptors can erase that obligation at an imported installation site.
// Schema 49 records receiver field projections passed to closed static calls.
// Schema 50 deduplicates repeated type/function descriptors and encodes source
// signatures as depth-bounded binary payloads in non-human-readable sidecars (M2C-5 / T5591).
// Schema 51 encodes AssociatedImplementationSource as canonical depth-bounded
// binary payloads and publishes VRMETA2 per-module zstd-sharded sidecars (M4A / T5584).
pub const CORE_METADATA_VERSION: u32 = 51;
#[path = "core_metadata_scalar.rs"]
mod scalar;
#[path = "core_metadata_synchronous.rs"]
mod synchronous;
#[path = "core_metadata_exchange.rs"]
mod exchange;
pub use exchange::{ArchiveExchanges, ReceiverExchange, ReceiverProjection, ProjectionArchive};
pub(crate) use exchange::FieldAccess;
pub use synchronous::{ArchiveSynchrony, SynchronousBody};

/// Framed sidecars reject stale schemas before decoding their AST payloads.
pub const CORE_METADATA_MAGIC: &[u8; 8] = b"VRMETA\0\0";
/// Upper bound for the sidecar payload, shared by compiler and Studio readers.
pub const MAX_CORE_METADATA_BYTES: usize = 512 * 1024 * 1024;

/// Validate the sidecar envelope and return its current-schema binary payload.
pub fn metadata_payload(bytes: &[u8]) -> Result<&[u8], Text> {
    if bytes.len() < 12 || &bytes[..8] != CORE_METADATA_MAGIC {
        return Err("unversioned metadata archive; rebuild the stdlib metadata archive".into());
    }
    let version = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if version != CORE_METADATA_VERSION {
        return Err(format!("unsupported metadata schema {version}; expected {CORE_METADATA_VERSION}; rebuild the stdlib metadata archive").into());
    }
    if bytes.len() - 12 > MAX_CORE_METADATA_BYTES {
        return Err("metadata archive exceeds its byte budget".into());
    }
    Ok(&bytes[12..])
}

/// Encode the current sidecar schema with a header checked before AST decoding.
pub fn encode_metadata(metadata: &CoreMetadata) -> Result<Vec<u8>, verum_common::Text> {
    if metadata.version != CORE_METADATA_VERSION {
        return Err("metadata schema mismatch; rebuild the stdlib metadata archive".into());
    }
    validate_metadata_descriptors(metadata)?;
    let payload = bincode::serialize(metadata).map_err(|error| verum_common::Text::from(error.to_string()))?;
    if payload.len() > MAX_CORE_METADATA_BYTES {
        return Err("metadata archive exceeds its byte budget".into());
    }
    let mut bytes = Vec::with_capacity(12 + payload.len());
    bytes.extend_from_slice(CORE_METADATA_MAGIC);
    bytes.extend_from_slice(&metadata.version.to_le_bytes());
    bytes.extend(payload);
    Ok(bytes)
}

/// Decode only a framed current-schema sidecar. Legacy/corrupt byte layouts are
/// never guessed or reinterpreted as erased nominal/existential signatures.
/// Accepts both `VRMETA2\0` (sharded, materialized on demand) and `VRMETA\0\0` (v1).
pub fn decode_metadata(bytes: &[u8]) -> Result<CoreMetadata, verum_common::Text> {
    if bytes.len() >= 8 && &bytes[..8] == crate::core_metadata_index::CORE_METADATA_V2_MAGIC {
        let index = crate::core_metadata_index::CoreMetadataIndex::open_owned(
            std::sync::Arc::from(bytes),
        )?;
        let materialized = index.materialize_full()?;
        return Ok(std::sync::Arc::try_unwrap(materialized).unwrap_or_else(|arc| (*arc).clone()));
    }
    use bincode::Options;
    let payload = metadata_payload(bytes)?;
    let metadata: CoreMetadata = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .reject_trailing_bytes()
        .with_limit(MAX_CORE_METADATA_BYTES as u64)
        .deserialize(payload)
        .map_err(|error| verum_common::Text::from(format!("invalid metadata archive; rebuild the stdlib metadata archive: {error}")))?;
    if metadata.version != CORE_METADATA_VERSION {
        return Err("metadata header/payload schema mismatch; rebuild the stdlib metadata archive".into());
    }
    validate_metadata_descriptors(&metadata)?;
    Ok(metadata)
}

pub(crate) fn validate_metadata_descriptors(metadata: &CoreMetadata) -> Result<(), Text> {
    // Methods and associated types consume their implementation's binders.
    // Diagnose a missing owner before inspecting any of its members.
    if let Some(implementation) = metadata.implementations.iter()
        .find(|implementation| implementation.source_implementation.is_none())
    {
        return Err(format!(
            "implementation lacks its declaration-owned source telescope for {} on {}; rebuild the metadata archive",
            implementation.protocol, implementation.target_type,
        ).into());
    }
    callable::validate_archive_callables(metadata)?;
    validate_source_callable_owners(metadata)?;
    metadata.validate_synchronous_bodies()?;
    metadata.validate_receiver_exchanges()?;
    validate_archive_array_extents(metadata)?;
    NominalSourceOwners::default().admit(metadata)?;
    for descriptor in metadata.functions.values() {
        validate_function_source(descriptor)?;
    }
    Ok(())
}

/// Descriptor-local checks apply before publication, including on a lazy
/// shard. Lexical ownership across declarations still needs the full graph.
pub(crate) fn validate_function_source(descriptor: &FunctionDescriptor) -> Result<(), Text> {
    let Some(signature) = &descriptor.source_signature else {
        return Ok(());
    };
    if descriptor.is_unsafe && !signature.is_unsafe {
        return Err("unsafe function descriptor has a safe source signature".into());
    }
    if descriptor.parent_type.is_none()
        && verum_ast::source_signature::checked_shared_receiver_origin(signature).is_some()
    {
        return Err("a shared receiver result has no declaring implementation".into());
    }
    if descriptor.parent_type.is_none()
        && verum_ast::source_signature::checked_shared_receiver_mappers(signature).is_some()
    {
        return Err("shared receiver mappers have no declaring implementation".into());
    }
    if descriptor.parent_type.is_some()
        && verum_ast::source_signature::checked_payload_only_inputs(signature).is_some()
    {
        return Err("payload-only inputs belong to free function declarations".into());
    }
    if descriptor.parent_type.is_none()
        && verum_ast::source_signature::checked_forwarded_borrowed_call(signature).is_some()
    {
        return Err("a forwarded borrowed call has no declaring implementation".into());
    }
    verum_ast::source_signature::validate_published_source_signature(signature, descriptor.parent_type.is_some())?;
    if signature.name.name.as_str() != descriptor.name.as_str().rsplit('.').next().unwrap_or("")
        || signature.params.len() != descriptor.params.len()
    {
        return Err("source signature does not belong to its metadata function descriptor".into());
    }
    Ok(())
}

/// A retained method signature needs its lexical implementation header.
/// Build the owner index once; admission never guesses quantifiers from a
/// nominal type's arity or from runtime parameter spellings.
pub fn validate_source_callable_owners(metadata: &CoreMetadata) -> Result<(), Text> {
    let mut pure_outputs = verum_ast::source_signature::NominalPureOutputs::new(&metadata.declaration_type_bindings, true);
    for descriptor in metadata.types.values() {
        if let Some(declaration) = &descriptor.source_declaration {
            pure_outputs.add(nominal_declaring_key(descriptor), declaration);
        } else {
            let mut fields = List::new();
            let mut complete = true;
            let mut add = |spelling: &str| {
                if let Ok(ty) = verum_fast_parser::FastParser::new()
                    .parse_descriptor_type_str(spelling, verum_ast::FileId::new(0)) {
                    fields.push(ty);
                } else { complete = false; }
            };
            match &descriptor.kind {
                TypeDescriptorKind::Alias { target } => add(target.as_str()),
                TypeDescriptorKind::Variant { cases } => {
                    for case in cases {
                        match &case.payload {
                            Some(VariantPayload::Tuple(items)) => { for item in items { add(item); } }
                            Some(VariantPayload::Record(items)) => { for item in items { add(&item.ty); } }
                            None => {}
                        }
                    }
                }
                _ => continue,
            }
            pure_outputs.add_archived_storage(nominal_declaring_key(descriptor), fields,
                descriptor.generic_params.iter().map(|p| p.name.clone()).collect(), complete);
        }
    }
    // Keep references to pending signatures. Implementation declarations are
    // decoded one at a time, including for large multi-module archives.
    let mut pending = std::collections::HashMap::new();
    for descriptor in metadata.functions.values() {
        if let Some(signature) = &descriptor.source_signature {
            let scope = descriptor.origin_module_path.as_ref().unwrap_or(&descriptor.module_path);
            let abstract_requirement = descriptor.parent_type.as_ref().is_some_and(|parent| {
                protocol_declares_signature(metadata, &[parent], signature, false)
                    && !protocol_declares_signature(metadata, &[parent], signature, true)
            });
            verum_ast::source_signature::check_pure_write_evidence(signature, abstract_requirement)?;
            pure_outputs.check(scope, signature, descriptor.parent_type.as_ref().map(Text::as_str), abstract_requirement)?;
        }
        let (Some(signature), Some(parent)) = (descriptor.source_signature.as_deref(), &descriptor.parent_type) else { continue };
        let target = metadata.types.get(parent).ok_or_else(|| Text::from("source method has no declared parent type"))?;
        if matches!(target.kind, TypeDescriptorKind::Protocol { .. })
            && protocol_declares_signature(metadata, &[parent], signature, false)
        {
            continue;
        }
        let origin = descriptor.origin_module_path.as_ref().unwrap_or(&descriptor.module_path);
        pending.entry((nominal_declaring_key(target), origin.clone(), signature.span))
            .or_insert_with(Vec::new).push(signature);
    }
    let mut unmatched_factories = metadata.nullary_record_factories.clone();
    let mut record = |target: &Text, source: &verum_ast::source_implementation::AssociatedImplementationSource| -> Result<(), Text> {
        let origin = Text::from(source.origin_module());
        let declaration = source.declaration_ref()?;
        if verum_ast::source_signature::needs_checked_delegated_results(declaration)
            && verum_ast::source_signature::checked_delegated_results(declaration).is_none() {
            return Err(format!("selected implementation of {target} lacks its checked delegated results; rebuild the archive").into());
        }
        if verum_ast::source_signature::needs_checked_implementation_applications(declaration)
            && verum_ast::source_signature::checked_implementation_applications(declaration).is_none() {
            return Err(format!("{} lacks checked consuming implementation receiver applications; rebuild its declaring source", target).into());
        }
        let inherent = matches!(declaration.kind, verum_ast::decl::ImplKind::Inherent(_));
        for item in &declaration.items {
            if let verum_ast::decl::ImplItemKind::Function(method) = &item.kind {
                verum_ast::source_signature::check_pure_write_evidence(method, false)?;
                pure_outputs.check(&origin, method, Some(target.as_str()), false)?;
                if inherent && method.params.is_empty() && !unmatched_factories.is_empty() {
                    let key = Text::from(format!("{target}.{}", method.name.name));
                    if unmatched_factories.get(&key) == Some(&method.span)
                        && metadata.matches_nullary_record_factory(target, &origin, method)
                    {
                        unmatched_factories.remove(&key);
                    }
                }
            }
            if let verum_ast::decl::ImplItemKind::Function(method) = &item.kind
                && (verum_ast::source_signature::needs_checked_consumed_results(method)
                    || verum_ast::source_signature::needs_checked_parameter_writes(method))
                && if inherent && !method.is_method() { verum_ast::source_signature::checked_static_borrowed_parameter_results(method).is_none() }
                   else { verum_ast::source_signature::checked_implementation_parameter_results(method).is_none() }
            {
                return Err(format!("{} lacks checked static borrowed parameter-result evidence; rebuild its declaring source", method.name.name).into());
            }
            if let verum_ast::decl::ImplItemKind::Function(method) = &item.kind
                && let Some(signatures) = pending.get_mut(&(target.clone(), origin.clone(), method.span))
            {
                signatures.retain(|signature| *signature != method);
            }
        }
        Ok(())
    };
    for (target, sources) in &metadata.inherent_implementations {
        for source in sources { record(target, source)?; }
    }
    let mut protocols = std::collections::HashMap::new();
    for implementation in &metadata.implementations {
        if let Some(source) = &implementation.source_implementation {
            let target = metadata.types.get(&implementation.target_type)
                .map(nominal_declaring_key).unwrap_or_else(|| implementation.target_type.clone());
            record(&target, source)?;
            protocols.entry((target, Text::from(source.origin_module())))
                .or_insert_with(Vec::new).push(&implementation.protocol);
        }
    }
    if let Some(key) = unmatched_factories.keys().next() {
        return Err(format!("nullary record factory {key} lacks its exact inherent declaration").into());
    }
    for ((target, origin, _), signatures) in pending {
        if signatures.is_empty() { continue; }
        let implemented = protocols.get(&(target.clone(), origin));
        for signature in signatures {
            if !implemented.is_some_and(|protocols| protocol_declares_signature(metadata, protocols, signature, true)) {
                return Err(format!("source method {target}.{} lacks its declaration-owned implementation header; rebuild the archive", signature.name.name).into());
            }
        }
    }
    Ok(())
}

/// A materialized default retains the declaration from its applied protocol,
/// possibly through an extends edge. Its name alone cannot identify a default.
fn protocol_declares_signature(
    metadata: &CoreMetadata,
    protocols: &[&Text],
    signature: &verum_ast::FunctionDecl,
    require_default: bool,
) -> bool {
    use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};
    let mut pending = protocols.to_vec();
    let mut visited = std::collections::HashSet::new();
    while let Some(name) = pending.pop() {
        if !visited.insert(name) { continue; }
        let Some(ty) = metadata.types.get(name) else { continue };
        let Some(TypeDeclBody::Protocol(body)) = ty.source_declaration.as_ref().map(|decl| &decl.body) else { continue };
        if (!require_default || body.declared_default_methods.contains(&signature.name.name))
            && body.items.iter().any(|item| matches!(&item.kind,
                ProtocolItemKind::Function { decl, .. } if decl == signature))
        {
            return true;
        }
        if let TypeDescriptorKind::Protocol { super_protocols, .. } = &ty.kind {
            pending.extend(super_protocols.iter());
        }
    }
    false
}

/// Canonical declaration identity shared by wire validation and type loading.
pub(crate) fn nominal_declaring_key(descriptor: &TypeDescriptor) -> Text {
    let owner = descriptor.origin_module_path.as_ref().filter(|owner| !owner.is_empty())
        .unwrap_or(&descriptor.module_path);
    if owner.is_empty() || owner.as_str() == "cog" {
        descriptor.name.clone()
    } else {
        verum_common::qualified_name::qualify_module_name(owner, descriptor.name.as_str())
    }
}

#[derive(Clone, Debug, PartialEq)]
struct NominalSourceReceipt {
    declaration: verum_ast::TypeDecl,
    bindings: Option<OrderedMap<Text, Option<Text>>>,
}

#[derive(Clone, Debug, PartialEq)]
enum NominalOwnerEntry {
    AbiOnly,
    Semantic(NominalSourceReceipt),
    SemanticDigest([u8; 32]),
}

pub(crate) fn compute_nominal_source_digest(
    declaration: &verum_ast::TypeDecl,
    bindings: Option<&OrderedMap<Text, Option<Text>>>,
) -> Result<[u8; 32], Text> {
    let decl_bytes = verum_ast::bounded_bincode::encode_bounded(
        declaration,
        4 * 1024 * 1024,
        128,
        "nominal source declaration",
    )?;
    let bindings_bytes = bincode::serialize(&bindings)
        .map_err(|e| Text::from(format!("encode nominal bindings: {e}")))?;
    let mut hasher = blake3::Hasher::new();
    hasher.update(&(decl_bytes.len() as u64).to_le_bytes());
    hasher.update(&decl_bytes);
    hasher.update(&(bindings_bytes.len() as u64).to_le_bytes());
    hasher.update(&bindings_bytes);
    Ok(*hasher.finalize().as_bytes())
}

/// Accepted declaration authority survives metadata snapshot replacement.
/// A cached type cannot turn a later contradictory declaration into a replay.
#[derive(Clone, Debug, Default)]
pub(crate) struct NominalSourceOwners {
    owners: OrderedMap<Text, NominalOwnerEntry>,
}

impl NominalSourceOwners {
    pub(crate) fn is_empty(&self) -> bool { self.owners.is_empty() }

    /// Validate a sharded index's pre-verified owner digests without decoding
    /// any AST shards (T5584). Preserves full cross-snapshot conflict refusal.
    pub(crate) fn admit_digests(
        &mut self,
        digests: &OrderedMap<Text, Option<[u8; 32]>>,
    ) -> Result<(), Text> {
        let mut incoming: OrderedMap<Text, NominalOwnerEntry> = OrderedMap::new();
        for (key, digest_opt) in digests {
            let entry = match digest_opt {
                Some(d) => NominalOwnerEntry::SemanticDigest(*d),
                None => NominalOwnerEntry::AbiOnly,
            };
            if let Some(previous) = incoming.get(key).or_else(|| self.owners.get(key)) {
                match (previous, &entry) {
                    (NominalOwnerEntry::AbiOnly, NominalOwnerEntry::AbiOnly) => {}
                    (NominalOwnerEntry::SemanticDigest(a), NominalOwnerEntry::SemanticDigest(b))
                        if a == b => {}
                    (NominalOwnerEntry::Semantic(prev), NominalOwnerEntry::SemanticDigest(b)) => {
                        let a = compute_nominal_source_digest(&prev.declaration, prev.bindings.as_ref())?;
                        if a != *b {
                            return Err(format!("conflicting semantic type declarations for {key}").into());
                        }
                    }
                    (NominalOwnerEntry::AbiOnly, _) | (_, NominalOwnerEntry::AbiOnly) => {
                        return Err(format!("semantic and ABI-only declarations disagree for {key}").into());
                    }
                    _ => {
                        return Err(format!("conflicting semantic type declarations for {key}").into());
                    }
                }
            }
            incoming.entry(key.clone()).or_insert(entry);
        }
        for (key, entry) in incoming {
            self.owners.insert(key, entry);
        }
        Ok(())
    }

    /// Validate the whole incoming snapshot before recording any of it.
    /// ABI-only duplicates retain their existing path; a semantic declaration
    /// requires an identical AST and lexical binding environment on every copy.
    pub(crate) fn admit(&mut self, metadata: &CoreMetadata) -> Result<(), Text> {
        let mut incoming: OrderedMap<Text, NominalOwnerEntry> = OrderedMap::new();
        for descriptor in metadata.types.values() {
            let key = nominal_declaring_key(descriptor);
            // Rendered generic bounds do not retain a declaration-owned
            // telescope or its lexical scope. Such a descriptor cannot use
            // the ABI-only path and silently discard its application domain.
            if descriptor.source_declaration.is_none()
                && descriptor.generic_params.iter().any(|parameter|
                    !parameter.bounds.is_empty() || !parameter.type_bounds.is_empty())
            {
                return Err(format!("bounded metadata type {key} lacks its source telescope; rebuild the archive").into());
            }
            let receipt = if let Some(declaration) = &descriptor.source_declaration {
                // Bound programmatically constructed ASTs before equality too.
                verum_ast::source_signature::validate_published_source_type_declaration(declaration)?;
                if declaration.name.name.as_str() != descriptor.name.as_str().rsplit('.').next().unwrap_or("") {
                    return Err("source declaration does not belong to its metadata type descriptor".into());
                }
                // Replay enters the parent of the canonical key, including
                // descriptors whose name already contains a nested owner.
                let (owner, _) = key.rsplit_once('.').ok_or_else(|| Text::from(
                    "metadata source type declaration requires its declaring module"))?;
                NominalOwnerEntry::Semantic(NominalSourceReceipt {
                    declaration: declaration.clone(),
                    bindings: metadata.declaration_type_bindings.get(&Text::from(owner)).cloned(),
                })
            } else {
                NominalOwnerEntry::AbiOnly
            };
            if let Some(previous) = incoming.get(&key).or_else(|| self.owners.get(&key)) {
                match (previous, &receipt) {
                    (NominalOwnerEntry::Semantic(previous), NominalOwnerEntry::Semantic(current))
                        if previous.declaration != current.declaration =>
                    {
                        return Err(format!("conflicting semantic type declarations for {key}").into());
                    }
                    (NominalOwnerEntry::Semantic(previous), NominalOwnerEntry::Semantic(current))
                        if previous.bindings != current.bindings =>
                    {
                        return Err(format!("conflicting semantic type binding scopes for {key}").into());
                    }
                    (NominalOwnerEntry::SemanticDigest(a), NominalOwnerEntry::Semantic(current)) => {
                        let b = compute_nominal_source_digest(&current.declaration, current.bindings.as_ref())?;
                        if *a != b {
                            return Err(format!("conflicting semantic type declarations for {key}").into());
                        }
                    }
                    (NominalOwnerEntry::AbiOnly, NominalOwnerEntry::AbiOnly) => {}
                    (NominalOwnerEntry::AbiOnly, _) | (_, NominalOwnerEntry::AbiOnly) => {
                        return Err(format!("semantic and ABI-only declarations disagree for {key}").into());
                    }
                    _ => {}
                }
            }
            incoming.entry(key).or_insert(receipt);
        }
        for (key, receipt) in incoming { self.owners.insert(key, receipt); }
        Ok(())
    }
}

/// Serde default for `is_public`: a descriptor deserialised from an
/// archive baked before the field existed is treated as PUBLIC.
///
/// The stale-archive default has to be the permissive one.  `false`
/// would hide the whole standard library from every program compiled
/// against an older `.vbca` — a silent, total failure — where `true`
/// only restores the behaviour those archives already had.
fn visible_by_default() -> bool {
    true
}

/// Metadata extracted from stdlib.vbc for type checking
///
/// This struct contains all the type information needed to compile user code
/// without having to parse stdlib source files.
///
/// Uses `OrderedMap` (BTreeMap) instead of `Map` (HashMap) to ensure
/// deterministic iteration order. HashMap iteration order depends on the
/// per-process random hash seed, causing non-deterministic type registration
/// order and intermittent type resolution failures.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CoreMetadata {
    /// Type definitions (List<T>, Map<K,V>, Maybe<T>, etc.)
    ///
    /// Storage is `OrderedMap` (BTreeMap-backed) for O(log n) lookup by name.
    /// Iteration order from this map is alphabetical and MUST NOT be used for
    /// any operation where source declaration order matters — see
    /// `type_declaration_order` for that.
    #[serde(with = "dedup_ordered_map")]
    pub types: OrderedMap<Text, TypeDescriptor>,

    /// Type names in source declaration order (load order across the archive).
    ///
    /// Recorded as types are inserted into `types`. Provides a stable iteration
    /// order that reflects stdlib layer ordering (Core → Text → Collections → …)
    /// and per-module .vr file declaration order.
    ///
    /// Critical for: variant-name registration (Maybe must register `None|Some`
    /// before any sibling cog's variant aliases), inductive-constructor
    /// registration (Result must beat CheckedResult to the `Ok|Err` signature),
    /// and any other first-registered-wins resolution. Without this list, sites
    /// would hardcode stdlib type names (Result/Maybe/Ordering/Bool) to force
    /// priority — a violation of the no-stdlib-knowledge-in-compiler rule.
    pub type_declaration_order: List<Text>,

    /// Protocol definitions (Eq, Ord, Clone, Iterator, etc.)
    pub protocols: OrderedMap<Text, ProtocolDescriptor>,

    /// Function signatures for method resolution
    #[serde(with = "dedup_ordered_map")]
    pub functions: OrderedMap<Text, FunctionDescriptor>,

    /// Protocol implementations (impl Eq for Int, etc.)
    pub implementations: List<ImplementationDescriptor>,

    /// Exact inherent declarations indexed by the target declaration owner.
    #[serde(default)]
    pub inherent_implementations: OrderedMap<Text, List<verum_ast::source_implementation::AssociatedImplementationSource>>,

    /// Exact declaration spans of implemented static record factories with no
    /// operands. A body-free implementation header alone cannot establish this.
    #[serde(default)]
    pub nullary_record_factories: OrderedMap<Text, verum_ast::Span>,

    /// Module-level `static` declarations, keyed by qualified name
    /// (`core.mem.epoch.GLOBAL_EPOCH`) exactly as `functions` is.
    ///
    /// A `static` needed its own channel because it is the one public
    /// declaration form with no proxy here. A `const` survives by being
    /// LOWERED to a zero-argument function — `register_constant_with_value`
    /// in verum_vbc's codegen — and so arrives in `functions`. A `static`
    /// cannot take that route: the constant-function path re-executes the
    /// initialiser on every read, so a write made in one frame is invisible
    /// to the next. Codegen therefore routes it to a TLS slot instead, and
    /// the slot is a codegen-time structure that no wire format carries.
    ///
    /// The consequence, measured 2026-09-03 (T1088), was that NONE of the
    /// stdlib's five `public static` declarations crossed a module
    /// boundary, and the three mount forms disagreed about it:
    ///
    /// ```text
    ///     mount core.mem.epoch.{GLOBAL_EPOCH};   error<E401> cannot find
    ///     mount core.mem.epoch.*;                accepted…
    ///     let e = GLOBAL_EPOCH;                  …then error<E100> unbound
    /// ```
    ///
    /// — the braced form validates each named item against the module
    /// surface and told the truth; the glob form does not validate and
    /// deferred the same truth to the use site.
    ///
    /// `serde(default)` so older sidecars keep deserialising; an empty map
    /// degrades to exactly the previous behaviour.
    #[serde(default)]
    pub statics: OrderedMap<Text, StaticDescriptor>,

    /// Pre-computed monomorphizations (List<Int>, Map<Text, Int>, etc.)
    pub monomorphizations: OrderedMap<Text, MonomorphizedType>,

    /// Version of stdlib.vbc format
    pub version: u32,

    /// Content hash for cache validation
    pub content_hash: [u8; 32],

    /// Context protocol names declared in the stdlib.
    /// These are registered as available contexts during
    /// NormalBuild type-checking so that `using [ComputeDevice]`
    /// etc. resolve without requiring the declaring module to
    /// be loaded first. Populated during stdlib bootstrap
    /// from `context Name { ... }` and `context protocol Name { ... }`
    /// declarations.
    pub context_declarations: List<Text>,

    /// Full `ContextDecl` AST nodes for every public stdlib
    /// context, indexed by context name.  When the runtime
    /// fast-path (`phases_orchestration.rs::phase_type_check`)
    /// finds a non-empty entry here, it skips the legacy fallback
    /// that re-parses every stdlib `.vr` file with the full parser
    /// (~250 ms cold-start regression on hello-world).  The fallback
    /// remains as a defensive last-resort when this map is empty
    /// (older sidecar versions or unusual builds).
    ///
    /// Spans inside the embedded decls are normalised at precompile
    /// time so the bincode-serialised payload is reproducible across
    /// machines — the AST nodes are only consumed by the typechecker
    /// for method-signature registration, never re-rendered with
    /// source spans.
    #[serde(default)]
    pub context_decl_nodes: OrderedMap<Text, verum_ast::decl::ContextDecl>,

    /// The module that DECLARES each context, keyed by context name.
    ///
    /// `context_declarations` and `context_decl_nodes` are both keyed by
    /// the BARE name and carry no trace of where the context came from —
    /// the bootstrap scanner has each file's path in hand and drops it.
    /// Without this map a module's own export surface cannot include its
    /// contexts, because there is nothing to ask: nine contexts declared
    /// in `core/context/standard.vr` and one in `core/context/random.vr`
    /// sit in one flat table, indistinguishable. A user's project then
    /// gets `E605: undefined context: Logger` for a context the same
    /// file resolves fine outside a project (T0974).
    ///
    /// A separate map rather than a qualified key on the existing two:
    /// every current consumer looks those up by bare name, and a
    /// qualified key would return `None` to each of them — silently,
    /// down a fallback path.
    #[serde(default)]
    pub context_declaring_modules: OrderedMap<Text, Text>,

    /// Re-export chains captured at precompile time, indexed by the
    /// **enclosing** module path. Each entry is a list of
    /// `(local_name, true_name, source_module_path)` triples that
    /// describe items the module re-exports via `public mount
    /// .other.{name}` or `public mount .other.{name as alias}` or
    /// `public mount .other.*`.
    ///
    /// `local_name` is the alias if the mount renamed the item
    /// (`LayoutConstraint as Constraint`), else the same as
    /// `true_name`. `true_name` is always the item's OWN declared
    /// name in `source_module_path` — the key that actually resolves
    /// there in `metadata.types` / `metadata.functions` / `metadata.
    /// protocols`. Un-aliased re-exports carry `local_name ==
    /// true_name` (the common case).
    ///
    /// Consumed by `infer::modules::resolve_function_via_metadata_reexports`
    /// to traverse re-export chains during type resolution when the
    /// AST-based walker can't see them (archive-driven stdlib loads
    /// only carry a synthetic empty AST — the type info lives in
    /// `functions` and the re-export chains live HERE), and by
    /// `import_type_export`'s archive-loaded fallback (T0244) to build
    /// a proper alias redirect (`Type::Named{true_name}`) for a
    /// renamed type re-export instead of a meaningless self-referential
    /// placeholder under the alias name.
    ///
    /// Layout example for `core/base/mod.vr`'s
    /// `public mount .memory.{replace};`:
    ///   `"core.base" → [("replace", "replace", "core.base.memory")]`
    ///
    /// Layout example for `core/term/layout/mod.vr`'s
    /// `public mount .constraint.{LayoutConstraint as Constraint};`:
    ///   `"core.term.layout" → [("Constraint", "LayoutConstraint", "core.term.layout.constraint")]`
    ///
    /// `serde(default)` so older sidecars without this field continue
    /// to deserialise; the typechecker's re-export resolver degrades
    /// to a no-op when the map is empty. The triple arity is a wire
    /// format change from the prior `(local_name, source_module_path)`
    /// pair — bump `PRECOMPILE_SCHEMA_VERSION` alongside any change
    /// here so stale cached archives rebake instead of failing to
    /// deserialise this field.
    #[serde(default)]
    pub module_reexports: OrderedMap<Text, List<(Text, Text, Text)>>,

    /// Lexical type bindings of declaration owners, including private mounts.
    /// A blocked binding is retained as `None`; absence is not permission to
    /// substitute an unrelated global type with the same leaf name.
    pub declaration_type_bindings: OrderedMap<Text, OrderedMap<Text, Option<Text>>>,

    /// Blanket protocol implementations declared in `core/`
    /// (`implement<T: Base> Derived for T`), as
    /// `(base_protocol, derived_protocol, declaring_file)`.
    ///
    /// The file path is load-bearing, not documentation: a blanket's
    /// BODY METHODS are what actually get monomorphised onto each
    /// implementor — `partial_cmp` exists SOLELY in the body of
    /// `implement<T: Ord> PartialOrd for T` — and an AST cannot be
    /// carried through this sidecar.  The user side re-reads the named
    /// file out of the EMBEDDED stdlib source and reparses the block,
    /// so the pair here is a pointer, not the payload.
    ///
    /// T1071: the bake harvests these into a `Vec<BlanketImpl>` that
    /// lives only for the bootstrap — `import_blanket_impls` has one
    /// caller in the whole workspace, in `stdlib_bootstrap.rs`.  A user
    /// compile therefore started with an EMPTY blanket registry, so a
    /// user type implementing `Ord` never received
    /// `implement<T: Ord> PartialOrd for T`, and `MyKey.partial_cmp`
    /// panicked at run time while `Int.partial_cmp` worked.  All EIGHT
    /// blankets `core/` declares were affected, not one.
    ///
    /// `serde(default)` so an older sidecar without this field still
    /// loads — it then behaves exactly as before the fix.
    #[serde(default)]
    pub blanket_impls: List<(Text, Text, Text)>,

    /// Canonical qualified keys (`owner.Name`) of `context Name { ... }`
    /// declarations carried by the archive (backed by VBC
    /// `structural_context_methods`). Used together with `source_declaration`
    /// (`ProtocolBody.is_context`) and `declaration_type_bindings` to resolve
    /// lexical `using [...]` contexts during archive validation and metadata
    /// method loading without leaking private or unmounted contexts.
    #[serde(default)]
    pub declared_context_owners: verum_common::OrderedSet<Text>,

    /// Lexical context bindings (`owner -> (written_name -> Some(canonical_owner) | None)`)
    /// resolved from VBC callable/protocol `ContextRef`s in each module's own
    /// lexical scope. Keeps standalone `context` bindings separate from
    /// `declaration_type_bindings` (which is restricted to the type namespace).
    #[serde(default)]
    pub declaration_context_bindings: OrderedMap<Text, OrderedMap<Text, Option<Text>>>,

    /// Evaluated integer module constants (`owner.NAME -> value`), checked by
    /// the bake in their declaring module. Archived declarations that spell an
    /// array extent with a module constant (`[Byte; READ_BUF_SIZE]`) re-elaborate
    /// it from this table, since the constant's source is not shipped.
    #[serde(default)]
    pub count_constants: OrderedMap<Text, i64>,
    /// Closed destructive reads derived from the actual archive bodies.
    pub receiver_exchanges: OrderedMap<(Text, u32, u32, u32), ReceiverExchange>,
    /// Exact receiver fields lent to helpers, derived from selected VBC.
    pub receiver_projections: OrderedMap<(Text, u32, u32, u32), ReceiverProjection>,
    /// Member identity for each validated module in the archive, in index order.
    pub receiver_projection_members: List<(Text, u64)>,
    /// In-process evidence only. A decoded declaration never selects its own executable.
    #[serde(skip)]
    pub runtime_archive: Maybe<ProjectionArchive>,
    /// Declaration owner and source span to exact, checked archive definition.
    pub synchronous_bodies: OrderedMap<(Text, u32, u32, u32), SynchronousBody>,
}

/// Compact wire deduplication for `OrderedMap<Text, V>` in binary sidecars
/// (Schema v50 / M2C-5, T5591). Human-readable formats (JSON) emit an ordinary map.
pub(crate) mod dedup_ordered_map {
    use super::{FunctionDescriptor, TypeDescriptor};
    use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error as _};
    use verum_common::{List, Map, OrderedMap, Text};

    pub(crate) trait DedupBucket: PartialEq + Clone {
        fn dedup_bucket(&self) -> (&str, &str);
    }

    impl DedupBucket for TypeDescriptor {
        #[inline]
        fn dedup_bucket(&self) -> (&str, &str) {
            (self.name.as_str(), self.module_path.as_str())
        }
    }

    impl DedupBucket for FunctionDescriptor {
        #[inline]
        fn dedup_bucket(&self) -> (&str, &str) {
            (self.name.as_str(), self.module_path.as_str())
        }
    }

    pub(crate) fn serialize<V: DedupBucket + Serialize + serde::de::DeserializeOwned, S: Serializer>(
        map: &OrderedMap<Text, V>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        if serializer.is_human_readable() {
            return map.serialize(serializer);
        }
        let mut unique: List<&V> = List::with_capacity(map.len() / 2 + 1);
        let mut buckets: Map<(&str, &str), List<u32>> = Map::with_capacity(map.len() / 2 + 1);
        let mut entries: List<(&Text, u32)> = List::with_capacity(map.len());
        for (key, value) in map {
            let bucket = buckets.entry(value.dedup_bucket()).or_default();
            let idx = if let Some(&existing) = bucket.iter().find(|&&i| unique[i as usize] == value) {
                existing
            } else {
                let next = u32::try_from(unique.len())
                    .map_err(|_| serde::ser::Error::custom("metadata descriptor table overflow"))?;
                unique.push(value);
                bucket.push(next);
                next
            };
            entries.push((key, idx));
        }
        (unique, entries).serialize(serializer)
    }

    pub(crate) fn deserialize<'de, V: DedupBucket + Serialize + serde::de::DeserializeOwned, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<OrderedMap<Text, V>, D::Error> {
        if deserializer.is_human_readable() {
            return OrderedMap::deserialize(deserializer);
        }
        let (unique, entries): (List<V>, List<(Text, u32)>) = Deserialize::deserialize(deserializer)?;
        let mut remaining_refs: List<u32> = List::with_capacity(unique.len());
        remaining_refs.resize(unique.len(), 0);
        for (_, idx) in &entries {
            let slot = remaining_refs
                .get_mut(*idx as usize)
                .ok_or_else(|| D::Error::custom("metadata descriptor index out of bounds"))?;
            *slot = slot.saturating_add(1);
        }
        let mut slots: List<Option<V>> = unique.into_iter().map(Some).collect();
        let mut map = OrderedMap::new();
        for (key, idx) in entries {
            let pos = idx as usize;
            let count = &mut remaining_refs[pos];
            *count -= 1;
            let value = if *count == 0 {
                slots[pos]
                    .take()
                    .ok_or_else(|| D::Error::custom("missing deduplicated metadata descriptor"))?
            } else {
                slots[pos]
                    .as_ref()
                    .ok_or_else(|| D::Error::custom("missing deduplicated metadata descriptor"))?
                    .clone()
            };
            map.insert(key, value);
        }
        Ok(map)
    }
}

/// Descriptor for a type definition in stdlib
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypeDescriptor {
    /// Complete declaration semantics, independent of the erased runtime layout.
    /// Binder names are elaborated in the recorded declaring module.
    #[serde(default, with = "source_signature_wire")]
    pub source_declaration: Maybe<verum_ast::TypeDecl>,
    /// Type name (e.g., "List", "Map", "Maybe")
    pub name: Text,

    /// Module path (e.g., "std.collections")
    pub module_path: Text,

    /// The declaring FILE submodule when it differs from `module_path`
    /// (v2.12 TYPE-ORIGIN-MODULE, T0555): archive entries are DIRECTORY
    /// modules, so `module_path` stays the entry path every existing
    /// resolver route keys on, while this field records the precise
    /// `module core.x.y.z;` declaration for module-surface queries
    /// (`metadata_known_module_items`). `Maybe::None` = same as
    /// `module_path` (single-file modules, pre-v2.12 archives).
    #[serde(default)]
    pub origin_module_path: Maybe<Text>,

    /// Generic parameters (e.g., ["T"] for List<T>)
    pub generic_params: List<GenericParam>,

    /// Type kind (struct, variant, protocol, alias)
    pub kind: TypeDescriptorKind,

    /// Size in bytes (None if generic)
    pub size: Maybe<usize>,

    /// Alignment in bytes (None if generic)
    pub alignment: Maybe<usize>,

    /// Associated methods
    pub methods: List<Text>,

    /// Protocol implementations
    pub implements: List<Text>,

    /// #101 — declaration span for diagnostic emission.  When the
    /// typechecker rejects a user expression that references this
    /// type, the diagnostic emitter uses this span to point at the
    /// stdlib declaration site (`note: defined here — see
    /// core/text/sso.vr:118:1`).  Without this, stdlib-rooted
    /// errors had no source pointer at all and forced the user to
    /// guess where the type was declared.  `Maybe::None` for
    /// descriptors that came in via legacy paths without span
    /// metadata; defaults to None on legacy bincode payloads
    /// thanks to `#[serde(default)]`.
    #[serde(default)]
    pub decl_span: Maybe<DeclSpan>,

    /// Mirror of `verum_vbc::types::TypeDescriptor::is_transparent_wrapper`.
    ///
    /// `true` when the type is a transparent wrapper — declared via
    /// `type X is T;` (Newtype) or `type X is (T);` (single-element
    /// Tuple).  Such types have no runtime identity: their values
    /// are represented as the bare inner value at the VBC layer, and
    /// `X.0` is an identity Mov on the wrapper.
    ///
    /// Carried through the archive so the typechecker's lazy loader
    /// can re-register `__newtype_inner_X` keys for archive-loaded
    /// transparent wrappers (mirror of `infer/decls.rs:454`'s
    /// source-decl path).  Without this flag the typechecker treats
    /// archive-loaded `type FileDesc is (Int)` like an opaque Record
    /// and rejects `FileDesc.STDIN.0` with `cannot index type
    /// 'FileDesc' — only tuple types support .0, .1, etc.`.
    ///
    /// `#[serde(default)]` so legacy archives without this field
    /// continue to deserialise as `false` — the typechecker degrades
    /// to the pre-fix behaviour on stale archives instead of
    /// crashing.
    #[serde(default)]
    pub is_transparent_wrapper: bool,

    /// Declared usage constraint, carried from the exact VBC owner. This is
    /// not effective aggregate discipline and not a Copy/Clone capability.
    #[serde(default)]
    pub resource_discipline: verum_common::ResourceDiscipline,

    /// Whether the declaration was written `public type T is …`.
    ///
    /// A private stdlib type must not reach a user program's type
    /// namespace: without this flag every `type X is …` in `core/` —
    /// 182 names with no public twin — resolves in any program that
    /// merely names it.
    #[serde(default = "visible_by_default")]
    pub is_public: bool,
}

/// Source-span tag carried by [`TypeDescriptor`], [`FunctionDescriptor`],
/// and [`ProtocolDescriptor`] for diagnostic-emit fast-paths.
///
/// Captures the file path (relative to `core/`) and the byte range of
/// the declaration's `name` token — sufficient for the diagnostic
/// emitter's `note: defined here` pointer.  We carry *byte ranges*
/// rather than line/column pairs so the emitter resolves them through
/// its existing source-map machinery (which expects byte offsets) at
/// rendering time, instead of duplicating line-counting logic in
/// every metadata producer.
///
/// The file path is rooted at `core/` (no leading `core/` prefix) so
/// the diagnostic side can compose it with either an embedded source
/// archive or an on-disk SDK root without re-stripping.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclSpan {
    /// Relative file path under `core/` (e.g. `"text/sso.vr"`).
    pub file: Text,
    /// Byte offset of the declaration's `name` token start.
    pub start: u32,
    /// Byte offset of the declaration's `name` token end (exclusive).
    pub end: u32,
}

/// Generic parameter descriptor
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GenericParam {
    /// Parameter name (e.g., "T", "K", "V")
    pub name: Text,

    /// Protocol bounds (e.g., ["Eq", "Hash"])
    pub bounds: List<Text>,

    /// Default type (if any)
    pub default: Maybe<Text>,

    /// **Function-type bounds** (`F: fn(A) -> B`-style closure-shape
    /// constraints).  Distinct from `bounds: List<Text>` (which holds
    /// nominal protocol names like "Eq", "Hash") because the payload
    /// is a structural type rendered as `fn(arg1, ...) -> ret` text.
    /// Empty for non-HOF generic params.
    ///
    /// Serialised by `archive_metadata::convert_generic_params` from
    /// VBC `TypeParamDescriptor.type_bounds` via
    /// `type_ref_to_text_with_params`; parsed back into
    /// `Type::Function { ... }` at `parse_descriptor_type_string`'s
    /// `fn(...)` arm.  Enables closure-shape-driven bidirectional
    /// type-check for stdlib HOFs (`from_fn` / `unfold` /
    /// `successors` / `Iterator.filter_map` / …) loaded purely from
    /// precompiled CoreMetadata.
    #[serde(default)]
    pub type_bounds: List<Text>,

    /// **Declared TypeParamId** (T0701 band-PID carry).  `Maybe::None`
    /// on pre-carry sidecars.  The SHADOW BAND contract (variant C):
    /// a method generic that reuses an impl-level name is published
    /// with `pid >= 0x8000` AFTER the dense vector — band membership
    /// must be read from THIS field, never re-derived by counting
    /// duplicate names (the order-coupled heuristic desynced from the
    /// writer's band_seq on pid-sorted multi-dup lists and poisoned
    /// the base/iterator census — measured, four-build A/B matrix on
    /// the T0701 journal).
    #[serde(default)]
    pub pid: Maybe<u16>,
}

impl TypeDescriptor {
    /// A public bit cannot encode a path-restricted declaration. Honor the
    /// original scope when present; ABI-only entries retain their public bit.
    pub(crate) fn declared_visibility(&self) -> verum_ast::Visibility {
        use verum_ast::Visibility;
        match self.source_declaration.as_ref().map(|decl| &decl.visibility) {
            Some(Visibility::Public) | None if self.is_public => Visibility::Public,
            Some(Visibility::Public) | None => Visibility::Private,
            Some(scope) => scope.clone(),
        }
    }
}

/// Kind of type descriptor
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TypeDescriptorKind {
    /// Record type (struct)
    Record { fields: List<FieldDescriptor> },

    /// Variant type (enum)
    Variant { cases: List<VariantCase> },

    /// Protocol type (trait)
    Protocol {
        super_protocols: List<Text>,
        associated_types: List<AssociatedTypeDescriptor>,
        required_methods: List<MethodSignature>,
        default_methods: List<Text>,
    },

    /// Type alias
    Alias { target: Text },

    /// Opaque type (FFI or builtin)
    Opaque,
}

/// Field descriptor for record types
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FieldDescriptor {
    pub name: Text,
    pub ty: Text,
    pub is_public: bool,
    /// Full declaration policy. None is Unknown, never authorization through
    /// `is_public`. Restricted paths are absolute and have canonical dummy spans.
    #[serde(default)]
    pub declared_visibility: Maybe<verum_ast::Visibility>,
}

/// Variant case descriptor
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VariantCase {
    pub name: Text,
    pub payload: Maybe<VariantPayload>,
}

/// Variant payload type
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum VariantPayload {
    /// Tuple payload: Some(T)
    Tuple(List<Text>),
    /// Record payload: Node { left: T, right: T }
    Record(List<FieldDescriptor>),
}

/// Associated type descriptor
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AssociatedTypeDescriptor {
    pub name: Text,
    pub bounds: List<Text>,
    pub default: Maybe<Text>,
}

/// Method signature descriptor
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MethodSignature {
    pub dispatch: MethodDispatch,
    pub name: Text,
    pub params: List<ParamDescriptor>,
    pub return_type: Text,
    pub contexts: List<Text>,
}

impl MethodSignature {
    /// Receiver-inclusive descriptors identify the receiver by both declaration and slot.
    pub(crate) fn stores_receiver(&self) -> bool {
        self.dispatch.receiver.meta().has_self && self.params.first().is_some_and(|p| p.name == "self")
    }
}

pub use verum_ast::method_dispatch::{MethodDispatch, ReceiverKind, ReceiverKindMeta};

/// Parameter descriptor
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamDescriptor {
    pub name: Text,
    pub ty: Text,
    /// BAKED-DEFAULT-ARG-1: whether the parameter declares a default
    /// value (`order: Int = 5`). Serde-default keeps older archives
    /// readable (absent → false).
    #[serde(default)]
    pub has_default: bool,
    /// The default expression rendered as SOURCE TEXT at precompile
    /// (stdlib defaults are literals / simple paths). Consumers parse
    /// it back with the fast parser when injecting omitted trailing
    /// args at call sites against baked functions. None when the
    /// param has no default or the expression shape isn't renderable
    /// — then only the arity relaxation applies.
    #[serde(default)]
    pub default_literal: Maybe<Text>,
    /// PARAMNAME-CARRY (T0701): the param's DECLARED source spelling
    /// (`"F"`, `"&Self"`), from the VBC v2.10 per-param carry.  `ty`
    /// above stays the LOWERED render (a fn-bounded generic `f: F` is
    /// deliberately expanded to its structural `fn(...) -> ...` shape
    /// there — that expansion types closure arguments at call sites).
    /// This field preserves the declared IDENTITY the expansion
    /// erases: the scheme builder uses it to reconnect a return type
    /// mentioning `F` (`-> MappedIter<Self, F>`) with the param's
    /// structural type, and to repair `__opaque_type_`-lossy `ty`
    /// renders. Receiver spellings such as `Self` and `&mut Self` preserve
    /// the declaration’s permissions independently of the lowered carrier.
    /// Empty for descriptors produced without a source spelling.
    #[serde(default)]
    pub declared_ty: Text,
}

/// Protocol definition descriptor
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProtocolDescriptor {
    /// Protocol name
    pub name: Text,

    /// Module path
    pub module_path: Text,

    /// The declaring FILE submodule when it differs from `module_path`
    /// — the protocol twin of `TypeDescriptor::origin_module_path`.
    ///
    /// A protocol IS a VBC type (`TypeDescriptorKind::Protocol`), so the
    /// carry needs no format change: `archive_metadata` reads the same
    /// `ty.origin_module` the type branch reads.  Fixed alongside the
    /// v2.13 function carry because the third item kind had the SAME
    /// entry-path-only publication in `pipeline/loading.rs` — masked, not
    /// absent: `register_stdlib_protocol_for_name` resolves protocols by
    /// bare name on miss, exactly as `ensure_stdlib_type_loaded` does for
    /// types.  Leaving it would have kept one publication route lying
    /// while its two siblings told the truth.
    #[serde(default)]
    pub origin_module_path: Maybe<Text>,

    /// Generic parameters
    pub generic_params: List<GenericParam>,

    /// Super protocols (inheritance)
    pub super_protocols: List<Text>,

    /// Associated types
    pub associated_types: List<AssociatedTypeDescriptor>,

    /// Required methods (must be implemented)
    pub required_methods: List<MethodSignature>,

    /// Default methods (have implementations)
    pub default_methods: List<MethodSignature>,

    /// #101 — declaration span; see [`TypeDescriptor::decl_span`].
    #[serde(default)]
    pub decl_span: Maybe<DeclSpan>,
}

/// A module-level `static` declaration, as the module surface sees it.
///
/// Deliberately thin: what an importer needs is the NAME (to answer
/// "does this module declare it") and the declared TYPE (to type the
/// use site). The storage is elsewhere — codegen gives every module-level
/// static a TLS slot, and the archive loader already re-registers that
/// slot on the user side, keyed on the name it reads out of the
/// `__tls_init_<NAME>` constructor. So this descriptor deliberately does
/// NOT carry a slot: two places naming the same slot is how they drift.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StaticDescriptor {
    /// Simple name as written (`GLOBAL_EPOCH`).
    pub name: Text,

    /// The module that declares it, in the `module …;` spelling.
    pub module_path: Text,

    /// The declared type, rendered the way `FunctionDescriptor`'s
    /// parameter and return types are rendered.
    pub ty: Text,

    /// Whether it was written `static mut`.
    ///
    /// Carried because it is the difference between a cross-module READ,
    /// which this channel enables, and a cross-module WRITE, which it does
    /// not: the importer needs to be able to say which one it is refusing.
    pub is_mut: bool,
}

/// Function definition descriptor
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FunctionDescriptor {
    /// Function name
    pub name: Text,

    /// Module path
    pub module_path: Text,

    /// The declaring FILE submodule when it differs from `module_path`
    /// (v2.13 FN-ORIGIN-MODULE): the free-function twin of
    /// `TypeDescriptor::origin_module_path`.  Archive entries are
    /// DIRECTORY modules, so `module_path` stays the entry path every
    /// existing resolver route keys on, while this field records the
    /// precise `module core.x.y.z;` declaration for module-surface
    /// queries (`pipeline/loading.rs`'s export-table synthesis and
    /// `metadata_known_module_items`).  `Maybe::None` = same as
    /// `module_path` (single-file modules, pre-v2.13 archives).
    ///
    /// v2.12 gave TYPES this field and left the value namespace behind,
    /// so a file submodule published its types and none of its
    /// functions — and a glob mount, which ENUMERATES the export table
    /// rather than looking names up, therefore never named a free
    /// function.  See the field's twin in `TypeDescriptor`.
    #[serde(default)]
    pub origin_module_path: Maybe<Text>,

    /// Complete body-free source signature when universe semantics cannot be
    /// represented by ABI descriptors. Bound names are lexical AST binders;
    /// checker-local universe IDs and inferred metas are never serialized.
    #[serde(default, with = "source_signature_wire")]
    // Keep the validated header shared across the VBC projection, aliases
    // and body evidence. The wire adapter serializes only the declaration.
    pub source_signature: Maybe<std::sync::Arc<verum_ast::FunctionDecl>>,

    /// Generic parameters
    pub generic_params: List<GenericParam>,

    /// Parameters
    pub params: List<ParamDescriptor>,

    /// Return type
    pub return_type: Text,

    /// Context requirements
    pub contexts: List<Text>,

    /// Is async function
    pub is_async: bool,

    /// Is unsafe function
    pub is_unsafe: bool,

    /// Intrinsic ID (if compiler intrinsic)
    pub intrinsic_id: Maybe<u32>,

    /// Parent type name when this function is an inherent method
    /// (declared inside `implement Type { ... }`).  `None` for free
    /// functions and protocol-impl methods (the latter are tracked
    /// via [`ImplementationDescriptor`]).
    ///
    /// Carrying this through the precompiled metadata closes the
    /// gap that previously made `Text.with_capacity`-style calls
    /// fail typecheck: the source-driven path registered inherent
    /// methods by walking `implement Type {}` AST blocks; the
    /// archive-driven path skipped that step entirely.  The
    /// typechecker now consults `parent_type` when populating its
    /// per-type inherent-method registry from metadata.
    #[serde(default)]
    pub parent_type: Maybe<Text>,

    /// Pillar-3 increment 1 (ARRAY-ITER-CONCRETIZE-1) — ordered
    /// impl-block generic-param names carried on METHOD descriptors.
    ///
    /// For a method of `implement<T> [T] { ... }` this is `["T"]`;
    /// empty for free functions and methods of non-generic impls.
    /// Source: the parent type's VBC `TypeDescriptor.type_params`
    /// (codegen registers the impl block's `<T>` into the parent
    /// descriptor during the type-decl pass, and numbers method
    /// `TypeRef::Generic(id)` slots with impl-level params FIRST —
    /// `compile_function`'s `method_generic_param_map`).  The
    /// serialised param/return strings therefore spell impl-level
    /// generics as `__generic_i` with `i < impl_generic_names.len()`,
    /// which is exactly the contract the metadata scheme-birth site
    /// (`register_inherent_methods_from_metadata`) uses to order
    /// impl-level TypeVars first and set `TypeScheme::impl_var_count`.
    ///
    /// Without this carry the impl-vs-method generic split is
    /// UNRECOVERABLE from the signature strings alone (the receiver
    /// is skipped/UNIT-sentineled at serialisation, so the element
    /// var of slice `iter()` appears only in the return container) —
    /// `impl_var_count` stayed 0 and receiver args never bound,
    /// yielding `Item<var>` E103s on iterator-closure params (#26
    /// seventh-layer hunt).
    ///
    /// `#[serde(default)]` keeps old sidecars decodable by self-
    /// describing formats; the bincode-embedded artefact pair is
    /// regenerated wholesale via the `PRECOMPILE_SCHEMA_VERSION`
    /// bump that accompanied this field.
    #[serde(default)]
    pub impl_generic_names: List<Text>,

    /// `true` when this descriptor represents a `const` (or `static`)
    /// declaration converted to a zero-arg function during codegen.
    /// The typechecker registers these as values (`insert_mono`)
    /// rather than as callable functions, so user code writing
    /// `let x = SOME_CONST;` succeeds without parentheses.  Round-
    /// trips through `vbc::FunctionDescriptor::is_const`.
    ///
    /// Without this marker the archive-driven typechecker can't tell
    /// `mount X.SOME_CONST` from `mount X.zero_arg_fn` and either
    /// rejects bare const references or silently mistypes plain
    /// zero-arg-fn references as values.
    #[serde(default)]
    pub is_const: bool,

    /// #101 — declaration span; see [`TypeDescriptor::decl_span`].
    #[serde(default)]
    pub decl_span: Maybe<DeclSpan>,

    /// Whether the declaration was written `public fn f(…)` /
    /// `public const C: T = …`.
    ///
    /// Constants reach this descriptor lowered to zero-arg functions
    /// (see [`FunctionDescriptor::is_const`]), and the eager
    /// registration in `infer/env.rs` publishes every one of them under
    /// its bare name.  Without this flag that registration has nothing
    /// to filter on, and 302 private `core/` constants — `K` and
    /// `H_INIT` from `core/hash/crypto/sha512.vr` among them — are
    /// visible to a program that never mounts anything.
    #[serde(default = "visible_by_default")]
    pub is_public: bool,

    /// Declaration-owned explicit generic positions. A type slot carries its
    /// original TypeParamId; non-type positions remain holes. Missing legacy
    /// metadata is unknown and must not classify ambiguous array expressions.
    /// Self-describing readers default absence; bincode publication uses the
    /// coordinated metadata schema, not serde defaults as a byte compatibility rule.
    #[serde(default)]
    pub explicit_type_param_ids: Maybe<List<Maybe<u16>>>,
}

/// Implementation descriptor (impl Protocol for Type)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImplementationDescriptor {
    /// Exact lexical authority for the implementation header and retained declarations.
    #[serde(default)]
    pub source_implementation: Option<verum_ast::source_implementation::AssociatedImplementationSource>,
    /// Protocol being implemented
    pub protocol: Text,

    /// Type implementing the protocol
    pub target_type: Text,

    /// Generic parameters
    pub generic_params: List<GenericParam>,

    /// Where clause constraints
    pub where_clause: List<Text>,

    /// Associated type bindings
    pub associated_types: OrderedMap<Text, Text>,

    /// Method implementations
    pub methods: List<Text>,

    /// Task #23 — protocol type arguments captured from source.
    ///
    /// For `implement<T, E> FromResidual<Result<Never, E>> for Maybe<T> { ... }`
    /// this list is `["Result<Never, E>"]`.  Without these arguments,
    /// `ProtocolChecker::can_convert_residual` cannot match a
    /// `FromResidual<Result<T, E>>` impl at a `?` use site — the impl
    /// loads with `protocol_args: List::new()` and the residual-type
    /// check at `protocol.rs::can_convert_residual` line ~8508 returns
    /// `impl_.protocol_args.first()` → `None` and the search continues
    /// past every otherwise-matching impl.
    ///
    /// Populated by `precompile::scan_implementation_protocol_args`
    /// during stdlib precompile (single source-walk over `.vr` files);
    /// `#[serde(default)]` ensures empty when the metadata was
    /// produced by an older precompile.
    #[serde(default)]
    pub protocol_args: List<Text>,
}

impl ImplementationDescriptor {
    /// A receiver parameter belongs to the implementation's telescope. The
    /// declaring protocol owns its lazy registration for every receiver type.
    pub(crate) fn attachment_owner(&self) -> &Text {
        if self.source_implementation.as_ref().is_some_and(|source| {
            source.blanket_receiver().is_some() || source.borrowed_receiver().is_some()
        }) {
            &self.protocol
        } else {
            &self.target_type
        }
    }
}

impl std::hash::Hash for ImplementationDescriptor {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use std::hash::Hash;
        // Exhaustive destructuring makes a new carried field require a decision
        // here. Hash equality must never erase bounds or associated assignments.
        let Self {
            protocol,
            target_type,
            generic_params,
            where_clause,
            associated_types,
            methods,
            protocol_args,
            source_implementation,
        } = self;
        protocol.hash(state);
        target_type.hash(state);
        generic_params.hash(state);
        where_clause.hash(state);
        // OrderedMap iterates in key order, independent of insertion history.
        associated_types.len().hash(state);
        for (name, value) in associated_types {
            name.hash(state);
            value.hash(state);
        }
        methods.hash(state);
        protocol_args.hash(state);
        source_implementation.hash(state);
    }
}

/// Pre-monomorphized type
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonomorphizedType {
    /// Generic type name (e.g., "List")
    pub generic_name: Text,

    /// Type arguments (e.g., ["Int"])
    pub type_args: List<Text>,

    /// Computed size
    pub size: usize,

    /// Computed alignment
    pub alignment: usize,

    /// VBC code offset for specialized methods
    pub code_offset: u64,
}

/// Layer ordering for stdlib modules (from stdlib VBC layer specification)
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum StdlibLayer {
    /// Layer 0: Core (primitives, memory, maybe, result, ordering, protocols)
    Core = 0,
    /// Layer 1: Text (text, char, format)
    Text = 1,
    /// Layer 2: Collections (list, map, set, deque, heap, tree)
    Collections = 2,
    /// Layer 3: I/O (protocols, path, file, buffer, stdio, fs)
    Io = 3,
    /// Layer 4: Async (future, task, executor, channel, mutex, select)
    Async = 4,
    /// Layer 5: Network (socket, tcp, udp, dns, tls, http)
    Network = 5,
    /// Layer 6: Cognitive (tensor, device, autodiff, module, optimizer, agent)
    Cognitive = 6,
}

impl StdlibLayer {
    /// Get the prefix used for modules in this layer
    pub fn prefix(&self) -> &'static str {
        match self {
            StdlibLayer::Core => "core/",
            StdlibLayer::Text => "text/",
            StdlibLayer::Collections => "collections/",
            StdlibLayer::Io => "io/",
            StdlibLayer::Async => "async/",
            StdlibLayer::Network => "net/",
            StdlibLayer::Cognitive => "cognitive/",
        }
    }

    /// Get the module order for this layer.
    ///
    /// Derived from `ModuleOrder::default_order()` in `core_pipeline.rs`,
    /// which is the single source of truth for stdlib module ordering.
    pub fn modules(&self) -> Vec<&'static str> {
        use crate::core_pipeline::ModuleOrder;
        let prefix = self.prefix();
        ModuleOrder::default_order()
            .iter()
            .copied()
            .filter(|m| m.starts_with(prefix))
            .collect()
    }
}

/// Get full stdlib module compilation order.
///
/// Delegates to `ModuleOrder::default_order()` in `core_pipeline.rs`,
/// which is the single source of truth for stdlib module ordering.
pub fn stdlib_module_order() -> Vec<&'static str> {
    use crate::core_pipeline::ModuleOrder;
    ModuleOrder::default_order().to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Drift-pin: `ReceiverKind` is the canonical home (with
    /// the `Self*` naming).  Pre-collapse three duplicate enums
    /// lived at different module paths with three different
    /// vocabularies (`ByValue/ByRef/ByMutRef` in
    /// method_resolution; `Value/Ref/RefMut/Static` in protocol;
    /// `SelfValue/SelfRef/SelfMut` here).  This test pins the
    /// classifier-flag partitions + cross-cutting invariants.
    #[test]
    fn meta_pin_receiver_kind_round_trip_and_partitions() {
        // 1. Variant count + names + uniqueness.
        assert_eq!(ReceiverKind::ALL.len(), 4);
        let mut seen = std::collections::HashSet::new();
        for k in ReceiverKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case",
                k
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
        }

        // 2. has_self: every variant except `None`.
        let with_self: Vec<_> = ReceiverKind::ALL
            .iter()
            .filter(|k| k.meta().has_self)
            .copied()
            .collect();
        assert_eq!(
            with_self,
            vec![ReceiverKind::SelfValue, ReceiverKind::SelfRef, ReceiverKind::SelfMut],
        );

        // 3. is_by_value: SelfValue singleton.
        let bv: Vec<_> = ReceiverKind::ALL
            .iter()
            .filter(|k| k.meta().is_by_value)
            .copied()
            .collect();
        assert_eq!(bv, vec![ReceiverKind::SelfValue]);

        // 4. is_borrowed: SelfRef + SelfMut.
        let br: Vec<_> = ReceiverKind::ALL
            .iter()
            .filter(|k| k.meta().is_borrowed)
            .copied()
            .collect();
        assert_eq!(br, vec![ReceiverKind::SelfRef, ReceiverKind::SelfMut]);

        // 5. allows_mutation: SelfValue (owns it) + SelfMut
        //    (borrowed mutably).  SelfRef forbids mutation;
        //    None has nothing to mutate.
        let mut_: Vec<_> = ReceiverKind::ALL
            .iter()
            .filter(|k| k.meta().allows_mutation)
            .copied()
            .collect();
        assert_eq!(mut_, vec![ReceiverKind::SelfValue, ReceiverKind::SelfMut]);

        // 6. Cross-cutting: is_by_value ⊕ is_borrowed for every
        //    has_self variant — a self-bearing method takes
        //    self either by value or by reference, never both.
        for k in ReceiverKind::ALL {
            let m = k.meta();
            if m.has_self {
                assert!(
                    m.is_by_value ^ m.is_borrowed,
                    "{:?}: has_self ⇒ by_value ⊕ borrowed",
                    k
                );
            } else {
                // !has_self ⇒ neither by-value nor borrowed.
                assert!(!m.is_by_value);
                assert!(!m.is_borrowed);
            }
        }

        // 7. allows_mutation ⇒ has_self (no-self can't mutate).
        for k in ReceiverKind::ALL {
            let m = k.meta();
            assert!(
                !m.allows_mutation || m.has_self,
                "{:?}: allows_mutation ⇒ has_self",
                k
            );
        }
    }

    /// Alias contract: `verum_types::method_resolution::
    /// ReceiverKind` and `verum_types::protocol::ReceiverKind`
    /// both alias the canonical `core_metadata::ReceiverKind`.
    /// Pinned via cross-path assignment in both directions.
    #[test]
    fn receiver_kind_alias_contract() {
        // method_resolution side.
        let mr: crate::method_resolution::ReceiverKind = ReceiverKind::SelfValue;
        assert_eq!(mr, ReceiverKind::SelfValue);

        // protocol side.
        let p: crate::protocol::ReceiverKind = ReceiverKind::SelfMut;
        assert_eq!(p, ReceiverKind::SelfMut);

        // Reverse direction.
        let canonical: ReceiverKind = crate::method_resolution::ReceiverKind::None;
        assert_eq!(canonical, ReceiverKind::None);
    }

    #[test]
    fn test_stdlib_layer_order() {
        let order = stdlib_module_order();
        assert!(order.len() > 30, "Should have many modules");
        assert_eq!(order[0], "core/primitives", "Primitives must be first");
        assert_eq!(order.last(), Some(&"mod"), "Root module must be last");
    }
}

impl CoreMetadata {
    /// A declaration in a sibling module, a renamed lookup key, or a method
    /// with a receiver cannot stand in for the selected static definition.
    pub fn matches_nullary_record_factory(
        &self, target: &Text, origin: &Text, method: &verum_ast::FunctionDecl,
    ) -> bool {
        let key = Text::from(format!("{target}.{}", method.name.name));
        let Some(descriptor) = self.functions.get(&key) else { return false };
        let Some((owner, name)) = target.rsplit_once('.') else { return false };
        owner == origin.as_str()
            && !method.span.is_empty()
            && method.params.is_empty() && method.generics.is_empty()
            && method.contexts.is_empty() && !method.is_async && !method.is_generator
            && !method.is_unsafe && !method.is_variadic && method.extern_abi.is_none()
            && descriptor.parent_type.as_ref() == Some(target)
            && descriptor.origin_module_path.as_ref().unwrap_or(&descriptor.module_path) == origin
            && descriptor.source_signature.as_deref() == Some(method)
            && descriptor.params.is_empty() && descriptor.contexts.is_empty()
            && !descriptor.is_async && !descriptor.is_unsafe && descriptor.intrinsic_id.is_none()
            && (descriptor.return_type == *target || descriptor.return_type.as_str() == name)
            && self.types.get(target).is_some_and(|ty| nominal_declaring_key(ty) == *target
                && matches!(ty.kind, TypeDescriptorKind::Record { .. }))
    }

    /// Keys starting with `prefix.` and ending with `.item`, in map order.
    /// This range scan remains valid while callers mutate the declaration map.
    /// Installed immutable snapshots use `MetadataNameIndex` to avoid scanning
    /// an entire module subtree for each missing import. Derived indexes must
    /// never be cached on this mutable wire representation.
    pub fn function_keys_between(&self, prefix: &str, item: &str) -> Vec<&Text> {
        let head = format!("{}.", prefix);
        let tail = format!(".{}", item);
        let mut out: Vec<&Text> = Vec::new();
        for (key, _) in self.functions.range(Text::from(head.as_str())..) {
            let k = key.as_str();
            if !k.starts_with(head.as_str()) {
                // Past the prefix block: BTreeMap order guarantees nothing
                // further can match.
                break;
            }
            if k.ends_with(tail.as_str()) {
                out.push(key);
            }
        }
        out
    }
}
