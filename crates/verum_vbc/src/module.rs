//! VBC module and function structures.
//!
//! This module defines the high-level structures for VBC modules:
//! - [`VbcModule`]: Complete compiled module
//! - [`VbcFunction`]: Individual function with bytecode
//! - [`FunctionDescriptor`]: Function metadata
//! - [`Constant`]: Constant pool entries
//! - [`SpecializationEntry`]: Pre-computed specializations

use std::collections::HashMap;
use indexmap::IndexMap;
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use verum_common::{List, Map, Text};

use crate::format::{VbcFlags, VbcHeader};
use crate::instruction::Instruction;
use crate::metadata::{AutodiffGraph, DeviceHints, DistributionMetadata, MlirHints, ShapeMetadata};
use crate::types::{
    CbgrTier, ContextRef, Mutability, PropertySet, ProtocolId, StringId, TypeDescriptor, TypeId,
    TypeKind, TypeParamDescriptor, TypeRef, Visibility,
};

/// The final publication in a compiler-emitted source static initializer.
/// Its expression can construct records and assign unrelated statics first.
pub struct StaticInitializerDestination {
    /// Slot operand before validation against the module's 16-bit slot range.
    pub slot: i64,
    /// True for a TLS write and false for a program-wide static write.
    pub thread_local: bool,
    /// Type ID of the last allocation if its register is the value being published.
    pub allocated_record: Option<u32>,
}

/// Find the last recognizable static write in the initializer.
/// A TLS slot must be loaded as an immediate just before the write.
pub fn static_initializer_destination(body: &[Instruction]) -> Option<StaticInitializerDestination> {
    let (index, slot, result, thread_local) = body.iter().enumerate().rev().find_map(|(index, instruction)| {
        match instruction {
            Instruction::ProgramStaticSet { slot, value } => Some((index, i64::from(*slot), *value, false)),
            Instruction::TlsSet { slot, val } => match body.get(index.checked_sub(1)?)? {
                Instruction::LoadI { dst, value } if dst == slot => Some((index, *value, *val, true)),
                _ => None,
            },
            _ => None,
        }
    })?;
    let allocated_record = body[..index].iter().rev().find_map(|instruction| match instruction {
        Instruction::New { dst, type_id, .. } => Some((*dst, *type_id)),
        _ => None,
    }).and_then(|(register, id)| (register == result).then_some(id));
    Some(StaticInitializerDestination { slot, thread_local, allocated_record })
}

/// Combine a declaring module with a bare or already-promoted descriptor name.
/// Overlapping path segments are preserved exactly once; no leaf-name search
/// participates in this canonical spelling.
pub fn qualify_module_name(module_name: &str, simple_name: &str) -> String {
    verum_common::qualified_name::qualify_module_name(module_name, simple_name).to_string()
}

/// Resolve a source declaration's owner. Legacy descriptors use their named module;
/// a present string ID selects its exact owner, including the anonymous root.
pub fn declaration_origin<'a>(
    module: &'a str, origin: Option<StringId>, string: impl FnOnce(StringId) -> Option<&'a str>,
) -> Result<&'a str, Text> {
    let owner = match origin {
        Some(id) => string(id).ok_or_else(|| Text::from(format!("invalid declaration owner string {} in module '{module}'", id.0)))?,
        None if !module.is_empty() => module,
        None => return Err("declaration has no source module".into()),
    };
    if verum_common::qualified_name::has_empty_module_segment(owner) {
        return Err("declaration has malformed source module".into());
    }
    Ok(owner)
}

/// A source constructor declares the scope, type and final relocated slot once
/// for both interpreters of the VBC stream.
pub struct SourceStaticDeclaration {
    /// Global constructor that initializes this slot.
    pub constructor: FunctionId,
    /// Validated index into the module's static storage.
    pub slot: u16,
    /// Whether each thread receives a separate instance.
    pub thread_local: bool,
    /// Native scalar storage type after expanding aliases, if applicable.
    pub scalar: Option<TypeId>,
    /// Relative byte offset after a redundant store from an older source producer.
    pub legacy_mirror_end: Option<u32>,
}

impl VbcModule {
    /// Recover storage declarations from source initializers in constructor order.
    /// Reject invalid bytecode, out-of-range slots and conflicting storage layouts.
    pub fn source_static_declarations(&self) -> Result<List<SourceStaticDeclaration>, Text> {
        let mut declarations = List::new();
        let mut slots = Map::new();
        for &(id, _) in &self.global_ctors {
            let Some(descriptor) = self.get_function(id) else { continue };
            if !self.get_string(descriptor.name).is_some_and(|s| s.starts_with("__tls_init_")) { continue; }
            let decoded;
            let body = if descriptor.bytecode_length > 0 {
                let bytes = self.bytecode.get(descriptor.bytecode_offset as usize..)
                    .and_then(|b| b.get(..descriptor.bytecode_length as usize))
                    .ok_or_else(|| Text::from("invalid source static initializer bytecode range"))?;
                decoded = crate::bytecode::decode_relocatable(bytes).map_err(|e| Text::from(e.to_string()))?;
                decoded.as_slice()
            } else if let Some(instructions) = &descriptor.instructions {
                instructions.as_slice()
            } else {
                continue;
            };
            let Some(destination) = static_initializer_destination(body) else { continue };
            let slot = u16::try_from(destination.slot).map_err(|_| Text::from("invalid source static slot"))?;
            // Transparent aliases use the scalar storage selected by their declaration.
            // A reference or nominal record keeps its own storage convention.
            let canonical = descriptor.return_type.clone()
                .expand_aliases_while(|id| self.get_type(id), |_| true);
            let scalar = match canonical {
                Some(TypeRef::Concrete(ty)) if CType::native_scalar(ty).is_some() => Some(ty),
                _ => None,
            };
            let identity = (destination.thread_local, scalar);
            if slots.insert(slot, identity).is_some_and(|old| old != identity) {
                return Err(format!("conflicting source static storage declarations for slot {slot}").into());
            }
            let legacy_mirror_end = scalar.and_then(|_| scalar_initializer_mirror(body, slot))
                .and_then(|_| descriptor.bytecode_length.checked_sub(
                    u32::try_from(crate::bytecode::instruction_size(body.last()?)).ok()?,
                ));
            declarations.push(SourceStaticDeclaration {
                constructor: id, slot, thread_local: destination.thread_local, scalar, legacy_mirror_end,
            });
        }
        Ok(declarations)
    }
}

/// Older source producers mirrored a scalar into a separate raw cell after
/// publishing it. Identify that exact suffix for tiers with one physical cell.
pub fn scalar_initializer_mirror(body: &[Instruction], slot: u16) -> Option<usize> {
    use crate::{encoding::decode_reg, instruction::MemSubOpcode};
    let [.., Instruction::MemExtended { sub_op: address_op, operands: address },
        Instruction::MemExtended { sub_op: write_op, operands: write }, Instruction::Ret { value }] = body else { return None };
    if *address_op != MemSubOpcode::StaticMutAddr.to_byte() || *write_op != MemSubOpcode::PtrWrite.to_byte() { return None; }
    let mut at = 0;
    let pointer = decode_reg(address, &mut at).ok()?;
    if address.get(at..)? != slot.to_le_bytes() { return None; }
    at = 0;
    if decode_reg(write, &mut at).ok()? != pointer || decode_reg(write, &mut at).ok()? != *value || write.get(at..)? != [8] { return None; }
    let published = match body.get(body.len().checked_sub(4)?)? {
        Instruction::ProgramStaticSet { slot: published, value: source } => *published == slot && source == value,
        Instruction::TlsSet { slot: key, val } => val == value && matches!(
            body.get(body.len().checked_sub(5)?), Some(Instruction::LoadI { dst, value }) if dst == key && *value == i64::from(slot)
        ),
        _ => false,
    };
    if !published { return None; }
    let address_index = body.len() - 3;
    let return_index = body.len() - 1;
    let index_window = i64::try_from(address_index).ok()?..i64::try_from(return_index).ok()?;
    // The caller supplies instruction displacements. A jump to the address
    // or store would bypass the publication this mirror was emitted for.
    for (index, op) in body[..address_index].iter().enumerate() {
        let mut op = op.clone();
        let mut enters = false;
        crate::bytecode::map_control_offsets(&mut op, |offset| {
            enters |= index_window.contains(&(index as i64 + i64::from(offset)));
            offset
        });
        if enters { return None; }
    }
    Some(body.len() - 2)
}

/// The declaration supplies its root. A promoted name can add a nested scope.
pub(crate) fn nominal_declaration_scope<'a>(
    descriptor: &TypeDescriptor, module: &'a str, string: impl Fn(StringId) -> Option<&'a str>,
) -> Result<Text, Text> {
    let name = string(descriptor.name).ok_or_else(|| Text::from("semantic type has no name"))?;
    if name.split('.').any(str::is_empty) {
        return Err("semantic type has malformed name".into());
    }
    let origin = declaration_origin(module, descriptor.origin_module, string)?;
    let identity = qualify_module_name(origin, name);
    Ok(identity.rsplit_once('.').map_or(origin, |(scope, _)| scope).into())
}

/// Collect the lexical owners of a nominal declaration and each attached implementation.
pub fn declaration_type_scope_owners<'a>(
    descriptor: &TypeDescriptor, module: &'a str, string: impl Fn(StringId) -> Option<&'a str>,
) -> Result<std::collections::BTreeSet<Text>, Text> {
    let mut owners: std::collections::BTreeSet<Text> = descriptor.source_inherent_implementations.iter()
        .chain(descriptor.protocols.iter().chain(&descriptor.blanket_implementations)
            .filter_map(|implementation| implementation.source_implementation.as_ref()))
        .map(|source| source.origin_module().into())
        .collect();
    if descriptor.source_declaration.is_some() {
        owners.insert(nominal_declaration_scope(descriptor, module, string)?);
    }
    Ok(owners)
}

// ============================================================================
// Identifiers
// ============================================================================

/// Function identifier - index into function table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct FunctionId(pub u32);

/// Constant identifier - index into constant pool.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct ConstId(pub u32);

// ============================================================================
// VBC Module
// ============================================================================

/// Complete VBC module.
///
/// A VbcModule contains all compiled code and metadata for a Verum module,
/// ready for interpretation, JIT compilation, or AOT compilation.
///
/// **XMOD-CALL-ID-BAND-1** — `XMOD_CALL_ID_BAND_BASE` below is the base
/// of the reserved id band that cross-module `Call`-family references
/// occupy in ARCHIVE bytecode.
///
/// The precompiler remaps module-LOCAL call targets to contiguous
/// `[0, N)` ids and re-homes every plain cross-module target to
/// `XMOD_CALL_ID_BAND_BASE + seq` (see the emission pass in
/// `codegen/mod.rs`), recording `(band_id, qualified_name)` in
/// [`VbcModule::external_function_names`].  Keeping the two id spaces
/// DISJOINT is what makes `ArchiveBodyRemap::map_function`'s
/// name-based Tier-0 resolution sound: an id-keyed external map over
/// an OVERLAPPING id space is structurally ambiguous in either
/// priority order (local-first broke `Deque.reallocate → realloc`;
/// external-first broke `get_heap_stats → get_heap`).
///
/// Band: `[0x2000_0000, 0x4000_0000)` — far above any realistic
/// function count, below the extern-sentinel threshold (`u32::MAX/4`)
/// and the stage-1/2/3 stub ranges near `u32::MAX`.
pub const XMOD_CALL_ID_BAND_BASE: u32 = 0x2000_0000;

/// A relocatable member may name a body in another member. A conflicting
/// symbol or multiple definitions must never turn into such an import.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ExternalTarget {
    Defined(u32),
    Imported,
    Invalid,
}

/// First dense context slot available for compiler-assigned context
/// types (CTX-STORE-AUTHORITY-1). Slots below this are the statically-
/// allocated stdlib region (`EXEC_ENV_SLOT=0`, `SLOT_DATABASE=10`,
/// `SLOT_LOGGER=11`, …). Mirrors `CONTEXT_DYNAMIC_SLOT_BASE` in
/// `core/sys/common.vr` and the `CTX_DYNAMIC_SLOT_BASE` codegen constant
/// (`verum_codegen/src/llvm/context.rs`) — the three MUST stay equal.
pub const CTX_DYNAMIC_SLOT_BASE: u32 = 32;
/// Whole-context frames exposed by core.sys.common.
pub const CTX_FRAME_LIMIT: usize = 8;

/// Number of context slots. Mirrors `CONTEXT_SLOT_COUNT` in
/// `core/sys/common.vr` and `CTX_SLOT_COUNT` in the interpreter's
/// `dispatch_table/handlers/ctx_runtime.rs`.
pub const CTX_SLOT_COUNT: u32 = 256;
/// Limit for one declaration-ordered structural context table in a wire image.
pub const MAX_CONTEXT_METHODS: usize = 4096;

/// Both the strict instruction walk and the compiler's in-memory projection
/// use this order. Only the first LIMIT distinct ids in either group can ever
/// receive a slot, even after removing names that are also lexical ids.
#[derive(Default)]
pub(crate) struct ContextIds {
    lexical: List<u32>,
    named: List<u32>,
}

impl ContextIds {
    const LIMIT: usize = (CTX_SLOT_COUNT - CTX_DYNAMIC_SLOT_BASE) as usize;

    fn compact(ids: &mut List<u32>) {
        ids.sort_unstable();
        ids.dedup();
        ids.truncate(Self::LIMIT);
    }

    #[inline]
    pub(crate) fn observe(&mut self, instruction: &Instruction) {
        let (ids, id) = match instruction {
            Instruction::CtxGet { ctx_type, .. }
            | Instruction::ProvideContextMethods { ctx_type, .. }
            | Instruction::CallContextMethod { ctx_type, .. }
            | Instruction::CtxProvide { ctx_type, .. }
            | Instruction::CtxCheckNegative { ctx_type, .. } => (&mut self.lexical, *ctx_type),
            Instruction::PushContext { name, .. } | Instruction::PopContext { name } => (&mut self.named, *name),
            _ => return,
        };
        ids.push(id);
        if ids.len() == 2 * Self::LIMIT {
            Self::compact(ids);
        }
    }

    pub(crate) fn append(&mut self, instructions: &[Instruction]) {
        for op in instructions {
            self.observe(op);
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.lexical.is_empty() && self.named.is_empty()
    }

    pub(crate) fn slots(mut self) -> HashMap<u32, u32> {
        Self::compact(&mut self.lexical);
        Self::compact(&mut self.named);
        self.named.retain(|name| self.lexical.binary_search(name).is_err());
        self.lexical.into_iter().chain(self.named)
            .take(Self::LIMIT)
            .enumerate()
            .map(|(rank, id)| (id, CTX_DYNAMIC_SLOT_BASE + rank as u32))
            .collect()
    }
}

/// A callable candidate after exact-name, receiver and argument checks.
/// Explicit source selections can include named runners outside `*.main`.
pub(crate) enum EntryCandidate<'a> {
    Script,
    Bare,
    Named(&'a str),
}

/// The verdict of `VbcModule::entry_main` — the ONE entry-point rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EntryMain {
    /// No application entry point.
    None,
    /// Exactly one entry function.
    Unique {
        /// Index into `functions`.
        index: usize,
    },
    /// Multiple candidates at the selected priority.
    Ambiguous {
        /// The candidate function names.
        candidates: Vec<String>,
    },
}

/// Descriptor storage and its derived, first-declaration-wins ID index.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct TypeTable {
    entries: Vec<TypeDescriptor>,
    #[serde(skip)]
    index: std::sync::OnceLock<TypePositions>,
}

pub(crate) type BoundMethodResult = Result<Option<(FunctionId, Vec<TypeRef>)>, String>;
pub(crate) type ProtocolOwnerResult = Result<Option<(ProtocolId, bool)>, String>;
type ProtocolOwnerLookup<'a> = dyn FnMut(TypeId, Option<&str>, &str, bool) -> ProtocolOwnerResult + 'a;

const TYPE_DENSE_LIMIT: usize = 8192;

#[derive(Debug, Clone, Default)]
struct TypePositions {
    dense: List<u32>,
    by_id: Map<TypeId, usize>,
    // Keep the dispatch cache inside the ID snapshot. A concurrent clone
    // can never observe a dispatch index without its matching positions.
    dispatch: std::sync::OnceLock<TypeLookupIndex>,
}

impl TypePositions {
    #[inline]
    fn get(&self, id: TypeId) -> Option<usize> {
        let idx = id.0 as usize;
        if idx < self.dense.len() {
            let pos = self.dense[idx];
            return (pos != u32::MAX).then_some(pos as usize);
        }
        if self.by_id.is_empty() {
            return None;
        }
        self.by_id.get(&id).copied()
    }

    fn insert_first(&mut self, id: TypeId, position: usize) -> usize {
        let idx = id.0 as usize;
        if idx < TYPE_DENSE_LIMIT && let Ok(pos_u32) = u32::try_from(position) && pos_u32 != u32::MAX {
            if idx >= self.dense.len() {
                self.dense.resize(idx + 1, u32::MAX);
            }
            if self.dense[idx] == u32::MAX {
                self.dense[idx] = pos_u32;
                return position;
            }
            return self.dense[idx] as usize;
        }
        *self.by_id.entry(id).or_insert(position)
    }
}

#[derive(Debug, Clone, Default)]
struct TypeLookupIndex {
    // Keep one position inline. Equal spellings in distinct scopes must
    // still retain every candidate in descriptor order.
    by_name: Map<StringId, SmallVec<[usize; 1]>>,
    // A linked scalar carrier can contain rows from both word declarations.
    word_rows: Map<TypeId, List<(usize, usize)>>,
    structural: HashMap<TypeKind, Vec<TypeId>>,
}

impl TypeLookupIndex {
    fn declared_word(implementation: &crate::types::ProtocolImpl) -> Option<TypeId> {
        use verum_common::well_known_types::type_names::{ISIZE, USIZE};
        let decl = implementation.source_implementation.as_ref()?.declaration_ref().ok()?;
        let verum_ast::decl::ImplKind::Protocol { for_type, .. } = &decl.kind else { return None };
        let verum_ast::ty::TypeKind::Path(path) = &for_type.kind else { return None };
        match path.as_ident()?.as_str() {
            ISIZE => Some(TypeId::WORD_SIGNED),
            USIZE => Some(TypeId::WORD_UNSIGNED),
            _ => None,
        }
    }

    fn insert(&mut self, position: usize, descriptor: &TypeDescriptor, first_id: bool) {
        self.by_name.entry(descriptor.name).or_default().push(position);
        // Build this index before ID deduplication. Before finalization the
        // signed and unsigned declarations can occupy separate descriptors.
        if descriptor.id == TypeId::PTR
            && descriptor.kind == TypeKind::Primitive
            && descriptor.source_declaration.is_none()
        {
            for (row, implementation) in descriptor.protocols.iter().enumerate() {
                if let Some(id) = Self::declared_word(implementation) {
                    self.word_rows.entry(id).or_default().push((position, row));
                }
            }
        }
        if first_id {
            if let Some(kind) = descriptor.structural_method_kind() {
                self.structural.entry(kind).or_default().push(descriptor.id);
            }
        }
    }
}

impl TypeTable {
    fn positions(&self) -> &TypePositions {
        self.index.get_or_init(|| {
            let mut positions = TypePositions::default();
            for (position, descriptor) in self.entries.iter().enumerate() {
                positions.insert_first(descriptor.id, position);
            }
            positions
        })
    }

    fn lookup_index(&self) -> &TypeLookupIndex {
        let positions = self.positions();
        positions.dispatch.get_or_init(|| {
            let mut index = TypeLookupIndex::default();
            for (position, descriptor) in self.entries.iter().enumerate() {
                index.insert(position, descriptor, positions.get(descriptor.id) == Some(position));
            }
            index
        })
    }

    /// Append without discarding an already populated index.
    pub fn push(&mut self, descriptor: TypeDescriptor) {
        if let Some(index) = self.index.get_mut() {
            let position = self.entries.len();
            let first_id = index.insert_first(descriptor.id, position) == position;
            if let Some(dispatch) = index.dispatch.get_mut() {
                dispatch.insert(position, &descriptor, first_id);
            }
        }
        self.entries.push(descriptor);
    }

    /// Insert a descriptor at a builder-selected position. An insertion before
    /// existing entries can change both their positions and first-ID authority.
    pub fn insert(&mut self, position: usize, descriptor: TypeDescriptor) {
        if position == self.entries.len() {
            self.push(descriptor);
        } else {
            self.index.take();
            self.entries.insert(position, descriptor);
        }
    }
}

impl From<Vec<TypeDescriptor>> for TypeTable {
    fn from(entries: Vec<TypeDescriptor>) -> Self {
        Self { entries, index: Default::default() }
    }
}

impl std::ops::Deref for TypeTable {
    type Target = Vec<TypeDescriptor>;

    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

impl std::ops::DerefMut for TypeTable {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.index.take();
        &mut self.entries
    }
}

impl IntoIterator for TypeTable {
    type Item = TypeDescriptor;
    type IntoIter = std::vec::IntoIter<TypeDescriptor>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<'a> IntoIterator for &'a TypeTable {
    type Item = &'a TypeDescriptor;
    type IntoIter = std::slice::Iter<'a, TypeDescriptor>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut TypeTable {
    type Item = &'a mut TypeDescriptor;
    type IntoIter = std::slice::IterMut<'a, TypeDescriptor>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

/// The declaration rows own their derived indexes. Every mutable projection,
/// including indexing and iteration after Arc::make_mut, invalidates them
/// before handing out a borrow. The wire representation is still just rows.
#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct FunctionTable {
    entries: List<FunctionDescriptor>,

    /// Declaration-owned instance methods in this assembled function table.
    #[serde(skip)]
    pub(crate) receiver_method_families: std::sync::OnceLock<crate::receiver_methods::MethodFamilies>,

    /// Function indices grouped by NAME, so a lookup by name does not scan
    /// the whole table.
    ///
    /// Name lookup is the archive's hottest operation: loading a module's
    /// context resolves every referenced symbol by name, and each resolution
    /// walked all `functions`, materialising a `&str` per descriptor to
    /// compare it. With a stdlib archive holding tens of thousands of
    /// functions that is O(symbols × functions) — measured, `mount
    /// collections.List` in a two-line program spent its entire cold second
    /// under `ArchiveCtxCache::apply_lazy_with_types` in
    /// `find_function_by_name`.
    ///
    /// Keyed by the NAME TEXT, not by `StringId`, and that is not a
    /// convenience. `StringTable::get` resolves an id through `id_to_idx`,
    /// so ids are not positional and the SAME text can arrive under more
    /// than one id once modules are merged or remapped. An id-keyed index
    /// therefore silently loses every function whose descriptor carries the
    /// other id — measured, `core/async/stream.vr` went from 0 diagnostics
    /// to 33 that way. Building from `get_string(desc.name)` keeps the
    /// comparison the scan performed.
    ///
    /// Values stay in TABLE ORDER, which is what the tie-break rules rely
    /// on — same-named candidates are ranked by whether they carry a body,
    /// and ties fall to the earliest index.
    ///
    /// `OnceLock` (not `OnceCell`) keeps `Arc<VbcModule>` `Send + Sync`;
    /// skipped from serialize to keep the wire format unchanged — mirrors
    /// `TypeTable` and `StringTable::id_to_idx`.
    #[serde(skip, default)]
    fn_idx_by_name:
        std::sync::OnceLock<std::collections::HashMap<String, smallvec::SmallVec<[u32; 2]>>>,

    /// Indices of every function whose name's LAST SEGMENT is the key,
    /// in table order. Serves the `.name` SUFFIX arm of
    /// [`VbcModule::find_function_by_name`], which was the one half of that
    /// lookup still walking every descriptor — `fn_idx_by_name` had
    /// already replaced the exact arm's scan.
    ///
    /// Why the last segment is the right key: a candidate matches iff
    /// `fname.ends_with(".{name}")`, and `name`'s own last segment
    /// carries no dot, so any such `fname` ends with that same segment
    /// preceded by a dot. Keying on it yields a SUPERSET of the
    /// matches; the arm then applies the identical `ends_with` test
    /// over those candidates in ascending index order, so the sequence
    /// of matches — and therefore the body-ranked tie-break — is the
    /// one the full scan produced.
    ///
    /// `OnceLock` and `#[serde(skip)]` for the same reasons as
    /// `fn_idx_by_name`.
    #[serde(skip, default)]
    fn_idx_by_last_segment:
        std::sync::OnceLock<std::collections::HashMap<String, smallvec::SmallVec<[u32; 2]>>>,
}

impl Clone for FunctionTable {
    fn clone(&self) -> Self {
        // Indexes depend on the assembled module. Rebuild lazily on the copy
        // rather than cloning the maps and then discarding them on mutation.
        self.entries.clone().into()
    }
}

impl From<List<FunctionDescriptor>> for FunctionTable {
    fn from(entries: List<FunctionDescriptor>) -> Self {
        Self { entries, ..Default::default() }
    }
}

impl std::ops::Deref for FunctionTable {
    type Target = List<FunctionDescriptor>;

    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

impl std::ops::DerefMut for FunctionTable {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.fn_idx_by_name.take();
        self.fn_idx_by_last_segment.take();
        self.receiver_method_families.take();
        &mut self.entries
    }
}

impl IntoIterator for FunctionTable {
    type Item = FunctionDescriptor;
    type IntoIter = <List<FunctionDescriptor> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<'a> IntoIterator for &'a FunctionTable {
    type Item = &'a FunctionDescriptor;
    type IntoIter = std::slice::Iter<'a, FunctionDescriptor>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut FunctionTable {
    type Item = &'a mut FunctionDescriptor;
    type IntoIter = std::slice::IterMut<'a, FunctionDescriptor>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

/// A complete VBC module: header, pools (strings/constants/types), function
/// descriptors and their bytecode — the unit produced by codegen, serialized
/// into a `.vbc`/`.vbca` archive and executed by the interpreter.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VbcModule {
    /// Module header.
    pub header: VbcHeader,

    /// Module name.
    pub name: String,

    /// Lexical type and namespace imports for declaration-owned AST carriers.
    /// Keys are declaring modules, then local names. A `None` target records
    /// an ambiguous binding and must never authorize a global-name fallback.
    #[serde(default)]
    pub declaration_type_bindings: verum_common::OrderedMap<
        Text, verum_common::OrderedMap<Text, Option<Text>>,
    >,

    /// String table (deduplicated strings).
    pub strings: StringTable,

    /// Type table.
    pub types: TypeTable,

    /// Function table.
    pub functions: FunctionTable,

    /// Constant pool.
    pub constants: Vec<Constant>,

    /// Raw bytecode (all functions concatenated).
    pub bytecode: Vec<u8>,

    /// Pre-computed specializations.
    pub specializations: Vec<SpecializationEntry>,

    /// Source map for debugging (optional).
    pub source_map: Option<SourceMap>,

    /// Module dependencies.
    pub dependencies: Vec<ModuleDependency>,

    // ========================================================================
    // FFI Support
    // ========================================================================
    /// FFI libraries (native libraries to load).
    pub ffi_libraries: Vec<FfiLibrary>,

    /// FFI symbols (functions/variables to resolve).
    pub ffi_symbols: Vec<FfiSymbol>,

    /// FFI struct layouts (for marshalling).
    pub ffi_layouts: Vec<FfiStructLayout>,

    /// Source directory for resolving relative paths (FFI libraries, etc.).
    /// This is the directory containing the main source file.
    #[serde(default)]
    pub source_dir: Option<String>,

    /// Index into `functions` where user-defined functions WOULD start:
    /// functions before it from the stdlib, functions from it on the
    /// user's.
    ///
    /// UNPRODUCIBLE AS AN INDEX — measured, not assumed. Nothing assigns
    /// it, so it is always `0`; the previous wording also claimed the
    /// `@test` runner uses it to skip stdlib tests, and no reader exists
    /// anywhere in the tree.
    ///
    /// An index can only separate the two groups if they do not
    /// interleave, and they interleave almost completely. Counting
    /// archive-derived functions (`archive_func_name_to_fid`) against
    /// position in `functions`:
    ///
    /// ```text
    /// hello.vr  1979 functions, first_user=0, 1955 interleavings
    /// a script mounting core.io.fs
    ///           22865 functions, first_user=0, 22816 interleavings
    /// ```
    ///
    /// The first function is already the user's and the last
    /// archive-derived one sits at the end, so no index exists. A
    /// producer written from the definition above would compute
    /// `first_user = 0` — correct by that definition and
    /// indistinguishable from the default.
    ///
    /// The need behind it is real: a ONE-LINE script's module carries
    /// 1979 functions, essentially all archive-derived, which is the
    /// 412 KB cache entry T0917 is about. The answer is per-function
    /// ORIGIN — `archive_func_name_to_fid`, which is already populated —
    /// not a boundary index. This field should be removed or redefined
    /// rather than produced (T0921).
    #[serde(default)]
    pub user_function_start: u32,

    // ========================================================================
    // Tensor Metadata: compile-time shape verification and GPU kernel dispatch
    // ========================================================================
    /// Shape annotations for compile-time tensor verification.
    /// Maps instruction IDs to static/symbolic shapes for shape checking.
    #[serde(default)]
    pub shape_metadata: ShapeMetadata,

    /// Device placement hints for CPU/GPU/TPU execution.
    /// Guides the runtime/compiler in device selection.
    #[serde(default)]
    pub device_hints: DeviceHints,

    /// Distribution topology for distributed training.
    /// Mesh topology, sharding specs, and collective operations.
    #[serde(default)]
    pub distribution: DistributionMetadata,

    /// Autodiff graph for gradient computation.
    /// Forward→backward mapping, checkpoints, tape structure.
    #[serde(default)]
    pub autodiff_graph: AutodiffGraph,

    /// MLIR lowering hints for optimization.
    /// Fusion groups, target-specific optimizations.
    #[serde(default)]
    pub mlir_hints: MlirHints,

    // ========================================================================
    // Global Constructors/Destructors
    // ========================================================================
    /// Global constructor entries: (function_id, priority).
    /// These functions run before main() in priority order (lower = first).
    /// Used for static variable initialization.
    #[serde(default)]
    pub global_ctors: Vec<(FunctionId, u32)>,

    /// Global destructor entries: (function_id, priority).
    /// These functions run after main() returns, in priority order.
    #[serde(default)]
    pub global_dtors: Vec<(FunctionId, u32)>,

    // ========================================================================
    // Context System
    // ========================================================================
    /// Context name table: maps ContextRef(id) → StringId for name resolution.
    /// Enables metadata builders to recover context names from opaque ContextRef IDs.
    #[serde(default)]
    pub context_names: Vec<StringId>,

    // ========================================================================
    // Field Layout Metadata (for correct GetF/SetF field index resolution)
    // ========================================================================
    /// Maps global interned field ID → field name.
    /// Allows LLVM lowering to reverse-lookup field names from VBC GetF/SetF instructions.
    #[serde(default)]
    pub field_id_to_name: Vec<String>,

    /// Maps type name → ordered list of field names.
    /// Used by LLVM lowering to remap global field IDs to positional indices.
    #[serde(default)]
    pub type_field_layouts: std::collections::HashMap<String, Vec<String>>,

    // ========================================================================
    // Precompiled-stdlib archive extensions (Phase 3 of #precompile-stdlib).
    //
    // Single universal archive holds every platform's variants of cfg-
    // conditional functions. The runtime / AOT loader builds a CfgKey
    // from the active target triple and selects per-function variants
    // through `function_variants`. Functions absent from
    // `function_variants` are universal — `bytecode_offset/length` on
    // their `FunctionDescriptor` is the only body, used regardless of
    // target.
    // ========================================================================
    /// Deduplicated cfg-key table — referenced by `VbcVariant::cfg_key_id`.
    ///
    /// RESERVED, NOT YET PRODUCED. The serialiser writes it, the reader
    /// restores it and the linker copies it between modules, but nothing
    /// creates one: the pass that would is `precompile.rs`'s "Phase-4b
    /// post-pass (deferred)", which is not implemented. So this is
    /// always empty — including for a module that DOES have
    /// target-conditional functions, which the previous wording
    /// ("empty when the module has no target-conditional functions")
    /// read as a statement about the module rather than about the pass
    /// (T0921).
    #[serde(default)]
    pub cfg_keys: Vec<crate::cfg_key::CfgKey>,

    /// Per-function variant tables — sparse list, only target-conditional
    /// functions appear. The loader would pick the first variant whose
    /// `cfg_key_id` matches the active triple's CfgKey and override the
    /// FunctionDescriptor's bytecode_offset/bytecode_length.
    ///
    /// RESERVED, NOT YET PRODUCED — same deferred Phase-4b pass as
    /// `cfg_keys`. The table is always empty, so no variant is ever
    /// picked; per-target function bodies are resolved at bake time by
    /// excluding non-matching `@cfg` branches instead. `serialize.rs`
    /// calls this "the one with teeth" and gates a trailing record on it
    /// being non-empty, which it never is (T0921).
    #[serde(default)]
    pub function_variants: Vec<FunctionVariantSet>,

    /// Theorem / axiom / lemma / corollary / tactic table. Items here
    /// are the proof-layer-only artefacts the precompile-stdlib epic
    /// keeps separate from runtime function bodies — they're only
    /// loaded by `--verify formal`, audit, and replay tooling.
    #[serde(default)]
    pub theorems: Vec<TheoremEntry>,

    /// `@framework(name, citation)` provenance edges and
    /// `@framework_translate(src, tgt, citation)` bridge edges.
    /// Loaded eagerly because the table is small (~1 KB).
    ///
    /// RESERVED, NOT YET PRODUCED — the deferred Phase-4b pass again.
    /// The previous wording said audit tooling "consults it on every
    /// invocation"; no consumer exists, and if one did it would read an
    /// empty table on every invocation, which is a green audit rather
    /// than an audit (T0921).
    #[serde(default)]
    pub framework_provenance: FrameworkProvenance,

    /// Discharge receipts for refinement obligations and theorems.
    /// Each entry is a content-hash pointer into the per-binary
    /// cert-store (`~/.verum/cert-store/<hash>`); the body of the
    /// proof is never inlined into the archive — only its hash plus
    /// the kernel rule that produced it.
    #[serde(default)]
    pub discharge_receipts: Vec<DischargeReceipt>,
    /// Cross-module call name table: maps every `FunctionId` that this
    /// module's bytecode references via `Call` / `CallG` / `TailCall` /
    /// `NewClosure` / `Spawn` / `GenCreate` but whose body lives in
    /// *another* archive module, to its qualified function name. The
    /// archive loader (`crates/verum_compiler/src/archive_ctx_loader.rs`)
    /// merges this table into `archive_id_to_name` so the per-module
    /// remap's Tier-2 name-based fallback resolves cross-module callees
    /// without each external reference paying the cost of a full
    /// FunctionDescriptor stub.
    ///
    /// Carries `(XMOD-band FunctionId, qualified-name StringId)` for
    /// plain cross-module references (see [`XMOD_CALL_ID_BAND_BASE`])
    /// and `(stage-stub FunctionId, name)` for stage-1/2/3 stub
    /// references.  Empty when the module has no cross-module
    /// references (e.g. tiny user scripts that import nothing).
    #[serde(default)]
    pub external_function_names: Vec<(FunctionId, StringId)>,

    /// **CROSS-MODULE-CALL-STRINGID (T0144)** — carried-fact band
    /// resolution: `band/stub FunctionId → concrete merged-table
    /// FunctionId`, computed ONCE per assembled module by
    /// [`Self::resolve_external_bands`] and consulted FIRST by every
    /// consumer (Tier-0 Call dispatch, AOT band-id lowering) before
    /// any per-consumer name chase. NOT serialized: the map is a fact
    /// about the FINAL merged function table, not about the wire
    /// module (the same archive merges into different user tables).
    ///
    /// Bytecode is deliberately NOT rewritten — band-id varints are
    /// wider than concrete ids and re-encoding would shift every
    /// branch offset (the envelope-pc lesson); a lookup table keeps
    /// the id spaces disjoint and the resolution single-sourced.
    #[serde(skip)]
    pub resolved_band_map: std::collections::HashMap<u32, FunctionId>,

    /// **T0106 — resolved protocol dispatch** (carried-fact, twin of
    /// [`Self::resolved_band_map`]): `(concrete TypeId, bare-method
    /// StringId) → concrete FunctionId`, computed ONCE per assembled
    /// module by [`Self::resolve_protocol_dispatch`] and consulted
    /// FIRST by both tiers when dispatching a method on a `dyn P`
    /// carrier whose static type erased the concrete implementor.
    ///
    /// Codegen strips `Heap<dyn P>`/`Shared<dyn P>` to the wrapper
    /// spellings `Heap.m`/`Shared.m`, destroying the dyn fact: Tier-0
    /// then panics (`FunctionNotFound`) and Tier-1 silently zeroes the
    /// default arm — the two tiers miss in OPPOSITE directions. This
    /// map restores the fact at the ONE point it survives: the runtime
    /// receiver's concrete TypeId. Both tiers peel the carrier cell,
    /// read the concrete tid, and look up `(tid, method)` here before
    /// any name chase; an AOT miss traps LOUDLY instead of zeroing.
    ///
    /// NOT serialized: like the band map it is a fact about the FINAL
    /// merged table, not the wire module.
    #[serde(skip)]
    pub resolved_protocol_dispatch: std::collections::HashMap<(u32, u32), FunctionId>,

    /// Cached `StringId` of `"clone"` populated by [`Self::resolve_protocol_dispatch`]
    /// so bare `clone` dispatch on non-builtin heap records is a single O(1) hash lookup
    /// without scanning the type or string table (T1490).
    #[serde(skip)]
    pub(crate) clone_method_sid: verum_common::Maybe<StringId>,

    /// Collision evidence for this program's complete, linked type keys.
    #[serde(skip)]
    pub(crate) type_identities: crate::type_identity::TypeIdentityScope,

    /// Mount-rename alias table — Phase 1 of task #11 fundamental fix
    /// (see `task11-mount-alias-aot-fix spec`).
    ///
    /// Each entry records a `mount X.{NAME as ALIAS}` rename that the
    /// module declared via a top-level `MountDecl`.  At precompile time
    /// `register_import_aliases` resolves `X.NAME` to its canonical
    /// FunctionId; this table preserves the `ALIAS → FunctionId` pair
    /// across the archive boundary so the user-side AOT loader can
    /// re-establish the alias in `ctx.functions` before re-compiling
    /// any function body from this module.
    ///
    /// Carries `(alias-name StringId, canonical-FunctionId)`.  Empty
    /// when the module declares no mount-rename aliases.  Loader-side
    /// consumer: `crates/verum_compiler/src/archive_ctx_loader.rs::
    /// apply_lazy_with_types` (planned).
    #[serde(default)]
    /// (alias name, best-effort archive-local fid, RESOLVED TARGET
    /// canonical key).  The target key is the load-time authority
    /// (REEXPORT-QUALIFIED-KEY-1): archive fids are renumbered
    /// per-entry at serialization, so an alias whose target lives in a
    /// DIFFERENT entry (every cross-subtree re-export) is unmappable
    /// by fid alone.
    pub mount_aliases: Vec<(StringId, FunctionId, StringId)>,

    /// Compiler-supplied, digest-bound typed execution facts (`VBTF v1`, T6604).
    /// Carried across VBC/VEX1 wire serialization when [`VbcFlags::HAS_TYPED_FACTS`]
    /// is set and verified fail-closed by [`crate::validate::Validator`].
    #[serde(skip)]
    pub typed_facts: crate::typed_facts::TypedExecutionFacts,
}

impl Default for VbcModule {
    fn default() -> Self {
        Self::new(String::new())
    }
}

impl VbcModule {
    /// Canonical raw-`ctx_type` → dense-slot map (CTX-STORE-AUTHORITY-1).
    ///
    /// The SINGLE source of the context slot numbering shared by both
    /// tiers: the Tier-1 LLVM lowering (`FunctionContext::ctx_dense_slot`
    /// in `verum_codegen`) and the Tier-0 interpreter
    /// (`InterpreterState::ctx_dense_slot`) both derive the slot for a
    /// given context type from THIS map, so `provide` on one tier and
    /// `get` / the user-callable `ctx_get(slot)` surface on the other
    /// agree on the slot.
    ///
    /// VBC `ctx_type` operands are raw string-table ids (empirically
    /// ≥ 256 under the baked stdlib), while the TLS / bindings slot table
    /// only holds `0..CTX_SLOT_COUNT`. Lexical ids, then distinct remaining handler names,
    /// are numbered in ascending order within each group from [`CTX_DYNAMIC_SLOT_BASE`], keeping
    /// compiler-assigned dynamic slots above the statically-allocated
    /// stdlib region.
    ///
    /// Derivation is representation-agnostic: it scans decoded
    /// [`FunctionDescriptor::instructions`] when present (the codegen
    /// path), else decodes that function’s range in [`Self::bytecode`].
    /// Raw instruction streams without descriptors are also supported.
    /// Because the numbering depends solely on the *set* of context-type
    /// ids, both representations of the same module yield an identical
    /// map. Ids beyond the dynamic slot capacity are dropped (the caller
    /// turns an out-of-range lookup into a loud error, never a silent
    /// wrap).
    pub fn ctx_dense_slot_map(&self) -> HashMap<u32, u32> {
        let mut ids = ContextIds::default();
        for function in &self.functions {
            if let Some(body) = &function.instructions {
                ids.append(body);
            } else if let Some(bytes) = self.bytecode.get(function.bytecode_offset as usize..)
                .and_then(|bytes| bytes.get(..function.bytecode_length as usize))
                && let Ok(body) = crate::bytecode::decode_instructions(bytes)
            {
                ids.append(&body);
            }
        }
        if self.functions.is_empty()
            && let Ok(body) = crate::bytecode::decode_instructions(&self.bytecode)
        {
            ids.append(&body);
        }
        ids.slots()
    }

    /// Creates a new empty module.
    ///
    /// The module name is automatically interned in the string table.
    pub fn new(name: String) -> Self {
        let mut strings = StringTable::new();
        // Offset zero belongs to StringId::EMPTY, never to a module name.
        let module_name = strings.intern(&name);

        Self {
            header: VbcHeader { module_name_offset: module_name.0, ..VbcHeader::new() },
            name,
            declaration_type_bindings: Default::default(),
            strings,
            types: TypeTable::default(),
            functions: FunctionTable::default(),
            constants: Vec::new(),
            bytecode: Vec::new(),
            specializations: Vec::new(),
            source_map: None,
            dependencies: Vec::new(),
            ffi_libraries: Vec::new(),
            ffi_symbols: Vec::new(),
            ffi_layouts: Vec::new(),
            source_dir: None,
            // Tensor metadata (defaults)
            shape_metadata: ShapeMetadata::default(),
            device_hints: DeviceHints::default(),
            distribution: DistributionMetadata::default(),
            autodiff_graph: AutodiffGraph::default(),
            mlir_hints: MlirHints::default(),
            // Global constructors/destructors
            global_ctors: Vec::new(),
            global_dtors: Vec::new(),
            // Context name table
            context_names: Vec::new(),
            // Field layout metadata
            field_id_to_name: Vec::new(),
            type_field_layouts: std::collections::HashMap::new(),
            // User function start (defaults to 0 = all functions are user code)
            user_function_start: 0,
            // Phase 3 (precompile-stdlib epic) — empty by default; only
            // populated when the module is built by precompile-stdlib /
            // precompile-cog or merged from a `.vbca` archive.
            cfg_keys: Vec::new(),
            function_variants: Vec::new(),
            theorems: Vec::new(),
            framework_provenance: FrameworkProvenance::default(),
            discharge_receipts: Vec::new(),
            external_function_names: Vec::new(),
            resolved_band_map: std::collections::HashMap::new(),
            resolved_protocol_dispatch: std::collections::HashMap::new(),
            clone_method_sid: verum_common::Maybe::None,
            type_identities: Default::default(),
            mount_aliases: Vec::new(),
            typed_facts: crate::typed_facts::TypedExecutionFacts::new(),
        }
    }

    /// Resolve the bytecode region for `function_id` against the active
    /// target `cfg`. Universal functions (no entry in
    /// `function_variants`) return their descriptor's `bytecode_offset`
    /// + `bytecode_length` directly. Multi-variant functions consult
    /// the variant table; the first variant whose `cfg_key_id` matches
    /// `cfg` wins.
    ///
    /// Returns `None` when the function exists but no variant matches
    /// the active target — the loader treats this as "function elided
    /// for this target" and surfaces a typed `FunctionNotFound` if a
    /// caller tries to dispatch it.
    pub fn resolve_bytecode_region(
        &self,
        function_id: FunctionId,
        cfg: &crate::cfg_key::CfgKey,
    ) -> Option<(u32, u32)> {
        let desc = self.functions.get(function_id.0 as usize)?;
        // Fast path: not in variant table → universal.
        let Some(set) = self
            .function_variants
            .iter()
            .find(|s| s.function_id == function_id)
        else {
            return Some((desc.bytecode_offset, desc.bytecode_length));
        };
        // Multi-variant: pick first matching cfg.
        for variant in &set.variants {
            let key = self.cfg_keys.get(variant.cfg_key_id as usize)?;
            if key.matches(cfg) {
                return Some((variant.bytecode_offset, variant.bytecode_length));
            }
        }
        // No matching variant — function elided for this target.
        None
    }

    /// Adds a string to the string table, returning its ID.
    pub fn intern_string(&mut self, s: &str) -> StringId {
        self.strings.intern(s)
    }

    /// Check the declared ABI, never a parameter name or a formatted type.
    /// Archive import relocates the source List record, while a standalone
    /// module can use the canonical value-slot collection directly.
    fn accepts_program_arguments(&self, function: &FunctionDescriptor) -> bool {
        let [parameter] = function.params.as_slice() else {
            return function.params.is_empty();
        };
        let TypeRef::Instantiated { base, args } = &parameter.type_ref else {
            return false;
        };
        if !matches!(args.as_slice(), [TypeRef::Concrete(TypeId::TEXT)])
            || !function.type_params.is_empty()
            || function.is_generic
            || function.is_generator
            || !function.contexts.is_empty()
        {
            return false;
        }
        self.is_list_declaration(*base)
    }

    /// Match the built-in List or the exact relocated core declaration.
    /// When a descriptor exists its owner takes precedence over its number.
    pub fn is_list_declaration(&self, base: TypeId) -> bool {
        use verum_common::well_known_types::WellKnownType;

        let Some(record) = self.get_type(base) else {
            return base == TypeId::LIST;
        };
        let (Some(name), Some(owner)) = (
            self.get_string(record.name),
            record.origin_module.and_then(|id| self.get_string(id)),
        ) else {
            return false;
        };
        record.id == base
            && record.kind == TypeKind::Record
            && record.type_params.len() == 1
            && WellKnownType::from_declaration(name, owner) == Some(WellKnownType::List)
    }

    /// Both tiers and VEX1 pruning must agree on the eligible declarations.
    /// A method such as `core.runtime.env.EnvTaskId.main` takes a receiver,
    /// and a platform shim such as `darwin_entry.main(argc, argv)` has the
    /// wrong ABI, even though both have an entry-like name.
    pub(crate) fn entry_candidate(
        &self,
        function: &FunctionDescriptor,
        expected: Option<&str>,
    ) -> Option<EntryCandidate<'_>> {
        let name = self.get_string(function.name)?;
        if function.is_method() || expected.is_some_and(|entry| entry != name) {
            return None;
        }
        let candidate = if expected.is_none()
            && (name == "__verum_script_main" || name.ends_with(".__verum_script_main"))
        {
            EntryCandidate::Script
        } else if name == "main" {
            EntryCandidate::Bare
        } else if expected.is_some() || name.ends_with(".main") {
            EntryCandidate::Named(name)
        } else {
            return None;
        };
        self.accepts_program_arguments(function).then_some(candidate)
    }

    /// Both tiers prefer a script wrapper, then a bare `main`, then
    /// the unique module-qualified `*.main`. Ambiguity is
    /// surfaced, never resolved by luck: before this rule existed the
    /// interpreter said "No main function found" while AOT linked a
    /// binary whose runtime shim silently exited 1 — a tier-identity
    /// violation on the very first program a newcomer writes with a
    /// module header.
    pub fn entry_main(&self) -> EntryMain {
        self.entry_main_for(None)
    }

    /// An explicit source entry can also be a named test runner. Only
    /// implicit discovery requires the conventional main spelling. Both
    /// paths require the application ABI and reject duplicate candidates.
    /// Script modules synthesize `__verum_script_main`; both Tier 0 and
    /// Tier 1 select it by this single rule.
    pub fn entry_main_for(&self, expected: Option<&str>) -> EntryMain {
        let mut script_all: Vec<usize> = Vec::new();
        let mut bare_all: Vec<usize> = Vec::new();
        let mut qualified: Vec<(usize, String)> = Vec::new();
        for (idx, func) in self.functions.iter().enumerate() {
            match self.entry_candidate(func, expected) {
                Some(EntryCandidate::Script) => script_all.push(idx),
                Some(EntryCandidate::Bare) => {
                    // Count every bare main. Without a module header different
                    // files may declare the same name. Never run the last one
                    // by registration order (T0979).
                    bare_all.push(idx);
                }
                Some(EntryCandidate::Named(name)) => qualified.push((idx, name.to_string())),
                None => {}
            }
        }
        if script_all.len() > 1 {
            return EntryMain::Ambiguous {
                candidates: script_all
                    .iter()
                    .map(|idx| {
                        let name = self
                            .get_string(self.functions[*idx].name)
                            .unwrap_or("__verum_script_main");
                        format!("{name} (function #{idx})")
                    })
                    .collect(),
            };
        }
        if let Some(&idx) = script_all.first() {
            return EntryMain::Unique { index: idx };
        }
        if bare_all.len() > 1 {
            return EntryMain::Ambiguous {
                candidates: bare_all
                    .iter()
                    .map(|idx| format!("main (function #{idx})"))
                    .collect(),
            };
        }
        if let Some(&idx) = bare_all.first() {
            return EntryMain::Unique { index: idx };
        }
        match qualified.len() {
            0 => EntryMain::None,
            1 => EntryMain::Unique {
                index: qualified[0].0,
            },
            _ => EntryMain::Ambiguous {
                candidates: qualified.into_iter().map(|(_, n)| n).collect(),
            },
        }
    }

    /// Compact a compiled script for interpreter replay. This is still a
    /// validated module. A protocol implementation needs its source telescope,
    /// and a structural context call needs the operation catalogue and the
    /// provider signature. Callable identities also refer to lexical parents
    /// and to the module's nominal type bindings. Method dispatch checks the
    /// implementation scope in the source definition identity. The verifier
    /// also matches a structural provider's source span to its receiver's
    /// inherent implementation. Preserve the type descriptors as a unit,
    /// including for dynamically selected declarations.
    pub fn strip_compile_only_metadata(&mut self) {
        for function in &mut self.functions {
            function.register_type_hints.clear();
            if function.source_signature.is_none() {
                function.optimization_hints.is_pure = false;
            }
        }
        self.theorems.clear();
        self.discharge_receipts.clear();
    }

    /// Gets a string by ID.
    pub fn get_string(&self, id: StringId) -> Option<&str> {
        self.strings.get(id)
    }

    /// Adds a type descriptor.
    pub fn add_type(&mut self, desc: TypeDescriptor) -> TypeId {
        let id = TypeId(self.types.len() as u32 + TypeId::FIRST_USER);
        self.types.push(desc);
        id
    }

    /// The first descriptor declaring this ID. Descriptor IDs may be sparse,
    /// duplicated, or in the builtin range, and are never vector positions.
    pub fn type_index_by_id(&self, id: TypeId) -> Option<usize> {
        self.types.positions().get(id)
    }

    /// The decoded tables are complete. ID-only checks should not allocate
    /// name, protocol or structural dispatch indexes. Builders still use
    /// linear reads after mutation until they explicitly prepare a lookup.
    pub(crate) fn prepare_decoded_ids(&self) {
        // Amortize hashing over repeated lookups. A large, unused descriptor
        // section or just one receiver does not justify a positions map.
        const MIN_TYPES: usize = 64;
        const MIN_RECEIVERS: usize = 32;
        if self.types.len() < MIN_TYPES || self.functions.len() < MIN_RECEIVERS {
            return;
        }
        let mut receivers = self.functions.iter().filter(|f| f.parent_type.is_some());
        if receivers.nth(MIN_RECEIVERS - 1).is_some() {
            self.types.positions();
        }
    }

    /// Activates indexed reads for immutable VM modules. A builder that later
    /// edits the descriptors automatically returns to ordinary linear reads.
    pub(crate) fn prepare_type_lookups(&self) {
        self.types.lookup_index();
    }

    /// Gets the first descriptor by ID, including IDs in the builtin range.
    pub fn get_type(&self, id: TypeId) -> Option<&TypeDescriptor> {
        if let Some(index) = self.types.index.get() {
            return index.get(id).map(|position| &self.types[position]);
        }
        self.types.iter().find(|desc| desc.id == id)
    }

    /// All spellings that can contribute to this qualified name are suffixes
    /// of its written path. Resolve each candidate against its actual owner.
    pub(crate) fn qualified_declaration_id(&self, qualified: &str) -> Option<Option<TypeId>> {
        let index = self.types.lookup_index();
        let mut selected = None;
        let suffixes = std::iter::once(qualified)
            .chain(qualified.match_indices('.').map(|(i, _)| &qualified[i + 1..]));
        for name in suffixes {
            let Some(positions) = self.strings.lookup(name).and_then(|id| index.by_name.get(&id)) else {
                continue;
            };
            for &position in positions {
                let ty = &self.types[position];
                let Ok(origin) = declaration_origin(&self.name, ty.origin_module, |id| self.get_string(id)) else {
                    return Some(None);
                };
                if qualify_module_name(origin, name) != qualified { continue; }
                let id = ty.canonical_record_type_id(name, Some(origin))
                    .or_else(|| ty.canonical_scalar_type_id(name)).unwrap_or(ty.id);
                if selected.replace(id).is_some_and(|previous| previous != id) { return Some(None); }
            }
        }
        selected.map(Some)
    }

    /// Gets the name of a type by its TypeId.
    /// Returns None for builtin types or if the type is not found.
    pub fn get_type_name(&self, id: TypeId) -> Option<String> {
        if let Some(desc) = self.get_type(id) {
            self.get_string(desc.name).map(|s| s.to_string())
        } else {
            None
        }
    }

    /// Renders a `TypeRef` as a human-readable string.
    ///
    /// Handles all Verum type constructs including generics, references,
    /// function types, tuples, and CBGR tiers.
    ///
    /// # Examples
    /// - `TypeRef::Concrete(TypeId::INT)` → `"Int"`
    /// - `Instantiated { base: List, args: [INT] }` → `"List<Int>"`
    /// - `Function { params: [INT, TEXT], return_type: BOOL }` → `"fn(Int, Text) -> Bool"`
    /// - `Reference { inner: TEXT, mutability: Mutable, tier: Tier1 }` → `"&mut checked Text"`
    pub fn display_type_ref(&self, tr: &TypeRef) -> String {
        match tr {
            TypeRef::Concrete(tid) => self.display_type_id(*tid),
            TypeRef::Generic(p) => format!("T{}", p.0),
            TypeRef::Instantiated { base, args } => {
                let base_name = self.display_type_id(*base);
                let args_str: Vec<String> = args.iter().map(|a| self.display_type_ref(a)).collect();
                format!("{}<{}>", base_name, args_str.join(", "))
            }
            TypeRef::Function { is_async,
                params,
                return_type,
                ..
            } => {
                let params_str: Vec<String> =
                    params.iter().map(|p| self.display_type_ref(p)).collect();
                format!(
                    "{}fn({}) -> {}",
                if *is_async { "async " } else { "" },
                    params_str.join(", "),
                    self.display_type_ref(return_type)
                )
            }
            TypeRef::Rank2Function { is_async,
                type_param_count,
                params,
                return_type,
                ..
            } => {
                let params_str: Vec<String> =
                    params.iter().map(|p| self.display_type_ref(p)).collect();
                format!(
                    "{}fn<{}>({}) -> {}",
                if *is_async { "async " } else { "" },
                    type_param_count,
                    params_str.join(", "),
                    self.display_type_ref(return_type)
                )
            }
            TypeRef::Reference {
                inner,
                mutability,
                tier,
            } => {
                let m = match mutability {
                    Mutability::Immutable => "&",
                    Mutability::Mutable => "&mut ",
                };
                let t = match tier {
                    CbgrTier::Tier0 => "",
                    CbgrTier::Tier1 => "checked ",
                    CbgrTier::Tier2 => "unsafe ",
                };
                format!("{}{}{}", m, t, self.display_type_ref(inner))
            }
            TypeRef::Tuple(elems) => {
                let s: Vec<String> = elems.iter().map(|e| self.display_type_ref(e)).collect();
                format!("({})", s.join(", "))
            }
            TypeRef::Array { element, length } => {
                format!("[{}; {}]", self.display_type_ref(element), length)
            }
            TypeRef::Slice(inner) => {
                format!("[{}]", self.display_type_ref(inner))
            }
            TypeRef::AssociatedProjection { base, qualifier, assoc, args } => {
            let render = |ty: &TypeRef| self.display_type_ref(ty);
            let suffix = |arguments: &[TypeRef]| if arguments.is_empty() { String::new() }
                else { format!("<{}>", arguments.iter().map(render).collect::<Vec<_>>().join(", ")) };
            let base = if let Some(application) = qualifier {
                format!("<{} as {}{}>", render(base), self.display_type_id(TypeId(application.protocol.0)), suffix(&application.args))
            } else { render(base) };
            format!("{base}.{assoc}{}", suffix(args))
        }
            TypeRef::Dynamic(object) => self.display_dynamic_protocol(object),
            // Const-generic VALUE argument renders as its literal —
            // `StackAllocator<256>` round-trips as written.
            TypeRef::ConstValue(v) => v.to_string(),
            TypeRef::ConstSequence(values) => values.to_string(),
            TypeRef::RecordFieldProjection { owner, ordinal } =>
                format!("<record-field {}#{ordinal}>", self.display_type_id(*owner)),
        }
    }

    fn display_dynamic_protocol(&self, object: &crate::types::DynamicProtocolType) -> String {
        let render = |application: &crate::types::ProtocolApplication| {
            let name = self.display_type_id(TypeId(application.protocol.0));
            let mut arguments: verum_common::List<String> = application
                .args
                .iter()
                .map(|argument| self.display_type_ref(argument))
                .collect();
            arguments.extend(
                object
                    .bindings
                    .iter()
                    .filter(|binding| &binding.owner == application)
                    .map(|binding| {
                        format!(
                            "{} = {}",
                            binding.member,
                            self.display_type_ref(&binding.value)
                        )
                    }),
            );
            if arguments.is_empty() {
                name
            } else {
                format!("{name}<{}>", arguments.join(", "))
            }
        };
        format!(
            "dyn {}",
            object
                .bounds
                .iter()
                .map(render)
                .collect::<verum_common::List<_>>()
                .join(" + ")
        )
    }

    /// Renders a `TypeId` as a human-readable string.
    pub fn display_type_id(&self, tid: TypeId) -> String {
        match tid {
            TypeId::UNIT => "()".into(),
            TypeId::BOOL => "Bool".into(),
            TypeId::INT => "Int".into(),
            TypeId::FLOAT => "Float".into(),
            TypeId::TEXT => "Text".into(),
            TypeId::NEVER => "Never".into(),
            TypeId::U8 => "U8".into(),
            TypeId::U16 => "U16".into(),
            TypeId::U32 => "U32".into(),
            TypeId::U64 => "U64".into(),
            TypeId::I8 => "I8".into(),
            TypeId::I16 => "I16".into(),
            TypeId::I32 => "I32".into(),
            TypeId::F32 => "F32".into(),
            TypeId::WORD_SIGNED => "ISize".into(),
            TypeId::WORD_UNSIGNED => "USize".into(),
            TypeId::PTR => "Ptr".into(),
            TypeId::LIST => "List".into(),
            TypeId::MAP => "Map".into(),
            TypeId::SET => "Set".into(),
            TypeId::MAYBE => "Maybe".into(),
            TypeId::RESULT => "Result".into(),
            TypeId::DEQUE => "Deque".into(),
            TypeId::CHANNEL => "Channel".into(),
            _ => self
                .get_type_name(tid)
                .unwrap_or_else(|| format!("type#{}", tid.0)),
        }
    }

    /// Gets the field count of a type by its TypeId.
    pub fn get_type_field_count(&self, id: TypeId) -> Option<u32> {
        self.get_type(id).map(|desc| desc.fields.len() as u32)
    }

    /// Authoritative field-layout contract for `Opcode::NewG` (`0x61`) shared
    /// across validation, Tier-0 interpretation, and Tier-1 LLVM lowering (T6748).
    ///
    /// Rejects `TypeId::TEXT`, undeclared types, non-record/newtype/unit kinds,
    /// and any mismatch between operand `type_arg_count` and declared
    /// `type_params.len()`. Never guesses a field count and never derives field
    /// layout from `type_arg_count`.
    pub fn resolve_new_generic_layout(
        &self,
        id: TypeId,
        type_arg_count: usize,
    ) -> Result<usize, &'static str> {
        if id == TypeId::TEXT {
            return Err("Text storage must be constructed by its owning intrinsic");
        }
        let Some(desc) = self.get_type(id) else {
            return Err("NewG requires a declared type descriptor");
        };
        if !matches!(
            desc.kind,
            crate::types::TypeKind::Record
                | crate::types::TypeKind::Newtype
                | crate::types::TypeKind::Unit
        ) {
            return Err("NewG requires a constructible record, newtype, or unit descriptor");
        }
        if desc.type_params.len() != type_arg_count {
            return Err("NewG type-argument count does not match declared type parameters");
        }
        Ok(desc.fields.len())
    }

    /// Adds a function descriptor.
    pub fn add_function(&mut self, desc: FunctionDescriptor) -> FunctionId {
        self.functions.receiver_method_families.take();
        let id = FunctionId(self.functions.len() as u32);
        // Keep the by-name index coherent when it is already materialised,
        // mirroring `add_type`. Appending preserves table order, which the
        // tie-break in `find_function_by_name` depends on.
        if let Some(m) = self.functions.fn_idx_by_name.get_mut()
            && let Some(n) = self.strings.get(desc.name)
        {
            m.entry(n.to_string()).or_default().push(id.0);
        }
        // The same coherence obligation for the last-segment index. A
        // materialised index that a later `add_function` does not
        // update answers a subset, which is the silent half of a wrong
        // answer — the exact-name index above carries this line for the
        // same reason.
        if let Some(m) = self.functions.fn_idx_by_last_segment.get_mut()
            && let Some(n) = self.strings.get(desc.name)
        {
            m.entry(Self::last_segment(n).to_string())
                .or_default()
                .push(id.0);
        }
        self.functions.entries.push(desc);
        id
    }

    /// Indices of every function carrying `name`, in table order.
    ///
    /// Empty when the name is not interned in this module at all, which is
    /// the common case for a miss and costs one hash lookup rather than a
    /// full scan.
    pub(crate) fn function_indices_named(&self, name: &str) -> &[u32] {
        let map = self.functions.fn_idx_by_name.get_or_init(|| {
            let mut m: std::collections::HashMap<String, smallvec::SmallVec<[u32; 2]>> =
                std::collections::HashMap::with_capacity(self.functions.len());
            for (idx, desc) in self.functions.iter().enumerate() {
                if let Some(n) = self.get_string(desc.name) {
                    m.entry(n.to_string()).or_default().push(idx as u32);
                }
            }
            m
        });
        map.get(name).map(|v| v.as_slice()).unwrap_or(&[])
    }

    /// The part of a dotted name after its final `.` — the whole string
    /// when there is none.
    #[inline]
    pub(crate) fn last_segment(name: &str) -> &str {
        match name.rfind('.') {
            Some(i) => &name[i + 1..],
            None => name,
        }
    }

    /// Indices of every function whose name's last segment is `seg`, in
    /// table order. The candidate set for the `.name` suffix arm of
    /// [`Self::find_function_by_name`]; see `fn_idx_by_last_segment`
    /// for why this superset is the right one to filter.
    pub(crate) fn function_indices_by_last_segment(&self, seg: &str) -> &[u32] {
        let map = self.functions.fn_idx_by_last_segment.get_or_init(|| {
            let mut m: std::collections::HashMap<String, smallvec::SmallVec<[u32; 2]>> =
                std::collections::HashMap::with_capacity(self.functions.len());
            for (idx, desc) in self.functions.iter().enumerate() {
                if let Some(n) = self.get_string(desc.name) {
                    m.entry(Self::last_segment(n).to_string())
                        .or_default()
                        .push(idx as u32);
                }
            }
            m
        });
        map.get(seg).map(|v| v.as_slice()).unwrap_or(&[])
    }

    /// Declarations with this exact spelling, in their original table order.
    pub(crate) fn functions_named<'m>(
        &'m self,
        name: &str,
    ) -> impl Iterator<Item = (FunctionId, &'m FunctionDescriptor)> + 'm {
        self.function_indices_named(name)
            .iter()
            .map(|&slot| (FunctionId(slot), &self.functions[slot as usize]))
    }

    /// Match the complete spelling or a suffix starting at a namespace boundary.
    /// The index only narrows candidates; every matching overload is retained.
    pub(crate) fn functions_with_suffix<'m>(
        &'m self,
        suffix: &'m str,
    ) -> impl Iterator<Item = (FunctionId, &'m FunctionDescriptor, &'m str)> + 'm {
        self.function_indices_by_last_segment(Self::last_segment(suffix))
            .iter()
            .filter_map(move |&slot| {
                let function = &self.functions[slot as usize];
                let name = self.get_string(function.name)?;
                let prefix = name.strip_suffix(suffix)?;
                (prefix.is_empty() || prefix.ends_with('.')).then_some((
                    FunctionId(slot),
                    function,
                    name,
                ))
            })
    }

    /// Gets a function descriptor by ID.
    pub fn get_function(&self, id: FunctionId) -> Option<&FunctionDescriptor> {
        self.functions.get(id.0 as usize)
    }

    /// Resolve a function-relative bytecode PC to its exact recorded instruction.
    /// Sparse, contradictory or invalid debug data carries no source attribution.
    pub fn instruction_source(&self, id: FunctionId, pc: u32) -> Option<(&str, u32, u16)> {
        let function = self.get_function(id)?;
        if function.id != id || pc >= function.bytecode_length {
            return None;
        }
        let offset = function.bytecode_offset.checked_add(pc)?;
        let map = self.source_map.as_ref()?;
        let mut matches = map.entries.iter().filter(|entry| entry.bytecode_offset == offset);
        let entry = matches.next()?;
        let position = (entry.file_idx, entry.line, entry.column);
        if entry.line == 0 || entry.column == 0
            || matches.any(|other| (other.file_idx, other.line, other.column) != position)
        {
            return None;
        }
        let file = self.get_string(*map.files.get(usize::from(entry.file_idx))?)?;
        (!file.is_empty()).then_some((file, entry.line, entry.column))
    }

    /// A suspended caller has consumed the call and holds its continuation PC.
    /// Decode only on a trace request. Variable-length operands make subtracting
    /// a byte or choosing the nearest mapped instruction ambiguous.
    pub fn source_before_resume(&self, id: FunctionId, resume: u32) -> Option<(&str, u32, u16)> {
        self.source_map.as_ref()?;
        let function = self.get_function(id)?;
        if function.id != id || resume == 0 || resume > function.bytecode_length {
            return None;
        }
        let start = function.bytecode_offset as usize;
        let prefix = self.bytecode.get(start..start.checked_add(resume as usize)?)?;
        let mut next = 0;
        while next < prefix.len() {
            let instruction = next;
            crate::bytecode::decode_instruction(prefix, &mut next).ok()?;
            if next == prefix.len() {
                return self.instruction_source(id, instruction as u32);
            }
        }
        None
    }

    /// Gets a mutable function descriptor by ID.
    pub fn get_function_mut(&mut self, id: FunctionId) -> Option<&mut FunctionDescriptor> {
        self.functions.get_mut(id.0 as usize)
    }

    /// Finds a function by qualified name (e.g., "Result.unwrap"). Used by
    /// the runtime dispatcher to defer to user-compiled methods when a
    /// qualified call site has a real implementation, rather than falling
    /// through to the primitive-variant fallback that can't distinguish
    /// `Result.Err.unwrap()` from `Maybe.Some.unwrap()`. Returns the
    /// FunctionId for chaining or None if no function with that name
    /// exists in this module.
    ///
    /// First tries exact match. If exact match fails AND the queried name
    /// looks qualified (contains `.`), falls back to suffix-match against
    /// the queried name preceded by `.` — so `find_function_by_name("Result.unwrap")`
    /// also matches a fully-namespaced registration like
    /// `core.base.result.Result.unwrap`. This is the canonical disambiguation
    /// discipline used elsewhere in codegen (`find_variant_by_suffix_and_args`,
    /// `find_function_by_suffix`) and keeps the dispatcher's `prefer_user_compiled`
    /// guard sound regardless of whether stdlib symbols are registered with
    /// short or fully-qualified module paths.
    /// SAME-NAME-PARENT-TIEBREAK-1 (task #50): resolve a qualified
    /// method name PREFERRING the candidate whose `parent_type` matches
    /// the receiver's runtime TypeId. The stdlib carries same-named
    /// types (115 duplicate public names — e.g. TWO `Rational`s), so
    /// "Rational.mul" is ambiguous by NAME: the plain resolver's
    /// body-over-stub + lowest-id rule picked the OTHER Rational's
    /// body (raw Int-field Mul over BigInt pointers). The receiver's
    /// header TypeId is the ground truth the name cannot express.
    /// Falls back to the canonical name-only rule when no candidate
    /// matches the receiver (or no receiver id is available).
    pub fn find_function_by_name_for_receiver(
        &self,
        name: &str,
        receiver_tid: Option<crate::types::TypeId>,
    ) -> Option<FunctionId> {
        if let Some(tid) = receiver_tid {
            if std::env::var("VERUM_TRACE_TIEBREAK").is_ok() {
                for (id, d) in self.functions_named(name) {
                    eprintln!(
                        "[tiebreak] '{}' cand idx={} parent={:?} bodied={} (recv_tid={})",
                        name, id.0, d.parent_type,
                        d.bytecode_length > 0 || d.instructions.as_ref().is_some_and(|i| !i.is_empty()),
                        tid.0,
                    );
                }
            }
            let has_body = |desc: &crate::module::FunctionDescriptor| -> bool {
                desc.bytecode_length > 0
                    || desc
                        .instructions
                        .as_ref()
                        .map(|i| !i.is_empty())
                        .unwrap_or(false)
            };
            if let Some((id, _)) = self.functions_named(name)
                .find(|(_, desc)| desc.parent_type == Some(tid) && has_body(desc))
            {
                return Some(id);
            }
        }
        self.find_function_by_name(name)
    }

    /// Derive symbolic function slots from exact declarations and source owners.
    /// A conflicting carried name or more than one definition leaves the operand unresolved.
    pub(crate) fn external_declaration_targets(&self) -> Map<u32, ExternalTarget> {
        if self.external_function_names.is_empty() { return Map::new(); }
        // A symbol has only three useful states. Further definitions
        // cannot repair ambiguity and need no per-name candidate list.
        let declarations: Map<&str, std::cell::Cell<ExternalTarget>> = self
            .external_function_names
            .iter()
            .filter_map(|(_, name)| self.get_string(*name).map(|name| (name, std::cell::Cell::new(ExternalTarget::Imported))))
            .collect();
        let mut qualified = Text::new();
        for (slot, function) in self.functions.iter().enumerate() {
            if !function.has_definition() {
                continue;
            }
            let Some(name) = self.get_string(function.name) else {
                continue;
            };
            let record = |key: &str| {
                if let Some(target) = declarations.get_borrowed(key) {
                    target.set(match target.get() {
                        ExternalTarget::Imported => ExternalTarget::Defined(slot as u32),
                        _ => ExternalTarget::Invalid,
                    });
                }
            };
            record(name);
            if let Some(owner) = function.origin_module.and_then(|id| self.get_string(id))
                && !verum_common::qualified_name::is_qualified_module_name(owner, name, name)
            {
                verum_common::qualified_name::qualify_module_name_into(owner, name, &mut qualified);
                record(qualified.as_str());
            }
        }
        let mut targets = Map::with_capacity(self.external_function_names.len());
        for (reference, name) in &self.external_function_names {
            let id = reference.0;
            let symbolic = crate::stub_ranges::is_stub_id(id)
                || crate::stub_ranges::is_xmod_name_reference(id);
            let target = match self.get_string(*name) {
                Some(name) if symbolic && !crate::stub_ranges::is_remap_poison(id)
                    && !name.is_empty() && name.trim() == name && !name.contains('\0') =>
                {
                    declarations.get_borrowed(name).map(std::cell::Cell::get).unwrap_or(ExternalTarget::Invalid)
                }
                _ => ExternalTarget::Invalid,
            };
            if targets.insert(id, target).is_some() {
                targets.insert(id, ExternalTarget::Invalid);
            }
        }
        targets
    }

    /// Bind each carried symbol to the unique definition in the completed module.
    pub fn resolve_external_bands(&mut self) -> Vec<(u32, String)> {
        let mut unresolved = Vec::new();
        self.bind_external_bands(|module, id, name| {
            let name = module.get_string(name).map(str::to_owned)
                .unwrap_or_else(|| format!("<invalid string {}>", name.0));
            unresolved.push((id, name));
        });
        unresolved
    }

    /// Keep the declaration evidence for the strict reader. Callers that
    /// discard diagnostics need not allocate names for unbound imports.
    pub(crate) fn bind_external_bands(
        &mut self,
        mut missing: impl FnMut(&Self, u32, StringId),
    ) -> Map<u32, ExternalTarget> {
        let targets = self.external_declaration_targets();
        let mut resolved = HashMap::with_capacity(targets.len());
        for &(id, name) in &self.external_function_names {
            match targets.get(&id.0) {
                Some(ExternalTarget::Defined(slot)) => { resolved.insert(id.0, FunctionId(*slot)); }
                _ => missing(self, id.0, name),
            }
        }
        self.resolved_band_map = resolved;
        targets
    }

    /// **T0144** — consult the carried-fact band resolution. Returns
    /// the concrete merged-table id for a band/stub reference id, when
    /// [`Self::resolve_external_bands`] resolved it.
    #[inline]
    pub fn resolve_band_id(&self, id: u32) -> Option<FunctionId> {
        self.resolved_band_map.get(&id).copied()
    }

    /// **T0144** — the ONE id-normalisation entry point every
    /// call-resolving consumer goes through before touching the
    /// function table: map a band/stub *reference* id through the
    /// carried-fact resolution ([`Self::resolve_band_id`]) to the
    /// concrete merged-table id. Ids the map does not cover (ordinary
    /// in-table ids, and band ids whose target is genuinely absent)
    /// pass through unchanged, so each consumer's own miss handling
    /// still fires.
    ///
    /// Consumers must use this instead of indexing the table with a
    /// raw instruction operand: a band id is a BY-NAME reference, not
    /// a table index (see [`crate::stub_ranges::is_xmod_name_reference`]),
    /// so a bare `get_function(operand)` misses for every cross-module
    /// reference — which historically degraded to a whole-function
    /// lowering skip (AOT) or a bare `FunctionNotFound` (Tier 0).
    #[inline]
    pub fn resolved_function_id(&self, id: u32) -> FunctionId {
        self.resolve_band_id(id).unwrap_or(FunctionId(id))
    }

    /// Rewrite resolved symbolic cross-module function IDs inside type
    /// descriptors (`drop_fn`, `clone_fn`, `protocols[*].methods`, and
    /// `blanket_implementations[*].methods`) to their concrete table IDs (T2405).
    pub(crate) fn rewrite_resolved_type_hooks(&mut self) {
        if self.resolved_band_map.is_empty() {
            return;
        }
        let map = &self.resolved_band_map;
        for ty in &mut self.types {
            if let Some(id) = ty.drop_fn
                && let Some(&resolved) = map.get(&id)
            {
                ty.drop_fn = Some(resolved.0);
            }
            if let Some(id) = ty.clone_fn
                && let Some(&resolved) = map.get(&id)
            {
                ty.clone_fn = Some(resolved.0);
            }
            for row in ty
                .protocols
                .iter_mut()
                .chain(&mut ty.blanket_implementations)
            {
                for slot in &mut row.methods {
                    if *slot != u32::MAX
                        && let Some(&resolved) = map.get(slot)
                    {
                        *slot = resolved.0;
                    }
                }
            }
        }
    }

    /// Bind a row in the current table. A verified local ID can distinguish
    /// overloads. A foreign or pre-compaction ID cannot vote for a body.
    fn local_mount_target(&self, hint: FunctionId, canonical: StringId) -> ExternalTarget {
        let Some(key) = self.get_string(canonical) else { return ExternalTarget::Invalid };
        if let Some(body) = self.get_function(hint)
            && body.id == hint && body.has_definition()
            && let Some(name) = self.get_string(body.name).filter(|name| !name.is_empty())
        {
            if key.is_empty() || key == name {
                return ExternalTarget::Defined(hint.0);
            }
            // A short descriptor belongs to its declared source owner.
            // Only older descriptors without an owner inherit the entry.
            if let Ok(owner) = declaration_origin(&self.name, body.origin_module, |id| self.get_string(id)) {
                let qualified = qualify_module_name(owner, name);
                if qualified == key || qualified == qualify_module_name(&self.name, key) {
                    return ExternalTarget::Defined(hint.0);
                }
            }
        }
        // A legacy ID-only row cannot be reconstructed by name. A bare
        // spelling likewise does not authorize a global leaf search.
        if !key.contains('.') {
            return ExternalTarget::Imported;
        }
        let mut bodies = self.functions_named(key).filter(|(_, body)| body.has_definition());
        match (bodies.next(), bodies.next()) {
            (Some((slot, _)), None) => ExternalTarget::Defined(slot.0),
            (None, _) => ExternalTarget::Imported,
            _ => ExternalTarget::Invalid,
        }
    }

    /// Keep the canonical intent when another entry still owns the body.
    pub(crate) fn relocated_mount_hint(&self, hint: Option<FunctionId>, key: StringId) -> FunctionId {
        match self.local_mount_target(hint.unwrap_or(FunctionId(u32::MAX)), key) {
            ExternalTarget::Defined(slot) => FunctionId(slot),
            _ => FunctionId(u32::MAX),
        }
    }

    /// Same-name rows can describe different spellings of a re-export.
    /// Missing alternatives add no candidate. Conflicting bodies cannot
    /// be disambiguated by the order of the rows or the function table.
    fn merge_mount_target(current: ExternalTarget, next: ExternalTarget) -> ExternalTarget {
        match (current, next) {
            (ExternalTarget::Imported, target) | (target, ExternalTarget::Imported) => target,
            (a, b) if a == b => a,
            _ => ExternalTarget::Invalid,
        }
    }

    /// Each row of a re-export chain is already visited by this pass.
    /// Resolve roots once per spelling, including valid legacy local IDs.
    pub(crate) fn mount_alias_roots(&self) -> impl Iterator<Item = FunctionId> + '_ {
        let mut roots = Map::new();
        for &(alias, hint, key) in &self.mount_aliases {
            let Some(name) = self.get_string(alias).filter(|name| !name.is_empty()) else { continue };
            if self.mount_alias_shadowed_by_definition(name) { continue; }
            let target = roots.entry(name).or_insert(ExternalTarget::Imported);
            *target = Self::merge_mount_target(*target, self.local_mount_target(hint, key));
        }
        roots.into_values().filter_map(|target| match target {
            ExternalTarget::Defined(slot) => {
                let function = &self.functions[slot as usize];
                // Bodyless @intrinsic declarations are lowered only when
                // actually called or taken as a value; mounting an inlined
                // intrinsic must not force it into reachability as an implicit
                // root (T5672).
                (!function.requires_intrinsic_implementation()).then_some(function.id)
            }
            _ => None,
        })
    }

    /// A band reference requires a qualified carried target. Walk transitive
    /// exports iteratively and visit each spelling at most once, including cycles.
    fn mounted_call_target(&self, alias: &str) -> Option<ExternalTarget> {
        if self.mount_aliases.is_empty() {
            return None;
        }
        let mut result = None;
        let mut initial = Some(alias);
        let mut pending = List::new();
        let mut seen = verum_common::Set::new();
        while let Some(name) = initial.take().or_else(|| pending.pop()) {
            for &(row, hint, canonical) in &self.mount_aliases {
                if self.get_string(row) != Some(name) { continue; }
                // The first matching row belongs to the root. Avoid building
                // the complete function-name index on a missing alias.
                if result.is_none() && self.mount_alias_shadowed_by_definition(alias) {
                    return None;
                }
                let selected = result.get_or_insert(ExternalTarget::Imported);
                let Some(key) = self.get_string(canonical).filter(|key| key.contains('.')) else { continue };
                let target = self.local_mount_target(hint, canonical);
                if target == ExternalTarget::Imported && key != alias && seen.insert(key) {
                    pending.push(key);
                }
                *selected = Self::merge_mount_target(*selected, target);
            }
        }
        result
    }

    /// Resolve a carried call identically for reachability and native lowering.
    /// An unresolved mount must not fall through to a suffix of the alias.
    pub fn resolve_carried_call(&self, name: &str) -> Option<FunctionId> {
        match self.mounted_call_target(name) {
            Some(ExternalTarget::Defined(slot)) => Some(FunctionId(slot)),
            Some(_) => None,
            None => self.resolve_function_by_name_ranked(name),
        }
    }

    /// A body under the exact carried name owns that spelling. Historical
    /// archives can also retain an earlier mount row after a local declaration
    /// reclaimed it; replaying that row must not replace the declaration.
    /// Name-resolved placeholders and declarations without a body do not prove
    /// this ownership. The existing exact-name index keeps repeated alias
    /// checks bounded; no leaf or suffix lookup participates.
    pub fn mount_alias_shadowed_by_definition(&self, alias: &str) -> bool {
        self.function_indices_named(alias).iter().any(|index| {
            let function = &self.functions[*index as usize];
            function.has_definition()
        })
    }

    /// **T0144** — the qualified callee name the precompile recorded
    /// in [`Self::external_function_names`] for a band/stub reference
    /// id, for diagnostics.
    ///
    /// A band id that survives resolution is a load-time resolution
    /// defect, never a legitimate call target (`stub_ranges` §XMOD),
    /// so the diagnostic that reports it must NAME the callee instead
    /// of printing a raw sentinel number the reader has to reverse by
    /// hand.
    /// **T1461** — the canonical target a MOUNT ALIAS points at.
    ///
    /// `external_function_names` records a cross-module call under the
    /// spelling the CONSUMING module used. For a mounted function that
    /// spelling is `<consumer module>.<leaf>` — a name no descriptor
    /// carries, because the body lives under the DECLARING module's
    /// path. Measured on the shipped archive:
    ///
    /// ```text
    /// external_function_names[536870915] =
    ///     'core.security.aead.aes_gcm.aes128_encrypt_block'
    /// mount_aliases: same spelling -> fid 27860
    ///     (canonical 'core.security.cipher.aes.aes128_encrypt_block')
    /// ```
    ///
    /// Three consumers of that one function record three alias
    /// spellings and all three point at fid 27860. So nothing is lost
    /// and no name is corrupted: the truth sits one table over, and a
    /// chase that reads only the first table asks for a body that was
    /// never supposed to exist under that name.
    ///
    /// Returns `(recorded ID hint, canonical spelling)` for metadata replay.
    /// Executable calls use [`Self::resolve_carried_call`] after relocation.
    #[inline]
    pub fn mount_alias_target(&self, alias: &str) -> Option<(FunctionId, &str)> {
        if self.mount_alias_shadowed_by_definition(alias) {
            return None;
        }
        self.mount_aliases.iter().find_map(|(a, fid, canon)| {
            if self.get_string(*a) == Some(alias) {
                Some((*fid, self.get_string(*canon).unwrap_or("")))
            } else {
                None
            }
        })
    }

    /// The spelling this module recorded for a cross-module / stub-band
    /// callee id, if it recorded one.
    ///
    /// `external_function_names` holds the name the CONSUMING module used at
    /// the call site, so this is the only way a lenient-dispatch panic can
    /// say WHICH callee went missing instead of printing a bare band id.
    #[inline]
    pub fn band_reference_name(&self, id: u32) -> Option<&str> {
        self.external_function_names
            .iter()
            .find(|(fid, _)| fid.0 == id)
            .and_then(|(_, sid)| self.get_string(*sid))
    }

    /// Resolve a concrete instantiation through its bytecode receipt.
    pub fn specialized_function_id(
        &self,
        function: FunctionId,
        args: &[TypeRef],
    ) -> Option<FunctionId> {
        if args.is_empty() {
            return Some(function);
        }
        let receipt = self
            .specializations
            .iter()
            .find(|entry| entry.generic_fn == function && entry.type_args == args)?;
        let mut bodies = self.functions.iter().filter(|body| {
            body.type_params.is_empty()
                && body.bytecode_offset == receipt.bytecode_offset
                && body.bytecode_length == receipt.bytecode_length
        });
        let target = bodies.next()?.id;
        bodies.next().is_none().then_some(target)
    }

    /// Identify an exact source-owned instance before name-based native
    /// dispatch. Reachability uses the same receiver and arity evidence.
    pub fn source_instance_method(&self, selector: &str, argc: u8) -> Option<FunctionId> {
        let candidates = self.source_instance_bodies(selector, argc)?;
        let [id] = candidates.as_slice() else { return None };
        Some(*id)
    }

    /// A short scalar selector may identify the receiver without selecting a
    /// unique implementation. Reachability needs the entire proven set. A
    /// direct call still requires exactly one declaration.
    pub(crate) fn source_instance_bodies(
        &self, selector: &str, argc: u8,
    ) -> Option<SmallVec<[FunctionId; 2]>> {
        self.find_function_by_name(selector)
            .and_then(|id| self.get_function(id))
            .filter(|target| {
                self.get_string(target.name) == Some(selector)
                    && target.has_source_body
                    && target.source_receiver.is_some()
                    && target.source_signature.is_some()
                    && !target.is_generic
                    && target.type_params.is_empty()
                    && target.params.len() == usize::from(argc) + 1
                    && target.params.first().is_some_and(|parameter| {
                        self.get_string(parameter.name) == Some("self")
                    })
            })
            .map(|target| smallvec::smallvec![target.id])
            .or_else(|| self.scalar_instance_bodies(selector, argc))
    }

    /// Identify an exact source-owned static method invoked through an adjacent
    /// `LoadT { Concrete(type_id) }` receiver before name-based native dispatch.
    /// Reachability and native lowering share the exact same receiver and arity proof.
    pub fn source_static_type_method(
        &self,
        type_id: crate::types::TypeId,
        selector: &str,
        argc: u8,
    ) -> Option<FunctionId> {
        let candidates = self.source_static_type_bodies(type_id, selector, argc)?;
        let [id] = candidates.as_slice() else { return None };
        Some(*id)
    }

    /// Identify an exact source-owned static method invoked through an adjacent
    /// `LoadT { Concrete(type_id) }` receiver and a type-qualified selector.
    /// Fails closed (`None`) whenever the selector is bare, dynamic, ambiguous,
    /// generic, targets a protocol or built-in intercepted type, or disagrees
    /// with the type's own static declaration.
    pub(crate) fn source_static_type_bodies(
        &self,
        type_id: crate::types::TypeId,
        selector: &str,
        argc: u8,
    ) -> Option<SmallVec<[FunctionId; 2]>> {
        use crate::types::{TypeId, TypeKind, TypeRef};

        if !selector.contains('.')
            || selector.starts_with("dyn:")
            || selector.starts_with(crate::receiver_methods::STATIC_PROTOCOL_PREFIX)
        {
            return None;
        }
        // Built-in / runtime-intercepted container types keep their legacy
        // conservative path (e.g. `Channel.new`, `Heap.new`).
        if matches!(
            type_id,
            TypeId::HEAP
                | TypeId::SHARED
                | TypeId::LIST
                | TypeId::BYTE_LIST
                | TypeId::MAP
                | TypeId::SET
                | TypeId::DEQUE
                | TypeId::TEXT
                | TypeId::CHANNEL
        ) {
            return None;
        }
        let descriptor = self.get_type(type_id)?;
        if descriptor.kind == TypeKind::Protocol {
            return None;
        }
        let type_name = self.get_string(descriptor.name)?;
        let (qualifier, member) = selector.rsplit_once('.')?;
        let owner = declaration_origin(&self.name, descriptor.origin_module, |id| {
            self.get_string(id)
        })
        .ok()
        .unwrap_or("");
        let qualified_type = if owner.is_empty() {
            type_name.to_string()
        } else {
            qualify_module_name(owner, type_name)
        };
        if qualifier != type_name && qualifier != qualified_type {
            return None;
        }
        // Tier-0 checks `static_protocol_method` before inherent lookup.
        match self.static_protocol_method(type_id, selector, argc) {
            Ok(Some(id)) => {
                let target = self.get_function(id)?;
                if target.has_source_body
                    && target.has_definition()
                    && !target.is_generic
                    && target.type_params.is_empty()
                    && target.params.len() == usize::from(argc)
                    && !target
                        .params
                        .first()
                        .is_some_and(|p| self.get_string(p.name) == Some("self"))
                {
                    return Some(smallvec::smallvec![id]);
                }
                return None;
            }
            Ok(None) => {}
            Err(_) => return None,
        }
        let canonical = format!("{qualified_type}.{member}");
        let target_id = self.find_function_by_name(&canonical)?;
        // Must agree with Tier-0's `{type_name}.{member}` lookup.
        if self.find_function_by_name(&format!("{type_name}.{member}")) != Some(target_id) {
            return None;
        }
        let target = self.get_function(target_id)?;
        let owned_by_type = target.parent_type == Some(type_id)
            || target.source_receiver == Some(TypeRef::Concrete(type_id));
        if !owned_by_type
            || !target.has_source_body
            || !target.has_definition()
            || target.is_generic
            || !target.type_params.is_empty()
            || target.params.len() != usize::from(argc)
            || target
                .params
                .first()
                .is_some_and(|p| self.get_string(p.name) == Some("self"))
        {
            return None;
        }
        // Must be unambiguous under Tier-1 Strategy 2's `.{selector}` suffix lookup.
        let mut suffix_matches = self
            .functions_with_suffix(selector)
            .filter(|(_, f, _)| f.has_definition());
        let first = suffix_matches.next()?;
        if first.0 != target_id || suffix_matches.next().is_some() {
            return None;
        }
        Some(smallvec::smallvec![target_id])
    }

    /// Resolve a source instance method encoded with the short spelling of a scalar.
    /// A competing declaration requires an exact selector from the producer.
    pub fn scalar_instance_method(&self, selector: &str, argc: u8) -> Option<FunctionId> {
        let candidates = self.scalar_instance_bodies(selector, argc)?;
        let [id] = candidates.as_slice() else { return None };
        Some(*id)
    }

    fn scalar_instance_bodies(
        &self, selector: &str, argc: u8,
    ) -> Option<SmallVec<[FunctionId; 2]>> {
        let (owner, member) = selector.split_once('.')?;
        let scalar = TypeId::from_well_known_scalar_name(owner)?;
        let candidates = self.functions_with_suffix(selector).filter(|(_, function, name)| {
            let origin = function.origin_module.and_then(|id| self.get_string(id));
            let declared_member = function.declaration_identity.as_ref()
                .filter(|identity| identity.lexical_parent.is_none())
                .and_then(|identity| self.get_string(identity.source_name));
            origin.is_some() && name.strip_suffix(selector).and_then(|prefix| prefix.strip_suffix('.')) == origin
                && declared_member == Some(member)
                && function.has_source_body && function.has_definition()
                && function.source_signature.as_ref().is_some_and(|declaration| declaration.is_method())
                && function.params.len() == usize::from(argc) + 1
        });
        let mut bodies = SmallVec::new();
        for (id, function, _) in candidates {
            // Conflicting evidence invalidates the whole set. Never drop one
            // competitor to make a different declaration appear unique.
            if function.parent_type != Some(scalar)
                || function.source_receiver != Some(TypeRef::Concrete(scalar))
                || !function.type_params.is_empty()
            {
                return None;
            }
            bodies.push(id);
        }
        (!bodies.is_empty()).then_some(bodies)
    }

    /// A call witness identifies generic arguments. The complete source selector
    /// and its declared receiver convention identify the instance or static body.
    pub fn witnessed_source_method(
        &self,
        method: StringId,
        argc: u8,
        witness: &[TypeRef],
    ) -> Result<Option<(FunctionId, Vec<TypeRef>)>, String> {
        let Some((id, function)) = self.witnessed_source_declaration(method, argc)
            .map_err(Text::into_string)? else { return Ok(None); };
        Ok(crate::mono::canonical_type_args(function, witness).map(|args| (id, args)))
    }

    /// Resolve only facts fixed by this linked image. Ambiguity is an error
    /// even when this invocation carries an incomplete or empty witness.
    pub(crate) fn witnessed_source_declaration(
        &self,
        method: StringId,
        argc: u8,
    ) -> Result<verum_common::Maybe<(FunctionId, &FunctionDescriptor)>, Text> {
        let Some(name) = self.get_string(method) else { return Ok(None) };
        self.select_witnessed_declaration::<false>(name, argc)
    }

    /// Direct execution needs both an unambiguous declaration and a unique
    /// executable body. The caller supplies the exact qualified selector.
    pub(crate) fn direct_witnessed_method(
        &self,
        name: &str,
        argc: u8,
        witness: &[TypeRef],
    ) -> verum_common::Maybe<(FunctionId, &FunctionDescriptor)> {
        let (id, function) = self.select_witnessed_declaration::<true>(name, argc).ok()??;
        let args = crate::mono::canonical_argument_view(function, witness)?;
        (args.as_ref() == witness).then_some((id, function))
    }

    fn select_witnessed_declaration<const DIRECT: bool>(
        &self,
        name: &str,
        argc: u8,
    ) -> Result<verum_common::Maybe<(FunctionId, &FunctionDescriptor)>, Text> {
        if !name.contains('.') {
            return Ok(None);
        }
        let eligible = |function: &FunctionDescriptor| {
            if !function.has_source_body || function.source_receiver.is_none()
                || function.source_signature.is_none()
            {
                return false;
            }
            let takes_self = function.params.first()
                .is_some_and(|p| self.get_string(p.name) == Some("self"));
            if !takes_self {
                // Runtime short selectors can denote an intrinsic carrier.
                // Only a selector qualified by this declaration's own module
                // selects a static source body.
                let Some(owner) = function.origin_module.and_then(|id| self.get_string(id)) else {
                    return false;
                };
                if !function.has_definition() || owner.is_empty()
                    || !name.strip_prefix(owner).is_some_and(|rest| rest.starts_with('.'))
                {
                    return false;
                }
            }
            function.params.len() == usize::from(argc) + usize::from(takes_self)
        };
        let mut selected = None;
        for (id, function) in self.functions_named(name) {
            if !eligible(function) {
                // Even a body lacking source metadata can win instance
                // dispatch. Decline before bypassing ordinary selection.
                if DIRECT && function.has_definition() {
                    return Ok(None);
                }
                continue;
            }
            if let Some((_, previous)) = selected {
                if DIRECT {
                    return Ok(None);
                }
                let instance = |f: &FunctionDescriptor| f.params.first().and_then(|p| self.get_string(p.name)) == Some("self");
                let kind = if instance(previous) && instance(function) { "instance" } else { "source method" };
                return Err(format!("call witness for `{name}` has competing {kind} declarations").into());
            }
            selected = Some((id, function));
        }
        let Some((id, function)) = selected else { return Ok(None) };
        if function.type_params.is_empty() || (DIRECT && !function.has_definition()) {
            return Ok(None);
        }
        Ok(Some((id, function)))
    }

    /// A named protocol reference (&P) emits a qualified dynamic selector
    /// without BindMethodReceiver. Recover only the declared zero-argument
    /// bound. The runtime object still has to select an implementation.
    pub fn nominal_protocol_receiver(
        &self, selector: StringId,
    ) -> Result<Option<crate::types::DynamicProtocolType>, Text> {
        let Some((owner, _)) = self.get_string(selector)
            .and_then(|name| name.strip_prefix("dyn:"))
            .and_then(|name| name.rsplit_once('.'))
        else { return Ok(None) };
        // In the anonymous root the complete protocol name contains no dot.
        // Never promote a foreign leaf into a root declaration. Legacy selectors
        // without such a declaration do not establish an object bound.
        let identity = self.qualified_declaration_id(owner);
        if !owner.contains('.') && identity.is_none() {
            return Ok(None);
        }
        let declaration = identity.flatten()
            .and_then(|id| self.get_type(id))
            .filter(|ty| ty.kind == TypeKind::Protocol && ty.type_params.is_empty())
            .ok_or_else(|| Text::from(format!(
                "dynamic selector requires a unique, unapplied protocol declaration for `{owner}`"
            )))?;
        Ok(Some(crate::types::DynamicProtocolType {
            bounds: List::from_single(crate::types::ProtocolApplication {
                protocol: ProtocolId(declaration.id.0),
                args: Default::default(),
            }),
            bindings: List::new(),
        }))
    }

    /// An unbound context selector uses its provider to select a vtable, but
    /// the provider is not a parameter of a receiverless protocol member.
    /// Keep this distinct from object calls with an explicit receiver witness.
    pub fn context_method_candidates(
        &self,
        object: &crate::types::DynamicProtocolType,
        selector: StringId,
        argc: u8,
    ) -> Result<Option<List<(TypeId, FunctionId)>>, Text> {
        let [bound] = object.bounds.as_slice() else { return Ok(None); };
        if !bound.args.is_empty() || !object.bindings.is_empty() { return Ok(None); }
        let Some(protocol) = self.get_type(TypeId(bound.protocol.0)) else { return Ok(None); };
        let Some(name) = self.get_string(selector) else { return Ok(None); };
        let Some((_, member)) = name.strip_prefix("dyn:").and_then(|s| s.rsplit_once('.'))
            else { return Ok(None); };
        let mut slots = protocol.variants.iter().filter(|slot| self.get_string(slot.name) == Some(member));
        let Some(slot) = slots.next() else { return Ok(None); };
        if !slot.method_dispatch.is_some_and(|info|
            info.receiver == verum_ast::method_dispatch::ReceiverKind::None)
        {
            return Ok(None);
        }
        if slots.next().is_some() || self.object_member_application(object, selector, None)
            != Ok(TypeRef::Concrete(protocol.id))
        {
            return Err(format!("ambiguous or mismatched context declaration for {name}").into());
        }
        let mut selected = List::new();
        let mut seen = verum_common::Set::new();
        for owner in &self.types {
            if owner.kind == TypeKind::Protocol || !seen.insert(owner.id)
                || !owner.protocols.iter().any(|row| row.protocol == bound.protocol)
            {
                continue;
            }
            let body = self.static_protocol_method(owner.id, name, argc)
                .map_err(Text::from)?
                .ok_or_else(|| Text::from(format!("missing declared context method {name}")))?;
            selected.push((owner.id, body));
        }
        Ok(Some(selected))
    }

    /// Identify the protocol application advertised by an existential receiver.
    /// The object's hidden allocation selects a body only after this check.
    pub fn object_member_application(
        &self,
        object: &crate::types::DynamicProtocolType,
        selector: StringId,
        explicit: Option<&TypeRef>,
    ) -> Result<TypeRef, String> {
        let (qualifier, member) = self
            .get_string(selector)
            .and_then(|name| name.strip_prefix("dyn:"))
            .and_then(|name| name.rsplit_once('.'))
            .ok_or_else(|| "a dynamic object requires a qualified protocol member".to_owned())?;
        let mut pending: Vec<_> = object.bounds.iter().cloned().collect();
        let mut visited = verum_common::Set::new();
        let mut selected = None;
        while let Some(bound) = pending.pop() {
            if !visited.insert(bound.clone()) {
                continue;
            }
            let protocol = self
                .get_type(TypeId(bound.protocol.0))
                .filter(|descriptor| {
                    descriptor.kind == crate::types::TypeKind::Protocol
                        && descriptor.type_params.len() == bound.args.len()
                })
                .ok_or_else(|| {
                    "dynamic object bound lacks a complete protocol declaration".to_owned()
                })?;
            let name = self
                .get_string(protocol.name)
                .ok_or_else(|| "unnamed dynamic protocol".to_owned())?;
            let owner =
                declaration_origin(&self.name, protocol.origin_module, |id| self.get_string(id))
                    .map_err(|error| error.to_string())?;
            if (qualifier == qualify_module_name(owner, name)
                || (!qualifier.contains('.') && qualifier == name))
                && protocol
                    .variants
                    .iter()
                    .any(|variant| self.get_string(variant.name) == Some(member))
            {
                let application = if bound.args.is_empty() {
                    TypeRef::Concrete(protocol.id)
                } else {
                    TypeRef::instantiated(protocol.id, bound.args)
                };
                if explicit.is_some_and(|expected| expected != &application) {
                    continue;
                }
                if selected.as_ref().is_some_and(|prior| prior != &application) {
                    return Err(format!(
                        "multiple dynamic bounds declare `{qualifier}.{member}`"
                    ));
                }
                selected = Some(application);
            }
            // An erased superprotocol ID proves only a zero-argument application.
            for parent in &protocol.protocols {
                if self.get_type(TypeId(parent.protocol.0)).is_some_and(|ty| {
                    ty.kind == crate::types::TypeKind::Protocol && ty.type_params.is_empty()
                }) {
                    pending.push(crate::types::ProtocolApplication {
                        protocol: parent.protocol,
                        args: Vec::new(),
                    });
                }
            }
        }
        selected.ok_or_else(|| {
            format!("dynamic object does not declare the applied member `{qualifier}.{member}`")
        })
    }

    // A word is a layout witness, not an extra runtime primitive. Bind just
    // the outer self slot to its declaration's numeric identity. Arguments of
    // a generic receiver and method witnesses must keep their own layouts.
    fn word_self(receiver: &TypeRef) -> Option<TypeRef> {
        let TypeRef::Concrete(id) = receiver else { return None };
        id.word_carrier().map(TypeRef::Concrete)
    }

    // Explicit word implementations override only the same protocol. Keep
    // ordinary calls allocation-free and never look up a word through PTR.
    fn protocol_rows(&self, receiver: TypeId) -> Option<impl Iterator<Item = &crate::types::ProtocolImpl>> {
        let carrier = receiver.word_carrier();
        let numeric = self.get_type(carrier.unwrap_or(receiver));
        let entries = carrier.and_then(|_| self.types.lookup_index().word_rows.get(&receiver));
        let own = entries.into_iter().flatten().filter_map(|&(position, row)| {
            let descriptor = &self.types[position];
            let name = self.get_string(descriptor.name)?;
            (descriptor.canonical_scalar_type_id(name) == Some(TypeId::PTR))
                .then(|| &descriptor.protocols[row])
        });
        if numeric.is_none() && own.clone().next().is_none() { return None; }
        let explicit = own.clone();
        let inherited = numeric.into_iter().flat_map(|ty| ty.protocols.iter());
        Some(own.chain(inherited.filter(move |row| {
            !explicit.clone().any(|declared| declared.protocol == row.protocol)
        })))
    }

    fn bound_protocol_candidate(
        &self,
        head: TypeId,
        receiver: &TypeRef,
        (qualifier, member): (&str, &str),
        argc: u8,
        applied: Option<&TypeRef>,
        method_arguments: &[TypeRef],
        owner: &mut ProtocolOwnerLookup<'_>,
    ) -> BoundMethodResult {
        let Some((protocol, parameterized)) = owner(head, Some(qualifier), member, false)? else {
            return Ok(None);
        };
        let numeric = Self::word_self(receiver);
        let receiver = numeric.as_ref().unwrap_or(receiver);
        let application_arguments = match applied {
            Some(TypeRef::Instantiated { base, args })
                if parameterized && base.0 == protocol.0
                    && self.get_type(*base).is_some_and(|ty| ty.type_params.len() == args.len()) =>
                Some(args.as_slice()),
            None if !parameterized && !method_arguments.is_empty() => Some(&[][..]),
            _ => None,
        };
        if let Some(args) = application_arguments {
            return self.select_implementation_member(head, protocol, member, |row, target| {
                let application = row.application.as_ref()?;
                if row.source_implementation.is_none()
                    || target.parent_type != Some(head.word_carrier().unwrap_or(head))
                    || !target.has_source_body
                    || application.arguments.len() != args.len()
                    || target.source_definition?.implementation_scope != Some(application.scope)
                    || target.params.len() != usize::from(argc) + 1
                    || target.explicit_type_param_ids.len() != method_arguments.len()
                    || target.params.first().and_then(|p| self.get_string(p.name)) != Some("self")
                    || target
                        .source_signature
                        .as_ref()
                        .is_none_or(|source| source.name.as_str() != member)
                {
                    return None;
                }
                let mut binding = crate::mono::TypeSubstitution::empty();
                let pattern = target.source_receiver.as_ref()?;
                if !crate::mono::unify_declared_types(pattern, receiver, &mut binding)
                    || !application
                        .arguments
                        .iter()
                        .zip(args)
                        .all(|(pattern, actual)| {
                            crate::mono::unify_declared_types(pattern, actual, &mut binding)
                        })
                    || !target.explicit_type_param_ids.iter().zip(method_arguments).all(|(slot, ty)| {
                        slot.is_some_and(|id| crate::mono::unify_declared_types(&TypeRef::Generic(id), ty, &mut binding))
                    })
                {
                    return None;
                }
                let arguments = target
                    .type_params
                    .iter()
                    .map(|p| binding.get(p.id).cloned())
                    .collect::<Option<Vec<_>>>()?;
                Some((target.id, arguments))
            });
        }
        // Legacy bytecode may have only a receiver. Once this implementation
        // declares an applied head, a qualified caller must select it.
        let requires_application = parameterized
            && self.protocol_rows(head).is_some_and(|mut rows| {
                rows.any(|row| row.protocol == protocol && row.application.is_some())
            });
        if applied.is_some() || !method_arguments.is_empty() || requires_application {
            return Err(format!(
                "missing or mismatched application for {qualifier}.{member}"
            ));
        }
        self.implementation_member(head, Some(receiver), protocol, member, None)
            .map(|id| id.and_then(|id| self.bind_instance_receiver(id, receiver, argc)))
    }

    /// All proved concrete object dispatch arms, including each implementation's own arguments.
    pub fn object_method_candidates(
        &self,
        object: &crate::types::DynamicProtocolType,
        selector: StringId,
        argc: u8,
        explicit: Option<&TypeRef>,
        method_arguments: &[TypeRef],
    ) -> Result<Vec<(TypeId, FunctionId, Vec<TypeRef>)>, String> {
        let application = self.object_member_application(object, selector, explicit)?;
        let protocol = application
            .base_type_id()
            .ok_or_else(|| "object member has no protocol".to_owned())?;
        let (qualifier, member) = self
            .get_string(selector)
            .and_then(|s| s.strip_prefix("dyn:"))
            .and_then(|s| s.rsplit_once('.'))
            .ok_or_else(|| "missing object selector".to_owned())?;
        let applied = matches!(application, TypeRef::Instantiated { .. }).then_some(&application);
        let mut candidates = Vec::new();
        let mut seen = verum_common::Set::new();
        for owner in &self.types {
            if !seen.insert(owner.id)
                || owner.kind == crate::types::TypeKind::Protocol
                || !owner
                    .protocols
                    .iter()
                    .any(|row| row.protocol.0 == protocol.0)
            {
                continue;
            }
            if let Some((body, arguments)) = self.bound_protocol_candidate(
                owner.id,
                &TypeRef::Concrete(owner.id),
                (qualifier, member),
                argc,
                applied,
                method_arguments,
                &mut |head, q, name, mode| self.protocol_member_owner(head, q, name, mode),
            )? {
                candidates.push((owner.id, body, arguments));
            }
        }
        Ok(candidates)
    }

    /// Resolve a qualified protocol selector against the caller's actual type
    /// argument. Interpreted and specialized calls use the same declaration slot.
    /// A cached declaration alone cannot select an implementation. Each alias
    /// or structural head still requires unification and ambiguity checks.
    pub(crate) fn bound_protocol_method(
        &self, receiver: &TypeRef, method: StringId, argc: u8,
        applied: Option<&TypeRef>, method_arguments: &[TypeRef],
        owner: &mut ProtocolOwnerLookup<'_>,
    ) -> BoundMethodResult {
        if let Some(selector) = self.get_string(method)
            && let Some(qualified) = selector.strip_prefix(crate::receiver_methods::STATIC_PROTOCOL_PREFIX)
        {
            if let Some(application) = applied {
                return self.applied_static_method(receiver, qualified, application, argc, method_arguments)
                    .and_then(|selected| selected.map(Some)
                        .ok_or_else(|| format!("no static implementation of `{selector}` for {receiver:?} and {application:?}")));
            }
            return self.bound_static_protocol_method(receiver, selector, argc, method_arguments, owner);
        }
        // A source protocol owns its member even if another protocol on the
        // receiver has the same name. Legacy dyn:<type parameter> selectors
        // have no declared protocol and still use receiver specialization.
        if let Some((qualifier, member)) = self.get_string(method)
            .and_then(|selector| selector.strip_prefix("dyn:"))
            .and_then(|selector| selector.rsplit_once('.'))
            .filter(|(qualifier, _)| qualifier.contains('.') || self.types.iter().any(|declaration|
                declaration.kind == crate::types::TypeKind::Protocol
                    && self.get_string(declaration.name) == Some(*qualifier)))
        {
            let missing = || format!(
                "no implementation of declared protocol member `{qualifier}.{member}` for {}",
                self.display_type_ref(receiver)
            );
            // Probe the nominal receiver before stepping through any alias hops.
            // A refined or impl-bearing alias's own protocol implementation always
            // takes precedence over its base type; if absent on the alias itself,
            // step one alias hop at a time (bounded, cycle-checked) without ever
            // falling back to bare method-name specialization (T2676).
            let mut current = receiver.clone();
            let mut seen_aliases = verum_common::Set::new();
            for _ in 0..=crate::types::MAX_TYPE_REF_DEPTH {
                let target = if let Some(kind) = current.structural_receiver_kind() {
                    let mut selected = None;
                    for &head in self.types.lookup_index().structural.get(&kind).into_iter().flatten() {
                        if let Some(candidate) = self.bound_protocol_candidate(
                            head, &current, (qualifier, member), argc, applied, method_arguments, owner,
                        )? {
                            let function = self.get_function(candidate.0).ok_or_else(missing)?;
                            if function.parent_type != Some(head)
                                || function.source_receiver.as_ref().and_then(TypeRef::structural_receiver_kind) != Some(kind)
                            {
                                return Err(format!("structural protocol member `{qualifier}.{member}` lacks its declared receiver"));
                            }
                            if selected.as_ref().is_some_and(|previous| previous != &candidate) {
                                return Err(format!("multiple structural implementations of `{qualifier}.{member}` apply to {current:?}"));
                            }
                            selected = Some(candidate);
                        }
                    }
                    selected
                } else if let Some(head) = current.base_type_id() {
                    self.bound_protocol_candidate(
                        head, &current, (qualifier, member), argc, applied, method_arguments, owner,
                    )?
                } else {
                    None
                };
                if let Some(found) = target {
                    return Ok(Some(found));
                }
                if matches!(&current, TypeRef::Concrete(_) | TypeRef::Instantiated { .. })
                    && let Some(id) = current.base_type_id()
                    && self.get_type(id).is_some_and(|ty| ty.kind == crate::types::TypeKind::Alias)
                    && seen_aliases.insert(id)
                    && let Some(next) = current.expand_alias_once(|tid| self.get_type(tid))
                {
                    current = next;
                    continue;
                }
                break;
            }
            return Err(missing());
        }
        if applied.is_some() { return Err("applied receiver requires a qualified protocol member".into()); }
        Ok(None)
    }

    /// A competing family requires a unique declared receiver. Native lowering
    /// must propagate a refusal before considering ordinary protocol dispatch.
    pub fn try_bound_method(
        &self, receiver: &TypeRef, method: StringId, argc: u8,
    ) -> Result<Option<(FunctionId, Vec<TypeRef>)>, String> {
        self.try_bound_method_with_arguments(receiver, method, argc, &[])
    }

    /// Bind the caller's method arguments to slots on the selected impl.
    pub fn try_bound_method_with_arguments(
        &self, receiver: &TypeRef, method: StringId, argc: u8, method_arguments: &[TypeRef],
    ) -> Result<Option<(FunctionId, Vec<TypeRef>)>, String> {
        self.try_applied_bound_method(receiver, method, argc, None, method_arguments)
    }

    /// Only an instance dispatch opens the erased value inside a protocol object.
    /// A static member binds the object type itself without receiving a value.
    pub fn object_method_receiver<'a>(
        &self, receiver: &'a TypeRef, method: StringId,
    ) -> Option<&'a crate::types::DynamicProtocolType> {
        match receiver {
            TypeRef::Dynamic(object) if !self.get_string(method)
                .is_some_and(|name| name.starts_with(crate::receiver_methods::STATIC_PROTOCOL_PREFIX)) => Some(object),
            _ => None,
        }
    }

    /// Resolve the same typed method prefix during interpretation and native specialization.
    pub fn try_applied_bound_method(
        &self, receiver: &TypeRef, method: StringId, argc: u8,
        application: Option<&TypeRef>, method_arguments: &[TypeRef],
    ) -> Result<Option<(FunctionId, Vec<TypeRef>)>, String> {
        if let Some(object) = self.object_method_receiver(receiver, method) {
            self.object_member_application(object, method, application)?;
            return Ok(None);
        }
        if let Some(selected) = self.bound_protocol_method(
            receiver, method, argc, application, method_arguments,
            &mut |head, qualifier, member, static_only| self.protocol_member_owner(head, qualifier, member, static_only),
        )? {
            return Ok(Some(selected));
        }
        let specialized = self.receiver_specialization(receiver, method, argc)?;
        let target = specialized.or_else(|| {
            let name = self.get_string(method)?.rsplit('.').next()?;
            self.resolve_protocol_method_by_name(receiver.base_type_id()?.0, name)
        });
        let bound = target.and_then(|id| self.bind_instance_receiver(id, receiver, argc));
        if specialized.is_some() && bound.is_none() {
            return Err(format!("receiver {receiver:?} does not establish the selected method's arguments"));
        }
        Ok(bound)
    }

    /// Static members have no self parameter. Only the selected implementation's
    /// source receiver can bind its type parameters from a type application.
    fn bound_static_protocol_method(
        &self, receiver: &TypeRef, selector: &str, argc: u8, method_arguments: &[TypeRef],
        owner: &mut ProtocolOwnerLookup<'_>,
    ) -> BoundMethodResult {
        let head = receiver.base_type_id().ok_or_else(||
            format!("static method `{selector}` requires a nominal receiver, found {receiver:?}"))?;
        let id = self.static_protocol_method_with_owner(head, selector, argc, |qualifier, name| {
            let selected = owner(head, qualifier, name, true)?;
            if self.header.version_minor >= crate::format::OPEN_PROTOCOL_IMPLEMENTATIONS_VERSION
                && selected.is_some_and(|(_, parameterized)| parameterized)
            {
                return Err(format!("static method `{selector}` requires its declared protocol application"));
            }
            Ok(selected)
        })?
            .ok_or_else(|| format!("missing static method `{selector}` for {receiver:?}"))?;
        let function = self.get_function(id).ok_or_else(|| format!("missing static method {id:?}"))?;
        if function.explicit_type_param_ids.len() != method_arguments.len() {
            return Err(format!("static method `{selector}` has a different method parameter roster"));
        }
        if function.type_params.is_empty() { return Ok(Some((id, Vec::new()))); }
        let mut bindings = crate::mono::TypeSubstitution::empty();
        let pattern = function.source_receiver.as_ref()
            .ok_or_else(|| format!("static method `{selector}` has no declared receiver"))?;
        let numeric = Self::word_self(receiver);
        if !crate::mono::unify_declared_types(pattern, numeric.as_ref().unwrap_or(receiver), &mut bindings) {
            return Err(format!("receiver {receiver:?} does not match static method `{selector}`"));
        }
        for (slot, actual) in function.explicit_type_param_ids.iter().zip(method_arguments) {
            if !slot.is_some_and(|slot| crate::mono::unify_declared_types(&TypeRef::Generic(slot), actual, &mut bindings)) {
                return Err(format!("static method `{selector}` has an invalid method argument"));
            }
        }
        let arguments = function.type_params.iter().map(|parameter| bindings.get(parameter.id).cloned())
            .collect::<Option<Vec<_>>>().ok_or_else(|| format!(
                "receiver {receiver:?} and method arguments do not establish the parameters of {selector}"))?;
        Ok(Some((id, arguments)))
    }

    /// Check the receiver that owns this method when restoring implementation slots.
    pub fn implementation_owns_method_receiver(
        &self, owner: &TypeDescriptor, row: &crate::types::ProtocolImpl, function: &FunctionDescriptor,
    ) -> bool {
        let Some((_, name)) = row.source_implementation.as_ref().and_then(|source| source.unconstrained_receiver()) else {
            return function.parent_type == Some(owner.id);
        };
        if owner.kind == crate::types::TypeKind::Protocol && row.protocol.0 == owner.id.0 {
            return row.application.as_ref().is_some_and(|head|
                function.source_definition.and_then(|identity| identity.implementation_scope) == Some(head.scope))
                && function.type_params.iter().any(|parameter|
                    self.get_string(parameter.name) == Some(name)
                        && function.source_receiver == Some(TypeRef::Generic(parameter.id)));
        }
        // Materialized blanket row attached to a concrete receiver in `owner.protocols`:
        // its method must belong to `owner` and carry the exact materialized blanket scope.
        function.parent_type == Some(owner.id)
            && row.application.as_ref().is_some_and(|head|
                function.source_definition.and_then(|identity| identity.implementation_scope) == Some(head.scope))
    }

    fn applied_static_method(
        &self, receiver: &TypeRef, selector: &str, application: &TypeRef, argc: u8, method_arguments: &[TypeRef],
    ) -> Result<Option<(FunctionId, Vec<TypeRef>)>, String> {
        let (qualifier, name) = selector.rsplit_once('.')
            .ok_or_else(|| format!("invalid static protocol member `{selector}`"))?;
        // The protocol argument in a generic default can project an associated
        // type of the consumed operand. Match the implementation against the
        // declaration of that concrete operand after type substitution.
        let mut applied = application.clone();
        crate::associated_types::normalize_projections(self, &mut applied)
            .map_err(|error| error.to_string())?;
        let (base, actual) = match &applied {
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            TypeRef::Concrete(id) => (*id, &[][..]),
            _ => return Err(format!("invalid static protocol application {application:?}")),
        };
        let protocol = self.get_type(base).filter(|ty| ty.kind == crate::types::TypeKind::Protocol
            && ty.type_params.len() == actual.len()).ok_or_else(|| format!("unknown static protocol {application:?}"))?;
        let protocol_name = self.get_string(protocol.name).unwrap_or("");
        let origin = declaration_origin(&self.name, protocol.origin_module, |id| self.get_string(id))
            .map_err(|err| err.to_string())?;
        if qualify_module_name(origin, protocol_name) != qualifier
            || !protocol.variants.iter().any(|member| self.get_string(member.name) == Some(name)
                && member.method_dispatch.is_some_and(|dispatch| dispatch.receiver == verum_ast::method_dispatch::ReceiverKind::None))
        {
            return Err(format!("application {application:?} does not declare static member `{selector}`"));
        }
        let numeric = Self::word_self(receiver);
        let bind = |owner: Option<&TypeDescriptor>, row: &crate::types::ProtocolImpl, target: &FunctionDescriptor| {
            row.source_implementation.as_ref()?;
            let head = row.application.as_ref()?;
            if !target.has_source_body || head.arguments.len() != actual.len()
                || target.source_definition?.implementation_scope != Some(head.scope)
                || target.params.len() != usize::from(argc)
                || target.params.first().and_then(|p| self.get_string(p.name)) == Some("self")
                || target.explicit_type_param_ids.len() != method_arguments.len()
                || target.source_signature.as_ref().is_none_or(|signature| signature.name.as_str() != name)
                || !match owner {
                    Some(owner) => self.implementation_owns_method_receiver(owner, row, target),
                    None => numeric.as_ref().is_some_and(|ty| target.parent_type == ty.base_type_id()
                        && target.source_receiver.as_ref() == Some(ty)),
                }
            {
                return None;
            }
            let mut binding = crate::mono::TypeSubstitution::empty();
            let actual_self = if owner.is_none() { numeric.as_ref()? } else { receiver };
            if !crate::mono::unify_declared_types(target.source_receiver.as_ref()?, actual_self, &mut binding)
                || !head.arguments.iter().zip(actual).all(|(expected, actual)|
                    crate::mono::unify_declared_types(expected, actual, &mut binding))
                || !target.explicit_type_param_ids.iter().zip(method_arguments).all(|(slot, actual)|
                    slot.is_some_and(|id| crate::mono::unify_declared_types(&TypeRef::Generic(id), actual, &mut binding)))
            {
                return None;
            }
            let parameters = target.type_params.iter().map(|p| binding.get(p.id).cloned()).collect::<Option<Vec<_>>>()?;
            Some((target.id, parameters))
        };
        if let Some(id) = receiver.base_type_id()
            && let Some(rows) = self.protocol_rows(id)
            && let Some(selected) = self.select_implementation_rows(protocol, name, rows, |row, target| bind(self.get_type(id), row, target))?
        {
            return Ok(Some(selected));
        }
        self.select_implementation_rows(protocol, name, protocol.blanket_implementations.as_slice(), |row, target| bind(Some(protocol), row, target))
    }

    fn bind_instance_receiver(
        &self, id: FunctionId, receiver: &TypeRef, argc: u8,
    ) -> Option<(FunctionId, Vec<TypeRef>)> {
        let function = self.get_function(id)?;
        if function.params.len() != usize::from(argc) + 1
            || self.get_string(function.params.first()?.name) != Some("self")
        {
            return None;
        }
        let args = if function.type_params.is_empty() {
            Vec::new()
        } else {
            function.receiver_type_arguments(receiver)?
        };
        Some((id, args))
    }

    /// Identify the protocol owning a member among this receiver's declared
    /// implementations. A bare selector in an older image must be unambiguous.
    pub(crate) fn protocol_member_owner(
        &self, receiver: TypeId, qualifiers: Option<&str>, method: &str, static_only: bool,
    ) -> ProtocolOwnerResult {
        let rows = self.protocol_rows(receiver).ok_or_else(|| {
            let selector = qualifiers.map_or_else(|| method.to_owned(), |q| format!("{q}.{method}"));
            format!("protocol call has unknown receiver {receiver:?} for `{selector}`")
        })?;
        let mut selected = None;
        for implementation in rows {
            let protocol = self.get_type(TypeId(implementation.protocol.0))
                .ok_or_else(|| "protocol implementation has no declaration".to_owned())?;
            if let Some(qualifiers) = qualifiers {
                let name = self.get_string(protocol.name)
                    .ok_or_else(|| "protocol declaration has no name".to_owned())?;
                let origin = protocol.origin_module.and_then(|id| self.get_string(id)).unwrap_or(&self.name);
                if !qualifiers.split('+').map(str::trim)
                    .any(|qualifier| (!qualifier.contains('.') && qualifier == name)
                        || verum_common::qualified_name::is_qualified_module_name(origin, name, qualifier))
                {
                    continue;
                }
            }
            if !protocol.variants.iter().any(|member| self.get_string(member.name) == Some(method)
                && (!static_only || member.method_dispatch.is_none_or(|dispatch|
                    dispatch.receiver == verum_ast::method_dispatch::ReceiverKind::None)))
            {
                continue;
            }
            if selected.is_some_and(|(previous, _)| previous != implementation.protocol) {
                return Err(format!("ambiguous declared protocol member `{method}` for {receiver:?}"));
            }
            selected = Some((implementation.protocol, !protocol.type_params.is_empty()));
        }
        Ok(selected)
    }

    /// A static type token supplies no self argument. Its lexical protocol
    /// selects the implementation from persisted metadata in either tier.
    pub(crate) fn static_protocol_method(
        &self, receiver: TypeId, selector: &str, argc: u8,
    ) -> Result<Option<FunctionId>, String> {
        self.static_protocol_method_with_owner(receiver, selector, argc, |qualifier, member| {
            self.protocol_member_owner(receiver, qualifier, member, true)
        })
    }

    fn static_protocol_method_with_owner(
        &self, receiver: TypeId, selector: &str, argc: u8,
        owner: impl FnOnce(Option<&str>, &str) -> ProtocolOwnerResult,
    ) -> Result<Option<FunctionId>, String> {
        let (qualifier, member) = if let Some(token) = selector.strip_prefix(crate::receiver_methods::STATIC_PROTOCOL_PREFIX)
            .or_else(|| selector.strip_prefix("dyn:"))
        {
            let (qualifier, member) = token.rsplit_once('.')
                .ok_or_else(|| format!("invalid static protocol selector `{selector}`"))?;
            (Some(qualifier), member)
        } else if selector.contains('.') {
            return Ok(None);
        } else {
            (None, selector)
        };
        if qualifier.is_none() && self.protocol_rows(receiver).is_none() {
            return Ok(None);
        }
        let missing = || format!("no static implementation of `{selector}` for {receiver:?}");
        let Some((protocol, _)) = owner(qualifier, member)? else {
            return if qualifier.is_some() { Err(missing()) } else { Ok(None) };
        };
        let id = self.implementation_method(receiver, protocol, member, None)?.ok_or_else(missing)?;
        let function = self.get_function(id).ok_or_else(missing)?;
        if function.params.len() != usize::from(argc)
            || function.params.first().is_some_and(|p| self.get_string(p.name) == Some("self"))
        {
            return Err(format!("static protocol member `{selector}` has a different parameter convention"));
        }
        Ok(Some(id))
    }

    /// Select a protocol member by its declaring vtable and actual receiver.
    /// The optional operand type separates repeated protocol implementations.
    pub fn implementation_method(
        &self, receiver: crate::types::TypeId, protocol: crate::types::ProtocolId,
        method: &str, operand: Option<crate::types::TypeId>,
    ) -> Result<Option<FunctionId>, String> {
        self.implementation_member(receiver, None, protocol, method, operand)
    }

    fn implementation_member(
        &self, receiver: TypeId, application: Option<&TypeRef>, protocol: ProtocolId,
        method: &str, operand: Option<TypeId>,
    ) -> Result<Option<FunctionId>, String> {
        self.select_implementation_member(receiver, protocol, method, |_, target| {
            if let Some(actual) = application
                && let Some(declared) = &target.source_receiver
                && !crate::mono::match_declared_types(declared, actual, &mut crate::mono::TypeSubstitution::empty())
            { return None; }
            if let Some(actual) = operand
                && let Some(formal) = target.semantic_parameter_types()
                    .and_then(|parameters| parameters.get(1)).and_then(Option::as_ref)
                && formal.base_type_id().is_some_and(|expected| expected != actual)
            { return None; }
            Some(target.id)
        })
    }

    /// Select one body and its evidence from the declaring protocol's exact vtable slot.
    fn select_implementation_member<T: PartialEq>(
        &self, receiver: TypeId, protocol: ProtocolId, method: &str,
        candidate: impl Fn(&crate::types::ProtocolImpl, &FunctionDescriptor) -> Option<T>,
    ) -> Result<Option<T>, String> {
        let Some(rows) = self.protocol_rows(receiver) else { return Ok(None) };
        let Some(declaration) = self.get_type(crate::types::TypeId(protocol.0)) else { return Ok(None) };
        self.select_implementation_rows(declaration, method, rows, |row, target| {
            if let Some(id) = receiver.word_carrier()
                && (target.parent_type != Some(id) || target.source_receiver != Some(TypeRef::Concrete(id)))
            {
                return None;
            }
            candidate(row, target)
        })
    }

    fn select_implementation_rows<'a, T: PartialEq>(
        &self, declaration: &TypeDescriptor, method: &str, rows: impl IntoIterator<Item = &'a crate::types::ProtocolImpl>,
        candidate: impl Fn(&crate::types::ProtocolImpl, &FunctionDescriptor) -> Option<T>,
    ) -> Result<Option<T>, String> {
        let mut slots = declaration.variants.iter().filter(|member| self.get_string(member.name) == Some(method));
        let Some(member) = slots.next() else { return Ok(None) };
        if slots.next().is_some() { return Err(format!("protocol declares competing members named `{method}`")); }
        let mut selected = None;
        for implementation in rows.into_iter().filter(|row| row.protocol.0 == declaration.id.0) {
            let Some(&raw) = implementation.methods.get(member.tag as usize) else { continue };
            if raw == u32::MAX { continue; }
            let id = FunctionId(raw);
            let target = self.get_function(id).filter(|f| f.id == id && f.has_definition())
                .ok_or_else(|| format!("protocol member `{method}` has no local definition in slot {raw}"))?;
            let Some(value) = candidate(implementation, target) else { continue };
            // A carried row from an older producer can put a different
            // method in this slot. Its declaration still identifies that body.
            if let Some(identity) = &target.declaration_identity
                && self.get_string(identity.source_name) != Some(method)
            {
                return Err(format!("protocol member `{method}` selects a different declared method in slot {}", member.tag));
            }
            if selected.as_ref().is_some_and(|other| other != &value) {
                return Err(format!("multiple implementations of `{method}` apply"));
            }
            selected = Some(value);
        }
        Ok(selected)
    }

    /// Returns the compiled method for the receiver and interned member after
    /// [`Self::resolve_protocol_dispatch`] has populated the dispatch table.
    #[inline]
    pub fn resolve_protocol_method(&self, type_id: u32, method: StringId) -> Option<FunctionId> {
        self.resolved_protocol_dispatch
            .get(&(type_id, method.0))
            .copied()
    }

    /// **T0146 LEG-R** — by-name face of
    /// [`Self::resolve_protocol_method`] for dispatch sites that carry
    /// the bare method as text (the `CallM` handler's `bare_method_name`).
    /// Read-only: the builder interned every mapped bare name, so a
    /// non-interned name can have no map entry by construction.
    #[inline]
    pub fn resolve_protocol_method_by_name(
        &self,
        type_id: u32,
        bare_method: &str,
    ) -> Option<FunctionId> {
        let sid = self.strings.lookup(bare_method)?;
        self.resolve_protocol_method(type_id, sid)
    }

    /// Resolve a custom 1-parameter (`&self`) `clone` body for a concrete heap
    /// record `type_id` in O(1) via [`Self::resolved_protocol_dispatch`]
    /// (falling back to a descriptor-name lookup only when
    /// `resolved_protocol_dispatch` has not been populated, e.g. standalone unit
    /// tests). Returns `None` when the type has no compiled 1-arg `clone` body.
    #[inline]
    pub fn resolve_clone_method(&self, type_id: u32) -> Option<FunctionId> {
        let fid = if let verum_common::Maybe::Some(sid) = self.clone_method_sid {
            self.resolved_protocol_dispatch
                .get(&(type_id, sid.0))
                .copied()?
        } else if self.resolved_protocol_dispatch.is_empty() {
            let td = self.get_type(TypeId(type_id))?;
            let tname = self.get_string(td.name)?;
            let base = tname.rsplit('.').next().unwrap_or(tname);
            let mut candidate = self
                .functions_named(&format!("{tname}.clone"))
                .find(|(_, f)| f.params.len() == 1 && f.bytecode_length > 0)
                .map(|(id, _)| id);
            if candidate.is_none() && base != tname {
                candidate = self
                    .functions_named(&format!("{base}.clone"))
                    .find(|(_, f)| f.params.len() == 1 && f.bytecode_length > 0)
                    .map(|(id, _)| id);
            }
            candidate?
        } else {
            return None;
        };
        let func = self.get_function(fid)?;
        if func.params.len() == 1 && func.bytecode_length > 0 {
            Some(fid)
        } else {
            None
        }
    }

    /// **T0106** — build the carried-fact protocol-dispatch map
    /// `(concrete TypeId, bare-method StringId) → concrete FunctionId`
    /// for every method reachable on every concrete type through its
    /// protocol impls (impl-block override) and the protocols' default
    /// methods. This is the precomputed form of the by-name walk in
    /// [`Self::find_type_method_or_protocol_default`] (the private
    /// resolver above), keyed on the ONE fact a `dyn P` carrier still
    /// carries at runtime — the receiver's concrete TypeId — so both
    /// tiers can restore protocol dispatch that codegen erased to the
    /// `Heap.m`/`Shared.m` wrapper spellings.
    ///
    /// Deterministic: single pass over the function table builds a
    /// name-keyed owner index; the type walk then binds each
    /// descriptor's method surface through it. Bare names are interned
    /// once, in sorted order (bake-nondeterminism discipline — the map
    /// itself is `#[serde(skip)]`, never baked). The type's own bodies
    /// (rank 0) win over protocol defaults (rank 1) via sorting and
    /// deduplication. Call after
    /// [`Self::resolve_external_bands`] on an EXECUTION assembly.
    ///
    /// T0146 LEG-R: the harvest is NAME-driven — `ProtocolImpl.methods`
    /// function ids are deliberately NOT consulted. Archive import
    /// copies those ids VERBATIM as archive-entry-local values (the
    /// protocol-slot contract requires their consumers to validate
    /// by name before dispatching, so stale ids fall through harmlessly), and the vbc finalize walker then
    /// remaps them *as if* they were ctx ids — so on every
    /// archive-driven assembly they may point at arbitrary functions.
    /// An id-driven harvest would turn that latent id-space untruth
    /// into silent wrong dispatch the moment the map is consulted;
    /// name+parent validation is the same discipline every other
    /// consumer of descriptor method ids already applies. This is the
    /// precomputed form of [`Self::find_method_by_receiver_type`]
    /// (`<TypeName>.<bare>` first, protocol defaults as gap-fill).
    ///
    /// Binding rules, each load-bearing:
    /// * bodyless functions are never bound — a descriptor-only stub
    ///   must not shadow the loud "method not found" path;
    /// * a candidate whose `parent_type` names a DIFFERENT type never
    ///   binds (SAME-NAME-PARENT-TIEBREAK-1: the stdlib carries twin
    ///   type names — two `Rational`s — and the receiver's TypeId is
    ///   the ground truth a name cannot express);
    /// * a parent-less candidate binds only when its owner base-name
    ///   names exactly ONE type descriptor (ambiguous bases resolve
    ///   only through an explicit parent stamp);
    /// * abstract-operator names (see [`is_abstract_operator_method`])
    ///   are excluded from the PROTOCOL-DEFAULT harvest: Eq/Ord/Hash/
    ///   Clone declarations are abstract — a protocol-side entry is a
    ///   placeholder whose body returns a constant, and binding it
    ///   converts a loud miss into a silent wrong answer (the
    ///   `Duration.eq → placeholder Eq.eq` shape the handler's
    ///   protocol-default fallback already refuses). The type's OWN
    ///   bodies for those names (rank 0) stay.
    ///
    /// Kill switch: `VERUM_DISABLE_PROTOCOL_DISPATCH=1`.
    /// Trace: `VERUM_TRACE_PROTOCOL_DISPATCH=1`.
    pub fn resolve_protocol_dispatch(&mut self) -> usize {
        if std::env::var_os("VERUM_DISABLE_PROTOCOL_DISPATCH").is_some() {
            return 0;
        }
        let trace = std::env::var_os("VERUM_TRACE_PROTOCOL_DISPATCH").is_some();
        let has_body = |desc: &FunctionDescriptor| -> bool {
            desc.bytecode_length > 0
                || desc
                    .instructions
                    .as_ref()
                    .map(|i| !i.is_empty())
                    .unwrap_or(false)
        };
        // Base-ify a type or owner spelling: strip generic args, then
        // any module qualification ("core.io.buffer.BufferCursor<T>"
        // → "BufferCursor").
        fn base_of(name: &str) -> &str {
            let no_generics = name.split('<').next().unwrap_or(name);
            no_generics.rsplit('.').next().unwrap_or(no_generics)
        }
        // ---- Owner index: ONE pass over the function table. ----
        // owner-base → bare → candidates in table order. Owners are
        // TYPE spellings (Upper-camel second-to-last segment); a
        // lowercase owner segment is a module-path piece
        // ("sys.linux.syscall.write") and never participates — the
        // namespace-shadow class this task exists to end.
        struct Cand {
            fid: u32,
            bodied: bool,
            parent: Option<TypeId>,
        }
        // Both names are slices of the same immutable string table. Keep
        // the common single declaration inline, retaining every overload.
        let mut owner_index = Map::<&str, Map<&str, SmallVec<[Cand; 1]>>>::new();
        // Runtime scalar aliases have one descriptor. Keep methods declared
        // under every scalar spelling only when their carried parent ID agrees.
        let mut scalar_methods = Map::<u32, List<(&str, u32)>>::new();
        for (idx, desc) in self.functions.iter().enumerate() {
            if crate::stub_ranges::is_stub_id(desc.id.0) {
                continue;
            }
            let Some(fname) = self.get_string(desc.name) else {
                continue;
            };
            // Technical/mangled names (band wrappers, tls init, …)
            // never participate in receiver-method dispatch.
            if fname.starts_with("__") {
                continue;
            }
            let mut segs = fname.rsplit('.');
            let (Some(bare), Some(owner_raw)) = (segs.next(), segs.next()) else {
                continue;
            };
            if bare.is_empty()
                || !owner_raw
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase())
            {
                continue;
            }
            let bodied = has_body(desc);
            if let Some(id) = TypeId::from_well_known_scalar_name(owner_raw)
                && desc.parent_type == Some(id)
                && bodied
            {
                scalar_methods
                    .entry(id.0)
                    .or_default()
                    .push((bare, idx as u32));
            }
            owner_index
                .entry(base_of(owner_raw))
                .or_default()
                .entry(bare)
                .or_default()
                .push(Cand {
                    fid: idx as u32,
                    bodied,
                    parent: desc.parent_type,
                });
        }
        // ---- Type-name ambiguity census. ----
        let mut has_implementations = false;
        let mut base_count = Map::<&str, u32>::new();
        for td in self.types.iter() {
            if let Some(tname) = self.get_string(td.name)
                && !tname.is_empty()
            {
                has_implementations |= !td.protocols.is_empty();
                *base_count.entry(base_of(tname)).or_insert(0) += 1;
            }
        }
        // Candidate picker for a (tid, owner-base) pair: first bodied
        // parent-matched candidate (table order = deterministic), else
        // — only when the base names exactly one descriptor — the
        // first bodied parent-less one. Parent-mismatched candidates
        // never bind.
        let pick = |cands: &[Cand], tid: u32, unique_base: bool| -> Option<u32> {
            cands
                .iter()
                .find(|c| c.bodied && c.parent.map(|p| p.0) == Some(tid))
                .or_else(|| {
                    if unique_base {
                        cands.iter().find(|c| c.bodied && c.parent.is_none())
                    } else {
                        None
                    }
                })
                .map(|c| c.fid)
        };
        // (tid, bare-name, rank, fid); rank 0 = the type's own body,
        // rank 1 = protocol default. String offsets do not sort lexically.
        let mut pending = List::<(u32, &str, u8, u32)>::new();
        // Only the first declaration of each remapped ID supplies defaults.
        // Index its own methods by descriptor position, never by a sparse ID.
        // An unnamed receiver cannot inherit, even if a later declaration
        // with its ID has a usable name.
        let mut surfaces = has_implementations.then(|| List::from_elem(None, self.types.len()));
        for (position, descriptor) in self.types.iter().enumerate() {
            let tid = descriptor.id.0;
            let Some(tname) = self.get_string(descriptor.name) else {
                continue;
            };
            if tname.is_empty() {
                continue;
            }
            let tbase = base_of(tname);
            let t_unique = base_count.get(&tbase) == Some(&1);
            let start = pending.len();
            // Rank 0 — the type's own method surface under its
            // canonical `<TypeName>.<bare>` spellings.
            if let Some(bares) = owner_index.get(&tbase) {
                for (&bare, cands) in bares.iter() {
                    if let Some(fid) = pick(cands, tid, t_unique) {
                        pending.push((tid, bare, 0, fid));
                    }
                }
            }
            if let Some(ref mut rows) = surfaces {
                // Scalar aliases and inherited methods are never defaults.
                rows[position] = Some(start..pending.len());
            }
            if let Some(id) = descriptor.canonical_scalar_type_id(tname)
                && let Some(methods) = scalar_methods.get(&id.0)
            {
                for &(bare, fid) in methods {
                    pending.push((tid, bare, 0, fid));
                }
            }
        }
        if let Some(rows) = surfaces {
            let positions = self.types.positions();
            // Rank 1 uses precisely the provider's rank 0 choice. The table
            // is complete before this walk, including forward references.
            // No receiver repeats overload resolution or name parsing.
            for (receiver, own) in self.types.iter().zip(rows.iter()) {
                if own.is_none() {
                    continue;
                }
                for edge in receiver.protocols.iter() {
                    let Some(range) = positions.get(TypeId(edge.protocol.0))
                        .and_then(|pos| rows[pos].as_ref())
                    else {
                        continue;
                    };
                    for index in range.clone() {
                        let (_, bare, _, fid) = pending[index];
                        if !is_abstract_operator_method(bare) {
                            pending.push((receiver.id.0, bare, 1, fid));
                        }
                    }
                }
            }
        }
        // Keep the lowest (rank, fid) for each (tid, name). Exact ties
        // contain identical bindings. Every spelling keeps its first use.
        pending.sort_unstable();
        pending.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        let count = pending.len();
        if trace {
            eprintln!("[protocol-dispatch] resolved {count} (tid,method) bindings");
            // Diagnostic dump: `VERUM_TRACE_PROTOCOL_DISPATCH=<substr>`
            // (any value other than "1") prints, for every type whose
            // base name contains <substr>, the descriptor identity and
            // each owner-index candidate with the pick verdict — the
            // triage surface for "why did (tid, bare) not bind".
            if let Some(filter) = std::env::var("VERUM_TRACE_PROTOCOL_DISPATCH")
                .ok()
                .filter(|v| v != "1")
            {
                for td in self.types.iter() {
                    let Some(tname) = self.get_string(td.name) else {
                        continue;
                    };
                    let tbase = base_of(tname);
                    if !tbase.contains(filter.as_str()) {
                        continue;
                    }
                    let uniq = base_count.get(&tbase).copied().unwrap_or(0);
                    eprintln!(
                        "[protocol-dispatch] type tid={} name='{}' base='{}' base_count={} protocols={}",
                        td.id.0,
                        tname,
                        tbase,
                        uniq,
                        td.protocols.len(),
                    );
                    if let Some(bares) = owner_index.get(&tbase) {
                        let mut sorted: List<_> = bares.iter().collect();
                        sorted.sort_unstable_by_key(|(bare, _)| **bare);
                        for (bare, candidates) in sorted {
                            for c in candidates {
                                let fname = self
                                    .functions
                                    .get(c.fid as usize)
                                    .and_then(|f| self.get_string(f.name))
                                    .unwrap_or("?");
                                eprintln!(
                                    "[protocol-dispatch]   cand bare='{}' fid={} '{}' bodied={} parent={:?} -> {}",
                                    bare,
                                    c.fid,
                                    fname,
                                    c.bodied,
                                    c.parent.map(|p| p.0),
                                    if c.bodied && c.parent.map(|p| p.0) == Some(td.id.0) {
                                        "PARENT-MATCH"
                                    } else if c.bodied && c.parent.is_none() && uniq == 1 {
                                        "UNIQUE-BASE"
                                    } else {
                                        "reject"
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
        drop(owner_index);
        // Probe the string table once per winning spelling. Only absent
        // names must cross the borrow boundary. Keep them in first-use
        // order so append-only interning assigns exactly the same offsets.
        enum Selector {
            Existing(StringId),
            Missing(usize),
        }
        let mut map = HashMap::with_capacity(count);
        let mut selectors = Map::<&str, Selector>::new();
        let mut missing = List::<(Text, SmallVec<[(u32, FunctionId); 1]>)>::new();
        for (tid, bare, _, raw) in pending {
            let selector = selectors.entry(bare).or_insert_with(|| {
                if let Some(id) = self.strings.lookup(bare) {
                    Selector::Existing(id)
                } else {
                    let slot = missing.len();
                    missing.push((Text::from(bare), SmallVec::new()));
                    Selector::Missing(slot)
                }
            });
            match *selector {
                Selector::Existing(id) => { map.insert((tid, id.0), FunctionId(raw)); }
                Selector::Missing(slot) => missing[slot].1.push((tid, FunctionId(raw))),
            }
        }
        for (name, methods) in missing {
            // Each absent spelling was selected once. Transfer the buffer
            // that carried it across the immutable table borrow.
            let sid = self.strings.append_absent(name);
            for (tid, target) in methods {
                map.insert((tid, sid.0), target);
            }
        }
        debug_assert_eq!(map.len(), count);
        self.resolved_protocol_dispatch = map;
        self.clone_method_sid = self.strings.lookup("clone").into();
        count
    }

    /// **T0103 LEG-2b** — materialize registry-intrinsic wrapper bodies
    /// for band names that [`Self::resolve_external_bands`] could NOT
    /// resolve against the function table.
    ///
    /// Cross-module calls to intrinsic fn-forms are recorded under the
    /// MOUNTING module's spelling (`core.base.primitives.eq` for
    /// `core.intrinsics.arithmetic.eq`), which shares only the bare
    /// last segment with the defining registration — outside ranked
    /// suffix resolution by design (a bare-name rank would be the
    /// shadowing hazard of T0231). When such a name's bare segment IS a
    /// registered intrinsic, the registry is the semantic authority
    /// (intrinsic-dispatch-contract §1): synthesize a wrapper body via
    /// [`crate::intrinsics::expand::expand_intrinsic_wrapper`], append
    /// it to the function table, and bind the band id to it. Both
    /// tiers then execute/lower the same body — the AOT const-zero
    /// degrade and the Tier-0 `FunctionNotFound` panic for this class
    /// disappear together.
    ///
    /// Scope guards, each load-bearing:
    /// * only `core.`-rooted names — a user function that happens to
    ///   end in `.eq` can never be hijacked;
    /// * only names ranked resolution MISSED — a real body (user or
    ///   stdlib, template or specialization) always wins;
    /// * only registry-covered bare names with a synthesizable
    ///   strategy — everything else stays loudly unresolved for the
    ///   absent-bodies policy (T0103 LEG-3).
    ///
    /// Call after [`Self::resolve_external_bands`] on an EXECUTION
    /// assembly (interp module, AOT pre-lowering module). Deliberately
    /// NOT part of `resolve_external_bands` itself so archive
    /// *encoding* paths never serialize synthesized bodies (bake
    /// byte-identity, defect-class §40).
    ///
    /// Kill switch: `VERUM_DISABLE_INTRINSIC_WRAPPERS=1`.
    /// Trace: `VERUM_TRACE_BAND_WRAPPER=1`.
    pub fn synthesize_intrinsic_band_wrappers(&mut self) -> usize {
        if self.external_function_names.is_empty() {
            return 0;
        }
        // This public module can have changed since band resolution. A
        // duplicate, ambiguous or local id is never an unbound import.
        let declarations = self.external_declaration_targets();
        self.synthesize_import_wrappers(Some(&declarations))
    }

    /// Only a freshly decoded executable may omit the declaration table.
    /// Strict admission has then rejected every invalid record and bound
    /// every definition, so all remaining references are imports.
    pub(crate) fn synthesize_import_wrappers(
        &mut self,
        declarations: Option<&Map<u32, ExternalTarget>>,
    ) -> usize {
        if self.external_function_names.is_empty()
            || std::env::var_os("VERUM_DISABLE_INTRINSIC_WRAPPERS").is_some()
        {
            return 0;
        }
        // A position in this module's string table survives append-only
        // wrapper synthesis. Resolve offsets once, then sort in place on
        // borrowed spellings without hashing them in each comparison.
        let mut pending: List<(u32, usize)> = self
            .external_function_names
            .iter()
            .filter(|(fid, _)| !self.resolved_band_map.contains_key(&fid.0))
            .filter(|(fid, _)| declarations.is_none_or(|table| {
                matches!(table.get(&fid.0), Some(ExternalTarget::Imported))
            }))
            .filter_map(|(fid, sid)| {
                let pos = self.strings.position(*sid)?;
                self.strings.at_position(pos)?.starts_with("core.").then_some((fid.0, pos))
            })
            .collect();
        if pending.is_empty() {
            return 0;
        }
        pending.sort_unstable_by_key(|&(band_id, pos)| (self.strings.at_position(pos), band_id));

        let trace = std::env::var_os("VERUM_TRACE_BAND_WRAPPER").is_some();
        // Wrappers register under a DOTLESS technical name
        // (`__band_wrapper$core$base$primitives$eq`): the only route to
        // a wrapper is the band map. A dotted registration would join
        // the `find_function_by_name` suffix-scan universe (`…ends_with
        // (".primitives.eq")`) and could silently capture OTHER
        // modules' re-export spellings — the loud-to-wrong inversion
        // this leg must never introduce.
        let mut mangled = Text::new();
        // Idempotence across map recomputes: the post-mono
        // `resolve_external_bands` wipes the map, and mangled names are
        // deliberately invisible to ranked resolution — reuse an
        // already-synthesized wrapper instead of appending a duplicate.
        // No descriptor can have a name absent from the string table.
        // Defer the wrapper census until the first possible reuse.
        let mut wrappers = Map::<StringId, FunctionId>::new();
        let mut scanned = false;
        let original_len = self.functions.len();
        let original_end = self.strings.serialized_size();
        let mut bound = 0usize;
        // Every band was checked independently above. Equal spellings
        // share their target decision: additions here are dotless wrappers,
        // so they cannot introduce a competing qualified declaration.
        for group in pending.as_slice().chunk_by(|a, b| a.1 == b.1) {
            let pos = group[0].1;
            let Some(name) = self.strings.at_position(pos) else { continue };
            // T1688: an unresolved spelling may be an imported declaration,
            // but its leaf cannot identify the owner. In particular, `.new`
            // must never choose whichever constructor was merged first.
            // Alias IDs are archive-local; only a carried qualified target and
            // its exact executable descriptor authorize this fallback. More
            // than one target intent may be carried for the same alias.
            if let Some(target) = self.mounted_call_target(name) {
                for &(band_id, _) in group {
                    if let ExternalTarget::Defined(slot) = target {
                        if trace {
                            eprintln!("[band-wrapper] {name}: carried declaration resolves to fn#{slot}");
                        }
                        self.resolved_band_map.insert(band_id, FunctionId(slot));
                        bound += 1;
                    } else if trace {
                        eprintln!("[band-wrapper] {name}: no unambiguous carried declaration");
                    }
                }
                // No missing or ambiguous alias can authorize a same-leaf intrinsic.
                continue;
            }
            // A bare suffix cannot authorize a raw address operation.
            // Check before reusing a wrapper, too. A wire name alone does
            // not certify a selected intrinsic declaration.
            let bare = Self::last_segment(name);
            let info = crate::intrinsics::lookup_intrinsic(bare);
            if let Some(info) = &info
                && let crate::intrinsics::registry::CodegenStrategy::InlineSequence(sequence) =
                    info.intrinsic.strategy
                && sequence.raw_word_opcode().is_some()
            {
                continue;
            }
            mangled.clear();
            mangled.push_str("__band_wrapper");
            for part in name.split('.') {
                mangled.push('$');
                mangled.push_str(part);
            }
            let existing = self.strings.lookup(mangled.as_str());
            if !scanned && existing.is_some_and(|id| id.0 < original_end) {
                // Ignore dangling names in an assembled module even if
                // appending a wrapper has since made their offsets valid.
                for (idx, desc) in self.functions.iter().take(original_len).enumerate() {
                    if desc.name.0 < original_end
                        && let Some(spelling) = self.get_string(desc.name)
                        && spelling.starts_with("__band_wrapper$")
                        && let Some(key) = self.strings.lookup(spelling)
                    {
                        wrappers.insert(key, FunctionId(idx as u32));
                    }
                }
                scanned = true;
            }
            let fid = if let Some(fid) = existing.and_then(|id| wrappers.get(&id).copied()) {
                fid
            } else {
                let Some(info) = info else { continue; };
                let Some(body) =
                    crate::intrinsics::expand::expand_intrinsic_wrapper(info.intrinsic)
                else {
                    continue;
                };
                let bytecode_offset = self.bytecode.len() as u32;
                let bytecode_length =
                    crate::bytecode::encode_instructions(&body.instructions, &mut self.bytecode)
                        as u32;
                let name_id = existing.unwrap_or_else(|| self.intern_string(mangled.as_str()));
                let params: smallvec::SmallVec<[ParamDescriptor; 4]> = (0..info
                    .intrinsic
                    .param_count)
                    .map(|_| ParamDescriptor {
                        name: StringId::EMPTY,
                        type_ref: crate::types::TypeRef::Concrete(crate::types::TypeId::INT),
                        is_mut: false,
                        default: None,
                        type_name: StringId::EMPTY,
                    })
                    .collect();
                let desc = FunctionDescriptor {
                    has_source_body: false,
                    owned_value_parameters: false,
                    closure_capture_count: None,
                    invocation_type_params: 0,
                    value_uses: None,
                    semantic_params: None,
                    semantic_return: None,
                    source_receiver: None,
                    source_signature: None,
                    source_definition: None,
            declaration_identity: None,
                    explicit_type_param_ids: Vec::new(),
                    id: FunctionId(self.functions.len() as u32),
                    name: name_id,
                    parent_type: None,
                    type_params: smallvec::SmallVec::new(),
                    params,
                    return_type: crate::types::TypeRef::Concrete(crate::types::TypeId::INT),
                    contexts: smallvec::SmallVec::new(),
                    properties: crate::types::PropertySet::default(),
                    bytecode_offset,
                    bytecode_length,
                    locals_count: 0,
                    register_count: body.register_count,
                    max_stack: 0,
                    is_inline_candidate: true,
                    is_generic: false,
                    visibility: crate::types::Visibility::Public,
                    is_generator: false,
                    yield_type: None,
                    suspend_point_count: 0,
                    calling_convention: Default::default(),
                    optimization_hints: Default::default(),
                    instructions: Some(body.instructions),
                    func_id_base: 0,
                    debug_variables: Vec::new(),
                    is_test: false,
                    is_gpu_only: false,
                    intrinsic_name: None,
                    is_const: false,
                    register_type_hints: Vec::new(),
                    return_type_name: None,
                    origin_module: None,
                };
                let fid = self.add_function(desc);
                if trace && let Some(name) = self.strings.at_position(pos) {
                    eprintln!(
                        "[band-wrapper] synthesized `{}` (bare `{}`, registered `{}`) as fn#{} ({} instrs, {} regs)",
                        name,
                        Self::last_segment(name),
                        mangled,
                        fid.0,
                        self.functions[fid.0 as usize]
                            .instructions
                            .as_ref()
                            .map(|i| i.len())
                            .unwrap_or(0),
                        self.functions[fid.0 as usize].register_count,
                    );
                }
                wrappers.insert(name_id, fid);
                fid
            };
            for &(band_id, _) in group {
                self.resolved_band_map.insert(band_id, fid);
                bound += 1;
                if trace {
                    eprintln!("[band-wrapper] band id {:#x} -> fn#{}", band_id, fid.0);
                }
            }
        }
        if self.functions.len() != original_len {
            self.finalize_header();
        }
        bound
    }

    /// Ranked qualified-name resolution over THIS module's function
    /// table (T0103 LEG-2a) — the module-level twin of the loader's
    /// `ArchiveBodyRemap::qualified_suffix_chase` (codegen/mod.rs), so
    /// the AOT lowering's band-id name chase resolves with the same
    /// power the interpreter's merge path has. Order:
    ///
    ///  1. exact name (`find_function_by_name` — bodied beats stub);
    ///  2. progressive head-strip: leading lower-case module segments
    ///     may be spelled in the recorded name but absent from the
    ///     registration key (`core.time.Instant.now` recorded,
    ///     `Instant.now` registered) — exact probe per stripped level,
    ///     at least two segments kept;
    ///  3. ranked `.suffix` scan for the inverse shape (`Mutex.new`
    ///     recorded, `core.sync.mutex.Mutex.new` registered): bodied
    ///     beats stub, then fewest dots, then module-parent before
    ///     type-parent, then lexicographic — the stable tie-break
    ///     every ranked resolver in the toolchain uses.
    ///
    /// NOTE: the loader chase ranks over PRE-merge ctx/archive
    /// indexes; this one ranks over the merged table. Unifying those
    /// universes is T0144's resolution-map work — keep the ranking
    /// DISCIPLINE identical when touching either.
    pub fn resolve_function_by_name_ranked(&self, name: &str) -> Option<FunctionId> {
        if let Some(fid) = self.find_function_by_name(name) {
            return Some(fid);
        }
        if !name.contains('.') {
            return None;
        }
        // Step 2: progressive head-strip of module-shaped segments.
        let segs: Vec<&str> = name.split('.').collect();
        for k in 1..segs.len().saturating_sub(1) {
            if !segs[k - 1]
                .chars()
                .next()
                .map(|c| c.is_ascii_lowercase())
                .unwrap_or(false)
            {
                break;
            }
            let stripped = segs[k..].join(".");
            if let Some(fid) = self.find_function_by_name(&stripped) {
                return Some(fid);
            }
        }
        // Step 3: ranked suffix scan (also try the `core.`-stripped
        // spelling as the suffix floor, mirroring the loader).
        let target: &str = match name.strip_prefix("core.") {
            Some(stripped) if stripped.contains('.') => stripped,
            _ => name,
        };
        let has_body = |desc: &crate::module::FunctionDescriptor| -> bool {
            desc.bytecode_length > 0
                || desc
                    .instructions
                    .as_ref()
                    .map(|i| !i.is_empty())
                    .unwrap_or(false)
        };
        let parent_is_module = |k: &str| -> bool {
            let ks: Vec<&str> = k.split('.').collect();
            ks.len() >= 2
                && ks[ks.len() - 2]
                    .chars()
                    .next()
                    .map(|c| c.is_ascii_lowercase())
                    .unwrap_or(false)
        };
        let mut best: Option<(bool, usize, bool, &str, FunctionId)> = None;
        for (_, desc, key) in self.functions_with_suffix(target) {
            if crate::stub_ranges::is_stub_id(desc.id.0) || key == target {
                continue;
            }
            let cand = (
                !has_body(desc),          // bodied first (false < true)
                key.matches('.').count(), // fewest dots
                !parent_is_module(key),   // module-parent first
                key,                      // lexicographic
                desc.id,
            );
            let better = match &best {
                None => true,
                Some(b) => (cand.0, cand.1, cand.2, cand.3) < (b.0, b.1, b.2, b.3),
            };
            if better {
                best = Some(cand);
            }
        }
        best.map(|(_, _, _, _, fid)| fid)
    }

    /// Resolve a function id by name, with a deterministic tie-break among
    /// same-named entries (see the ARCH-P2 note below).
    pub fn find_function_by_name(&self, name: &str) -> Option<FunctionId> {
        // ARCH-P2 step 0b (dispatch tie-break determinism): among
        // SAME-NAMED entries the winner used to be "lowest id" — an
        // interning-order artifact that made runtime dispatch depend
        // on bake layout (re-idding flipped stub-vs-real winners; the
        // 39-test signature that gated id canonicalization). Canonical
        // rule: a REAL BODY (bytecode/instructions present) beats a
        // synthesized stub regardless of position; ids only break
        // exact ties (same name, same bodiedness — semantically
        // interchangeable).
        let has_body = |desc: &crate::module::FunctionDescriptor| -> bool {
            desc.bytecode_length > 0
                || desc
                    .instructions
                    .as_ref()
                    .map(|i| !i.is_empty())
                    .unwrap_or(false)
        };
        // Exact match first
        // Candidates come from the by-name index, in table order, so this
        // walks the two or three functions that share the name instead of
        // every function in the module. Same order, same tie-break, same
        // answer — see `fn_idx_by_name`.
        // VERUM_NO_FN_INDEX=1 forces the pre-index linear scan. Kept, not
        // scaffolding: an index that answers differently from the scan it
        // replaced is a silent change of meaning, and comparing two BUILDS
        // cannot separate it from everything else in the tree. This makes
        // the comparison possible inside one binary, which is how the
        // equivalence here was established.
        let scan_all = std::env::var_os("VERUM_NO_FN_INDEX").is_some();
        // Iterate the borrowed buckets directly. A common last segment can
        // have hundreds of candidates, even if the first body already wins.
        // The scan control must neither consult nor initialize either index.
        let candidates = |suffix: bool| {
            let indexed = if scan_all {
                &[][..]
            } else if suffix {
                self.function_indices_by_last_segment(Self::last_segment(name))
            } else {
                self.function_indices_named(name)
            };
            let end = if scan_all { self.functions.len() as u32 } else { 0 };
            (0..end).chain(indexed.iter().copied())
        };
        let mut exact: Option<(bool, u32)> = None;
        for idx in candidates(false) {
            let Some(desc) = self.functions.get(idx as usize) else {
                continue;
            };
            if scan_all && self.get_string(desc.name) != Some(name) {
                continue;
            }
            {
                let bodied = has_body(desc);
                match exact {
                    None => exact = Some((bodied, idx)),
                    Some((false, _)) if bodied => {
                        exact = Some((true, idx))
                    }
                    _ => {}
                }
                if bodied {
                    // First bodied match is canonical — no later entry
                    // can outrank it.
                    break;
                }
            }
        }
        if let Some((_, idx)) = exact {
            return Some(FunctionId(idx));
        }
        // Suffix match: ".name" against fully-qualified registrations.
        //
        // Candidates come from the last-segment index, in table order,
        // so this walks the handful of functions that could end with
        // `.name` instead of every function in the module. Same order,
        // same tie-break, same answer — see `fn_idx_by_last_segment`
        // for why keying on the last segment yields a superset of the
        // matches, and `VERUM_NO_FN_INDEX=1` below for the control.
        //
        // This was the half the exact arm's index had left behind, and
        // it is quadratic where it matters: `resolve_external_bands`
        // calls this once per external band entry, and each call was a
        // full descriptor walk with a `get_string` hash lookup per
        // descriptor. Measured on `1049_barrier_sync.vr`, a 30 s
        // sample of the compile lands here — `module.rs` suffix scan →
        // `get_string` → `StringTable::get` → SipHash — and the spec
        // does not finish inside 200 s.
        if name.contains('.') {
            let mut sfx: Option<(bool, u32)> = None;
            for idx in candidates(true) {
                let Some(desc) = self.functions.get(idx as usize) else {
                    continue;
                };
                if let Some(fname) = self.get_string(desc.name)
                    && fname.strip_suffix(name).is_some_and(|prefix| prefix.ends_with('.'))
                {
                    let bodied = has_body(desc);
                    match sfx {
                        None => sfx = Some((bodied, idx)),
                        Some((false, _)) if bodied => {
                            sfx = Some((true, idx))
                        }
                        _ => {}
                    }
                    if bodied {
                        break;
                    }
                }
            }
            if let Some((_, idx)) = sfx {
                return Some(FunctionId(idx));
            }
        }
        None
    }

    /// Like [`find_function_by_name`] but always tries a `.name`
    /// suffix match against fully-qualified registrations even when
    /// the input doesn't contain a dot.  Returns `Some` only when
    /// EXACTLY ONE function ends with `.name` (otherwise the lookup
    /// would be ambiguous — multiple stdlib types might define a
    /// method with the same simple name and silently picking one
    /// would mask a bug class as a wrong-dispatch).
    ///
    /// Used by the interpreter's method-dispatch fallback when
    /// codegen emitted a CallM with a BARE method name (because
    /// `infer_expr_type_name` couldn't statically determine the
    /// receiver's type at codegen time).
    pub fn find_function_by_unique_bare_suffix(&self, bare_name: &str) -> Option<FunctionId> {
        // SOUNDNESS (task #io-1 dispatcher leg): namespace-shaped free
        // fns (sys.linux.syscall.read, sys.darwin.libsystem.safe_write,
        // core.io.fs.write, core.io.file.write, core.shell.builtins.write,
        // etc.) CANNOT be invoked as instance methods — even when their
        // qualified name ends with a common method suffix (`.read` /
        // `.write` / `.close` / `.seek` / `.flush`).  When a user
        // method-call site emits a bare CallM (because the codegen
        // couldn't extract the receiver's static type), the
        // bare-suffix scan was previously accepting these free fns as
        // targets, mis-dispatching `s.write(buf)` for `s: Sink` to
        // `sys.linux.syscall.write`.  Reject them here so the scan
        // falls through to the legitimate user-typed method.
        // Architectural rule pinned in source: namespace-qualified
        // free fns (sys / core.sys / core.io.fs / core.io.file /
        // core.shell / core.net / core.database) participate ONLY in
        // `Call(fn_id)` dispatch, never in `CallM(receiver, method_id)`
        // bare-suffix scan.
        let is_namespace_shadow = |fname: &str| -> bool {
            fname.starts_with("sys.")
                || fname.starts_with("core.sys.")
                || fname.starts_with("core.io.fs.")
                || fname.starts_with("core.io.file.")
                || fname.starts_with("core.shell.")
                || fname.starts_with("core.net.")
                || fname.starts_with("core.database.")
        };
        if let Some(id) = self.find_function_by_name(bare_name) {
            // Don't accept a bare-name exact match that is itself a
            // namespace shadow.
            if let Some(desc) = self.functions.get(id.0 as usize)
                && let Some(fname) = self.get_string(desc.name)
                && is_namespace_shadow(fname)
            {
                // Fall through to suffix-scan in the namespace-shadow case.
            } else {
                return Some(id);
            }
        }
        let mut matches = self.functions_with_suffix(bare_name)
            .filter(|(_, _, name)| *name != bare_name && !is_namespace_shadow(name));
        let (id, _, _) = matches.next()?;
        matches.next().is_none().then_some(id)
    }

    /// TypeId-aware bare-name lookup for the runtime method-dispatch
    /// fallback.  When codegen emits a CallM with a BARE method name
    /// (because `infer_expr_type_name` couldn't statically determine
    /// the receiver's type), the user-compiled body lives under
    /// `<TypeName>.<bare>` in the function table — `find_function_by_name`
    /// misses it because the exact match fails and suffix-match is
    /// gated on `.` in the input.
    ///
    /// This helper takes the receiver's runtime TypeId, walks the
    /// type table to recover the type name, then looks up
    /// `<type_name>.<bare>` exactly.  Returns None when the TypeId
    /// has no descriptor in this module (stdlib types are NOT
    /// imported into user modules — only the methods they declare).
    pub fn find_method_by_receiver_type(
        &self,
        receiver_type: TypeId,
        bare_method: &str,
    ) -> Option<FunctionId> {
        // Built-in TypeIds (Range/List/Map/Set/Maybe/Result/...) are
        // allocated as constants in `crate::types::TypeId::*` — they
        // don't have a matching `TypeDescriptor` in `self.types` unless
        // the archive explicitly registered one. Resolve their canonical
        // name first so the qualified-lookup fast-path can succeed
        // before the descriptor walk falls through. Pairs with task
        // #134: stdlib types whose method-table lives outside the
        // Tier-0 inline dispatcher (e.g. `Range.collect` → Iterator's
        // default `collect` body in core.base.iterator) need this
        // name-resolved entrypoint.
        let builtin_name: Option<&'static str> = match receiver_type {
            TypeId::RANGE => Some("Range"),
            TypeId::LIST => Some("List"),
            TypeId::MAP => Some("Map"),
            TypeId::SET => Some("Set"),
            TypeId::DEQUE => Some("Deque"),
            TypeId::MAYBE => Some("Maybe"),
            TypeId::RESULT => Some("Result"),
            TypeId::HEAP => Some("Heap"),
            TypeId::SHARED => Some("Shared"),
            TypeId::TEXT => Some("Text"),
            TypeId::CHANNEL => Some("Channel"),
            _ => None,
        };
        if let Some(name) = builtin_name {
            let qualified = format!("{}.{}", name, bare_method);
            if let Some(id) = self.find_function_by_name(&qualified) {
                return Some(id);
            }
        }
        let descriptor = match self.types.iter().find(|t| t.id == receiver_type) {
            Some(d) => d,
            None => {
                // No descriptor for the receiver — built-in or otherwise.
                // For built-in receivers we already attempted the name
                // path above; for non-builtin unknown TypeIds there's
                // nothing more to do.
                return None;
            }
        };
        if let Some(type_name) = self.get_string(descriptor.name) {
            let qualified = format!("{}.{}", type_name, bare_method);
            if let Some(id) = self.find_function_by_name(&qualified) {
                return Some(id);
            }
        }
        // Protocol-default-method fallback. When `<Type>.<method>`
        // doesn't exist (e.g. `Range.collect` — `collect` is a
        // default method on `Iterator`, not overridden by Range), walk
        // the protocols this type implements and try
        // `<ProtocolName>.<method>` for each. ProtocolId is an index
        // into the same type table (protocols are types), so the name
        // lookup uses the same shape as the receiver-type path.
        let bare_suffix = format!(".{}", bare_method);
        for protocol_impl in descriptor.protocols.iter() {
            // Prefer the impl-block override: scan its method-id list
            // for a function whose name ends with `.<bare_method>`.
            for raw in protocol_impl.methods.iter().copied() {
                if let Some(desc) = self.functions.get(raw as usize)
                    && let Some(fname) = self.get_string(desc.name)
                    && (fname == bare_method || fname.ends_with(&bare_suffix))
                {
                    return Some(FunctionId(raw));
                }
            }
            // Fall back to the protocol's default method (declared on
            // the protocol type itself, not the impl block).
            let proto_name = self
                .types
                .iter()
                .find(|t| t.id.0 == protocol_impl.protocol.0)
                .and_then(|t| self.get_string(t.name));
            if let Some(name) = proto_name {
                let qualified = format!("{}.{}", name, bare_method);
                if let Some(id) = self.find_function_by_name(&qualified) {
                    return Some(id);
                }
            }
        }
        None
    }

    /// Adds a constant to the pool.
    pub fn add_constant(&mut self, constant: Constant) -> ConstId {
        let id = ConstId(self.constants.len() as u32);
        self.constants.push(constant);
        id
    }

    /// Gets a constant by ID.
    pub fn get_constant(&self, id: ConstId) -> Option<&Constant> {
        self.constants.get(id.0 as usize)
    }

    /// Appends bytecode and returns the offset.
    pub fn append_bytecode(&mut self, code: &[u8]) -> u32 {
        let offset = self.bytecode.len() as u32;
        self.bytecode.extend_from_slice(code);
        offset
    }

    /// Sets profile-related flags based on the compilation profile.
    ///
    /// This method sets the following flags based on the profile:
    /// - `NOT_INTERPRETABLE`: Systems profile modules cannot be interpreted
    /// - `SYSTEMS_PROFILE`: Marks modules compiled with Systems profile
    /// - `EMBEDDED_TARGET`: Marks modules for embedded/bare-metal targets
    ///
    /// # Arguments
    ///
    /// * `is_interpretable` - Whether the module can be executed by VBC interpreter
    /// * `is_systems_profile` - Whether this is a Systems profile build (low-level code)
    /// * `is_embedded` - Whether this targets embedded/bare-metal
    ///
    /// V-LLSI (Verum Low-Level System Interface): Sets execution profile flags that control
    /// bytecode layout and feature availability. Systems profile enables raw pointers, inline
    /// assembly, and interrupt handlers. Embedded profile disables heap allocation and OS APIs.
    /// Interpretable flag ensures bytecode can run in Tier 0 interpreter (no AOT-only features).
    pub fn set_profile_flags(
        &mut self,
        is_interpretable: bool,
        is_systems_profile: bool,
        is_embedded: bool,
    ) {
        // Systems profile: NOT interpretable, VBC is intermediate IR only
        if !is_interpretable {
            self.header.flags |= VbcFlags::NOT_INTERPRETABLE;
        }

        // Mark systems profile modules
        if is_systems_profile {
            self.header.flags |= VbcFlags::SYSTEMS_PROFILE;
        }

        // Mark embedded targets
        if is_embedded {
            self.header.flags |= VbcFlags::EMBEDDED_TARGET;
            // Embedded targets are also not interpretable
            self.header.flags |= VbcFlags::NOT_INTERPRETABLE;
        }
    }

    /// Publish the in-memory section counts and feature flags after a producer
    /// finishes building or transforming the module.
    pub(crate) fn finalize_header(&mut self) {
        self.header.type_table_count = self.types.len() as u32;
        self.header.function_table_count = self.functions.len() as u32;
        self.header.constant_pool_count = self.constants.len() as u32;
        self.update_flags();
    }

    /// Updates module flags based on content.
    pub fn update_flags(&mut self) {
        // Preserve profile flags that were set via set_profile_flags
        let profile_flags = self.header.flags
            & (VbcFlags::NOT_INTERPRETABLE | VbcFlags::SYSTEMS_PROFILE | VbcFlags::EMBEDDED_TARGET);

        let mut flags = profile_flags;

        // Check if any function is generic
        if self.functions.iter().any(|f| f.is_generic) {
            flags |= VbcFlags::HAS_GENERICS;
        }

        // Check if there are precompiled specializations
        if !self.specializations.is_empty() {
            flags |= VbcFlags::HAS_PRECOMPILED_SPECS;
        }

        // Check for async functions
        if self
            .functions
            .iter()
            .any(|f| f.properties.contains(PropertySet::ASYNC))
        {
            flags |= VbcFlags::HAS_ASYNC;
        }

        // Check for context usage
        if self.functions.iter().any(|f| !f.contexts.is_empty()) {
            flags |= VbcFlags::HAS_CONTEXTS;
        }

        // A GPU-only declaration may contain only scalar operations.
        if self
            .functions
            .iter()
            .any(|f| f.is_gpu_only || f.properties.contains(PropertySet::GPU))
        {
            flags |= VbcFlags::HAS_GPU;
        }

        // Check if debug info present
        if self.source_map.is_some() {
            flags |= VbcFlags::DEBUG_INFO;
        }

        // Check for FFI usage
        if !self.ffi_symbols.is_empty() {
            flags |= VbcFlags::HAS_FFI;
        }

        self.header.flags = flags;
    }

    // ========================================================================
    // FFI Methods
    // ========================================================================

    /// Adds an FFI library.
    pub fn add_ffi_library(&mut self, library: FfiLibrary) -> FfiLibraryId {
        let id = FfiLibraryId(self.ffi_libraries.len() as u16);
        self.ffi_libraries.push(library);
        id
    }

    /// Gets an FFI library by ID.
    pub fn get_ffi_library(&self, id: FfiLibraryId) -> Option<&FfiLibrary> {
        self.ffi_libraries.get(id.0 as usize)
    }

    /// Adds an FFI symbol.
    pub fn add_ffi_symbol(&mut self, symbol: FfiSymbol) -> FfiSymbolId {
        let id = FfiSymbolId(self.ffi_symbols.len() as u32);
        self.ffi_symbols.push(symbol);
        id
    }

    /// Gets an FFI symbol by ID.
    pub fn get_ffi_symbol(&self, id: FfiSymbolId) -> Option<&FfiSymbol> {
        self.ffi_symbols.get(id.0 as usize)
    }

    /// Looks up an FFI symbol by name.
    pub fn find_ffi_symbol(&self, name: &str) -> Option<FfiSymbolId> {
        for (idx, sym) in self.ffi_symbols.iter().enumerate() {
            if let Some(sym_name) = self.strings.get(sym.name)
                && sym_name == name
            {
                return Some(FfiSymbolId(idx as u32));
            }
        }
        None
    }

    /// Adds an FFI struct layout.
    pub fn add_ffi_layout(&mut self, layout: FfiStructLayout) -> u32 {
        let id = self.ffi_layouts.len() as u32;
        self.ffi_layouts.push(layout);
        id
    }

    /// Gets an FFI struct layout by index.
    pub fn get_ffi_layout(&self, idx: u32) -> Option<&FfiStructLayout> {
        self.ffi_layouts.get(idx as usize)
    }

    /// Returns true if this module uses FFI.
    pub fn has_ffi(&self) -> bool {
        !self.ffi_symbols.is_empty()
    }
}

/// Operator-protocol method names whose protocol-side declarations are
/// ABSTRACT — Eq/Ord/Hash/Clone bodies are always provided by the
/// implementer; any protocol-side function entry under these names is a
/// placeholder stub (e.g. an `Eq.eq` that returns `false`
/// unconditionally). ONE authority (T0146): consulted by
/// [`VbcModule::resolve_protocol_dispatch`]'s default harvest AND by
/// the interpreter's protocol-default dispatch fallback
/// (`method_dispatch.rs`) so both refusals can never drift.
pub fn is_abstract_operator_method(bare: &str) -> bool {
    matches!(
        bare,
        "eq" | "ne" | "cmp" | "partial_cmp" | "lt" | "le" | "gt" | "ge" | "hash" | "clone"
    )
}

// ============================================================================
// String Table
// ============================================================================

const STRING_PAGE_DENSE_LIMIT: usize = 65_536;

/// Every spelling starts with a four-byte length, so two starts can never
/// share a four-byte interval. Keep only occupied pages of 32 intervals.
/// Even a very large spelling costs one bit on its starting page.
#[derive(Debug, Default, Clone, Copy)]
struct StringPage {
    first: u32,
    starts: u32,
}

#[derive(Debug, Default, Clone)]
struct StringPositions {
    dense: List<StringPage>,
    overflow: Map<u32, StringPage>,
}

impl StringPositions {
    #[inline]
    fn address(id: StringId) -> (u32, u32) {
        let interval = id.0 / 4;
        (interval / u32::BITS, 1 << (interval % u32::BITS))
    }

    /// The table is append-only in strictly increasing serialized order.
    fn append(&mut self, id: StringId, position: usize) {
        let (page, bit) = Self::address(id);
        let idx = page as usize;
        let row = if idx < STRING_PAGE_DENSE_LIMIT {
            if idx >= self.dense.len() {
                self.dense.resize(idx + 1, StringPage::default());
            }
            let slot = &mut self.dense[idx];
            if slot.starts == 0 {
                slot.first = position as u32;
            }
            slot
        } else {
            self.overflow.entry(page).or_insert(StringPage {
                // Each preceding length prefix takes four bytes of the u32 extent.
                first: position as u32,
                starts: 0,
            })
        };
        debug_assert_eq!(row.starts & bit, 0);
        debug_assert_eq!((row.first + row.starts.count_ones()) as usize, position);
        row.starts |= bit;
    }

    /// Rank selects a candidate. The two low bits still need an exact check
    /// against the owned StringId in the forward table.
    #[inline]
    fn candidate(&self, id: StringId) -> Option<usize> {
        let (page, bit) = Self::address(id);
        let row = if let Some(slot) = self.dense.get(page as usize) {
            slot
        } else if !self.overflow.is_empty() {
            self.overflow.get(&page)?
        } else {
            return None;
        };
        if row.starts & bit == 0 {
            return None;
        }
        let rank = (row.starts & (bit - 1)).count_ones();
        Some((row.first + rank) as usize)
    }
}

/// Deduplicated string table.
///
/// Strings are stored once and referenced by [`StringId`].
/// The ID is the byte offset in the serialized form.
#[derive(Debug, Clone, Serialize)]
pub struct StringTable {
    /// Map from string to ID for deduplication.
    index: IndexMap<String, StringId>,
    /// Next available offset.
    next_offset: u32,
    /// Rebuilt from wire order. OnceLock keeps shared modules Send + Sync.
    #[serde(skip, default)]
    id_to_idx: std::sync::OnceLock<StringPositions>,
}

impl<'de> Deserialize<'de> for StringTable {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct Entries {
            index: IndexMap<String, StringId>,
            next_offset: u32,
        }
        let Entries { mut index, next_offset } = Entries::deserialize(deserializer)?;
        // A serde map has no ordering contract. Its stored offsets own the
        // order; validate that they describe one contiguous table below.
        if !index.values().is_sorted_by_key(|id| id.0) {
            index.sort_by(|_, left, _, right| left.0.cmp(&right.0));
        }
        let table = Self { index, next_offset, id_to_idx: std::sync::OnceLock::new() };
        table.validate_identity().map_err(serde::de::Error::custom)?;
        Ok(table)
    }
}

impl Default for StringTable {
    fn default() -> Self {
        Self::new()
    }
}

impl StringTable {
    /// Creates a string table with the reserved empty identity at offset zero.
    pub fn new() -> Self {
        Self::with_positions(std::sync::OnceLock::new())
    }

    /// Wire decoding always reads the module name next. Record positions
    /// during the same pass that interns the spellings.
    pub(crate) fn for_decode() -> Self {
        Self::with_positions(std::sync::OnceLock::from(StringPositions::default()))
    }

    fn with_positions(id_to_idx: std::sync::OnceLock<StringPositions>) -> Self {
        let mut table = Self {
            index: IndexMap::new(),
            next_offset: 0,
            id_to_idx,
        };
        table.intern("");
        table
    }

    fn has_empty_identity(&self) -> bool {
        self.index.first().is_some_and(|(value, id)| {
            value.is_empty() && *id == StringId::EMPTY
        })
    }

    /// The stored IDs must denote exactly the offsets the writer will emit.
    /// Validate once at module boundaries, not once per descriptor or lookup.
    pub(crate) fn validate_identity(&self) -> Result<(), Text> {
        if !self.has_empty_identity() {
            return Err("string table lacks the reserved empty identity; rebuild the VBC artifact".into());
        }
        let mut offset = 0u32;
        for (value, id) in &self.index {
            if id.0 != offset {
                return Err("string table identity disagrees with its serialized offset".into());
            }
            offset = u32::try_from(value.len()).ok()
                .and_then(|len| len.checked_add(4))
                .and_then(|len| offset.checked_add(len))
                .ok_or_else(|| Text::from("string table exceeds the VBC address space"))?;
        }
        if offset != self.next_offset {
            return Err("string table extent disagrees with its serialized entries".into());
        }
        Ok(())
    }

    /// Interns a string, returning its ID.
    ///
    /// If the string already exists, returns the existing ID.
    pub fn intern(&mut self, s: &str) -> StringId {
        if let Some(&id) = self.index.get(s) {
            return id;
        }
        self.append_absent(s.into())
    }

    /// The caller has already ruled out an existing spelling.
    fn append_absent(&mut self, s: Text) -> StringId {
        debug_assert!(!self.index.contains_key(s.as_str()));
        let id = StringId(self.next_offset);
        // Offset includes 4-byte length prefix + string bytes
        self.next_offset += 4 + s.len() as u32;
        self.index.insert(s.into_string(), id);
        if let Some(positions) = self.id_to_idx.get_mut() {
            positions.append(id, self.index.len() - 1);
        }
        id
    }

    /// Exact offset lookup, including unaligned UTF-8 spellings.
    pub fn get(&self, id: StringId) -> Option<&str> {
        self.locate(id).map(|(_, spelling)| spelling)
    }

    /// Positions belong to this append-only table, never to a wire image.
    #[inline]
    fn position(&self, id: StringId) -> Option<usize> {
        self.locate(id).map(|(position, _)| position)
    }

    #[inline]
    fn locate(&self, id: StringId) -> Option<(usize, &str)> {
        let position = self.ensure_reverse_index().candidate(id)?;
        let (spelling, stored) = self.index.get_index(position)?;
        (*stored == id).then_some((position, spelling.as_str()))
    }

    #[inline]
    fn at_position(&self, position: usize) -> Option<&str> {
        self.index.get_index(position).map(|(s, _)| s.as_str())
    }

    /// Read-only reverse of [`Self::intern`]: the `StringId` under
    /// which `s` is ALREADY interned, or `None`. O(1); never mutates
    /// — safe on shared `Arc<VbcModule>` runtime paths (T0146: the
    /// dispatch-time consult of `resolved_protocol_dispatch` keys by
    /// bare-method StringId and must not intern on the hot path).
    pub fn lookup(&self, s: &str) -> Option<StringId> {
        self.index.get(s).copied()
    }

    /// Builders that only intern spellings never need a reverse index.
    fn ensure_reverse_index(&self) -> &StringPositions {
        self.id_to_idx.get_or_init(|| {
            let mut positions = StringPositions::default();
            for (position, &id) in self.index.values().enumerate() {
                positions.append(id, position);
            }
            positions
        })
    }

    /// Returns an iterator over all strings in order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, StringId)> {
        self.index.iter().map(|(s, &id)| (s.as_str(), id))
    }

    /// Returns the number of strings.
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Returns true if the table is empty.
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// Returns the total serialized size.
    pub fn serialized_size(&self) -> u32 {
        self.next_offset
    }
}

// ============================================================================
// Optimization Hints
// ============================================================================

/// Inline mode for function inlining control.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum InlineHint {
    /// @inline - suggest inlining (LLVM `inlinehint`)
    Suggest,
    /// @inline(always) - always inline (LLVM `alwaysinline`)
    Always,
    /// @inline(never) - never inline (LLVM `noinline`)
    Never,
    /// @inline(release) - inline only in release builds
    Release,
}

/// Per-function optimization level override.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OptLevel {
    /// @optimize(none) - no optimization (LLVM `optnone`)
    None,
    /// @optimize(size) - optimize for size (LLVM `optsize`)
    Size,
    /// @optimize(speed) - optimize for speed
    Speed,
    /// @optimize(balanced) - balance size and speed (default)
    Balanced,
}

/// Loop unroll hint.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LoopUnrollHint {
    /// @unroll(N)
    Count(u32),
    /// @unroll(full)
    Full,
    /// @no_unroll
    Disable,
}

/// Vectorization hint for loops.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VectorizeHint {
    /// @vectorize or @simd - enable
    Enable,
    /// @vectorize(force) or @simd(force)
    Force,
    /// @vectorize(width: N)
    Width(u32),
    /// @no_vectorize or @simd(never)
    Disable,
}

/// Combined loop optimization hints.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoopHints {
    /// Loop unroll hint.
    pub unroll: Option<LoopUnrollHint>,
    /// Vectorization hint.
    pub vectorize: Option<VectorizeHint>,
}

/// Function-level optimization hints extracted from AST attributes.
///
/// These flow through the pipeline: AST @attributes -> VBC OptimizationHints -> LLVM attributes.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptimizationHints {
    /// Function is pure (no side effects, deterministic).
    pub is_pure: bool,
    /// Function never panics or diverges.
    pub is_total: bool,
    /// Prefer inlining even if heuristics say no (legacy field, prefer inline_hint).
    pub force_inline: bool,
    /// @inline / @inline(always) / @inline(never) / @inline(release)
    pub inline_hint: Option<InlineHint>,
    /// @cold - rarely executed (LLVM: `cold` attr, `.text.cold` section)
    pub is_cold: bool,
    /// @hot - frequently executed (LLVM: `hot` attr)
    pub is_hot: bool,
    /// @optimize(none|size|speed|balanced)
    pub opt_level: Option<OptLevel>,
    /// @align(N) - function alignment in bytes
    pub alignment: Option<u32>,
    /// @target_feature("+avx2,+fma")
    pub target_features: Option<String>,
    /// @target_cpu("native"|"x86-64-v3")
    pub target_cpu: Option<String>,
}

// ============================================================================
// Function Descriptor
// ============================================================================

/// Function descriptor in the function table.
///
/// Names a source declaration without interpreting its backend linkage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallableDeclarationIdentity {
    /// Actual FunctionDecl name; never a backend linkage spelling.
    pub source_name: StringId,
    /// Enclosing source callable in this module's FunctionId namespace.
    /// This is independent of `parent_type` and `func_id_base`.
    pub lexical_parent: Option<FunctionId>,
}

/// Versioned identity of the complete source definition that produced this
/// callable. The archive's integrity boundary transports this observation;
/// it is not a proof that the body is safe or semantically equivalent to one
/// with a different encoding. Absence never permits source-body reuse.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceDefinitionIdentity {
    /// Structural encoding version, checked independently of the VBC version.
    pub version: u16,
    /// BLAKE3 digest of the complete versioned source-definition encoding.
    pub digest: [u8; 32],
    /// Exact implementation selector. This only locates competing declarations;
    /// executable reuse additionally requires the complete definition digest.
    pub implementation_scope: Option<[u8; 32]>,
}

/// Function signature, source identity and executable layout.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionDescriptor {
    /// The selected FunctionDecl has a body, including an empty block (v2.24).
    /// This distinguishes source bodies from emitted forward-declaration stubs;
    /// it does not prove any return storage, transfer or cleanup convention.
    #[serde(default)]
    pub has_source_body: bool,
    /// This emitted body uses the owned-value-parameter calling convention
    /// (v2.60). The producer sets it after its prologue and exit cleanup exist;
    /// signatures and forward declarations cannot supply it. This is an ABI
    /// declaration, not an independent proof of ownership correctness.
    #[serde(default)]
    pub owned_value_parameters: bool,
    /// Generated closure-body ABI: one native environment parameter, with
    /// this many captures preceding user arguments in the VM register frame.
    /// None denotes an ordinary function. Names never establish this layout.
    #[serde(default)]
    pub closure_capture_count: Option<u16>,
    /// Tail of the parameter roster quantified by this closure. The remaining
    /// prefix comes from the enclosing function when the environment is formed.
    #[serde(default)]
    pub invocation_type_params: u16,
    /// Body-sealed production facts, without ownership/cleanup authorization.
    #[serde(default)]
    pub value_uses: Option<crate::value_use::ValueUsePlan>,
    /// Declaration-owned parameter types before ABI erasure (v2.23).
    /// None means no source proof; a missing slot preserves its exact position.
    /// This signature does not authorize a transfer, cleanup or native carrier.
    #[serde(default)]
    pub semantic_params: Option<verum_common::List<Option<TypeRef>>>,
    /// Declaration-owned result before ABI erasure. Absence is unknown;
    /// the ABI return descriptor cannot supply this source fact (v2.27).
    #[serde(default)]
    pub semantic_return: Option<TypeRef>,
    /// Exact declared implementation receiver (v2.58), including application
    /// arguments even for static methods. A nominal parent ID is not evidence
    /// for those arguments; absence never certifies a source replay.
    #[serde(default)]
    pub source_receiver: Option<TypeRef>,
    /// Complete body-free source signature (v2.30). This is declaration
    /// evidence, independent of runtime ABI types and linkage names.
    /// Identical rows can share their immutable AST after wire admission.
    /// A descriptor edit must first detach it with `Arc::make_mut`.
    #[serde(default)]
    pub source_signature: Option<std::sync::Arc<verum_ast::FunctionDecl>>,
    /// Complete source input identity (v2.58), distinct from a body-free header.
    #[serde(default)]
    pub source_definition: Option<SourceDefinitionIdentity>,
    /// Source declaration identity, separate from runtime linkage (v2.43).
    #[serde(default)]
    pub declaration_identity: Option<CallableDeclarationIdentity>,
    /// Unique function ID.
    pub id: FunctionId,

    /// Function name (qualified: "List.push", "main").
    pub name: StringId,

    /// Containing type (for methods).
    pub parent_type: Option<TypeId>,

    /// Generic type parameters.
    pub type_params: SmallVec<[TypeParamDescriptor; 2]>,

    /// Function parameters.
    pub params: SmallVec<[ParamDescriptor; 4]>,

    /// Return type.
    pub return_type: TypeRef,

    /// Context requirements: `using [Database, Logger]`.
    pub contexts: SmallVec<[ContextRef; 2]>,

    /// Computational properties: `{Async, IO, Fallible}`.
    pub properties: PropertySet,

    /// Bytecode offset within bytecode section.
    pub bytecode_offset: u32,

    /// Bytecode length.
    pub bytecode_length: u32,

    /// Number of local variables.
    pub locals_count: u16,

    /// Number of registers needed.
    pub register_count: u16,

    /// Maximum stack depth (for VBC validation).
    pub max_stack: u16,

    /// Inline candidate flag.
    pub is_inline_candidate: bool,

    /// Is this a generic function?
    pub is_generic: bool,

    /// Visibility.
    pub visibility: Visibility,

    /// Is this a generator function (fn*)? Generator functions use the Yield opcode to
    /// suspend execution and produce values lazily. The interpreter maintains a Generator
    /// struct with saved PC, registers, and context stack per generator instance.
    pub is_generator: bool,

    /// Type of yielded values (for generators).
    /// For regular functions, this is None.
    pub yield_type: Option<TypeRef>,

    /// Number of yield points (suspend points) in the generator.
    /// Used for state machine validation.
    pub suspend_point_count: u16,

    /// Calling convention for this function.
    /// Default is C for regular functions.
    /// Calling convention for low-level code: C (default), Interrupt (auto save/restore
    /// registers, uses iret), Naked (no prologue/epilogue, inline asm only), etc.
    #[serde(default)]
    pub calling_convention: CallingConvention,

    /// Optimization hints for downstream passes.
    #[serde(default)]
    pub optimization_hints: OptimizationHints,

    /// Decoded instructions (populated after deserialization).
    #[serde(skip)]
    pub instructions: Option<Vec<Instruction>>,

    /// Base function ID offset for resolving Call targets within merged stdlib modules.
    /// When a stdlib module is merged into the main module, Call func_ids in its bytecode
    /// are relative to the source module. This offset converts them to the merged module's IDs.
    #[serde(default)]
    pub func_id_base: u32,

    /// #87 — Intrinsic-name marker for inlinable stdlib constants and
    /// compiler-recognised special functions.  The most-loaded carrier
    /// in production is `__const_val_<N>`, used by
    /// `register_constant_with_value` to inline integer literal
    /// constants at every reference site instead of emitting a
    /// `Call`.  Without this archive-side field, stdlib `public const
    /// MAX_FOO: Int = 256;` declarations were registered as plain
    /// zero-arg functions in the precompile pass, and the inline
    /// marker was dropped when archive_ctx_loader reconstructed the
    /// `FunctionInfo` — every cross-module reference then resolved
    /// to a body-less zero-arg function and surfaced as
    /// `UndefinedVariable` (the Path-resolution path can't recover
    /// the literal value without the marker).
    ///
    /// `None` for ordinary functions; `Some(stringid)` resolves to
    /// the marker text via the module's string table.
    #[serde(default)]
    pub intrinsic_name: Option<StringId>,

    /// Debug variable info for DWARF emission.
    ///
    /// Maps register indices to variable names and scopes for debugger variable
    /// inspection. Populated by VBC codegen when `source_map` is enabled.
    ///
    /// Each entry describes a local variable:
    /// - `name`: Variable name (index into string table)
    /// - `register`: VBC register holding this variable's value
    /// - `scope_start` / `scope_end`: Instruction index range where the variable is live
    /// - `is_parameter`: True if this is a function parameter (not a local)
    /// - `arg_index`: For parameters, the 1-based argument position
    #[serde(default)]
    pub debug_variables: Vec<DebugVariableInfo>,

    /// Is this a test function (annotated with `@test`)?
    /// Used by the test runner to discover and execute test functions.
    #[serde(default)]
    pub is_test: bool,

    /// Select this declaration for MLIR when GPU compilation is enabled.
    /// CPU-only compilation can still lower its scalar implementation.
    /// Selection does not certify that the device image was linked.
    ///
    /// Set from the source `@device(gpu)` attribute and preserved as a
    /// per-function flag since VBC 2.155. The module-wide `HAS_GPU` flag
    /// alone cannot identify individual GPU declarations.
    #[serde(default)]
    pub is_gpu_only: bool,

    /// `true` when this function descriptor represents a `const` (or
    /// `static`) declaration converted to a zero-arg function during
    /// codegen.  Const-as-function is purely a storage strategy — at
    /// the typechecker level the user sees a *value* of type
    /// `return_type`, not a callable.  Without this flag the
    /// archive-driven typechecker path can't tell a const from a
    /// genuine zero-arg fn (`fn random_seed() -> Int { ... }`) and
    /// either rejects `let x = SSO_CAPACITY` (registered as fn) or
    /// silently breaks `let f = random_seed` (registered as value).
    ///
    /// Inlinable consts (literal integer initialisers) ALSO carry
    /// `intrinsic_name = Some("__const_val_<N>")` for zero-cost use-
    /// site inlining; the two markers are independent — `is_const`
    /// covers ALL consts, `intrinsic_name` only those whose value
    /// fits the inline path.
    #[serde(default)]
    pub is_const: bool,

    /// AOT-only register→owner-type hints for method dispatch.
    ///
    /// Populated by VBC codegen ONLY where the receiver's static type is
    /// known but not recoverable from the bytecode alone (e.g. the for-loop
    /// `__for_iter` temp holding a custom iterator). The AOT `reg_types`
    /// pre-pass consumes these to type the register so owner-qualified
    /// method resolution succeeds; the interpreter ignores them entirely
    /// (it dispatches on the runtime object header). Empty for functions
    /// with no such hints. Serialized only at VBC format minor >= 2.
    #[serde(default)]
    pub register_type_hints: Vec<RegisterTypeHint>,

    /// Source-level rendered return-type name carried VERBATIM across the
    /// precompile → archive → load round-trip (`"Ordering"`,
    /// `"Maybe<Char>"`, `"Result<(BigInt, BigInt), BigIntError>"`).
    ///
    /// Carried-fact contract (RETNAME-CARRY-1): the loader-side
    /// re-derivation `type_ref_simple_name(&return_type)` is LOSSY twice
    /// over — (a) a source type that wasn't in `type_name_to_id` at its
    /// module's bake moment lowers to the `TypeId::PTR` carrier and
    /// re-derives as `"USize"` (integer-shaped!), so every downstream
    /// `let x = f();` records an integer binding and method dispatch
    /// emits `Int.<method>` for a record receiver; (b) `Instantiated`
    /// refs re-derive base-only (`"Maybe"`, args dropped), so match-arm
    /// payload typing can't recover `Char` from `Maybe<Char>`.  This
    /// field is written straight from the AST-rendered
    /// `FunctionInfo.return_type_name` at bake and preferred by
    /// `archive_ctx_loader` over any re-derivation.  `None` for
    /// functions without a declared return type (legacy archives
    /// decode as `None` via `serde(default)` and keep the old path).
    #[serde(default)]
    pub return_type_name: Option<StringId>,

    /// The declaring FILE submodule when it differs from the archive
    /// ENTRY module — the free-function twin of
    /// `TypeDescriptor::origin_module`.
    ///
    /// Carried-fact contract (FN-ORIGIN-MODULE, v2.13): the archive
    /// collapses every `core/base/<sub>.vr` into one entry named for
    /// the directory (`core.base`), so a function declared in
    /// `core/base/iterator.vr` reaches `archive_metadata` carrying
    /// only `core.base`.  v2.12 gave TYPES this field and
    /// `pipeline/loading.rs` publishes a type on BOTH paths; functions
    /// had no such field, so the synthesized export table for
    /// `core.base.iterator` held its 21 types and NONE of its 13
    /// functions.
    ///
    /// A glob mount enumerates that export table, so it never named a
    /// function and `mount core.base.iterator.*; range(0,3)` died
    /// E100 while `mount core.base.iterator.range;` worked — the
    /// named path has a by-name metadata rescue
    /// (`resolve_function_via_metadata_reexports`) that an
    /// enumeration-driven glob can never reach, because asking by name
    /// requires already knowing the name.  Types hid the same hole
    /// behind `ensure_stdlib_type_loaded`, the lookup-on-miss the
    /// value namespace does not have.
    ///
    /// `None` = declared at the entry's own top level (single-file
    /// modules, user code); pre-2.13 archives decode `None` and keep
    /// the entry-name fallback.
    #[serde(default)]
    pub origin_module: Option<StringId>,
    /// Exact declaration IDs for explicit generic arguments, in source order.
    /// Implicit parameters are omitted; non-type slots without a TypeParamId
    /// remain None so a partial argument list never shifts later type slots.
    /// Versioned in the VBC 2.16 function table; older archives carry no facts.
    #[serde(default)]
    pub explicit_type_param_ids: Vec<Option<crate::types::TypeParamId>>,

}

/// Debug information for a local variable or parameter.
///
/// Used to emit DWARF `DW_TAG_variable` / `DW_TAG_formal_parameter` entries
/// in the AOT compilation path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DebugVariableInfo {
    /// Variable name (index into string table).
    pub name: StringId,
    /// Register index holding this variable.
    pub register: u16,
    /// Instruction index where the variable becomes live.
    pub scope_start: u32,
    /// Instruction index where the variable goes out of scope.
    pub scope_end: u32,
    /// True if this is a function parameter.
    pub is_parameter: bool,
    /// For parameters: 1-based argument index. 0 for locals.
    pub arg_index: u16,
}

/// AOT-only register→owner-type hint (FUNC-REGISTRY-QUALIFICATION-1 phase 1).
///
/// Records that VBC codegen statically knew `register` holds a value of type
/// `type_name`, for a site where the bytecode alone doesn't recover it (the
/// for-loop custom-iterator temp). Consumed only by the AOT `reg_types` pass
/// to type the register; the interpreter never reads it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegisterTypeHint {
    /// Register index whose owner type is being hinted.
    pub register: u16,
    /// Owner type name (index into string table).
    pub type_name: StringId,
}

impl Default for FunctionDescriptor {
    fn default() -> Self {
        Self {
            has_source_body: false,
            owned_value_parameters: false,
            closure_capture_count: None,
            invocation_type_params: 0,
            value_uses: None,
            semantic_params: None,
            semantic_return: None,
            source_receiver: None,
            source_signature: None,
            source_definition: None,
            declaration_identity: None,
            id: FunctionId(0),
            name: StringId::EMPTY,
            parent_type: None,
            type_params: SmallVec::new(),
            params: SmallVec::new(),
            return_type: TypeRef::Concrete(TypeId::UNIT),
            contexts: SmallVec::new(),
            properties: PropertySet::empty(),
            bytecode_offset: 0,
            bytecode_length: 0,
            locals_count: 0,
            register_count: 0,
            max_stack: 0,
            is_inline_candidate: false,
            is_generic: false,
            visibility: Visibility::Public,
            is_generator: false,
            yield_type: None,
            suspend_point_count: 0,
            calling_convention: CallingConvention::C,
            optimization_hints: OptimizationHints::default(),
            instructions: None,
            func_id_base: 0,
            debug_variables: Vec::new(),
            is_test: false,
            is_gpu_only: false,
            intrinsic_name: None,
            is_const: false,
            register_type_hints: Vec::new(),
            return_type_name: None,
            origin_module: None,
            explicit_type_param_ids: Vec::new(),
        }
    }
}

impl FunctionDescriptor {
    /// Whether this executable source method borrows the given receiver mutably.
    pub(crate) fn source_mutates(&self, module: &VbcModule, ty: TypeId) -> bool {
        self.has_source_body
            && self.has_definition()
            && self.params.first().is_some_and(|parameter| {
                module.get_string(parameter.name) == Some("self")
                    && matches!(&parameter.type_ref, TypeRef::Reference { mutability: crate::types::Mutability::Mutable, inner, .. }
                        if **inner == TypeRef::Concrete(ty))
            })
    }

    /// The function ID names an executable body in bytecode or decoded instructions.
    pub fn has_definition(&self) -> bool {
        !crate::stub_ranges::is_name_resolved_stub_id(self.id.0)
            && (self.bytecode_length > 0
                || self.instructions.as_ref().is_some_and(|body| !body.is_empty()))
    }

    /// This callable declaration requires an intrinsic implementation.
    /// Instruction shape is not source ownership: an empty source block is a
    /// real body, while a generated forward-declaration return is not. Constant
    /// value producers use the intrinsic-name carrier for inlining metadata and
    /// are not callable intrinsic declarations.
    pub fn requires_intrinsic_implementation(&self) -> bool {
        self.intrinsic_name.is_some() && !self.has_source_body && !self.is_const
    }

    /// Every retained TypeRef root owned by this function declaration.
    /// Consumers recurse into each root according to their own operation;
    /// semantic signatures and generic constraints must not disappear when
    /// projecting the declaration to an executable ABI.
    pub fn type_references(&self) -> impl Iterator<Item = &TypeRef> + '_ {
        self.params.iter().map(|parameter| &parameter.type_ref)
            .chain(std::iter::once(&self.return_type))
            .chain(self.yield_type.iter())
            .chain(self.semantic_return.iter())
            .chain(self.source_receiver.iter())
            .chain(self.semantic_params.iter().flat_map(|parameters| parameters.iter().filter_map(Option::as_ref)))
            .chain(self.type_params.iter().flat_map(|parameter| parameter.default.iter().chain(parameter.type_bounds.iter())))
    }

    /// Instantiate an implementation through its declared self pattern. A heap
    /// type header cannot establish its arguments. Parameter order comes from
    /// this function, even if the impl reorders a nominal owner's parameters.
    pub fn receiver_type_arguments(&self, receiver: &TypeRef) -> Option<Vec<TypeRef>> {
        let self_type = self.semantic_parameter_types()?.first()?.as_ref()?;
        let pattern = match self_type {
            TypeRef::Reference { inner, .. } => inner.as_ref(),
            value => value,
        };
        self.arguments_from_receiver_pattern(pattern, receiver)
    }

    fn arguments_from_receiver_pattern(&self, pattern: &TypeRef, receiver: &TypeRef) -> Option<Vec<TypeRef>> {
        let mut bindings = crate::mono::TypeSubstitution::empty();
        if !crate::mono::unify_declared_types(pattern, receiver, &mut bindings) {
            return None;
        }
        self.type_params
            .iter()
            .map(|param| bindings.get(param.id).cloned())
            .collect()
    }

    /// A constant use reads FunctionInfo directly, so it must retain the
    /// declared value even when the initializer has a different ABI result.
    /// Ordinary calls carry their semantic result separately in the signature.
    pub fn binding_result_type(&self) -> &TypeRef {
        self.constant_declaration().unwrap_or(&self.return_type)
    }

    pub(crate) fn constant_declaration(&self) -> Option<&TypeRef> {
        self.semantic_return.as_ref().filter(|_| self.is_const && self.params.is_empty())
    }

    /// Reconstruct a complete callable only from retained source facts.
    pub fn semantic_callable_signature(&self) -> Option<TypeRef> {
        if self.is_generator || !self.contexts.is_empty() { return None; }
        let signature = TypeRef::Function {
            is_async: self.properties.contains(PropertySet::ASYNC),
            params: self.semantic_parameter_types()?.iter()
                .skip(usize::from(self.closure_capture_count.is_some()))
                .cloned().collect::<Option<_>>()?,
            return_type: Box::new(self.semantic_return.clone()?),
            contexts: Default::default(),
        };
        let local = usize::from(self.invocation_type_params);
        if local == 0 { return Some(signature); }
        let prefix = self.type_params.len().checked_sub(local)?;
        let mut scope = crate::mono::TypeSubstitution::empty();
        for parameter in &self.type_params[..prefix] {
            let lifted = parameter.id.0.checked_add(self.invocation_type_params)?;
            scope.bind(parameter.id, TypeRef::Generic(crate::types::TypeParamId(lifted)));
        }
        for (slot, parameter) in self.type_params[prefix..].iter().enumerate() {
            scope.bind(parameter.id, TypeRef::Generic(crate::types::TypeParamId(slot as u16)));
        }
        let TypeRef::Function { is_async, params, return_type, contexts } =
            scope.apply(&signature).ok()? else { return None; };
        Some(TypeRef::Rank2Function {
            type_param_count: self.invocation_type_params, is_async, params, return_type, contexts,
        })
    }

    /// User-visible arity, excluding only an explicitly declared environment.
    pub fn callable_parameter_count(&self) -> Option<usize> {
        self.params.len().checked_sub(usize::from(self.closure_capture_count.is_some()))
    }

    /// Require the supplied capture count to match the declared environment.
    /// A descriptor without capture metadata accepts only an empty environment.
    pub fn validate_closure_environment(&self, captures: usize) -> Result<(), Text> {
        if captures != usize::from(self.closure_capture_count.unwrap_or(0)) {
            return Err("callable capture count differs from its declared environment".into());
        }
        Ok(())
    }

    /// Semantic formals belonging to this exact descriptor. Legacy ABI types
    /// and optional spellings cannot fill absent or malformed declaration facts.
    pub fn semantic_parameter_types(&self) -> Option<&[Option<TypeRef>]> {
        self.semantic_params
            .as_ref()
            .filter(|p| p.len() == self.params.len())
            .map(|p| p.as_slice())
    }

    /// Resolve a generic argument by its declaration-owned parameter ID.
    ///
    /// VBC 2.16 calls carry a compact vector in `type_params` declaration
    /// order, including method parameters in the shadow band. Older calls
    /// may carry an indexed (and therefore longer) vector; descriptors with
    /// no parameter metadata also retain their positional interpretation.
    /// A missing declared parameter never aliases an unrelated vector slot.
    pub fn generic_argument<'a>(
        &self,
        args: &'a [TypeRef],
        param: crate::types::TypeParamId,
    ) -> Option<&'a TypeRef> {
        if self.type_params.is_empty() || args.len() > self.type_params.len() {
            args.get(param.0 as usize)
        } else {
            self.type_params
                .iter()
                .position(|declared| declared.id == param)
                .and_then(|index| args.get(index))
        }
    }

    /// Recover a parameter's declared generic identity before a callable bound
    /// was expanded into its structural function type. Method-owned parameters
    /// take precedence over a same-named owner parameter; ambiguous legacy
    /// metadata provides no identity. Optional names preserve the EMPTY sentinel.
    pub fn parameter_generic_id<'a>(
        &self,
        index: usize,
        name: impl Fn(StringId) -> Option<&'a str>,
    ) -> Option<crate::types::TypeParamId> {
        let parameter = self.params.get(index)?;
        if parameter.type_name == StringId::EMPTY { return None; }
        let declared = name(parameter.type_name)?;
        let mut matched = None;
        let mut shadowed = None;
        let mut count = 0;
        let mut shadow_count = 0;
        for generic in &self.type_params {
            if name(generic.name) == Some(declared) {
                matched = Some(generic.id);
                count += 1;
                if self.explicit_type_param_ids.contains(&Some(generic.id)) {
                    shadowed = Some(generic.id);
                    shadow_count += 1;
                }
            }
        }
        if shadow_count == 1 { shadowed } else if count == 1 { matched } else { None }
    }

    /// Creates a new function descriptor.
    pub fn new(name: StringId) -> Self {
        Self {
            name,
            ..Default::default()
        }
    }

    /// Returns true if this is a method (has parent type).
    pub fn is_method(&self) -> bool {
        self.parent_type.is_some()
    }

    /// Returns the arity (number of parameters).
    pub fn arity(&self) -> usize {
        self.params.len()
    }
}

/// Function parameter descriptor.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParamDescriptor {
    /// Parameter name.
    pub name: StringId,
    /// Parameter type.
    pub type_ref: TypeRef,
    /// Is this parameter mutable?
    pub is_mut: bool,
    /// Default value (constant pool index, if any).
    pub default: Option<ConstId>,
    /// PARAMNAME-CARRY (v2.10) — the source-verbatim spelling of the
    /// param's DECLARED type (`"F"`, `"&mut Self"`, `"[T]"`), interned
    /// into the module's string table.  The lowered `type_ref` is
    /// deliberately lossy in two ways the loader cannot undo:
    ///   * a cross-module / `Self` type collapses to
    ///     `TypeRef::Concrete(TypeId::PTR)` (rendered
    ///     `__opaque_type_14` — a fresh Var at the typechecker, so the
    ///     signature loses all identity), and
    ///   * a generic param with a fn-bound (`f: F` where
    ///     `F: fn(Self.Item) -> B`) is SUBSTITUTED with the bound's
    ///     structural `TypeRef::Function`
    ///     (`substitute_fn_bound_for_generic`) — the declared name `F`
    ///     vanishes, so a return type mentioning `F`
    ///     (`-> MappedIter<Self, F>`) keeps a forever-free variable
    ///     and every un-annotated `let it = xs.iter().map(f);` dies
    ///     E404 "not fully determined".
    /// Mirrors `FieldDescriptor::type_name` (the record-field twin,
    /// v2.9) and `FunctionDescriptor::return_type_name` (v2.6).
    /// Self slots carry their declaration-relative type (for example `Self`
    /// or `&mut Self`). Older producers left self slots empty.
    #[serde(default)]
    pub type_name: StringId,
}

impl Default for ParamDescriptor {
    fn default() -> Self {
        Self {
            name: StringId::EMPTY,
            type_ref: TypeRef::Concrete(TypeId::UNIT),
            is_mut: false,
            default: None,
            type_name: StringId::EMPTY,
        }
    }
}

// ============================================================================
// VBC Function (High-level)
// ============================================================================

/// High-level function representation with decoded instructions.
///
/// Used during codegen and interpretation. For serialization,
/// use [`FunctionDescriptor`] with raw bytecode.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VbcFunction {
    /// Function descriptor.
    pub descriptor: FunctionDescriptor,

    /// Decoded instructions.
    pub instructions: Vec<Instruction>,

    /// Basic block boundaries (instruction indices).
    pub block_starts: Vec<u32>,
}

impl VbcFunction {
    /// Creates a new function from descriptor and instructions.
    pub fn new(descriptor: FunctionDescriptor, instructions: Vec<Instruction>) -> Self {
        let block_starts = Self::compute_block_starts(&instructions);
        Self {
            descriptor,
            instructions,
            block_starts,
        }
    }

    /// Computes basic block boundaries.
    fn compute_block_starts(instructions: &[Instruction]) -> Vec<u32> {
        let mut starts = vec![0];
        for (i, instr) in instructions.iter().enumerate() {
            match instr {
                // After branches/jumps, next instruction is block start
                Instruction::Jmp { .. }
                | Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. }
                | Instruction::Ret { .. }
                | Instruction::RetV
                | Instruction::Switch { .. }
                    if i + 1 < instructions.len() =>
                {
                    starts.push((i + 1) as u32);
                }
                _ => {}
            }
        }
        starts.sort_unstable();
        starts.dedup();
        starts
    }
}

// ============================================================================
// Constant Pool
// ============================================================================

/// Constant pool entry.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Constant {
    /// Integer constant.
    Int(i64),
    /// 128-bit integer constant (T0272): the raw two's-complement bits plus a
    /// signedness flag (`Int128` vs `UInt128`). A value outside the i64 range
    /// cannot survive the `Int(i64)` collapse, so it is carried at full width.
    Int128 {
        /// Raw 128-bit payload; reinterpreted per `signed`.
        raw: u128,
        /// `true` for `Int128`, `false` for `UInt128`.
        signed: bool,
    },
    /// Float constant.
    Float(f64),
    /// String constant (index into string table).
    String(StringId),
    /// Type reference.
    Type(TypeRef),
    /// Function reference.
    Function(FunctionId),
    /// Protocol reference.
    Protocol(ProtocolId),
    /// Array of constants (for array literals).
    Array(Vec<ConstId>),
    /// Bytes literal.
    Bytes(Vec<u8>),
}

impl Constant {
    /// Returns the constant tag for serialization.
    pub fn tag(&self) -> u8 {
        match self {
            Constant::Int(_) => 0x01,
            Constant::Float(_) => 0x02,
            Constant::String(_) => 0x03,
            Constant::Type(_) => 0x04,
            Constant::Function(_) => 0x05,
            Constant::Protocol(_) => 0x06,
            Constant::Array(_) => 0x07,
            Constant::Bytes(_) => 0x08,
            Constant::Int128 { .. } => 0x09,
        }
    }
}

// ============================================================================
// Specialization Table
// ============================================================================

/// Pre-computed specialization entry.
///
/// Maps a generic function with specific type arguments to
/// specialized bytecode.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecializationEntry {
    /// Generic function being specialized.
    pub generic_fn: FunctionId,
    /// Type arguments.
    pub type_args: Vec<TypeRef>,
    /// Hash of (generic_fn, type_args) for quick lookup.
    pub hash: u64,
    /// Offset to specialized bytecode.
    pub bytecode_offset: u32,
    /// Length of specialized bytecode.
    pub bytecode_length: u32,
    /// Specialized register count.
    pub register_count: u16,
}

// ============================================================================
// Source Map
// ============================================================================

/// Source map for debugging.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SourceMap {
    /// File names (indices into string table).
    pub files: Vec<StringId>,
    /// Mapping entries.
    pub entries: Vec<SourceMapEntry>,
}

/// Source map entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceMapEntry {
    /// Bytecode offset.
    pub bytecode_offset: u32,
    /// File index.
    pub file_idx: u16,
    /// Source line (1-based).
    pub line: u32,
    /// Source column (1-based).
    pub column: u16,
}

// ============================================================================
// Module Dependencies
// ============================================================================

/// Module dependency.
/// Strips generic arguments from a type name: "Maybe<Int>" → "Maybe".
/// Function keys and method-dispatch ids are generic-stripped; this is
/// the ONE feature-independent authority (the codegen method of the
/// same name delegates here — the interpreter's object-dispatch arm
/// needs it without the `codegen` feature).
/// Strips a trailing `<...>` generic-argument list from a type-name
/// spelling (`"Maybe<Int>"` → `"Maybe"`); names without one pass
/// through unchanged.
pub fn strip_generic_args(type_name: &str) -> &str {
    match type_name.find('<') {
        Some(idx) => &type_name[..idx],
        None => type_name,
    }
}

/// A module this module depends on, recorded for cache invalidation
/// (name + content hash of the dependency at bake time).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleDependency {
    /// Module name.
    pub name: StringId,
    /// Content hash for cache invalidation.
    pub hash: u64,
}

// ============================================================================
// FFI Tables
// ============================================================================

/// FFI library identifier - index into ffi_libraries table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct FfiLibraryId(pub u16);

/// FFI symbol identifier - index into ffi_symbols table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct FfiSymbolId(pub u32);

/// Platform identifier for FFI libraries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
#[derive(Default)]
pub enum FfiPlatform {
    /// Any platform (cross-platform library).
    #[default]
    Any = 0,
    /// macOS / Darwin.
    Darwin = 1,
    /// Linux.
    Linux = 2,
    /// Windows.
    Windows = 3,
    /// FreeBSD.
    FreeBSD = 4,
    /// iOS.
    Ios = 5,
    /// Android.
    Android = 6,
}

impl FfiPlatform {
    /// Returns true if this platform matches the current compilation target.
    pub fn matches_current(&self) -> bool {
        match self {
            Self::Any => true,
            Self::Darwin => cfg!(target_os = "macos"),
            Self::Linux => cfg!(target_os = "linux"),
            Self::Windows => cfg!(target_os = "windows"),
            Self::FreeBSD => cfg!(target_os = "freebsd"),
            Self::Ios => cfg!(target_os = "ios"),
            Self::Android => cfg!(target_os = "android"),
        }
    }

    /// Infer the platform an FFI library targets from its name.
    ///
    /// Used when the codegen sees `@ffi("kernel32.dll")` or
    /// `@ffi("libSystem.B.dylib")` and needs to tag the library with the
    /// platform it actually belongs to — rather than blindly tagging every
    /// library with the current compilation target. Without this, every
    /// library ends up marked as the compilation host's platform, so the
    /// runtime `load_module_libraries` filter can't skip
    /// cross-platform libraries (e.g. `kernel32.dll` on macOS).
    ///
    /// Falls back to `Any` when the name has no obvious platform
    /// signature — correct for genuinely cross-platform libraries and
    /// user-provided `@ffi("mylib")` names.
    pub fn from_library_name(name: &str) -> Self {
        // Lowercase for matching while preserving the original for lookup.
        let lower = name.to_ascii_lowercase();

        // Windows: `.dll` extension, or well-known Win32 module names.
        if lower.ends_with(".dll")
            || lower == "kernel32"
            || lower == "ntdll"
            || lower == "user32"
            || lower == "ws2_32"
            || lower == "winsock2"
            || lower == "advapi32"
            || lower == "gdi32"
        {
            return Self::Windows;
        }

        // macOS / Darwin: `.dylib`, Mach-O frameworks, libSystem, etc.
        if lower.ends_with(".dylib")
            || lower.ends_with(".framework")
            || lower.starts_with("libsystem")
            || lower.contains("libsystem.b.dylib")
            || lower.starts_with("libc++")
            || lower == "corefoundation"
            || lower == "security"
            || lower == "systemconfiguration"
            || lower.starts_with("/system/library/")
        {
            return Self::Darwin;
        }

        // Linux / ELF: `.so` extension.
        if lower.ends_with(".so") || lower.contains(".so.") {
            return Self::Linux;
        }

        // Neutral / unknown — let it be loaded on any platform. This matches
        // user-written `@ffi("mylib")` where they expect the platform loader
        // to map the name appropriately (Linux: libmylib.so, Darwin:
        // libmylib.dylib, Windows: mylib.dll).
        Self::Any
    }
}

/// Calling convention for FFI calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
#[derive(Default)]
pub enum CallingConvention {
    /// C calling convention (cdecl).
    #[default]
    C = 0,
    /// Windows stdcall.
    Stdcall = 1,
    /// System V AMD64 ABI.
    SysV64 = 2,
    /// Windows fastcall.
    Fastcall = 3,
    /// Microsoft x64 (Windows).
    Win64 = 4,
    /// ARM AAPCS.
    ArmAapcs = 5,
    /// ARM64.
    Arm64 = 6,
    /// Interrupt handler calling convention.
    /// - All registers saved/restored automatically
    /// - Uses iret for return (x86/x86_64)
    /// - First parameter is InterruptStackFrame reference
    ///
    /// Interrupt handler calling convention: all registers are saved/restored automatically,
    /// uses iret for return on x86/x86_64, first parameter is InterruptStackFrame reference.
    /// Annotated with `@interrupt` attribute in Verum source.
    Interrupt = 7,
    /// Naked function - no prologue/epilogue.
    /// Must contain only inline assembly.
    Naked = 8,
}

/// Error handling protocol for FFI calls.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
#[derive(Default)]
pub enum ErrorProtocol {
    /// No error handling - function never fails.
    #[default]
    None = 0,
    /// Returns -1 on error, sets errno (POSIX convention).
    NegOneErrno = 1,
    /// Returns null on error, sets errno.
    NullErrno = 2,
    /// Returns 0 on success, error code on failure.
    ZeroSuccess = 3,
    /// Windows HRESULT: negative = failure (FAILED macro).
    HResult = 4,
    /// Reserved for internal use. Not mapped from grammar.
    /// Out-error pointer pattern (e.g., getaddrinfo) is not in Verum grammar.
    _ReservedOutError = 5,
    /// `errors_via = Exception` — C++ exception marker.
    /// Verum does not implement C++ unwinding; this maps to a compile-time
    /// diagnostic recommending extern "C" wrappers. At runtime, treated as None.
    Exception = 6,
    /// Returns sentinel value on error (pattern in error_sentinel).
    /// Unlike NegOneErrno, the sentinel is user-specified.
    ReturnCodePattern = 7,
    /// Returns sentinel on error AND sets errno.
    SentinelWithErrno = 8,
}

/// Memory effects of an FFI call.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MemoryEffects(pub u8);

impl MemoryEffects {
    /// No memory effects - pure function.
    pub const PURE: Self = Self(0);
    /// Reads global state.
    pub const READS: Self = Self(1);
    /// Writes global state.
    pub const WRITES: Self = Self(2);
    /// Allocates memory.
    pub const ALLOCS: Self = Self(4);
    /// Frees memory.
    pub const FREES: Self = Self(8);
    /// May perform I/O.
    pub const IO: Self = Self(16);
    /// May throw/longjmp.
    pub const THROWS: Self = Self(32);

    /// Returns true if the function is pure (no side effects).
    pub fn is_pure(&self) -> bool {
        self.0 == 0
    }

    /// Combines two memory effects.
    pub fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns true if this effect includes the specified effect.
    pub fn contains(&self, effect: Self) -> bool {
        (self.0 & effect.0) == effect.0
    }
}

impl Default for MemoryEffects {
    fn default() -> Self {
        Self::PURE
    }
}

/// C type descriptor for FFI signatures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum CType {
    /// void
    Void = 0,
    /// int8_t / char
    I8 = 1,
    /// int16_t / short
    I16 = 2,
    /// int32_t / int
    I32 = 3,
    /// int64_t / long long
    I64 = 4,
    /// uint8_t / unsigned char
    U8 = 5,
    /// uint16_t / unsigned short
    U16 = 6,
    /// uint32_t / unsigned int
    U32 = 7,
    /// uint64_t / unsigned long long
    U64 = 8,
    /// float
    F32 = 9,
    /// double
    F64 = 10,
    /// void* / generic pointer
    Ptr = 11,
    /// const char* / C string
    CStr = 12,
    /// bool (C99 _Bool)
    Bool = 13,
    /// size_t
    Size = 14,
    /// ssize_t / ptrdiff_t
    Ssize = 15,
    /// Pointer to struct (index into ffi_layouts)
    StructPtr = 16,
    /// Pointer to array
    ArrayPtr = 17,
    /// Function pointer
    FnPtr = 18,
    /// Struct passed/returned by value (layout index stored separately)
    StructValue = 19,
}

impl CType {
    /// Size of a scalar in the interpreter host's foreign ABI.
    pub(crate) fn host_scalar_size(self) -> Option<usize> {
        use CType::*;
        Some(match self {
            Bool | I8 | U8 => 1,
            I16 | U16 => 2,
            I32 | U32 | F32 => 4,
            I64 | U64 | F64 => 8,
            Size | Ssize | Ptr | CStr | StructPtr | ArrayPtr | FnPtr => std::mem::size_of::<usize>(),
            Void | StructValue => return None,
        })
    }

    /// Native representation of a language scalar narrower than a VM value.
    /// The semantic type stays on the wire: Bool and Char use their own VM tags.
    pub fn narrow_scalar(ty: TypeId) -> Option<(Self, u8)> {
        Some(match ty {
            TypeId::I8 => (Self::I8, 1),
            TypeId::I16 => (Self::I16, 2),
            TypeId::I32 => (Self::I32, 4),
            TypeId::U8 => (Self::U8, 1),
            TypeId::U16 => (Self::U16, 2),
            TypeId::U32 | TypeId::CHAR => (Self::U32, 4),
            TypeId::BOOL => (Self::Bool, 1),
            _ => return None,
        })
    }

    /// Native scalar storage of an addressed language value.
    pub fn native_scalar(ty: TypeId) -> Option<(Self, u8)> {
        Self::narrow_scalar(ty).or_else(|| Some(match ty {
            TypeId::I64 => (Self::I64, 8),
            TypeId::U64 => (Self::U64, 8),
            TypeId::F32 => (Self::F32, 4),
            TypeId::F64 => (Self::F64, 8),
            _ => return None,
        }))
    }

    /// Whether sign extension preserves this C integer's value.
    pub fn is_signed_integer(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::Ssize)
    }

    /// Returns true if this C type is a pointer type.
    ///
    /// Pointer types include: Ptr, CStr, StructPtr, ArrayPtr, FnPtr.
    /// These types represent raw FFI pointers that bypass CBGR validation.
    pub fn is_pointer(&self) -> bool {
        matches!(
            self,
            CType::Ptr | CType::CStr | CType::StructPtr | CType::ArrayPtr | CType::FnPtr
        )
    }
}

/// FFI function signature descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FfiSignature {
    /// Return type.
    pub return_type: CType,
    /// Parameter types.
    pub param_types: SmallVec<[CType; 4]>,
    /// Is this a variadic function?
    pub is_variadic: bool,
    /// Number of fixed parameters (for variadic functions).
    pub fixed_param_count: u8,
    /// Layout index for return type if it's StructValue (index into ffi_layouts).
    #[serde(default)]
    pub return_layout_idx: Option<u16>,
    /// Layout indices for parameters that are StructValue (index into ffi_layouts).
    /// Parallel to param_types - None for non-struct types.
    #[serde(default)]
    pub param_layout_indices: SmallVec<[Option<u16>; 4]>,
}

impl Default for FfiSignature {
    fn default() -> Self {
        Self {
            return_type: CType::Void,
            param_types: SmallVec::new(),
            is_variadic: false,
            fixed_param_count: 0,
            return_layout_idx: None,
            param_layout_indices: SmallVec::new(),
        }
    }
}

impl FfiSignature {
    /// Creates a new signature with the given return type and parameter types.
    pub fn new(return_type: CType, param_types: SmallVec<[CType; 4]>) -> Self {
        let param_layout_indices = SmallVec::from_elem(None, param_types.len());
        Self {
            return_type,
            param_types,
            is_variadic: false,
            fixed_param_count: 0,
            return_layout_idx: None,
            param_layout_indices,
        }
    }

    /// Sets the layout index for struct-by-value return type.
    pub fn with_return_layout(mut self, layout_idx: u16) -> Self {
        self.return_layout_idx = Some(layout_idx);
        self
    }

    /// Sets the layout index for a struct-by-value parameter.
    pub fn with_param_layout(mut self, param_idx: usize, layout_idx: u16) -> Self {
        // Extend param_layout_indices if needed
        while self.param_layout_indices.len() <= param_idx {
            self.param_layout_indices.push(None);
        }
        self.param_layout_indices[param_idx] = Some(layout_idx);
        self
    }
}

/// FFI library descriptor.
///
/// Describes a native library that can be loaded for FFI.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FfiLibrary {
    /// Library name (e.g., "libSystem.B.dylib", "libc.so.6").
    pub name: StringId,
    /// Platform this library is for.
    pub platform: FfiPlatform,
    /// Is this library required? If false, missing library is not an error.
    pub required: bool,
    /// Library version (optional, for documentation).
    pub version: Option<StringId>,
}

impl FfiLibrary {
    /// Creates a new FFI library descriptor.
    pub fn new(name: StringId, platform: FfiPlatform) -> Self {
        Self {
            name,
            platform,
            required: true,
            version: None,
        }
    }
}

/// FFI symbol descriptor.
///
/// Describes a single FFI symbol (function or variable).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FfiSymbol {
    /// Symbol name (e.g., "getpid", "malloc").
    pub name: StringId,
    /// Library index (-1 for default/platform library).
    pub library_idx: i16,
    /// Calling convention.
    pub convention: CallingConvention,
    /// Function signature.
    pub signature: FfiSignature,
    /// Memory effects.
    pub memory_effects: MemoryEffects,
    /// Error handling protocol.
    pub error_protocol: ErrorProtocol,
    /// Sentinel value for ReturnCodePattern/SentinelWithErrno protocols.
    /// For ReturnCode(X): error when result == X.
    /// For ReturnValue(null): 0 (null pointer).
    /// For NegOneErrno: -1 (implicit, not used).
    #[serde(default)]
    pub error_sentinel: i64,
    /// Verum function ID that wraps this FFI symbol (optional).
    pub wrapper_fn: Option<FunctionId>,
    /// Whether this symbol has passed FFI type safety validation.
    #[serde(default)]
    pub validated: bool,
    /// Ownership semantics for pointer parameters.
    #[serde(default)]
    pub ownership: FfiOwnership,
}

/// FFI ownership semantics for pointer parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
#[derive(Default)]
pub enum FfiOwnership {
    /// Borrowed reference — caller retains ownership.
    #[default]
    Borrow = 0,
    /// Ownership transferred to callee — caller must not use after call.
    TransferTo = 1,
    /// Ownership transferred from callee — caller must free.
    TransferFrom = 2,
    /// Shared access — both sides may access concurrently.
    Shared = 3,
}

/// FFI contract: pre/postconditions for an FFI function.
///
/// `requires` expressions are checked before the call (debug mode only).
/// `ensures` expressions are checked after the call (debug mode only).
/// Stored as stringified expressions — compiled to asserts at call sites.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct FfiContract {
    /// Precondition expressions (stringified from AST).
    /// Empty = no preconditions.
    pub requires: Vec<String>,
    /// Postcondition expressions (stringified from AST).
    /// `result` refers to the return value.
    /// Empty = no postconditions.
    pub ensures: Vec<String>,
    /// Whether this function is declared thread-safe.
    pub thread_safe: bool,
}

impl FfiSymbol {
    /// Creates a new FFI symbol descriptor.
    pub fn new(name: StringId, signature: FfiSignature) -> Self {
        Self {
            name,
            library_idx: -1, // Default library
            convention: CallingConvention::C,
            signature,
            memory_effects: MemoryEffects::default(),
            error_protocol: ErrorProtocol::None,
            error_sentinel: 0,
            wrapper_fn: None,
            validated: false,
            ownership: FfiOwnership::default(),
        }
    }
}

/// FFI struct field descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FfiStructField {
    /// Codegen's interned field key. Runtime marshalling uses the field's
    /// declaration position and C byte offset.
    pub name: StringId,
    /// Field type.
    pub c_type: CType,
    /// Byte offset within the struct.
    pub offset: u32,
    /// Field size in bytes.
    pub size: u16,
    /// Field alignment.
    pub align: u16,
    /// For a field whose type is itself a record laid out for C
    /// (`c_type == CType::StructValue`), the index into
    /// `VbcModule::ffi_layouts` of THAT record's layout.
    ///
    /// `CType` is a bare tag, so it can say "a struct by value" and not
    /// which struct. Without this index the marshaller had no way to
    /// reach the nested layout and skipped such a field in both
    /// directions — a `DarwinStat.st_mtime` never travelled to C and
    /// never came back, so `core/io/fs.vr`'s `metadata()` reported every
    /// file as modified at the epoch (T1359). `None` for every scalar
    /// and pointer field, which is all of them in a flat C struct.
    ///
    /// `serde(default)` matches the two fields `FfiSignature` added the
    /// same way, and covers a self-describing format. It does NOT make
    /// this additive on the WIRE: the `.vbc` writer is `bincode`, which
    /// is positional and non-self-describing, so an archive written
    /// before this field fails to decode rather than defaulting. That is
    /// what `VERSION_MINOR` 15 marks, and the failure is loud — a
    /// `VbcError::Serialization`, not a misread. Every archive in the
    /// tree is regenerated by the build.
    #[serde(default)]
    pub nested_layout: Option<u16>,
}

/// FFI struct layout descriptor.
///
/// Describes the memory layout of a C struct for marshalling.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FfiStructLayout {
    /// Struct name.
    pub name: StringId,
    /// Total struct size in bytes.
    pub size: u32,
    /// Struct alignment.
    pub align: u16,
    /// Field descriptors.
    pub fields: Vec<FfiStructField>,
    /// Corresponding Verum type ID (if any).
    pub verum_type: Option<TypeId>,
}

impl FfiStructLayout {
    /// Creates a new FFI struct layout.
    pub fn new(name: StringId, size: u32, align: u16) -> Self {
        Self {
            name,
            size,
            align,
            fields: Vec::new(),
            verum_type: None,
        }
    }

    /// Adds a field to the struct layout.
    pub fn add_field(&mut self, field: FfiStructField) {
        self.fields.push(field);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_string_table_intern() {
        let mut table = StringTable::new();

        let id1 = table.intern("hello");
        let id2 = table.intern("world");
        let id3 = table.intern("hello"); // duplicate

        assert_eq!(id1, id3); // Same string, same ID
        assert_ne!(id1, id2); // Different strings, different IDs

        assert_eq!(table.get(id1), Some("hello"));
        assert_eq!(table.get(id2), Some("world"));
    }

    #[test]
    fn test_module_creation() {
        let mut module = VbcModule::new("test_module".to_string());

        // Add a string
        let hello_id = module.intern_string("hello");
        assert_eq!(module.get_string(hello_id), Some("hello"));

        // Add a constant
        let const_id = module.add_constant(Constant::Int(42));
        assert_eq!(module.get_constant(const_id), Some(&Constant::Int(42)));

        // Add a function
        let func = FunctionDescriptor::new(hello_id);
        let func_id = module.add_function(func);
        assert!(module.get_function(func_id).is_some());
    }

    #[test]
    fn indexed_method_candidates_preserve_boundaries_order_and_receiver() {
        fn add(module: &mut VbcModule, name: &str, owner: TypeId, body_length: u32) -> FunctionId {
            let name = module.intern_string(name);
            let id = FunctionId(module.functions.len() as u32);
            module.add_function(FunctionDescriptor {
                name,
                id,
                parent_type: Some(owner),
                bytecode_length: body_length,
                ..Default::default()
            })
        }
        let mut module = VbcModule::new("drivers".into());
        let port = TypeId(1200);
        let foreign = TypeId(1201);
        add(&mut module, "net.AirPort.poll", foreign, 1);
        let first = add(&mut module, "net.Port.poll", port, 0);
        let other = add(&mut module, "net.Port.poll", foreign, 1);
        assert_eq!(
            module.find_function_by_name_for_receiver("net.Port.poll", Some(foreign)),
            Some(other)
        );
        let matches = |module: &VbcModule| {
            module
                .functions_with_suffix("Port.poll")
                .map(|(slot, _, _)| slot)
                .collect::<Vec<_>>()
        };
        assert_eq!(matches(&module), [first, other]);
        let chosen = add(&mut module, "net.Port.poll", port, 1);
        assert_eq!(matches(&module), [first, other, chosen]);
        assert_eq!(
            module.find_function_by_name_for_receiver("net.Port.poll", Some(port)),
            Some(chosen)
        );
        assert_eq!(module.find_function_by_unique_bare_suffix("poll"), None);
        assert!(module.functions_with_suffix("Port.accept").next().is_none());
        let renamed = module.intern_string("net.Port.accept");
        module.get_function_mut(chosen).unwrap().name = renamed;
        assert_eq!(matches(&module), [first, other]);
        assert_eq!(module.functions_named("net.Port.accept").next().unwrap().0, chosen);
        assert_eq!(module.functions_with_suffix("Port.accept").next().unwrap().0, chosen);
    }

    #[test]
    fn test_constant_tags() {
        assert_eq!(Constant::Int(0).tag(), 0x01);
        assert_eq!(Constant::Float(0.0).tag(), 0x02);
        assert_eq!(Constant::String(StringId(0)).tag(), 0x03);
    }
}

// ============================================================================
// Precompiled-stdlib archive extensions (Phase 3 of #precompile-stdlib).
//
// Multi-variant function bodies, theorem table, framework provenance,
// and discharge receipts. Every type below is `#[serde(default)]`
// optional on `VbcModule`; an unmodified VBC module emitted by today's
// codegen has empty vectors here, so backward-compat with on-disk
// caches and registry artefacts is automatic.
// ============================================================================

/// Per-function variant table — sparse, only target-conditional
/// functions appear. The loader picks `variants[i]` whose
/// `cfg_key_id`-indexed [`crate::cfg_key::CfgKey`] matches the active
/// target triple's resolved key.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionVariantSet {
    /// Which function this set applies to. Sparse — most functions
    /// have no entry in `VbcModule.function_variants` and use their
    /// `FunctionDescriptor.bytecode_offset/length` directly.
    pub function_id: FunctionId,
    /// One entry per `#[cfg(...)]` arm in the source. The loader scans
    /// in order and returns the first match; the precompiler emits
    /// them sorted from most-specific to least-specific so a
    /// `cfg(all(target_os = "macos", target_arch = "aarch64"))` arm
    /// shadows a plain `cfg(target_os = "macos")` arm.
    pub variants: SmallVec<[VbcVariant; 4]>,
}

/// One target-conditional bytecode region.
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct VbcVariant {
    /// Index into `VbcModule.cfg_keys`. The cfg-key table is
    /// content-deduplicated — many variants of different functions
    /// can share the same `cfg(target_os = "macos")` key by ID.
    pub cfg_key_id: u16,
    /// 16-bit pad keeps the struct 12 bytes aligned. Reserved for a
    /// future `linkage / weak / inline` flag set without breaking
    /// the on-disk layout.
    #[serde(default)]
    pub flags: u16,
    /// Variant body offset within `VbcModule.bytecode` (or within the
    /// archive's body region when read from `.vbca`).
    pub bytecode_offset: u32,
    /// Variant body length in bytes.
    pub bytecode_length: u32,
}

/// Theorem / axiom / lemma / corollary / tactic entry — the
/// proof-layer artefact preserved in VBC archives. The optimised
/// processed representation lives here: typed predicate body
/// (PropositionRef → FunctionId), per-backend translations, lifecycle
/// status, ATS-V annotations.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoremEntry {
    /// Local index — stable within this VBC module.
    pub id: TheoremId,

    /// Theorem name (qualified: `core.math.giry.giry_left_identity`).
    pub name: StringId,

    /// Module path the theorem is declared in — used for downstream
    /// audit output.
    pub module_path: StringId,

    /// Discriminator (theorem / lemma / corollary / axiom / tactic).
    pub kind: TheoremKind,

    /// Best-effort propositional text. Used as fallback when no
    /// per-backend rendering is available; foreign tools that lack a
    /// translation receive the text in a comment plus `Prop`.
    pub propositional_text: StringId,

    /// Per-backend rendered propositions (`coq` / `lean` / `agda` /
    /// `isabelle` / `dedukti`). Stored as already-rendered text so
    /// the cross-format export path is a HashMap lookup, not a
    /// re-render.
    #[serde(default)]
    pub per_backend_propositions: SmallVec<[(StringId, StringId); 5]>,

    /// Theorem parameters — name + per-backend type-text per
    /// parameter (`Theorem foo (n : Z) : ...` etc.).
    #[serde(default)]
    pub params: SmallVec<[TheoremParamEntry; 4]>,

    /// Generic type parameters (`<S: RichS>`-style). Emitted as
    /// implicit arguments preceding the value parameters.
    #[serde(default)]
    pub generics: SmallVec<[TheoremGenericEntry; 2]>,

    /// True iff the source carried a proof body. Statements without
    /// a proof body are treated as axioms (postulates) by foreign
    /// tools regardless of `kind`.
    pub has_proof: bool,

    /// `@framework(name, citation)` framework attribution. Empty when
    /// the theorem is a native Verum statement (not citing an external
    /// formal system).
    #[serde(default)]
    pub framework: Option<StringId>,
    /// `@framework(name, "citation")` citation text.
    #[serde(default)]
    pub framework_citation: Option<StringId>,

    /// ATS-V `Lifecycle` status marker — `[T]` Theorem / `[H]`
    /// Hypothesis / `[D]` Discharged / `[C]` Conjecture / `[P]`
    /// Pending / `[I]` Inert / `[✗]` Refuted. Encoded as a small
    /// enum so the round-trip is stable.
    #[serde(default)]
    pub lifecycle: TheoremLifecycle,

    /// Pointer to the predicate's compiled body (the same VBC function
    /// that `requires`/`ensures` predicates compile to). `None` for
    /// axioms without a runtime witness.
    #[serde(default)]
    pub proposition_body: Option<FunctionId>,

    /// Pointers into `VbcModule.discharge_receipts` for every
    /// successful kernel re-check / SMT discharge / Lean replay.
    /// Empty for `[H]` / `[C]` / `[P]` lifecycle entries.
    #[serde(default)]
    pub discharged_by: SmallVec<[DischargeRef; 2]>,
}

/// Identifier for a [`TheoremEntry`] within a single [`VbcModule`].
/// Kept distinct from [`FunctionId`] so the linker can dedup these
/// independently when merging multiple archives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct TheoremId(pub u32);

/// Theorem-shape discriminator — round-trips with stable string tags.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TheoremKind {
    /// A full theorem.
    Theorem,
    /// A lemma — an auxiliary result supporting a theorem.
    Lemma,
    /// A corollary — an immediate consequence of a preceding result.
    Corollary,
    /// An axiom — asserted without proof.
    Axiom,
    /// A tactic — a reusable proof step rather than a proposition.
    Tactic,
}

/// Lifecycle status marker — mirrors the seven-symbol CVE alphabet
/// (`[T]` / `[H]` / `[D]` / `[C]` / `[P]` / `[I]` / `[✗]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum TheoremLifecycle {
    /// `[T]` — discharged theorem, certificate available.
    Theorem,
    /// `[H]` — hypothesis pending discharge.
    #[default]
    Hypothesis,
    /// `[D]` — defined / construction-only (no proof obligation).
    Defined,
    /// `[C]` — conjecture, no obligation set up.
    Conjecture,
    /// `[P]` — pending obligation, work in progress.
    Pending,
    /// `[I]` — inert / archived; carries history but is not load-
    /// bearing for current proofs.
    Inert,
    /// `[✗]` — explicitly refuted (counterexample known).
    Refuted,
}

/// One theorem parameter binding: `(name: T)` shape with per-backend
/// `T` translations stored as already-rendered text.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoremParamEntry {
    /// Parameter name, interned in the module string pool.
    pub name: StringId,
    /// Per-backend type-text. `(backend_id, rendered_type_text)`.
    /// Backend IDs match `per_backend_propositions` keys.
    pub per_backend_type: SmallVec<[(StringId, StringId); 4]>,
}

/// One generic type-parameter binding: `<S: Bound>` shape with
/// per-backend `Bound` translations. Bound is optional when the
/// generic carries no protocol constraint.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TheoremGenericEntry {
    /// Generic parameter name, interned in the module string pool.
    pub name: StringId,
    /// Per-backend bound text. Empty when `<S>` has no `: Bound`.
    pub per_backend_bound: SmallVec<[(StringId, StringId); 2]>,
}

/// Reference into [`VbcModule::discharge_receipts`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DischargeRef(pub u32);

/// One discharge receipt — describes which kernel rule + which backend
/// emitted a certificate for a theorem / refinement obligation. The
/// certificate body itself is content-addressed (`cert_hash`) and
/// stored externally in `~/.verum/cert-store/`; this entry is the
/// *contract*, not the body.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DischargeReceipt {
    /// Pointer to the theorem this receipt discharges.
    pub theorem_id: TheoremId,
    /// Backend that produced the certificate (`smt`, `smt_lemma`,
    /// `lean`, `coq`, `agda`, `isabelle`, `dedukti`, …).
    pub backend: StringId,
    /// Backend version pin at discharge time. The kernel-recheck
    /// pipeline refuses to trust a receipt whose backend version
    /// drifted from the in-binary expectation.
    pub backend_version: StringId,
    /// Content hash of the certificate body — the cert-store key.
    /// Blake3-encoded as 32 bytes for stability across compiler
    /// versions.
    pub cert_hash: [u8; 32],
    /// Wall-clock timestamp at discharge (seconds since UNIX epoch).
    /// Audit logs use this; the trust contract does not.
    pub discharged_at_seconds: i64,
    /// Kernel rule the discharge invoked (`K-Refine-omega` /
    /// `K-Universe-Ascent` / etc.). Empty when the discharge is a
    /// pure backend roundtrip without kernel involvement.
    #[serde(default)]
    pub kernel_rule: StringId,
}

/// `@framework(name, citation)` and
/// `@framework_translate(src, tgt, citation)` provenance edges
/// captured into the archive at precompile time.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FrameworkProvenance {
    /// `@framework(name, citation)` markers — one entry per attribute.
    pub citations: Vec<FrameworkCitation>,
    /// `@framework_translate(src, tgt, citation)` bridge edges.
    pub translations: Vec<FrameworkTranslation>,
}

/// One `@framework(name, citation)` attribute occurrence.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrameworkCitation {
    /// Framework name as written in `@framework(name, citation)`.
    pub framework_name: StringId,
    /// Citation text for the framework reference.
    pub citation: StringId,
    /// Theorem / function this citation decorates.
    pub item_kind: ProvenanceItemKind,
    /// Local item ID — interpretation depends on `item_kind`.
    pub item_id: u32,
}

/// One `@framework_translate(src, tgt, citation)` bridge edge.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrameworkTranslation {
    /// Source framework of the translation edge.
    pub source_framework: StringId,
    /// Target framework of the translation edge.
    pub target_framework: StringId,
    /// Citation backing the translation.
    pub citation: StringId,
    /// Theorem / function this translation decorates.
    pub item_kind: ProvenanceItemKind,
    /// Local item ID — interpretation depends on `item_kind`.
    pub item_id: u32,
}

/// Discriminator for the local item ID stored in
/// [`FrameworkCitation`] / [`FrameworkTranslation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProvenanceItemKind {
    /// `item_id` is a [`FunctionId`]'s u32 representation.
    Function,
    /// `item_id` is a [`TheoremId`]'s u32 representation.
    Theorem,
}

#[cfg(test)]
mod precompile_extension_tests {
    use super::*;
    use crate::cfg_key::{CfgKey, TargetArch, TargetOs};

    fn make_module() -> VbcModule {
        VbcModule::new("test".to_string())
    }

    #[test]
    fn defaults_are_empty() {
        let m = make_module();
        assert!(m.cfg_keys.is_empty());
        assert!(m.function_variants.is_empty());
        assert!(m.theorems.is_empty());
        assert!(m.discharge_receipts.is_empty());
        assert!(m.framework_provenance.citations.is_empty());
        assert!(m.framework_provenance.translations.is_empty());
    }

    /// T0103 LEG-2b: an unresolved band reference whose recorded name
    /// is a re-export spelling of a registry intrinsic fn-form gets a
    /// synthesized wrapper body bound in the band map; a runtime-raw
    /// bodyless decl (no registry entry) and a non-core name stay
    /// unresolved.
    #[test]
    fn band_wrapper_synthesis_binds_registry_intrinsics_only() {
        let mut m = make_module();
        let eq_band = XMOD_CALL_ID_BAND_BASE;
        let raw_band = XMOD_CALL_ID_BAND_BASE + 1;
        let user_band = XMOD_CALL_ID_BAND_BASE + 2;
        let eq_sid = m.intern_string("core.base.primitives.eq");
        let raw_sid = m.intern_string("core.intrinsics.runtime.io.__async_read_raw");
        let user_sid = m.intern_string("myapp.util.eq");
        m.external_function_names.push((FunctionId(eq_band), eq_sid));
        m.external_function_names.push((FunctionId(raw_band), raw_sid));
        m.external_function_names.push((FunctionId(user_band), user_sid));

        let unresolved = m.resolve_external_bands();
        assert_eq!(unresolved.len(), 3, "empty module resolves nothing");

        let bound = m.synthesize_intrinsic_band_wrappers();
        assert_eq!(bound, 1, "exactly the registry-covered core name binds");

        let wrapper = m
            .resolve_band_id(eq_band)
            .expect("eq band id bound to a wrapper");
        let desc = m.get_function(wrapper).expect("wrapper descriptor exists");
        assert_eq!(
            m.get_string(desc.name),
            Some("__band_wrapper$core$base$primitives$eq"),
            "wrapper registered under the dotless technical name — the \
             band map is its ONLY route"
        );
        assert!(desc.bytecode_length > 0, "wrapper has a real encoded body");
        assert_eq!(desc.register_count, 3, "eq wrapper: r0, r1 params + r2 dest");
        let instrs = desc.instructions.as_ref().expect("decoded body attached");
        assert!(
            matches!(instrs.last(), Some(crate::instruction::Instruction::Ret { .. })),
            "wrapper body ends in Ret"
        );

        // The dotless registration must be invisible to every by-name
        // scan (exact, `.suffix`, ranked) — a dotted registration would
        // let OTHER re-export spellings silently capture the wrapper.
        assert!(m.find_function_by_name("core.base.primitives.eq").is_none());
        assert!(m.find_function_by_name("primitives.eq").is_none());
        assert!(m.find_function_by_name("eq").is_none());
        assert!(
            m.resolve_function_by_name_ranked("core.other.primitives.eq")
                .is_none(),
            "a sibling re-export spelling must NOT ranked-resolve onto the wrapper"
        );

        // The runtime-raw decl and the user-spelled name must stay out.
        assert!(m.resolve_band_id(raw_band).is_none());
        assert!(m.resolve_band_id(user_band).is_none());

        // Idempotence: a second pass binds nothing new and appends no
        // duplicate wrapper functions.
        let fn_count = m.functions.len();
        assert_eq!(m.synthesize_intrinsic_band_wrappers(), 0);
        assert_eq!(m.functions.len(), fn_count);

        // Post-mono shape: `resolve_external_bands` recomputes (wipes)
        // the map; the mangled wrapper is invisible to ranked
        // resolution, so the eq entry reads unresolved again — the
        // re-synthesis pass must REBIND to the existing wrapper, never
        // append a duplicate.
        let unresolved2 = m.resolve_external_bands();
        assert_eq!(unresolved2.len(), 3, "map recompute cannot see the wrapper");
        assert_eq!(m.synthesize_intrinsic_band_wrappers(), 1);
        assert_eq!(m.functions.len(), fn_count, "wrapper reused, not duplicated");
        assert_eq!(m.resolve_band_id(eq_band), Some(wrapper));
    }

    #[test]
    fn universal_function_resolves_via_descriptor() {
        let mut m = make_module();
        // Synthesise a function whose body is at offset 100, length 32.
        let mut desc = FunctionDescriptor {
            has_source_body: false,
            owned_value_parameters: false,
            closure_capture_count: None,
            invocation_type_params: 0,
            explicit_type_param_ids: Vec::new(),
            id: FunctionId(0),
            name: m.intern_string("hello"),
            parent_type: None,
            type_params: SmallVec::new(),
            params: SmallVec::new(),
            return_type: crate::types::TypeRef::Concrete(crate::types::TypeId::UNIT),
            contexts: SmallVec::new(),
            properties: crate::types::PropertySet::default(),
            bytecode_offset: 100,
            bytecode_length: 32,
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
            origin_module: None,
            value_uses: None,
            semantic_params: None,
            semantic_return: None,
            source_receiver: None,
            source_signature: None,
            source_definition: None,
            declaration_identity: None,
        };
        // Backwards-compat field is filled with the existing layout.
        let _ = &mut desc;
        m.functions.push(desc);

        let intern = |s: &str| m.strings.intern(s);
        // Mutable borrow conflict — re-do via a counter so the test
        // doesn't entangle borrows of `m` and `intern`.
        let cfg = CfgKey {
            os: Some(TargetOs::Darwin),
            arch: Some(TargetArch::Aarch64),
            ..CfgKey::default()
        };
        let _ = intern;
        let region = m.resolve_bytecode_region(FunctionId(0), &cfg);
        assert_eq!(region, Some((100, 32)));
    }

    #[test]
    fn variant_table_overrides_descriptor() {
        let mut m = make_module();
        // One placeholder function so the variant lookup has a target.
        let desc = FunctionDescriptor {
            has_source_body: false,
            owned_value_parameters: false,
            closure_capture_count: None,
            invocation_type_params: 0,
            explicit_type_param_ids: Vec::new(),
            id: FunctionId(0),
            name: m.intern_string("syscall_x"),
            parent_type: None,
            type_params: SmallVec::new(),
            params: SmallVec::new(),
            return_type: crate::types::TypeRef::Concrete(crate::types::TypeId::UNIT),
            contexts: SmallVec::new(),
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
            origin_module: None,
            value_uses: None,
            semantic_params: None,
            semantic_return: None,
            source_receiver: None,
            source_signature: None,
            source_definition: None,
            declaration_identity: None,
        };
        m.functions.push(desc);

        // Two cfg keys: darwin and linux.
        m.cfg_keys.push(CfgKey {
            os: Some(TargetOs::Darwin),
            ..CfgKey::default()
        });
        m.cfg_keys.push(CfgKey {
            os: Some(TargetOs::Linux),
            ..CfgKey::default()
        });

        m.function_variants.push(FunctionVariantSet {
            function_id: FunctionId(0),
            variants: SmallVec::from_vec(vec![
                VbcVariant {
                    cfg_key_id: 0,
                    flags: 0,
                    bytecode_offset: 100,
                    bytecode_length: 16,
                },
                VbcVariant {
                    cfg_key_id: 1,
                    flags: 0,
                    bytecode_offset: 200,
                    bytecode_length: 24,
                },
            ]),
        });

        let darwin = CfgKey {
            os: Some(TargetOs::Darwin),
            arch: Some(TargetArch::Aarch64),
            ..CfgKey::default()
        };
        let linux = CfgKey {
            os: Some(TargetOs::Linux),
            arch: Some(TargetArch::X86_64),
            ..CfgKey::default()
        };
        let windows_active = CfgKey {
            os: Some(TargetOs::Windows),
            arch: Some(TargetArch::X86_64),
            ..CfgKey::default()
        };

        assert_eq!(
            m.resolve_bytecode_region(FunctionId(0), &darwin),
            Some((100, 16))
        );
        assert_eq!(
            m.resolve_bytecode_region(FunctionId(0), &linux),
            Some((200, 24))
        );
        // No matching variant for Windows — function is elided for
        // this target.
        assert_eq!(
            m.resolve_bytecode_region(FunctionId(0), &windows_active),
            None
        );
    }
}
