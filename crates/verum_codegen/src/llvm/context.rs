//! Per-function lowering context for VBC → LLVM IR.
//!
//! This module manages the state needed during the lowering of a single
//! VBC function to LLVM IR.

use std::collections::HashMap;

use verum_common::{Map, Maybe, Set, Shared, Text};
use verum_llvm::values::BasicValue;
use verum_llvm::basic_block::BasicBlock;
use verum_llvm::builder::Builder;
use verum_llvm::context::Context;
use verum_llvm::module::Module;
use verum_llvm::types::BasicTypeEnum;
use verum_llvm::values::{BasicValueEnum, FunctionValue, IntValue, PointerValue};
use verum_vbc::{
    array_storage::ArrayResultFact,
    instruction::{Instruction, Reg},
    module::{FunctionDescriptor, ParamDescriptor, VbcModule},
    types::{BuiltinValueStorage, TypeId, TypeRef},
};

/// A Maybe payload's nominal name supports dispatch. Only a concrete
/// immediate payload type proves that its bits are a scalar value.
#[derive(Clone, Debug)]
pub(super) struct MaybePayloadType {
    pub(super) name: Text,
    pub(super) scalar: Maybe<TypeId>,
}

/// Codegen sentinel for a Call with no selected declaration.
pub(super) const UNRESOLVED_CALL_ID: u32 = 0x7fff_ffff;

/// Exception handler info for structured exception handling.
#[derive(Debug, Clone)]
pub struct ExceptionHandler<'ctx> {
    /// Basic block for the exception handler code.
    pub handler_block: BasicBlock<'ctx>,
    /// Basic block to continue after catch (after try-end).
    pub continuation_block: Option<BasicBlock<'ctx>>,
}

use super::cbgr::CbgrLowering;
use super::error::{BuildExt, LlvmLoweringError, OptionExt, Result};
use super::register_types::{InteriorReference, MethodDispatchTable, RegisterType, RegisterTypeMap};
use super::types::{RefTier, TypeLowering};
use std::sync::Arc;

/// Pre-built index for O(1) function name lookups in VBC modules.
///
/// Replaces O(n) linear scans of `vbc_mod.functions` in instruction.rs
/// Strategy 2/3 with efficient HashMap lookups.
#[derive(Debug, Clone, Default)]
pub struct FuncNameIndex {
    /// Method suffix → list of (function_index, full_name, param_count).
    /// E.g., ".push" → [(42, "List.push", 2), (99, "Deque.push", 2)]
    pub by_suffix: HashMap<String, Vec<FuncIndexEntry>>,
    /// Full function name → (function_index, param_count).
    /// E.g., "List.push" → (42, 2)
    pub by_name: HashMap<String, FuncIndexEntry>,
    /// Checked installation sites in this immutable image, grouped by context and member.
    pub(super) structural_context_targets: std::sync::OnceLock<
        std::result::Result<Map<(u32, u16), verum_common::OrderedSet<u32>>, Text>,
    >,
}

#[derive(Debug, Clone)]
pub struct FuncIndexEntry {
    pub index: usize,
    pub name: String,
    pub param_count: u16,
}

impl FuncNameIndex {
    /// Build the index from a VBC module.
    pub fn build(vbc_module: &VbcModule) -> Self {
        let mut by_suffix: HashMap<String, Vec<FuncIndexEntry>> = HashMap::new();
        let mut by_name: HashMap<String, FuncIndexEntry> = HashMap::new();

        for (idx, func_desc) in vbc_module.functions.iter().enumerate() {
            let fname = vbc_module.strings.get(func_desc.name).unwrap_or("");
            if fname.is_empty() {
                continue;
            }
            let entry = FuncIndexEntry {
                index: idx,
                name: fname.to_string(),
                param_count: func_desc.params.len() as u16,
            };
            // NAME-OWNERSHIP COHERENCE (task #22 regression root): the
            // by_name winner MUST be the same descriptor Phase-2 body
            // dedup lowers — FIRST NON-EMPTY body, positional-first when
            // all are empty (the Tier-0 find_function_by_name rule).
            // The historical blind insert was LAST-wins: for the two
            // `Int.checked_mul` descriptors (by-value first, `&self`
            // ChkRef/Deref variant last) every index consumer — call
            // resolution, the BODY-FACT receiver/arg spill scans — read
            // the `&self` BODY while the by-value one was lowered, so
            // callers spilled an address into a by-value callee
            // (parse("5m") → garbage × unit → Overflow → Err).
            let has_body = |fd: &verum_vbc::module::FunctionDescriptor| -> bool {
                fd.bytecode_length > 0
                    || fd
                        .instructions
                        .as_ref()
                        .map(|i| !i.is_empty())
                        .unwrap_or(false)
            };
            match by_name.get(fname) {
                Some(existing) => {
                    let existing_has_body = vbc_module
                        .functions
                        .get(existing.index)
                        .map(has_body)
                        .unwrap_or(false);
                    if !existing_has_body && has_body(func_desc) {
                        by_name.insert(fname.to_string(), entry.clone());
                    }
                }
                None => {
                    by_name.insert(fname.to_string(), entry.clone());
                }
            }
            // Index by method suffix (part after last '.')
            if let Some(dot_pos) = fname.rfind('.') {
                let suffix = &fname[dot_pos..]; // e.g., ".push"
                by_suffix
                    .entry(suffix.to_string())
                    .or_default()
                    .push(entry.clone());
            }
            // Also index by bare name for exact matches
            by_suffix.entry(fname.to_string()).or_default().push(entry);
        }

        FuncNameIndex { by_suffix, by_name, structural_context_targets: Default::default() }
    }

    /// Find functions matching a method suffix (e.g., ".push").
    pub fn find_by_suffix(&self, suffix: &str) -> &[FuncIndexEntry] {
        self.by_suffix
            .get(suffix)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    /// Find a function by exact name.
    pub fn find_by_name(&self, name: &str) -> Option<&FuncIndexEntry> {
        self.by_name.get(name)
    }
}

/// Exact descriptor names for one immutable lowering input. The first
/// descriptor for an ID owns its name; the first matching name owns lookup.
/// This preserves the nested get_type_name scan without its quadratic cost.
#[derive(Debug, Default)]
pub struct TypeNameIndex {
    by_name: Map<Text, usize>,
}

impl TypeNameIndex {
    pub fn build(module: &VbcModule) -> Self {
        let mut by_name = Map::new();
        let mut seen = Set::new();
        for (index, descriptor) in module.types.iter().enumerate() {
            if seen.insert(descriptor.id)
                && let Some(name) = module.get_string(descriptor.name)
            {
                by_name.entry(Text::from(name)).or_insert(index);
            }
        }
        Self { by_name }
    }

    pub fn find(&self, name: &str) -> Option<usize> {
        self.by_name.get(&Text::from(name)).copied()
    }
}

/// Kind of a closure capture, recorded at `NewClosure` from the enclosing
/// function's live register marks so the closure body prologue can re-apply
/// the mark. Without it a captured `Text` loses its type mark across the env
/// boundary and prints as a raw pointer under AOT (T0241 facet-2).
#[derive(Clone, Copy, Debug)]
pub enum CaptureKind {
    Text,
    List,
    Map,
    Float,
    Bool,
    Chan,
    Plain,
}

/// A selected native formation operation, preserved only along proven carrier
/// moves. The optional telescope belongs to its owned environment producer.
#[derive(Clone)]
pub(super) struct CallableProducer {
    pub target: verum_vbc::module::FunctionId,
    pub lexical: verum_common::List<verum_vbc::TypeRef>,
    pub owned_captures: Option<verum_common::Shared<verum_common::List<verum_vbc::TypeRef>>>,
    pub captured: super::callable_entries::Inputs,
}

/// Only a declaration installed by the VBC prepass spans instructions that
/// redefine a register. A provider or a copied hint belongs to one value.
enum OwnerHint {
    Declaration(Text),
    Value(Text),
}

/// Per-function lowering context.
///
/// Manages register values, basic blocks, and statistics for a single
/// function being lowered.
pub struct FunctionContext<'a, 'ctx> {
    /// The same configured machine that supplies this module's target layout.
    pub(crate) target_machine: Option<&'a verum_llvm::targets::TargetMachine>,
    /// Borrowed once from the owner of this module's target machine.
    pub(crate) target_layout: Option<&'a verum_vbc::target_layout::TargetLayout>,
    sticky_type_hints: Map<u16, OwnerHint>,
    /// LLVM function being built.
    function: FunctionValue<'ctx>,

    /// LLVM module containing the function.
    module: &'a Module<'ctx>,

    /// VBC module for FFI symbol table and metadata access.
    /// Required for zero-cost FFI lowering.
    vbc_module: Option<&'a VbcModule>,
    /// Exact descriptor of this emitted body, independent of native symbol names.
    vbc_function_id: Option<verum_vbc::module::FunctionId>,

    /// Pre-built function name index for O(1) lookups (shared across all functions).
    func_name_index: Option<Arc<FuncNameIndex>>,
    type_name_index: Option<Shared<TypeNameIndex>>,

    /// VBC func_id → LLVM function value mapping (shared from lowering context).
    /// Enables Call instructions to resolve by func_id instead of name, avoiding
    /// name collision issues where multiple VBC functions share a name.
    func_id_map: Option<Arc<HashMap<u32, FunctionValue<'ctx>>>>,

    /// Final executable source-body summaries, keyed by the actual native target.
    array_returns: Shared<super::array_storage::ArrayReturns<'ctx>>,
    pub(super) array_storage: super::array_storage::ArrayStorage,

    /// LLVM builder for instruction generation.
    builder: Builder<'ctx>,

    /// Type lowering helper.
    types: TypeLowering<'ctx>,

    /// CBGR lowering helper.
    cbgr: CbgrLowering<'ctx>,

    /// Register values (register index → LLVM value).
    registers: HashMap<u16, BasicValueEnum<'ctx>>,

    /// Register stack slots for mutable registers.
    register_slots: HashMap<u16, PointerValue<'ctx>>,

    /// Basic block map (block index → LLVM BasicBlock).
    blocks: HashMap<u32, BasicBlock<'ctx>>,

    /// Current CBGR tier for optimizations.
    current_tier: RefTier,

    /// Per-register CBGR tiers for escape-analysis-based optimization.
    /// Registers marked as Tier1 have been proven safe by escape analysis.
    register_tiers: HashMap<u16, RefTier>,

    /// Registers that contain references (for escape tracking).
    reference_registers: HashMap<u16, ReferenceInfo>,

    /// Instruction counter.
    instruction_count: usize,
    pub(crate) native_calls: verum_common::List<super::native_call::NativeCallReceipt<'ctx>>,
    pub(crate) reference_sites: verum_common::List<super::native_call::ReferenceSite<'ctx>>,
    native_argument_count: usize,

    /// Function name for diagnostics.
    function_name: Text,

    /// CBGR elimination statistics.
    cbgr_elimination_stats: CbgrEliminationStats,

    /// Stack of exception handlers for structured exception handling.
    exception_handlers: Vec<ExceptionHandler<'ctx>>,
    /// Emitting a validated sequence of DropTyped instructions before rethrow.
    pub(super) emitting_unwind_cleanup: Option<IntValue<'ctx>>,

    /// Pointer to the current exception value (allocated on first use).

    /// When true, registers use alloca-based storage (for multi-block functions).
    /// This ensures values persist across basic block boundaries.
    alloca_mode: bool,

    /// Alloca slots for registers in alloca mode (register index → alloca ptr).
    alloca_registers: HashMap<u16, PointerValue<'ctx>>,
    /// Pinned scalar bindings whose native address may leave this frame.
    addressed_scalars: Map<u16, super::addressed_scalar::AddressedScalar<'ctx>>,

    /// Tracks the LLVM type of each alloca register (for typed loads in alloca mode).
    alloca_register_types: HashMap<u16, BasicTypeEnum<'ctx>>,

    /// Registers that carry 128-bit integer values somewhere in this function
    /// (T0272 wide-slot model). Seeded by the VBC pre-scan (LoadK of an
    /// `Constant::Int128`, propagated through Mov / integer arithmetic to
    /// fixpoint). A wide register's alloca slot is `i128` for the WHOLE
    /// function and every store widens into it (sext for ints, bit-pattern
    /// zext for float/ptr), so narrow values round-trip exactly and a
    /// basic-block merge can never read a half-written slot — the same
    /// single-slot-per-register invariant the uniform-i64 model pins,
    /// widened to 16 bytes only where the pre-scan proves it is needed.
    wide_int_registers: std::collections::HashSet<u16>,
    /// Class shared by all reaching values of the current scalar operands.
    pub(super) scalar_input: Maybe<super::vbc_lowering::instruction_flow::scalars::ScalarClass>,
    /// Machine-word operands proven on every incoming edge at the current operation.
    pub(super) integer_word_inputs: [Maybe<Reg>; 2],
    pub(super) conditional_integer_inputs: [Maybe<Reg>; 2],
    /// Runtime width accompanies numeric values only in functions with a mixed-width use.
    integer_width_flags: Map<Reg, PointerValue<'ctx>>,

    /// Registers that hold string pointers (for correct DebugPrint dispatch).
    /// NOTE: Being replaced by text_registers. Kept during migration.
    string_registers: std::collections::HashSet<u16>,

    /// Registers that hold Text* pointers (new flat {ptr, len, cap} layout).
    /// Text objects are 24-byte heap structs. Register holds i64 = pointer to struct.
    text_registers: std::collections::HashSet<u16>,

    /// Registers that hold boolean values (for correct Not dispatch: logical vs bitwise).
    bool_registers: std::collections::HashSet<u16>,

    /// Registers that hold float values (for correct ToString dispatch: float vs int).
    float_registers: std::collections::HashSet<u16>,

    /// Parameter registers whose declared type is a scalar `&T` reference (task #41).
    /// A comparison (`a == b`) with exactly one such operand must compare the
    /// pointee VALUE, not value-vs-pointer: the interpreter auto-derefs a CBGR-ref
    /// operand at CmpI/CmpG runtime, but the AOT stores a scalar `&T` param as a
    /// raw pointer indistinguishable from an Int, so CmpI / lower_cmp_generic
    /// consult this set to deref the lone reference operand before comparing.
    /// (Only scalar pointees — Int/Float/Bool/sized-ints — are marked; &Text /
    /// &List / &Map keep their existing string/list/map handling.)
    ref_param_registers: std::collections::HashSet<u16>,

    /// Pre-scanned float registers: registers that VBC BinaryF/UnaryF/CmpF/LoadK(Float)
    /// will use. Unlike float_registers, these are NOT cleared by set_register().
    /// (Migrated to reg_types — prescan_float flag)
    /// Pre-scanned text registers: registers that the pre-pass determined hold Text values
    /// (e.g., AsVar extracting from Result<Text, E>). Unlike text_registers, these are
    /// NOT cleared by set_register(), so instructions like AsVar can restore text marking.
    /// (Migrated to reg_types — prescan_text flag)
    /// Variant registers with float fields: (variant_reg, field_idx) → true.
    /// Used by GetVariantData to mark extracted float fields as float_registers.
    variant_float_fields: std::collections::HashSet<(u16, u32)>,

    /// Registers that hold list header pointers (for correct GetE/SetE: header indirection).
    list_registers: std::collections::HashSet<u16>,

    /// Registers that hold lists whose elements are strings (List<Text>).
    /// Used by GetE to propagate string_register tracking through list access.
    /// (Migrated to reg_types — RegisterType::List { element: Text })
    /// Registers that hold channel pointers (for channel method dispatch in CallM).
    chan_registers: std::collections::HashSet<u16>,

    /// Registers that hold range objects (for correct IterNew/IterNext dispatch).
    /// These are header-based ranges from New{type_id:517}.
    range_registers: std::collections::HashSet<u16>,

    /// Registers that hold flat range objects from NewRange/verum_range_new.
    /// Layout: {start, end, step, current} at offsets 0, 8, 16, 24 — NO object header.
    flat_range_registers: std::collections::HashSet<u16>,

    /// Registers that hold map header pointers (for Map method dispatch in CallM).
    map_registers: std::collections::HashSet<u16>,

    /// Map registers whose values are lists (propagated from insert to get).
    map_list_value_registers: std::collections::HashSet<u16>,

    /// Map registers whose values are strings/text (propagated from insert to get).
    map_string_value_registers: std::collections::HashSet<u16>,

    /// Source register for map copies (r_copy → r_original). Used to backpropagate
    /// map value types from Call argument registers to original variable registers.
    map_copy_source: HashMap<u16, u16>,

    /// Source register for RefMut (dst → src). Used to backpropagate type info
    /// (e.g., generic_type_args) from mutable reference back to original variable.
    refmut_source: HashMap<u16, u16>,

    /// Registers that hold set header pointers (for Set method dispatch in CallM).
    set_registers: std::collections::HashSet<u16>,

    /// Registers that hold deque pointers (for Deque method dispatch in CallM).
    deque_registers: std::collections::HashSet<u16>,

    /// Registers that hold BTreeMap pointers (for BTreeMap method dispatch in CallM).
    btreemap_registers: std::collections::HashSet<u16>,

    /// Registers that hold BTreeSet pointers (for BTreeSet method dispatch in CallM).
    btreeset_registers: std::collections::HashSet<u16>,

    /// Registers that hold BinaryHeap pointers (for BinaryHeap method dispatch in CallM).
    binaryheap_registers: std::collections::HashSet<u16>,

    /// Registers that hold AtomicInt/AtomicBool pointers (for atomic method intercepts).
    atomic_int_registers: std::collections::HashSet<u16>,

    /// Registers that hold generator handles (for gen.next()/gen.has_next() dispatch).
    gen_registers: std::collections::HashSet<u16>,

    /// Registers that hold slice pointers ({ptr: i64, len: i64} structs from Pack).
    /// Used by GetE to dereference the embedded pointer and Len to read offset 8.
    slice_registers: std::collections::HashSet<u16>,

    /// Registers that hold text iterators (for `for ch in text_string` dispatch).
    text_iter_registers: std::collections::HashSet<u16>,

    /// Registers that hold map iterators (for `for k in map` dispatch).
    map_iter_registers: std::collections::HashSet<u16>,

    /// Registers that hold custom iterators (user-defined types with has_next/next methods).
    /// For `for v in CustomType { ... }` where CustomType is not List/Range/Map/Text/Generator.
    /// (Migrated to reg_types — RegisterType::CustomIterator)
    /// Type name for custom iterator registers (e.g., "Counter" for `Counter.has_next`/`Counter.next`).
    custom_iter_type_names: HashMap<u16, String>,

    /// Registers holding Maybe<Text> variant objects (from strip_prefix/strip_suffix etc.).
    /// Used by AsVar to propagate string_register marking to extracted payload.
    /// (Migrated to reg_types — RegisterType::Maybe { inner_is_text: true })
    /// Registers holding Maybe<&T> variants from compiled modules (e.g., List.get()).
    /// The payload is a raw pointer that needs auto-deref in unwrap/match.
    /// (Migrated to reg_types — RegisterType::Maybe { inner_is_ref: true })
    /// Registers that hold "owned" text objects — allocated by Concat/ToString/CharToStr.
    /// These must be freed when overwritten or at function exit. NOT set for string literals
    /// (LoadK Constant::String) or function parameters, which are borrowed.
    /// (Migrated to reg_types — RegisterType::Text { owned: true })
    /// Registers holding FFI-allocated pointers (TransferFrom ownership).
    /// (Migrated to reg_types — owned_ffi flag)
    /// Registers consumed by TransferTo FFI calls (use-after-transfer detection).
    /// Any subsequent use of these registers is a potential error.
    /// (Migrated to reg_types — consumed_ffi flag)
    /// Registers that hold struct pointers (stack-spilled structs in alloca mode).
    /// Used by ListPush to heap-copy structs before storing in list backing array.
    /// (Migrated to reg_types — RegisterType::Struct)
    /// Size in bytes of each struct register (field_count * 8).
    struct_register_sizes: HashMap<u16, u32>,

    /// Registers currently holding f64 values (stored directly, no bitcast).
    /// (Migrated to alloca_register_types — FloatType check)
    /// Registers currently holding pointer values (stored directly, no ptrtoint).
    /// (Migrated to alloca_register_types — PointerType check)
    /// Registers that hold pointers to inline structs within arrays (no object header).
    /// Set by offset() when the element type is a struct (e.g., Slot<K,V> in Map).
    /// Used by Deref (skip load-through) and GetF (skip header offset).
    /// (Migrated to reg_types — RegisterType::InlineStruct)
    /// Element stride override for pointer registers (in bytes).
    /// Set when GetF loads a backing pointer whose elements are larger than 8 bytes.
    /// Used by offset() to compute correct byte offset (stride * index).
    /// Default (absent) = 8 bytes.
    element_stride_registers: HashMap<u16, u64>,

    /// #48 phase-2 staged generic-call witness (see set_pending_call_witness).
    pub pending_call_witness: Option<Vec<verum_vbc::types::TypeRef>>,
    /// Caller-scoped receiver of the immediately following instance call.
    pub pending_method_receiver: Option<(verum_vbc::types::TypeRef, Option<verum_vbc::types::TypeRef>)>,
    /// Adjacent `LoadT { dst, Concrete(type_id) }` static type witness `(vbc_pc, dst, type_id)`
    /// cleared on basic-block entry and consumed strictly at `vbc_pc + 1`.
    pub pending_static_type_receiver: Option<(usize, verum_vbc::instruction::Reg, verum_vbc::types::TypeId)>,

    /// Registers that hold Heap<T> allocations requiring deallocation on return.
    /// Drop protocol: these registers are freed via verum_dealloc before Ret/RetV.
    /// The return value register is excluded (ownership transfers to caller).
    heap_alloc_registers: std::collections::HashSet<u16>,


    /// Lazily-built dense per-module context slot table
    /// (CTX-AOT-INCOHERENCE-1 leg 2): VBC `ctx_type` operands are raw
    /// string-table ids (empirically 44934..651674 under the baked
    /// stdlib — NEVER < 256), while the TLS bridge slot table is
    /// `0..CONTEXT_SLOT_COUNT` (256, `core/sys/common.vr`). This map
    /// compacts the distinct context-type string-ids of the module into
    /// dense slots starting at CTX_DYNAMIC_SLOT_BASE, derived
    /// deterministically from the VBC module (sorted ascending by
    /// string-id), so every FunctionContext of the same module computes
    /// the SAME table with no shared mutable state.
    ctx_slot_map: Option<HashMap<u32, u32>>,
    /// T1210 — `ctx_type` (a string id) → the TYPE NAME of the value that
    /// `provide`s it, or `None` when the module provides it from more than
    /// one type and the answer would be a guess. Built once per
    /// FunctionContext from the whole module, because `provide` and the
    /// matching `get` live in DIFFERENT functions.
    ctx_provider_map: Option<HashMap<u32, Option<String>>>,

    /// Tracks which struct fields contain list values.
    /// Key: (obj_register, field_idx), Value: true if field holds a list.
    /// Populated by SetF when storing a list_register into a field.
    /// Used by GetF to propagate list_register tracking through field access.
    struct_list_fields: HashMap<(u16, u32), bool>,

    /// Tracks which struct fields contain string values.
    /// Same pattern as struct_list_fields but for string_registers.
    struct_string_fields: HashMap<(u16, u32), bool>,

    /// Tracks the object type name for registers that hold struct/object pointers.
    /// Used by GetF to look up the correct type's field metadata instead of
    /// blindly using the function name prefix (which is only correct for `self`).
    obj_register_types: HashMap<u16, String>,
    /// SCALAR static types recovered for registers (e.g. a GetF of an
    /// Int field). Kept SEPARATE from `obj_register_types`: consumers
    /// of the obj map assume heap objects (lower_ref pass-through,
    /// collection intercepts), while this map only informs method
    /// RESOLUTION (S2 receiver matching) so `self.ns.cmp(...)` binds
    /// `Int.cmp` directly instead of degrading to the runtime type
    /// switch (task #22 leg 1b-recovery).
    scalar_register_types: HashMap<u16, String>,

    /// Tracks the inner struct type name for registers holding Maybe<Heap<T>> variants.
    /// When GetF loads a field of type Maybe<Heap<Foo>>, we record the innermost struct
    /// type name ("Foo") so that AsVar/unwrap can propagate it to obj_register_type,
    /// enabling downstream GetF to look up field metadata correctly.
    maybe_inner_types: Map<u16, MaybePayloadType>,

    /// Registers holding Maybe/variant values (heap-allocated variant objects or null).
    /// Used by Ref/RefMut to pass through variant pointers instead of taking alloca addresses.
    variant_registers: std::collections::HashSet<u16>,

    /// T0241 — per-arm payload types of a `Result<T,E>` register (Ok = args[0],
    /// Err = args[1]), recorded when the register is classified as a `Result`
    /// value.  The `Result` twin of `maybe_inner_types`: the Tier-1 register
    /// model is side-table–typed (not NaN-boxed), so the value extracted from an
    /// Ok/Err arm by `GetVariantData` must be re-classified from these types or
    /// it comes out UNMARKED — a Text error message built by `ok_or_else(|| f"…")`
    /// then prints as its raw pointer under AOT while Tier-0 is correct.
    result_arm_types: HashMap<u16, Vec<verum_vbc::types::TypeRef>>,

    /// T0241 — the variant tag last tested by an `IsVar` against a given variant
    /// register.  `GetVariantData` carries no tag of its own, so the dominating
    /// `IsVar` (which does) is what tells the extraction whether it is reading
    /// the Ok (tag 0) or Err (tag 1) arm of a `Result`.
    /// The tag a dominating `IsVar` tested on a register, paired with a
    /// monotone SEQUENCE number.
    ///
    /// **T1206.** The sequence is not decoration. Several registers can
    /// share one extraction provenance across DIFFERENT match arms —
    /// each arm re-extracts the same `(source, field)` and `IsVar`s it
    /// with that arm's tag — so a sibling lookup finds several
    /// candidates and a `HashMap` hands back an arbitrary one. Measured:
    /// the classifier read tag 0 (`Simple`) inside the `Pair` arm, which
    /// was accidentally RIGHT for field 0 (both variants carry `Text`
    /// there) and wrong for field 1, so half a tuple classified. The
    /// most RECENTLY recorded tag is the arm being lowered, because a
    /// match lowers as a linear chain.
    variant_match_tags: HashMap<u16, (u32, u64)>,
    /// Monotone counter for the above.
    variant_match_seq: u64,
    /// CFG-proven edge-sensitive variant tags for `AsVar` / `GetVariantData`
    /// instructions (T5577), indexed by VBC instruction PC.
    proven_variant_tags: verum_common::Map<usize, super::vbc_lowering::instruction_flow::ProvenVariantTag>,
    /// **T1206.** Which `(source register, field index)` a register was
    /// extracted from by `GetVariantData`. Not a fact about the VALUE —
    /// a fact about WHERE IT CAME FROM, which is what lets a nested
    /// extraction find the tag `IsVar` recorded on a SIBLING extraction
    /// of the same thing. Cleared by `set_register` like every other
    /// per-register fact.
    variant_extraction: HashMap<u16, (u16, u32)>,

    /// Registers where Ref passed through the value instead of creating a pointer.
    /// In VBC semantics, `&x` for primitives (Int, Float, Bool) is just `x` (value copy).
    /// When Deref encounters a register in this set, it passes through instead of loading.
    /// (Migrated to reg_types — pass_through_ref flag)
    /// Lists whose elements are pass-through refs (e.g., List<Heap<T>>).
    /// When GetE reads from such a list, the result is marked as pass_through_ref
    /// so that Deref passes through instead of loading through the pointer.
    /// (Migrated to reg_types — pass_through_ref_list flag)
    /// Registers holding generic type parameters compiled as `ptr` (value-as-pointer).
    /// In compiled module functions, generic params (K, V, T) are represented as `ptr`
    /// where the pointer IS the value (via inttoptr), not a real memory address.
    /// Deref on these registers should do ptrtoint (extract value) instead of load
    /// (which would crash on fake addresses like 0x1 or 0x2).
    /// (Migrated to reg_types — RegisterType::GenericParam)
    /// Tracks the return type of closure registers (from NewClosure or fn-type parameters).
    /// Used by CallClosure to mark the dst register with the correct type (List, Text, etc.)
    /// so downstream operations dispatch correctly.
    closure_return_types: HashMap<u16, verum_vbc::types::TypeRef>,
    /// Exact environment producers in the current basic block. A
    /// callable signature alone never establishes this executable identity.
    pub(super) current_indexed_places: Set<Reg>,
    pub(super) emitted_callable_formations: verum_common::Map<usize, CallableProducer>,
    pub(super) callable_entries: super::callable_entries::SharedEntries<'a, 'ctx>,
    selected_callable_targets: verum_common::Map<u16, CallableProducer>,

    /// Capture kinds recorded per closure func-id at `NewClosure`, from the
    /// enclosing fn's live register marks. Drained by the lowerer into its
    /// cross-function map so the closure body prologue can re-mark the capture
    /// registers (T0241 facet-2).
    pending_closure_captures: Vec<(u32, Vec<CaptureKind>)>,

    /// Unified register type map (Phase 1: coexists with legacy HashSets).
    ///
    /// This is the new architecture that will replace all 40+ HashSet<u16> tracking
    /// fields. During Phase 1, both systems are maintained in parallel. Once all
    /// call sites are migrated, the legacy fields will be removed.
    reg_types: RegisterTypeMap,
    /// CLONE-AOT-ALIAS-1 — statically-known allocation byte sizes per
    /// register (see `set_obj_alloc_size`).
    obj_alloc_sizes: std::collections::HashMap<u16, u64>,

    /// **BYTE-ARRAY-STATIC-LEN-1 (T1192)** — the ELEMENT COUNT of a
    /// packed byte array whose allocation size was a compile-time
    /// constant.
    ///
    /// A packed `[Byte; N]` is allocated by `verum_cbgr_allocate(size)`
    /// — a RAW allocation with no object header and no length field —
    /// so `Len` has nothing in the object to read and answers with the
    /// array's own DATA. Measured: `buf.len()` on a `[Byte; 64]` gives
    /// 0 at Tier 1 and 64 at Tier 0, and with the buffer full of a path
    /// it gives the path's first eight bytes instead.
    ///
    /// DELIBERATELY NOT `obj_alloc_sizes`, which is set for other
    /// allocations too: that one counts BYTES for `Clone`, and reading
    /// it in `Len` would answer bytes where elements are meant. For a
    /// byte array the two coincide, which is exactly why sharing the

    /// Method dispatch table for declarative method routing.
    ///
    /// Maps (type_name, method_name) → DispatchTarget, replacing the Strategy
    /// 0/1/2/3/4 cascade in instruction.rs.
    dispatch_table: MethodDispatchTable,

    /// Tracks tuple element types for registers holding tuple values.
    /// When a function returns a tuple (e.g., `-> (List<Int>, Text)`), the Call handler
    /// stores element types here. Unpack then uses this to mark extracted element registers
    /// with the correct types (list_registers, text_registers, etc.).
    tuple_element_types: HashMap<u16, Vec<verum_vbc::types::TypeRef>>,

    /// Tracks generic type args for registers holding generic struct instances.
    /// When a function returns `Pair<List<Int>, Text>`, the Call handler stores
    /// [List<Int>, Text] here. GetF uses this to resolve `TypeRef::Generic(n)` fields.
    generic_type_args: HashMap<u16, Vec<verum_vbc::types::TypeRef>>,

    /// Element addresses from GetE on list registers. Maps register → pointer into
    /// the backing array. Used by Ref to create references that point directly into
    /// heap-allocated backing storage (surviving function returns), instead of
    /// creating dangling stack alloca pointers.
    gete_element_ptrs: std::collections::HashMap<u16, PointerValue<'ctx>>,
    // T1537: runtime provenance for a RefField value and its Mov aliases.
    // Separate storage keeps the existing value ABI while reference consumers
    // receive the original cell. Entry allocas make joins/backedges sound.
    field_reference_slots: verum_common::Map<u16, PointerValue<'ctx>>,
    // Shared elements keep their ordinary preloaded ABI. Only checked scalar
    // callback arguments can ask for the original, width-bearing address.
    pub(super) indexed_callback_slots: Map<u16, PointerValue<'ctx>>,
    // Candidate registers only. Per-use native evidence proves a load.
    pub(super) borrowed_payloads: Set<u16>,
    pub(super) local_borrow_grants: super::local_borrow_grants::LocalBorrowGrants<'ctx>,
    pub(super) disassembly: Option<&'a std::cell::OnceCell<super::disassembly::Table<'ctx>>>,
    pub(super) execution_counters: super::instruction_counter::ExecutionCounters<'ctx>,
    pub(super) forward_tangents: Option<super::forward_tangents::Frame<'ctx>>,
    pub(super) foreign_record_inputs: super::vbc_lowering::instruction_flow::foreign::RecordInputs,
    pub(super) foreign_record_bytes: u32,
    /// First failure from legacy infallible register writes. Lowering boundaries
    /// must reject the function before any incomplete provenance can be used.
    register_write_error: Option<LlvmLoweringError>,

    /// Per-instruction overrides for Len dispatch.
    /// When a register is reused for both List and Text at different instruction points,
    /// the global list_register mark may be wrong. This set records VBC instruction indices
    /// where Len's arr register is known to be a list (from flow-sensitive analysis).
    len_list_overrides: std::collections::HashSet<usize>,

    /// Current VBC instruction index being lowered (set by vbc_lowering before each instruction).
    current_vbc_instr_idx: usize,

    /// Base function ID offset for the current function's source module.
    /// Call func_ids in merged stdlib bytecode are relative to the source module.
    /// Add this offset to get the correct function ID in the merged module.
    func_id_base: u32,

    /// Collected diagnostics emitted during lowering.
    diagnostics: Vec<super::error::LoweringDiagnostic>,

    /// Pending loop optimization hints from a LoopHint instruction.
    /// Applied to the next backward Jmp (loop back-edge) as !llvm.loop metadata.
    pub pending_loop_hints: Option<verum_vbc::module::LoopHints>,

    /// Pending branch likelihood hint from a BranchHint instruction.
    /// Applied to the next JmpIf/JmpNot as llvm.expect.i1 wrapping.
    pub pending_branch_hint: Option<bool>,

    /// VBC escape analysis tier decisions for this function.
    /// Maps VBC instruction offset to decided RefTier.
    /// Populated from `EscapeAnalysisResult` before instruction lowering.
    /// When present, overrides the LLVM-side local/unknown heuristic.
    vbc_escape_tiers: HashMap<usize, RefTier>,

    /// AOT permission policy installed by the lowering driver.
    /// `Some` when the source is a script with `permissions = [...]`
    /// (or `--allow*` CLI flags); `None` for trusted-application
    /// AOT runs that bypass script-mode enforcement.
    ///
    /// `PermissionAssert` lowering reads this to decide whether to
    /// elide, panic unconditionally, or emit a per-target switch.
    /// Shared via `Arc` so every lowered function in the module sees
    /// the same policy without any cloning of the underlying tables.
    pub(super) signal_runtime: Option<&'a std::cell::OnceCell<FunctionValue<'ctx>>>,
    pub(super) readiness_runtime: Option<&'a std::cell::OnceCell<FunctionValue<'ctx>>>,
    /// The selected body can be a registry expansion of a bodyless declaration.
    pub(super) body_register_count: Option<u16>,
    pub(super) x25519_runtime: Option<&'a std::cell::OnceCell<FunctionValue<'ctx>>>,
    pub(super) float_math_runtime: Option<&'a std::cell::OnceCell<[FunctionValue<'ctx>; 2]>>,
    /// Exact atomic ownership helpers emitted by this module's lowering run.
    pub(super) retained_counters: Option<super::retained_counter::RetainedCounters<'a, 'ctx>>,
    pub(super) typed_copy_limits: verum_vbc::copy_plan::CopyLimits,
    permission_policy: Option<Arc<super::permissions::AotPermissionPolicy>>,

    /// Manifest-driven `[runtime].futures` gate (#262-AOT, task #281).
    /// When `false`, the `Instruction::Spawn` arm rejects at codegen
    /// time with a manifest-citing diagnostic — the Tier 1 (AOT)
    /// counterpart of the Tier 0 dispatch rejection at
    /// `verum_vbc/src/interpreter/dispatch_table/handlers/
    /// async_nursery.rs::handle_spawn`. Default `true`.
    futures_enabled: bool,

    /// Manifest-driven `[runtime].nurseries` gate (#262-AOT, task #281).
    /// When `false`, the `Instruction::NurseryInit` arm rejects at
    /// codegen time with a manifest-citing diagnostic. Default `true`.
    nurseries_enabled: bool,
}

/// Information about a reference stored in a register.
#[derive(Debug, Clone)]
pub struct ReferenceInfo {
    /// The source of the reference (e.g., local alloca, function parameter).
    pub source: ReferenceSource,
    /// Whether the reference has been proven to not escape.
    pub is_no_escape: bool,
    /// Whether the reference has been stored to heap.
    pub escapes_to_heap: bool,
    /// Whether the reference has been returned from the function.
    pub returned: bool,
}

/// Source of a reference value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReferenceSource {
    /// Reference to a local stack allocation.
    LocalAlloca,
    /// Reference from a function parameter.
    Parameter,
    /// Reference loaded from heap.
    HeapLoad,
    /// Reference from other source (conservative).
    Unknown,
}

/// Per-variant projection for [`ReferenceSource`].
///
/// `is_no_escape_default` carries the per-variant default for
/// `ReferenceInfo::is_no_escape` — `LocalAlloca` is the only
/// source that defaults to no-escape (matching `ReferenceInfo::
/// local`); `Parameter` / `HeapLoad` / `Unknown` are conservatively
/// treated as escaping. The constructors `local()` / `parameter()`
/// / `unknown()` (legacy) preserve their semantics; the meta lifts
/// the implicit per-source default into a structural field so
/// adding a new source forces an explicit policy decision.
#[derive(Debug, Clone, Copy)]
pub struct ReferenceSourceMeta {
    pub name: &'static str,
    pub is_no_escape_default: bool,
}

impl ReferenceSource {
    pub const ALL: &'static [Self] = &[
        Self::LocalAlloca,
        Self::Parameter,
        Self::HeapLoad,
        Self::Unknown,
    ];

    pub const fn meta(self) -> ReferenceSourceMeta {
        match self {
            Self::LocalAlloca => ReferenceSourceMeta {
                name: "local_alloca",
                is_no_escape_default: true,
            },
            Self::Parameter => ReferenceSourceMeta {
                name: "parameter",
                is_no_escape_default: false,
            },
            Self::HeapLoad => ReferenceSourceMeta {
                name: "heap_load",
                is_no_escape_default: false,
            },
            Self::Unknown => ReferenceSourceMeta {
                name: "unknown",
                is_no_escape_default: false,
            },
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Default for `ReferenceInfo::is_no_escape` when constructed
    /// from this source. `LocalAlloca` is the only no-escape
    /// default; conservative escape policy applies to the rest.
    #[inline]
    pub const fn is_no_escape_default(&self) -> bool {
        self.meta().is_no_escape_default
    }
}

impl ReferenceInfo {
    /// Create info for a local reference (can be optimized).
    pub fn local() -> Self {
        Self {
            source: ReferenceSource::LocalAlloca,
            is_no_escape: true,
            escapes_to_heap: false,
            returned: false,
        }
    }

    /// Create info for a parameter reference (may escape via caller).
    pub fn parameter() -> Self {
        Self {
            source: ReferenceSource::Parameter,
            is_no_escape: false,
            escapes_to_heap: false,
            returned: false,
        }
    }

    /// Create info for an unknown reference (conservative).
    pub fn unknown() -> Self {
        Self {
            source: ReferenceSource::Unknown,
            is_no_escape: false,
            escapes_to_heap: false,
            returned: false,
        }
    }

    /// Mark the reference as escaping to heap.
    pub fn mark_heap_escape(&mut self) {
        self.escapes_to_heap = true;
        self.is_no_escape = false;
    }

    /// Mark the reference as returned.
    pub fn mark_returned(&mut self) {
        self.returned = true;
        self.is_no_escape = false;
    }

    /// Check if this reference can use Tier 1 (zero overhead).
    pub fn can_use_tier1(&self) -> bool {
        self.is_no_escape && !self.escapes_to_heap && !self.returned
    }
}

/// Statistics for CBGR check elimination.
#[derive(Debug, Default, Clone)]
pub struct CbgrEliminationStats {
    /// Total reference operations encountered.
    pub total_ref_ops: usize,
    /// References proven safe (Tier 1).
    pub proven_safe: usize,
    /// References requiring runtime checks (Tier 0).
    pub runtime_checks: usize,
    /// Estimated time saved in nanoseconds.
    pub estimated_savings_ns: u64,
}

impl CbgrEliminationStats {
    /// Calculate the elimination rate.
    pub fn elimination_rate(&self) -> f64 {
        if self.total_ref_ops == 0 {
            0.0
        } else {
            self.proven_safe as f64 / self.total_ref_ops as f64
        }
    }

    /// Add statistics from a reference operation.
    pub fn record_ref_op(&mut self, is_proven_safe: bool) {
        self.total_ref_ops += 1;
        if is_proven_safe {
            self.proven_safe += 1;
            self.estimated_savings_ns += 15; // ~15ns per check eliminated
        } else {
            self.runtime_checks += 1;
        }
    }
}

impl<'a, 'ctx> FunctionContext<'a, 'ctx> {
    /// Create a new function context.
    pub fn new(
        context: &'ctx Context,
        module: &'a Module<'ctx>,
        function: FunctionValue<'ctx>,
        function_name: impl Into<Text>,
    ) -> Self {
        let builder = context.create_builder();
        let types = TypeLowering::new(context);
        let cbgr = CbgrLowering::new(context);

        Self {
            sticky_type_hints: Map::new(),
            target_machine: None,
            target_layout: None,
            function,
            module,
            vbc_module: None,
            vbc_function_id: None,
            func_name_index: None,
            type_name_index: None,
            func_id_map: None,
            array_returns: Shared::new(Default::default()),
            array_storage: Default::default(),
            builder,
            types,
            cbgr,
            registers: HashMap::new(),
            register_slots: HashMap::new(),
            blocks: HashMap::new(),
            current_tier: RefTier::Tier0,
            register_tiers: HashMap::new(),
            reference_registers: HashMap::new(),
            instruction_count: 0,
            native_calls: verum_common::List::new(),
            reference_sites: verum_common::List::new(),
            native_argument_count: 0,
            function_name: function_name.into(),
            cbgr_elimination_stats: CbgrEliminationStats::default(),
            exception_handlers: Vec::new(),
            emitting_unwind_cleanup: None,
            alloca_mode: false,
            alloca_registers: HashMap::new(),
            addressed_scalars: Map::new(),
            alloca_register_types: HashMap::new(),
            wide_int_registers: std::collections::HashSet::new(),
            scalar_input: None,
            integer_word_inputs: [None; 2],
            conditional_integer_inputs: [None; 2],
            integer_width_flags: Map::new(),
            string_registers: std::collections::HashSet::new(),
            text_registers: std::collections::HashSet::new(),
            bool_registers: std::collections::HashSet::new(),
            float_registers: std::collections::HashSet::new(),
            ref_param_registers: std::collections::HashSet::new(),

            variant_float_fields: std::collections::HashSet::new(),
            list_registers: std::collections::HashSet::new(),

            chan_registers: std::collections::HashSet::new(),
            range_registers: std::collections::HashSet::new(),
            flat_range_registers: std::collections::HashSet::new(),
            map_registers: std::collections::HashSet::new(),
            map_list_value_registers: std::collections::HashSet::new(),
            map_string_value_registers: std::collections::HashSet::new(),
            map_copy_source: HashMap::new(),
            refmut_source: HashMap::new(),
            set_registers: std::collections::HashSet::new(),
            deque_registers: std::collections::HashSet::new(),
            btreemap_registers: std::collections::HashSet::new(),
            btreeset_registers: std::collections::HashSet::new(),
            binaryheap_registers: std::collections::HashSet::new(),
            atomic_int_registers: std::collections::HashSet::new(),
            gen_registers: std::collections::HashSet::new(),
            slice_registers: std::collections::HashSet::new(),
            text_iter_registers: std::collections::HashSet::new(),
            map_iter_registers: std::collections::HashSet::new(),

            custom_iter_type_names: HashMap::new(),

            heap_alloc_registers: std::collections::HashSet::new(),

            struct_register_sizes: HashMap::new(),

            element_stride_registers: HashMap::new(),
            pending_call_witness: None,
            pending_method_receiver: None,
            pending_static_type_receiver: None,
            ctx_slot_map: None,
            ctx_provider_map: None,
            struct_list_fields: HashMap::new(),
            struct_string_fields: HashMap::new(),
            obj_register_types: HashMap::new(),
            scalar_register_types: HashMap::new(),
            maybe_inner_types: Map::new(),
            variant_registers: std::collections::HashSet::new(),
            result_arm_types: HashMap::new(),
            variant_match_tags: HashMap::new(),
            variant_match_seq: 0,
            proven_variant_tags: verum_common::Map::new(),
            variant_extraction: HashMap::new(),

            closure_return_types: HashMap::new(),
            callable_entries: None,
            emitted_callable_formations: Default::default(),
            current_indexed_places: Default::default(),
            selected_callable_targets: verum_common::Map::new(),
            pending_closure_captures: Vec::new(),
            reg_types: RegisterTypeMap::new(),
            obj_alloc_sizes: std::collections::HashMap::new(),
            dispatch_table: MethodDispatchTable::new(),
            tuple_element_types: HashMap::new(),
            generic_type_args: HashMap::new(),
            gete_element_ptrs: std::collections::HashMap::new(),
            field_reference_slots: verum_common::Map::new(),
            indexed_callback_slots: Map::new(),
            borrowed_payloads: Set::new(),
            local_borrow_grants: Default::default(),
            disassembly: None,
            execution_counters: Default::default(),
            forward_tangents: None,
            foreign_record_inputs: Default::default(),
            foreign_record_bytes: 0,
            register_write_error: None,
            len_list_overrides: std::collections::HashSet::new(),
            current_vbc_instr_idx: 0,
            func_id_base: 0,
            diagnostics: Vec::new(),
            pending_loop_hints: None,
            pending_branch_hint: None,
            vbc_escape_tiers: HashMap::new(),
            signal_runtime: None,
            readiness_runtime: None,
            body_register_count: None,
            x25519_runtime: None,
            float_math_runtime: None,
            retained_counters: Some(super::retained_counter::RetainedCounters::new(module)),
            typed_copy_limits: verum_vbc::copy_plan::DEFAULT_COPY_LIMITS,
            permission_policy: None,
            futures_enabled: true,
            nurseries_enabled: true,
        }
    }

    /// Create a new function context with VBC module for FFI support.
    ///
    /// The VBC module provides access to FFI symbol tables, struct layouts,
    /// and other metadata required for zero-cost FFI lowering.
    pub fn with_vbc_module(
        context: &'ctx Context,
        module: &'a Module<'ctx>,
        vbc_module: &'a VbcModule,
        function: FunctionValue<'ctx>,
        function_name: impl Into<Text>,
    ) -> Self {
        let builder = context.create_builder();
        let types = TypeLowering::new(context);
        let cbgr = CbgrLowering::new(context);

        Self {
            sticky_type_hints: Map::new(),
            target_machine: None,
            target_layout: None,
            function,
            module,
            vbc_module: Some(vbc_module),
            vbc_function_id: None,
            func_name_index: None,
            type_name_index: None,
            func_id_map: None,
            array_returns: Shared::new(Default::default()),
            array_storage: Default::default(),
            builder,
            types,
            cbgr,
            registers: HashMap::new(),
            register_slots: HashMap::new(),
            blocks: HashMap::new(),
            current_tier: RefTier::Tier0,
            register_tiers: HashMap::new(),
            reference_registers: HashMap::new(),
            instruction_count: 0,
            native_calls: verum_common::List::new(),
            reference_sites: verum_common::List::new(),
            native_argument_count: 0,
            function_name: function_name.into(),
            cbgr_elimination_stats: CbgrEliminationStats::default(),
            exception_handlers: Vec::new(),
            emitting_unwind_cleanup: None,
            alloca_mode: false,
            alloca_registers: HashMap::new(),
            addressed_scalars: Map::new(),
            alloca_register_types: HashMap::new(),
            wide_int_registers: std::collections::HashSet::new(),
            scalar_input: None,
            integer_word_inputs: [None; 2],
            conditional_integer_inputs: [None; 2],
            integer_width_flags: Map::new(),
            string_registers: std::collections::HashSet::new(),
            text_registers: std::collections::HashSet::new(),
            bool_registers: std::collections::HashSet::new(),
            float_registers: std::collections::HashSet::new(),
            ref_param_registers: std::collections::HashSet::new(),

            variant_float_fields: std::collections::HashSet::new(),
            list_registers: std::collections::HashSet::new(),

            chan_registers: std::collections::HashSet::new(),
            range_registers: std::collections::HashSet::new(),
            flat_range_registers: std::collections::HashSet::new(),
            map_registers: std::collections::HashSet::new(),
            map_list_value_registers: std::collections::HashSet::new(),
            map_string_value_registers: std::collections::HashSet::new(),
            map_copy_source: HashMap::new(),
            refmut_source: HashMap::new(),
            set_registers: std::collections::HashSet::new(),
            deque_registers: std::collections::HashSet::new(),
            btreemap_registers: std::collections::HashSet::new(),
            btreeset_registers: std::collections::HashSet::new(),
            binaryheap_registers: std::collections::HashSet::new(),
            atomic_int_registers: std::collections::HashSet::new(),
            gen_registers: std::collections::HashSet::new(),
            slice_registers: std::collections::HashSet::new(),
            text_iter_registers: std::collections::HashSet::new(),
            map_iter_registers: std::collections::HashSet::new(),

            custom_iter_type_names: HashMap::new(),

            heap_alloc_registers: std::collections::HashSet::new(),

            struct_register_sizes: HashMap::new(),

            element_stride_registers: HashMap::new(),
            pending_call_witness: None,
            pending_method_receiver: None,
            pending_static_type_receiver: None,
            ctx_slot_map: None,
            ctx_provider_map: None,
            struct_list_fields: HashMap::new(),
            struct_string_fields: HashMap::new(),
            obj_register_types: HashMap::new(),
            scalar_register_types: HashMap::new(),
            maybe_inner_types: Map::new(),
            variant_registers: std::collections::HashSet::new(),
            result_arm_types: HashMap::new(),
            variant_match_tags: HashMap::new(),
            variant_match_seq: 0,
            proven_variant_tags: verum_common::Map::new(),
            variant_extraction: HashMap::new(),

            closure_return_types: HashMap::new(),
            callable_entries: None,
            emitted_callable_formations: Default::default(),
            current_indexed_places: Default::default(),
            selected_callable_targets: verum_common::Map::new(),
            pending_closure_captures: Vec::new(),
            reg_types: RegisterTypeMap::new(),
            obj_alloc_sizes: std::collections::HashMap::new(),
            dispatch_table: MethodDispatchTable::new(),
            tuple_element_types: HashMap::new(),
            generic_type_args: HashMap::new(),
            gete_element_ptrs: std::collections::HashMap::new(),
            field_reference_slots: verum_common::Map::new(),
            indexed_callback_slots: Map::new(),
            borrowed_payloads: Set::new(),
            local_borrow_grants: Default::default(),
            disassembly: None,
            execution_counters: Default::default(),
            forward_tangents: None,
            foreign_record_inputs: Default::default(),
            foreign_record_bytes: 0,
            register_write_error: None,
            len_list_overrides: std::collections::HashSet::new(),
            current_vbc_instr_idx: 0,
            func_id_base: 0,
            diagnostics: Vec::new(),
            pending_loop_hints: None,
            pending_branch_hint: None,
            vbc_escape_tiers: HashMap::new(),
            signal_runtime: None,
            readiness_runtime: None,
            body_register_count: None,
            x25519_runtime: None,
            float_math_runtime: None,
            retained_counters: Some(super::retained_counter::RetainedCounters::new(module)),
            typed_copy_limits: verum_vbc::copy_plan::DEFAULT_COPY_LIMITS,
            permission_policy: None,
            futures_enabled: true,
            nurseries_enabled: true,
        }
    }

    /// Emit a structured warning diagnostic.
    pub fn emit_warning(&mut self, category: impl Into<Text>, message: impl Into<Text>) {
        self.diagnostics
            .push(super::error::LoweringDiagnostic::warning(
                category,
                message,
                self.function_name.clone(),
            ));
    }

    /// Emit a warning for an unimplemented sub-opcode.
    pub fn emit_unimplemented_sub_op(&mut self, category: impl Into<Text>, sub_op: u8) {
        self.diagnostics
            .push(super::error::LoweringDiagnostic::unimplemented_sub_op(
                category,
                sub_op,
                self.function_name.clone(),
            ));
    }

    /// Take all collected diagnostics, draining the internal list.
    pub fn take_diagnostics(&mut self) -> Vec<super::error::LoweringDiagnostic> {
        std::mem::take(&mut self.diagnostics)
    }

    /// Get the number of diagnostics emitted.
    pub fn diagnostic_count(&self) -> usize {
        self.diagnostics.len()
    }

    /// Get the VBC module if available.
    ///
    /// Returns None if the context was created without a VBC module.
    /// FFI operations that require module-level metadata will fail
    /// with an appropriate error if no VBC module is set.
    pub fn vbc_module(&self) -> Option<&'a VbcModule> {
        self.vbc_module
    }

    /// Select the declaration used by an ordinary native Call. A missing
    /// declaration retains its carried name for the existing FFI/missing path.
    pub(super) fn resolve_call_declaration(
        &self,
        func_id: u32,
    ) -> std::result::Result<&'a FunctionDescriptor, Option<&'a str>> {
        Self::resolve_call_in(self.vbc_module.ok_or(None)?, self.func_id_base, func_id)
    }

    /// Share ordinary direct-call selection between the physical layout
    /// proposal and the actual call. Only the sealed native edge is final.
    pub(super) fn resolve_call_in(
        module: &'a VbcModule,
        func_id_base: u32,
        func_id: u32,
    ) -> std::result::Result<&'a FunctionDescriptor, Option<&'a str>> {
        if func_id == UNRESOLVED_CALL_ID {
            return Err(None);
        }
        let selected = module.resolve_band_id(func_id)
            .and_then(|id| module.get_function(id))
            .or_else(|| func_id.checked_add(func_id_base)
                .and_then(|id| module.get_function(verum_vbc::module::FunctionId(id))))
            .or_else(|| module.get_function(verum_vbc::module::FunctionId(func_id)));
        if let Some(declaration) = selected {
            return Ok(declaration);
        }
        let carried_name = if verum_vbc::stub_ranges::is_xmod_name_reference(func_id)
            || verum_vbc::stub_ranges::is_stub_id(func_id)
        {
            module.external_function_names.iter()
                .find(|(id, _)| id.0 == func_id)
                .and_then(|(_, name)| module.get_string(*name))
        } else {
            None
        };
        carried_name.and_then(|name| module.resolve_carried_call(name))
            .and_then(|id| module.get_function(id)).ok_or(carried_name)
    }

    /// Get the function name index for O(1) lookups.
    pub fn func_name_index(&self) -> Option<&FuncNameIndex> {
        self.func_name_index.as_deref()
    }

    /// Set the function name index (shared across all functions in a module).
    pub fn set_func_name_index(&mut self, index: Arc<FuncNameIndex>) {
        self.func_name_index = Some(index);
    }

    /// Share the index built from this lowering input after module assembly.
    pub fn set_type_name_index(&mut self, index: Shared<TypeNameIndex>) {
        self.type_name_index = Some(index);
    }

    /// Exact name lookup with the same first-ID/first-name rule as the scan.
    pub fn find_type_by_name(&self, name: &str) -> Option<&'a verum_vbc::types::TypeDescriptor> {
        let module = self.vbc_module?;
        let index = if let Some(index) = &self.type_name_index {
            index.find(name)
        } else {
            // Standalone instruction contexts may have no phase index.
            TypeNameIndex::build(module).find(name)
        }?;
        module.types.get(index)
    }

    /// Set the func_id → LLVM function map for name-collision-safe resolution.
    pub fn set_func_id_map(&mut self, map: Arc<HashMap<u32, FunctionValue<'ctx>>>) {
        self.func_id_map = Some(map);
    }

    /// Resolve a VBC function ID to its LLVM function value.
    /// This is the authoritative lookup that handles name collisions correctly.
    pub fn resolve_func_id(&self, func_id: u32) -> Option<FunctionValue<'ctx>> {
        self.func_id_map
            .as_ref()
            .and_then(|m| m.get(&func_id).copied())
    }

    /// Declaration owning the current VBC register file.
    pub(super) fn vbc_body(&self) -> Option<&'a FunctionDescriptor> {
        self.vbc_module()?.get_function(self.vbc_function_id?)
    }

    /// Bind the actual body identity before lowering any of its calls.
    pub fn set_vbc_function_id(&mut self, id: verum_vbc::module::FunctionId) {
        self.vbc_function_id = Some(id);
    }

    /// An erased native function pointer carries no parameter convention.
    /// Refuse it when an owned-body target can occur in this module.
    pub(super) fn require_indirect_parameter_convention(&self, operation: &str, register: Reg) -> Result<()> {
        if self.vbc_module.is_some_and(|module|
            module.functions.iter().any(|function| function.owned_value_parameters)) {
            return Err(LlvmLoweringError::unsupported(format!(
                "native indirect call requires a producer-issued parameter convention: {} at VBC instruction {} ({operation}, r{})",
                self.function_name(), self.current_vbc_instr_idx(), register.0,
            )));
        }
        Ok(())
    }

    /// A selected producer proves the allocated carrier is non-null. Legacy
    /// indirect calls still need to check their incoming carrier at runtime.
    pub(super) fn check_closure_parameter_convention(&self, register: Reg, argument_count: usize) -> Result<bool> {
        if let Some(target) = self.selected_callable_target(register)
            && let Some(declaration) = self.vbc_module.and_then(|module| module.get_function(target))
        {
            if declaration.callable_parameter_count() != Some(argument_count) {
                return Err(LlvmLoweringError::unsupported(
                    "native callable argument count differs from its selected producer"));
            }
            // Reuse the actual direct-call check, including both body seals.
            self.resolve_declared_function(declaration)?;
            return Ok(true);
        }
        self.require_indirect_parameter_convention("CallClosure", register)?;
        Ok(false)
    }

    /// A join proves the carrier was formed on every path, but does not
    /// identify the runtime target. Check each body seal and its contract.
    pub(super) fn joined_callable_result(
        &self, targets: &[verum_vbc::FunctionId], argument_count: usize,
    ) -> Result<verum_vbc::TypeRef> {
        let module = self.vbc_module.or_internal("joined callable requires a VBC module")?;
        let mut signature = None;
        for target in targets {
            let selected = module.resolve_callable_producer(*target, 0, &[])
                .map_err(LlvmLoweringError::unsupported)?;
            self.resolve_declared_function(selected.function)?;
            if selected.function.callable_parameter_count() != Some(argument_count) {
                return Err(LlvmLoweringError::unsupported(
                    "native callable argument count differs from its selected producer"));
            }
            if let Some(contract) = &signature {
                module.validate_callable_contract(&selected.signature, contract)
                    .and_then(|_| module.validate_callable_contract(contract, &selected.signature))
                    .map_err(|reason| LlvmLoweringError::unsupported(format!(
                        "native callable producers at a join have incompatible signatures: {reason}")))?;
            } else {
                signature = Some(selected.signature);
            }
        }
        match signature {
            Some(verum_vbc::TypeRef::Function { return_type, .. }) => Ok(*return_type),
            _ => Err(LlvmLoweringError::unsupported("joined callable has no function contract")),
        }
    }

    pub(super) fn selected_callable_target(&self, register: Reg) -> Option<verum_vbc::module::FunctionId> {
        self.selected_callable_targets.get(&register.0).map(|producer| producer.target)
    }

    pub(super) fn callable_producer(&self, register: Reg) -> Option<CallableProducer> {
        self.selected_callable_targets.get(&register.0).cloned()
    }

    pub(super) fn record_callable_producer(&mut self, register: Reg, producer: CallableProducer) {
        self.selected_callable_targets.insert(register.0, producer);
    }

    pub(super) fn callable_signature(&self, register: Reg) -> Result<verum_vbc::TypeRef> {
        let producer = self.selected_callable_targets.get(&register.0)
            .ok_or_else(|| LlvmLoweringError::unsupported(format!(
                "native callable copy requires its exact environment producer: {} at VBC instruction {} (r{})",
                self.function_name(), self.current_vbc_instr_idx(), register.0)))?;
        self.producer_signature(producer)
    }

    pub(super) fn producer_signature(&self, producer: &CallableProducer) -> Result<verum_vbc::TypeRef> {
        let module = self.vbc_module.or_internal("native callable producer requires a VBC module")?;
        let captures = producer.owned_captures.as_ref().map_or(0, |types| types.len());
        let declared = module.resolve_callable_producer(producer.target, captures, &producer.lexical)
            .map_err(LlvmLoweringError::unsupported)?;
        if declared.function.invocation_type_params == 0 {
            self.resolve_declared_function(declared.function)?;
        }
        Ok(declared.signature)
    }

    pub(super) fn require_callable_copy(&self, register: Reg, expected: &verum_vbc::TypeRef) -> Result<()> {
        let signature = self.callable_signature(register)?;
        let module = self.vbc_module.or_internal("native callable contract requires a VBC module")?;
        module.validate_callable_binding(&signature, expected)
            .map_err(|reason| LlvmLoweringError::unsupported(format!(
                "native callable copy producer does not match the declared signature in {} at VBC instruction {} (r{}): {reason}",
                self.function_name(), self.current_vbc_instr_idx(), register.0)))?;
        Ok(())
    }

    pub(super) fn clear_callable_producers(&mut self) {
        self.selected_callable_targets.clear();
    }

    /// Only carrier-preserving moves and immediate register writes retain a
    /// producer. CloneTyped checks its plan before preserving a callable;
    /// other copies, calls and memory writes invalidate this local proof.
    pub(super) fn begin_callable_instruction(&mut self, instruction: &Instruction) {
        if !matches!(instruction,
            Instruction::Mov { .. } | Instruction::NewClosure { .. }
            | Instruction::Call { .. } | Instruction::CallM { .. } | Instruction::CallG { .. } | Instruction::SetCallWitness { .. }
            | Instruction::CloneTyped { .. } | Instruction::DropTyped { .. }
            | Instruction::Clone { .. } | Instruction::DropRef { .. }
            | Instruction::CallClosure { .. } | Instruction::CallClosureTyped { .. } | Instruction::LoadK { .. }
            | Instruction::LoadI { .. } | Instruction::LoadSmallI { .. }
            | Instruction::LoadF { .. } | Instruction::LoadTrue { .. }
            | Instruction::LoadFalse { .. } | Instruction::LoadUnit { .. }
            | Instruction::LoadT { .. })
        {
            self.clear_callable_producers();
        }
    }

    /// Resolve the declaration already selected by VBC identity.
    /// Physical symbols can differ from source names (entries, overloads and
    /// intrinsic wrappers); another same-named function is not a substitute.
    pub fn resolve_declared_function(
        &self,
        declaration: &FunctionDescriptor,
    ) -> Result<FunctionValue<'ctx>> {
        if let Some(module) = self.vbc_module {
            if let Some(caller) = self.vbc_function_id.and_then(|id| module.get_function(id)) {
                module.validate_parameter_call(caller, declaration)
                    .map_err(LlvmLoweringError::unsupported)?;
            } else if declaration.owned_value_parameters {
                return Err(LlvmLoweringError::unsupported(
                    "native owned parameter call requires its caller body identity"));
            }
        }
        self.resolve_func_id(declaration.id.0).ok_or_else(|| {
            let name = self.vbc_module
                .and_then(|module| module.get_string(declaration.name))
                .unwrap_or("<unknown>");
            LlvmLoweringError::MissingFunction(format!(
                "declaration '{name}' (VBC id {}) has no native target",
                declaration.id.0,
            ).into())
        })
    }

    /// A formation's private ownership adapter uses the issuer's exact
    /// declaration table and the same module-owned atomic counter bodies.
    pub(super) fn formation_context(&self, function: FunctionValue<'ctx>) -> Result<FunctionContext<'_, 'ctx>> {
        let mut ctx = FunctionContext::with_vbc_module(self.llvm_context(), self.get_module(),
            self.vbc_module.or_internal("callable formation requires VBC declarations")?,
            function, "callable ownership adapter");
        ctx.vbc_function_id = self.vbc_function_id;
        ctx.func_id_map = self.func_id_map.clone();
        ctx.callable_entries = self.callable_entries;
        ctx.retained_counters = self.retained_counters.as_ref().map(|counters| counters.borrowed());
        Ok(ctx)
    }

    /// Install the AOT permission policy for this function. Called by
    /// the lowering driver before instruction emission so the
    /// `PermissionAssert` arm can resolve the policy without
    /// threading it through every helper.
    pub fn set_permission_policy(
        &mut self,
        policy: Option<Arc<super::permissions::AotPermissionPolicy>>,
    ) {
        self.permission_policy = policy;
    }

    /// Borrow the AOT permission policy if one is installed. `None`
    /// is the trusted-application path — `PermissionAssert` is
    /// elided. `Some` returns the resolved policy from script
    /// frontmatter ∪ CLI flags.
    pub fn permission_policy(&self) -> Option<&super::permissions::AotPermissionPolicy> {
        self.permission_policy.as_deref()
    }

    /// Install `[runtime].futures` (#262-AOT, task #281). When false,
    /// `Instruction::Spawn` arm of the lowering rejects at codegen
    /// time. Threaded by the lowering driver before instruction
    /// emission. Default true (no gate).
    pub fn set_futures_enabled(&mut self, enabled: bool) {
        self.futures_enabled = enabled;
    }

    /// Read accessor — `Instruction::Spawn` lowering consults this.
    #[inline]
    pub fn futures_enabled(&self) -> bool {
        self.futures_enabled
    }

    /// Install `[runtime].nurseries` (#262-AOT, task #281). When false,
    /// `Instruction::NurseryInit` arm rejects at codegen time.
    /// Default true.
    pub fn set_nurseries_enabled(&mut self, enabled: bool) {
        self.nurseries_enabled = enabled;
    }

    /// Read accessor — `Instruction::NurseryInit` lowering consults this.
    #[inline]
    pub fn nurseries_enabled(&self) -> bool {
        self.nurseries_enabled
    }

    /// Get the LLVM function.
    pub fn function(&self) -> FunctionValue<'ctx> {
        self.function
    }

    /// Get the builder.
    pub fn builder(&self) -> &Builder<'ctx> {
        &self.builder
    }

    /// Get mutable builder.
    pub fn builder_mut(&mut self) -> &mut Builder<'ctx> {
        &mut self.builder
    }

    /// Get the type lowering helper.
    pub fn types(&self) -> &TypeLowering<'ctx> {
        &self.types
    }

    /// Get the unified register type map.
    /// FUNC-REGISTRY-QUALIFICATION-1 sticky hints: VBC-authored
    /// register→owner-type facts that MUST survive the flow-sensitive
    /// instruction walk (a `Mov` propagating an untyped src clobbered
    /// the pre-pass `CustomIterator` typing before the loop's CallM).
    /// Consulted as Priority-0 by the receiver-type computation; only
    /// registers VBC explicitly hinted live here (anti-over-fire).
    /// Remove a sticky hint (Mov with an unhinted source overwrites the
    /// destination register's value — a stale hint must not outlive it).
    pub fn clear_sticky_type_hint(&mut self, reg: u16) {
        self.sticky_type_hints.remove(&reg);
    }

    pub fn set_sticky_type_hint(&mut self, reg: u16, type_name: String) {
        self.sticky_type_hints.insert(reg, OwnerHint::Declaration(type_name.into()));
    }

    pub(super) fn set_value_type_hint(&mut self, reg: u16, name: String) {
        self.sticky_type_hints.insert(reg, OwnerHint::Value(name.into()));
    }

    pub fn sticky_type_hint(&self, reg: u16) -> Option<&str> {
        self.sticky_type_hints.get(&reg).map(|hint| match hint {
            OwnerHint::Declaration(name) | OwnerHint::Value(name) => name.as_str(),
        })
    }

    pub fn reg_types(&self) -> &RegisterTypeMap {
        &self.reg_types
    }

    /// Get mutable register type map.
    pub fn reg_types_mut(&mut self) -> &mut RegisterTypeMap {
        &mut self.reg_types
    }

    /// Get the method dispatch table.
    pub fn dispatch_table(&self) -> &MethodDispatchTable {
        &self.dispatch_table
    }

    /// Get the CBGR lowering helper.
    pub fn cbgr(&self) -> &CbgrLowering<'ctx> {
        &self.cbgr
    }

    /// Get mutable CBGR lowering helper.
    pub fn cbgr_mut(&mut self) -> &mut CbgrLowering<'ctx> {
        &mut self.cbgr
    }

    /// Get builder and mutable CBGR helper together.
    ///
    /// This method allows simultaneous access to both the builder (for generating
    /// instructions) and the CBGR helper (for reference operations) by splitting
    /// the borrow across the two fields.
    pub fn builder_and_cbgr(&mut self) -> (&Builder<'ctx>, &mut CbgrLowering<'ctx>) {
        (&self.builder, &mut self.cbgr)
    }

    /// Set the current CBGR tier.
    pub fn set_tier(&mut self, tier: RefTier) {
        self.current_tier = tier;
    }

    /// Get the current CBGR tier.
    pub fn current_tier(&self) -> RefTier {
        self.current_tier
    }

    /// Get the LLVM context.
    ///
    /// This is needed for FFI lowering and other operations that require
    /// creating new types or values.
    pub fn llvm_context(&self) -> &'ctx Context {
        self.types.context()
    }

    /// Get the LLVM module that contains this function.
    ///
    /// Returns the parent module of the function being lowered.
    /// This is needed for declaring external functions for FFI calls.
    pub fn get_module(&self) -> &'a Module<'ctx> {
        self.module
    }

    // ========================================================================
    // Per-Register Tier Tracking (CBGR Elimination)
    // ========================================================================

    /// Set the CBGR tier for a specific register.
    ///
    /// This is used for escape-analysis-based optimization where individual
    /// registers can have different tiers based on their escape behavior.
    pub fn set_register_tier(&mut self, reg: u16, tier: RefTier) {
        self.register_tiers.insert(reg, tier);
    }

    /// Get the CBGR tier for a specific register.
    ///
    /// Returns the per-register tier if set, otherwise falls back to the
    /// function's default tier.
    pub fn get_register_tier(&self, reg: u16) -> RefTier {
        self.register_tiers
            .get(&reg)
            .copied()
            .unwrap_or(self.current_tier)
    }

    /// Set VBC escape analysis tier decisions for this function.
    ///
    /// Maps VBC instruction offset to RefTier. Called before instruction lowering
    /// to provide escape analysis results from `VbcEscapeAnalyzer`.
    pub fn set_vbc_escape_tiers(&mut self, tiers: HashMap<usize, RefTier>) {
        self.vbc_escape_tiers = tiers;
    }

    /// Look up the escape-analysis-decided tier for a VBC instruction offset.
    ///
    /// Returns `Some(RefTier)` if the escape analysis produced a decision for
    /// this instruction, `None` otherwise.
    pub fn get_vbc_escape_tier(&self, offset: usize) -> Option<RefTier> {
        self.vbc_escape_tiers.get(&offset).copied()
    }

    /// Mark a register as holding a C runtime string pointer (verum_text_alloc layout).
    /// Mutually exclusive with text_register (compiled text.vr flat layout).
    pub fn mark_string_register(&mut self, reg: u16) {
        self.string_registers.insert(reg);
        self.text_registers.remove(&reg);
        self.reg_types.set(
            reg,
            RegisterType::Text {
                owned: false,
                compiled_layout: false,
            },
        );
    }

    /// Check if a register holds a C runtime string pointer.
    pub fn is_string_register(&self, reg: u16) -> bool {
        self.string_registers.contains(&reg)
    }

    /// Mark a register as holding a compiled text.vr Text* pointer (flat {ptr, len, cap}).
    /// Mutually exclusive with string_register (C runtime layout).
    pub fn mark_text_register(&mut self, reg: u16) {
        self.text_registers.insert(reg);
        self.string_registers.remove(&reg);
        self.reg_types.set(
            reg,
            RegisterType::Text {
                owned: false,
                compiled_layout: true,
            },
        );
    }

    /// Check if a register holds a compiled text.vr Text* pointer.
    pub fn is_text_register(&self, reg: u16) -> bool {
        self.text_registers.contains(&reg)
    }

    /// Mark a register as holding an "owned" text object (allocated by Concat/ToString/etc.).
    /// Owned text must be freed when the register is overwritten or at function exit.
    pub fn mark_owned_text_register(&mut self, reg: u16) {
        self.reg_types.mark_owned_text(reg);
    }

    /// Check if a register holds an owned text object that needs freeing.
    pub fn is_owned_text_register(&self, reg: u16) -> bool {
        self.reg_types.is_owned_text(reg)
    }

    /// Unmark a register as owned (e.g., when transferring ownership to a return value).
    pub fn unmark_owned_text_register(&mut self, reg: u16) {
        self.reg_types.unmark_owned_text(reg);
    }

    /// Mark a register as holding a Heap<T> allocation (needs dealloc on return).
    pub fn mark_heap_alloc_register(&mut self, reg: u16) {
        self.heap_alloc_registers.insert(reg);
    }

    /// Get all heap allocation registers (for drop cleanup at function exit).
    ///
    /// DETERMINISM: `heap_alloc_registers` is a HashSet (random per-instance
    /// seed). The returned registers drive the emission order of dealloc calls
    /// in the function epilogue; sort by register number so the cleanup IR is
    /// byte-identical across compilations (see owned_text_registers).
    pub fn heap_alloc_registers(&self) -> Vec<u16> {
        let mut regs: Vec<u16> = self.heap_alloc_registers.iter().copied().collect();
        regs.sort_unstable();
        regs
    }

    /// Get all owned text registers (for cleanup at function exit).
    pub fn owned_text_registers(&self) -> Vec<u16> {
        self.reg_types.owned_text_registers()
    }

    /// Mark a register as holding a Maybe<Text> variant object (from strip_prefix etc.).
    /// Used by AsVar to propagate string_register marking to extracted payload.
    pub fn mark_maybe_string_register(&mut self, reg: u16) {
        self.reg_types.mark_maybe_text_inner(reg);
    }

    /// Check if a register holds a Maybe<Text> variant object.
    pub fn is_maybe_string_register(&self, reg: u16) -> bool {
        self.reg_types.is_maybe_text(reg)
    }

    pub(super) fn set_maybe_inner_type(
        &mut self,
        reg: u16,
        name: Text,
        declared: Option<&TypeRef>,
    ) {
        let scalar = match declared {
            Some(TypeRef::Concrete(id))
                if id.builtin_value_storage() == Some(BuiltinValueStorage::Immediate) =>
            {
                Some(*id)
            }
            _ => None,
        };
        self.maybe_inner_types
            .insert(reg, MaybePayloadType { name, scalar });
    }

    pub(super) fn maybe_payload(&self, reg: u16) -> Option<&MaybePayloadType> {
        self.maybe_inner_types.get(&reg)
    }

    pub fn get_maybe_inner_type(&self, reg: u16) -> Option<&str> {
        self.maybe_payload(reg).map(|payload| payload.name.as_str())
    }

    pub(super) fn copy_maybe_payload(&mut self, src: u16, dst: u16) {
        if let Some(payload) = self.maybe_payload(src).cloned() {
            self.maybe_inner_types.insert(dst, payload);
        }
    }

    /// T0241 — record the per-arm payload types of a `Result<T,E>` register so a
    /// later `GetVariantData` can re-classify the extracted Ok/Err payload.
    pub fn set_result_arm_types(&mut self, reg: u16, args: Vec<verum_vbc::types::TypeRef>) {
        self.result_arm_types.insert(reg, args);
    }

    /// T0241 — per-arm payload types for a `Result` register, if known.
    pub fn get_result_arm_types(&self, reg: u16) -> Option<&Vec<verum_vbc::types::TypeRef>> {
        self.result_arm_types.get(&reg)
    }

    /// T0241 — record the variant tag an `IsVar` tested against `reg`, so a
    /// following `GetVariantData` on the same register (which carries no tag)
    /// selects the matching `Result` arm.
    pub fn set_variant_match_tag(&mut self, reg: u16, tag: u32) {
        self.variant_match_seq += 1;
        let seq = self.variant_match_seq;
        self.variant_match_tags.insert(reg, (tag, seq));
    }

    /// T0241 — the tag last tested against `reg` by `IsVar`, if any.
    pub fn get_variant_match_tag(&self, reg: u16) -> Option<u32> {
        self.variant_match_tags.get(&reg).map(|(tag, _)| *tag)
    }

    pub(in crate::llvm) fn set_proven_variant_tags(
        &mut self,
        tags: verum_common::Map<usize, super::vbc_lowering::instruction_flow::ProvenVariantTag>,
    ) {
        self.proven_variant_tags = tags;
    }

    pub(in crate::llvm) fn proven_variant_tag_at(
        &self,
        pc: usize,
    ) -> Option<super::vbc_lowering::instruction_flow::ProvenVariantTag> {
        self.proven_variant_tags.get(&pc).copied()
    }

    /// The match tag recorded for `reg`, or for any register that currently
    /// holds the **same LLVM value**.
    ///
    /// **T1206.** A nested `GetVariantData` reads the inner sum out of a
    /// register that was written by a SECOND, identical extraction, while the
    /// dominating `IsVar` tagged the FIRST one:
    ///
    /// ```text
    /// 26: GetVariantData { dst: Reg(5), variant: Reg(0), field: 0 }
    /// 27: IsVar          { value: Reg(5), tag: 1 }      <- tag lands on r5
    /// 29: GetVariantData { dst: Reg(4), variant: Reg(0), field: 0 }
    /// 30: GetVariantData { dst: Reg(5), variant: Reg(4), field: 0 }
    ///                                             ^ r4 has no tag
    /// ```
    ///
    /// Both registers hold the value produced by one `lower_get_variant_data`,
    /// so they are the SAME `BasicValueEnum` — LLVM SSA identity, not a
    /// heuristic about names or numbers. Asking the VALUE rather than the
    /// register number is what makes this exact; an alias SET would have to be
    /// maintained and invalidated, and a per-register alias fact outliving its
    /// value is the T1167 / T1194 class this deliberately avoids.
    ///
    /// SOUNDNESS OF "MOST RECENT". A `match` lowers to a chain of
    /// `IsVar`/`JmpNot`, and arm N's payload extraction sits between arm N's
    /// `IsVar` and arm N+1's. Walking linearly, the last tag recorded for a
    /// value is therefore the arm currently being lowered. That is a property
    /// of the emitted layout, not a proof about all possible layouts, which is
    /// why every caller treats a tag naming no payload-carrying variant as
    /// "decline" rather than "pick something".
    /// Record that `dst` was extracted from `(src, field)` by
    /// `GetVariantData`. Call AFTER the `set_register(dst, ..)` that
    /// stores the extracted value — `set_register` clears this map, so a
    /// record written first is a record immediately erased. (T1194.)
    pub fn set_variant_extraction(&mut self, dst: u16, src: u16, field: u32) {
        self.variant_extraction.insert(dst, (src, field));
    }

    /// The match tag that applies to `reg`, found three ways, cheapest first.
    ///
    /// **T1206.** A nested `GetVariantData` reads the inner sum out of a
    /// register written by a SECOND extraction, while the dominating
    /// `IsVar` tagged the FIRST:
    ///
    /// ```text
    /// 26: GetVariantData { dst: Reg(5), variant: Reg(0), field: 0 }
    /// 27: IsVar          { value: Reg(5), tag: 1 }      <- tag lands on r5
    /// 29: GetVariantData { dst: Reg(4), variant: Reg(0), field: 0 }
    /// 30: GetVariantData { dst: Reg(5), variant: Reg(4), field: 0 }
    ///                                             ^ r4 has no tag
    /// ```
    ///
    /// 1. the tag recorded directly on `reg`;
    /// 2. **PROVENANCE** — a register extracted from the same
    ///    `(source, field)` that does have one. r5 and r4 are both
    ///    `(r0, 0)`, so r4 finds r5's tag. Exact: two reads of one field
    ///    of one register are the same value by construction, whatever
    ///    the codegen chose to emit for each;
    /// 3. LLVM SSA identity, kept because it is free and sound.
    ///
    /// RULE 3 ALONE WAS TRIED AND MEASURED INSUFFICIENT. Instr 26 and 29
    /// are two separate `lower_get_variant_data` calls, so they emit two
    /// distinct instructions and two distinct `BasicValueEnum`s; LLVM may
    /// CSE them afterwards, but the codegen sees them as different values
    /// while lowering, which is the only time this runs. The trace said
    /// `tag=None` and that is what sent this to rule 2.
    ///
    /// SOUNDNESS OF "MOST RECENT". A `match` lowers to a chain of
    /// `IsVar`/`JmpNot`, and arm N's payload extraction sits between arm
    /// N's `IsVar` and arm N+1's. Walking linearly, the last tag recorded
    /// is the arm being lowered. That is a property of the emitted layout,
    /// not a proof about all layouts, which is why every caller treats a
    /// tag naming no variant as "decline" rather than "pick something".
    pub fn variant_match_tag_by_value(&self, reg: u16) -> Option<u32> {
        if let Some((tag, _)) = self.variant_match_tags.get(&reg).copied() {
            return Some(tag);
        }
        // Among provenance siblings, take the LATEST tag, not an arbitrary
        // one: several arms of one `match` re-extract the same
        // `(source, field)` and each tags its own copy, so `find_map` over a
        // `HashMap` returns whichever the hash order happens to yield.
        if let Some(origin) = self.variant_extraction.get(&reg).copied() {
            if let Some((tag, _)) = self
                .variant_extraction
                .iter()
                .filter(|(other, o)| **other != reg && **o == origin)
                .filter_map(|(other, _)| self.variant_match_tags.get(other).copied())
                .max_by_key(|(_, seq)| *seq)
            {
                return Some(tag);
            }
        }
        let val = self.registers.get(&reg)?;
        self.registers
            .iter()
            .filter(|(other, v)| *other != &reg && *v == val)
            .filter_map(|(other, _)| self.variant_match_tags.get(other).copied())
            .max_by_key(|(_, seq)| *seq)
            .map(|(tag, _)| tag)
    }

    /// Mark a register as holding a variant value (heap-allocated variant or null).
    /// Used by Ref/RefMut to pass through variant pointers instead of taking alloca addresses.
    pub fn mark_variant_register(&mut self, reg: u16) {
        self.variant_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::Variant { type_name: None });
    }

    /// Check if a register holds a variant value.
    pub fn is_variant_register(&self, reg: u16) -> bool {
        self.variant_registers.contains(&reg)
    }

    /// Mark a register as a pass-through reference (value, not pointer).
    /// Used when Ref on a primitive just copies the value instead of creating a pointer.
    pub fn mark_pass_through_ref(&mut self, reg: u16) {
        self.reg_types.mark_pass_through_ref(reg);
    }

    /// Check if a register is a pass-through reference.
    pub fn is_pass_through_ref(&self, reg: u16) -> bool {
        self.reg_types.is_pass_through_ref(reg)
    }

    /// Mark a list register as containing pass-through ref elements (e.g., List<Heap<T>>).
    pub fn mark_pass_through_ref_list(&mut self, reg: u16) {
        self.reg_types.mark_pass_through_ref_list(reg);
    }

    /// Check if a list register contains pass-through ref elements.
    pub fn is_pass_through_ref_list(&self, reg: u16) -> bool {
        self.reg_types.is_pass_through_ref_list(reg)
    }

    /// T1260 — the register holds a `Maybe`/variant whose payload is a
    /// REFERENCE, so the payload word is an ADDRESS. Set at the call that
    /// produced it; read by `GetVariantData`, which otherwise cannot tell
    /// a reference payload from a value one.
    pub fn mark_maybe_ref_payload(&mut self, reg: u16) {
        self.reg_types.mark_maybe_ref_payload(reg);
    }

    pub fn is_maybe_ref_payload(&self, reg: u16) -> bool {
        self.reg_types.is_maybe_ref_payload(reg)
    }

    pub(super) fn set_interior_reference(&mut self, reg: u16, representation: InteriorReference) {
        self.reg_types.set_interior_reference(reg, representation);
    }

    pub(super) fn interior_reference(&self, reg: u16) -> Option<InteriorReference> {
        self.reg_types.interior_reference(reg)
    }

    /// **CLONE-AOT-ALIAS-1** — record the STATIC byte size of the heap
    /// object a register was allocated with (`New` = header +
    /// fields×8; `MakeVariant*` = header + tag word + fields×8).
    /// AOT objects carry no live size in their header (the 24-byte
    /// header area is zero-initialised), so `Clone` can only produce a
    /// real copy when the allocation size is statically known.
    /// Overwritten whenever the register is re-assigned by another
    /// tracked allocation site; same per-VBC-register staleness
    /// discipline as every other `reg_types` mark.
    pub fn set_obj_alloc_size(&mut self, reg: u16, size: u64) {
        self.obj_alloc_sizes.insert(reg, size);
    }

    /// Read back a register's statically-known allocation size, if any.
    pub fn get_obj_alloc_size(&self, reg: u16) -> Option<u64> {
        self.obj_alloc_sizes.get(&reg).copied()
    }

    /// Clear a register's allocation-size mark (on re-assignment by a
    /// non-allocation producer).
    pub fn clear_obj_alloc_size(&mut self, reg: u16) {
        self.obj_alloc_sizes.remove(&reg);
    }

    /// Mark a register as holding a generic type parameter value-as-pointer.
    /// In compiled module functions, generic params (K, V, T) are `ptr` where the
    /// pointer IS the value (via inttoptr). Deref should ptrtoint, not load.
    pub fn mark_generic_ptr_register(&mut self, reg: u16) {
        self.reg_types.set(reg, RegisterType::GenericParam);
    }

    /// Check if a register holds a generic type parameter value-as-pointer.
    pub fn is_generic_ptr_register(&self, reg: u16) -> bool {
        self.reg_types.is_generic_param(reg)
    }

    /// Store the return type for a closure register (from NewClosure or fn-type parameter).
    pub fn set_closure_return_type(&mut self, reg: u16, ret_type: verum_vbc::types::TypeRef) {
        self.closure_return_types.insert(reg, ret_type);
    }

    /// Get the return type for a closure register, if tracked.
    pub fn get_closure_return_type(&self, reg: u16) -> Option<&verum_vbc::types::TypeRef> {
        self.closure_return_types.get(&reg)
    }

    /// Record capture kinds for a closure body (keyed by its function id),
    /// computed at `NewClosure` from the enclosing fn's live register marks.
    pub fn push_closure_captures(&mut self, closure_fid: u32, kinds: Vec<CaptureKind>) {
        self.pending_closure_captures.push((closure_fid, kinds));
    }

    /// Drain the closure-capture records accumulated while lowering this
    /// function, for the lowerer to fold into its cross-function map.
    pub fn take_closure_captures(&mut self) -> Vec<(u32, Vec<CaptureKind>)> {
        std::mem::take(&mut self.pending_closure_captures)
    }

    /// Store the element types for a tuple register (from function return or Pack).
    pub fn set_tuple_element_types(&mut self, reg: u16, types: Vec<verum_vbc::types::TypeRef>) {
        self.tuple_element_types.insert(reg, types);
    }

    /// Get the element types for a tuple register, if tracked.
    pub fn get_tuple_element_types(&self, reg: u16) -> Option<&Vec<verum_vbc::types::TypeRef>> {
        self.tuple_element_types.get(&reg)
    }

    /// Store generic type args for a register holding a generic struct instance.
    /// E.g., for `Pair<List<Int>, Text>`, stores [Instantiated{LIST,[INT]}, Concrete(TEXT)].
    pub fn set_generic_type_args(&mut self, reg: u16, args: Vec<verum_vbc::types::TypeRef>) {
        use verum_vbc::types::{TypeId, TypeRef};
        // Skip type args containing unresolved generic params or type-erased PTR.
        // Compiled stdlib functions use Generic(K/V) or Concrete(PTR) for all params,
        // which carry no useful type info and would shadow the legacy register tracking
        // (map_list_value, string_registers, etc.) that correctly identifies types.
        let is_useless = |a: &TypeRef| match a {
            TypeRef::Generic(_) => true,
            TypeRef::Concrete(tid) if *tid == TypeId::PTR => true,
            _ => false,
        };
        if args.iter().any(is_useless) {
            return;
        }
        self.generic_type_args.insert(reg, args);
    }

    /// Get the generic type args for a register, if tracked.
    pub fn get_generic_type_args(&self, reg: u16) -> Option<&Vec<verum_vbc::types::TypeRef>> {
        self.generic_type_args.get(&reg)
    }

    /// Allocate all possible field-reference aliases before lowering any body
    /// instruction. Lazy allocation would miss clears on an earlier loop edge.
    pub fn prepare_field_reference_slots(
        &mut self,
        registers: impl IntoIterator<Item = u16>,
    ) -> Result<()> {
        for reg in registers {
            let slot = self
                .builder
                .build_alloca(self.types.i64_type(), &format!("r{reg}_field_addr"))
                .or_llvm_err()?;
            self.builder
                .build_store(slot, self.types.i64_type().const_zero())
                .or_llvm_err()?;
            self.field_reference_slots.insert(reg, slot);
            self.record_reference_site_at(
                super::native_call::ReferenceSiteKind::FieldAddressSlot(reg),
                verum_llvm::values::BasicValue::as_instruction_value(&slot),
            );
        }
        Ok(())
    }

    pub(super) fn tracks_field_reference(&self, reg: u16) -> bool {
        self.field_reference_slots.contains_key(&reg)
    }

    pub fn field_reference_address(&self, reg: u16) -> Result<Option<IntValue<'ctx>>> {
        self.field_reference_slots
            .get(&reg)
            .map(|slot| {
                self.builder
                    .build_load(self.types.i64_type(), *slot, "field_addr")
                    .or_llvm_err()
                    .map(|v| v.into_int_value())
            })
            .transpose()
    }

    pub fn set_field_reference_address(&self, reg: u16, address: IntValue<'ctx>) -> Result<()> {
        if let Some(slot) = self.field_reference_slots.get(&reg) {
            self.builder.build_store(*slot, address).or_llvm_err()?;
        }
        Ok(())
    }

    /// Save the element pointer from GetE (pointer into list backing array).
    /// Used by Ref to create heap-stable references instead of dangling stack allocas.
    pub fn set_gete_element_ptr(&mut self, reg: u16, ptr: PointerValue<'ctx>) {
        self.gete_element_ptrs.insert(reg, ptr);
    }

    /// Get the element pointer from GetE, if this register was set by a list GetE.
    pub fn get_gete_element_ptr(&self, reg: u16) -> Option<PointerValue<'ctx>> {
        self.gete_element_ptrs.get(&reg).copied()
    }

    /// Mark a register as holding a Maybe<&T> variant from compiled module (payload is a pointer).
    pub fn mark_ref_payload_register(&mut self, reg: u16) {
        self.reg_types.mark_maybe_ref_inner(reg);
    }

    /// Check if a register holds a Maybe<&T> variant with pointer payload.
    pub fn is_ref_payload_register(&self, reg: u16) -> bool {
        self.reg_types.is_maybe_ref(reg)
    }

    /// Mark a register as holding a boolean value.
    pub fn mark_bool_register(&mut self, reg: u16) {
        self.bool_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Bool);
    }

    /// Check if a register holds a boolean value.
    pub fn is_bool_register(&self, reg: u16) -> bool {
        self.bool_registers.contains(&reg)
    }

    /// Mark a register as holding a float value.
    pub fn mark_float_register(&mut self, reg: u16) {
        self.float_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Float);
    }

    /// Set pre-scanned float registers (survives set_register clearing).
    pub fn set_prescan_float_registers(&mut self, regs: std::collections::HashSet<u16>) {
        self.reg_types.set_prescan_float(regs);
    }

    /// Set the pre-scanned 128-bit-integer registers (T0272 wide-slot model).
    /// See the `wide_int_registers` field docs for the invariant.
    pub fn set_wide_int_registers(&mut self, regs: std::collections::HashSet<u16>) {
        self.wide_int_registers = regs;
    }

    pub(super) fn initialize_integer_width_flags(&mut self, registers: &[Reg]) -> Result<()> {
        let ty = self.llvm_context().bool_type();
        for &reg in registers {
            let slot = self.builder.build_alloca(ty, &format!("r{}_is_wide", reg.0)).or_llvm_err()?;
            self.builder.build_store(slot, ty.const_zero()).or_llvm_err()?;
            self.integer_width_flags.insert(reg, slot);
        }
        Ok(())
    }

    pub(super) fn tracks_integer_width(&self, reg: Reg) -> bool {
        self.integer_width_flags.contains_key(&reg)
    }

    pub(super) fn read_integer_width(&self, reg: Reg) -> Result<IntValue<'ctx>> {
        let ty = self.llvm_context().bool_type();
        let Some(slot) = self.integer_width_flags.get(&reg) else { return Ok(ty.const_zero()) };
        Ok(self.builder.build_load(ty, *slot, "is_wide").or_llvm_err()?.into_int_value())
    }

    pub(super) fn write_integer_width(&self, reg: Reg, wide: IntValue<'ctx>) -> Result<()> {
        if let Some(slot) = self.integer_width_flags.get(&reg) {
            self.builder.build_store(*slot, wide).or_llvm_err()?;
        }
        Ok(())
    }

    /// True iff this register's alloca slot is the 128-bit wide slot (T0272).
    pub fn is_wide_int_register(&self, reg: u16) -> bool {
        self.wide_int_registers.contains(&reg)
    }

    /// Check if a register was identified as float by VBC prescan (BinaryF/UnaryF operand).
    pub fn is_prescan_float_register(&self, reg: u16) -> bool {
        self.reg_types.is_prescan_float(reg)
    }

    /// Set all prescan text registers from a batch.
    pub fn set_prescan_text_registers(&mut self, regs: std::collections::HashSet<u16>) {
        self.reg_types.set_prescan_text(regs);
    }

    /// Mark a register as holding a Text value based on type pre-pass analysis.
    /// Unlike text_registers, these survive set_register() clearing.
    pub fn mark_prescan_text_register(&mut self, reg: u16) {
        self.reg_types.mark_prescan_text(reg);
    }

    /// Check if a register was identified as Text by the type pre-pass.
    pub fn is_prescan_text_register(&self, reg: u16) -> bool {
        self.reg_types.is_prescan_text(reg)
    }

    /// Check if a register holds a float value.
    pub fn is_float_register(&self, reg: u16) -> bool {
        self.float_registers.contains(&reg)
    }

    /// Mark a parameter register as a scalar `&T` reference (task #41).
    pub fn mark_ref_param_register(&mut self, reg: u16) {
        self.ref_param_registers.insert(reg);
    }

    /// True if `reg` holds a scalar `&T` reference parameter (task #41).
    pub fn is_ref_param_register(&self, reg: u16) -> bool {
        self.ref_param_registers.contains(&reg)
    }

    /// Mark a variant register field as containing a float value.
    pub fn mark_variant_float_field(&mut self, variant_reg: u16, field_idx: u32) {
        self.variant_float_fields.insert((variant_reg, field_idx));
    }

    /// Check if a variant register field contains a float value.
    pub fn is_variant_float_field(&self, variant_reg: u16, field_idx: u32) -> bool {
        self.variant_float_fields
            .contains(&(variant_reg, field_idx))
    }

    /// Copy variant float field tracking from one register to another.
    pub fn copy_variant_float_fields(&mut self, from: u16, to: u16) {
        let fields: Vec<u32> = self
            .variant_float_fields
            .iter()
            .filter(|(r, _)| *r == from)
            .map(|(_, f)| *f)
            .collect();
        for f in fields {
            self.variant_float_fields.insert((to, f));
        }
    }

    /// Mark a register as holding a list header pointer.
    pub fn mark_list_register(&mut self, reg: u16) {
        self.list_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::List { element: None });
    }

    /// Check if a register holds a list header pointer.
    pub fn is_list_register(&self, reg: u16) -> bool {
        self.list_registers.contains(&reg)
    }

    /// Mark a VBC instruction index where Len's arr register is known to be a list.
    /// Used for flow-sensitive dispatch when registers are reused for different types.
    pub fn mark_len_list_override(&mut self, instr_idx: usize) {
        self.len_list_overrides.insert(instr_idx);
    }

    /// Check if a VBC instruction index has a flow-sensitive list override for Len.
    pub fn is_len_list_override(&self, instr_idx: usize) -> bool {
        self.len_list_overrides.contains(&instr_idx)
    }

    /// Set the current VBC instruction index being lowered.
    pub fn set_current_vbc_instr_idx(&mut self, idx: usize) {
        self.current_vbc_instr_idx = idx;
    }

    /// Get the current VBC instruction index being lowered.
    pub fn current_vbc_instr_idx(&self) -> usize {
        self.current_vbc_instr_idx
    }

    /// Set the function ID base offset for resolving Call targets in merged stdlib modules.
    pub fn set_func_id_base(&mut self, base: u32) {
        self.func_id_base = base;
    }

    /// Get the function ID base offset.
    pub fn func_id_base(&self) -> u32 {
        self.func_id_base
    }

    /// Mark a list register as containing string elements (List<Text>).
    pub fn mark_string_list_register(&mut self, reg: u16) {
        self.reg_types.mark_list_text_elements(reg);
    }

    /// Check if a list register contains string elements.
    pub fn is_string_list_register(&self, reg: u16) -> bool {
        self.reg_types.is_string_list(reg)
    }

    /// Mark a register as holding a channel pointer.
    pub fn mark_chan_register(&mut self, reg: u16) {
        self.chan_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::Channel { element: None });
    }

    /// Check if a register holds a channel pointer.
    pub fn is_chan_register(&self, reg: u16) -> bool {
        self.chan_registers.contains(&reg)
    }

    /// Mark a register as holding a generator handle.
    pub fn mark_gen_register(&mut self, reg: u16) {
        self.gen_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Generator);
    }

    /// Check if a register holds a generator handle.
    pub fn is_gen_register(&self, reg: u16) -> bool {
        self.gen_registers.contains(&reg)
    }

    /// Mark a register as holding a range object (type_id 517).
    pub fn mark_range_register(&mut self, reg: u16) {
        self.range_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Range { flat: false });
    }

    /// Check if a register holds a range object.
    pub fn is_range_register(&self, reg: u16) -> bool {
        self.range_registers.contains(&reg)
    }

    /// Mark a register as holding a flat range (from NewRange/verum_range_new).
    pub fn mark_flat_range_register(&mut self, reg: u16) {
        self.flat_range_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Range { flat: true });
    }

    /// Check if a register holds a flat range.
    pub fn is_flat_range_register(&self, reg: u16) -> bool {
        self.flat_range_registers.contains(&reg)
    }

    /// Mark a register as holding a map header pointer.
    pub fn mark_map_register(&mut self, reg: u16) {
        self.map_registers.insert(reg);
        self.reg_types.set(
            reg,
            RegisterType::Map {
                key: None,
                value: None,
            },
        );
    }

    /// Check if a register holds a map header pointer.
    pub fn is_map_register(&self, reg: u16) -> bool {
        self.map_registers.contains(&reg)
    }

    /// Mark a map register as having list values (from insert with list_register).
    pub fn mark_map_list_value(&mut self, reg: u16) {
        self.map_list_value_registers.insert(reg);
        self.reg_types.mark_map_list_values(reg);
    }

    /// Check if a map register has list values.
    pub fn is_map_list_value(&self, reg: u16) -> bool {
        self.map_list_value_registers.contains(&reg)
    }

    /// Check if a map register (or any register in its Mov chain) has list values.
    pub fn is_map_list_value_chain(&self, reg: u16) -> bool {
        self.map_list_value_registers.contains(&reg)
            || self
                .map_copy_chain(reg)
                .iter()
                .any(|src| self.map_list_value_registers.contains(src))
    }

    /// Mark a map register as having string/text values.
    pub fn mark_map_string_value(&mut self, reg: u16) {
        self.map_string_value_registers.insert(reg);
        self.reg_types.mark_map_text_values(reg);
    }

    /// Check if a map register has string/text values.
    pub fn is_map_string_value(&self, reg: u16) -> bool {
        self.map_string_value_registers.contains(&reg)
    }

    /// Check if a map register (or any register in its Mov chain) has string values.
    pub fn is_map_string_value_chain(&self, reg: u16) -> bool {
        self.map_string_value_registers.contains(&reg)
            || self
                .map_copy_chain(reg)
                .iter()
                .any(|src| self.map_string_value_registers.contains(src))
    }

    /// Record that `dst` is a Mov copy of `src` for map registers.
    pub fn set_map_copy_source(&mut self, dst: u16, src: u16) {
        self.map_copy_source.insert(dst, src);
    }

    /// Record that `dst` is a RefMut of `src`.
    pub fn set_refmut_source(&mut self, dst: u16, src: u16) {
        self.refmut_source.insert(dst, src);
    }

    /// The registers reachable from `from` through `refmut_source`, nearest
    /// first, **excluding `from` itself** and guaranteed finite.
    ///
    /// **T1194 CHAIN-CYCLE-1.** THIRTEEN hand-written `while let Some(src) =
    /// …` walks over this map and `map_copy_source` had no visited set —
    /// nine in `instruction.rs` and four here. (T1194's row said eleven; it
    /// counted `map_copy_source`'s two MARK walks and missed its two QUERY
    /// walks, `is_map_list_value_chain` and `is_map_string_value_chain`,
    /// which loop over the same edges to answer rather than to write.) Every
    /// one of them is a `loop { }` if the edge map ever contains a cycle, and
    /// a compiler that hangs gives no diagnostic to read — the worst failure
    /// shape in the file.
    ///
    /// A CYCLE IS REACHABLE ON PAPER, and the argument is not hypothetical
    /// about the mechanism, only about whether the codegen happens to emit
    /// it. `set_register` clears roughly ninety per-register facts and does
    /// NOT clear these two maps, because they are the EDGES rather than facts
    /// about a value. So the edges accumulate for the whole function while
    /// VBC freely reuses register numbers — the exact premise T1167 and T1194
    /// are both about. Two `RefMut`s that happen to reuse a number in the
    /// other's direction close a loop.
    ///
    /// WHETHER IT HAPPENS IS A MEASUREMENT, NOT AN ARGUMENT, and the
    /// measurement was taken: `VERUM_TRACE_REGCHAIN=1` prints the chain and
    /// the repeated register whenever the guard fires, and across the whole
    /// `docs/by-example` corpus — 21 programs compiled, 980k lines of build
    /// output — it fired **ZERO times**.
    ///
    /// So this is INSURANCE, and says so rather than claiming to have fixed a
    /// hang. What it buys is that the thirteen walks it replaced can no longer
    /// become one if the edge maps ever do close a loop, and that the day one
    /// does, the flag names the registers instead of the compiler simply
    /// stopping. Keep the flag: the measurement is only true of today's
    /// codegen, and the thing it measures is unbounded by construction.
    pub fn refmut_chain(&self, from: u16) -> Vec<u16> {
        Self::walk_register_chain(&self.refmut_source, from, "refmut_source")
    }

    /// The registers reachable from `from` through `map_copy_source`, nearest
    /// first, excluding `from`. See [`Self::refmut_chain`] for why the guard
    /// exists and how to observe it firing.
    pub fn map_copy_chain(&self, from: u16) -> Vec<u16> {
        Self::walk_register_chain(&self.map_copy_source, from, "map_copy_source")
    }

    /// Shared walker for the two register-edge maps.
    ///
    /// The visited set holds every register the walk has ENTERED, `from`
    /// included, so a self-edge (`r -> r`) terminates as well as a longer
    /// loop. A hop LIMIT was the other candidate and is worse: it turns an
    /// unbounded hang into a silently truncated answer whose cutoff is a
    /// number nobody can justify, whereas the visited set is exact — it
    /// stops exactly when the walk would repeat work and never before.
    fn walk_register_chain(edges: &HashMap<u16, u16>, from: u16, what: &str) -> Vec<u16> {
        let mut chain = Vec::new();
        let mut seen = std::collections::HashSet::new();
        seen.insert(from);
        let mut current = from;
        while let Some(src) = edges.get(&current).copied() {
            if !seen.insert(src) {
                if std::env::var_os("VERUM_TRACE_REGCHAIN").is_some() {
                    eprintln!(
                        "[regchain] CYCLE in {what}: r{from} -> {chain:?} -> r{src} \
                         (already visited); walk stopped"
                    );
                }
                break;
            }
            chain.push(src);
            current = src;
        }
        chain
    }

    /// Get the original source register for a RefMut destination.
    pub fn get_refmut_source(&self, dst: u16) -> Option<u16> {
        self.refmut_source.get(&dst).copied()
    }

    /// Mark map_list_value on a register AND all its copy sources up the chain.
    pub fn mark_map_list_value_chain(&mut self, reg: u16) {
        self.map_list_value_registers.insert(reg);
        self.reg_types.mark_map_list_values(reg);
        for src in self.map_copy_chain(reg) {
            self.map_list_value_registers.insert(src);
            self.reg_types.mark_map_list_values(src);
        }
    }

    /// Mark map_string_value on a register AND all its copy sources up the chain.
    pub fn mark_map_string_value_chain(&mut self, reg: u16) {
        self.map_string_value_registers.insert(reg);
        self.reg_types.mark_map_text_values(reg);
        for src in self.map_copy_chain(reg) {
            self.map_string_value_registers.insert(src);
            self.reg_types.mark_map_text_values(src);
        }
    }

    /// Mark a register as holding a set header pointer.
    pub fn mark_set_register(&mut self, reg: u16) {
        self.set_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Set { element: None });
    }

    /// Check if a register holds a set header pointer.
    pub fn is_set_register(&self, reg: u16) -> bool {
        self.set_registers.contains(&reg)
    }

    /// Mark a register as holding a deque pointer.
    pub fn mark_deque_register(&mut self, reg: u16) {
        self.deque_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::Deque { element: None });
    }

    /// Check if a register holds a deque pointer.
    pub fn is_deque_register(&self, reg: u16) -> bool {
        self.deque_registers.contains(&reg)
    }

    /// Mark a register as holding a BTreeMap pointer.
    pub fn mark_btreemap_register(&mut self, reg: u16) {
        self.btreemap_registers.insert(reg);
        self.reg_types.set(
            reg,
            RegisterType::BTreeMap {
                key: None,
                value: None,
            },
        );
    }

    /// Check if a register holds a BTreeMap pointer.
    pub fn is_btreemap_register(&self, reg: u16) -> bool {
        self.btreemap_registers.contains(&reg)
    }

    /// Mark a register as holding a BTreeSet pointer.
    pub fn mark_btreeset_register(&mut self, reg: u16) {
        self.btreeset_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::BTreeSet { element: None });
    }

    /// Check if a register holds a BTreeSet pointer.
    pub fn is_btreeset_register(&self, reg: u16) -> bool {
        self.btreeset_registers.contains(&reg)
    }

    /// Mark a register as holding a BinaryHeap pointer.
    pub fn mark_binaryheap_register(&mut self, reg: u16) {
        self.binaryheap_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::BinaryHeap { element: None });
    }

    /// Check if a register holds a BinaryHeap pointer.
    pub fn is_binaryheap_register(&self, reg: u16) -> bool {
        self.binaryheap_registers.contains(&reg)
    }

    /// Mark a register as holding an AtomicInt/AtomicBool pointer.
    pub fn mark_atomic_int_register(&mut self, reg: u16) {
        self.atomic_int_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::Atomic);
    }

    /// Check if a register holds an AtomicInt/AtomicBool pointer.
    pub fn is_atomic_int_register(&self, reg: u16) -> bool {
        self.atomic_int_registers.contains(&reg)
    }

    /// Mark a register as holding a slice pointer ({ptr, len} from Pack).
    pub fn mark_slice_register(&mut self, reg: u16) {
        self.slice_registers.insert(reg);
        self.reg_types
            .set(reg, RegisterType::Slice { element: None });
    }

    /// Check if a register holds a slice pointer.
    pub fn is_slice_register(&self, reg: u16) -> bool {
        self.slice_registers.contains(&reg)
    }

    /// Mark a register as holding a text iterator.
    pub fn mark_text_iter_register(&mut self, reg: u16) {
        self.text_iter_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::TextIterator);
    }

    /// Check if a register holds a text iterator.
    pub fn is_text_iter_register(&self, reg: u16) -> bool {
        self.text_iter_registers.contains(&reg)
    }

    /// Mark a register as holding a map iterator.
    pub fn mark_map_iter_register(&mut self, reg: u16) {
        self.map_iter_registers.insert(reg);
        self.reg_types.set(reg, RegisterType::MapIterator);
    }

    /// Check if a register holds a map iterator.
    pub fn is_map_iter_register(&self, reg: u16) -> bool {
        self.map_iter_registers.contains(&reg)
    }

    /// Mark a register as holding a custom iterator (user-defined type with has_next/next).
    pub fn mark_custom_iter_register(&mut self, reg: u16, type_name: String) {
        self.reg_types.set(
            reg,
            RegisterType::CustomIterator {
                type_name: type_name.clone(),
            },
        );
        self.custom_iter_type_names.insert(reg, type_name);
    }

    /// Check if a register holds a custom iterator.
    pub fn is_custom_iter_register(&self, reg: u16) -> bool {
        self.reg_types.is_custom_iterator(reg)
    }

    /// Get the type name for a custom iterator register.
    pub fn get_custom_iter_type(&self, reg: u16) -> Option<&str> {
        self.custom_iter_type_names.get(&reg).map(|s| s.as_str())
    }

    /// Mark a register as holding a struct pointer (stack-spilled).
    pub fn mark_struct_register(&mut self, reg: u16, field_count: u32) {
        self.struct_register_sizes.insert(reg, field_count);
        self.reg_types.set(
            reg,
            RegisterType::Struct {
                type_name: "unknown".to_string(),
                size: field_count,
            },
        );
    }

    /// Check if a register holds a struct pointer.
    pub fn is_struct_register(&self, reg: u16) -> bool {
        self.reg_types.is_struct(reg)
    }

    /// Get field count for a struct register.
    pub fn struct_register_field_count(&self, reg: u16) -> u32 {
        self.struct_register_sizes.get(&reg).copied().unwrap_or(0)
    }

    /// Mark a struct field as containing a list value.
    /// Called from SetF when storing a list_register into a struct field.
    pub fn mark_struct_list_field(&mut self, obj_reg: u16, field_idx: u32) {
        self.struct_list_fields.insert((obj_reg, field_idx), true);
    }

    /// Check if a struct field is known to contain a list value.
    /// Called from GetF to propagate list_register tracking.
    pub fn is_struct_list_field(&self, obj_reg: u16, field_idx: u32) -> bool {
        self.struct_list_fields
            .get(&(obj_reg, field_idx))
            .copied()
            .unwrap_or(false)
    }

    /// Mark a struct field as containing a string value.
    pub fn mark_struct_string_field(&mut self, obj_reg: u16, field_idx: u32) {
        self.struct_string_fields.insert((obj_reg, field_idx), true);
    }

    /// Check if a struct field is known to contain a string value.
    pub fn is_struct_string_field(&self, obj_reg: u16, field_idx: u32) -> bool {
        self.struct_string_fields
            .get(&(obj_reg, field_idx))
            .copied()
            .unwrap_or(false)
    }

    /// Mark a register as holding a pointer to an inline struct (no object header).
    /// Set by offset() when the element type is a struct within an array.
    pub fn mark_inline_struct_register(&mut self, reg: u16) {
        self.reg_types.set(
            reg,
            RegisterType::InlineStruct {
                type_name: "unknown".to_string(),
                size: 0,
            },
        );
    }

    /// Check if a register holds an inline struct pointer (no header).
    pub fn is_inline_struct_register(&self, reg: u16) -> bool {
        self.reg_types.is_inline_struct(reg)
    }

    /// #48 phase-2: the generic-call witness staged by the preceding
    /// `SetCallWitness` (Tier-0 rides it on interpreter frames; Tier-1
    /// mirrors it here). Consumed — take()n — at the single lower_call
    /// entry so it can never leak across unrelated calls.
    pub fn set_pending_call_witness(&mut self, args: Vec<verum_vbc::types::TypeRef>) {
        self.pending_call_witness = Some(args);
    }

    /// Take (and clear) the staged call witness.
    pub fn take_pending_call_witness(&mut self) -> Option<Vec<verum_vbc::types::TypeRef>> {
        self.pending_call_witness.take()
    }

    /// Set the element stride (in bytes) for a pointer register.
    /// Used by offset() to compute correct byte offsets for struct arrays.
    pub fn set_element_stride(&mut self, reg: u16, stride: u64) {
        self.element_stride_registers.insert(reg, stride);
    }

    /// Get the element stride for a pointer register (default: 8 bytes).
    pub fn get_element_stride(&self, reg: u16) -> u64 {
        self.element_stride_registers
            .get(&reg)
            .copied()
            .unwrap_or(8)
    }

    /// Set the object type name for a register.
    /// Used by GetF to look up field metadata from the correct type.
    /// Record a SCALAR static type for method-resolution purposes only.
    pub fn set_scalar_register_type(&mut self, reg: u16, type_name: String) {
        self.scalar_register_types.insert(reg, type_name);
    }

    /// Scalar static type recovered for `reg`, if any.
    pub fn get_scalar_register_type(&self, reg: u16) -> Option<&str> {
        self.scalar_register_types.get(&reg).map(|s| s.as_str())
    }

    pub fn set_obj_register_type(&mut self, reg: u16, type_name: String) {
        self.obj_register_types.insert(reg, type_name);
    }

    /// Get the object type name for a register, if tracked.
    pub fn get_obj_register_type(&self, reg: u16) -> Option<&str> {
        self.obj_register_types.get(&reg).map(|s| s.as_str())
    }

    /// Map a VBC `ctx_type` (context-type string-table id) to its dense
    /// TLS bridge slot in `CTX_DYNAMIC_SLOT_BASE..CONTEXT_SLOT_COUNT`
    /// (CTX-AOT-INCOHERENCE-1 leg 2).
    ///
    /// The table is built once per FunctionContext by scanning EVERY
    /// decoded instruction of the VBC module for CtxGet / CtxProvide /
    /// CtxCheckNegative operands, then numbering the distinct ids in
    /// ascending order — deterministic and identical across all
    /// functions of the module, so provide in one function and get in
    /// another agree on the slot. A ctx_type not covered by the scan
    /// (e.g. a monomorphized clone lowered from instructions outside
    /// `vbc_module.functions`, or a FunctionContext built without a VBC
    /// module) is allocated the next free slot on demand — still
    /// deterministic given the deterministic lowering order.
    ///
    /// Returns `None` only on slot-table overflow (more distinct context
    /// types than the TLS table can hold) — the caller must turn that
    /// into a loud compile-time error, never a silent wrap.
    pub fn ctx_dense_slot(&mut self, ctx_type: u32) -> Option<u32> {
        // First TLS slot available for compiler-assigned context types.
        // Slots below this are the statically-allocated stdlib region
        // (EXEC_ENV_SLOT=0, SUPERVISOR_SLOT=1, RECOVERY_SLOT=2,
        // SLOT_DATABASE=10, SLOT_LOGGER=11, … — see
        // `core/runtime/mod.vr` and `core/async/executor.vr`); keeping
        // dynamic slots above the static region preserves the existing
        // non-coupling between `provide` and the raw `ctx_get(SLOT_*)`
        // surface on both tiers. Mirrors CONTEXT_DYNAMIC_SLOT_BASE in
        // `core/sys/common.vr` — the two MUST stay equal.
        const CTX_DYNAMIC_SLOT_BASE: u32 = 32;
        // Mirrors CONTEXT_SLOT_COUNT in `core/sys/common.vr` and
        // CTX_SLOT_COUNT in verum_vbc's ctx_runtime.rs.
        const CTX_SLOT_COUNT: u32 = 256;

        if self.ctx_slot_map.is_none() {
            // ONE authority (CTX-STORE-AUTHORITY-1): the dense numbering
            // is owned by `VbcModule::ctx_dense_slot_map`, so Tier-0 and
            // Tier-1 derive identical slots from the same module.
            let map = self
                .vbc_module
                .map(|m| m.ctx_dense_slot_map())
                .unwrap_or_default();
            self.ctx_slot_map = Some(map);
        }

        // Just built above if it was absent.
        let map = self.ctx_slot_map.as_mut()?;
        if let Some(slot) = map.get(&ctx_type) {
            return Some(*slot);
        }
        // On-demand allocation for ids missed by the scan.
        let next = CTX_DYNAMIC_SLOT_BASE + map.len() as u32;
        if next >= CTX_SLOT_COUNT {
            return None; // overflow — caller raises a loud error
        }
        map.insert(ctx_type, next);
        Some(next)
    }

    /// T1210 — the TYPE that provides this context, if the module names
    /// exactly one.
    ///
    /// A context declares signatures and owns no function descriptors, so
    /// `Db.fetch` resolves to nothing and its declared `-> Text` never
    /// reaches Tier 1. The IMPLEMENTATION does have descriptors, and the
    /// module says which one it is — at the `provide`, in another function:
    ///
    /// ```text
    /// fn 'main'
    ///   0: New         { dst: Reg(0), type_id: 4279 }      <- FakeDb
    ///   3: Mov         { dst: Reg(2), src: Reg(0) }
    ///   4: CtxProvide  { ctx_type: 43634, value: Reg(2) }
    /// ```
    ///
    /// So the map is built by walking each `CtxProvide`'s value register back
    /// to the `New` that made it. Dispatch stays dynamic — only the STATIC
    /// return type is being recovered.
    ///
    /// TWO providers of one context answer `None`, not "the first one":
    /// picking either would be a guess, and a wrong receiver type reads a
    /// scalar as a heap pointer. Anything the walk cannot read answers `None`
    /// for the same reason.
    pub fn ctx_provider_type(&mut self, ctx_type: u32) -> Option<String> {
        if self.ctx_provider_map.is_none() {
            let mut map: HashMap<u32, Option<String>> = HashMap::new();
            if let Some(m) = self.vbc_module {
                for func in &m.functions {
                    let Some(instrs) = &func.instructions else {
                        continue;
                    };
                    for (i, ins) in instrs.iter().enumerate() {
                        let verum_vbc::Instruction::CtxProvide {
                            ctx_type: ct,
                            value,
                            ..
                        } = ins
                        else {
                            continue;
                        };
                        let found = provider_type_name(m, instrs, i, value.0);
                        match map.get(ct) {
                            // Already the same answer, or already ambiguous.
                            Some(prev) if *prev == found => {}
                            Some(_) => {
                                map.insert(*ct, None);
                            }
                            None => {
                                map.insert(*ct, found);
                            }
                        }
                    }
                }
            }
            self.ctx_provider_map = Some(map);
        }
        self.ctx_provider_map
            .as_ref()
            .and_then(|m| m.get(&ctx_type))
            .cloned()
            .flatten()
    }

    /// Register a reference in a register for escape tracking.
    ///
    /// Call this when creating a reference (Ref/RefMut instructions).
    pub fn register_reference(&mut self, reg: u16, info: ReferenceInfo) {
        // Set initial tier based on escape analysis (before moving info)
        let tier = if info.can_use_tier1() {
            RefTier::Tier1
        } else {
            RefTier::Tier0
        };
        self.register_tiers.insert(reg, tier);
        self.reference_registers.insert(reg, info);
    }

    /// Mark a register's reference as escaping to heap.
    ///
    /// Call this when storing a reference to heap memory.
    pub fn mark_heap_escape(&mut self, reg: u16) {
        if let Some(info) = self.reference_registers.get_mut(&reg) {
            info.mark_heap_escape();
            // Downgrade to Tier0 since it now escapes
            self.register_tiers.insert(reg, RefTier::Tier0);
        }
    }

    /// Mark a register's reference as returned from function.
    ///
    /// Call this when a reference is returned.
    pub fn mark_returned(&mut self, reg: u16) {
        if let Some(info) = self.reference_registers.get_mut(&reg) {
            info.mark_returned();
            // Downgrade to Tier0 since it now escapes via return
            self.register_tiers.insert(reg, RefTier::Tier0);
        }
    }

    /// Check if a register contains a reference that can use Tier 1.
    pub fn can_use_tier1(&self, reg: u16) -> bool {
        self.reference_registers
            .get(&reg)
            .map(|info| info.can_use_tier1())
            .unwrap_or(false)
    }

    /// Get the effective tier for a reference operation.
    ///
    /// This considers both the per-register tier and the function's default tier,
    /// and records statistics for CBGR elimination.
    pub fn get_effective_ref_tier(&mut self, reg: u16) -> RefTier {
        let tier = self.get_register_tier(reg);
        let is_proven_safe = matches!(tier, RefTier::Tier1 | RefTier::Tier2);
        self.cbgr_elimination_stats.record_ref_op(is_proven_safe);
        tier
    }

    /// Get the CBGR elimination statistics.
    pub fn cbgr_elimination_stats(&self) -> &CbgrEliminationStats {
        &self.cbgr_elimination_stats
    }

    pub(crate) fn record_reference_site(&mut self, kind: super::native_call::ReferenceSiteKind) {
        self.record_reference_site_at(kind, None);
    }

    pub(crate) fn record_reference_site_at(
        &mut self,
        kind: super::native_call::ReferenceSiteKind,
        anchor: Option<verum_llvm::values::InstructionValue<'ctx>>,
    ) {
        if self.reference_sites.len() < super::native_call::MAX_RECEIPTS {
            self.reference_sites.push(super::native_call::ReferenceSite {
                instruction: self.current_vbc_instr_idx,
                kind,
                anchor,
            });
        }
    }

    pub(crate) fn record_scalar_reference_load(&mut self, register: u16, word: IntValue<'ctx>, load: IntValue<'ctx>) {
        use super::native_call::{MAX_RECEIPTS, ReferenceSite, ReferenceSiteKind};
        if self.reference_sites.len() + 2 > MAX_RECEIPTS { return; }
        let (Some(word), Some(load)) = (word.as_instruction_value(), load.as_instruction_value()) else { return; };
        for (kind, anchor) in [
            (ReferenceSiteKind::ScalarReferenceWord(register), word),
            (ReferenceSiteKind::ScalarReferenceLoad(register), load),
        ] {
            self.reference_sites.push(ReferenceSite {
                instruction: self.current_vbc_instr_idx, kind, anchor: Some(anchor),
            });
        }
    }

    /// A use-local view. Its register and original-cell sidecar are unchanged.
    /// The identity is replaced only after all native bodies are validated.
    pub(crate) fn reference_value_view(
        &mut self,
        register: u16,
        value: BasicValueEnum<'ctx>,
    ) -> Result<BasicValueEnum<'ctx>> {
        if self.current_indexed_places.contains(&Reg(register)) {
            let bits = match value {
                BasicValueEnum::IntValue(value) if value.get_type().get_bit_width() == 64 => value,
                BasicValueEnum::PointerValue(value) => self.builder.build_ptr_to_int(
                    value, self.types.i64_type(), "callback_place_word").or_llvm_err()?,
                _ => return Err(LlvmLoweringError::unsupported("indexed callback place is not a native word")),
            };
            let (address, width) = super::element_reference::decode(self, bits)?;
            let valid = self.builder.build_int_compare(verum_llvm::IntPredicate::EQ, width,
                self.types.i64_type().const_int(8, false), "callback_object_slot").or_llvm_err()?;
            super::instruction::guard_callback_storage(self, valid)?;
            let pointer = self.builder.build_int_to_ptr(address, self.types.ptr_type(), "callback_place")
                .or_llvm_err()?;
            return self.builder.build_load(self.types.i64_type(), pointer, "callback_object").or_llvm_err();
        }
        if self.reference_sites.len() >= super::native_call::MAX_RECEIPTS {
            return Ok(value);
        }
        let bits = match value {
            BasicValueEnum::IntValue(value) if value.get_type().get_bit_width() == 64 => value,
            BasicValueEnum::PointerValue(value) => self.builder
                .build_ptr_to_int(value, self.types.i64_type(), "reference_word")
                .or_llvm_err()?,
            _ => return Ok(value),
        };
        let anchor = self.builder
            .build_int_add(bits, self.types.i64_type().const_zero(), "reference_value_view")
            .or_llvm_err()?;
        if let Some(instruction) = anchor.as_instruction_value() {
            self.reference_sites.push(super::native_call::ReferenceSite {
                instruction: self.current_vbc_instr_idx,
                kind: super::native_call::ReferenceSiteKind::ValueInput(register),
                anchor: Some(instruction),
            });
        }
        if value.is_pointer_value() {
            self.builder
                .build_int_to_ptr(anchor, self.types.ptr_type(), "reference_value_ptr")
                .map(Into::into)
                .or_llvm_err()
        } else {
            Ok(anchor.into())
        }
    }

    /// Record actual call emission before result normalization.
    pub(crate) fn record_native_call(
        &mut self,
        destination: u16,
        call: verum_llvm::values::CallSiteValue<'ctx>,
        arguments: verum_common::List<super::native_call::NativeArgument<'ctx>>,
    ) -> Option<usize> {
        if self.native_calls.len() >= super::native_call::MAX_RECEIPTS
            || arguments.len() > super::native_call::MAX_ARGUMENTS
            || arguments.len() > super::native_call::MAX_ARGUMENT_WORDS.saturating_sub(self.native_argument_count) {
            return None;
        }
        if !self.array_storage.byte_views.is_empty() {
            for arg in &arguments {
                if let Some(register) = arg.carrier_register()
                    && let Some(&view) = self.array_storage.byte_views.get(&register)
                {
                    self.record_reference_site(super::native_call::ReferenceSiteKind::WholeByteView { register, view });
                }
            }
        }
        self.native_argument_count += arguments.len();
        let index = self.native_calls.len();
        self.native_calls.push(super::native_call::NativeCallReceipt {
            instruction: self.current_vbc_instr_idx,
            destination, call, arguments,
            result: call.try_as_basic_value().basic(),
            result_view: super::native_call::ResultView::Opaque,
        });
        Some(index)
    }

    pub(crate) fn finish_native_call(
        &mut self, index: Option<usize>, result: Option<BasicValueEnum<'ctx>>,
        view: super::native_call::ResultView,
    ) {
        if let Some(receipt) = index.and_then(|index| self.native_calls.get_mut(index)) {
            receipt.result = result;
            // Register storage promotes narrow integers/floats and may encode
            // them differently. This authority does not equate those numeric
            // adaptations with an unchanged address-capable word.
            receipt.result_view = match result {
                Some(BasicValueEnum::IntValue(value)) if value.get_type().get_bit_width() == 64 => view,
                Some(BasicValueEnum::PointerValue(_)) | None => view,
                _ => super::native_call::ResultView::Opaque,
            };
        }
    }

    /// Increment the instruction counter.
    pub fn increment_instruction_count(&mut self) {
        self.instruction_count += 1;
    }

    /// Get the instruction count.
    pub fn instruction_count(&self) -> usize {
        self.instruction_count
    }

    /// Get the function name.
    pub fn function_name(&self) -> &Text {
        &self.function_name
    }

    // ========================================================================
    // Register Management
    // ========================================================================

    /// Enable alloca-based register storage for multi-block functions.
    /// When enabled, all register set/get operations use stack allocas
    /// instead of SSA values, which ensures values persist across basic blocks.
    /// LLVM's mem2reg pass will optimize these to SSA later.
    pub fn enable_alloca_mode(&mut self) {
        self.alloca_mode = true;
    }

    pub(super) fn initialize_addressed_scalars(&mut self, module: &VbcModule, instructions: &[Instruction]) -> Result<()> {
        for instruction in instructions {
            let Instruction::LocalStorage { local, type_ref } = instruction else { continue };
            let Some(id) = verum_vbc::type_layout::query(module, type_ref, verum_vbc::instruction::LayoutProperty::NativeScalarType) else { continue };
            let Some((kind, width)) = verum_vbc::module::CType::native_scalar(TypeId(id as u32)) else { continue };
            if width >= 8 { continue; }
            if let Some(cell) = self.addressed_scalars.get(&local.0) {
                if cell.kind != kind { return Err(LlvmLoweringError::unsupported("conflicting scalar local declarations")); }
                continue;
            }
            let cell = super::addressed_scalar::AddressedScalar::allocate(self, local.0, kind, width)?;
            self.alloca_registers.insert(local.0, cell.address);
            self.addressed_scalars.insert(local.0, cell);
        }
        Ok(())
    }

    pub(super) fn addressed_scalar(&self, reg: Reg) -> Maybe<super::addressed_scalar::AddressedScalar<'ctx>> {
        self.addressed_scalars.get(&reg.0).copied()
    }

    pub fn is_alloca_mode(&self) -> bool {
        self.alloca_mode
    }

    /// Get a register value.
    /// In alloca mode, loads from the alloca slot; otherwise reads from the SSA value map.
    /// Float registers use f64 allocas; all others use i64.
    /// **THE VALUE THIS RETURNS IS NEVER AN LLVM CONSTANT.**
    ///
    /// Alloca mode is enabled UNCONDITIONALLY — `vbc_lowering.rs` says so
    /// in its own words, "Fix: always enable alloca mode", deliberately,
    /// so that mem2reg + SROA promote every alloca back to SSA and the
    /// full `default<O2>` pipeline stays on. In that mode the arm below
    /// emits a `build_load`, and a load is not a constant.
    ///
    /// So `get_zero_extended_constant()` on a value from here answers
    /// `None` in EVERY program, and any "extract the constant if
    /// possible" written against it is dead on arrival. Two have been:
    ///
    ///   * the atomic-RMW ordering (T1218) — every
    ///     `verum_atomic_fetch_*` takes the `else` arm and lowers as
    ///     `SequentiallyConsistent`, so `MemoryOrdering.Relaxed` is
    ///     inert at Tier 1 and nothing says so.
    ///   * a per-register `[Byte; N]` length keyed on the size operand
    ///     (T1192) — the guard could not fire once, and the fix moved to
    ///     the frontend, where the count is a compile-time fact rather
    ///     than an LLVM value.
    ///
    /// A compile-time constant that the LOWERING needs must travel on
    /// the instruction wire, the way `lower_atomic_load` takes
    /// `ordering: u8` as a parameter — not be recovered from a register.
    pub fn get_register(&self, reg: u16) -> Result<BasicValueEnum<'ctx>> {
        // Phase 5: Warn on use-after-transfer (FFI ownership)
        if self.reg_types.is_consumed_ffi(reg) {
            tracing::warn!(
                "FFI: use-after-transfer — register r{} was consumed by TransferTo FFI call",
                reg
            );
        }
        if self.alloca_mode {
            if let Some(cell) = self.addressed_scalars.get(&reg) { return cell.load(self); }
            if let Some(&alloca_ptr) = self.alloca_registers.get(&reg) {
                // Load with the correct type based on the alloca type.
                // Typed allocas (alloca double, alloca ptr) preserve LLVM type info.
                let load_type = self
                    .alloca_register_types
                    .get(&reg)
                    .copied()
                    .unwrap_or(BasicTypeEnum::IntType(self.types.i64_type()));
                let loaded = self.builder
                    .build_load(load_type, alloca_ptr, &format!("r{}", reg))
                    .or_llvm_err()?;
                if self.integer_word_inputs.contains(&Some(Reg(reg)))
                    && loaded.is_int_value() && loaded.into_int_value().get_type().get_bit_width() == 128
                {
                    return Ok(self.builder.build_int_truncate(
                        loaded.into_int_value(), self.types.i64_type(), "integer_word",
                    ).or_llvm_err()?.into());
                }
                Ok(loaded)
            } else {
                // Register not yet allocated — return zero
                Ok(self.types.i64_type().const_zero().into())
            }
        } else {
            self.registers
                .get(&reg)
                .copied()
                .ok_or_else(|| LlvmLoweringError::InvalidRegister(reg))
        }
    }

    // Parameter admission precedes the first instruction. Only a transfer
    // inside the body has an active VBC program counter.
    fn array_storage_error(&self, error: LlvmLoweringError, index: Maybe<usize>) -> LlvmLoweringError {
        let LlvmLoweringError::UnprovenArrayStorage(reason) = error else {
            return error;
        };
        let name = self.function_name();
        let detail = match index {
            Some(pc) => format!("{name} at VBC instruction {pc}: {reason}"),
            None => format!("{name} while checking parameters: {reason}"),
        };
        LlvmLoweringError::UnprovenArrayStorage(detail.into())
    }

    pub(super) fn selected_container(
        &self,
        returns: &super::array_storage::ArrayReturns<'ctx>,
        id: u32,
        arity: u8,
    ) -> Maybe<super::array_storage::SelectedContainer> {
        use super::array_storage::SelectedContainer;
        let callee = self.resolve_call_declaration(id).ok()?;
        if callee.params.len() != usize::from(arity) {
            return None;
        }
        if returns.text.contains(&callee.id.0) {
            return Some(SelectedContainer::Text);
        }
        let target = self.resolve_func_id(callee.id.0)?;
        if returns.shared_list_views.get(&target) == Some(&callee.id) {
            return Some(SelectedContainer::SharedListView);
        }
        if let Some(&copy) = returns.copies.get(&target)
            && copy.target == callee.id
        {
            return Some(SelectedContainer::ByteCopy(copy));
        }
        let fact = returns.arrays.get(&target).copied()?;
        Some(if returns.fresh_packed.contains(&target) {
            SelectedContainer::FreshPacked(fact)
        } else {
            SelectedContainer::Array(fact)
        })
    }

    /// Install the completed selected-body contracts once at function setup.
    pub(super) fn initialize_array_storage(
        &mut self,
        returns: Shared<super::array_storage::ArrayReturns<'ctx>>,
        inputs: &mut super::array_storage::ContainerInputs,
        flow: &super::vbc_lowering::instruction_flow::InstructionFlow,
        body: &[Instruction],
        parameters: &[ParamDescriptor],
    ) -> Result<super::array_storage::SelectionStatus> {
        let mut storage =
            super::array_storage::ArrayStorage::for_body_in(self.vbc_module(), body, parameters);
        storage.has_copy_returns = !returns.copies.is_empty();
        let selection = storage.classify_inputs(
            flow, body, parameters, inputs, self.vbc_module(),
            |id, arity| self.selected_container(&returns, id, arity),
        )?;
        if !returns.scalar_lists.is_empty() && let Some(module) = self.vbc_module() {
            if let Some(formals) = returns.list_reads.get(&self.function()) {
                for reg in formals {
                    if let Some(mode @ super::array_storage::ReadStorage::Cell(1)) = storage.read_storage.get_mut(reg) {
                        *mode = super::array_storage::ReadStorage::ListWords;
                    }
                }
            }
            storage.classify_scalar_lists(module, flow, body, inputs, |id, arity| {
                let callee = self.resolve_call_declaration(id).ok()?;
                let target = self.resolve_func_id(callee.id.0)?;
                let proof = returns.scalar_lists.get(&target)?;
                (proof.target == callee.id && callee.params.len() == usize::from(arity)).then_some(*proof)
            })?;
        }
        if !returns.projections.is_empty() {
            let own = returns.projections.get(&self.function()).copied();
            if let Some(proof) = own
                && (self.vbc_function_id != Some(proof.target)
                    || self.vbc_module().and_then(|m| m.get_function(proof.target))
                        .and_then(|f| f.instructions.as_deref()) != Some(body))
            {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    "array result body differs from its selected source".into()));
            }
            if let Some(proof) = own {
                storage.admit_byte_output(flow, body, parameters.len(), proof)?;
            }
            storage.has_projection_slots = own.is_some_and(|proof| proof.receiver.is_some());
            storage.returned_projections(
                flow,
                body,
                inputs,
                |id, arity| {
                    let callee = self.resolve_call_declaration(id).ok()?;
                    let target = self.resolve_func_id(callee.id.0)?;
                    let proof = returns.projections.get(&target)?;
                    (proof.target == callee.id && callee.params.len() == usize::from(arity))
                        .then_some(*proof)
                },
                |id, arity, arg_index| {
                    let callee = self.resolve_call_declaration(id).ok()?;
                    if callee.params.len() != usize::from(arity) {
                        return None;
                    }
                    let target = self.resolve_func_id(callee.id.0)?;
                    if let Some((reader_id, params)) = returns.byte_readers.get(&target)
                        && *reader_id == callee.id
                        && let Some(&count) = params.get(&arg_index)
                    {
                        return Some((*reader_id, count, super::array_storage::ByteReaderKind::Cell));
                    }
                    if let Some((reader_id, params)) = returns.slice_byte_readers.get(&target)
                        && *reader_id == callee.id
                        && let Some(&count) = params.get(&arg_index)
                    {
                        return Some((*reader_id, count, super::array_storage::ByteReaderKind::Slice));
                    }
                    None
                },
            )?;
        }
        if let Some((reader_id, params)) = returns.slice_byte_readers.get(&self.function())
            && self.vbc_function_id == Some(*reader_id)
        {
            for (&arg_index, &count) in params {
                if let Ok(reg) = u16::try_from(arg_index) {
                    storage.slice_reads.insert(Reg(reg), count);
                }
            }
        }
        if let Some(&copy) = returns.copies.get(&self.function())
            && let (Some(module), Some(id)) = (self.vbc_module(), self.vbc_function_id)
        {
            storage.install_copy(module, id, body, copy);
        }
        if let Some(module) = self.vbc_module()
            && let Some(descriptor) = self.vbc_function_id.and_then(|id| module.get_function(id))
            && descriptor.params.first().is_some_and(|p| {
                matches!(
                    super::array_storage::normalize_byte_array(Some(module), &p.type_ref).as_ref(),
                    verum_vbc::TypeRef::Array { .. }
                )
            })
            && descriptor.instructions.as_deref() == Some(body)
            && let Some(reader) = super::vbc_lowering::instruction_flow::list_loans::reader(
                flow, descriptor, |id, arity| {
                    let callee = self.resolve_call_declaration(id).ok()?;
                    let target = self.resolve_func_id(callee.id.0)?;
                    let proof = returns.scalar_lists.get(&target)?;
                    (proof.target == callee.id && callee.params.len() == usize::from(arity))
                        .then_some(*proof)
                },
            )
        {
            storage.require_list_reader(reader, inputs);
        }
        if let Some(module) = self.vbc_module() {
            storage.list_copy_inputs(module, flow, body, inputs, |id| {
                let callee = self.resolve_call_declaration(id).ok()?;
                let target = self.resolve_func_id(callee.id.0)?;
                let proof = returns.projections.get(&target)?;
                (proof.target == callee.id && callee.params.is_empty()
                    && returns.arrays.get(&target) == Some(&proof.fact))
                    .then_some(*proof)
            })?;
        }
        storage.plan_method_reads(flow, body)?;
        if !returns.sealed_record_fields.is_empty()
            && let Some(module) = self.vbc_module()
        {
            let func_desc = self
                .vbc_function_id
                .and_then(|id| module.get_function(id));
            let reg_count = func_desc
                .map(|fd| usize::from(fd.register_count))
                .unwrap_or(256);
            let semantic_params = func_desc.and_then(|fd| fd.semantic_parameter_types());
            storage.sealed_field_reads =
                super::array_storage::sealed_fields::plan_readonly_field_reads(
                    module,
                    flow,
                    body,
                    parameters,
                    semantic_params,
                    reg_count,
                    &returns.sealed_record_fields,
                );
        }
        if let Some(module) = self.vbc_module()
            && let Some(f) = self.vbc_function_id.and_then(|id| module.get_function(id))
        {
            storage.plan_word_loans(module, flow, f, body, inputs, |id| {
                self.resolve_call_declaration(id).ok()
            })?;
        }
        if matches!(selection, super::array_storage::SelectionStatus::Incomplete) {
            storage.add_selected_list_reads(flow, body, parameters.len(), inputs,
                |id, arity| self.selected_container(&returns, id, arity))?;
            if !returns.private_lists.is_empty() && storage.accepts_selected_reads() {
                let plan = flow.private_read_sites(body, |id, arity| {
                    let Some(f) = self.resolve_call_declaration(id).ok()
                        .filter(|f| f.params.len() == usize::from(arity)) else { return (false, false) };
                    let Some(target) = self.resolve_func_id(f.id.0) else { return (false, false) };
                    (returns.private_lists.get(&target) == Some(&f.id)
                        && matches!(self.selected_container(&returns, id, arity),
                            Some(super::array_storage::SelectedContainer::Array(ArrayResultFact::List))),
                     returns.identities.get(&target) == Some(&f.id))
                })?;
                storage.install_selected_reads(parameters.len(), inputs, plan)?;
            }
        }
        if let Some((proof, slots))=returns.repeated.get(&self.function())
            && self.vbc_function_id == Some(proof.target)
        {
            storage.copy_slots.extend(slots.iter().copied());
        }
        if matches!(selection, super::array_storage::SelectionStatus::Incomplete)
            && !returns.repeated.is_empty() && storage.accepts_selected_reads()
        {
            let plan=flow.repeated_read_sites(body, |id, arity| {
                let Some(f) = self.resolve_call_declaration(id).ok()
                    .filter(|f| f.params.len()==usize::from(arity)) else {return (None,false)};
                let Some(target)=self.resolve_func_id(f.id.0) else {return (None,false)};
                let repeat=returns.repeated.get(&target)
                    .filter(|(proof,_)|proof.target==f.id && !returns.arrays.contains_key(&target)
                        && !returns.projections.contains_key(&target))
                    .map(|(proof,_)|*proof);
                (repeat, returns.identities.get(&target)==Some(&f.id))
            })?;
            storage.install_selected_reads(parameters.len(),inputs,plan)?;
        }
        let report = storage.discharge_proved_generic_accesses(flow, body, parameters, inputs);
        self.array_returns = returns;
        self.array_storage = storage;
        self.array_storage.check_parameters_in(self.vbc_module(), parameters, || report.describe(body, inputs))
            .map_err(|error| self.array_storage_error(error, None))?;
        self.array_storage.preflight_allocations(flow, body)
            .map_err(|(pc, error)| {
                // Preserve the producer PC and distinguish it from the later
                // operand that required the storage proof. Render only on failure.
                let error = match error {
                    LlvmLoweringError::UnprovenArrayStorage(reason) => {
                        LlvmLoweringError::UnprovenArrayStorage(
                            format!("{reason}{}", report.describe(body, inputs)).into(),
                        )
                    }
                    other => other,
                };
                self.array_storage_error(error, Some(pc))
            })?;
        Ok(selection)
    }

    pub(in crate::llvm) fn array_returns(&self) -> &super::array_storage::ArrayReturns<'ctx> {
        &self.array_returns
    }

    /// Snapshot instruction inputs before native helpers overwrite registers.
    pub(super) fn begin_array_storage_instruction(&mut self, instruction: &Instruction) {
        self.array_storage.begin_instruction(instruction);
    }

    /// Apply exactly one transfer after the native instruction was emitted.
    pub(super) fn finish_array_storage_instruction(&mut self, instruction: &Instruction) -> Result<()> {
        if let Instruction::Call { func_id, .. } = instruction {
            let pc = self.current_vbc_instr_idx();
            let selected = if self.array_storage.needs_list_call_target(pc) {
                self.resolve_call_declaration(*func_id).ok().and_then(|f| self.resolve_func_id(f.id.0))
            } else {
                None
            };
            self.array_storage.verify_list_call(
                pc, instruction, &self.array_returns, self.native_calls.last(), selected,
            )
                .map_err(|error| self.array_storage_error(error, Some(pc)))?;
        }
        if let Instruction::CallM { .. } = instruction {
            let pc = self.current_vbc_instr_idx();
            let module = self.vbc_module();
            self.array_storage.verify_index_method(
                pc, instruction, module, &self.array_returns, self.native_calls.last(),
            ).map_err(|error| self.array_storage_error(error, Some(pc)))?;
        }
        self.array_storage.finish_instruction(instruction)
            .map_err(|error| self.array_storage_error(error, Some(self.current_vbc_instr_idx())))
    }

    pub(super) fn enter_array_storage_block(&mut self, previous: &Instruction) {
        self.array_storage.enter_block(previous);
    }

    pub(super) fn set_array_projection(
        &mut self,
        pc: usize,
        op: &Instruction,
        input: Maybe<(Reg, Maybe<ArrayResultFact>)>,
    ) -> Result<()> {
        self.array_storage.select_projection(pc, op, input)
            .map_err(|error| self.array_storage_error(error, Some(pc)))
    }

    pub(super) fn array_storage_fact(&self, register: Reg) -> Maybe<ArrayResultFact> {
        self.array_storage.get(register)
    }

    pub(super) fn is_array_value(&self, register: Reg) -> bool {
        self.array_storage.is_array(register)
    }

    /// Preserve uncertainty without authorizing a physical memory access.
    pub(super) fn mark_array_value(&mut self, register: Reg) {
        self.array_storage.mark_array(register);
    }

    /// Only the actual native target selects a source-body return proof.
    pub(super) fn record_selected_array_call(
        &mut self,
        destination: Reg,
        target: FunctionValue<'ctx>,
        declared_array: bool,
    ) -> Result<()> {
        let fact = self.array_returns.arrays.get(&target).copied();
        if fact.is_some() || declared_array {
            let pc = self.current_vbc_instr_idx();
            if let Some(&(dst, required))=self.array_storage.repeated_reads.get(&pc) {
                if dst!=destination || fact.is_some() || self.array_returns.projections.contains_key(&target)
                    || self.array_returns.repeated.get(&target).is_none_or(|(proof,_)| *proof!=required)
                    || !self.array_storage.received_repeats.insert(pc)
                {
                    return Err(self.array_storage_error(LlvmLoweringError::UnprovenArrayStorage(
                        "repeated List lost its selected call".into()),Some(pc)));
                }
                // Only the already proved, bounded GetE operations receive
                // layout information. No general List fact is published.
                self.array_storage.mark_array(destination);
            } else {
                self.array_storage.selected_call_result(
                    pc, destination, fact, self.array_returns.projections.get(&target),
                ).map_err(|error| self.array_storage_error(error, Some(pc)))?;
            }
            // An operand borrowed directly from a no-argument initializer
            // must still be the actual result word of the selected callee.
            use verum_llvm::values::AsValueRef;
            if matches!(fact, Some(ArrayResultFact::Packed { width: 1, float: false, .. }))
                && let Some(&id) = self.array_returns.literal_bytes.get(&target)
                && target.count_params() == 0 && !target.get_type().is_var_arg()
                && let Some(receipt) = self.native_calls.last()
                && receipt.instruction == self.current_vbc_instr_idx()
                && receipt.destination == destination.0 && receipt.arguments.is_empty()
                && receipt.result_view == super::native_call::ResultView::Word
                && receipt.call.get_called_fn_value() == Some(target)
                && receipt.result.map(|r| r.as_value_ref()) == Some(receipt.call.as_value_ref())
            {
                self.array_storage.returned_bytes = Some(super::array_storage::ByteInitializer {
                    instruction: receipt.instruction, target: id, destination,
                });
            }
        }
        Ok(())
    }

    /// Called by the primitive emitter after allocating exactly `count` bytes.
    pub(super) fn record_packed_byte_result(&mut self, destination: Reg, count: u64) -> Result<()> {
        let pc = self.current_vbc_instr_idx();
        self.array_storage.emitted_byte_result(pc, destination, count)
            .map_err(|error| self.array_storage_error(error, Some(pc)))
    }

    /// Propagate a failure recorded by the legacy infallible set_register API.
    /// Called at instruction and function boundaries, including parameter setup.
    pub fn check_register_writes(&mut self) -> Result<()> {
        match self.register_write_error.take() {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    fn clear_projection_addresses(&mut self, reg: u16) {
        for slot in self.field_reference_slots.get(&reg).into_iter()
            .chain(self.indexed_callback_slots.get(&reg))
        {
            if let Err(error) = self.builder
                .build_store(*slot, self.types.i64_type().const_zero())
                .or_llvm_err()
            {
                self.register_write_error = Some(error);
                return;
            }
        }
    }

    /// Zero a register's runtime slot before running its destructor without
    /// wiping compile-time type marks (which remain live on sibling fall-through
    /// basic blocks when `DropTyped` runs on an early-return or unwind edge).
    pub fn consume_register_slot(&mut self, reg: u16) {
        if self.register_write_error.is_some() {
            return;
        }
        self.clear_projection_addresses(reg);
        if self.register_write_error.is_some() {
            return;
        }
        if self.alloca_mode {
            if let Some(cell) = self.addressed_scalars.get(&reg).copied() {
                if let Err(error) = cell.store(self, self.types.i64_type().const_zero().into()) {
                    self.register_write_error = Some(error);
                }
                return;
            }
            if let Some(&slot) = self.alloca_registers.get(&reg) {
                let slot_ty = self
                    .alloca_register_types
                    .get(&reg)
                    .copied()
                    .unwrap_or_else(|| self.types.i64_type().into());
                let _ = self.builder.build_store(slot, slot_ty.const_zero());
            }
        } else {
            self.registers
                .insert(reg, self.types.i64_type().const_zero().into());
        }
    }

    /// Set a register value.
    /// In alloca mode, stores to the alloca slot; otherwise stores the SSA value directly.
    /// All alloca slots uniformly use i64 type. This ensures that VBC registers reused
    /// across branches with different types (ptr, i1, i64) share a single alloca.
    /// Values are coerced to i64 on store (zext for small ints, ptrtoint for pointers).
    pub fn set_register(&mut self, reg: u16, value: BasicValueEnum<'ctx>) {
        if self.register_write_error.is_some() {
            return;
        }
        if let Some(frame) = self.forward_tangents
            && let Err(error) = frame.clear(self, Reg(reg))
        {
            self.register_write_error = Some(error);
            return;
        }
        if self.tracks_integer_width(Reg(reg)) {
            let wide = value.is_int_value() && value.into_int_value().get_type().get_bit_width() == 128;
            if let Err(error) = self.write_integer_width(Reg(reg), self.llvm_context().bool_type().const_int(u64::from(wide), false)) {
                self.register_write_error = Some(error);
                return;
            }
        }
        if self.local_borrow_grants.tracks(Reg(reg))
            && let Err(error) = self.local_borrow_grants.set(
                &self.builder, Reg(reg), self.llvm_context().bool_type().const_zero(),
            )
        {
            self.register_write_error = Some(error);
            return;
        }
        self.clear_projection_addresses(reg);
        if self.register_write_error.is_some() {
            return;
        }
        // Clear stale type marks — callers that need string/bool/float marks
        // will re-add them after this call.
        // Clear unified type map (covers struct, inline_struct, custom_iter, generic_param, etc.)
        self.reg_types.clear(reg);
        if matches!(self.sticky_type_hints.get(&reg), Some(OwnerHint::Value(_))) {
            self.clear_sticky_type_hint(reg);
        }
        self.array_storage.forget_value(verum_vbc::instruction::Reg(reg));
        // CLONE-AOT-ALIAS-1: allocation-size marks are re-set by the
        // allocation/propagation sites AFTER this call; a stale size on
        // a reused register made Clone memcpy the wrong byte count
        // (observed: Text handle cloned with a record's size → OOB
        // write in memmove).
        self.clear_obj_alloc_size(reg);
        // Element stride is a per-VALUE fact; a redefined register must
        // not inherit the previous value's stride (temp reuse turned the
        // Text.ptr stride-1 marks into under-advancing walks on
        // unrelated later objects — 24 scattered AOT regressions).
        self.element_stride_registers.remove(&reg);
        self.string_registers.remove(&reg);
        self.text_registers.remove(&reg);
        self.bool_registers.remove(&reg);
        self.float_registers.remove(&reg);
        self.ref_param_registers.remove(&reg);
        // **T1194, the verified-safe four.** Each is a per-value fact and
        // each is set AFTER the store at EVERY site — checked per site,
        // function-scoped and register-matched, not by a line window:
        //
        //   scalar_register_types   lower_get_field, store at :41671
        //   maybe_inner_types       lower_get_field / lower_instruction /
        //                           propagate_value_type_facts /
        //                           mark_register_from_return_type
        //   tuple_element_types     same three helpers
        //   closure_return_types    lower_instruction, propagate…
        //
        // `mark_register_from_return_type` is the one that needed proving
        // rather than assuming: it has fifteen call sites, and all
        // fourteen real ones store the register before calling it (the
        // fifteenth is its own recursion). A helper is a choke point for
        // WHO writes a field, never for WHEN — that is the correction
        // this row's own journal carries.
        //
        // `register_tiers` and `reference_registers` are deliberately NOT
        // here: `Instruction::RefChecked` marks them BEFORE its store, so
        // clearing them needs that arm reordered first.
        self.scalar_register_types.remove(&reg);
        self.maybe_inner_types.remove(&reg);
        self.tuple_element_types.remove(&reg);
        self.closure_return_types.remove(&reg);
        self.selected_callable_targets.remove(&reg);
        // **T1441 — `obj_register_types` was in none of the categories
        // above.** Not cleared, not listed as deliberately held back, not
        // named as latent. It simply survived a store, so a register
        // reused for a new value kept the PREVIOUS value's type name.
        //
        // What that cost, measured end to end on a five-line programme
        // (Tier 0 right, Tier 1 wrong):
        //
        //  1. `mark_call_result_from_retname` early-returns when the
        //     destination already carries a mark — `[retmark] in=main
        //     fn=File.create dst=r0 SKIPPED: already obj_type`. The guard
        //     exists to protect a fresher fact and it read a STALE one;
        //  2. so `mark_register_from_return_type` never ran, and
        //     `result_arm_types` was never recorded for the
        //     `Result<File, StreamError>`;
        //  3. `GetVariantData` stamps the extracted payload only from
        //     those, so the payload register got NO name;
        //  4. `lower_ref`'s `is_heap_type` has the term
        //     `get_obj_register_type(src).is_some()` — now false:
        //     `[refmark] main Ref r7<-r5 heap=false obj=None`;
        //  5. so `&f` took the PRIMITIVE recipe — `alloca i64`, store the
        //     object pointer into it, pass the SLOT's address;
        //  6. and the callee, whose IR is correct, did `inttoptr` + `+24`
        //     + load on that slot address and returned garbage.
        //
        // It also explains why the defect looked programme-dependent and
        // defeated a dozen controls: whether step 1 happens depends on
        // whether the allocator reused a register that already carried a
        // named object, which is a property of the surrounding code.
        //
        // THE OBLIGATION THIS LIST STATES IS MET, checked per site rather
        // than by a line window: 58 `set_obj_register_type` call sites,
        // every one of them after a store of that register. The six that a
        // textual matcher flagged are the parameter-marking loop in
        // `lower_vbc_function` (vbc_lowering.rs:3541), whose registers are
        // stored by `ctx.set_register(i as u16, param)` at :3351 — the same
        // registers, the same function, 190 lines earlier. The matcher
        // compared the EXPRESSION (`i as u16` vs `reg`), not the register.
        self.obj_register_types.remove(&reg);
        // **T1194, the last two** — held back from 80cc648ec because
        // `Instruction::RefChecked` and `RefUnsafe` marked them BEFORE
        // their stores. Both arms now mark at their single exit (four
        // stores each, no early `return`), so the clear is additive here
        // as it is for the four above.
        self.register_tiers.remove(&reg);
        self.reference_registers.remove(&reg);
        // **T1194, and it is LATENT rather than live — say which.**
        // `custom_iter_type_names` survives a store, but its only readers
        // both gate on `is_custom_iter_register`, which consults
        // `reg_types` — cleared on the line above — so a stale name is
        // currently unreachable. Cleared anyway because the invariant
        // should be LOCAL: today it holds because a second producer
        // (`vbc_lowering.rs`'s `register_type_hints` pass, which sets
        // `RegisterType::CustomIterator` DIRECTLY and never writes this
        // map) happens to run before the instruction walk rather than
        // after. That is an ordering fact about two files, not a
        // property of this one, and `IterNext` reads the name with
        // `.unwrap_or_default()` — so the failure it would produce is an
        // EMPTY or WRONG type name resolving `<T>.next` to the wrong
        // method, silently.
        self.custom_iter_type_names.remove(&reg);
        self.list_registers.remove(&reg);
        // **STALE-GENERIC-ARGS-1 (T1167)** — the type ARGUMENTS are a
        // per-value fact like every other line here, and leaving them
        // behind is what made the registry SIGBUS.
        //
        // VBC reuses register numbers. In the reproduction, r12 first
        // held `&mut claimants` (a `List<Text>`, args [Text]) and was
        // then reused for `auths.iter()` (a `List<Auth>`). The stale
        // [Text] survived, `IterNew` propagated the iterable's args to
        // the iterator, and `lower_iter_next` marked every element from
        // `type_args.first()` — so an `Auth` record was marked Text.
        // `lower_get_field` then used Text's flat {ptr,len,cap} layout
        // and read field 1 at offset 8 instead of 24+8, loading the
        // ObjectHeader word ((size << 32) | type_id) and dereferencing
        // it: fault at 0x2800000018, where 0x28 is `Auth`'s size.
        //
        // All 17 readers of `get_generic_type_args` ask about the value
        // CURRENTLY in the register (receiver / iterable / map / value)
        // — none relies on the args outliving a rewrite, which is what
        // makes clearing them here correct rather than merely narrower.
        self.generic_type_args.remove(&reg);
        self.chan_registers.remove(&reg);
        self.range_registers.remove(&reg);
        self.flat_range_registers.remove(&reg);
        self.map_registers.remove(&reg);
        self.set_registers.remove(&reg);
        self.deque_registers.remove(&reg);
        self.btreemap_registers.remove(&reg);
        self.btreeset_registers.remove(&reg);
        self.binaryheap_registers.remove(&reg);
        self.atomic_int_registers.remove(&reg);
        self.slice_registers.remove(&reg);
        self.text_iter_registers.remove(&reg);
        self.map_iter_registers.remove(&reg);
        self.struct_register_sizes.remove(&reg);
        self.element_stride_registers.remove(&reg);
        self.obj_register_types.remove(&reg);
        self.gete_element_ptrs.remove(&reg);
        // VALUE-REPRESENTATION CONSISTENCY (canonical contract): a register's
        // type-marks must reflect ITS CURRENT VALUE — every store resets them,
        // and the producer re-marks afterwards. These five sets were omitted
        // from the reset, so a mark from a PRIOR value (e.g. a heap/variant
        // temp whose register is later reused for a scalar return) LEAKED onto
        // the new value. Downstream `lower_to_string`/dispatch/GetE then read
        // the stale mark and routed a native scalar (raw i64) through the
        // boxed-value formatter — misreading it as a heap pointer → SIGSEGV
        // (e.g. `f"{f(Variant(x))}"`). Reset them too so the contract holds.
        self.variant_registers.remove(&reg);
        // T0241: a redefined register is no longer the Result / matched variant
        // it may have been — drop its per-arm-type and match-tag facts so a
        // reused slot never re-classifies a fresh value from a stale arm.
        self.result_arm_types.remove(&reg);
        self.variant_match_tags.remove(&reg);
        self.variant_extraction.remove(&reg);
        self.heap_alloc_registers.remove(&reg);
        self.gen_registers.remove(&reg);
        self.map_list_value_registers.remove(&reg);
        self.map_string_value_registers.remove(&reg);
        // owned_text cleared by reg_types.clear(reg) above — prevents Ret handler from
        // freeing a register that now holds a non-text value after VBC temp register reuse.

        if self.alloca_mode {
            if let Some(cell) = self.addressed_scalars.get(&reg).copied() {
                if let Err(error) = cell.store(self, value) { self.register_write_error = Some(error); }
                return;
            }
            let i64_ty = self.types.i64_type();

            // T0272 wide-slot route: a pre-scanned 128-bit register stores
            // through ITS OWN i128 slot on EVERY path — one slot, one type,
            // for the whole function, so mem2reg promotability and the
            // cross-block single-slot invariant both hold at 16 bytes.
            // Narrow values widen exactly (sext for ints — signed is the
            // language default; bit-pattern zext for float/ptr) and narrow
            // readers recover them exactly via the trunc in `as_i64`/
            // `as_f64`/`as_ptr`.
            if self.wide_int_registers.contains(&reg) {
                let i128_ty = self.types.i128_type();
                let wide: verum_llvm::values::IntValue<'ctx> = match value {
                    BasicValueEnum::IntValue(v) => {
                        let bw = v.get_type().get_bit_width();
                        if bw < 128 {
                            // i1 compare/bool results are 0/1 by
                            // language semantics — SEXT would store
                            // true as -1 (measured: `big > 0` printed
                            // -1, and assert() failed '-1 != 1' when
                            // the dst reused a wide-marked register).
                            // Wider ints keep the signed default.
                            if bw == 1 {
                                self.builder.build_int_z_extend(
                                    v,
                                    i128_ty,
                                    &format!("r{}_w_bzext", reg),
                                )
                            } else {
                                self.builder.build_int_s_extend(
                                    v,
                                    i128_ty,
                                    &format!("r{}_w_sext", reg),
                                )
                            }
                            .expect("extend to i128 should not fail")
                        } else {
                            v
                        }
                    }
                    BasicValueEnum::FloatValue(v) => {
                        let bits = self
                            .builder
                            .build_bit_cast(v, i64_ty, &format!("r{}_w_fbits", reg))
                            .expect("bitcast f64->i64 should not fail")
                            .into_int_value();
                        self.builder
                            .build_int_z_extend(bits, i128_ty, &format!("r{}_w_fzext", reg))
                            .expect("zext to i128 should not fail")
                    }
                    BasicValueEnum::PointerValue(v) => {
                        let bits = self
                            .builder
                            .build_ptr_to_int(v, i64_ty, &format!("r{}_w_p2i", reg))
                            .expect("ptrtoint should not fail");
                        self.builder
                            .build_int_z_extend(bits, i128_ty, &format!("r{}_w_pzext", reg))
                            .expect("zext to i128 should not fail")
                    }
                    _ => i128_ty.const_zero(),
                };
                let slot = if let Some(&existing) = self.alloca_registers.get(&reg) {
                    existing
                } else {
                    let entry = self
                        .function
                        .get_first_basic_block()
                        .expect("function must have entry block");
                    let saved_block = self.builder.get_insert_block();
                    if let Some(first_instr) = entry.get_first_instruction() {
                        self.builder.position_before(&first_instr);
                    } else {
                        self.builder.position_at_end(entry);
                    }
                    let alloca = self
                        .builder
                        .build_alloca(
                            BasicTypeEnum::IntType(i128_ty),
                            &format!("r{}_i128slot", reg),
                        )
                        .expect("alloca should not fail");
                    if let Some(block) = saved_block {
                        self.builder.position_at_end(block);
                    }
                    self.alloca_registers.insert(reg, alloca);
                    alloca
                };
                let _ = self.builder.build_store(slot, wide);
                self.alloca_register_types
                    .insert(reg, BasicTypeEnum::IntType(i128_ty));
                return;
            }

            // alloca_register_types updated per-branch below

            // Coerce value to i64 for uniform storage (or f64 directly for floats)
            let i64_value: BasicValueEnum<'ctx> = match value {
                BasicValueEnum::IntValue(v) => {
                    let bw = v.get_type().get_bit_width();
                    if bw < 64 {
                        self.builder
                            .build_int_z_extend(v, i64_ty, &format!("r{}_widen", reg))
                            .expect("zext should not fail")
                            .into()
                    } else if bw > 64 {
                        // A wide (i128) value flowing into a register OUTSIDE
                        // the pre-scanned wide set must narrow to the slot's
                        // width — `store i128` into an 8-byte alloca writes
                        // 16 bytes and corrupts the frame (T0272). Low-64
                        // truncation is the uniform-slot contract; full-width
                        // consumers live in wide-slot registers.
                        self.builder
                            .build_int_truncate(v, i64_ty, &format!("r{}_narrow", reg))
                            .expect("trunc should not fail")
                            .into()
                    } else {
                        value
                    }
                }
                BasicValueEnum::PointerValue(v) if std::env::var_os("VERUM_PTR_TAGGING").is_some() => {
                    // Uniform i64 register model (this function's DOCUMENTED
                    // contract: "All alloca slots uniformly use i64 ... pointers
                    // → ptrtoint on store"). Coerce the pointer to i64 and fall
                    // through to the register's SINGLE i64 slot. The
                    // type-specific `alloca ptr` path below ORPHANS the slot
                    // when the same VBC register is later written/read as i64
                    // (two non-aliasing allocas r{}_ptr / r{}_i64) — the value
                    // stored to one is invisible to a load from the other, so it
                    // is silently lost across basic blocks. That is exactly why
                    // future_poll_sync$mono returned its &mut-param (a stale i64
                    // slot) instead of the Maybe.Some it constructed into the
                    // ptr slot. One i64 slot per register removes the whole
                    // class; consumers coerce back with inttoptr (as_ptr).
                    self.builder
                        .build_ptr_to_int(v, i64_ty, &format!("r{}_uni_p2i", reg))
                        .expect("ptrtoint should not fail")
                        .into()
                }
                BasicValueEnum::PointerValue(v) => {
                    // Store pointer through typed ptr alloca when possible.
                    // SROA can track pointer provenance through `alloca ptr`.
                    //
                    // **Type-conflict guard** (#96 fundamental fix): VBC
                    // sometimes reuses the same register for BOTH i64 and
                    // ptr at different program points (e.g. arity-collided
                    // method bodies in the stdlib).  Pre-fix this branch
                    // unconditionally re-tagged the alloca's declared type
                    // as `ptr` even when the existing alloca was `i64`,
                    // producing mixed-type stores into a single slot:
                    //
                    //     %r5_slot = alloca i64
                    //     store i64 %x, ptr %r5_slot     ; OK
                    //     store ptr %y, ptr %r5_slot     ; mixed-type
                    //     %r5 = load ptr, ptr %r5_slot   ; load mismatched type
                    //
                    // Mem2reg / SROA can't promote such an alloca, and
                    // SimplifyCFG crashes (SIGBUS) on the resulting IR
                    // when the function gets default<O2> optimization.
                    //
                    // **Fix**: if the alloca already exists with a non-ptr
                    // declared type, coerce the pointer to i64 via
                    // `ptrtoint` and store it as i64 — preserving the
                    // alloca's uniform type so mem2reg can promote it.
                    // The corresponding load_register coerces back to
                    // ptr via `inttoptr` if the consumer needs ptr.
                    // **UNIFORM-I64-SLOT-1 (2026-07-09, non-mono leg of
                    // 47385396d)**: NEVER create a ptr-typed register
                    // slot.  The former "ptr era" allocas (`r{N}_ptr`)
                    // interacted with the IntValue arm's era-recreate
                    // below to ORPHAN values across basic blocks: in
                    //   match m { Some(v) => Result.Ok(v),
                    //             None    => Result.Err(-1) }
                    // the Ok arm stored the result variant into
                    // `%r1_ptr` (ptr era), the Err arm's `Mov r1←r3`
                    // arrived as an i64 (r3's slot was already uniform
                    // i64 holding ptr bits) which flipped r1 to a FRESH
                    // `%r1_i64` — and the merge block loaded `%r1_i64`,
                    // UNINITIALIZED on the Ok path.  The function then
                    // returned stale stack that happened to alias the
                    // Maybe argument, whose Some-tag equals Result's
                    // Err-tag — every expression-bodied
                    // `Maybe→Result` mapper (stdlib `ok_or` included)
                    // silently produced Err/zeroed values at AOT
                    // (probe_mres2.vr; AOT duration_parse/cron parser
                    // epidemic).
                    //
                    // ONE i64 slot per register for the whole function:
                    // pointers are stored ptrtoint'd; every consumer
                    // already coerces on demand (`as_ptr` handles
                    // IntValue via inttoptr).  Mem2reg promotability is
                    // preserved (single uniform type per slot).
                    if let Some(&existing_ptr) = self.alloca_registers.get(&reg) {
                        let existing_ty = self
                            .alloca_register_types
                            .get(&reg)
                            .copied()
                            .unwrap_or(BasicTypeEnum::IntType(i64_ty));
                        if matches!(existing_ty, BasicTypeEnum::PointerType(_)) {
                            // Legacy ptr-typed alloca (e.g. created by a
                            // param-materialisation path) — store the
                            // pointer directly, keeping that slot's
                            // uniform type.
                            let _ = self.builder.build_store(existing_ptr, v);
                        } else {
                            // Uniform i64 slot — coerce ptr to i64.
                            let v_i64 = self
                                .builder
                                .build_ptr_to_int(
                                    v,
                                    i64_ty,
                                    &format!("r{}_ptr_to_i64", reg),
                                )
                                .expect("ptrtoint should not fail");
                            let _ = self.builder.build_store(existing_ptr, v_i64);
                            // INVARIANT: alloca_register_types must reflect the
                            // type of the LAST value stored — get_register picks
                            // the load type from it. When a register previously
                            // held a float (its slot is `alloca double`) is reused
                            // for a pointer, we just stored i64 bits; without this
                            // update the tracked type stays `double`, so the next
                            // read emits `load double` and reinterprets the pointer
                            // bits as a float — corrupting e.g. a struct-literal
                            // base pointer so the field store lands nowhere
                            // (Duration.from_secs_f64 → nanos 0 at AOT; every other
                            // store branch already updates the type, only this one
                            // did not).
                            self.alloca_register_types
                                .insert(reg, BasicTypeEnum::IntType(i64_ty));
                        }
                        return;
                    }
                    // First use — create the UNIFORM i64 slot and store
                    // the pointer ptrtoint'd.
                    let entry = self
                        .function
                        .get_first_basic_block()
                        .expect("function must have entry block");
                    let saved_block = self.builder.get_insert_block();
                    if let Some(first_instr) = entry.get_first_instruction() {
                        self.builder.position_before(&first_instr);
                    } else {
                        self.builder.position_at_end(entry);
                    }
                    let alloca = self
                        .builder
                        .build_alloca(BasicTypeEnum::IntType(i64_ty), &format!("r{}_slot", reg))
                        .expect("alloca should not fail");
                    if let Some(block) = saved_block {
                        self.builder.position_at_end(block);
                    }
                    self.alloca_registers.insert(reg, alloca);
                    self.alloca_register_types.insert(reg, i64_ty.into());
                    let v_i64 = self
                        .builder
                        .build_ptr_to_int(v, i64_ty, &format!("r{}_ptr_to_i64", reg))
                        .expect("ptrtoint should not fail");
                    let _ = self.builder.build_store(alloca, v_i64);
                    return;
                }
                BasicValueEnum::FloatValue(v) => {
                    // Store f64 through typed double alloca — enables SROA scalar promotion.
                    // `alloca double` + `store double` + `load double` is a clean pattern
                    // that SROA/mem2reg promotes to SSA f64 registers.
                    let f64_type = self.types.f64_type();
                    // Widen a 32-bit `float` (e.g. a `Float32` function parameter, whose
                    // signature LLVM type is `float`) to f64 BEFORE storing into the
                    // always-f64 register slot. A raw `store float` into an `alloca double`
                    // writes only 4 bytes; the matching `load double` then reads 4
                    // UNINITIALIZED bytes, so the recovered value is a denormal/garbage
                    // double — `f32_to_bits(1.0)` saw ~0 and fptrunc'd to 0
                    // (CONV-AOT-F32BITS-1 #16). fpext is the value-preserving widen.
                    let v = if v.get_type() == self.types.f32_type() {
                        self.builder
                            .build_float_ext(v, f64_type, "f32_widen_reg")
                            .expect("fpext f32->f64 should not fail")
                    } else {
                        v
                    };
                    if let Some(&existing_ptr) = self.alloca_registers.get(&reg) {
                        let _ = self.builder.build_store(existing_ptr, v);
                    } else {
                        // First use — create typed f64 alloca
                        let entry = self
                            .function
                            .get_first_basic_block()
                            .expect("function must have entry block");
                        let saved_block = self.builder.get_insert_block();
                        if let Some(first_instr) = entry.get_first_instruction() {
                            self.builder.position_before(&first_instr);
                        } else {
                            self.builder.position_at_end(entry);
                        }
                        let alloca = self
                            .builder
                            .build_alloca(
                                BasicTypeEnum::FloatType(f64_type),
                                &format!("r{}_f64", reg),
                            )
                            .expect("alloca should not fail");
                        if let Some(block) = saved_block {
                            self.builder.position_at_end(block);
                        }
                        self.alloca_registers.insert(reg, alloca);
                        self.alloca_register_types.insert(reg, f64_type.into());
                        let _ = self.builder.build_store(alloca, v);
                    }
                    // Mark this register as currently holding a float value
                    self.alloca_register_types
                        .insert(reg, BasicTypeEnum::FloatType(f64_type));
                    return;
                }
                BasicValueEnum::StructValue(sv) => {
                    // In alloca mode all registers are i64. Structs (e.g., CBGR refs,
                    // unit type) must be coerced:
                    //  - Empty struct (unit): store 0
                    //  - Non-empty struct: spill to a stack alloca and store the
                    //  alloca pointer as i64 so downstream code can recover it
                    //  via inttoptr.
                    let field_count = sv.get_type().count_fields();
                    if field_count == 0 {
                        i64_ty.const_zero().into()
                    } else {
                        // Spill struct to stack, store pointer as i64.
                        // Mark as struct register so ListPush can heap-copy.
                        self.reg_types.set(
                            reg,
                            RegisterType::Struct {
                                type_name: "unknown".to_string(),
                                size: field_count,
                            },
                        );
                        self.struct_register_sizes.insert(reg, field_count);
                        let struct_ty: BasicTypeEnum = sv.get_type().into();
                        let struct_alloca = self
                            .builder
                            .build_alloca(struct_ty, &format!("r{}_struct_spill", reg))
                            .expect("struct alloca should not fail");
                        let _ = self.builder.build_store(struct_alloca, sv);
                        self.builder
                            .build_ptr_to_int(struct_alloca, i64_ty, &format!("r{}_s2i", reg))
                            .expect("ptrtoint should not fail")
                            .into()
                    }
                }
                // Array, Vector — store zero as fallback (these should be rare in
                // alloca mode; concrete lowerings handle them via stack slots)
                _ => i64_ty.const_zero().into(),
            };

            if let Some(&existing_ptr) = self.alloca_registers.get(&reg) {
                // **Type-conflict guard** (#96): if the existing alloca is
                // typed (ptr/f64), don't store an i64 into it raw — that
                // produces mixed-type stores which prevent mem2reg/SROA
                // promotion and crash SimplifyCFG downstream.
                //
                // Instead: keep the alloca's declared type stable.  For
                // a previously-ptr alloca, coerce i64 → ptr via inttoptr.
                // For a previously-f64 alloca, coerce i64 → bitcast.
                // The corresponding load_register reads the alloca's
                // declared type, then coerces as needed for the consumer.
                let existing_ty = self
                    .alloca_register_types
                    .get(&reg)
                    .copied()
                    .unwrap_or(BasicTypeEnum::IntType(i64_ty));
                match existing_ty {
                    BasicTypeEnum::PointerType(_ptr_ty) => {
                        // The alloca observation must cover the entire
                        // lifetime of a reused call slot. Do not let the
                        // pointer-to-word repair below split that proof.
                        if self.array_storage.copy_slots.iter().any(|(_, slot)| slot.0 == reg) {
                            self.register_write_error = Some(LlvmLoweringError::UnprovenArrayStorage(
                                format!("{} at VBC instruction {}: replacement of checked call slot r{reg}",
                                    self.function_name(), self.current_vbc_instr_idx()).into(),
                            ));
                            return;
                        }
                        // The register previously held a POINTER (a variant /
                        // heap object / list / text) but is now being reused
                        // for a genuine i64 SCALAR — e.g. an `Int` return
                        // value flowing into the same VBC register that just
                        // held an inline-constructed variant argument
                        // (`CALL r0, f [r2]` reuses r0 = the variant slot).
                        //
                        // The previous code inttoptr'd the i64 into the ptr
                        // alloca and KEPT the ptr declared type. That made
                        // every downstream consumer LOAD the scalar as a
                        // pointer and mishandle it: an `Int` return formatted
                        // in an f-string (`f"{f(Variant(x))}"`) was treated as
                        // a heap Text pointer → `verum_text_concat(99)` →
                        // SIGSEGV. (The Float and default arms below correctly
                        // RESET the register to i64; only this arm didn't —
                        // the asymmetry was the bug.)
                        //
                        // Fix — RECREATE a fresh i64 alloca for the scalar era
                        // and store the i64 directly. The old ptr alloca keeps
                        // ONLY ptr stores and the new i64 alloca keeps ONLY
                        // i64 stores, so BOTH stay mem2reg-promotable (no
                        // mixed-type stores → no #96 SimplifyCFG SIGBUS, which
                        // is exactly why the old code coerced instead of
                        // re-typing in place). Consumers now load the scalar
                        // as i64 and treat it as the Int it is. Subsequent
                        // i64 stores see the i64 type and hit the `_` arm
                        // (no repeated recreation).
                        let entry = self
                            .function
                            .get_first_basic_block()
                            .expect("function must have entry block");
                        let saved_block = self.builder.get_insert_block();
                        if let Some(first_instr) = entry.get_first_instruction() {
                            self.builder.position_before(&first_instr);
                        } else {
                            self.builder.position_at_end(entry);
                        }
                        let fresh = self
                            .builder
                            .build_alloca(
                                BasicTypeEnum::IntType(i64_ty),
                                &format!("r{}_i64", reg),
                            )
                            .expect("alloca should not fail");
                        if let Some(block) = saved_block {
                            self.builder.position_at_end(block);
                        }
                        self.alloca_registers.insert(reg, fresh);
                        self.alloca_register_types.insert(reg, i64_ty.into());
                        let _ = self.builder.build_store(fresh, i64_value);
                    }
                    BasicTypeEnum::FloatType(_) => {
                        // Existing alloca is `alloca double`.  i64-into-f64
                        // is a bitcast.  This case is rare (VBC keeps int
                        // and float registers distinct via different
                        // descriptor types) but defend anyway.
                        let _ = self.builder.build_store(existing_ptr, i64_value);
                        self.alloca_register_types.insert(reg, i64_ty.into());
                    }
                    _ => {
                        let _ = self.builder.build_store(existing_ptr, i64_value);
                        self.alloca_register_types.insert(reg, i64_ty.into());
                    }
                }
            } else {
                // First use of this register — create i64 alloca in entry block
                let entry = self
                    .function
                    .get_first_basic_block()
                    .expect("function must have entry block");
                let saved_block = self.builder.get_insert_block();

                if let Some(first_instr) = entry.get_first_instruction() {
                    self.builder.position_before(&first_instr);
                } else {
                    self.builder.position_at_end(entry);
                }

                let alloca = self
                    .builder
                    .build_alloca(BasicTypeEnum::IntType(i64_ty), &format!("r{}_slot", reg))
                    .expect("alloca should not fail");

                if let Some(block) = saved_block {
                    self.builder.position_at_end(block);
                }

                self.alloca_registers.insert(reg, alloca);
                self.alloca_register_types.insert(reg, i64_ty.into());
                let _ = self.builder.build_store(alloca, i64_value);
            }
        } else {
            self.registers.insert(reg, value);
        }
    }

    /// Allocate a stack slot for a mutable register.
    pub fn alloc_register_slot(
        &mut self,
        reg: u16,
        ty: verum_llvm::types::BasicTypeEnum<'ctx>,
        name: &str,
    ) -> Result<PointerValue<'ctx>> {
        let slot = self
            .builder
            .build_alloca(ty, name)
            .or_llvm_err()?;

        self.register_slots.insert(reg, slot);
        Ok(slot)
    }

    /// Get a register's stack slot.
    pub fn get_register_slot(&self, reg: u16) -> Option<PointerValue<'ctx>> {
        self.register_slots.get(&reg).copied()
    }

    /// Get the alloca pointer for a register in alloca mode.
    /// Returns the alloca address where the register's value is stored.
    pub fn get_alloca_ptr(&self, reg: u16) -> Option<PointerValue<'ctx>> {
        self.alloca_registers.get(&reg).copied()
    }

    /// Load a value from a register's stack slot.
    pub fn load_register(
        &self,
        reg: u16,
        ty: verum_llvm::types::BasicTypeEnum<'ctx>,
    ) -> Result<BasicValueEnum<'ctx>> {
        let slot = self
            .register_slots
            .get(&reg)
            .ok_or_else(|| LlvmLoweringError::InvalidRegister(reg))?;

        self.builder
            .build_load(ty, *slot, &format!("r{}", reg))
            .or_llvm_err()
    }

    /// Store a value to a register's stack slot.
    pub fn store_register(&self, reg: u16, value: BasicValueEnum<'ctx>) -> Result<()> {
        let slot = self
            .register_slots
            .get(&reg)
            .ok_or_else(|| LlvmLoweringError::InvalidRegister(reg))?;

        self.builder
            .build_store(*slot, value)
            .or_llvm_err()?;

        Ok(())
    }

    // ========================================================================
    // Basic Block Management
    // ========================================================================

    /// Create a basic block.
    pub fn create_block(&mut self, index: u32, name: &str) -> BasicBlock<'ctx> {
        let context = self.types.context();
        let block = context.append_basic_block(self.function, name);
        self.blocks.insert(index, block);
        block
    }

    /// Get a basic block by index.
    pub fn get_block(&self, index: u32) -> Result<BasicBlock<'ctx>> {
        self.blocks
            .get(&index)
            .copied()
            .ok_or_else(|| LlvmLoweringError::MissingBlock(format!("block_{}", index).into()))
    }

    /// Position the builder at the end of a block.
    pub fn position_at_end(&self, block: BasicBlock<'ctx>) {
        self.builder.position_at_end(block);
    }

    /// Get the entry block of the function.
    pub fn entry_block(&self) -> Option<BasicBlock<'ctx>> {
        self.function.get_first_basic_block()
    }

    /// Check if the current block has a terminator.
    pub fn current_block_has_terminator(&self) -> bool {
        self.builder
            .get_insert_block()
            .map(|b| b.get_terminator().is_some())
            .unwrap_or(false)
    }

    // ========================================================================
    // Exception Handling
    // ========================================================================

    /// Push an exception handler onto the stack.
    ///
    /// Called by TryBegin to set up structured exception handling.
    pub fn push_exception_handler(&mut self, handler: ExceptionHandler<'ctx>) {
        self.exception_handlers.push(handler);
    }

    /// Pop an exception handler from the stack.
    ///
    /// Called by TryEnd when leaving a try block normally.
    pub fn pop_exception_handler(&mut self) -> Option<ExceptionHandler<'ctx>> {
        self.exception_handlers.pop()
    }

    /// Get the current exception handler (if any).
    pub fn current_exception_handler(&self) -> Option<&ExceptionHandler<'ctx>> {
        self.exception_handlers.last()
    }

    /// Check if there's an active exception handler.
    pub fn has_exception_handler(&self) -> bool {
        !self.exception_handlers.is_empty()
    }

    // THE EXCEPTION-VALUE SLOT FAMILY WAS DELETED HERE (T1221).
    //
    // `get_or_create_exception_slot`, `store_exception_value`,
    // `load_exception_value` and `clear_exception_value` — plus the
    // `exception_value_slot` field — had ZERO callers between them: the
    // family was reachable only from itself.
    //
    // It is a superseded design, not a gap. Tier 1 carries an exception
    // through the RUNTIME, not through an alloca: `lower_throw` calls
    // `verum_exception_throw`, `lower_get_exception` calls
    // `verum_exception_get`, and the handler pop calls
    // `verum_exception_pop`. A stack slot in the lowering context has no
    // part in that and never did.
    //
    // Kept as a comment rather than a silent deletion because the next
    // reader searching for "where does the exception value live" should
    // find the answer here instead of the shape of a second mechanism.
}

/// Statistics for function lowering.
#[derive(Debug, Default, Clone)]
pub struct FunctionStats {
    /// Number of instructions lowered.
    pub instructions: usize,
    /// Number of registers used.
    pub registers_used: usize,
    /// Number of basic blocks.
    pub basic_blocks: usize,
    /// Number of CBGR operations.
    pub cbgr_ops: usize,
    /// CBGR tier distribution.
    pub tier_distribution: TierDistribution,
}

/// CBGR tier distribution.
#[derive(Debug, Default, Clone)]
pub struct TierDistribution {
    /// Tier 0 references.
    pub tier0: usize,
    /// Tier 1 references.
    pub tier1: usize,
    /// Tier 2 references.
    pub tier2: usize,
}

impl TierDistribution {
    /// Get the total number of references.
    pub fn total(&self) -> usize {
        self.tier0 + self.tier1 + self.tier2
    }

    /// Calculate the elimination rate (Tier 1 + Tier 2 / Total).
    pub fn elimination_rate(&self) -> f64 {
        let total = self.total();
        if total == 0 {
            0.0
        } else {
            (self.tier1 + self.tier2) as f64 / total as f64
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_reference_info_local() {
        let info = ReferenceInfo::local();
        assert!(info.can_use_tier1());
        assert!(info.is_no_escape);
        assert!(!info.escapes_to_heap);
        assert!(!info.returned);
        assert_eq!(info.source, ReferenceSource::LocalAlloca);
    }

    #[test]
    fn test_reference_info_parameter() {
        let info = ReferenceInfo::parameter();
        assert!(!info.can_use_tier1());
        assert!(!info.is_no_escape);
        assert_eq!(info.source, ReferenceSource::Parameter);
    }

    #[test]
    fn test_reference_info_unknown() {
        let info = ReferenceInfo::unknown();
        assert!(!info.can_use_tier1());
        assert!(!info.is_no_escape);
        assert_eq!(info.source, ReferenceSource::Unknown);
    }

    #[test]
    fn test_reference_info_heap_escape() {
        let mut info = ReferenceInfo::local();
        assert!(info.can_use_tier1());

        info.mark_heap_escape();
        assert!(!info.can_use_tier1());
        assert!(info.escapes_to_heap);
        assert!(!info.is_no_escape);
    }

    #[test]
    fn test_reference_info_returned() {
        let mut info = ReferenceInfo::local();
        assert!(info.can_use_tier1());

        info.mark_returned();
        assert!(!info.can_use_tier1());
        assert!(info.returned);
        assert!(!info.is_no_escape);
    }

    #[test]
    fn test_cbgr_elimination_stats() {
        let mut stats = CbgrEliminationStats::default();
        assert_eq!(stats.total_ref_ops, 0);
        assert_eq!(stats.elimination_rate(), 0.0);

        // Record safe reference
        stats.record_ref_op(true);
        assert_eq!(stats.total_ref_ops, 1);
        assert_eq!(stats.proven_safe, 1);
        assert_eq!(stats.runtime_checks, 0);
        assert_eq!(stats.estimated_savings_ns, 15);
        assert_eq!(stats.elimination_rate(), 1.0);

        // Record unsafe reference
        stats.record_ref_op(false);
        assert_eq!(stats.total_ref_ops, 2);
        assert_eq!(stats.proven_safe, 1);
        assert_eq!(stats.runtime_checks, 1);
        assert_eq!(stats.elimination_rate(), 0.5);
    }

    #[test]
    fn test_tier_distribution() {
        let mut dist = TierDistribution::default();
        assert_eq!(dist.total(), 0);
        assert_eq!(dist.elimination_rate(), 0.0);

        dist.tier0 = 5;
        dist.tier1 = 3;
        dist.tier2 = 2;
        assert_eq!(dist.total(), 10);
        assert_eq!(dist.elimination_rate(), 0.5); // (3+2) / 10 = 0.5
    }

    #[test]
    fn meta_pin_reference_source_round_trip_and_no_escape_default_partition() {
        assert_eq!(ReferenceSource::ALL.len(), 4);
        for v in ReferenceSource::ALL {
            let s = v.as_str();
            assert_eq!(
                ReferenceSource::from_str(s),
                Some(*v),
                "ReferenceSource::{:?}: '{}' round-trip",
                v,
                s
            );
        }
        // is_no_escape_default partition: LocalAlloca is the only
        // source that defaults to no-escape (matches `ReferenceInfo::
        // local`); the rest are conservatively escaping.
        let no_escape_count = ReferenceSource::ALL
            .iter()
            .filter(|v| v.is_no_escape_default())
            .count();
        assert_eq!(no_escape_count, 1);
        assert!(ReferenceSource::LocalAlloca.is_no_escape_default());
        assert!(!ReferenceSource::Parameter.is_no_escape_default());
        assert!(!ReferenceSource::HeapLoad.is_no_escape_default());
        assert!(!ReferenceSource::Unknown.is_no_escape_default());
        // Cross-pin: the per-source default agrees with the
        // legacy constructors. `ReferenceInfo::local()` constructs
        // LocalAlloca with `is_no_escape: true`; the other
        // constructors set `is_no_escape: false`.
        assert_eq!(
            ReferenceInfo::local().is_no_escape,
            ReferenceSource::LocalAlloca.is_no_escape_default()
        );
        assert_eq!(
            ReferenceInfo::parameter().is_no_escape,
            ReferenceSource::Parameter.is_no_escape_default()
        );
        assert_eq!(
            ReferenceInfo::unknown().is_no_escape,
            ReferenceSource::Unknown.is_no_escape_default()
        );
        // Wire-form spot pin: HeapLoad uses snake_case despite the
        // CamelCase variant name (matches the rest of the codebase
        // serde rename convention).
        assert_eq!(ReferenceSource::HeapLoad.as_str(), "heap_load");
        assert_eq!(ReferenceSource::LocalAlloca.as_str(), "local_alloca");
    }
}

/// T1210 — walk a `CtxProvide`'s value register back to the `New` that built
/// it and name that type.
///
/// The arms say, for each instruction, whether it can define the register we
/// are tracking; one this list does not know is a BARRIER and ends the walk
/// with `None`. That asymmetry is deliberate and was learned the hard way on
/// T1260: a walk whose unknown-instruction case is "keep going" can cross a
/// definition it cannot see and name the wrong type, and a wrong receiver
/// type reads a scalar as a heap pointer.
fn provider_type_name(
    m: &verum_vbc::VbcModule,
    instrs: &[verum_vbc::Instruction],
    provide_idx: usize,
    value_reg: u16,
) -> Option<String> {
    use verum_vbc::Instruction as I;
    let mut r = value_reg;
    for prev in instrs[..provide_idx].iter().rev() {
        match prev {
            I::Mov { dst, src } if dst.0 == r => r = src.0,
            I::New { dst, type_id, .. } if dst.0 == r => {
                return m.get_type_name(verum_vbc::types::TypeId(*type_id));
            }
            I::MakeVariantTyped { dst, type_id, .. } if dst.0 == r => {
                return m.get_type_name(verum_vbc::types::TypeId(*type_id));
            }
            // Known instructions that cannot define `r` here — walk on.
            I::Mov { .. } | I::New { .. } | I::MakeVariantTyped { .. } => {}
            I::LoadI { dst, .. } | I::LoadK { dst, .. } | I::LoadUnit { dst } if dst.0 != r => {}
            I::SetF { .. } | I::SetVariantData { .. } | I::DropRef { .. } => {}
            // A NEIGHBOURING `provide` is not a definition of anything. Two
            // contexts provided in one function put a `CtxProvide` between the
            // second one's value and the `New` that built it — measured on
            // `docs/by-example/16-context-system`, where `Logger` (the first
            // provide) resolved and `Database` (the second) did not, for no
            // other reason than this barrier.
            I::CtxProvide { .. }
            | I::CtxEnd
            | I::DebugPrint { .. }
            | I::Jmp { .. }
            | I::JmpNot { .. } => {}
            _ => break,
        }
    }
    None
}
