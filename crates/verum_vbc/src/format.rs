//! VBC binary format definitions.
//!
//! This module defines the binary format for VBC files, including:
//! - Magic number and version
//! - Header structure (see [`HEADER_SIZE`])
//! - Section layout
//! - Compression support
//!
//! Each `*_VERSION` constant gives the minimum minor version for the
//! corresponding feature of the VBC 2 format.

use bitflags::bitflags;
use serde::{Deserialize, Serialize};

/// Magic number for VBC files: "VBC1" in ASCII.
pub const MAGIC: [u8; 4] = [0x56, 0x42, 0x43, 0x31]; // "VBC1"

/// Current major version of VBC format.
/// Version 2: Opcode reorganization - breaks compatibility with v1 bytecode.
pub const VERSION_MAJOR: u16 = 2;

/// Current minor version of VBC format.
/// Version 2.1: additive `TypeRef::AssociatedProjection` variant (0x09 in the
/// bytecode wire format, 0x0A in the archive wire format) — preserves
/// associated-type projections (`F.Output`) across serialization.  Additive:
/// old readers reject the new tag, new readers accept all 2.0 archives.
/// Version 2.2: additive `FunctionDescriptor.register_type_hints` — trailing
/// per-descriptor register→owner-type table (varint count + [u16 reg, u32
/// stringid]*) consumed only by the AOT reg_types pass.  Gated on minor >= 2
/// in the deserializer (a variable-length trailing field can't ride the
/// `offset < data.len()` heuristic the fixed intrinsic_name/is_const fields
/// use).  Reader/data quadrants: old-reader/new-data → clean reject via
/// `is_version_compatible` (2 > VERSION_MINOR); new-reader/old-data (minor <=1)
/// → skip, hints default empty; new/new → preserved; old/old → unaffected.
/// Version 2.4: additive `ProtocolImpl.associated_types` — per protocol-impl
/// varint count + [u32 name-StringId, TypeRef]* carrying the impl block's
/// `type Item = &T;` bindings (Pillar-3 increment 1 /
/// ARRAY-ITER-CONCRETIZE-1).  Gated on minor >= 4 in the deserializer;
/// pre-4 data decodes with empty bindings (the pre-carry behaviour).
/// Version 2.5: additive typed-reference opcodes `RefLocal` (0x7A) and
/// `RefObj` (0x7B) — Pillar 1 (tier-coherence-pillars.md).  The checker/VBC
/// codegen carries the referent class (stack-local scalar slot vs heap
/// object) instead of Tier-1 re-guessing it from per-register heuristic mark
/// sets.  Tier-0 executes both via the existing RefMut handler (zero
/// semantic change); Tier-1 lowers RefObj as pointer passthrough and
/// RefLocal as alloca-address.  Old readers reject 2.5 modules via
/// `is_version_compatible` (5 > VERSION_MINOR) — they cannot execute the
/// new opcodes.  Emission kill-switch: VERUM_NO_TYPED_REFS=1.
/// Version 2.6: additive `FunctionDescriptor.return_type_name` — trailing
/// fixed-size optional u32 StringId carrying the SOURCE-LEVEL rendered
/// return-type name verbatim (`Ordering`, `Maybe<Char>`,
/// `Result<(BigInt, BigInt), E>`) — RETNAME-CARRY-1.  The loader-side
/// re-derivation from the lowered TypeRef was lossy (PTR carrier →
/// "USize" → integer-shaped bindings → `Int.<method>` dispatch on record
/// receivers; Instantiated → base-only, generic args dropped).  Gated on
/// minor >= 6 in the deserializer; pre-6 data decodes as `None` and keeps
/// the legacy derivation.
/// Version 2.8: additive `TypeRef::ConstValue(i64)` variant (0x0A in the
/// bytecode wire format, 0x0B in the archive wire format) —
/// CONST-GENERIC-VALUE-CARRY-1 (task #19).  Carries a const-generic
/// instantiation's VALUE (`StackAllocator<256>` → ConstValue(256))
/// through CallG type_args / witness sidecars so method bodies resolve
/// const params (`SIZE`) at Tier-0 via the #44-B generic-witness channel.
/// Additive: old readers reject the new tag via `is_version_compatible`,
/// new readers accept all 2.x archives.
/// Version 2.9: additive `TypeDescriptor.alias_target_name` (trailing,
/// version-gated `Option<StringId>`) — ALIAS-TARGET-NAME-CARRY (T0533).
/// A cross-module alias target (`core/io/mod.vr`'s `type IoError is
/// StreamError;`, StreamError declared in `core/io/protocols.vr`) that
/// codegen cannot resolve to a local `TypeId` collapses to
/// `TypeRef::Concrete(TypeId::PTR)` and loses its identity; this field
/// preserves the source-verbatim name so `archive_metadata` renders the
/// real name instead of the fresh-var `__opaque_type_<PTR>` placeholder.
/// Version 2.10: additive `ParamDescriptor.type_name` — PARAMNAME-CARRY
/// (T0701), the param twin of RETNAME-CARRY (2.6) and the field carry
/// (2.9).  Trailing self-describing section per function descriptor
/// (varint count + one optional StringId per param), gated on minor
/// >= 10.  Preserves the DECLARED param spelling that the lowered
/// TypeRef erases in two ways: `Self`/cross-module types collapse to
/// the PTR sentinel, and fn-bounded generics (`f: F`) are expanded to
/// their structural fn-shape — so a return naming `F`
/// (`-> MappedIter<Self, F>`) kept forever-free type variables and
/// every un-annotated iterator-adapter binding failed E404.
/// Version 2.12: additive `TypeDescriptor.origin_module` (trailing,
/// version-gated `Option<StringId>`) — TYPE-ORIGIN-MODULE carry
/// (T0555). Archive entries are DIRECTORY modules; a type declared in
/// a file submodule (`...native.ext.hooks`) previously reached
/// `archive_metadata` carrying only the entry path (`...native.ext`),
/// so the file submodule reported no types of its own and mounts of
/// its payload-variant constructors died E401. This field preserves
/// the declaring file submodule's dotted path; `None` = declared at
/// the entry's own top level (single-file modules, user code).
/// Version 2.13: additive `FunctionDescriptor.origin_module` (trailing,
/// version-gated `Option<StringId>`) — FN-ORIGIN-MODULE carry, the
/// free-function twin of 2.12.  v2.12 fixed the type namespace only, so
/// `pipeline/loading.rs` published a type on both the entry path and its
/// declaring file submodule while a FUNCTION reached the synthesized
/// export table under the entry path alone.  `core.base.iterator` was
/// therefore published with its 21 types and NONE of its 13 functions —
/// and since a glob mount ENUMERATES that table (a named mount looks up
/// by name and has a metadata rescue the enumeration can never reach),
/// `mount core.prelude.*; range(0, 3)` died E100 for every free function
/// the prelude re-exports through a glob.  The type namespace hid the
/// same hole behind `ensure_stdlib_type_loaded`; the value namespace has
/// no lookup-on-miss, so there the hole was fatal.
/// Version 2.16 carries declared explicit generic parameter IDs in each
/// function descriptor. The trailing count is read only at minor >= 16; old
/// archives have no declaration-owned explicit slot facts.
/// Version 2.17 adds typed layout queries and the trailing optional
/// `TypeDescriptor.declared_layout` fact. Older descriptors remain unknown;
/// new readers do not substitute object-slot extent for an absent declaration.
/// Version 2.18 carries declaration resource discipline and semantic field types.
/// Version 2.19 adds the List storage-stride query; old readers refuse it.
/// Version 2.20 carries bounded, body/signature/use-sealed value-use receipts.
/// Version 2.21 adds checked container-owned List read/write/move operations.
/// The 2.20 function tail remains present; older readers must reject these opcodes.
/// Version 2.22 adds owner-preserving, failure-atomic List storage resize.
/// Version 2.23 carries optional declaration-owned semantic formal parameters.
/// Version 2.24 gives function flag bit 3 declaration-owned body provenance.
/// Earlier descriptors leave body presence unknown even when they contain RetV.
/// Version 2.25 carries complete optional field declaration visibility.
/// Legacy coarse flags cannot authorize access when that policy is absent.
/// Version 2.26 adds TypeResource, preserving generic ownership declarations.
/// Version 2.27 retains declaration-owned semantic function results.
/// Version 2.28 retains checked closure environment declarations.
/// Version 2.29 adds declaration-owned typed destruction, including sum payloads.
/// Version 2.30 retains declaration-owned function universe signatures.
/// Version 2.31 retains typed nominal declarations independently of ABI types.
// 2.32 carries declaration-owned lexical type bindings in the extensions.
/// Version 2.33 preserves protocol method dispatch facts.
/// Version 2.34 carries caller declarations at generic receiver calls.
/// Version 2.35 gives rank-2 binders explicit scoped encoding. Earlier rank-2
/// tags are rejected: their local and enclosing parameter IDs were ambiguous.
/// Version 2.36 retains declaration-bound record field projections explicitly.
/// Minor 37 preserves associated family bounds as typed AST bounds.
/// Minor 38 preserves applied associated projection arguments and qualifiers.
/// Minor 39 preserves the yielding property of eager callable types.
/// Minor 40 retains declaration-owned associated-family implementations.
/// Every concrete protocol implementation retains its exact source declaration.
/// Protocol descriptors' super-protocol edges remain edges, not implementations.
// v2.43: callable source name and typed lexical-parent identity.
// v2.44: distinguish structural slice method owners from nominal records.
// v2.45: typed scalar references distinguish managed slots from native storage.
// v2.46: declaration-owned signedness queries return a Bool.
// v2.47: EXT_PANIC_VALUE carries a runtime Text operand.
// v2.48: closed sequence values in generic witness vectors.
// v2.49: SysExtended.LinuxSignalWatch (operation, dst, operand).
// v2.50: native aggregate layouts retain ARRAY carriers for inline fixed arrays.
// v2.51: typed, target-bound atomic and CPU-feature queries.
/// Minor 52 adds the declared storage-bit-count layout query.
/// Minor 53 carries complete type identity queries.
/// Minor 54 carries declaration-owned names and destruction-plan queries.
/// Minor 55 carries scoped existential protocol witnesses.
/// Minor 56 adds failure-atomic retain of a declared shallow handle.
/// Minor 57 adds declaration-owned copying of nested values.
// v2.58: versioned complete source-definition identity for strict body replay.
// v2.59: declaration-owned finite numeric bounds after witness substitution.
// v2.60: emitted-body owned-value-parameter calling convention.
// v2.61: explicit generated closure environment ABI, independent of its name.
// v2.62: offset zero is the empty string identity, never a real spelling.
// Ambiguous pre-release string tables require regeneration, not guessed remaps.
/// VBC 2.63 carries an explicit owned immutable closure-environment producer.
/// Older capture declarations alone do not establish environment ownership.
// v2.64: source declarations distinguish directional Callable bounds (':')
// from exact Equality predicates ('='), including nominal and impl headers.
// Generic-where Value payloads from older parsers cannot prove whether their
// source was a value predicate or an incorrectly classified type equation.
// v2.65: handlers may discard or forward a pending exception at its producer's
// ownership boundary without publishing the exception as a raw register value.
// v2.66 adds declared process argument operations to SysExtended.
/// VBC 2.67 adds ListStorageEmptyLike to MemExtended.
/// VBC 2.68 distinguishes an owned record transfer from a legacy raw write.
/// VBC 2.69 carries the actual ordering and scope of a dynamic fence.
/// VBC 2.70 distinguishes an indexed writable place from a legacy element view.
/// VBC 2.71 adds register-addressed context slots and inherited context frames.
/// VBC 2.72 preserves raw pointer identity and access rights in dynamic context slots.
/// VBC 2.73 retains the type arguments of applied protocol implementations.
/// VBC 2.74 records the write grant of checked and unsafe reference creation.
/// VBC 2.75 retains the implementation scope of protocols with zero type parameters.
/// VBC 2.76 carries a runtime panic's source site through a typed catch.
/// VBC 2.77 carries the consumer signature on stored callable invocations.
/// VBC 2.78 carries the callee's generic arguments across deferred spawn.
/// VBC 2.79 queries the physical element format for fixed-array construction.
/// VBC 2.80 retains open implementations on their declaring protocol.
/// VBC 2.81 permits a typed cleanup sequence at a rethrowing handler entry.
/// VBC 2.82 transfers the initialized spans when resizing a Deque ring.
/// VBC 2.83 selects stack frame capture by operation identity.
/// VBC 2.84 reads a rank-one tensor's integer indices without a floating-point conversion.
/// VBC 2.85 erases the initialized bytes of owned Text using its storage receipt.
/// VBC 2.86 records the native scalar storage of a register borrowed as a pointer.
/// VBC 2.87 borrows persistent storage independently of an executing call frame.
/// VBC 2.88 reads rank, dtype, extents and signed strides from issued tensor storage.
/// VBC 2.89 carries the exact inherent method declarations installed by a structural provider.
/// VBC 2.90 carries distinct managed and foreign byte offsets in a record field address.
/// VBC 2.91 carries the checked result origins required of bounded shared receiver methods.
/// VBC 2.92 uses declared scalar types to read and write fields in external records.
/// VBC 2.93 carries the storage conditions for a reusable callable result.
/// VBC 2.94 conditionally releases an environment-free function from its owning Heap slot.
/// VBC 2.96 checks forwarded consuming methods with ordinary operands.
/// VBC 2.97 preserves the whole applied receiver of a consuming result obligation.
/// VBC 2.98 instantiates the declared signature of an indirect call in its caller's frame.
/// VBC 2.99 retains the checked lifetime obligation of a mapper's ordinary
/// borrowed argument separately from loans in that mapper's environment.
/// VBC 2.100 computes RFC 7748 X25519 from fixed octet operands.
/// VBC 2.101 carries the selected borrowed methods whose results an owned parameter supplies.
/// VBC 2.102 records selected result requirements on an associated member of a consumed receiver.
/// VBC 2.103 retains selected borrowed operations of inherent static method inputs.
/// VBC 2.104 retains borrowed-input requirements of a selected protocol implementation.
/// VBC 2.105 preserves checked calls on receiver fields in implementation headers.
/// VBC 2.106 preserves the selected future polled for an awaited parameter.
/// VBC 2.107 returns the tangent of an explicit primal output in a forward scope.
/// VBC 2.108 records consuming calls on the selected implementation receiver.
/// VBC 2.109 retains the selected poll of a future supplied by a factory.
/// VBC 2.110 preserves the input loan condition for a callback result retained inside a declaration.
/// VBC 2.111 carries the selected static factory of a consuming method.
/// VBC 2.112 admits a lexical nursery joining its children before rethrowing the original exception.
/// VBC 2.113 destroys erased Heap values with their allocating declaration.
/// VBC 2.114 carries checked write bounds for unary mutable receiver methods.
/// VBC 2.115 records the checked origins retained by a selected shared receiver method.
/// VBC 2.116 checks borrowed calls through exclusive references stored in fields.
/// VBC 2.117 records borrow checks for consuming defaults with closed results.
/// VBC 2.122 carries checked F64/Complex128 tensor component conversions.
/// VBC 2.125 records second derivatives of scalar callbacks over Float coordinates.
/// VBC 2.126 retains builtin arguments of a checked receiver application.
/// VBC 2.127 checks captured callback environments together with their borrowed arguments.
/// VBC 2.129 retains scoped value inputs in first-class function types.
/// VBC 2.130 retains explicit purity contracts on first-class functions.
/// VBC 2.131 checks scoped parameter borrows on declarations and overrides.
/// VBC 2.133 retains named inputs in tuple declarations.
/// VBC 2.134 enforces storage requirements on values returned by pure callbacks.
/// VBC 2.135 records checked purity after resolving projected writes.
/// VBC 2.136 adds synchronous traps, explicit assumptions and register prefetch hints.
/// VBC 2.137 adds signed and unsigned atomic extrema, NAND and declared RMW cell formats.
/// VBC 2.138 adds structural method catalogues for function receivers.
/// VBC 2.139 carries both declared types of an equal-width scalar reinterpretation.
/// VBC 2.140 retains the declared floating operand for exp10 and remquo.
/// VBC 2.141 adds TimeExtended.Rdtscp with one tuple destination.
/// VBC 2.142 distinguishes unaligned owned record transfers on the wire.
/// VBC 2.143 adds scalar-width volatile block transfers.
/// VBC 2.144 permits dictionary references in large lexical type environments.
/// VBC 2.145 preserves the issuing type of a Shared payload through erasure.
/// VBC 2.146 registers readable and writable descriptor waits under SysExtended.
/// VBC 2.147 carries a fixed-width declaration on checked and saturating integer operations.
/// VBC 2.148 distinguishes a present context word of zero from a cleared raw pointer.
/// VBC 2.149 carries the declared storage type on zeroed/uninit memory initialization.
/// VBC 2.150 carries checked shared-receiver collection mapper and payload-only input summaries.
/// VBC 2.151 adds checked empty-face graph formation and projection under CubicalExtended.
/// VBC 2.152 adds resettable instruction observations under SysExtended.
/// VBC 2.153 adds checked module disassembly and borrowed CPU tensor addresses.
/// VBC 2.154 gives reference counters a dedicated three-word snapshot operation.
/// VBC 2.155 carries the exclusive GPU partition on each function descriptor.
/// VBC 2.156 defines the shared function signature table. Earlier descriptors
/// have a different layout and must be rebuilt before any table is read.
/// VBC 2.157 uses the bounded binary source implementation envelope.
/// VBC 2.158 adds the synchronous FxHashBytes instruction over borrowed bytes.
/// VBC 2.159 adds checked Text append into reserved storage.
/// VBC 2.160 adds checked byte-range search (`BytesFindByte`) and comparison (`BytesCmp`).
/// VBC 2.161 adds checked contiguous cross-List transfer (`ListStorageTransfer`, T6610).
/// VBC 2.162 adds checked Map hash-table probe (`MapProbeHash`, T6610).
/// VBC 2.164 adds checked Text split and FxHash operations (`TextExtended`, T6610).
/// VBC 2.165 adds checked Text equality and lexicographic comparison (`TextExtended`, T6610).
/// VBC 2.166 adds checked scalar List bulk-fill (`MemExtended.ListFill`, T6610).
/// VBC 2.167 adds direct Map probe-with-key (`MapProbeKey`), trivial-value read
/// (`MapReadValue`), and direct slot value replacement (`MapReplaceValue`) (T6999).
pub const VERSION_MINOR: u16 = 167;

pub(crate) const fn is_current_version(major: u16, minor: u16) -> bool {
    major == VERSION_MAJOR && minor == VERSION_MINOR
}

/// First version with MemExtended.MapProbeKey / MapReadValue / MapReplaceValue (T6999).
pub const MAP_DIRECT_OPS_VERSION: u16 = 167;
/// First version with MemExtended.ListFill (T6610).
pub const LIST_FILL_VERSION: u16 = 166;
/// First version with TextExtended.Eq and TextExtended.Cmp (T6610).
pub const TEXT_EQ_CMP_OPS_VERSION: u16 = 165;
/// First version with TextExtended.Split and TextExtended.FxHash (T6610).
pub const TEXT_SPLIT_HASH_OPS_VERSION: u16 = 164;
/// First version with TextExtended.Slice, HasPrefix, HasSuffix, and Trim (T6602).
pub const TEXT_SLICE_OPS_VERSION: u16 = 163;
/// First version with MemExtended.MapProbeHash (T6610).
pub const MAP_PROBE_HASH_VERSION: u16 = 162;
/// First version with MemExtended.ListStorageTransfer (T6610).
pub const LIST_STORAGE_TRANSFER_VERSION: u16 = 161;
/// First version with MemExtended.BytesFindByte and MemExtended.BytesCmp (T6609).
pub const BYTES_SPAN_OPS_VERSION: u16 = 160;
/// First version with TextExtended.AppendReserved.
pub const TEXT_APPEND_RESERVED_VERSION: u16 = 159;
/// First version that assigns the high function flag to `@device(gpu)`.
pub const GPU_ONLY_FUNCTION_VERSION: u16 = 155;
pub(crate) const FUNCTION_GPU_ONLY: u8 = 0x80;
/// First wire version with the typed CBGR_GET_STATS operand contract.
pub const CBGR_STATS_VERSION: u16 = 154;
/// First version supporting borrowed tensor address queries.
pub const TENSOR_ADDRESS_VERSION: u16 = 153;
/// First version supporting DEBUG_DISASSEMBLE.
pub const DISASSEMBLY_VERSION: u16 = 153;
/// First revision with instruction counts independent of execution budgets.
pub const INSTRUCTION_COUNTER_VERSION: u16 = 152;
/// First revision with the GlueEmpty and Unglue operations.
pub const CUBICAL_GLUE_VERSION: u16 = 151;
/// Checked shared-receiver collection mapper and payload-only input contracts.
pub const SHARED_RECEIVER_MAPPERS_VERSION: u16 = 150;
/// `InitMemory` carries the storage type for both zeroed and uninitialized values.
pub const TYPED_STORAGE_INIT_VERSION: u16 = 149;
/// Dynamic context slots distinguish a stored zero word from a cleared pointer.
pub const CONTEXT_VALUE_SLOT_VERSION: u16 = 148;
/// Checked and saturating integer instructions carry the declared width and signedness.
pub const BOUNDED_INTEGER_VERSION: u16 = 147;
/// `SysExtended` can wait for a file descriptor to become readable or writable.
pub const IO_READINESS_VERSION: u16 = 146;
/// `Shared` slot initialization, extraction and destruction retain the payload type.
pub const SHARED_SLOT_VERSION: u16 = 145;
/// First minor that can read dictionary-backed declaration type bindings.
pub const INDEXED_BINDINGS_VERSION: u16 = 144;
/// Volatile block copies and fills specify the scalar access width.
pub const VOLATILE_BLOCK_VERSION: u16 = 143;
/// An owned record transfer can explicitly forgo destination alignment.
pub const UNALIGNED_RECORD_VERSION: u16 = 142;
/// `Rdtscp` writes the timestamp and auxiliary value to a single tuple destination.
pub const RDTSCP_VERSION: u16 = 141;
/// The `exp10` and `remquo` operations preserve the declared floating-point operand type.
pub const FLOAT_MATH_VERSION: u16 = 140;
/// A scalar bitcast records both source and destination types of equal width.
pub const SCALAR_BITCAST_VERSION: u16 = 139;
/// Structural method lookup can use a function type as the receiver.
pub const FUNCTION_RECEIVER_VERSION: u16 = 138;
/// Atomic read-modify-write operations carry the cell format and support extrema and NAND.
pub const DECLARED_ATOMIC_RMW_VERSION: u16 = 137;
/// The instruction stream can encode traps, assumptions and register-based prefetch hints.
pub const CONTROL_HINTS_VERSION: u16 = 136;
/// Purity evidence accounts for writes through projections after resolving their targets.
pub const CHECKED_PURE_WRITES_VERSION: u16 = 135;
/// A pure callback can impose storage requirements on the value it returns.
pub const PURE_CALLABLE_RESULTS_VERSION: u16 = 134;
/// Tuple declarations retain the names of inputs used by dependent element types.
pub const DEPENDENT_TUPLE_INPUTS_VERSION: u16 = 133;
/// A method can restrict a borrow of its receiver to the call.
pub const SCOPED_RECEIVER_VERSION: u16 = 132;
/// Declarations and overrides retain the scope restrictions on parameter borrows.
pub const SCOPED_BORROWS_VERSION: u16 = 131;
/// First-class function types preserve explicit purity requirements.
pub const PURE_CALLABLES_VERSION: u16 = 130;
/// A function type can refer to its named inputs in dependent types.
pub const DEPENDENT_CALLABLE_INPUTS_VERSION: u16 = 129;

/// Closure descriptors can bind a suffix of type parameters at invocation.
pub const RANKED_CLOSURE_VERSION: u16 = 128;
/// Callback result checks cover loans from captured values as well as borrowed arguments.
pub const CAPTURED_CALLBACK_RESULTS_VERSION: u16 = 127;
/// Checked receiver applications retain built-in types among their generic arguments.
pub const BUILTIN_RECEIVER_ARGUMENTS_VERSION: u16 = 126;
/// First version with physically tracked vector Hessian operations.
pub const VECTOR_HESSIAN_VERSION: u16 = 125;
/// VBC 2.124 carries the selected borrowed member of a temporary input.
pub const BORROWED_INPUT_APPLICATIONS_VERSION: u16 = 124;
/// First format admitting lexical gradient recording policies and their tokens.
pub const GRAD_RECORDING_GUARD_VERSION: u16 = 123;
/// First format admitting both directions of the complex component operation.
pub const COMPLEX128_COMPONENTS_VERSION: u16 = 122;
/// An owned nominal parameter may carry a type whose selected poll constrains the result.
pub const NOMINAL_AWAITED_RESULTS_VERSION: u16 = 121;
/// Authenticated Linux watch transitions to SIG_DFL and SIG_IGN.
pub const LINUX_SIGNAL_DISPOSITION_VERSION: u16 = 120;
/// A callback loan can contribute to a result nested in a tuple or nominal type.
pub const NESTED_CALLBACK_RESULTS_VERSION: u16 = 119;
/// A delegated consuming call identifies the receiver type parameter and protocol method.
pub const DELEGATED_RECEIVER_RESULTS_VERSION: u16 = 118;
/// A consuming default method records receiver borrow checks even for a closed result.
pub const CONSUMED_RECEIVER_BORROWS_VERSION: u16 = 117;
/// A method may reborrow a field holding an exclusive reference for a forwarded call.
pub const REBORROWED_FIELD_CALL_VERSION: u16 = 116;
/// A shared method distinguishes borrowing the receiver itself from returning stored loans.
pub const SHARED_RECEIVER_ORIGIN_VERSION: u16 = 115;
/// A mutable receiver method records whether its writes are bounded by the input loans.
pub const RECEIVER_WRITES_VERSION: u16 = 114;
/// `HeapSlotDrop` uses the allocating declaration to destroy the value and vacate its slot.
pub const HEAP_SLOT_DROP_VERSION: u16 = 113;
/// Minimum reader for structured nursery cleanup at a dedicated exception entry.
pub const NURSERY_UNWIND_CLEANUP_VERSION: u16 = 112;
/// A consuming method identifies the static factory that constructs its result.
pub const CONSUMED_FACTORY_RESULT_VERSION: u16 = 111;
/// The signature records input lifetime requirements for callback results kept by the callee.
pub const RETAINED_CALLBACK_RESULTS_VERSION: u16 = 110;
/// Awaiting a factory result preserves the poll requirements of the chosen future.
pub const AWAITED_FACTORY_RESULTS_VERSION: u16 = 109;
/// Checked consuming calls bound to the chosen nominal protocol implementation.
pub const IMPLEMENTATION_RECEIVER_APPLICATIONS_VERSION: u16 = 108;
/// Forward differentiation can request the tangent of a specified primal output.
pub const FORWARD_TANGENT_VERSION: u16 = 107;
/// Awaiting an owned parameter records the poll requirements after type substitution.
pub const AWAITED_PARAMETER_RESULTS_VERSION: u16 = 106;
/// A forwarded borrowed call identifies the receiver field and its sibling operands.
pub const FORWARDED_BORROWED_CALL_VERSION: u16 = 105;
/// The selected protocol implementation retains borrow requirements on its by-value inputs.
pub const IMPLEMENTATION_PARAMETER_RESULTS_VERSION: u16 = 104;
/// An inherent static method records borrowed operations on its own type parameters.
pub const STATIC_BORROWED_PARAMETER_RESULTS_VERSION: u16 = 103;
/// A consuming method records result requirements on associated members of the receiver.
pub const SOURCE_CONSUMED_RECEIVER_RESULTS_VERSION: u16 = 102;
/// An owned type parameter can supply a result through a selected borrowed method.
pub const SOURCE_BORROWED_PARAMETER_RESULTS_VERSION: u16 = 101;
/// The X25519 instruction accepts fixed-size scalar and point operands.
pub const X25519_SCALAR_MULT_VERSION: u16 = 100;
/// A mapper's borrowed input has a lifetime condition distinct from its environment loans.
pub const SOURCE_BORROWED_CALLBACK_RESULTS_VERSION: u16 = 99;
/// An indirect call instantiates the declared callable signature with the caller's type witnesses.
pub const WITNESSED_CALLABLE_SIGNATURE_VERSION: u16 = 98;
/// A consuming result requirement preserves the receiver together with its applied type arguments.
pub const SOURCE_CONSUMED_APPLICATIONS_VERSION: u16 = 97;
/// A forwarded consuming call retains ordinary arguments alongside its receiver.
pub const SOURCE_CONSUMED_CALL_ARGUMENTS_VERSION: u16 = 96;
/// A consuming method can require that its result survive destruction of the receiver.
pub const SOURCE_CONSUMED_RESULTS_VERSION: u16 = 95;
/// `HeapSlotTryReleaseCallable` vacates the slot only for a function without captures.
pub const HEAP_SLOT_CALLABLE_RELEASE_VERSION: u16 = 94;
/// A returned closure records the storage requirements of a callable it captures.
pub const SOURCE_CALLABLE_RESULTS_VERSION: u16 = 93;
/// Loads and stores of foreign record fields use the declared scalar representation.
pub const FOREIGN_SCALAR_FIELD_VERSION: u16 = 92;
/// A shared method records whether returned references can outlive the receiver slot.
pub const SOURCE_RECEIVER_RESULTS_VERSION: u16 = 91;
/// A field address carries separate offsets for managed and foreign record layouts.
pub const FOREIGN_FIELD_ADDRESS_VERSION: u16 = 90;
/// Structural context providers identify the inherent method declarations they install.
pub const STRUCTURAL_CONTEXT_METHOD_VERSION: u16 = 89;
/// A reference to static storage remains independent of the current call frame.
pub const STATIC_SLOT_REFERENCE_VERSION: u16 = 87;
/// Taking a raw pointer to a register preserves the native scalar storage format.
pub const RAW_SCALAR_PLACE_VERSION: u16 = 86;
/// Text erasure uses the storage receipt to clear the initialized bytes of owned text.
pub const TEXT_ERASURE_VERSION: u16 = 85;
/// Stack frame capture is selected by the operation's identity.
pub const BACKTRACE_FRAMES_VERSION: u16 = 83;
/// Resizing a deque copies the live spans of its ring with the first element at index zero.
pub const DEQUE_STORAGE_RESIZE_VERSION: u16 = 82;
/// A handler that rethrows can run a typed cleanup sequence on entry.
pub const TYPED_UNWIND_CLEANUP_VERSION: u16 = 81;
/// Open protocol implementations retained on the declaring protocol.
pub const OPEN_PROTOCOL_IMPLEMENTATIONS_VERSION: u16 = 80;
/// Fixed-array construction can query the physical representation of packed elements.
pub const PACKED_ARRAY_FORMAT_VERSION: u16 = 79;
/// Deferred spawn retains the callee's generic type witnesses until invocation.
pub const WITNESSED_SPAWN_VERSION: u16 = 78;
/// The expected signature travels with indirect calls across mutable storage.
pub const TYPED_CALLABLE_VERSION: u16 = 77;
/// A typed catch receives the panic's file, line and column with its message.
pub const PANIC_SITE_VERSION: u16 = 76;
/// Protocols without type parameters retain the scope of their implementations.
pub const NULLARY_IMPLEMENTATION_SCOPE_VERSION: u16 = 75;
/// Checked and unsafe reference creation explicitly records permission to write.
pub const MUTABLE_REFERENCE_TIER_VERSION: u16 = 74;
/// An applied protocol implementation retains its type arguments.
pub const PROTOCOL_IMPLEMENTATION_ARGUMENT_VERSION: u16 = 73;
/// Dynamic context slots preserve raw pointer identity and access permissions.
pub const CONTEXT_POINTER_SLOT_VERSION: u16 = 72;
/// Context slots can be addressed by register and inherited across context frames.
pub const CONTEXT_SLOT_VERSION: u16 = 71;
/// An indexed writable place is distinguished from an element view.
pub const MUTABLE_ELEMENT_PROJECTION_VERSION: u16 = 70;
/// First wire version with register-ordered thread and compiler fences.
pub const ORDERED_FENCE_VERSION: u16 = 69;
/// `PtrWriteRecord` transfers ownership of a complete record into raw storage.
pub const PTR_WRITE_RECORD_VERSION: u16 = 68;
/// `ListStorageEmptyLike` creates an empty list with the source owner's element encoding.
pub const LIST_STORAGE_EMPTY_LIKE_VERSION: u16 = 67;
/// First wire version that can discard or forward a producer-owned exception.
pub const EXCEPTION_DISPOSITION_VERSION: u16 = 65;
/// Closure creation explicitly marks ownership of an immutable capture environment.
pub const OWNED_CLOSURE_ENVIRONMENT_VERSION: u16 = 63;
/// Source signatures distinguish a directional callable bound from exact type equality.
pub const SOURCE_CONSTRAINT_CLASSIFICATION_VERSION: u16 = 64;

/// Earlier writers reserved this bit. A module-wide GPU capability or a
/// device hint does not imply that every declaration belongs to the GPU.
pub(crate) fn check_gpu_only_version(
    minor: u16,
    is_gpu_only: bool,
) -> Result<(), verum_common::Text> {
    if is_gpu_only && minor < GPU_ONLY_FUNCTION_VERSION {
        return Err(format!(
            "GPU-only function requires VBC 2.{GPU_ONLY_FUNCTION_VERSION} or later (found 2.{minor})"
        ).into());
    }
    Ok(())
}

/// Minor-version floors for sections whose presence readers gate on.  The
/// register-type-hints section has been written unconditionally since minor 2,
/// and `deserialize` skips it for any archive claiming minor <= 1 — so a writer
/// that ever declared a minor below the floor would emit the section while
/// every reader skipped it, silently dropping the hints.  Enforced at COMPILE
/// time rather than by a test, which could only catch it after the fact.
const _: () = {
    assert!(VERSION_MINOR >= GPU_ONLY_FUNCTION_VERSION);
    assert!(
        VERSION_MINOR >= 2,
        "writer emits the register-type-hints section; readers gate it on minor >= 2"
    );
};

/// Size of VBC header in bytes.
/// 4 (magic) + 2 + 2 (version) + 4 (flags) + 4 (name) +
/// 4*2 (type) + 4*2 (func) + 4*2 (const) + 4*2 (string) +
/// 4*2 (bytecode) + 4*2 (spec) + 4*2 (sourcemap) +
/// 8 (content_hash) + 8 (dep_hash) + 8 (reserved) = 96
pub const HEADER_SIZE: usize = 96;

bitflags! {
    /// VBC module flags indicating module capabilities and requirements.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
    pub struct VbcFlags: u32 {
        /// Module contains generic functions.
        const HAS_GENERICS = 0b0000_0000_0001;
        /// Module contains precompiled specializations.
        const HAS_PRECOMPILED_SPECS = 0b0000_0000_0010;
        /// Module requires CBGR runtime for memory safety.
        const NEEDS_CBGR = 0b0000_0000_0100;
        /// Module contains async functions.
        const HAS_ASYNC = 0b0000_0000_1000;
        /// Module uses the context system (dependency injection).
        const HAS_CONTEXTS = 0b0000_0001_0000;
        /// Module has refinement type checks.
        const HAS_REFINEMENTS = 0b0000_0010_0000;
        /// This is a standard library module.
        const IS_STDLIB = 0b0000_0100_0000;
        /// Module contains debug information.
        const DEBUG_INFO = 0b0000_1000_0000;
        /// Sections are compressed.
        const COMPRESSED = 0b0001_0000_0000;
        /// Module contains tensor operations.
        const HAS_TENSORS = 0b0010_0000_0000;
        /// Module contains autodiff operations.
        const HAS_AUTODIFF = 0b0100_0000_0000;
        /// Module contains GPU operations.
        const HAS_GPU = 0b1000_0000_0000;
        /// Module uses FFI (foreign function interface).
        const HAS_FFI = 0b1_0000_0000_0000;

        // ======================================================================
        // Profile Flags (V-LLSI Architecture)
        // ======================================================================

        /// Module is NOT interpretable by VBC - AOT compilation required.
        ///
        /// This flag is set for modules compiled with the Systems profile.
        /// VBC serves only as an intermediate representation for these modules.
        ///
        /// Systems profile code is NOT interpretable because:
        /// - May use raw pointers and unsafe operations
        /// - May require direct hardware access
        /// - Intended for embedded/OS kernel development
        /// - VBC is portable IR only, not execution format
        ///
        /// V-LLSI flag: Module uses features incompatible with Tier 0 interpreter
        /// (inline assembly, direct syscalls, custom linker sections). Must be AOT compiled.
        const NOT_INTERPRETABLE = 0b10_0000_0000_0000;

        /// Module was compiled with Systems profile.
        ///
        /// Systems profile enables:
        /// - Raw pointers and unsafe code
        /// - Inline assembly
        /// - No libc linking (direct syscalls)
        /// - NOT VBC-interpretable (AOT only)
        const SYSTEMS_PROFILE = 0b100_0000_0000_0000;

        /// Module is for embedded/bare-metal targets.
        ///
        /// Embedded modules have additional restrictions:
        /// - No heap allocation
        /// - No OS dependencies
        /// - No async runtime
        /// - Static CBGR only
        const EMBEDDED_TARGET = 0b1000_0000_0000_0000;

        /// Module extensions carry a verified `VBTF` (`TypedExecutionFacts`)
        /// trailing record (T6604). Backward-compatible with `v127` archives
        /// whose bit 16 is zero.
        const HAS_TYPED_FACTS = 0b1_0000_0000_0000_0000;
    }
}

impl VbcFlags {
    /// Check if this module can be interpreted by VBC.
    ///
    /// Modules with `NOT_INTERPRETABLE` flag cannot be executed by the
    /// VBC interpreter. They must be compiled to native code via AOT.
    pub fn is_interpretable(&self) -> bool {
        !self.contains(VbcFlags::NOT_INTERPRETABLE)
    }

    /// Check if this module was compiled with Systems profile.
    pub fn is_systems_profile(&self) -> bool {
        self.contains(VbcFlags::SYSTEMS_PROFILE)
    }

    /// Check if this module targets embedded/bare-metal.
    pub fn is_embedded(&self) -> bool {
        self.contains(VbcFlags::EMBEDDED_TARGET)
    }
}

/// VBC file header (64 bytes).
///
/// The header contains all metadata needed to parse the VBC file,
/// including section offsets, sizes, and validation hashes.
///
/// # Layout
///
/// | Offset | Size | Field |
/// |--------|------|-------|
/// | 0x00 | 4 | magic: "VBC1" |
/// | 0x04 | 2 | version_major |
/// | 0x06 | 2 | version_minor |
/// | 0x08 | 4 | flags |
/// | 0x0C | 4 | module_name_offset |
/// | 0x10 | 4 | type_table_offset |
/// | 0x14 | 4 | type_table_count |
/// | 0x18 | 4 | function_table_offset |
/// | 0x1C | 4 | function_table_count |
/// | 0x20 | 4 | constant_pool_offset |
/// | 0x24 | 4 | constant_pool_count |
/// | 0x28 | 4 | string_table_offset |
/// | 0x2C | 4 | string_table_size |
/// | 0x30 | 4 | bytecode_offset |
/// | 0x34 | 4 | bytecode_size |
/// | 0x38 | 4 | specialization_table_offset |
/// | 0x3C | 4 | specialization_table_count |
/// | 0x40 | 4 | source_map_offset |
/// | 0x44 | 4 | source_map_size |
/// | 0x48 | 8 | content_hash |
/// | 0x50 | 8 | dependency_hash |
/// | 0x58 | 8 | reserved |
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VbcHeader {
    /// Magic number (must be "VBC1").
    pub magic: [u8; 4],
    /// Major version number.
    pub version_major: u16,
    /// Minor version number.
    pub version_minor: u16,
    /// Module flags.
    pub flags: VbcFlags,
    /// Offset to module name in string table.
    pub module_name_offset: u32,
    /// Offset to type table section.
    pub type_table_offset: u32,
    /// Number of entries in type table.
    pub type_table_count: u32,
    /// Offset to function table section.
    pub function_table_offset: u32,
    /// Number of entries in function table.
    pub function_table_count: u32,
    /// Offset to constant pool section.
    pub constant_pool_offset: u32,
    /// Number of entries in constant pool.
    pub constant_pool_count: u32,
    /// Offset to string table section.
    pub string_table_offset: u32,
    /// Size of string table in bytes.
    pub string_table_size: u32,
    /// Offset to bytecode section.
    pub bytecode_offset: u32,
    /// Size of bytecode section in bytes.
    pub bytecode_size: u32,
    /// Offset to specialization table section.
    pub specialization_table_offset: u32,
    /// Number of entries in specialization table.
    pub specialization_table_count: u32,
    /// Offset to source map section (0 if absent).
    pub source_map_offset: u32,
    /// Size of source map section in bytes.
    pub source_map_size: u32,
    /// XXHash64 of module content (for integrity).
    pub content_hash: u64,
    /// Hash of dependencies (for invalidation).
    pub dependency_hash: u64,
    /// Offset to extensions section (0 if absent).
    /// This section contains tensor metadata and other optional data.
    pub extensions_offset: u32,
    /// Size of extensions section in bytes.
    pub extensions_size: u32,
}

impl Default for VbcHeader {
    fn default() -> Self {
        Self::new()
    }
}

impl VbcHeader {
    /// Creates a new header with default values.
    pub fn new() -> Self {
        Self {
            magic: MAGIC,
            version_major: VERSION_MAJOR,
            version_minor: VERSION_MINOR,
            flags: VbcFlags::empty(),
            module_name_offset: 0,
            type_table_offset: HEADER_SIZE as u32,
            type_table_count: 0,
            function_table_offset: HEADER_SIZE as u32,
            function_table_count: 0,
            constant_pool_offset: HEADER_SIZE as u32,
            constant_pool_count: 0,
            string_table_offset: HEADER_SIZE as u32,
            string_table_size: 0,
            bytecode_offset: HEADER_SIZE as u32,
            bytecode_size: 0,
            specialization_table_offset: 0,
            specialization_table_count: 0,
            source_map_offset: 0,
            source_map_size: 0,
            content_hash: 0,
            dependency_hash: 0,
            extensions_offset: 0,
            extensions_size: 0,
        }
    }

    /// Checks if the magic number is valid.
    pub fn is_magic_valid(&self) -> bool {
        self.magic == MAGIC
    }

    /// Serialized tables must use the current layout on both sides.
    pub fn is_version_compatible(&self) -> bool {
        is_current_version(self.version_major, self.version_minor)
    }

    /// Returns the total file size based on section offsets and sizes.
    pub fn computed_file_size(&self) -> u64 {
        let mut max = HEADER_SIZE as u64;

        // Check each section
        let sections = [
            (self.type_table_offset as u64, 0), // Size computed differently
            (
                self.function_table_offset as u64,
                0, // Size computed differently
            ),
            (
                self.constant_pool_offset as u64,
                0, // Size computed differently
            ),
            (
                self.string_table_offset as u64,
                self.string_table_size as u64,
            ),
            (self.bytecode_offset as u64, self.bytecode_size as u64),
            (self.source_map_offset as u64, self.source_map_size as u64),
        ];

        for (offset, size) in sections {
            if offset > 0 {
                let end = offset.saturating_add(size);
                max = max.max(end);
            }
        }

        max
    }
}

/// Compression algorithm for VBC sections.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum CompressionAlgorithm {
    /// No compression.
    None = 0,
    /// Zstandard compression (good ratio + fast decompression).
    Zstd = 1,
    /// LZ4 compression (faster decompression, worse ratio).
    Lz4 = 2,
}

impl TryFrom<u8> for CompressionAlgorithm {
    type Error = u8;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(CompressionAlgorithm::None),
            1 => Ok(CompressionAlgorithm::Zstd),
            2 => Ok(CompressionAlgorithm::Lz4),
            _ => Err(value),
        }
    }
}

/// Header for a compressed section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompressedSectionHeader {
    /// Uncompressed size in bytes.
    pub uncompressed_size: u32,
    /// Compression algorithm used.
    pub algorithm: CompressionAlgorithm,
}

/// Section identifier for validation and debugging.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Section {
    /// String table section.
    StringTable,
    /// Type table section.
    TypeTable,
    /// Function table section.
    FunctionTable,
    /// Constant pool section.
    ConstantPool,
    /// Bytecode section.
    Bytecode,
    /// Specialization table section.
    SpecializationTable,
    /// Source map section.
    SourceMap,
}

impl Section {
    /// Returns the section name for error messages.
    pub fn name(&self) -> &'static str {
        match self {
            Section::StringTable => "string_table",
            Section::TypeTable => "type_table",
            Section::FunctionTable => "function_table",
            Section::ConstantPool => "constant_pool",
            Section::Bytecode => "bytecode",
            Section::SpecializationTable => "specialization_table",
            Section::SourceMap => "source_map",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_header_size() {
        // Verify header size is exactly 96 bytes
        assert_eq!(HEADER_SIZE, 96);
    }

    #[test]
    fn test_magic() {
        assert_eq!(MAGIC, [0x56, 0x42, 0x43, 0x31]);
        assert_eq!(std::str::from_utf8(&MAGIC).unwrap(), "VBC1");
    }

    #[test]
    fn test_default_header() {
        let header = VbcHeader::new();
        assert!(header.is_magic_valid());
        assert!(header.is_version_compatible());
        assert_eq!(header.flags, VbcFlags::empty());
    }

    #[test]
    fn test_flags() {
        let flags = VbcFlags::HAS_GENERICS | VbcFlags::HAS_ASYNC | VbcFlags::NEEDS_CBGR;
        assert!(flags.contains(VbcFlags::HAS_GENERICS));
        assert!(flags.contains(VbcFlags::HAS_ASYNC));
        assert!(flags.contains(VbcFlags::NEEDS_CBGR));
        assert!(!flags.contains(VbcFlags::IS_STDLIB));
    }

    #[test]
    fn test_compression_algorithm() {
        assert_eq!(
            CompressionAlgorithm::try_from(0),
            Ok(CompressionAlgorithm::None)
        );
        assert_eq!(
            CompressionAlgorithm::try_from(1),
            Ok(CompressionAlgorithm::Zstd)
        );
        assert_eq!(
            CompressionAlgorithm::try_from(2),
            Ok(CompressionAlgorithm::Lz4)
        );
        assert_eq!(CompressionAlgorithm::try_from(3), Err(3));
    }

    /// Pins the rejection contract for the magic check — any byte
    /// pattern other than `b"VBC1"` MUST be rejected. Tracks #175
    /// "Decoder rejects unknown major versions with a clear error".
    #[test]
    fn test_rejects_wrong_magic() {
        let mut header = VbcHeader::new();
        header.magic = *b"XXXX";
        assert!(!header.is_magic_valid());

        // Single-byte corruption.
        for i in 0..4 {
            let mut h = VbcHeader::new();
            h.magic[i] ^= 0x01;
            assert!(
                !h.is_magic_valid(),
                "magic with byte {} flipped should be rejected",
                i
            );
        }
    }

    /// Pins the rejection contract for unsupported major versions —
    /// per the VBC migration policy, "Major version bump = breaking
    /// change. Old archives can't be read." A header advertising a
    /// higher major than what the consumer supports MUST surface as
    /// `is_version_compatible() == false`. Same on the symmetric
    /// lower-major case (an old archive expecting a newer
    /// interpreter must also be rejected, because the interpreter
    /// only commits to the current major).
    #[test]
    fn test_rejects_unsupported_major_version() {
        let mut higher = VbcHeader::new();
        higher.version_major = VERSION_MAJOR.saturating_add(1);
        assert!(!higher.is_version_compatible());

        if VERSION_MAJOR > 0 {
            let mut lower = VbcHeader::new();
            lower.version_major = VERSION_MAJOR - 1;
            assert!(!lower.is_version_compatible());
        }
    }

    #[test]
    fn test_rejects_earlier_minor_version() {
        let mut header = VbcHeader::new();
        assert!(header.is_version_compatible());
        header.version_minor = VERSION_MINOR - 1;
        assert!(!header.is_version_compatible());
    }

    /// And a header advertising a HIGHER minor than the consumer
    /// supports MUST be rejected — that header may carry opcodes
    /// the current interpreter can't execute.
    #[test]
    fn test_rejects_higher_minor_version() {
        let mut header = VbcHeader::new();
        header.version_minor = VERSION_MINOR.saturating_add(1);
        assert!(!header.is_version_compatible());
    }
}
