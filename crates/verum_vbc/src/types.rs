//! VBC type system definitions.
//!
//! This module defines the type system used in VBC bytecode, including:
//! - Type identifiers (TypeId, TypeParamId, ProtocolId)
//! - Type references (TypeRef) with support for generics
//! - Type descriptors for record, sum, protocol types
//! - Field and variant descriptors

use bitflags::bitflags;
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use verum_common::{List, Text};

// ============================================================================
// Identifiers
// ============================================================================

/// String identifier - byte offset into string table.
///
/// StringId enables O(1) access to strings: seek to offset, read length, read bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct StringId(pub u32);

impl StringId {
    /// Reserved empty string identity in codegen and serialized string tables.
    pub const EMPTY: StringId = StringId(0);
}

/// Type identifier - index into type table.
///
/// Built-in types have predefined IDs (0-15), user types start at 16.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct TypeId(pub u32);

/// Canonical built-in storage, independent of source spelling or discipline.
/// Storage classification does not grant identity-copy or cleanup authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinValueStorage {
    /// A scalar has no independently mutable owned storage.
    Immediate,
    /// Text may be an immediate codec value or a mutable byte-buffer record.
    Text,
}

impl TypeId {
    /// Reserved runtime identity of a record declared at its canonical source path.
    pub(crate) fn for_declared_record(name: &str, owner: Option<&str>) -> Option<Self> {
        use verum_common::well_known_types::WellKnownType;
        let declaration = WellKnownType::from_declaration(name, owner?)?;
        match declaration {
            WellKnownType::Text => return Some(Self::TEXT),
            WellKnownType::Deque => return Some(Self::DEQUE),
            WellKnownType::Range => return Some(Self::RANGE),
            _ => {}
        }
        Self::SMART_POINTER_TYPE_IDS.iter().find_map(|(spelling, id)| {
            declaration.matches(spelling).then_some(*id)
        })
    }

    /// Unit type `()`.
    pub const UNIT: TypeId = TypeId(0);
    /// Boolean type.
    pub const BOOL: TypeId = TypeId(1);
    /// 64-bit signed integer.
    pub const INT: TypeId = TypeId(2);
    /// 64-bit floating point.
    pub const FLOAT: TypeId = TypeId(3);
    /// Text (UTF-8 string).
    pub const TEXT: TypeId = TypeId(4);
    /// Never type (bottom type).
    pub const NEVER: TypeId = TypeId(5);
    /// 8-bit unsigned integer.
    pub const U8: TypeId = TypeId(6);
    /// 16-bit unsigned integer.
    pub const U16: TypeId = TypeId(7);
    /// 32-bit unsigned integer.
    pub const U32: TypeId = TypeId(8);
    /// 64-bit unsigned integer.
    pub const U64: TypeId = TypeId(9);
    /// 8-bit signed integer.
    pub const I8: TypeId = TypeId(10);
    /// 16-bit signed integer.
    pub const I16: TypeId = TypeId(11);
    /// 32-bit signed integer.
    pub const I32: TypeId = TypeId(12);
    /// 32-bit floating point.
    pub const F32: TypeId = TypeId(13);
    /// Raw pointer (usize).
    pub const PTR: TypeId = TypeId(14);
    /// Reserved.
    pub const RESERVED: TypeId = TypeId(15);
    /// Unicode codepoint (scalar value, 32 bits).  Distinct from
    /// `INT` so the typechecker can preserve `Char` semantics
    /// through method signatures (`Text.push(c: Char)`,
    /// `s.chars()`, …) — VBC pre-fix stored Char as Int and the
    /// alias info was lost in archive descriptors.
    pub const CHAR: TypeId = TypeId(16);
    /// 128-bit signed integer (T0272).  Always heap-boxed at runtime — 128 bits
    /// cannot inline into a 64-bit NaN box.  Added at slot 17 with `FIRST_USER`
    /// bumped to match, exactly as `CHAR` was added at 16.
    pub const I128: TypeId = TypeId(17);
    /// 128-bit unsigned integer (T0272).
    pub const U128: TypeId = TypeId(18);
    /// Single byte (8-bit unsigned, alias for U8).
    pub const BYTE: TypeId = TypeId(6);

    // ========================================================================
    // Type Aliases (for semantic clarity)
    // ========================================================================

    /// 64-bit signed integer (alias for INT).
    /// Used when explicitly referring to Int64 rather than the default Int.
    pub const I64: TypeId = TypeId(2);

    /// 64-bit floating point (alias for FLOAT).
    /// Used when explicitly referring to Float64 rather than the default Float.
    pub const F64: TypeId = TypeId(3);

    /// Pointer-sized signed integer (alias for PTR on this platform).
    /// Used for ISize type in Verum.
    pub const ISIZE: TypeId = TypeId(14);

    /// Pointer-sized unsigned integer (alias for PTR on this platform).
    /// Used for USize type in Verum.
    pub const USIZE: TypeId = TypeId(14);

    /// First user-defined type ID.
    /// Bumped 17 -> 19 for T0272 (I128=17, U128=18), mirroring the CHAR=16 bump.
    pub const FIRST_USER: u32 = 19;

    // ========================================================================
    // Well-Known Meta System Type IDs (256-511)
    // ========================================================================

    /// TokenStream type for meta-programming.
    /// Used by quote expressions to represent generated code as a token sequence.
    pub const TOKEN_STREAM: TypeId = TypeId(256);

    /// Token type - individual token in a TokenStream.
    pub const TOKEN: TypeId = TypeId(257);

    /// TokenKind type - discriminant for token types.
    pub const TOKEN_KIND: TypeId = TypeId(258);

    /// Span type - source location information.
    pub const SPAN: TypeId = TypeId(259);

    // ========================================================================
    // Well-Known Semantic Collection Type IDs (512-1023)
    // ========================================================================
    //

    // These are reserved type IDs for Verum's semantic collection types.
    // They provide O(1) type discrimination for iterator and collection operations.
    //

    // Verum uses semantic type names: List (not Vec), Text (not String), Map (not HashMap).
    // These TypeIds enable O(1) dispatch for collection operations without string comparison.

    /// List<T> - dynamic array with semantic naming.
    /// Layout: [len: i64, cap: i64, backing_ptr: *Value]
    pub const LIST: TypeId = TypeId(512);

    /// Map<K, V> - hash map with semantic naming.
    /// Layout: [count: i64, capacity: i64, entries_ptr: *Entry]
    pub const MAP: TypeId = TypeId(513);

    /// Set<T> - hash set with semantic naming.
    /// Layout: [count: i64, capacity: i64, entries_ptr: *Entry]
    pub const SET: TypeId = TypeId(514);

    /// Maybe<T> - optional value (None | Some(T)).
    /// Layout: [tag: i64, value: T] where tag=0 is None, tag=1 is Some.
    pub const MAYBE: TypeId = TypeId(515);

    /// Result<T, E> - fallible value (Ok(T) | Err(E)).
    /// Layout: [tag: i64, value: T|E] where tag=0 is Ok, tag=1 is Err.
    pub const RESULT: TypeId = TypeId(516);

    /// Range<T> - iterator range (start..end).
    /// Layout: [current: T, end: T, inclusive: bool]
    pub const RANGE: TypeId = TypeId(517);

    /// Array<T, N> - fixed-size array with compile-time length.
    /// Layout: [len: i64, elements: [T; N]]
    pub const ARRAY: TypeId = TypeId(518);

    /// Heap<T> - heap-allocated box with CBGR tracking.
    /// Layout: [inner_ptr: *T]
    pub const HEAP: TypeId = TypeId(519);

    /// Shared<T> - reference-counted shared pointer.
    /// Layout: [inner_ptr: *T, refcount_ptr: *AtomicU64]
    pub const SHARED: TypeId = TypeId(520);

    /// Tuple - anonymous product type.
    /// Layout: [field_0, field_1, ..., field_n]
    pub const TUPLE: TypeId = TypeId(521);

    /// Deque<T> - double-ended queue (ring buffer).
    /// Layout: [len: i64, cap: i64, head: i64, buffer_ptr: *u8]
    pub const DEQUE: TypeId = TypeId(522);

    /// Channel<T> - bounded message queue.
    /// Layout: [len: i64, cap: i64, head: i64, buffer_ptr: *u8, closed: i64]
    pub const CHANNEL: TypeId = TypeId(523);

    /// Pi — dependent function value (Π-type packaging).
    /// Layout: [param: Value, return_type_id: u64].
    /// Constructed by `MakePi`; consumed by future Π-elimination opcodes.
    pub const PI: TypeId = TypeId(524);

    /// Sigma — dependent pair (Σ-type packaging).
    /// Layout: [witness: Value, payload: Value].
    /// Constructed by `MakeSigma`; projected by `GetVariantData` (fields
    /// 0 and 1) until dedicated `SigmaFst` / `SigmaSnd` opcodes land.
    pub const SIGMA: TypeId = TypeId(525);

    /// Witness — refined value + static proof-term hash.
    /// Layout: [value: Value, proof_hash: u64].
    /// Constructed by `MakeWitness`; the hash identifies the static
    /// proof term that discharged the refinement predicate.
    pub const WITNESS: TypeId = TypeId(526);

    /// `List<Byte>` — packed-byte specialised list.
    /// Layout: `[len: i64, cap: i64, backing_ptr: *u8]` where `backing`
    /// is a contiguous `[u8; cap]` array (1 byte/element) rather than
    /// the canonical `LIST` Value-per-element backing (8 bytes/element).
    /// Closes red-team §4: 8× memory reduction for byte buffers.
    /// 10K-connection × 16-KiB-buffer pool drops from 1.28 GiB to 160 MiB.
    /// Operations dispatch on TypeId so `BYTE_LIST` shares the surface
    /// vocabulary (push/pop/get/set/len/slice/iter/clone) of `LIST`.
    pub const BYTE_LIST: TypeId = TypeId(527);

    /// Borrowed byte view `{ptr: *u8, len: i64}` produced by
    /// `Text.as_bytes()` (and future byte-view ops).  ARCH-P5:
    /// representation-tagged byte slice.
    ///
    /// Layout: payload = TWO RAW i64 slots (`ptr`, `len`) after the
    /// 24-byte ObjectHeader — bit-identical to the Tier-1 (AOT) slice
    /// Pack shape `{ptr@24, len@32}`, so both tiers stamp ONE object
    /// form and every consumer can dispatch on this TypeId instead of
    /// the retired `len <= 1_000_000` FatRef-as-Text heuristic.
    ///
    /// The slots are RAW machine words, NOT NaN-boxed `Value`s:
    /// generic Value-per-slot reads would misinterpret the pointer
    /// word.  Consumers must go through the typed BYTE_SLICE arms
    /// (`heap::value_as_byte_slice` in the interpreter).  `ptr` is
    /// never null — empty views point at a static empty buffer,
    /// mirroring `verum_text_get_ptr` semantics.
    pub const BYTE_SLICE: TypeId = TypeId(528);

    /// Ordering — the canonical three-way comparison result
    /// (Less | Equal | Greater, all Unit variants; canonical layout
    /// pinned by `verum_common::well_known_types::ORDERING_VARIANT_LAYOUT`).
    /// A FIXED id for the same reason Maybe/Result have one: `cmp`
    /// implementations compile before `core/base/ordering.vr`'s
    /// descriptor lands (Pass-1.5 speculative allocation), and the
    /// legacy MakeVariant demotion left the heap header UNSTAMPED —
    /// Tier-1's runtime-type-id dispatch (fmt_debug and every other
    /// dyn switch) fell to the empty default for every Ordering value.
    pub const ORDERING: TypeId = TypeId(529);

    /// Tensor — native tensor-handle carrier (T0202 TENSOR-HANDLE-OBJECT-1).
    /// Layout: payload = ONE inline `interpreter::tensor::TensorHandle`
    /// (a RAW Rust struct, NOT NaN-boxed Values) after the 24-byte
    /// ObjectHeader.  Constructed ONLY by
    /// `interpreter::dispatch_table::alloc_tensor_value` (the single
    /// Value-boundary authority — raw `Box::into_raw` handoffs are the
    /// pre-T0202 leak class) and read ONLY through
    /// `interpreter::dispatch_table::tensor_handle_ptr` (type-id-checked).
    /// `DropRef` reclaims the payload in place
    /// (`tensor::take_and_drop_payload`) so TensorData frees when the
    /// owning binding leaves scope; `Heap::clear` runs the same glue at
    /// teardown for expression temps.  Lives in the SEMANTIC band on
    /// purpose: the band gate excludes native-representation objects
    /// from stdlib record drop-glue dispatch.
    pub const TENSOR: TypeId = TypeId(530);

    /// Declaration witnesses used by layout queries and by generic arguments.
    /// The VM integer payload alone cannot distinguish ISize from Int64, or
    /// USize from UInt64. Keep the distinction through linking and substitution.
    pub const WORD_SIGNED: Self = Self(531);
    /// Unsigned counterpart of [`Self::WORD_SIGNED`].
    pub const WORD_UNSIGNED: Self = Self(532);

    /// The numeric implementation used by a pointer-width declaration.
    pub const fn word_carrier(self) -> Option<Self> {
        match self {
            Self::WORD_SIGNED => Some(Self::I64),
            Self::WORD_UNSIGNED => Some(Self::U64),
            _ => None,
        }
    }

    /// First semantic type ID (for range checks).
    pub const FIRST_SEMANTIC: u32 = 512;

    /// Last semantic type ID (for range checks).
    pub const LAST_SEMANTIC: u32 = 1023;

    /// Checks if this is a dependent-type runtime packaging (Pi / Sigma / Witness).
    pub fn is_dependent_package(self) -> bool {
        matches!(self.0, 524..=526)
    }

    /// Checks if this is a meta-system type (TokenStream, Token, etc.).
    pub fn is_meta_type(self) -> bool {
        matches!(self.0, 256..=259)
    }

    /// Checks if this is a semantic collection type (List, Map, Set, etc.).
    pub fn is_semantic_type(self) -> bool {
        matches!(self.0, Self::FIRST_SEMANTIC..=Self::LAST_SEMANTIC)
    }

    /// Checks if this is an iterable type.
    pub fn is_iterable(self) -> bool {
        matches!(
            self.0,
            512 | 513 | 514 | 517 | 518 | 527 | 528 // LIST, MAP, SET, RANGE, ARRAY, BYTE_LIST, BYTE_SLICE
        )
    }

    /// Checks if this is one of the list-shaped types (canonical `LIST`
    /// with NaN-boxed Value backing, or `BYTE_LIST` with packed-byte
    /// backing).  Both share the push/pop/get/set/len surface and
    /// dispatch by TypeId in the runtime handlers.
    pub fn is_list_like(self) -> bool {
        matches!(self.0, 512 | 527)
    }

    /// Byte width of an element in a declared runtime List representation.
    /// This describes storage, not the semantic layout of the element type.
    /// Unknown type identities carry no storage-layout proof.
    pub fn list_storage_stride(self) -> Option<u64> {
        match self {
            Self::LIST => Some(verum_common::layout::VALUE_SLOT_SIZE),
            Self::BYTE_LIST => Some(1),
            _ => None,
        }
    }

    /// Returns `true` for the (small) closed set of TypeIds whose heap
    /// layout the array-method dispatcher
    /// (`dispatch_array_method`) knows how to iterate: `LIST` (512),
    /// `ARRAY` (518), and `BYTE_LIST` (527).
    ///
    /// Polarity discipline: the dispatcher previously routed every
    /// pointer-typed receiver through its match arm and short-circuited
    /// out for ~10 distinct *non*-array TypeIds (TEXT, U8, MAP, SET,
    /// DEQUE, CHANNEL, the 0x8000+ synthetic-variant range, the
    /// `FIRST_USER..LIST.0` user-record range, plus a runtime
    /// `TypeKind` peek for SUM/NEWTYPE/RECORD/PROTOCOL/ALIAS, plus
    /// defensive ID-list fallbacks for stdlib MAYBE/RESULT). Every
    /// new built-in TypeId Verum adds (PI/SIGMA/WITNESS/HEAP/SHARED/
    /// TUPLE/RANGE/TOKEN_STREAM/TOKEN/TOKEN_KIND/SPAN/...) had to
    /// silently extend the skip list — drift between the dispatcher
    /// and the type registry was inevitable. The canonical fix is to
    /// invert the polarity and let this predicate be the single
    /// source of truth: only the array-shaped TypeIds whose layout
    /// `get_array_length` / `get_array_element` can read produce
    /// meaningful results, and *every other* TypeId — present or
    /// future — falls through automatically.
    ///
    /// Pinned by `array_dispatchable_set_pinned` in this crate's test
    /// suite so a future addition that wants to share the array
    /// surface (e.g. a future `STRIDE_LIST` for SoA layouts) must
    /// extend this predicate explicitly.
    pub fn is_array_dispatchable(self) -> bool {
        matches!(self.0, 512 | 518 | 527)
    }

    /// Canonical smart-pointer name → TypeId table.
    ///
    /// Single source of truth for Heap/Shared TypeIds shared by codegen
    /// (well_known_types map), disassembler (type_id_name), and runtime
    /// dispatch (method_dispatch / memory_collections).  Any change to
    /// the raw TypeId(N) values MUST be reflected here — `smart_pointer_type_ids_pinned`
    /// in the test suite will catch drift.
    pub const SMART_POINTER_TYPE_IDS: &'static [(&'static str, TypeId)] =
        &[("Heap", TypeId::HEAP), ("Shared", TypeId::SHARED)];

    /// Returns `true` if this TypeId identifies a smart-pointer container
    /// (Heap or Shared).  Derived from `SMART_POINTER_TYPE_IDS` — never
    /// independently hardcoded.
    pub fn is_smart_pointer(self) -> bool {
        Self::SMART_POINTER_TYPE_IDS
            .iter()
            .any(|&(_, id)| id == self)
    }

    /// Checks if this is a built-in type.
    pub fn is_builtin(self) -> bool {
        self.0 < Self::FIRST_USER
    }

    /// Canonical VBC value identity, independent of the target's word layout.
    /// A raw pointer is not evidence for either signedness. Retain word
    /// witnesses in type arguments and project only at a value boundary.
    pub(crate) fn builtin_scalar_identity(self) -> Option<Self> {
        let scalar = self.word_carrier().unwrap_or(self);
        (scalar.is_builtin() && scalar.well_known_name().is_some()).then_some(scalar)
    }

    /// Built-in storage is established by the canonical identity, never by a
    /// same-spelled user declaration. Text's runtime representation must be
    /// inspected before copying; unrestricted values need not copy by identity.
    pub fn builtin_value_storage(self) -> Option<BuiltinValueStorage> {
        Some(if self.builtin_scalar_identity()? == Self::TEXT {
            BuiltinValueStorage::Text
        } else {
            BuiltinValueStorage::Immediate
        })
    }

    /// Checks if this is a primitive numeric type.
    /// 17 = I128, 18 = U128 (T0272).
    pub fn is_numeric(self) -> bool {
        matches!(self.0, 2 | 3 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 17 | 18)
    }

    /// Checks if this is an integer type.
    /// 17 = I128, 18 = U128 (T0272).
    pub fn is_integer(self) -> bool {
        matches!(self.0, 2 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 17 | 18)
    }

    /// Preserve a pointer-sized integer's declared numeric identity when the
    /// source spelling accompanies its shared pointer-width ABI carrier.
    pub fn declared_scalar_identity(self, source_name: &str) -> Self {
        if self == Self::PTR
            && let Some(identity) = Self::from_well_known_scalar_name(
                verum_common::well_known_types::type_names::canonical_identity_name(source_name),
            )
        {
            return identity;
        }
        self
    }

    /// Checks if this is a floating point type.
    pub fn is_float(self) -> bool {
        matches!(self.0, 3 | 13)
    }

    /// The canonical **Verum surface name** of a reserved TypeId, or
    /// `None` when the id carries no single source-level spelling.
    ///
    /// This is the canonical inverse of codegen's `type_name_to_id` table
    /// (`codegen/mod.rs`, seeded from
    /// `verum_common::well_known_types::NUMERIC_ALIAS_MATRIX`).  That map is
    /// many-to-one — `UInt8` / `U8` / `u8` / `Byte` all resolve to
    /// [`TypeId::U8`] — so the reverse direction has to pick ONE spelling per
    /// identity.  The choice is not invented here: it follows
    /// `verum_common::well_known_types::type_names::canonical_identity_name`,
    /// the repo's existing authority on which spelling names an alias class
    /// (`Byte` | `UInt8` | `u8` | `U8` → `UInt8`).  Every name returned below
    /// is a `type_names` constant for that reason.
    ///
    /// **Why this exists** (T0190): descriptor renderers need a name for a
    /// reserved id because reserved ids never appear in a module's own type
    /// table.  Primitives are built into the VM, so `implement UInt8 { … }`
    /// emits no `TypeDescriptor` and the per-module `TypeId → name` index has
    /// nothing to find.  Without this table `verum_compiler::archive_metadata`
    /// rendered `UInt8.wrapping_add`'s return type as the placeholder
    /// `__opaque_type_6`, which the typechecker interns as an existential
    /// type variable — a concrete 8-bit unsigned return degraded into
    /// "unifies with anything".
    ///
    /// **Deliberately unnamed.**  Each of these would inject a WRONG rigid
    /// name where the placeholder at least degrades honestly:
    ///
    /// * [`TypeId::PTR`] (14) — three-way aliased (`USize` / `ISize` / `Ptr`)
    ///   AND doubling as codegen's shared unknown-carrier sentinel, so the id
    ///   does not identify one surface type at all.
    /// * [`TypeId::RESERVED`] (15) — no type.
    /// * [`TypeId::TUPLE`] (521) — tuples are structural (`(A, B)`); `Tuple`
    ///   is not a source-level nominal.  Real tuples travel as
    ///   [`TypeRef::Tuple`], which renders structurally.
    /// * [`TypeId::PI`] / [`TypeId::SIGMA`] / [`TypeId::WITNESS`] (524-526) —
    ///   runtime packaging for dependent types, no surface spelling.
    /// * [`TypeId::BYTE_LIST`] (527) / [`TypeId::BYTE_SLICE`] (528) —
    ///   representation-specialised layouts whose surface spellings are
    ///   PARAMETERISED (`List<Byte>`, `[Byte]`), not bare nominals; a bare
    ///   name would render `List<Byte><Byte>` on the instantiated path.
    /// * The meta band (256-259) and [`TypeId::TENSOR`] (530) — these are
    ///   runtime HEAP-OBJECT stamps (`token_stream.rs`, `alloc_tensor_value`),
    ///   not descriptor ids.  The source-level `TokenStream` / `Token` /
    ///   `Span` declared in `core/meta/` are ordinary user types with
    ///   ordinary user ids, so naming the stamp would hand a descriptor
    ///   consumer a name that resolves to a DIFFERENT id.
    ///
    /// Drift-pinned by `well_known_names_pinned` in this module's tests.
    pub fn well_known_name(self) -> Option<&'static str> {
        use verum_common::well_known_types::type_names as n;
        // Scalars.  Bare `Int` / `Float` are the canonical 64-bit spellings
        // (`Int64` / `Float64` alias the same id), matching
        // `canonical_identity_name`'s alias collapse.
        match self {
            Self::UNIT => return Some(n::UNIT),
            Self::BOOL => return Some(n::BOOL),
            Self::INT => return Some(n::INT),
            Self::FLOAT => return Some(n::FLOAT),
            Self::TEXT => return Some(n::TEXT),
            Self::NEVER => return Some(n::NEVER),
            Self::U8 => return Some(n::UINT8),
            Self::U16 => return Some(n::UINT16),
            Self::U32 => return Some(n::UINT32),
            Self::U64 => return Some(n::UINT64),
            Self::I8 => return Some(n::INT8),
            Self::I16 => return Some(n::INT16),
            Self::I32 => return Some(n::INT32),
            Self::F32 => return Some(n::FLOAT32),
            Self::CHAR => return Some(n::CHAR),
            Self::I128 => return Some(n::INT128),
            Self::U128 => return Some(n::UINT128),
            _ => {}
        }
        // Semantic band (512-1023).  `alloc_user_type_id` skips it, so no
        // user type can collide with an id named here.  Generic carriers
        // reach a renderer through `TypeRef::Instantiated`, which supplies
        // the args — `Heap<TaskEntry>`, not a bare arity-0 `Heap`.
        match self {
            Self::LIST => Some(n::LIST),
            Self::MAP => Some(n::MAP),
            Self::SET => Some(n::SET),
            Self::MAYBE => Some(n::MAYBE),
            Self::RESULT => Some(n::RESULT),
            Self::RANGE => Some(n::RANGE),
            Self::ARRAY => Some(n::ARRAY),
            Self::HEAP => Some(n::HEAP),
            Self::SHARED => Some(n::SHARED),
            Self::DEQUE => Some(n::DEQUE),
            Self::CHANNEL => Some(n::CHANNEL),
            Self::ORDERING => Some(n::ORDERING),
            _ => None,
        }
    }

    /// Inverse of [`Self::well_known_name`] over the SCALAR arm.
    ///
    /// A built-in scalar is declared nowhere, so it owns no
    /// `TypeDescriptor` and a module's `type_name_to_id` never holds
    /// it.  Codegen needs the identity anyway when an
    /// `implement P for Float` has to be attached to something
    /// (T1068) — before this existed the attach site simply failed
    /// its `if let` and dropped 176 stdlib impls without a word.
    ///
    /// Deliberately NOT covering the semantic band (List / Map /
    /// Heap / …): those reach a consumer as
    /// `TypeRef::Instantiated` with their arguments, and a bare
    /// arity-0 `List` identity would be a different type from the
    /// `List<T>` any impl actually targets.
    ///
    /// Round-trip with `well_known_name` is pinned by
    /// `well_known_scalar_names_round_trip` — for the spellings the
    /// forward direction accepts. Shared-ID spellings are accepted here only
    /// (see the comment on their arms).
    pub fn from_well_known_scalar_name(name: &str) -> Option<Self> {
        use verum_common::well_known_types::type_names as n;
        // Same arm, same order, same spellings as `well_known_name`
        // above — read them as one pair, not as two lists.
        Some(match name {
            _ if name == n::UNIT => Self::UNIT,
            _ if name == n::BOOL => Self::BOOL,
            _ if name == n::INT => Self::INT,
            _ if name == n::FLOAT => Self::FLOAT,
            _ if name == n::TEXT => Self::TEXT,
            _ if name == n::NEVER => Self::NEVER,
            _ if name == n::UINT8 => Self::U8,
            _ if name == n::UINT16 => Self::U16,
            _ if name == n::UINT32 => Self::U32,
            _ if name == n::UINT64 => Self::U64,
            _ if name == n::INT8 => Self::I8,
            _ if name == n::INT16 => Self::I16,
            _ if name == n::INT32 => Self::I32,
            _ if name == n::FLOAT32 => Self::F32,
            _ if name == n::INT64 => Self::I64,
            _ if name == n::FLOAT64 => Self::F64,
            _ if name == n::CHAR => Self::CHAR,
            _ if name == n::INT128 => Self::I128,
            _ if name == n::UINT128 => Self::U128,
            // These additional source spellings share ABI IDs
            // (`Byte` == `U8` == 6, `USize` == `ISize` == 14), so
            // id -> name is ambiguous and the forward direction
            // declines to guess.  name -> id has no such problem, and
            // `core/` writes 35 `implement ... for USize` and 10 for
            // `Byte` that need an identity to attach to.
            _ if name == n::BYTE => Self::BYTE,
            _ if name == n::USIZE => Self::USIZE,
            _ if name == n::ISIZE => Self::ISIZE,
            _ => return None,
        })
    }
}

/// Type parameter identifier - unique within a function or type definition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct TypeParamId(pub u16);

impl TypeParamId {
    /// Assign method-local witnesses after their owner's slots. A shadowing
    /// local is distinct from the owner parameter with the same spelling.
    pub(crate) fn extend_function_scope(
        func: &verum_ast::FunctionDecl,
        mut dense: std::collections::HashMap<String, u16>,
    ) -> (std::collections::HashMap<String, u16>, std::collections::HashMap<String, u16>) {
        use verum_ast::ty::GenericParamKind;
        let mut next_id = dense.len() as u16;
        let mut shadow = std::collections::HashMap::new();
        for p in &func.generics {
            if let GenericParamKind::Type { name, .. } | GenericParamKind::Meta { name, .. } | GenericParamKind::Const { name, .. } = &p.kind {
                let name = name.name.to_string();
                if !dense.contains_key(&name) {
                    dense.insert(name, next_id);
                    next_id += 1;
                } else if !shadow.contains_key(&name) {
                    shadow.insert(name, 0x8000 | shadow.len() as u16);
                }
            }
        }
        (dense, shadow)
    }

    /// The protocol signature ABI reserves Self outside the ordinary owner
    /// parameters; the declaration and its call sites use this same slot.
    pub(crate) fn protocol_self(owner_arity: usize) -> Option<Self> {
        u16::try_from(owner_arity).ok()?.checked_add(0x4000).map(Self)
    }
}

/// Protocol identifier - index into type table (protocols are types).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct ProtocolId(pub u32);

/// Context reference - identifies a context type for dependency injection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct ContextRef(pub u32);

// ============================================================================
// Type References
// ============================================================================

/// Type reference that may contain generic parameters.
///
/// TypeRef represents types as they appear in function signatures and expressions,
/// potentially containing unresolved generic parameters.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TypeRef {    /// Concrete type (no generics).
    Concrete(TypeId),

    /// Generic type parameter (T, K, V, etc.).
    /// References a TypeParam in the enclosing function/type.
    Generic(TypeParamId),

    /// Instantiated generic type: `List<Int>`, `Map<Text, Int>`.
    Instantiated {
        /// Base generic type.
        base: TypeId,
        /// Type arguments (Vec to avoid infinite size due to recursion).
        args: Vec<TypeRef>,
    },

    /// Function type.
    Function {
        /// The callable may yield. Calling remains eager; return_type is its output.
        is_async: bool,
        /// Parameter types (Vec to avoid infinite size).
        params: Vec<TypeRef>,
        /// Return type.
        return_type: Box<TypeRef>,
        /// Required contexts.
        contexts: SmallVec<[ContextRef; 2]>,
    },

    /// Rank-2 polymorphic function type: fn<R>(params) -> return_type
    ///
    /// Type parameters are universally quantified inside the function type,
    /// meaning the function must work for ALL instantiations of the type parameters.
    /// This enables patterns like transducers: fn<R>(Reducer<B, R>) -> Reducer<A, R>
    ///
    /// Spec: grammar/verum.ebnf - rank2_function_type
    #[serde(rename = "ScopedRank2Function")]
    Rank2Function {
        /// The callable may yield, independently of its local type binders.
        is_async: bool,
        /// Number of universally quantified type parameters (local to this function type).
        /// Local IDs occupy 0..count. IDs >= count refer to the enclosing
        /// scope at index ID-count, recursively under nested binders.
        /// Substitution lifts free parameters instead of capturing local IDs.
        #[serde(with = "scoped_rank2_binder")]
        type_param_count: u16,
        /// Parameter types (may reference the local type params via TypeParamId).
        params: Vec<TypeRef>,
        /// Return type (may reference the local type params).
        return_type: Box<TypeRef>,
        /// Required contexts.
        contexts: SmallVec<[ContextRef; 2]>,
    },

    /// Reference type.
    Reference {
        /// Inner type.
        inner: Box<TypeRef>,
        /// Mutability.
        mutability: Mutability,
        /// CBGR tier.
        tier: CbgrTier,
    },

    /// Tuple type (Vec to avoid infinite size).
    Tuple(Vec<TypeRef>),

    /// Array type with static size.
    Array {
        /// Element type.
        element: Box<TypeRef>,
        /// Array length.
        length: u64,
    },

    /// Slice type (dynamic size).
    Slice(Box<TypeRef>),

    /// Associated-type projection: `F.Output`, `I.Item`, etc.
    ///
    /// Preserves the link between a protocol-bounded type parameter and its
    /// associated type across VBC serialization.  Without this variant the
    /// archive lowered `Maybe<F.Output>` to `Maybe<T_n>` (an independent
    /// generic param), so a call to a generic wrapper like
    /// `future_poll_sync<F: Future>() -> Maybe<F.Output>` could not recover
    /// the payload from the bound `F` and defaulted it to `Int` (the async
    /// future_poll_sync conformance suite).  `base` is the projected-over
    /// type (usually a `Generic` param), `assoc` the associated-type name.
    AssociatedProjection {
        /// Selected declaration, when the source or checked bound identifies it.
        qualifier: Option<ProtocolApplication>,
        /// Applied local family arguments in their declaration order.
        args: Vec<TypeRef>,
        /// The base type the projection is taken over (the `F` in `F.Output`).
        base: Box<TypeRef>,
        /// The associated-type name (e.g. `"Output"`).
        assoc: String,
    },

    /// Const-generic VALUE argument: the `256` in `StackAllocator<256>`.
    ///
    /// CONST-GENERIC-VALUE-CARRY-1 (task #19): const generic parameters
    /// occupy positional type-argument slots (`implement<const SIZE: Int>
    /// StackAllocator<SIZE>`), but pre-carry `TypeRef` had no value form —
    /// `CallG.type_args` / witness sidecars could only degrade the slot to
    /// a bare `Generic` placeholder, so a method body's `SIZE` compiled to
    /// `LoadNil`.  This variant carries the instantiation's VALUE through
    /// the same #44-B generic-witness channel type witnesses use; at
    /// Tier-0 a `LoadT { Generic(idx) }` whose frame witness resolves to
    /// `ConstValue(v)` materializes `Value::from_i64(v)`.
    ///
    /// Wire format: bytecode-stream tag 0x0A, archive tag 0x0B (both
    /// additive — VBC format 2.8).
    ConstValue(i64),

    /// A preceding type-valued field in this record declaration's telescope.
    /// This is a template bound by `owner`, not an independent generic variable
    /// or a projection from an arbitrary runtime receiver. `ordinal` is the
    /// declaration ordinal (not a global field-name index).
    RecordFieldProjection {
        /// Record declaration that binds the projected field.
        owner: TypeId,
        /// Zero-based position of the earlier type-valued field in that record.
        ordinal: u32
    },
    /// A closed generic value argument. Its shape and elements survive the wire.
    ConstSequence(crate::const_sequence::ConstSequence),

    /// An existential subject constrained by exact protocol applications.
    /// The local subject is Generic(0) within this object's bounds and
    /// equalities. Outer parameters are lifted by one, as under a rank-2 binder.
    /// This semantic contract alone establishes no owning runtime layout.
    Dynamic(DynamicProtocolType),

}

pub(crate) const MAX_TYPE_APPLICATION_ARGUMENTS: usize = 64;
/// Maximum structural depth admitted by the VBC type codecs and consumers.
pub const MAX_TYPE_REF_DEPTH: usize = 64;
/// Maximum number of components in a single VBC semantic type.
pub const MAX_TYPE_REF_NODES: usize = 4096;

/// A complete protocol application; arguments remain typed values or types.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ProtocolApplication {
    /// Protocol declaration that determines the argument list.
    pub protocol: ProtocolId,
    /// Type and constant arguments in the protocol's parameter order.
    pub args: Vec<TypeRef>,
}

/// A protocol object's declaration-owned constraints. All component types
/// share one lexical existential subject binder. Neither a protocol ID nor an
/// erased machine pointer identifies the hidden value's resource discipline.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DynamicProtocolType {
    /// Explicit protocol applications, including their type and value arguments.
    pub bounds: List<ProtocolApplication>,
    /// Associated equalities retain the exact declaration that owns the member.
    pub bindings: List<DynamicAssociatedBinding>,
}

/// One equality for a member of a selected protocol application.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DynamicAssociatedBinding {
    /// The member's declaring protocol, with its own applied arguments.
    pub owner: ProtocolApplication,
    /// Declaration-local associated-type name.
    pub member: Text,
    /// The equality's right hand side, under the object's subject binder.
    pub value: TypeRef,
}

impl DynamicProtocolType {
    /// Every nested type, with one additional local subject in scope.
    pub fn types(&self) -> impl Iterator<Item = &TypeRef> {
        self.bounds
            .iter()
            .flat_map(|bound| &bound.args)
            .chain(self.bindings.iter().flat_map(|binding| {
                binding
                    .owner
                    .args
                    .iter()
                    .chain(std::iter::once(&binding.value))
            }))
    }

    /// Every nested type, with one additional local subject in scope.
    pub fn types_mut(&mut self) -> impl Iterator<Item = &mut TypeRef> {
        self.bounds
            .iter_mut()
            .flat_map(|bound| &mut bound.args)
            .chain(self.bindings.iter_mut().flat_map(|binding| {
                binding
                    .owner
                    .args
                    .iter_mut()
                    .chain(std::iter::once(&mut binding.value))
            }))
    }

    /// All declaration identities requiring relocation when modules are linked.
    pub fn applications_mut(&mut self) -> impl Iterator<Item = &mut ProtocolApplication> {
        self.bounds
            .iter_mut()
            .chain(self.bindings.iter_mut().map(|binding| &mut binding.owner))
    }

    /// Transform component types without changing member or protocol identities.
    pub fn try_map<E>(
        &self,
        mut map: impl FnMut(&TypeRef) -> Result<TypeRef, E>,
    ) -> Result<Self, E> {
        let mut application = |bound: &ProtocolApplication| -> Result<ProtocolApplication, E> {
            Ok(ProtocolApplication {
                protocol: bound.protocol,
                args: bound.args.iter().map(&mut map).collect::<Result<_, _>>()?,
            })
        };
        let bounds = self
            .bounds
            .iter()
            .map(&mut application)
            .collect::<Result<_, _>>()?;
        let mut bindings = List::new();
        for binding in &self.bindings {
            let owner = ProtocolApplication {
                protocol: binding.owner.protocol,
                args: binding
                    .owner
                    .args
                    .iter()
                    .map(&mut map)
                    .collect::<Result<_, _>>()?,
            };
            bindings.push(DynamicAssociatedBinding {
                owner,
                member: binding.member.clone(),
                value: map(&binding.value)?,
            });
        }
        Ok(Self { bounds, bindings })
    }
}

// Non-self-describing serializers identify variants by their ordinal, ignoring
// serde's variant rename. Their old rank-2 payload has no scope/version marker.
// Binary carriers must use the explicit versioned VBC type codec instead.
mod scoped_rank2_binder {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<S: Serializer>(count: &u16, serializer: S) -> Result<S::Ok, S::Error> {
        if !serializer.is_human_readable() {
            return Err(serde::ser::Error::custom("scoped rank-2 types require the versioned VBC binary codec"));
        }
        count.serialize(serializer)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u16, D::Error> {
        if !deserializer.is_human_readable() {
            return Err(serde::de::Error::custom("unversioned binary rank-2 types are ambiguous; rebuild with the VBC codec"));
        }
        u16::deserialize(deserializer)
    }
}

impl Default for TypeRef {
    fn default() -> Self {
        TypeRef::Concrete(TypeId::UNIT)
    }
}

/// The extent of a declared fixed array before or after monomorphization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArrayExtent {
    Known(u64),
    Parameter(TypeParamId),
}

/// Method dispatch can select a body only after the caller's free type slots
/// in the receiver, protocol application and method arguments have been bound.
pub fn unresolved_method_witness<'a>(
    receiver: Option<&'a TypeRef>, protocol: Option<&'a TypeRef>, arguments: &'a [TypeRef],
) -> Option<&'a TypeRef> {
    receiver.into_iter().chain(protocol).chain(arguments).find(|ty| ty.is_generic())
}

impl TypeRef {
    /// A scalar value witness carries an i64 payload. Its declaration owns the
    /// signedness and width. A raw pointer or separately boxed 128-bit value
    /// cannot be reconstructed from that payload.
    pub(crate) fn integer_witness_range(&self) -> Option<std::ops::RangeInclusive<i128>> {
        use verum_common::well_known_types::type_names::integer_limit;
        let Self::Concrete(id) = self else { return None };
        if !id.is_integer() || matches!(*id, TypeId::I128 | TypeId::U128) {
            return None;
        }
        let name = id.well_known_name()?;
        let min = integer_limit(name, "MIN")?;
        let max = integer_limit(name, "MAX")?;
        Some(min..=max)
    }

    /// Whether a load using this integer declaration can supply every
    /// possible value to `destination` in the word carrier. Neither an
    /// observed literal nor the spelling of a nominal type proves that.
    /// Boxed wide integers and raw addresses have no word witness.
    pub fn lossless_integer_read_into(&self, destination: &Self) -> bool {
        let (Some(from), Some(to)) = (self.integer_witness_range(), destination.integer_witness_range())
            else { return false; };
        to.contains(from.start()) && to.contains(from.end())
    }

    /// These source types have method catalogues independent of their storage ID.
    pub(crate) fn structural_receiver_kind(&self) -> Option<TypeKind> {
        match self {
            Self::Slice(_) => Some(TypeKind::Slice),
            Self::Tuple(items) if !items.is_empty() => Some(TypeKind::Tuple),
            Self::Function { .. } => Some(TypeKind::Function),
            array => array.fixed_array_parts().map(|_| TypeKind::Array),
        }
    }

    /// Expand a single alias hop, preserving outer reference qualifiers and
    /// substituting declared type arguments. Returns `None` if `self` does not
    /// head an alias or has an arity mismatch / missing target.
    pub(crate) fn expand_alias_once<'a>(
        &self,
        mut lookup: impl FnMut(TypeId) -> Option<&'a TypeDescriptor>,
    ) -> Option<Self> {
        let mut cursor = self;
        let mut references = smallvec::SmallVec::<[(CbgrTier, Mutability); 2]>::new();
        while let TypeRef::Reference {
            inner,
            tier,
            mutability,
        } = cursor
        {
            references.push((*tier, *mutability));
            cursor = inner.as_ref();
        }
        let (base, args) = match cursor {
            TypeRef::Concrete(id) => (*id, &[][..]),
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            _ => return None,
        };
        let descriptor = lookup(base).filter(|ty| ty.kind == TypeKind::Alias)?;
        if args.len() != descriptor.type_params.len() {
            return None;
        }
        let mut expanded = crate::mono::TypeSubstitution::new(&descriptor.type_params, args)
            .apply(descriptor.alias_target.as_ref()?)
            .ok()?;
        for (tier, mutability) in references.into_iter().rev() {
            expanded = TypeRef::Reference {
                inner: Box::new(expanded),
                tier,
                mutability,
            };
        }
        Some(expanded)
    }

    /// Follow only selected alias declarations. Substitutions retain the caller's
    /// parameters and reference capabilities. A cycle or incomplete alias refuses.
    pub(crate) fn expand_aliases_while<'a>(
        self,
        mut lookup: impl FnMut(TypeId) -> Option<&'a TypeDescriptor>,
        mut transparent: impl FnMut(&TypeDescriptor) -> bool,
    ) -> Option<Self> {
        let mut witness = self;
        let mut seen = verum_common::Set::new();
        let mut references = smallvec::SmallVec::<[(CbgrTier, Mutability); 2]>::new();
        loop {
            if let TypeRef::Reference { inner, tier, mutability } = witness {
                references.push((tier, mutability));
                witness = *inner;
                continue;
            }
            let (base, args) = match &witness {
                TypeRef::Concrete(id) => (*id, &[][..]),
                TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                _ => break,
            };
            let Some(descriptor) = lookup(base)
                .filter(|ty| ty.kind == TypeKind::Alias)
            else {
                break;
            };
            if !transparent(descriptor)
                || !seen.insert(base) || args.len() != descriptor.type_params.len() {
                return None;
            }
            witness = crate::mono::TypeSubstitution::new(&descriptor.type_params, args)
                .apply(descriptor.alias_target.as_ref()?).ok()?;
        }
        for (tier, mutability) in references.into_iter().rev() {
            witness = TypeRef::Reference { inner: Box::new(witness), tier, mutability };
        }
        Some(witness)
    }

    /// `[T; _]` retains T and obtains the initialized length from its storage.
    pub(crate) fn runtime_array_element(&self) -> Option<&Self> {
        match self {
            Self::Instantiated { base: TypeId::ARRAY, args } => match args.as_slice() {
                [element] => Some(element),
                _ => None,
            },
            _ => None,
        }
    }

    /// Array storage always declares its element. Only a fixed extent constrains
    /// the number of initialized elements reported by the selected storage.
    pub(crate) fn array_storage_parts(&self) -> Option<(&Self, Option<u64>)> {
        match self {
            Self::Array { element, length } => Some((element, Some(*length))),
            _ => self.runtime_array_element().map(|element| (element, None)),
        }
    }

    pub(crate) fn fixed_array_parts(&self) -> Option<(&Self, ArrayExtent)> {
        match self {
            Self::Array { element, length } => Some((element, ArrayExtent::Known(*length))),
            Self::Instantiated { base: TypeId::ARRAY, args } => match args.as_slice() {
                [element, Self::Generic(count)] => Some((element, ArrayExtent::Parameter(*count))),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether this template needs a record receiver before it can be used
    /// outside the owning declaration's field telescope.
    pub fn contains_record_field_projection(&self) -> bool {
        match self {
            Self::RecordFieldProjection { .. } => true,
            Self::Concrete(_) | Self::Generic(_) | Self::ConstValue(_) | Self::ConstSequence(_) => false,
            Self::Instantiated { args, .. } | Self::Tuple(args) =>
                args.iter().any(Self::contains_record_field_projection),
            Self::Function { params, return_type, .. }
            | Self::Rank2Function { params, return_type, .. } =>
                params.iter().any(Self::contains_record_field_projection)
                    || return_type.contains_record_field_projection(),
            Self::Reference { inner, .. } | Self::Slice(inner)
            | Self::Array { element: inner, .. } => inner.contains_record_field_projection(),
            Self::Dynamic(object) => object.types().any(Self::contains_record_field_projection),
            Self::AssociatedProjection { base, qualifier, args, .. } => {
                base.contains_record_field_projection()
                    || args.iter().any(Self::contains_record_field_projection)
                    || qualifier.as_ref().is_some_and(|application|
                        application.args.iter().any(Self::contains_record_field_projection))
            }
        }
    }

    /// Visit the immediate structural components. A rank-2 function and a
    /// dynamic protocol introduce their declared binders for these children.
    pub fn for_each_child<'a>(&'a self, mut visit: impl FnMut(&'a TypeRef)) {
        match self {
            Self::Instantiated { args, .. } | Self::Tuple(args) => args.iter().for_each(visit),
            Self::Function {
                params,
                return_type,
                ..
            }
            | Self::Rank2Function {
                params,
                return_type,
                ..
            } => {
                params.iter().for_each(&mut visit);
                visit(return_type);
            }
            Self::Dynamic(object) => object.types().for_each(visit),
            Self::Reference { inner, .. }
            | Self::Slice(inner)
            | Self::Array { element: inner, .. } => visit(inner),
            Self::AssociatedProjection {
                base,
                qualifier,
                args,
                ..
            } => {
                visit(base);
                args.iter().for_each(&mut visit);
                qualifier
                    .iter()
                    .flat_map(|application| &application.args)
                    .for_each(visit);
            }
            Self::Concrete(_)
            | Self::Generic(_)
            | Self::ConstValue(_)
            | Self::ConstSequence(_)
            | Self::RecordFieldProjection { .. } => {}
        }
    }

    /// Transform the immediate type operands, including protocol arguments.
    /// The caller owns binder and recursion limits.
    pub(crate) fn try_for_each_child_mut<E>(
        &mut self, mut visit: impl FnMut(&mut TypeRef) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Instantiated { args, .. } | Self::Tuple(args) => args.iter_mut().try_for_each(visit),
            Self::Function { params, return_type, .. } | Self::Rank2Function { params, return_type, .. } => {
                params.iter_mut().try_for_each(&mut visit)?;
                visit(return_type)
            }
            Self::Dynamic(object) => object.types_mut().try_for_each(visit),
            Self::Reference { inner, .. } | Self::Slice(inner) | Self::Array { element: inner, .. } => visit(inner),
            Self::AssociatedProjection { base, qualifier, args, .. } => {
                visit(base)?;
                if let Some(protocol) = qualifier { protocol.args.iter_mut().try_for_each(&mut visit)?; }
                args.iter_mut().try_for_each(visit)
            }
            Self::Concrete(_) | Self::Generic(_) | Self::ConstValue(_) | Self::ConstSequence(_)
                | Self::RecordFieldProjection { .. } => Ok(()),
        }
    }

    /// Creates a concrete type reference.
    pub fn concrete(id: TypeId) -> Self {
        TypeRef::Concrete(id)
    }

    /// Creates a generic type parameter reference.
    pub fn generic(id: TypeParamId) -> Self {
        TypeRef::Generic(id)
    }

    /// Creates an instantiated generic type.
    pub fn instantiated(base: TypeId, args: impl IntoIterator<Item = TypeRef>) -> Self {
        TypeRef::Instantiated {
            base,
            args: args.into_iter().collect(),
        }
    }

    /// Creates a reference type.
    pub fn reference(inner: TypeRef, mutability: Mutability, tier: CbgrTier) -> Self {
        TypeRef::Reference {
            inner: Box::new(inner),
            mutability,
            tier,
        }
    }

    /// Whether this type contains free generic parameters or receiver projections.
    /// Local rank-2 and existential binders do not require a caller witness.
    pub fn is_generic(&self) -> bool {
        match self {
            Self::Concrete(_) | Self::ConstValue(_) | Self::ConstSequence(_) => return false,
            Self::Generic(_) | Self::RecordFieldProjection { .. } => return true,
            _ => {}
        }
        // Stay on the current path for unary types. Wide nodes can enqueue
        // their entire argument slice in one reservation.
        let mut pending = List::new();
        let (mut ty, mut binders) = (self, 0u32);
        loop {
            match ty {
                Self::Generic(id) if u32::from(id.0) >= binders => return true,
                Self::RecordFieldProjection { .. } => return true,
                Self::Instantiated { args, .. } | Self::Tuple(args) => {
                    if let [child] = args.as_slice() {
                        ty = child;
                        continue;
                    }
                    pending.extend(args.iter().map(|arg| (arg, binders)));
                }
                Self::Function {
                    params,
                    return_type,
                    ..
                } => {
                    pending.extend(params.iter().map(|param| (param, binders)));
                    ty = return_type;
                    continue;
                }
                Self::Rank2Function {
                    type_param_count,
                    params,
                    return_type,
                    ..
                } => {
                    binders = binders.saturating_add(u32::from(*type_param_count));
                    pending.extend(params.iter().map(|param| (param, binders)));
                    ty = return_type;
                    continue;
                }
                Self::Dynamic(object) => {
                    pending.extend(object.types().map(|ty| (ty, binders.saturating_add(1))))
                }
                Self::Reference { inner, .. }
                | Self::Slice(inner)
                | Self::Array { element: inner, .. } => {
                    ty = inner;
                    continue;
                }
                Self::AssociatedProjection {
                    base,
                    qualifier,
                    args,
                    ..
                } => {
                    pending.push((base, binders));
                    pending.extend(args.iter().map(|arg| (arg, binders)));
                    pending.extend(
                        qualifier
                            .iter()
                            .flat_map(|bound| &bound.args)
                            .map(|arg| (arg, binders)),
                    );
                }
                Self::Concrete(_)
                | Self::Generic(_)
                | Self::ConstValue(_)
                | Self::ConstSequence(_) => {}
            }
            let Some(sibling) = pending.pop() else {
                return false;
            };
            (ty, binders) = sibling;
        }
    }

    /// Returns the base type ID if this is a concrete or instantiated type.
    pub fn base_type_id(&self) -> Option<TypeId> {
        match self {
            TypeRef::Concrete(id) => Some(*id),
            TypeRef::Instantiated { base, .. } => Some(*base),
            _ => None,
        }
    }
}

/// Mutability of a reference.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum Mutability {
    /// Immutable reference `&T`.
    #[default]
    Immutable = 0,
    /// Mutable reference `&mut T`.
    Mutable = 1,
}

/// CBGR tier for reference safety checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum CbgrTier {
    /// Tier 0: Runtime checked (~15ns overhead).
    #[default]
    Tier0 = 0,
    /// Tier 1: Compiler proven safe (0ns overhead).
    Tier1 = 1,
    /// Tier 2: Manual proof required (0ns overhead, unsafe).
    Tier2 = 2,
}

/// Reference capability flags for CBGR permission checking.
///
/// CBGR capability checks ensure references have required permissions before access.
/// Read/Write/Execute capabilities are verified at dereference points. The `subsumes()`
/// method checks permission inclusion (e.g., ReadWrite subsumes Read). Methods
/// `for_deref()`, `for_store()`, `for_call()` return the required capability for each operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum ReferenceCapability {
    /// Read-only access.
    Read = 0x01,
    /// Write-only access.
    Write = 0x02,
    /// Read and write access.
    ReadWrite = 0x03,
    /// Execute access (for function pointers).
    Execute = 0x04,
}

impl ReferenceCapability {
    /// Convert capability to raw flags.
    #[must_use]
    pub fn to_flags(self) -> u8 {
        self as u8
    }

    /// Check if capability includes read permission.
    #[must_use]
    pub fn can_read(self) -> bool {
        matches!(self, Self::Read | Self::ReadWrite)
    }

    /// Check if capability includes write permission.
    #[must_use]
    pub fn can_write(self) -> bool {
        matches!(self, Self::Write | Self::ReadWrite)
    }

    /// Check if capability includes execute permission.
    #[must_use]
    pub fn can_execute(self) -> bool {
        matches!(self, Self::Execute)
    }

    /// Check if one capability subsumes another.
    ///
    /// Returns true if `self` provides all permissions required by `required`.
    /// Used to verify that a reference has sufficient capabilities for an operation.
    #[must_use]
    pub fn subsumes(self, required: Self) -> bool {
        match required {
            Self::Read => self.can_read(),
            Self::Write => self.can_write(),
            Self::ReadWrite => self.can_read() && self.can_write(),
            Self::Execute => self.can_execute(),
        }
    }

    /// Get the name of this capability for diagnostics.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Write => "write",
            Self::ReadWrite => "read-write",
            Self::Execute => "execute",
        }
    }

    /// Required capability for a dereference operation.
    #[must_use]
    pub fn for_deref(is_mut: bool) -> Self {
        if is_mut { Self::ReadWrite } else { Self::Read }
    }

    /// Required capability for a store operation.
    #[must_use]
    pub fn for_store() -> Self {
        Self::Write
    }

    /// Required capability for a function pointer call.
    #[must_use]
    pub fn for_call() -> Self {
        Self::Execute
    }
}

// ============================================================================
// Type Descriptors
// ============================================================================

/// Type kind classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum TypeKind {
    /// Primitive type (Int, Float, Bool, etc.).
    #[default]
    Primitive = 0,
    /// Record/struct type.
    Record = 1,
    /// Sum/enum type.
    Sum = 2,
    /// Protocol (trait).
    Protocol = 3,
    /// Newtype wrapper.
    Newtype = 4,
    /// Tuple type.
    Tuple = 5,
    /// Unit type.
    Unit = 6,
    /// Array type.
    Array = 7,
    /// Tensor type.
    Tensor = 8,
    /// Type alias: `type Alias<T> is Target<T, ConcreteRest>;`.
    /// Stored target shape lives on `TypeDescriptor.alias_target`
    /// (a `TypeRef`).  At downstream resolution time the unifier
    /// reads the target and applies positional generic args from
    /// the alias's `type_params` — same `try_expand_alias`
    /// machinery already used for ctx-level aliases.  Without this
    /// kind, source `type IoResult<T> is Result<T, StreamError>;`
    /// silently lost the alias relation through VBC, leaving
    /// `IoResult<X>` un-unifiable with the underlying Result.
    Alias = 9,
    /// Method owner for the structural slice type `[T]`.
    Slice = 10,
    /// Method catalogue for structural function receivers. VBC 2.138.
    Function = 11,
}

impl TryFrom<u8> for TypeKind {
    type Error = u8;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(TypeKind::Primitive),
            1 => Ok(TypeKind::Record),
            2 => Ok(TypeKind::Sum),
            3 => Ok(TypeKind::Protocol),
            4 => Ok(TypeKind::Newtype),
            5 => Ok(TypeKind::Tuple),
            6 => Ok(TypeKind::Unit),
            7 => Ok(TypeKind::Array),
            8 => Ok(TypeKind::Tensor),
            9 => Ok(TypeKind::Alias),
            10 => Ok(TypeKind::Slice),
            11 => Ok(TypeKind::Function),
            _ => Err(value),
        }
    }
}

/// Visibility of types, fields, and functions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum Visibility {
    /// Private to the module.
    Private = 0,
    /// Public to all.
    #[default]
    Public = 1,
    /// Public to cog only.
    Cog = 2,
}

impl TryFrom<u8> for Visibility {
    type Error = u8;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(Visibility::Private),
            1 => Ok(Visibility::Public),
            2 => Ok(Visibility::Cog),
            _ => Err(value),
        }
    }
}

/// Variance of a type parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum Variance {
    /// Covariant: `List<Cat>` is subtype of `List<Animal>`.
    Covariant = 0,
    /// Contravariant: `Fn(Animal)` is subtype of `Fn(Cat)`.
    Contravariant = 1,
    /// Invariant: No subtyping.
    #[default]
    Invariant = 2,
}

impl TryFrom<u8> for Variance {
    type Error = u8;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(Variance::Covariant),
            1 => Ok(Variance::Contravariant),
            2 => Ok(Variance::Invariant),
            _ => Err(value),
        }
    }
}

/// Source-declared layout used by type properties, separate from object slots.
/// The producer uses the selected target's layout policy. Absence means unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclaredTypeLayout {
    /// Declared byte extent; stride additionally applies the alignment.
    pub size: u64,
    /// Power-of-two alignment in bytes.
    pub alignment: u64,
}

/// Ordered layout evidence for a record or one sum payload. Each field
/// carries both runtime and declaration types. Empty rows must not reserve
/// either type on every descriptor or on each unit variant.
pub type DescriptorFields = SmallVec<[FieldDescriptor; 0]>;

/// Type descriptor in the type table.
///
/// Contains all metadata about a type including generic parameters,
/// fields, variants, and protocol implementations.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypeDescriptor {
    /// Unique type ID.
    pub id: TypeId,
    /// Type name (index into string table).
    pub name: StringId,
    /// Type kind.
    pub kind: TypeKind,
    /// Generic type parameters (empty for concrete types).
    pub type_params: SmallVec<[TypeParamDescriptor; 2]>,
    /// Fields (for record types).
    pub fields: DescriptorFields,
    /// Variants (for sum types).
    pub variants: SmallVec<[VariantDescriptor; 0]>,
    /// Size in bytes (0 for generic types - computed at instantiation).
    pub size: u32,
    /// Alignment in bytes.
    pub alignment: u32,
    /// Constraint of the exact declaring owner. Unknown for legacy or synthetic
    /// descriptors without a declaration; never itself authorizes owned Drop.
    #[serde(default)]
    pub resource_discipline: verum_common::ResourceDiscipline,
    /// Drop function (if type needs cleanup).
    pub drop_fn: Option<u32>, // FunctionId.0
    /// Clone function (if type implements Clone).
    pub clone_fn: Option<u32>, // FunctionId.0
    /// Protocol implementations.
    pub protocols: SmallVec<[ProtocolImpl; 2]>,
    /// Open implementations declared for an unconstrained receiver parameter.
    /// The protocol owns this table so receivers introduced by clients can select it.
    #[serde(default)]
    pub blanket_implementations: verum_common::List<ProtocolImpl>,
    /// Visibility.
    pub visibility: Visibility,
    /// Alias target shape, only present for `kind ==
    /// TypeKind::Alias`.  Stored as a `TypeRef` so generic
    /// instantiations (`Result<T, StreamError>` from
    /// `type IoResult<T> is Result<T, StreamError>;`) preserve
    /// both the base type and any concretely-bound type
    /// arguments.  At alias-expansion time the consumer reads
    /// this target and substitutes positional `type_params` →
    /// concrete args at the use site. A universe-bearing target or cubical
    /// marker is carried by the source declaration and its checked spelling.
    /// Such aliases have no runtime target here.
    #[serde(default)]
    pub alias_target: Option<TypeRef>,
    /// T0533 — ALIAS-TARGET-NAME-CARRY: the source-verbatim spelling of
    /// the alias target (`"StreamError"`, `"Result<T, StreamError>"`),
    /// interned into THIS module's string table.  A CROSS-MODULE target
    /// name codegen cannot resolve to a local `TypeId` collapses `alias_
    /// target` above to `TypeRef::Concrete(TypeId::PTR)` — the identity
    /// is gone.  This preserves the name so `archive_metadata` renders it
    /// instead of the fresh-var `__opaque_type_<PTR>` placeholder that
    /// `parse_descriptor_type_string` turns into a `Type::Var` (the
    /// soundness hole: an `IoError` parameter accepted an `Int`).  Mirrors
    /// `FunctionDescriptor.return_type_name` (VBC format v2.6).  Additive
    /// VBC format v2.9; pre-2.9 archives decode `None`.
    #[serde(default)]
    pub alias_target_name: Option<StringId>,
    /// The dotted path of the FILE submodule that declared this type
    /// (`core.database.sqlite.native.ext.hooks`), interned in this
    /// module's string table. The archive's entry granularity is the
    /// DIRECTORY module (`...native.ext`), so without this carry every
    /// type in a multi-file stdlib module inherits the directory path in
    /// `archive_metadata` — `metadata_known_module_items` then reports a
    /// file-submodule (`ext.hooks`) as exporting NOTHING of its own and
    /// mounts of its payload variants die E401 (T0555 dedup fallout).
    /// `None` = the type was declared at the entry module's own top
    /// level (single-file modules, user code) — consumers fall back to
    /// the entry name. Additive VBC format v2.12; pre-2.12 archives
    /// decode `None`.
    #[serde(default)]
    pub origin_module: Option<StringId>,
    /// Single canonical flag: is this type a transparent wrapper
    /// whose values are represented at runtime as the inner value
    /// (no heap allocation, no field offsets, no type-tag preserved)?
    ///
    /// True only for the *newtype* family — declared via either of:
    ///
    ///   * `type X is T;`        — newtype-record syntax (one inner type)
    ///   * `type X is (T);`      — single-element tuple syntax
    ///
    /// False for *named-field record* types, even single-field ones:
    ///
    ///   * `type X is { f: T };` — record syntax (allocates a record
    ///                             with `f` at slot 0; type identity
    ///                             preserved for method dispatch)
    ///
    /// The distinction matters because record types carry method
    /// tables and field-name addressing — collapsing them to inner
    /// values loses both. Newtypes are pure compile-time wrappers
    /// (used for type-safe units / opaque IDs) and explicitly opt
    /// into representation transparency.
    ///
    /// SOURCE OF TRUTH: this field. The codegen-local
    /// `CodegenContext::newtype_names` HashSet is a redundant fast-
    /// lookup cache populated from this flag; both must always agree.
    #[serde(default)]
    pub is_transparent_wrapper: bool,
    /// Declaration-owned property layout. VBC 2.17; older archives carry None.
    /// This does not change object allocation or the width of stored Values.
    #[serde(default)]
    pub declared_layout: Option<DeclaredTypeLayout>,
    /// Complete declaration-owned semantic type, separate from runtime layout.
    /// Executable protocol method bodies are absent. VBC 2.31.
    #[serde(default)]
    pub source_declaration: Option<verum_ast::TypeDecl>,
    /// The ordered variants are operations of a plain source context.
    #[serde(default)]
    pub structural_context_methods: Option<verum_common::List<verum_ast::FunctionDecl>>,
    /// Exact inherent implementation headers and signatures, once per block.
    #[serde(default)]
    pub source_inherent_implementations: verum_common::List<verum_ast::source_implementation::AssociatedImplementationSource>,
}

impl TypeDescriptor {
    /// Whether this descriptor declares a refined alias (`type Label is Text { ... };`
    /// or dependent sigma type) whose nominal identity must be preserved for
    /// custom generic protocol dispatch (T2676).
    pub fn is_refined_alias(&self) -> bool {
        self.kind == TypeKind::Alias
            && self.source_declaration.as_ref().is_some_and(|source| {
                match &source.body {
                    verum_ast::TypeDeclBody::Alias(target) => {
                        matches!(target.kind, verum_ast::ty::TypeKind::Refined { .. })
                    }
                    verum_ast::TypeDeclBody::SigmaTuple(..) => true,
                    _ => false,
                }
            })
    }

    /// Whether this descriptor declares an unrefined type alias (`type Value is U64;`)
    /// with an explicit target — type-equivalent to its target even when it carries
    /// inherent or protocol blocks, unlike refined aliases (`type Label is Text { ... };`)
    /// or opaque storage aliases (`Interval`).
    pub fn is_unrefined_type_alias(&self) -> bool {
        self.kind == TypeKind::Alias
            && !self.is_refined_alias()
            && !self.is_glue_family()
            && !(self.alias_target.is_none() && self.alias_storage_target().is_some())
    }

    /// Whether an alias carries no refinement and no own/pending implementations,
    /// so normalizing it directly to its target cannot erase a nominal receiver
    /// witness (T2676).
    pub fn is_transparent_identity_alias(&self, has_pending_impls: bool) -> bool {
        self.is_unrefined_type_alias()
            && self.protocols.is_empty()
            && self.blanket_implementations.is_empty()
            && self.source_inherent_implementations.is_empty()
            && !has_pending_impls
    }

    /// The source telescope, not a nominal spelling or the storage layout,
    /// authorizes a graph carrier. The indices themselves remain on the
    /// source signature; the wire type retains the carrier argument.
    pub(crate) fn is_glue_family(&self) -> bool {
        self.kind == TypeKind::Alias
            && self.alias_target.is_none()
            && self.source_declaration.as_ref().is_some_and(|decl| {
                matches!(verum_ast::source_signature::cubical_glue_parameters(decl), Ok(Some(_)))
            })
    }

    /// The cubical interval retains its declared type identity on the wire.
    /// The endpoint instructions transfer one integer register at the ABI.
    pub fn alias_storage_target(&self) -> Option<&TypeRef> {
        if self.alias_target.is_some() {
            return self.alias_target.as_ref();
        }
        let source = self.source_declaration.as_ref()?;
        if self.kind != TypeKind::Alias
            || !source.generics.is_empty()
            || !source.value_params.is_empty()
            || source.resource_modifier.is_some()
            || source.generic_where_clause.is_some()
            || source.meta_where_clause.is_some()
        {
            return None;
        }
        let verum_ast::TypeDeclBody::Alias(target) = &source.body else { return None; };
        let marker = verum_ast::ty::CubicalTypePrimitive::of_target(target)?;
        (marker == verum_ast::ty::CubicalTypePrimitive::Interval)
            .then_some(&TypeRef::Concrete(TypeId::I64))
    }

    /// An anonymous method catalogue is distinct from a named type whose
    /// underlying layout happens to be a product.
    pub fn structural_method_kind(&self) -> Option<TypeKind> {
        match self.kind {
            kind @ (TypeKind::Array | TypeKind::Slice | TypeKind::Tuple | TypeKind::Function)
                if self.source_declaration.is_none() => Some(kind),
            _ => None,
        }
    }

    /// Named records use field construction. Only a declaration that introduces
    /// a value constructor can publish that name into another module's value scope.
    pub fn exports_value_constructor(&self) -> bool {
        matches!(self.kind, TypeKind::Record | TypeKind::Unit)
            && (self.is_transparent_wrapper || self.source_declaration.as_ref().is_some_and(|source|
                matches!(source.body, verum_ast::TypeDeclBody::Tuple(_)
                    | verum_ast::TypeDeclBody::Newtype(_) | verum_ast::TypeDeclBody::Unit)))
    }

    /// Completion may revisit an imported implementation. Only an identical
    /// row represents the same evidence after local ID remapping.
    #[cfg(feature = "codegen")]
    pub(crate) fn register_implementation(&mut self, implementation: ProtocolImpl) {
        if !self.protocols.contains(&implementation) {
            self.protocols.push(implementation);
        }
    }

    #[cfg(feature = "codegen")]
    pub(crate) fn merge_implementations(&mut self, other: &Self) {
        // Structural completion of the same declaration must retain its
        // selected lifecycle bodies along with its implementation rows.
        self.drop_fn = self.drop_fn.or(other.drop_fn);
        self.clone_fn = self.clone_fn.or(other.clone_fn);
        for implementation in &other.protocols { self.register_implementation(implementation.clone()); }
        for implementation in &other.blanket_implementations {
            if !self.blanket_implementations.contains(implementation) {
                self.blanket_implementations.push(implementation.clone());
            }
        }
        for source in &other.source_inherent_implementations {
            if !self.source_inherent_implementations.contains(source) {
                self.source_inherent_implementations.push(source.clone());
            }
        }
    }

    /// A scalar impl carrier describes a built-in, not a nominal declaration.
    /// Its kind, declared spelling, and original ID must all agree.
    pub fn canonical_scalar_type_id(&self, declared_name: &str) -> Option<TypeId> {
        (self.kind == TypeKind::Primitive)
            .then(|| TypeId::from_well_known_scalar_name(declared_name))
            .flatten()
            .filter(|id| *id == self.id)
    }

    /// Structural fixed-array method catalogues retain the canonical `TypeId::ARRAY`
    /// carrier (`TypeRef::Instantiated { base: TypeId::ARRAY, args: [T, N] }`).
    /// Named user declarations named `Array` have `source_declaration.is_some()`
    /// (and `kind != TypeKind::Array`), so they never claim `TypeId::ARRAY`.
    pub fn canonical_structural_type_id(&self, declared_name: &str) -> Option<TypeId> {
        (self.structural_method_kind() == Some(TypeKind::Array)
            && declared_name == "Array"
            && self.id == TypeId::ARRAY)
            .then_some(TypeId::ARRAY)
    }

    /// Whether a scalar descriptor contributes only implementations, without
    /// claiming independent shape, lifecycle glue or declaration policy.
    #[cfg(feature = "codegen")]
    pub(crate) fn is_impl_only_scalar_carrier(&self, declared_name: &str) -> bool {
        if self.canonical_scalar_type_id(declared_name).is_none() {
            return false;
        }
        let mut shape = self.clone();
        shape.name = StringId::EMPTY;
        shape.origin_module = None;
        shape.protocols.clear();
        shape == Self { id: self.id, kind: TypeKind::Primitive, ..Self::default() }
    }

    /// Flat collection storage has its own runtime operations. A source
    /// record carrying a module-local ID keeps its source allocation and
    /// cleanup, even when its declaration provides the standard collection.
    #[cfg(feature = "codegen")]
    pub(crate) fn permits_reserved_collection_id(
        &self,
        id: TypeId,
        name: &str,
        owner: Option<&str>,
    ) -> bool {
        if !matches!(id, TypeId::LIST | TypeId::MAP | TypeId::SET) {
            return true;
        }
        self.id == id
            && self.kind == TypeKind::Record
            && id.well_known_name() == Some(name)
            && owner.is_some_and(|owner|
                verum_common::well_known_types::WellKnownType::from_declaration(name, owner).is_some())
    }

    /// A runtime record carrier is identified by its explicit declaration,
    /// independently of the producer's local type number. An archive bundle
    /// or a same-spelled foreign record cannot establish that ownership.
    pub(crate) fn canonical_record_type_id(
        &self,
        declared_name: &str,
        declaring_owner: verum_common::Maybe<&str>,
    ) -> verum_common::Maybe<TypeId> {
        if self.kind == TypeKind::Record {
            TypeId::for_declared_record(declared_name, declaring_owner)
        } else {
            None
        }
    }
}

impl Default for TypeDescriptor {
    fn default() -> Self {
        Self {
            id: TypeId::UNIT,
            name: StringId::EMPTY,
            kind: TypeKind::Unit,
            origin_module: None,
            type_params: SmallVec::new(),
            fields: SmallVec::new(),
            variants: SmallVec::new(),
            size: 0,
            alignment: 1,
            resource_discipline: verum_common::ResourceDiscipline::Unknown,
            drop_fn: None,
            clone_fn: None,
            protocols: SmallVec::new(),
            visibility: Visibility::Public,
            alias_target: None,
            alias_target_name: None,
            // Default: NOT a transparent wrapper. Record types and sum
            // types preserve runtime identity; only `Newtype` / single-
            // element `Tuple` lowering paths flip this true.
            is_transparent_wrapper: false,
            declared_layout: None,
            source_declaration: None,
            structural_context_methods: None,
            blanket_implementations: Default::default(),
            source_inherent_implementations: Default::default(),
        }
    }
}

/// Generic type parameter descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeParamDescriptor {
    /// Parameter name (T, K, V, etc.).
    pub name: StringId,
    /// Parameter ID (unique within function/type).
    pub id: TypeParamId,
    /// Protocol bounds (T: Ord + Clone).
    pub bounds: SmallVec<[ProtocolId; 2]>,
    /// Default type (if any).
    pub default: Option<TypeRef>,
    /// Variance.
    pub variance: Variance,
    /// **Function-type bounds** (`F: fn(A) -> B`-style closure-shape
    /// constraints).  Distinct from `bounds: ProtocolId` because the
    /// payload is a structural `TypeRef`, not a nominal protocol ID.
    /// Pre-existing serialised metadata defaults to empty via
    /// `#[serde(default)]`.
    ///
    /// **Why this exists**: `from_fn<T, F: fn() -> Maybe<T>>` and every
    /// other stdlib HOF carries a closure-shape constraint on its
    /// type parameter F.  Without serialising the constraint through
    /// the precompile path, call-site closure-shape inference can't
    /// recover `Maybe<T>` as the closure body's expected return type
    /// — the canonical `Backend.None` / `Maybe.None` collision
    /// surfaces at every test site of the form
    /// `from_fn(|| if cond { Some(x) } else { None })`.
    ///
    /// Keep structural bounds out of line. Both function and type descriptors
    /// reserve space for generic parameters even when no constraint exists.
    #[serde(default)]
    pub type_bounds: SmallVec<[TypeRef; 0]>,
}

impl Default for TypeParamDescriptor {
    fn default() -> Self {
        Self {
            name: StringId::EMPTY,
            id: TypeParamId(0),
            bounds: SmallVec::new(),
            default: None,
            variance: Variance::Invariant,
            type_bounds: SmallVec::new(),
        }
    }
}

/// Complete source field access policy, distinct from coarse runtime visibility.
/// `In` names an absolute declaration-owned scope in this module's string pool.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DeclaredFieldVisibility {
    /// Default access within the declaring module.
    Private,
    /// Access from any module.
    Public,
    /// Access restricted to the declaring cog.
    Cog,
    /// Access granted to the immediate parent module.
    Super,
    /// Absolute module path in the string pool that bounds the visible subtree.
    In(StringId),
    /// Explicit `internal` policy preserved for source visibility checks.
    Internal,
    /// Explicit `protected` policy preserved when reconstructing declarations.
    Protected,
}

impl DeclaredFieldVisibility {
    /// Re-home an optional scope while preserving non-path policies. A missing
    /// scope loses authority instead of being interpreted in the target pool.
    pub fn remap_scope(self, remap: impl FnOnce(StringId) -> Option<StringId>) -> Option<Self> {
        match self {
            Self::In(scope) => remap(scope).map(Self::In),
            policy => Some(policy),
        }
    }
}

/// Field descriptor for record types.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FieldDescriptor {
    /// Field name.
    pub name: StringId,
    /// Field type.
    pub type_ref: TypeRef,
    /// Exact declared type, including reference qualifiers. `type_ref` above
    /// remains the runtime layout carrier. Missing legacy data is not ownership
    /// evidence and must not be reconstructed by interpreting pointer bits.
    #[serde(default)]
    pub declaration_type: Option<TypeRef>,
    /// Value-slot byte offset in this declaration's record or variant payload.
    /// Global field-name selectors are not layout offsets. Foreign ABI layouts
    /// are carried separately by `FfiStructLayout`.
    pub offset: u32,
    /// Coarse compatibility visibility; not authority for declaration access.
    pub visibility: Visibility,
    /// Full source policy. None means unknown (including pre-v2.25 archives),
    /// never public, regardless of the compatibility visibility above.
    #[serde(default)]
    pub declared_visibility: Option<DeclaredFieldVisibility>,
    /// Reserved predicate display text in the existing wire schema.
    /// New source emission leaves this empty. Runtime field checks require
    /// the owning TypeDescriptor.source_declaration; display text is not
    /// declaration evidence. Present since wire minor 3.
    #[serde(default)]
    pub refinement_src: StringId,
    /// Reserved predicate-binding display text; not lexical scope authority.
    #[serde(default)]
    pub refinement_binding: StringId,
    /// UNIFIED-CROSS-MODULE-TYPE-IDENTITY (T0533/T0109): the
    /// source-verbatim spelling of the field's declared type
    /// (`"MigrationStatus"`, `"List<Observation>"`), interned into
    /// THIS module's string table.  A CROSS-MODULE field type codegen
    /// cannot resolve to a local `TypeId` collapses `type_ref` above to
    /// `TypeRef::Concrete(TypeId::PTR)` (the "generic carrier") — the
    /// nominal identity is gone, and `archive_metadata` renders the
    /// field as `__opaque_type_14`, which `parse_descriptor_type_string`
    /// turns into a fresh `Type::Var` (records swallow every field; a
    /// stored-variant `match e.status` hash-falls-back to a wrong tag).
    /// This preserves the name so `archive_metadata` renders it instead.
    /// `StringId::EMPTY` when the field type is a bare generic param or a
    /// builtin whose `type_ref` already round-trips.  Mirrors
    /// `TypeDescriptor.alias_target_name` (the alias twin) and the
    /// sibling `refinement_src`.  Additive VBC format v2.9; pre-2.9
    /// archives decode `EMPTY`.
    #[serde(default)]
    pub type_name: StringId,
}

impl Default for FieldDescriptor {
    fn default() -> Self {
        Self {
            name: StringId::EMPTY,
            type_ref: TypeRef::Concrete(TypeId::UNIT),
            declaration_type: None,
            declared_visibility: None,
            offset: 0,
            visibility: Visibility::Public,
                    refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
        }
    }
}

/// Variant kind for sum types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum VariantKind {
    /// No payload: `None`, `Empty`.
    #[default]
    Unit = 0,
    /// Tuple payload: `Some(T)`, `Point(Int, Int)`.
    Tuple = 1,
    /// Record payload: `Node { left: T, right: T }`.
    Record = 2,
}

impl TryFrom<u8> for VariantKind {
    type Error = u8;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(VariantKind::Unit),
            1 => Ok(VariantKind::Tuple),
            2 => Ok(VariantKind::Record),
            _ => Err(value),
        }
    }
}

/// Variant descriptor for sum types.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VariantDescriptor {
    /// Declared dispatch contract for protocol vtable slots, absent for data variants.
    #[serde(default)]
    pub method_dispatch: Option<verum_ast::method_dispatch::MethodDispatch>,
    /// Variant name.
    pub name: StringId,
    /// Variant tag (discriminant).
    pub tag: u32,
    /// Payload type (None for unit variants).
    pub payload: Option<TypeRef>,
    /// Payload kind.
    pub kind: VariantKind,
    /// Tuple arity (for tuple variants).
    pub arity: u8,
    /// Named record fields or positional tuple payload fields (`_0`, `_1`, …).
    /// Legacy tuple descriptors may omit these and carry only `arity`.
    pub fields: DescriptorFields,
}

impl Default for VariantDescriptor {
    fn default() -> Self {
        Self {
            method_dispatch: None,
            name: StringId::EMPTY,
            tag: 0,
            payload: None,
            kind: VariantKind::Unit,
            arity: 0,
            fields: SmallVec::new(),
        }
    }
}

/// A protocol implementation head in the binder scope of its source definition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImplementationApplication {
    /// Identity of the implementation scope that binds generic references in `arguments`.
    pub scope: [u8; 32],
    /// Applied protocol arguments in declaration order, expressed in this scope.
    pub arguments: Vec<TypeRef>,
}

/// Protocol implementation for a type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProtocolImpl {
    /// Declaration-owned family telescope; runtime slots cannot encode its local binders.
    #[serde(default)]
    pub source_implementation: Option<verum_ast::source_implementation::AssociatedImplementationSource>,
    /// Protocol being implemented.
    pub protocol: ProtocolId,
    /// Methods implementing the protocol (function IDs).
    pub methods: Vec<u32>, // FunctionId.0
    /// Associated-type bindings declared by the impl block
    /// (`type Item = &T;` in `implement<T> Iterator for SliceIter<T>`),
    /// resolved against the SAME TypeParamId numbering the parent
    /// type's method descriptors use (parent `type_params` first) —
    /// so a binding's `TypeRef::Generic(0)` is the parent's first
    /// generic param by construction.
    ///
    /// Pillar-3 increment 1 (ARRAY-ITER-CONCRETIZE-1): pre-carry
    /// these bindings were DROPPED at the VBC boundary, so the
    /// archive-driven typechecker registered every stdlib protocol
    /// impl with an empty associated-types map and
    /// `try_find_associated_type` could never resolve
    /// `::Item<SliceIter<T>>` — iterator-closure params stayed
    /// `Item<_>` (E103) even when the receiver bound `T`.
    ///
    /// `#[serde(default)]` keeps freshly-built binaries able to
    /// decode PRE-CARRY archives; the bake regenerates the artefact
    /// pair wholesale under `PRECOMPILE_SCHEMA_VERSION` v11.
    #[serde(default)]
    pub associated_types: Vec<(StringId, TypeRef)>,
    /// Protocol arguments in the implementation’s own binder scope. Older
    /// descriptors have no argument evidence for a parameterized protocol.
    #[serde(default)]
    pub application: Option<ImplementationApplication>,
    /// Protocol type arguments as SOURCE-RENDERED text
    /// (`implement<T, E: Default> FromResidual<Maybe<Never>> for
    /// Result<T, E>` → `["Maybe<Never>"]`), one string per generic
    /// arg, rendered by `verum_ast::pretty::format_type` — the SAME
    /// renderer `precompile::scan_implementation_protocol_args` used,
    /// so downstream text-consumers observe identical spellings.
    ///
    /// #47 tail — the scan keyed captures by (target, protocol) and
    /// was FIRST-WINS, so the three sibling
    /// `FromResidual<…> for Result` impls all reported
    /// `["Result<Never, E>"]` and `m?` inside a Result-returning fn
    /// failed E0203 (`FromResidual<Maybe<Never>>` unfindable).
    /// Carrying per-IMPL args in the archive removes the collapse;
    /// the scan remains a fallback for pre-carry archives only.
    #[serde(default)]
    pub protocol_args_text: Vec<StringId>,
    /// Impl-level generic parameters whose bound is a FUNCTION type:
    /// `implement<I: Iterator, B, F: fn(I.Item) -> B> Iterator for
    /// MappedIter<I, F>` carries `("F", fn(::Item<I>) -> B)`.
    ///
    /// Without it the typechecker cannot recover `B` from a concrete
    /// receiver, so `type Item = B` never reduces and the parameter it
    /// appears in accepts anything. The whole impl generic list used to
    /// stop at this boundary — the archive reported `params=0` for every
    /// stdlib impl — which is the same loss `associated_types` above was
    /// added to repair, one level out (T0997).
    ///
    /// Both halves are StringIds — the parameter's name and the bound
    /// rendered in SOURCE spelling (`fn(::Item<I>) -> B`). Text rather
    /// than a `TypeRef` on purpose: a TypeRef's `Generic(n)` indices are
    /// meaningless without the impl's own parameter list, which is the
    /// very thing being carried, and the metadata format this feeds
    /// (`GenericParam::bounds`) is already text.
    pub type_param_fn_bounds: Vec<(StringId, StringId)>,
}

impl ProtocolImpl {
    /// Move implementation evidence into the destination string table.
    pub(crate) fn remap_strings<E>(
        &mut self,
        mut remap: impl FnMut(StringId) -> Result<StringId, E>,
    ) -> Result<(), E> {
        for (name, _) in &mut self.associated_types {
            *name = remap(*name)?;
        }
        for argument in &mut self.protocol_args_text {
            *argument = remap(*argument)?;
        }
        for (parameter, bound) in &mut self.type_param_fn_bounds {
            *parameter = remap(*parameter)?;
            *bound = remap(*bound)?;
        }
        Ok(())
    }
}

// ============================================================================
// Computational Properties
// ============================================================================

bitflags! {
    /// Computational properties (inferred, not effects).
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
    pub struct PropertySet: u16 {
        /// No side effects.
        const PURE = 0b0000_0001;
        /// Performs I/O.
        const IO = 0b0000_0010;
        /// Async function.
        const ASYNC = 0b0000_0100;
        /// Can fail (returns Result).
        const FALLIBLE = 0b0000_1000;
        /// Mutates references.
        const MUTATES = 0b0001_0000;
        /// Heap allocations.
        const ALLOCATES = 0b0010_0000;
        /// May not return (panic, loop).
        const DIVERGES = 0b0100_0000;
        /// Uses GPU operations.
        const GPU = 0b1000_0000;
        /// Generator function (fn*). Functions with this property use Yield to suspend
        /// execution and produce values lazily via the Iterator protocol.
        const GENERATOR = 0b0001_0000_0000;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ========================================================================
    // StringId Tests
    // ========================================================================

    #[test]
    fn test_string_id_empty_constant() {
        assert_eq!(StringId::EMPTY, StringId(0));
    }

    #[test]
    fn test_string_id_default() {
        assert_eq!(StringId::default(), StringId(0));
    }

    #[test]
    fn test_string_id_equality() {
        assert_eq!(StringId(42), StringId(42));
        assert_ne!(StringId(1), StringId(2));
    }

    #[test]
    fn test_string_id_clone() {
        let id = StringId(100);
        let cloned = id;
        assert_eq!(id, cloned);
    }

    #[test]
    fn test_string_id_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(StringId(1));
        set.insert(StringId(2));
        set.insert(StringId(1)); // duplicate
        assert_eq!(set.len(), 2);
    }

    // ========================================================================
    // TypeId Constants Tests
    // ========================================================================

    #[test]
    fn test_type_id_constants_values() {
        assert_eq!(TypeId::UNIT.0, 0);
        assert_eq!(TypeId::BOOL.0, 1);
        assert_eq!(TypeId::INT.0, 2);
        assert_eq!(TypeId::FLOAT.0, 3);
        assert_eq!(TypeId::TEXT.0, 4);
        assert_eq!(TypeId::NEVER.0, 5);
        assert_eq!(TypeId::U8.0, 6);
        assert_eq!(TypeId::U16.0, 7);
        assert_eq!(TypeId::U32.0, 8);
        assert_eq!(TypeId::U64.0, 9);
        assert_eq!(TypeId::I8.0, 10);
        assert_eq!(TypeId::I16.0, 11);
        assert_eq!(TypeId::I32.0, 12);
        assert_eq!(TypeId::F32.0, 13);
        assert_eq!(TypeId::PTR.0, 14);
        assert_eq!(TypeId::RESERVED.0, 15);
    }

    #[test]
    fn test_type_id_first_user() {
        // T0272 bumped FIRST_USER 17 -> 19 (I128=17, U128=18), mirroring the
        // CHAR=16 bump that took it 16 -> 17.
        assert_eq!(TypeId::FIRST_USER, 19);
        assert_eq!(TypeId::CHAR.0, 16);
        assert_eq!(TypeId::I128.0, 17);
        assert_eq!(TypeId::U128.0, 18);
        assert!(TypeId::I128.is_integer() && TypeId::I128.is_numeric());
        assert!(TypeId::U128.is_integer() && TypeId::U128.is_numeric());
    }

    #[test]
    fn test_builtin_types() {
        // All built-in types should return true
        assert!(TypeId::UNIT.is_builtin());
        assert!(TypeId::BOOL.is_builtin());
        assert!(TypeId::INT.is_builtin());
        assert!(TypeId::FLOAT.is_builtin());
        assert!(TypeId::TEXT.is_builtin());
        assert!(TypeId::NEVER.is_builtin());
        assert!(TypeId::U8.is_builtin());
        assert!(TypeId::U16.is_builtin());
        assert!(TypeId::U32.is_builtin());
        assert!(TypeId::U64.is_builtin());
        assert!(TypeId::I8.is_builtin());
        assert!(TypeId::I16.is_builtin());
        assert!(TypeId::I32.is_builtin());
        assert!(TypeId::F32.is_builtin());
        assert!(TypeId::PTR.is_builtin());
        assert!(TypeId::RESERVED.is_builtin());
        // I128=17 / U128=18 are builtin as of T0272.
        assert!(TypeId::I128.is_builtin());
        assert!(TypeId::U128.is_builtin());

        // User types should return false (FIRST_USER bumped to 19 when
        // TypeId::I128=17 / U128=18 were added — cf. the CHAR=16 bump to 17).
        assert!(!TypeId(19).is_builtin());
        assert!(!TypeId(100).is_builtin());
        assert!(!TypeId(u32::MAX).is_builtin());
    }

    #[test]
    fn test_numeric_types() {
        // Integer types
        assert!(TypeId::INT.is_numeric());
        assert!(TypeId::U8.is_numeric());
        assert!(TypeId::U16.is_numeric());
        assert!(TypeId::U32.is_numeric());
        assert!(TypeId::U64.is_numeric());
        assert!(TypeId::I8.is_numeric());
        assert!(TypeId::I16.is_numeric());
        assert!(TypeId::I32.is_numeric());

        // Float types
        assert!(TypeId::FLOAT.is_numeric());
        assert!(TypeId::F32.is_numeric());

        // Non-numeric types
        assert!(!TypeId::UNIT.is_numeric());
        assert!(!TypeId::BOOL.is_numeric());
        assert!(!TypeId::TEXT.is_numeric());
        assert!(!TypeId::NEVER.is_numeric());
        assert!(!TypeId::PTR.is_numeric());
        assert!(!TypeId::RESERVED.is_numeric());
        assert!(!TypeId(100).is_numeric());
    }

    #[test]
    fn test_integer_types() {
        // Integer types
        assert!(TypeId::INT.is_integer());
        assert!(TypeId::U8.is_integer());
        assert!(TypeId::U16.is_integer());
        assert!(TypeId::U32.is_integer());
        assert!(TypeId::U64.is_integer());
        assert!(TypeId::I8.is_integer());
        assert!(TypeId::I16.is_integer());
        assert!(TypeId::I32.is_integer());

        // Non-integer types
        assert!(!TypeId::FLOAT.is_integer());
        assert!(!TypeId::F32.is_integer());
        assert!(!TypeId::UNIT.is_integer());
        assert!(!TypeId::BOOL.is_integer());
        assert!(!TypeId::TEXT.is_integer());
    }

    #[test]
    fn test_float_types() {
        assert!(TypeId::FLOAT.is_float());
        assert!(TypeId::F32.is_float());

        assert!(!TypeId::INT.is_float());
        assert!(!TypeId::U8.is_float());
        assert!(!TypeId::BOOL.is_float());
    }

    #[test]
    fn test_type_id_default() {
        assert_eq!(TypeId::default(), TypeId(0));
    }

    #[test]
    fn test_type_id_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(TypeId::INT);
        set.insert(TypeId::FLOAT);
        set.insert(TypeId::INT); // duplicate
        assert_eq!(set.len(), 2);
    }

    // ========================================================================
    // TypeParamId Tests
    // ========================================================================

    #[test]
    fn test_type_param_id_default() {
        assert_eq!(TypeParamId::default(), TypeParamId(0));
    }

    #[test]
    fn test_type_param_id_equality() {
        assert_eq!(TypeParamId(0), TypeParamId(0));
        assert_ne!(TypeParamId(0), TypeParamId(1));
    }

    // ========================================================================
    // ProtocolId Tests
    // ========================================================================

    #[test]
    fn test_protocol_id_default() {
        assert_eq!(ProtocolId::default(), ProtocolId(0));
    }

    #[test]
    fn test_protocol_id_equality() {
        assert_eq!(ProtocolId(42), ProtocolId(42));
        assert_ne!(ProtocolId(1), ProtocolId(2));
    }

    // ========================================================================
    // ContextRef Tests
    // ========================================================================

    #[test]
    fn test_context_ref_default() {
        assert_eq!(ContextRef::default(), ContextRef(0));
    }

    #[test]
    fn test_context_ref_equality() {
        assert_eq!(ContextRef(10), ContextRef(10));
        assert_ne!(ContextRef(1), ContextRef(2));
    }

    // ========================================================================
    // TypeRef Variants Tests
    // ========================================================================

    #[test]
    fn test_type_ref_concrete() {
        let tr = TypeRef::Concrete(TypeId::INT);
        assert_eq!(tr, TypeRef::concrete(TypeId::INT));
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), Some(TypeId::INT));
    }

    #[test]
    fn test_type_ref_generic() {
        let tr = TypeRef::Generic(TypeParamId(0));
        assert_eq!(tr, TypeRef::generic(TypeParamId(0)));
        assert!(tr.is_generic());
        assert_eq!(tr.base_type_id(), None);
    }

    #[test]
    fn test_type_ref_instantiated() {
        let tr = TypeRef::instantiated(TypeId(100), vec![TypeRef::Concrete(TypeId::INT)]);
        match &tr {
            TypeRef::Instantiated { base, args } => {
                assert_eq!(*base, TypeId(100));
                assert_eq!(args.len(), 1);
                assert_eq!(args[0], TypeRef::Concrete(TypeId::INT));
            }
            _ => panic!("Expected Instantiated variant"),
        }
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), Some(TypeId(100)));
    }

    #[test]
    fn test_type_ref_instantiated_with_generic_args() {
        let tr = TypeRef::Instantiated {
            base: TypeId(100),
            args: vec![TypeRef::Generic(TypeParamId(0))],
        };
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_function() {
        let tr = TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Concrete(TypeId::INT)],
            return_type: Box::new(TypeRef::Concrete(TypeId::BOOL)),
            contexts: SmallVec::new(),
        };
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), None);
    }

    #[test]
    fn test_type_ref_function_with_generic_param() {
        let tr = TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Generic(TypeParamId(0))],
            return_type: Box::new(TypeRef::Concrete(TypeId::BOOL)),
            contexts: SmallVec::new(),
        };
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_function_with_generic_return() {
        let tr = TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Concrete(TypeId::INT)],
            return_type: Box::new(TypeRef::Generic(TypeParamId(0))),
            contexts: SmallVec::new(),
        };
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_function_with_contexts() {
        let mut contexts = SmallVec::new();
        contexts.push(ContextRef(1));
        contexts.push(ContextRef(2));
        let tr = TypeRef::Function {
            is_async: false,
            params: vec![],
            return_type: Box::new(TypeRef::Concrete(TypeId::UNIT)),
            contexts,
        };
        match &tr {
            TypeRef::Function { contexts, .. } => {
                assert_eq!(contexts.len(), 2);
            }
            _ => panic!("Expected Function variant"),
        }
    }

    #[test]
    fn test_type_ref_reference() {
        let tr = TypeRef::reference(
            TypeRef::Concrete(TypeId::INT),
            Mutability::Immutable,
            CbgrTier::Tier0,
        );
        match &tr {
            TypeRef::Reference {
                inner,
                mutability,
                tier,
            } => {
                assert_eq!(**inner, TypeRef::Concrete(TypeId::INT));
                assert_eq!(*mutability, Mutability::Immutable);
                assert_eq!(*tier, CbgrTier::Tier0);
            }
            _ => panic!("Expected Reference variant"),
        }
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), None);
    }

    #[test]
    fn test_type_ref_reference_with_generic_inner() {
        let tr = TypeRef::Reference {
            inner: Box::new(TypeRef::Generic(TypeParamId(0))),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier1,
        };
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_tuple() {
        let tr = TypeRef::Tuple(vec![
            TypeRef::Concrete(TypeId::INT),
            TypeRef::Concrete(TypeId::FLOAT),
        ]);
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), None);
    }

    #[test]
    fn test_type_ref_tuple_empty() {
        let tr = TypeRef::Tuple(vec![]);
        assert!(!tr.is_generic());
    }

    #[test]
    fn test_type_ref_tuple_with_generic() {
        let tr = TypeRef::Tuple(vec![
            TypeRef::Concrete(TypeId::INT),
            TypeRef::Generic(TypeParamId(0)),
        ]);
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_array() {
        let tr = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 10,
        };
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), None);
    }

    #[test]
    fn test_type_ref_array_with_generic_element() {
        let tr = TypeRef::Array {
            element: Box::new(TypeRef::Generic(TypeParamId(0))),
            length: 5,
        };
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_slice() {
        let tr = TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)));
        assert!(!tr.is_generic());
        assert_eq!(tr.base_type_id(), None);
    }

    #[test]
    fn test_type_ref_slice_with_generic() {
        let tr = TypeRef::Slice(Box::new(TypeRef::Generic(TypeParamId(0))));
        assert!(tr.is_generic());
    }

    #[test]
    fn test_type_ref_default() {
        let tr = TypeRef::default();
        assert_eq!(tr, TypeRef::Concrete(TypeId::UNIT));
    }

    #[test]
    fn test_type_ref_is_generic() {
        let concrete = TypeRef::Concrete(TypeId::INT);
        assert!(!concrete.is_generic());

        let generic = TypeRef::Generic(TypeParamId(0));
        assert!(generic.is_generic());

        let instantiated = TypeRef::Instantiated {
            base: TypeId(100),
            args: vec![TypeRef::Concrete(TypeId::INT)],
        };
        assert!(!instantiated.is_generic());

        let generic_instantiated = TypeRef::Instantiated {
            base: TypeId(100),
            args: vec![TypeRef::Generic(TypeParamId(0))],
        };
        assert!(generic_instantiated.is_generic());
    }

    #[test]
    fn test_type_ref_nested_generics() {
        // List<Map<K, V>> where K and V are generic
        let inner = TypeRef::Instantiated {
            base: TypeId(101), // Map
            args: vec![
                TypeRef::Generic(TypeParamId(0)),
                TypeRef::Generic(TypeParamId(1)),
            ],
        };
        let outer = TypeRef::Instantiated {
            base: TypeId(100), // List
            args: vec![inner],
        };
        assert!(outer.is_generic());
    }

    #[test]
    fn test_type_ref_equality() {
        let a = TypeRef::Concrete(TypeId::INT);
        let b = TypeRef::Concrete(TypeId::INT);
        let c = TypeRef::Concrete(TypeId::FLOAT);
        assert_eq!(a, b);
        assert_ne!(a, c);
    }

    #[test]
    fn test_type_ref_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(TypeRef::Concrete(TypeId::INT));
        set.insert(TypeRef::Concrete(TypeId::FLOAT));
        set.insert(TypeRef::Concrete(TypeId::INT)); // duplicate
        assert_eq!(set.len(), 2);
    }

    // ========================================================================
    // Mutability Tests
    // ========================================================================

    #[test]
    fn test_mutability_values() {
        assert_eq!(Mutability::Immutable as u8, 0);
        assert_eq!(Mutability::Mutable as u8, 1);
    }

    #[test]
    fn test_mutability_default() {
        assert_eq!(Mutability::default(), Mutability::Immutable);
    }

    #[test]
    fn test_mutability_equality() {
        assert_eq!(Mutability::Immutable, Mutability::Immutable);
        assert_eq!(Mutability::Mutable, Mutability::Mutable);
        assert_ne!(Mutability::Immutable, Mutability::Mutable);
    }

    #[test]
    fn test_mutability_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(Mutability::Immutable);
        set.insert(Mutability::Mutable);
        assert_eq!(set.len(), 2);
    }

    // ========================================================================
    // CbgrTier Tests
    // ========================================================================

    #[test]
    fn test_cbgr_tier_values() {
        assert_eq!(CbgrTier::Tier0 as u8, 0);
        assert_eq!(CbgrTier::Tier1 as u8, 1);
        assert_eq!(CbgrTier::Tier2 as u8, 2);
    }

    #[test]
    fn test_cbgr_tier() {
        assert_eq!(CbgrTier::default(), CbgrTier::Tier0);
        assert_eq!(CbgrTier::Tier0 as u8, 0);
        assert_eq!(CbgrTier::Tier1 as u8, 1);
        assert_eq!(CbgrTier::Tier2 as u8, 2);
    }

    #[test]
    fn test_cbgr_tier_equality() {
        assert_eq!(CbgrTier::Tier0, CbgrTier::Tier0);
        assert_ne!(CbgrTier::Tier0, CbgrTier::Tier1);
        assert_ne!(CbgrTier::Tier1, CbgrTier::Tier2);
    }

    #[test]
    fn test_cbgr_tier_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CbgrTier::Tier0);
        set.insert(CbgrTier::Tier1);
        set.insert(CbgrTier::Tier2);
        assert_eq!(set.len(), 3);
    }

    // ========================================================================
    // TypeKind Tests
    // ========================================================================

    #[test]
    fn test_type_kind_values() {
        assert_eq!(TypeKind::Primitive as u8, 0);
        assert_eq!(TypeKind::Record as u8, 1);
        assert_eq!(TypeKind::Sum as u8, 2);
        assert_eq!(TypeKind::Protocol as u8, 3);
        assert_eq!(TypeKind::Newtype as u8, 4);
        assert_eq!(TypeKind::Tuple as u8, 5);
        assert_eq!(TypeKind::Unit as u8, 6);
        assert_eq!(TypeKind::Array as u8, 7);
        assert_eq!(TypeKind::Tensor as u8, 8);
        assert_eq!(TypeKind::Alias as u8, 9);
        assert_eq!(TypeKind::Slice as u8, 10);
        assert_eq!(TypeKind::Function as u8, 11);
    }

    #[test]
    fn test_type_kind_default() {
        assert_eq!(TypeKind::default(), TypeKind::Primitive);
    }

    #[test]
    fn test_type_kind_try_from_valid() {
        assert_eq!(TypeKind::try_from(0), Ok(TypeKind::Primitive));
        assert_eq!(TypeKind::try_from(1), Ok(TypeKind::Record));
        assert_eq!(TypeKind::try_from(2), Ok(TypeKind::Sum));
        assert_eq!(TypeKind::try_from(3), Ok(TypeKind::Protocol));
        assert_eq!(TypeKind::try_from(4), Ok(TypeKind::Newtype));
        assert_eq!(TypeKind::try_from(5), Ok(TypeKind::Tuple));
        assert_eq!(TypeKind::try_from(6), Ok(TypeKind::Unit));
        assert_eq!(TypeKind::try_from(7), Ok(TypeKind::Array));
        assert_eq!(TypeKind::try_from(8), Ok(TypeKind::Tensor));
        assert_eq!(TypeKind::try_from(9), Ok(TypeKind::Alias));
        assert_eq!(TypeKind::try_from(10), Ok(TypeKind::Slice));
        assert_eq!(TypeKind::try_from(11), Ok(TypeKind::Function));
    }

    #[test]
    fn test_type_kind_try_from_invalid() {
        assert_eq!(TypeKind::try_from(12), Err(12));
        assert_eq!(TypeKind::try_from(100), Err(100));
        assert_eq!(TypeKind::try_from(255), Err(255));
    }

    #[test]
    fn test_type_kind_equality() {
        assert_eq!(TypeKind::Record, TypeKind::Record);
        assert_ne!(TypeKind::Record, TypeKind::Sum);
    }

    #[test]
    fn test_type_kind_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(TypeKind::Primitive);
        set.insert(TypeKind::Record);
        set.insert(TypeKind::Sum);
        assert_eq!(set.len(), 3);
    }

    // ========================================================================
    // VariantKind Tests
    // ========================================================================

    #[test]
    fn test_variant_kind_values() {
        assert_eq!(VariantKind::Unit as u8, 0);
        assert_eq!(VariantKind::Tuple as u8, 1);
        assert_eq!(VariantKind::Record as u8, 2);
    }

    #[test]
    fn test_variant_kind_default() {
        assert_eq!(VariantKind::default(), VariantKind::Unit);
    }

    #[test]
    fn test_variant_kind_try_from_valid() {
        assert_eq!(VariantKind::try_from(0), Ok(VariantKind::Unit));
        assert_eq!(VariantKind::try_from(1), Ok(VariantKind::Tuple));
        assert_eq!(VariantKind::try_from(2), Ok(VariantKind::Record));
    }

    #[test]
    fn test_variant_kind_try_from_invalid() {
        assert_eq!(VariantKind::try_from(3), Err(3));
        assert_eq!(VariantKind::try_from(100), Err(100));
        assert_eq!(VariantKind::try_from(255), Err(255));
    }

    #[test]
    fn test_variant_kind_equality() {
        assert_eq!(VariantKind::Tuple, VariantKind::Tuple);
        assert_ne!(VariantKind::Tuple, VariantKind::Record);
    }

    #[test]
    fn test_variant_kind_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(VariantKind::Unit);
        set.insert(VariantKind::Tuple);
        set.insert(VariantKind::Record);
        assert_eq!(set.len(), 3);
    }

    // ========================================================================
    // Visibility Tests
    // ========================================================================

    #[test]
    fn test_visibility_values() {
        assert_eq!(Visibility::Private as u8, 0);
        assert_eq!(Visibility::Public as u8, 1);
        assert_eq!(Visibility::Cog as u8, 2);
    }

    #[test]
    fn test_visibility_default() {
        assert_eq!(Visibility::default(), Visibility::Public);
    }

    #[test]
    fn test_visibility_try_from_valid() {
        assert_eq!(Visibility::try_from(0), Ok(Visibility::Private));
        assert_eq!(Visibility::try_from(1), Ok(Visibility::Public));
        assert_eq!(Visibility::try_from(2), Ok(Visibility::Cog));
    }

    #[test]
    fn test_visibility_try_from_invalid() {
        assert_eq!(Visibility::try_from(3), Err(3));
        assert_eq!(Visibility::try_from(100), Err(100));
        assert_eq!(Visibility::try_from(255), Err(255));
    }

    #[test]
    fn test_visibility_equality() {
        assert_eq!(Visibility::Public, Visibility::Public);
        assert_ne!(Visibility::Public, Visibility::Private);
    }

    #[test]
    fn test_visibility_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(Visibility::Private);
        set.insert(Visibility::Public);
        set.insert(Visibility::Cog);
        assert_eq!(set.len(), 3);
    }

    // ========================================================================
    // Variance Tests
    // ========================================================================

    #[test]
    fn test_variance_values() {
        assert_eq!(Variance::Covariant as u8, 0);
        assert_eq!(Variance::Contravariant as u8, 1);
        assert_eq!(Variance::Invariant as u8, 2);
    }

    #[test]
    fn test_variance_default() {
        assert_eq!(Variance::default(), Variance::Invariant);
    }

    #[test]
    fn test_variance_try_from_valid() {
        assert_eq!(Variance::try_from(0), Ok(Variance::Covariant));
        assert_eq!(Variance::try_from(1), Ok(Variance::Contravariant));
        assert_eq!(Variance::try_from(2), Ok(Variance::Invariant));
    }

    #[test]
    fn test_variance_try_from_invalid() {
        assert_eq!(Variance::try_from(3), Err(3));
        assert_eq!(Variance::try_from(100), Err(100));
        assert_eq!(Variance::try_from(255), Err(255));
    }

    #[test]
    fn test_variance_equality() {
        assert_eq!(Variance::Covariant, Variance::Covariant);
        assert_ne!(Variance::Covariant, Variance::Contravariant);
    }

    #[test]
    fn test_variance_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(Variance::Covariant);
        set.insert(Variance::Contravariant);
        set.insert(Variance::Invariant);
        assert_eq!(set.len(), 3);
    }

    // ========================================================================
    // PropertySet Tests
    // ========================================================================

    #[test]
    fn test_property_set_individual_flags() {
        assert_eq!(PropertySet::PURE.bits(), 0b0000_0001);
        assert_eq!(PropertySet::IO.bits(), 0b0000_0010);
        assert_eq!(PropertySet::ASYNC.bits(), 0b0000_0100);
        assert_eq!(PropertySet::FALLIBLE.bits(), 0b0000_1000);
        assert_eq!(PropertySet::MUTATES.bits(), 0b0001_0000);
        assert_eq!(PropertySet::ALLOCATES.bits(), 0b0010_0000);
        assert_eq!(PropertySet::DIVERGES.bits(), 0b0100_0000);
        assert_eq!(PropertySet::GPU.bits(), 0b1000_0000);
    }

    #[test]
    fn test_property_set_default() {
        assert_eq!(PropertySet::default(), PropertySet::empty());
        assert!(PropertySet::default().is_empty());
    }

    #[test]
    fn test_property_set() {
        let props = PropertySet::PURE | PropertySet::ALLOCATES;
        assert!(props.contains(PropertySet::PURE));
        assert!(props.contains(PropertySet::ALLOCATES));
        assert!(!props.contains(PropertySet::IO));
    }

    #[test]
    fn test_property_set_union() {
        let a = PropertySet::PURE | PropertySet::IO;
        let b = PropertySet::ASYNC | PropertySet::FALLIBLE;
        let union = a | b;
        assert!(union.contains(PropertySet::PURE));
        assert!(union.contains(PropertySet::IO));
        assert!(union.contains(PropertySet::ASYNC));
        assert!(union.contains(PropertySet::FALLIBLE));
    }

    #[test]
    fn test_property_set_intersection() {
        let a = PropertySet::PURE | PropertySet::IO | PropertySet::ASYNC;
        let b = PropertySet::IO | PropertySet::ASYNC | PropertySet::FALLIBLE;
        let intersection = a & b;
        assert!(!intersection.contains(PropertySet::PURE));
        assert!(intersection.contains(PropertySet::IO));
        assert!(intersection.contains(PropertySet::ASYNC));
        assert!(!intersection.contains(PropertySet::FALLIBLE));
    }

    #[test]
    fn test_property_set_difference() {
        let a = PropertySet::PURE | PropertySet::IO | PropertySet::ASYNC;
        let b = PropertySet::IO;
        let diff = a - b;
        assert!(diff.contains(PropertySet::PURE));
        assert!(!diff.contains(PropertySet::IO));
        assert!(diff.contains(PropertySet::ASYNC));
    }

    #[test]
    fn test_property_set_complement() {
        let a = PropertySet::PURE;
        let complement = !a;
        assert!(!complement.contains(PropertySet::PURE));
        assert!(complement.contains(PropertySet::IO));
        assert!(complement.contains(PropertySet::ASYNC));
    }

    #[test]
    fn test_property_set_all_flags() {
        let all = PropertySet::PURE
            | PropertySet::IO
            | PropertySet::ASYNC
            | PropertySet::FALLIBLE
            | PropertySet::MUTATES
            | PropertySet::ALLOCATES
            | PropertySet::DIVERGES
            | PropertySet::GPU;
        assert!(all.contains(PropertySet::PURE));
        assert!(all.contains(PropertySet::IO));
        assert!(all.contains(PropertySet::ASYNC));
        assert!(all.contains(PropertySet::FALLIBLE));
        assert!(all.contains(PropertySet::MUTATES));
        assert!(all.contains(PropertySet::ALLOCATES));
        assert!(all.contains(PropertySet::DIVERGES));
        assert!(all.contains(PropertySet::GPU));
    }

    #[test]
    fn test_property_set_empty() {
        let empty = PropertySet::empty();
        assert!(empty.is_empty());
        assert!(!empty.contains(PropertySet::PURE));
    }

    #[test]
    fn test_property_set_insert_remove() {
        let mut props = PropertySet::empty();
        props.insert(PropertySet::PURE);
        assert!(props.contains(PropertySet::PURE));
        props.remove(PropertySet::PURE);
        assert!(!props.contains(PropertySet::PURE));
    }

    #[test]
    fn test_property_set_toggle() {
        let mut props = PropertySet::PURE;
        props.toggle(PropertySet::PURE);
        assert!(!props.contains(PropertySet::PURE));
        props.toggle(PropertySet::PURE);
        assert!(props.contains(PropertySet::PURE));
    }

    #[test]
    fn test_property_set_equality() {
        let a = PropertySet::PURE | PropertySet::IO;
        let b = PropertySet::PURE | PropertySet::IO;
        let c = PropertySet::PURE;
        assert_eq!(a, b);
        assert_ne!(a, c);
    }

    #[test]
    fn test_property_set_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(PropertySet::PURE);
        set.insert(PropertySet::IO);
        set.insert(PropertySet::PURE); // duplicate
        assert_eq!(set.len(), 2);
    }

    // ========================================================================
    // TypeDescriptor Tests
    // ========================================================================

    #[test]
    fn test_type_descriptor_default() {
        let td = TypeDescriptor::default();
        assert_eq!(td.id, TypeId::UNIT);
        assert_eq!(td.name, StringId::EMPTY);
        assert_eq!(td.kind, TypeKind::Unit);
        assert!(td.type_params.is_empty());
        assert!(td.fields.is_empty());
        assert!(td.variants.is_empty());
        assert_eq!(td.size, 0);
        assert_eq!(td.alignment, 1);
        assert!(td.drop_fn.is_none());
        assert!(td.clone_fn.is_none());
        assert!(td.protocols.is_empty());
        assert_eq!(td.visibility, Visibility::Public);
    }

    #[test]
    fn test_type_descriptor_with_fields() {
        let mut td = TypeDescriptor::default();
        td.kind = TypeKind::Record;
        td.fields.push(FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
            name: StringId(1),
            type_ref: TypeRef::Concrete(TypeId::INT),
            offset: 0,
            visibility: Visibility::Public,
        });
        td.fields.push(FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
            name: StringId(2),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
            offset: 8,
            visibility: Visibility::Private,
        });
        assert_eq!(td.fields.len(), 2);
    }

    #[test]
    fn test_type_descriptor_with_variants() {
        let mut td = TypeDescriptor::default();
        td.kind = TypeKind::Sum;
        td.variants.push(VariantDescriptor {
            method_dispatch: None,
            name: StringId(1),
            tag: 0,
            payload: None,
            kind: VariantKind::Unit,
            arity: 0,
            fields: SmallVec::new(),
        });
        td.variants.push(VariantDescriptor {
            method_dispatch: None,
            name: StringId(2),
            tag: 1,
            payload: Some(TypeRef::Concrete(TypeId::INT)),
            kind: VariantKind::Tuple,
            arity: 1,
            fields: SmallVec::new(),
        });
        assert_eq!(td.variants.len(), 2);
    }

    #[test]
    fn test_type_descriptor_with_type_params() {
        let mut td = TypeDescriptor::default();
        td.type_params.push(TypeParamDescriptor {
            name: StringId(10),
            id: TypeParamId(0),
            bounds: SmallVec::new(),
            default: None,
            variance: Variance::Covariant,
            type_bounds: smallvec::SmallVec::new(),
        });
        assert_eq!(td.type_params.len(), 1);
    }

    #[test]
    fn test_type_descriptor_with_protocols() {
        let mut td = TypeDescriptor::default();
        td.protocols.push(ProtocolImpl {
            source_implementation: None,
            protocol: ProtocolId(100),
            methods: vec![1, 2, 3],
            associated_types: Vec::new(),
            application: None,
            protocol_args_text: Vec::new(),
                    type_param_fn_bounds: Vec::new(),
        });
        assert_eq!(td.protocols.len(), 1);
        assert_eq!(td.protocols[0].methods.len(), 3);
    }

    #[test]
    fn test_type_descriptor_equality() {
        let a = TypeDescriptor::default();
        let b = TypeDescriptor::default();
        assert_eq!(a, b);
    }

    // ========================================================================
    // TypeParamDescriptor Tests
    // ========================================================================

    #[test]
    fn test_type_param_descriptor_default() {
        let tpd = TypeParamDescriptor::default();
        assert_eq!(tpd.name, StringId::EMPTY);
        assert_eq!(tpd.id, TypeParamId(0));
        assert!(tpd.bounds.is_empty());
        assert!(tpd.default.is_none());
        assert_eq!(tpd.variance, Variance::Invariant);
    }

    #[test]
    fn test_type_param_descriptor_with_bounds() {
        let mut tpd = TypeParamDescriptor::default();
        tpd.bounds.push(ProtocolId(1));
        tpd.bounds.push(ProtocolId(2));
        assert_eq!(tpd.bounds.len(), 2);
    }

    #[test]
    fn test_type_param_descriptor_with_default() {
        let mut tpd = TypeParamDescriptor::default();
        tpd.default = Some(TypeRef::Concrete(TypeId::INT));
        assert!(tpd.default.is_some());
    }

    // ========================================================================
    // FieldDescriptor Tests
    // ========================================================================

    #[test]
    fn test_field_descriptor_default() {
        let fd = FieldDescriptor::default();
        assert_eq!(fd.name, StringId::EMPTY);
        assert_eq!(fd.type_ref, TypeRef::Concrete(TypeId::UNIT));
        assert_eq!(fd.offset, 0);
        assert_eq!(fd.visibility, Visibility::Public);
    }

    #[test]
    fn test_field_descriptor_custom() {
        let fd = FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
            name: StringId(42),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
            offset: 16,
            visibility: Visibility::Private,
        };
        assert_eq!(fd.name, StringId(42));
        assert_eq!(fd.offset, 16);
        assert_eq!(fd.visibility, Visibility::Private);
    }

    // ========================================================================
    // VariantDescriptor Tests
    // ========================================================================

    #[test]
    fn test_variant_descriptor_default() {
        let vd = VariantDescriptor::default();
        assert_eq!(vd.name, StringId::EMPTY);
        assert_eq!(vd.tag, 0);
        assert!(vd.payload.is_none());
        assert_eq!(vd.kind, VariantKind::Unit);
        assert_eq!(vd.arity, 0);
        assert!(vd.fields.is_empty());
    }

    #[test]
    fn test_variant_descriptor_unit() {
        let vd = VariantDescriptor {
            method_dispatch: None,
            name: StringId(1),
            tag: 0,
            payload: None,
            kind: VariantKind::Unit,
            arity: 0,
            fields: SmallVec::new(),
        };
        assert_eq!(vd.kind, VariantKind::Unit);
        assert!(vd.payload.is_none());
    }

    #[test]
    fn test_variant_descriptor_tuple() {
        let vd = VariantDescriptor {
            method_dispatch: None,
            name: StringId(2),
            tag: 1,
            payload: Some(TypeRef::Tuple(vec![
                TypeRef::Concrete(TypeId::INT),
                TypeRef::Concrete(TypeId::FLOAT),
            ])),
            kind: VariantKind::Tuple,
            arity: 2,
            fields: SmallVec::new(),
        };
        assert_eq!(vd.kind, VariantKind::Tuple);
        assert_eq!(vd.arity, 2);
    }

    #[test]
    fn test_variant_descriptor_record() {
        let mut fields = SmallVec::new();
        fields.push(FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
            name: StringId(10),
            type_ref: TypeRef::Concrete(TypeId::INT),
            offset: 0,
            visibility: Visibility::Public,
        });
        let vd = VariantDescriptor {
            method_dispatch: None,
            name: StringId(3),
            tag: 2,
            payload: None,
            kind: VariantKind::Record,
            arity: 0,
            fields,
        };
        assert_eq!(vd.kind, VariantKind::Record);
        assert_eq!(vd.fields.len(), 1);
    }

    // ========================================================================
    // ProtocolImpl Tests
    // ========================================================================

    #[test]
    fn test_protocol_impl() {
        let pi = ProtocolImpl {
            source_implementation: None,
            protocol: ProtocolId(50),
            methods: vec![100, 101, 102],
            associated_types: Vec::new(),
            application: None,
            protocol_args_text: Vec::new(),
                    type_param_fn_bounds: Vec::new(),
        };
        assert_eq!(pi.protocol, ProtocolId(50));
        assert_eq!(pi.methods.len(), 3);
    }

    #[test]
    fn test_protocol_impl_empty_methods() {
        let pi = ProtocolImpl {
            source_implementation: None,
            protocol: ProtocolId(1),
            methods: vec![],
            associated_types: Vec::new(),
            application: None,
            protocol_args_text: Vec::new(),
                    type_param_fn_bounds: Vec::new(),
        };
        assert!(pi.methods.is_empty());
    }

    // ========================================================================
    // Serde Serialization Tests
    // ========================================================================

    #[test]
    fn test_string_id_serde() {
        let id = StringId(42);
        let json = serde_json::to_string(&id).unwrap();
        let deserialized: StringId = serde_json::from_str(&json).unwrap();
        assert_eq!(id, deserialized);
    }

    #[test]
    fn test_type_id_serde() {
        let id = TypeId::INT;
        let json = serde_json::to_string(&id).unwrap();
        let deserialized: TypeId = serde_json::from_str(&json).unwrap();
        assert_eq!(id, deserialized);
    }

    #[test]
    fn test_type_param_id_serde() {
        let id = TypeParamId(5);
        let json = serde_json::to_string(&id).unwrap();
        let deserialized: TypeParamId = serde_json::from_str(&json).unwrap();
        assert_eq!(id, deserialized);
    }

    #[test]
    fn test_protocol_id_serde() {
        let id = ProtocolId(100);
        let json = serde_json::to_string(&id).unwrap();
        let deserialized: ProtocolId = serde_json::from_str(&json).unwrap();
        assert_eq!(id, deserialized);
    }

    #[test]
    fn test_context_ref_serde() {
        let cr = ContextRef(25);
        let json = serde_json::to_string(&cr).unwrap();
        let deserialized: ContextRef = serde_json::from_str(&json).unwrap();
        assert_eq!(cr, deserialized);
    }

    #[test]
    fn test_type_ref_concrete_serde() {
        let tr = TypeRef::Concrete(TypeId::INT);
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_generic_serde() {
        let tr = TypeRef::Generic(TypeParamId(0));
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_instantiated_serde() {
        let tr = TypeRef::Instantiated {
            base: TypeId(100),
            args: vec![
                TypeRef::Concrete(TypeId::INT),
                TypeRef::Concrete(TypeId::FLOAT),
            ],
        };
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_function_serde() {
        let mut contexts = SmallVec::new();
        contexts.push(ContextRef(1));
        let tr = TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Concrete(TypeId::INT)],
            return_type: Box::new(TypeRef::Concrete(TypeId::BOOL)),
            contexts,
        };
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_reference_serde() {
        let tr = TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(TypeId::INT)),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier1,
        };
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_tuple_serde() {
        let tr = TypeRef::Tuple(vec![
            TypeRef::Concrete(TypeId::INT),
            TypeRef::Concrete(TypeId::FLOAT),
        ]);
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_array_serde() {
        let tr = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: 256,
        };
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_type_ref_slice_serde() {
        let tr = TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)));
        let json = serde_json::to_string(&tr).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(tr, deserialized);
    }

    #[test]
    fn test_mutability_serde() {
        for m in [Mutability::Immutable, Mutability::Mutable] {
            let json = serde_json::to_string(&m).unwrap();
            let deserialized: Mutability = serde_json::from_str(&json).unwrap();
            assert_eq!(m, deserialized);
        }
    }

    #[test]
    fn test_cbgr_tier_serde() {
        for tier in [CbgrTier::Tier0, CbgrTier::Tier1, CbgrTier::Tier2] {
            let json = serde_json::to_string(&tier).unwrap();
            let deserialized: CbgrTier = serde_json::from_str(&json).unwrap();
            assert_eq!(tier, deserialized);
        }
    }

    #[test]
    fn test_type_kind_serde() {
        for kind in [
            TypeKind::Primitive,
            TypeKind::Record,
            TypeKind::Sum,
            TypeKind::Protocol,
            TypeKind::Newtype,
            TypeKind::Tuple,
            TypeKind::Unit,
            TypeKind::Array,
            TypeKind::Tensor,
            TypeKind::Alias,
            TypeKind::Slice,
            TypeKind::Function,
        ] {
            let json = serde_json::to_string(&kind).unwrap();
            let deserialized: TypeKind = serde_json::from_str(&json).unwrap();
            assert_eq!(kind, deserialized);
        }
    }

    #[test]
    fn test_visibility_serde() {
        for v in [Visibility::Private, Visibility::Public, Visibility::Cog] {
            let json = serde_json::to_string(&v).unwrap();
            let deserialized: Visibility = serde_json::from_str(&json).unwrap();
            assert_eq!(v, deserialized);
        }
    }

    #[test]
    fn test_variance_serde() {
        for v in [
            Variance::Covariant,
            Variance::Contravariant,
            Variance::Invariant,
        ] {
            let json = serde_json::to_string(&v).unwrap();
            let deserialized: Variance = serde_json::from_str(&json).unwrap();
            assert_eq!(v, deserialized);
        }
    }

    #[test]
    fn test_variant_kind_serde() {
        for vk in [VariantKind::Unit, VariantKind::Tuple, VariantKind::Record] {
            let json = serde_json::to_string(&vk).unwrap();
            let deserialized: VariantKind = serde_json::from_str(&json).unwrap();
            assert_eq!(vk, deserialized);
        }
    }

    #[test]
    fn test_property_set_serde() {
        let props = PropertySet::PURE | PropertySet::ASYNC | PropertySet::FALLIBLE;
        let json = serde_json::to_string(&props).unwrap();
        let deserialized: PropertySet = serde_json::from_str(&json).unwrap();
        assert_eq!(props, deserialized);
    }

    #[test]
    fn test_type_descriptor_serde() {
        let mut td = TypeDescriptor::default();
        td.id = TypeId(42);
        td.name = StringId(10);
        td.kind = TypeKind::Record;
        td.size = 16;
        td.alignment = 8;
        td.fields.push(FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
            name: StringId(1),
            type_ref: TypeRef::Concrete(TypeId::INT),
            offset: 0,
            visibility: Visibility::Public,
        });

        let json = serde_json::to_string(&td).unwrap();
        let deserialized: TypeDescriptor = serde_json::from_str(&json).unwrap();
        assert_eq!(td, deserialized);
    }

    #[test]
    fn test_type_param_descriptor_serde() {
        let mut tpd = TypeParamDescriptor::default();
        tpd.name = StringId(5);
        tpd.id = TypeParamId(0);
        tpd.variance = Variance::Covariant;
        tpd.bounds.push(ProtocolId(1));

        let json = serde_json::to_string(&tpd).unwrap();
        let deserialized: TypeParamDescriptor = serde_json::from_str(&json).unwrap();
        assert_eq!(tpd, deserialized);
    }

    #[test]
    fn test_field_descriptor_serde() {
        let fd = FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
            name: StringId(42),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
            offset: 8,
            visibility: Visibility::Private,
        };

        let json = serde_json::to_string(&fd).unwrap();
        let deserialized: FieldDescriptor = serde_json::from_str(&json).unwrap();
        assert_eq!(fd, deserialized);
    }

    #[test]
    fn test_variant_descriptor_serde() {
        let vd = VariantDescriptor {
            method_dispatch: None,
            name: StringId(1),
            tag: 0,
            payload: Some(TypeRef::Concrete(TypeId::INT)),
            kind: VariantKind::Tuple,
            arity: 1,
            fields: SmallVec::new(),
        };

        let json = serde_json::to_string(&vd).unwrap();
        let deserialized: VariantDescriptor = serde_json::from_str(&json).unwrap();
        assert_eq!(vd, deserialized);
    }

    #[test]
    fn test_protocol_impl_serde() {
        let pi = ProtocolImpl {
            source_implementation: None,
            protocol: ProtocolId(50),
            methods: vec![1, 2, 3],
            associated_types: Vec::new(),
            application: None,
            protocol_args_text: Vec::new(),
                    type_param_fn_bounds: Vec::new(),
        };

        let json = serde_json::to_string(&pi).unwrap();
        let deserialized: ProtocolImpl = serde_json::from_str(&json).unwrap();
        assert_eq!(pi, deserialized);
    }

    // ========================================================================
    // Complex Type Ref Tests (Nested Structures)
    // ========================================================================

    #[test]
    fn test_deeply_nested_type_ref() {
        // List<Map<Text, Option<&mut T>>>
        let inner_ref = TypeRef::Reference {
            inner: Box::new(TypeRef::Generic(TypeParamId(0))),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier0,
        };
        let option = TypeRef::Instantiated {
            base: TypeId(200), // Option
            args: vec![inner_ref],
        };
        let map = TypeRef::Instantiated {
            base: TypeId(101), // Map
            args: vec![TypeRef::Concrete(TypeId::TEXT), option],
        };
        let list = TypeRef::Instantiated {
            base: TypeId(100), // List
            args: vec![map],
        };

        assert!(list.is_generic());
        assert_eq!(list.base_type_id(), Some(TypeId(100)));

        // Verify serialization roundtrip
        let json = serde_json::to_string(&list).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(list, deserialized);
    }

    #[test]
    fn test_function_type_with_all_features() {
        let mut contexts = SmallVec::new();
        contexts.push(ContextRef(1));
        contexts.push(ContextRef(2));

        let fn_type = TypeRef::Function {
            is_async: false,
            params: vec![
                TypeRef::Reference {
                    inner: Box::new(TypeRef::Generic(TypeParamId(0))),
                    mutability: Mutability::Immutable,
                    tier: CbgrTier::Tier1,
                },
                TypeRef::Tuple(vec![
                    TypeRef::Concrete(TypeId::INT),
                    TypeRef::Concrete(TypeId::FLOAT),
                ]),
            ],
            return_type: Box::new(TypeRef::Instantiated {
                base: TypeId(200), // Result
                args: vec![
                    TypeRef::Generic(TypeParamId(1)),
                    TypeRef::Concrete(TypeId::TEXT),
                ],
            }),
            contexts,
        };

        assert!(fn_type.is_generic());

        // Verify serialization roundtrip
        let json = serde_json::to_string(&fn_type).unwrap();
        let deserialized: TypeRef = serde_json::from_str(&json).unwrap();
        assert_eq!(fn_type, deserialized);
    }

    #[test]
    fn test_type_ref_clone() {
        let original = TypeRef::Instantiated {
            base: TypeId(100),
            args: vec![
                TypeRef::Concrete(TypeId::INT),
                TypeRef::Generic(TypeParamId(0)),
            ],
        };
        let cloned = original.clone();
        assert_eq!(original, cloned);
    }

    // ========================================================================
    // Edge Cases and Boundary Tests
    // ========================================================================

    #[test]
    fn test_type_id_boundary_builtin() {
        // TypeId 18 is the last builtin (U128 — T0272 extended the primitive
        // set 16→18, after CHAR extended it 15→16).
        assert!(TypeId(16).is_builtin()); // CHAR
        assert!(TypeId(17).is_builtin()); // I128 (T0272)
        assert!(TypeId(18).is_builtin()); // U128 (T0272)
        // TypeId 19 is the first user type (FIRST_USER == 19).
        assert!(!TypeId(19).is_builtin());
    }

    #[test]
    fn test_property_set_all_bits_set() {
        let all = PropertySet::all();
        assert!(all.contains(PropertySet::PURE));
        assert!(all.contains(PropertySet::IO));
        assert!(all.contains(PropertySet::ASYNC));
        assert!(all.contains(PropertySet::FALLIBLE));
        assert!(all.contains(PropertySet::MUTATES));
        assert!(all.contains(PropertySet::ALLOCATES));
        assert!(all.contains(PropertySet::DIVERGES));
        assert!(all.contains(PropertySet::GPU));
    }

    #[test]
    fn test_empty_tuple_type() {
        let unit_tuple = TypeRef::Tuple(vec![]);
        assert!(!unit_tuple.is_generic());
        assert_eq!(unit_tuple.base_type_id(), None);
    }

    #[test]
    fn test_zero_length_array() {
        let zero_array = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 0,
        };
        assert!(!zero_array.is_generic());
    }

    #[test]
    fn test_large_array_length() {
        let large_array = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: u64::MAX,
        };
        match large_array {
            TypeRef::Array { length, .. } => assert_eq!(length, u64::MAX),
            _ => panic!("Expected Array variant"),
        }
    }

    #[test]
    fn test_type_descriptor_with_drop_and_clone() {
        let mut td = TypeDescriptor::default();
        td.drop_fn = Some(100);
        td.clone_fn = Some(101);
        assert_eq!(td.drop_fn, Some(100));
        assert_eq!(td.clone_fn, Some(101));
    }

    // ========================================================================
    // Smart-pointer TypeId drift-guard (#39)
    // ========================================================================

    /// The dispatcher's allowlist must contain exactly LIST / ARRAY /
    /// BYTE_LIST today — every other built-in TypeId (TEXT, U8, MAP,
    /// SET, DEQUE, CHANNEL, MAYBE, RESULT, RANGE, HEAP, SHARED,
    /// TUPLE, PI, SIGMA, WITNESS, TOKEN_STREAM, TOKEN, TOKEN_KIND,
    /// SPAN) must *not* match, because their heap layout differs
    /// from the `[len, cap, backing]` shape that `get_array_length`
    /// / `get_array_element` read. Synthetic-variant TypeIds
    /// (`0x8000+`, used by `MakeVariant`) must also stay outside.
    ///
    /// Adding a new array-shaped TypeId (e.g. a future `STRIDE_LIST`)
    /// MUST update this pin alongside `is_array_dispatchable` —
    /// drift between the predicate and the dispatcher manifests as
    /// silently routing the new shape through stale skip-list code.
    #[test]
    fn array_dispatchable_set_pinned() {
        // Allowlist members.
        assert!(TypeId::LIST.is_array_dispatchable());
        assert!(TypeId::ARRAY.is_array_dispatchable());
        assert!(TypeId::BYTE_LIST.is_array_dispatchable());
        // Every primitive must stay outside the allowlist.
        for tid in [
            TypeId::BOOL,
            TypeId::INT,
            TypeId::FLOAT,
            TypeId::TEXT,
            TypeId::U8,
            TypeId::U16,
            TypeId::U32,
            TypeId::U64,
            TypeId::I8,
            TypeId::I16,
            TypeId::I32,
            TypeId::F32,
            TypeId::CHAR,
            TypeId::PTR,
        ] {
            assert!(
                !tid.is_array_dispatchable(),
                "primitive {:?} must not be array-dispatchable",
                tid
            );
        }
        // Every other semantic builtin must stay outside, including
        // the variant carriers MAYBE/RESULT whose silent inclusion
        // was the original drift defect.
        for tid in [
            TypeId::MAP,
            TypeId::SET,
            TypeId::MAYBE,
            TypeId::RESULT,
            TypeId::RANGE,
            TypeId::HEAP,
            TypeId::SHARED,
            TypeId::TUPLE,
            TypeId::DEQUE,
            TypeId::CHANNEL,
            TypeId::PI,
            TypeId::SIGMA,
            TypeId::WITNESS,
            TypeId::TOKEN_STREAM,
            TypeId::TOKEN,
            TypeId::TOKEN_KIND,
            TypeId::SPAN,
        ] {
            assert!(
                !tid.is_array_dispatchable(),
                "non-array builtin {:?} must not be array-dispatchable",
                tid
            );
        }
        // The synthetic-variant range begins at 0x8000 — no member
        // of that range can be array-dispatchable.
        assert!(!TypeId(0x8000).is_array_dispatchable());
        assert!(!TypeId(0x8001).is_array_dispatchable());
        assert!(!TypeId(0x8042).is_array_dispatchable());
        assert!(!TypeId(0x9FFF).is_array_dispatchable());
        // User-record range (FIRST_USER..LIST.0).
        assert!(!TypeId(TypeId::FIRST_USER).is_array_dispatchable());
        assert!(!TypeId(TypeId::LIST.0 - 1).is_array_dispatchable());
    }

    /// T0190 — `well_known_name` is the canonical inverse of codegen's
    /// many-to-one `type_name_to_id` map, and its output is BAKED into
    /// descriptor metadata that the typechecker parses back into rigid
    /// `Type::Named` nodes.  Two failure modes it guards:
    ///
    /// 1. **Spelling drift** — a name that is not the alias class's
    ///    canonical identity (`Byte` instead of `UInt8`) silently splits one
    ///    type into two nominal identities downstream.  Asserted by round-
    ///    tripping every returned name through
    ///    `type_names::canonical_identity_name`, the authority that decides
    ///    which spelling names an alias class.
    /// 2. **Naming an unnameable id** — `PTR` doubles as the unknown-carrier
    ///    sentinel and `TUPLE` has no nominal spelling, so a name for either
    ///    would replace an honest existential with a WRONG rigid type.
    #[test]
    fn well_known_names_pinned() {
        use verum_common::well_known_types::type_names;

        // Scalars: name AND identity canon.
        for (tid, expect) in [
            (TypeId::UNIT, "Unit"),
            (TypeId::BOOL, "Bool"),
            (TypeId::INT, "Int"),
            (TypeId::FLOAT, "Float"),
            (TypeId::TEXT, "Text"),
            (TypeId::NEVER, "Never"),
            (TypeId::U8, "UInt8"),
            (TypeId::U16, "UInt16"),
            (TypeId::U32, "UInt32"),
            (TypeId::U64, "UInt64"),
            (TypeId::I8, "Int8"),
            (TypeId::I16, "Int16"),
            (TypeId::I32, "Int32"),
            (TypeId::F32, "Float32"),
            (TypeId::CHAR, "Char"),
            (TypeId::I128, "Int128"),
            (TypeId::U128, "UInt128"),
            (TypeId::LIST, "List"),
            (TypeId::MAP, "Map"),
            (TypeId::SET, "Set"),
            (TypeId::MAYBE, "Maybe"),
            (TypeId::RESULT, "Result"),
            (TypeId::RANGE, "Range"),
            (TypeId::ARRAY, "Array"),
            (TypeId::HEAP, "Heap"),
            (TypeId::SHARED, "Shared"),
            (TypeId::DEQUE, "Deque"),
            (TypeId::CHANNEL, "Channel"),
            (TypeId::ORDERING, "Ordering"),
        ] {
            assert_eq!(
                tid.well_known_name(),
                Some(expect),
                "TypeId({}) surface name drifted",
                tid.0
            );
        }

        // `Byte` is the spelling that must NOT win TypeId(6): the archive
        // renders one name per id, and `canonical_identity_name` collapses
        // the whole 8-bit-unsigned alias class onto `UInt8`.
        assert_eq!(
            type_names::canonical_identity_name("Byte"),
            TypeId::U8.well_known_name().unwrap(),
            "TypeId(6) must render the alias class's canonical identity"
        );
        // Every named numeric id agrees with the identity authority, so a
        // future rename in either place cannot pass silently.
        for tid in [
            TypeId::U8,
            TypeId::U16,
            TypeId::U32,
            TypeId::U64,
            TypeId::I8,
            TypeId::I16,
            TypeId::I32,
            TypeId::F32,
            TypeId::I128,
            TypeId::U128,
        ] {
            let name = tid.well_known_name().expect("numeric id must be nameable");
            assert_eq!(
                type_names::canonical_identity_name(name),
                name,
                "{name} is not its own canonical identity — spelling drift"
            );
            assert!(
                type_names::is_numeric_type(name),
                "{name} must be recognised as numeric by the shared registry"
            );
        }

        // Deliberately unnamed — see `well_known_name`'s doc for each.
        for tid in [
            TypeId::PTR,
            TypeId::RESERVED,
            TypeId::TUPLE,
            TypeId::PI,
            TypeId::SIGMA,
            TypeId::WITNESS,
            TypeId::BYTE_LIST,
            TypeId::BYTE_SLICE,
            TypeId::TOKEN_STREAM,
            TypeId::TOKEN,
            TypeId::TOKEN_KIND,
            TypeId::SPAN,
            TypeId::TENSOR,
        ] {
            assert_eq!(
                tid.well_known_name(),
                None,
                "TypeId({}) must stay unnamed — naming it bakes a WRONG rigid type",
                tid.0
            );
        }
        // User ids are named by their owning module's type table, never here.
        assert_eq!(TypeId(TypeId::FIRST_USER).well_known_name(), None);
        assert_eq!(TypeId(0x8000).well_known_name(), None);
    }

    #[test]
    fn smart_pointer_type_ids_pinned() {
        // Pin raw TypeId values.  Changing these breaks interpreter
        // dispatch (method_dispatch.rs, memory_collections.rs) and the
        // disassembler simultaneously — this test is the first line of
        // defence against accidental drift.
        assert_eq!(TypeId::HEAP, TypeId(519), "Heap TypeId drifted");
        assert_eq!(TypeId::SHARED, TypeId(520), "Shared TypeId drifted");
    }

    #[test]
    fn byte_slice_typeid_pinned() {
        // ARCH-P5 cross-tier drift pin: the BYTE_SLICE TypeId is
        // stamped into object headers by BOTH tiers (Tier-0
        // `TextExtended::AsBytes` heap allocation and Tier-1
        // `lower_pack_typed` at the AOT AsBytes lowering).  The AOT
        // side imports this constant (`verum_vbc::types::TypeId::
        // BYTE_SLICE`), so pinning the raw value here pins both tiers
        // at once.
        assert_eq!(TypeId::BYTE_SLICE, TypeId(528), "BYTE_SLICE TypeId drifted");
        assert!(
            TypeId::BYTE_SLICE.is_iterable(),
            "BYTE_SLICE must be iterable (ITER_TYPE_BYTE_SLICE arm in iterators.rs)"
        );
        // NOT array-dispatchable: consumers go through the typed
        // BYTE_SLICE arms (raw i64 slots), not the generic
        // Value-per-element array surface.
        assert!(!TypeId::BYTE_SLICE.is_array_dispatchable());
        assert!(!TypeId::BYTE_SLICE.is_list_like());
    }

    #[test]
    fn smart_pointer_type_ids_table_matches_constants() {
        // Verify SMART_POINTER_TYPE_IDS entries agree with the named constants.
        let table = TypeId::SMART_POINTER_TYPE_IDS;
        assert_eq!(table.len(), 2, "expected exactly Heap and Shared");

        let heap_entry = table.iter().find(|&&(name, _)| name == "Heap");
        let shared_entry = table.iter().find(|&&(name, _)| name == "Shared");

        assert_eq!(heap_entry.map(|&(_, id)| id), Some(TypeId::HEAP));
        assert_eq!(shared_entry.map(|&(_, id)| id), Some(TypeId::SHARED));
    }

    #[test]
    fn smart_pointer_is_smart_pointer_method() {
        assert!(TypeId::HEAP.is_smart_pointer(), "HEAP must be a smart pointer");
        assert!(TypeId::SHARED.is_smart_pointer(), "SHARED must be a smart pointer");

        // Spot-check non-smart-pointer types.
        assert!(!TypeId::LIST.is_smart_pointer());
        assert!(!TypeId::MAYBE.is_smart_pointer());
        assert!(!TypeId::TUPLE.is_smart_pointer());
    }

    #[test]
    fn smart_pointer_type_ids_are_distinct() {
        assert_ne!(TypeId::HEAP, TypeId::SHARED);
        // Ensure no duplicate raw IDs in the table.
        let table = TypeId::SMART_POINTER_TYPE_IDS;
        let ids: Vec<u32> = table.iter().map(|&(_, id)| id.0).collect();
        let mut sorted = ids.clone();
        sorted.dedup();
        assert_eq!(ids.len(), sorted.len(), "duplicate TypeId in SMART_POINTER_TYPE_IDS");
        // Ensure no duplicate names.
        let names: Vec<&str> = table.iter().map(|&(name, _)| name).collect();
        let mut sorted_names = names.clone();
        sorted_names.sort_unstable();
        sorted_names.dedup();
        assert_eq!(names.len(), sorted_names.len(), "duplicate name in SMART_POINTER_TYPE_IDS");
    }
}

/// Whether this exact protocol or an inherited declaration owns a family telescope.
/// Used both while producing implementation records and before metadata publication.
pub fn protocol_uses_associated_families<'a>(
    protocol: ProtocolId,
    descriptor: impl Fn(TypeId) -> Option<&'a TypeDescriptor>,
) -> bool {
    let mut pending = vec![TypeId(protocol.0)];
    let mut seen = std::collections::HashSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) { continue; }
        let Some(ty) = descriptor(id) else { continue; };
        if let Some(declaration) = &ty.source_declaration {
            if let verum_ast::TypeDeclBody::Protocol(body) | verum_ast::TypeDeclBody::Coinductive(body) = &declaration.body {
                if body.items.iter().any(|item| matches!(&item.kind,
                    verum_ast::decl::ProtocolItemKind::Type { type_params, .. } if !type_params.is_empty())) {
                    return true;
                }
            }
        }
        if ty.kind == TypeKind::Protocol {
            pending.extend(ty.protocols.iter().map(|edge| TypeId(edge.protocol.0)));
        }
    }
    false
}
