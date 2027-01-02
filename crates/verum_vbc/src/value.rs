//! NaN-boxed runtime values.
//!
//! VBC uses NaN-boxing to represent all values in a single 64-bit word.
//! This technique exploits the IEEE 754 NaN representation to encode
//! tagged pointers and small values.
//!
//! # Encoding
//!
//! IEEE 754 double-precision format:
//! ```text
//! [S][EEEEEEEEEEE][MMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMM]
//!  63 62 52 51 0
//! ```
//!
//! A quiet NaN has all exponent bits = 1 and the quiet bit (bit 51) = 1.
//! We use a quiet NaN pattern (0x7FF8) and encode our tag in bits 48-50
//! (3 bits, 8 possible tags) to avoid collision with the quiet bit.
//!
//! ```text
//! Unboxed float: [sign][exponent:11][fraction:52]
//! Tagged value:  [sign][0x7FF][quiet:1][tag:3][payload:48]
//! ```
//!
//! # Tags
//!
//! | Tag | Type | Payload |
//! |-----|------|---------|
//! | 0x0 | Pointer | 48-bit pointer |
//! | 0x1 | Integer | 48-bit signed int |
//! | 0x2 | Boolean | 0 or 1 |
//! | 0x3 | Unit | (none) |
//! | 0x4 | Small string | Up to 6 UTF-8 bytes |
//! | 0x5 | TypeRef | Type ID |
//! | 0x6 | FunctionRef | Function ID |
//! | 0x7 | Quiet NaN | IEEE sign and low 48 fraction bits |

use std::fmt;

use crate::FunctionId;
use crate::types::TypeId;

/// Base NaN bits for tagged values.
/// We use a quiet NaN: 0x7FF8 (exponent=0x7FF, quiet bit set at position 51).
/// Tag goes into bits 48-50 (3 bits), payload in bits 0-47.
pub use nanbox::{NAN_BITS, PAYLOAD_MASK, TAG_MASK, TAG_SHIFT};

// Re-export the per-tag constants and tagged-header constants from
// the nanbox submodule into this module's namespace so existing
// internal call sites (and downstream `use verum_vbc::value::*`
// consumers) keep working.
use nanbox::{
    TAG_BOOLEAN, TAG_FUNC_REF, TAG_INTEGER, TAG_NAN, TAG_POINTER, TAG_SMALL_STRING, TAG_TYPE_REF,
    TAG_UNIT,
};

/// NaN-box layout — canonical tagged-header definitions shared across
/// the toolchain.
///
/// All compiler crates that emit or inspect NaN-boxed Values consult
/// this submodule rather than hand-pasting the magic u64 headers.
/// Pre-this-module: every `0x7FFB_0000_0000_0000` literal in the LLVM
/// codegen and interpreter handlers carried an implicit drift contract
/// against the private `TAG_*` constants below; a single misplaced
/// digit silently miscompiled cross-tier value boundaries.
///
/// **Single source of truth** for:
/// * tag-bit layout (NAN_BITS, TAG_MASK, TAG_SHIFT, PAYLOAD_MASK)
/// * per-tag values (TAG_POINTER..TAG_NAN — 3 bits, 8 tags)
/// * pre-shifted tagged headers (NAN_INTEGER_HEADER..NAN_NAN_HEADER)
///   that every codegen emit_make_<kind> / type-test should consult.
///
/// **Drift contract:** the `nanbox_headers_pinned` test in this module
/// pins each tagged-header value against its canonical computation,
/// and the `nanbox::tests` round-trip predicates verify that headers
/// produced through this submodule are correctly classified by the
/// runtime `is_int` / `is_unit` / `is_bool` accessors.
pub mod nanbox {
    /// Quiet-NaN base bits (sign 0, exponent all-1, quiet bit set).
    pub const NAN_BITS: u64 = 0x7FF8_0000_0000_0000;

    /// Mask isolating the 3-bit tag (bits 48-50).
    pub const TAG_MASK: u64 = 0x0007_0000_0000_0000;

    /// Bit position of the tag within the u64.
    pub const TAG_SHIFT: u32 = 48;

    /// Mask isolating the 48-bit payload (bits 0-47).
    pub const PAYLOAD_MASK: u64 = 0x0000_FFFF_FFFF_FFFF;

    // Tag values (0-7, fits in 3 bits). `pub` so external crates can
    // construct typed values without re-deriving the bit layout.
    /// Heap pointer, or an indexed handle when its payload marker is set.
    pub const TAG_POINTER: u64 = 0x0;
    /// Integer — payload is a 48-bit signed value.
    pub const TAG_INTEGER: u64 = 0x1;
    /// Boolean — payload is 0 (false) or 1 (true).
    pub const TAG_BOOLEAN: u64 = 0x2;
    /// Unit `()` — payload is 0.
    pub const TAG_UNIT: u64 = 0x3;
    /// Small string stored inline in the payload (up to 6 bytes).
    pub const TAG_SMALL_STRING: u64 = 0x4;
    /// Type reference — payload is a 48-bit type id.
    pub const TAG_TYPE_REF: u64 = 0x5;
    /// Function reference — payload is a 48-bit function id.
    pub const TAG_FUNC_REF: u64 = 0x6;
    /// Boxed quiet NaN. The IEEE sign bit is preserved.
    pub const TAG_NAN: u64 = 0x7;

    /// Compose a tagged-header u64 from `NAN_BITS` and a 3-bit tag.
    ///
    /// `tag` MUST be in `0..=7`; otherwise the result has bits beyond
    /// the canonical 3-bit tag region and is malformed.
    pub const fn make_header(tag: u64) -> u64 {
        NAN_BITS | (tag << TAG_SHIFT)
    }

    // Pre-shifted tagged headers — the *exact* u64 patterns codegen
    // emits and the runtime is_*() predicates compare against. Every
    // hardcoded `0x7FFB_0000_0000_0000` literal in the toolchain
    // resolves to one of these.

    /// `Value` header for heap-pointer tag: `0x7FF8_0000_0000_0000`.
    pub const NAN_POINTER_HEADER: u64 = make_header(TAG_POINTER);
    // The marker in payload bit 47 belongs to VM handles. Linux AArch64
    // may use that same bit in an actual address. Store the address bit in
    // the IEEE sign position of the pointer tag.
    const ADDRESS_BIT: u64 = 1 << 47;
    const LOW_ADDRESS: u64 = ADDRESS_BIT - 1;
    const SIGN: u64 = 1 << 63;
    pub(super) const fn encode_pointer(addr: u64) -> u64 {
        assert!(addr <= PAYLOAD_MASK, "VBC requires a representable 48-bit address");
        NAN_POINTER_HEADER | (addr & LOW_ADDRESS) | ((addr & ADDRESS_BIT) << 16)
    }

    #[inline]
    pub(super) const fn raw_pointer(bits: u64) -> bool {
        bits & !(SIGN | LOW_ADDRESS) == NAN_POINTER_HEADER
    }

    #[inline]
    pub(super) const fn pointer_address(bits: u64) -> Option<u64> {
        if raw_pointer(bits) {
            Some((bits & LOW_ADDRESS) | ((bits >> 16) & ADDRESS_BIT))
        } else {
            None
        }
    }
    #[inline]
    pub(super) const fn high_pointer(bits: u64) -> bool {
        bits & !LOW_ADDRESS == (SIGN | NAN_POINTER_HEADER)
    }

    /// `Value` header for boxed-integer tag: `0x7FF9_0000_0000_0000`.
    pub const NAN_INTEGER_HEADER: u64 = make_header(TAG_INTEGER);
    /// `Value` header for Bool tag: `0x7FFA_0000_0000_0000`.
    pub const NAN_BOOLEAN_HEADER: u64 = make_header(TAG_BOOLEAN);
    /// `Value` header for Unit tag: `0x7FFB_0000_0000_0000`.
    pub const NAN_UNIT_HEADER: u64 = make_header(TAG_UNIT);
    /// `Value` header for inline small-string tag: `0x7FFC_0000_0000_0000`.
    pub const NAN_SMALL_STRING_HEADER: u64 = make_header(TAG_SMALL_STRING);
    /// `Value` header for type-id reference: `0x7FFD_0000_0000_0000`.
    pub const NAN_TYPE_REF_HEADER: u64 = make_header(TAG_TYPE_REF);
    /// `Value` header for function-id reference: `0x7FFE_0000_0000_0000`.
    pub const NAN_FUNC_REF_HEADER: u64 = make_header(TAG_FUNC_REF);
    /// `Value` header for the NaN sentinel itself: `0x7FFF_0000_0000_0000`.
    pub const NAN_NAN_HEADER: u64 = make_header(TAG_NAN);

    #[inline]
    pub(super) const fn boxed_nan(bits: u64) -> bool {
        bits & !(SIGN | PAYLOAD_MASK) == NAN_NAN_HEADER
    }

    #[inline]
    pub(super) const fn unboxed_float(bits: u64) -> bool {
        // Ordinary floats and signalling NaNs are disjoint from every tag.
        bits & NAN_BITS != NAN_BITS || (bits & SIGN != 0 && !high_pointer(bits) && !boxed_nan(bits))
    }
}

/// Maximum value for 48-bit signed integer (fits in payload).
pub const MAX_SMALL_INT: i64 = (1 << 47) - 1;

/// Minimum value for 48-bit signed integer.
pub const MIN_SMALL_INT: i64 = -(1 << 47);

/// High marker bit (bit 47) used for non-pointer special values.
///
/// Both generators and boxed integers have this bit set to distinguish them
/// from encoded heap pointers. The address codec moves address bit 47 out of
/// the payload, so the marker is never inferred from a host address.
const SPECIAL_VALUE_MARKER: u64 = 1u64 << 47;

/// Marker bit for generator values (bit 47 set, bit 46 NOT set).
///
/// Generators use TAG_POINTER with SPECIAL_VALUE_MARKER set and bit 46 clear.
/// The remaining 45 bits (0-44) hold the GeneratorId (bit 45 is THIN_REF_SUB_MARKER).
///
/// Generator State Machine: Generators are created from `fn*` functions via GenCreate (0x9E).
/// The generator maintains a state machine with statuses: Created, Running, Yielded, Completed.
/// On Yield, the full register state + PC + context stack is saved. On GenNext (0x9F), the
/// generator is resumed from saved state. GenHasNext (0xC9) checks if more values are available.
/// NaN-boxed encoding: TAG_POINTER with SPECIAL_VALUE_MARKER set, bit 46 clear, bits 0-44 = GeneratorId.
const GENERATOR_MARKER: u64 = SPECIAL_VALUE_MARKER; // bit 47 = 1, bit 46 = 0

/// Sub-marker bit (bit 46) to distinguish boxed integers from generators.
///
/// When SPECIAL_VALUE_MARKER (bit 47) is set:
/// - bit 46 = 0: generator
/// - bit 46 = 1: boxed integer
const BOXED_INT_SUB_MARKER: u64 = 1u64 << 46;

/// Combined marker for boxed integers (bits 47 AND 46 both set).
///
/// Boxed integers use TAG_POINTER with both bit 47 and bit 46 set.
/// The remaining 45 bits (0-44) hold an index into the global boxed integer table.
///
/// This is used for integers outside the 48-bit inline range (-2^47 to 2^47-1).
///
/// This encoding guarantees no collision with:
/// - Encoded heap pointers: payload bit 47 is clear
/// - Generators: bit 47 = 1, bit 46 = 0
const BOXED_INT_MARKER: u64 = SPECIAL_VALUE_MARKER | BOXED_INT_SUB_MARKER; // bits 47 and 46

/// Mask for generator ID (bits 0-44, 45 bits total).
/// This avoids bit 45 which is used as THIN_REF_SUB_MARKER.
const GENERATOR_ID_MASK: u64 = (1u64 << 45) - 1;

/// Mask for boxed integer index (bits 0-43, 44 bits total).
///
/// Narrowed from 45 to 44 bits (T0272): bit 44 is now the boxed-int WIDTH
/// discriminator (`BOXED_I128_WIDTH_BIT`) that splits the boxed-int family into
/// the existing `BOXED_INTS: Vec<i64>` (bit 44 = 0) and the new
/// `BOXED_I128S: Vec<u128>` (bit 44 = 1). Bit 45 stays the FatRef sub-marker.
/// 44 bits still index ~1.76e13 entries, far beyond any real program.
/// Maximum representable index in `BOXED_INTS` and `BOXED_I128S` (44-bit index field).
pub const BOXED_INT_INDEX_MASK: u64 = (1u64 << 44) - 1;

/// Width discriminator bit (bit 44) inside the boxed-int family (T0272).
///
/// A boxed Value with bits 47+46 set and bit 45 clear (the boxed-int family)
/// is a 64-bit boxed int when bit 44 is clear and a 128-bit boxed int when bit
/// 44 is set. There is no free top-level marker slot (bits 47/46/45 are fully
/// allocated across Generator/ThinRef/boxed-i64/FatRef), so the width lives in
/// the index field instead. A genuine Int128/UInt128 value ALWAYS boxes — 128
/// bits cannot inline into a 64-bit NaN box — so there is no fast path to
/// preserve; every Int128 op pays one table access, the honest cost of the type.
const BOXED_I128_WIDTH_BIT: u64 = 1u64 << 44;

/// Sub-marker bit (bit 45) to distinguish ThinRef from generators.
///
/// When bit 47 is set and bit 46 is clear:
/// - bit 45 = 0: generator
/// - bit 45 = 1: ThinRef
const THIN_REF_SUB_MARKER: u64 = 1u64 << 45;

/// Combined marker for ThinRef (bit 47 set, bit 46 clear, bit 45 set).
///
/// ThinRef values use TAG_POINTER with this marker pattern.
/// The remaining 45 bits hold an index into the global ThinRef table.
const THIN_REF_MARKER: u64 = SPECIAL_VALUE_MARKER | THIN_REF_SUB_MARKER; // bits 47 and 45

/// Sub-marker bit (bit 45) to distinguish FatRef from boxed integers.
///
/// When both bit 47 and bit 46 are set:
/// - bit 45 = 0: boxed integer
/// - bit 45 = 1: FatRef
const FAT_REF_SUB_MARKER: u64 = 1u64 << 45;

/// Combined marker for FatRef (bits 47, 46, and 45 all set).
///
/// FatRef values use TAG_POINTER with this marker pattern.
/// The remaining 45 bits hold an index into the global FatRef table.
const FAT_REF_MARKER: u64 = SPECIAL_VALUE_MARKER | BOXED_INT_SUB_MARKER | FAT_REF_SUB_MARKER; // bits 47, 46, 45

/// Mask for reference index (bits 0-44, 45 bits total).
const REF_INDEX_MASK: u64 = (1u64 << 45) - 1;
// As for boxed numeric widths, distinguish projected slots within the thin
// reference family so they are never classified as host pointers.
const SLOT_REF_BIT: u64 = 1u64 << 44;
const THIN_INDEX_MASK: u64 = SLOT_REF_BIT - 1;

// ============================================================================
// CBGR register-reference encoding (T0367 / CBGR-REGREF-TAG-1)
// ============================================================================
//
// An interpreter Tier-0 register-ref names an ABSOLUTE register slot plus the
// CBGR generation captured at borrow time. It is NOT a heap reference
// (`ThinRef`/`FatRef`) and NOT an `Int`.
//
// **The soundness hole this replaces (T0367):** register-refs used to be
// encoded as a NEGATIVE inline `Int` — `-1 - abs - (gen << 32)` — which squats
// inside `TAG_INTEGER` space. A legal user `Int` of the form `-(k·2^32 + m)`
// with `m ≤ 2^24` therefore false-positived `is_cbgr_ref`, decoded to a garbage
// absolute register index, and hit `Registers::get_absolute` — a loud ICE in
// debug and a SILENT substitution of a random register's value for the user's
// `Int` in release (wrong-arithmetic soundness hole). Refs forgeable from data
// break the three-tier CBGR premise.
//
// **The fix:** give register-refs a DISCRIMINATED tag so they can never collide
// with an `Int`, a `Unit`, or any other Value kind. The 3-bit tag space and the
// `TAG_POINTER` sub-marker space are both full, so the register-ref lives under
// `TAG_UNIT` with bit 47 (the payload's top bit) as its discriminator marker —
// `Value::unit()` is the only other `TAG_UNIT` inhabitant and it has payload 0,
// so `is_unit()` is tightened to require payload == 0 and the two never overlap.
//
// Payload layout of a `TAG_UNIT` register-ref (bits 0-47):
// ```text
//   bit  47      : REGREF marker  (1 = register-ref, 0 = plain Unit)
//   bit  46      : mutability     (1 = &mut, 0 = &)
//   bits 45..24  : generation     (22 bits — low bits of the 32-bit slot gen)
//   bits 23..0   : abs reg index  (24 bits — matches Registers::MAX_SIZE = 1<<24)
// ```
// A full CBGR slot generation is 32-bit (`registers::GEN_MAX`); the ref carries
// its low 22 bits and the deref-time validator compares modulo 2^22 (mirrors
// the 16-bit `ThinRef` epoch-window precedent). The no-check sentinel `0x7FFE`
// fits in 22 bits, so Tier-1/2 refs round-trip exactly.

/// Discriminator marker for a `TAG_UNIT` register-ref (bit 47 of the payload).
/// A plain `Value::unit()` has payload 0, so this bit cleanly separates the two.
const CBGR_REGREF_MARKER: u64 = 1u64 << 47;
/// Mutability bit of a register-ref (bit 46): 1 = `&mut`, 0 = `&`.
const CBGR_REGREF_MUT_BIT: u64 = 1u64 << 46;
/// Width of the absolute-register-index field (bits 0-23).
const CBGR_REGREF_ABS_BITS: u32 = 24;
/// Width of the captured-generation field (bits 24-45).
pub(crate) const CBGR_REGREF_GEN_BITS: u32 = 22;
/// Mask isolating the absolute register index (bits 0-23).
const CBGR_REGREF_ABS_MASK: u64 = (1u64 << CBGR_REGREF_ABS_BITS) - 1;
/// Pre-shift mask for the 22-bit generation field.
const CBGR_REGREF_GEN_MASK: u64 = (1u64 << CBGR_REGREF_GEN_BITS) - 1;
/// Bit offset of the generation field within the payload.
const CBGR_REGREF_GEN_SHIFT: u32 = CBGR_REGREF_ABS_BITS;

// Thread-local side-table storage for boxed integers and CBGR references (T0829).
//
// `InterpreterState` and `Heap` are structurally `!Send + !Sync` and strictly
// thread-local. Storing these side tables per-thread guarantees that
// `reset_global_value_tables()` on one worker thread can NEVER invalidate
// live `ThinRef`/`FatRef`/boxed-int indices owned by a concurrently executing
// sibling thread (previously a live cross-thread UAF / heap corruption under
// `vtest --parallel`), and removes process-global Mutex contention from every
// CBGR reference and wide-integer operation.
use std::cell::{Cell, RefCell};
use verum_common::List;

/// Resource error returned when a thread-local boxed integer side table has
/// reached its maximum representable index capacity (T6749).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoxedIntegerTableOverflow {
    /// Integer bit width (`64` for `BOXED_INTS`, `128` for `BOXED_I128S`).
    pub width_bits: u8,
    /// Maximum number of entries allowed by the active table capacity bound.
    pub capacity: usize,
}

impl BoxedIntegerTableOverflow {
    /// Minimum bytes required for one additional table slot.
    #[inline]
    pub const fn requested_bytes(self) -> usize {
        if self.width_bits == 128 {
            size_of::<(u128, bool)>()
        } else {
            size_of::<i64>()
        }
    }
}

impl std::fmt::Display for BoxedIntegerTableOverflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "boxed i{} integer side table exhausted (capacity {} entries)",
            self.width_bits, self.capacity
        )
    }
}

impl std::error::Error for BoxedIntegerTableOverflow {}

/// Pure admission routine for boxed integer side-table indices (T6749).
///
/// Validates that `current_len` is strictly within `0..=min(max_index, BOXED_INT_INDEX_MASK)`
/// without mutating any table state. Returns the admitted index on success or
/// [`BoxedIntegerTableOverflow`] on exhaustion.
#[inline]
pub fn admit_boxed_integer_index(
    current_len: usize,
    max_index: u64,
    width_bits: u8,
) -> Result<u64, BoxedIntegerTableOverflow> {
    let ceiling = max_index.min(BOXED_INT_INDEX_MASK);
    let index = current_len as u64;
    if index > ceiling {
        return Err(BoxedIntegerTableOverflow {
            width_bits,
            capacity: usize::try_from(ceiling.saturating_add(1)).unwrap_or(usize::MAX),
        });
    }
    Ok(index)
}

/// Can this thread still issue a whole window of boxed words? This is a
/// read-only query. Keep the zero-capacity sentinel and the representable
/// index check identical to `try_from_i64_boxed`.
pub(crate) fn boxed_words_fit(count: u64) -> bool {
    let Some(last) = count.checked_sub(1) else { return true };
    let Ok(offset) = usize::try_from(last) else { return false };
    BOXED_INTS.with(|table| {
        let Some(index) = table.borrow().len().checked_add(offset) else {
            return false;
        };
        BOXED_I64_MAX_INDEX.with(|limit| admit_thread_boxed_index(index, limit, 64).is_ok())
    })
}

/// Scoped thread-local capacity bound for deterministic boundary testing of
/// `BOXED_INTS` and `BOXED_I128S` without large allocations (T6749).
///
/// Restores the previous thread-local limits automatically on drop.
pub struct BoxedIntegerCapacityGuard {
    prev_i64_max_index: u64,
    prev_i128_max_index: u64,
}

impl BoxedIntegerCapacityGuard {
    /// Temporarily cap both boxed integer tables on the current thread to at
    /// most `max_entries` entries (valid indices `0..max_entries`).
    ///
    /// Pass `0` to reject the very first boxed allocation, or `n` so index
    /// `n - 1` is the last representable slot and index `n` fails closed.
    pub fn with_max_entries(max_entries_i64: u64, max_entries_i128: u64) -> Self {
        let to_ceiling = |entries: u64| -> u64 {
            if entries == 0 {
                // Represented via separate zero-capacity check in admission:
                // encode sentinel `u64::MAX` meaning "zero entries admitted".
                u64::MAX
            } else {
                entries.saturating_sub(1).min(BOXED_INT_INDEX_MASK)
            }
        };
        let prev_i64_max_index = BOXED_I64_MAX_INDEX.with(|c| c.replace(to_ceiling(max_entries_i64)));
        let prev_i128_max_index = BOXED_I128_MAX_INDEX.with(|c| c.replace(to_ceiling(max_entries_i128)));
        Self {
            prev_i64_max_index,
            prev_i128_max_index,
        }
    }
}

impl Drop for BoxedIntegerCapacityGuard {
    fn drop(&mut self) {
        let _ = BOXED_I64_MAX_INDEX.try_with(|c| c.set(self.prev_i64_max_index));
        let _ = BOXED_I128_MAX_INDEX.try_with(|c| c.set(self.prev_i128_max_index));
    }
}

#[inline]
fn admit_thread_boxed_index(
    current_len: usize,
    limit_cell: &Cell<u64>,
    width_bits: u8,
) -> Result<u64, BoxedIntegerTableOverflow> {
    let raw = limit_cell.get();
    if raw == u64::MAX {
        return Err(BoxedIntegerTableOverflow {
            width_bits,
            capacity: 0,
        });
    }
    admit_boxed_integer_index(current_len, raw, width_bits)
}

thread_local! {
    static BOXED_INTS: RefCell<List<i64>> = RefCell::new(List::new());
    static BOXED_I64_MAX_INDEX: Cell<u64> = const { Cell::new(BOXED_INT_INDEX_MASK) };

    /// Thread-local storage for boxed 128-bit integers (T0272, T0829).
    ///
    /// Stores the RAW 128-bit bit pattern as `u128` (never a signed `i128`: a
    /// signed payload could not hold `UInt128::MAX` = 2^128−1) paired with a
    /// `signed` flag recording whether the value was produced as an `Int128`
    /// (`true`) or a `UInt128` (`false`).
    ///
    /// Arithmetic dispatch reads signedness from the *opcode* (`DivI`/`UDivI`,
    /// `Shr`/`Ushr`, `CmpI`/`CmpU`), exactly as the boxed-i64 path does, so the
    /// flag is not consulted there. It exists so a *value-only* consumer — chiefly
    /// `format_value_for_print`, which has no opcode and no static type — can
    /// render a wide `UInt128` (high bit set) as its true magnitude instead of a
    /// spurious negative i128. The one extra byte per entry is negligible and it
    /// leaves the NaN-box bit layout (and its encoding tests) untouched.
    static BOXED_I128S: RefCell<List<(u128, bool)>> = RefCell::new(List::new());
    static BOXED_I128_MAX_INDEX: Cell<u64> = const { Cell::new(BOXED_INT_INDEX_MASK) };

    // Thread-local storage for CBGR references
    static THIN_REFS: RefCell<List<ThinRef>> = RefCell::new(List::new());
    static FAT_REFS: RefCell<List<FatRef>> = RefCell::new(List::new());
}

/// Host storage behind a family of indexed VBC values on one thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub struct TableUsage {
    /// Issued indices, including those no longer reachable from a guest root.
    pub entries: usize,
    /// Bytes in the list's reserved element slots, including unused capacity.
    pub capacity_bytes: usize,
}

impl TableUsage {
    fn of<T>(table: &RefCell<List<T>>) -> Self {
        let elements = table.borrow();
        Self {
            entries: elements.len(),
            capacity_bytes: elements.capacity() * size_of::<T>(),
        }
    }
}

/// Read-only census shared by all VM instances on the current thread.
/// Counts exclude the guest heap, allocator overhead and the TLS headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub struct ValueTableUsage {
    /// Integers outside the inline payload range.
    pub boxed_i64: TableUsage,
    /// Signed and unsigned full-width integer payloads.
    pub boxed_i128: TableUsage,
    /// Thin reference carriers.
    pub thin_refs: TableUsage,
    /// Fat reference carriers.
    pub fat_refs: TableUsage,
}

impl ValueTableUsage {
    /// Take a snapshot between VM operations, without retiring any handles.
    pub fn current_thread() -> Self {
        Self {
            boxed_i64: BOXED_INTS.with(TableUsage::of),
            boxed_i128: BOXED_I128S.with(TableUsage::of),
            thin_refs: THIN_REFS.with(TableUsage::of),
            fat_refs: FAT_REFS.with(TableUsage::of),
        }
    }
}

/// Clears the current thread's NaN-boxed Value side tables (T0829).
///
/// The VBC Value representation uses thread-local `RefCell<List<_>>` side tables
/// to hold payloads too large to fit in 48 bits (boxed integers) or that are
/// structurally larger than 64 bits (CBGR `ThinRef` / `FatRef`). Each
/// [`Value::from_i64_boxed`], [`Value::from_i128_raw_signed`],
/// [`Value::from_thin_ref`], and [`Value::from_fat_ref`] call pushes onto the
/// calling thread's tables and stores the resulting index inside the returned
/// `Value`.
///
/// Because each OS thread owns an independent set of side tables, clearing the
/// calling thread's tables between consecutive in-process runs frees backing
/// storage and resets index allocation without ever affecting sibling threads.
///
/// # Safety contract
///
/// Any existing `Value` on the **current thread** whose payload is a side-table
/// index (boxed int, boxed i128, ThinRef, FatRef) becomes **dangling** after
/// this call. Callers MUST guarantee that no such `Value`s remain reachable on
/// the current thread before invoking this function.
pub fn reset_global_value_tables() {
    let _ = BOXED_INTS.try_with(|t| {
        let mut t = t.borrow_mut();
        t.clear();
        t.shrink_to_fit();
    });
    let _ = BOXED_I128S.try_with(|t| {
        let mut t = t.borrow_mut();
        t.clear();
        t.shrink_to_fit();
    });
    let _ = THIN_REFS.try_with(|t| {
        let mut t = t.borrow_mut();
        t.clear();
        t.shrink_to_fit();
    });
    let _ = FAT_REFS.try_with(|t| {
        let mut t = t.borrow_mut();
        t.clear();
        t.shrink_to_fit();
    });
}

// ============================================================================
// CBGR Reference Types
// ============================================================================

/// CBGR capability flags (16 bits).
///
/// These flags control what operations are permitted on a reference.
/// Capabilities can only be attenuated (removed), never added.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(transparent)]
pub struct Capabilities(pub u16);

impl Capabilities {
    /// Read permission - can dereference to read value.
    pub const READ: u16 = 0x0001;
    /// Write permission - can dereference to write value.
    pub const WRITE: u16 = 0x0002;
    /// Add permission - can add elements (for collections).
    pub const ADD: u16 = 0x0004;
    /// Remove permission - can remove elements (for collections).
    pub const REMOVE: u16 = 0x0008;
    /// Exclusive permission - no other references exist.
    pub const EXCLUSIVE: u16 = 0x0010;
    /// Delegate permission - can create sub-references.
    pub const DELEGATE: u16 = 0x0020;
    /// Alias permission - can be aliased (shared).
    pub const ALIAS: u16 = 0x0040;
    /// Drop permission - can be dropped/freed.
    pub const DROP: u16 = 0x0080;

    /// Full capabilities (all permissions).
    pub const FULL: Capabilities = Capabilities(0x00FF);

    /// Read-only capabilities.
    pub const READ_ONLY: Capabilities = Capabilities(Self::READ | Self::ALIAS);

    /// Mutable exclusive capabilities.
    pub const MUT_EXCLUSIVE: Capabilities = Capabilities(
        Self::READ
            | Self::WRITE
            | Self::ADD
            | Self::REMOVE
            | Self::EXCLUSIVE
            | Self::DELEGATE
            | Self::DROP,
    );

    /// Creates new capabilities with the given flags.
    #[inline]
    pub const fn new(flags: u16) -> Self {
        Capabilities(flags)
    }

    /// Checks if the given capability is present.
    #[inline]
    pub const fn has(&self, cap: u16) -> bool {
        (self.0 & cap) != 0
    }

    /// Attenuates (removes) capabilities, returning a new Capabilities.
    #[inline]
    pub const fn attenuate(&self, remove: u16) -> Self {
        Capabilities(self.0 & !remove)
    }

    /// Combines capabilities from two references (intersection).
    #[inline]
    pub const fn intersect(&self, other: &Self) -> Self {
        Capabilities(self.0 & other.0)
    }
}

/// ThinRef - Compact CBGR reference (16 bytes).
///
/// Used for references to sized types. Contains:
/// - Raw pointer to the data
/// - Generation counter for dangling reference detection
/// - Epoch and capabilities packed together
///
/// Layout: ptr:8 + generation:4 + epoch_caps:4 = 16 bytes
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct ThinRef {
    /// Raw pointer to the referenced data.
    pub ptr: *mut u8,
    /// Generation counter (32 bits).
    /// Incremented when the allocation is freed/reallocated.
    pub generation: u32,
    /// Packed epoch (16 bits) and capabilities (16 bits).
    /// epoch: bits 16-31, caps: bits 0-15
    pub epoch_caps: u32,
}

impl ThinRef {
    /// Creates a new ThinRef.
    #[inline]
    pub fn new(ptr: *mut u8, generation: u32, epoch: u16, caps: Capabilities) -> Self {
        Self {
            ptr,
            generation,
            epoch_caps: ((epoch as u32) << 16) | (caps.0 as u32),
        }
    }

    /// Creates a null ThinRef.
    #[inline]
    pub fn null() -> Self {
        Self {
            ptr: std::ptr::null_mut(),
            generation: 0,
            epoch_caps: 0,
        }
    }

    /// Returns the epoch.
    #[inline]
    pub fn epoch(&self) -> u16 {
        (self.epoch_caps >> 16) as u16
    }

    /// Returns the capabilities.
    #[inline]
    pub fn capabilities(&self) -> Capabilities {
        Capabilities((self.epoch_caps & 0xFFFF) as u16)
    }

    /// Returns true if this reference is null.
    #[inline]
    pub fn is_null(&self) -> bool {
        self.ptr.is_null()
    }

    /// Attenuates capabilities, returning a new ThinRef.
    #[inline]
    pub fn attenuate(&self, remove: u16) -> Self {
        let new_caps = self.capabilities().attenuate(remove);
        Self {
            ptr: self.ptr,
            generation: self.generation,
            epoch_caps: ((self.epoch() as u32) << 16) | (new_caps.0 as u32),
        }
    }
}

// SAFETY: ThinRef can be sent/shared across threads because:
// - `ptr` is a raw pointer to heap-allocated data protected by CBGR generation checks;
//  any access through the pointer is validated against the generation counter before
//  dereferencing, preventing use-after-free across threads
// - `generation` and `epoch_caps` are plain u32 values (immutable snapshot of the
//  allocation state at reference creation time), not shared mutable state
// - The CBGR validation protocol ensures that stale references (where generation or
//  epoch has changed) are detected and rejected at runtime, regardless of thread
// Invariant: callers must not dereference without CBGR validation
unsafe impl Send for ThinRef {}
unsafe impl Sync for ThinRef {}

impl Default for ThinRef {
    fn default() -> Self {
        Self::null()
    }
}

/// FatRef - Extended CBGR reference (32 bytes).
///
/// Used for references that need additional metadata:
/// - Slices (need length)
/// - Trait objects (need vtable pointer)
/// - Interior references (need offset)
///
/// Layout: ptr:8 + generation:4 + epoch_caps:4 + metadata:8 + offset:4 + reserved:4 = 32 bytes
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct FatRef {
    /// Thin reference portion (16 bytes).
    pub thin: ThinRef,
    /// Metadata (8 bytes) - interpreted based on reference type:
    /// - For slices: length as u64
    /// - For trait objects: vtable pointer
    /// - For other types: type-specific metadata
    pub metadata: u64,
    /// Offset from base pointer (for interior references).
    pub offset: u32,
    /// Reserved for future use (alignment padding).
    pub reserved: u32,
}

impl FatRef {
    /// Creates a new FatRef.
    #[inline]
    pub fn new(
        ptr: *mut u8,
        generation: u32,
        epoch: u16,
        caps: Capabilities,
        metadata: u64,
    ) -> Self {
        Self {
            thin: ThinRef::new(ptr, generation, epoch, caps),
            metadata,
            offset: 0,
            reserved: 0,
        }
    }

    /// Creates a slice reference.
    #[inline]
    pub fn slice(ptr: *mut u8, generation: u32, epoch: u16, caps: Capabilities, len: u64) -> Self {
        Self::new(ptr, generation, epoch, caps, len)
    }

    /// Creates a null FatRef.
    #[inline]
    pub fn null() -> Self {
        Self {
            thin: ThinRef::null(),
            metadata: 0,
            offset: 0,
            reserved: 0,
        }
    }

    /// Returns the pointer.
    #[inline]
    pub fn ptr(&self) -> *mut u8 {
        self.thin.ptr
    }

    /// Returns the generation.
    #[inline]
    pub fn generation(&self) -> u32 {
        self.thin.generation
    }

    /// Returns the epoch.
    #[inline]
    pub fn epoch(&self) -> u16 {
        self.thin.epoch()
    }

    /// Returns the capabilities.
    #[inline]
    pub fn capabilities(&self) -> Capabilities {
        self.thin.capabilities()
    }

    /// Physical element stride of a slice. Packed float formats retain their
    /// scalar interpretation separately from the byte width.
    #[inline]
    pub(crate) fn slice_element_size(&self) -> usize {
        match self.reserved {
            0 => std::mem::size_of::<Value>(),
            0x84 => 4,
            0x88 => 8,
            width => width as usize,
        }
    }

    /// Returns the metadata (interpreted as length for slices).
    #[inline]
    pub fn len(&self) -> u64 {
        self.metadata
    }

    /// Returns true if this fat reference has zero length (empty slice).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.metadata == 0
    }

    /// Returns true if this reference is null.
    #[inline]
    pub fn is_null(&self) -> bool {
        self.thin.is_null()
    }

    /// Converts to a ThinRef (discards metadata).
    #[inline]
    pub fn to_thin(&self) -> ThinRef {
        self.thin
    }

    /// Attenuates capabilities, returning a new FatRef.
    #[inline]
    pub fn attenuate(&self, remove: u16) -> Self {
        Self {
            thin: self.thin.attenuate(remove),
            metadata: self.metadata,
            offset: self.offset,
            reserved: self.reserved,
        }
    }
}

// SAFETY: FatRef can be sent/shared across threads because:
// - Contains a ThinRef (see ThinRef SAFETY justification above) plus metadata
// - `metadata` (u64), `offset` (u32), `reserved` (u32) are plain immutable data
// - The same CBGR validation protocol applies: all dereferences go through
//  generation/epoch checks that detect stale references regardless of thread
// Invariant: callers must not dereference without CBGR validation
unsafe impl Send for FatRef {}
unsafe impl Sync for FatRef {}

impl Default for FatRef {
    fn default() -> Self {
        Self::null()
    }
}

/// NaN-boxed runtime value.
///
/// All VBC runtime values are represented as 64-bit NaN-boxed values.
/// This provides efficient storage (8 bytes per value) and fast type
/// checking via bit manipulation.
///
/// # Safety
///
/// The internal representation assumes x86-64 or ARM64 with 48-bit
/// virtual addresses. On systems with larger address spaces, pointer
/// encoding may fail.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Value(u64);

impl Value {
    // ========================================================================
    // Constructors
    // ========================================================================

    /// Creates a float value.
    ///
    /// Signalling NaNs and quiet NaNs outside the tag space retain their
    /// IEEE bits. Boxed quiet NaNs retain their sign and low 48 fraction bits.
    #[inline]
    pub fn from_f64(f: f64) -> Self {
        let raw = Self(f.to_bits());
        if raw.is_float() {
            raw
        } else {
            Self(raw.0 | TAG_MASK)
        }
    }

    /// Constructs an exact binary64 value for a bitcast or a constant load.
    /// The three tag bits of a boxed quiet NaN cannot also carry its fraction.
    #[inline]
    pub(crate) fn try_from_f64_bits(bits: u64) -> Option<Self> {
        let value = Self::from_f64(f64::from_bits(bits));
        (bits & TAG_MASK == 0 || !value.is_nan_float()).then_some(value)
    }

    /// Float32 lives in a widened floating register. Use integer operations
    /// on NaNs so widening cannot quiet them. For a quiet NaN, stow the three
    /// fraction bits occupied by VM tags in otherwise zero extension bits.
    /// The sign, quiet bit and all 22 payload bits remain independently readable.
    pub(crate) fn from_f32_bits(bits: u32) -> Self {
        if bits & 0x7fff_ffff <= 0x7f80_0000 {
            return Self::from_f64(f64::from(f32::from_bits(bits)));
        }
        let sign = u64::from(bits >> 31) << 63;
        let mut payload = u64::from(bits & 0x007f_ffff) << 29;
        if bits & 0x0040_0000 != 0 {
            payload = (payload & !TAG_MASK) | ((payload & TAG_MASK) >> TAG_SHIFT);
        }
        Self::from_f64(f64::from_bits(sign | 0x7ff0_0000_0000_0000 | payload))
    }

    /// Recover the IEEE binary32 payload of a declared Float32 register.
    pub(crate) fn try_as_f32_bits(self) -> Option<u32> {
        let value = self.try_as_f64()?;
        let bits = value.to_bits();
        if bits & 0x7fff_ffff_ffff_ffff <= 0x7ff0_0000_0000_0000 {
            return Some((value as f32).to_bits());
        }
        let mut fraction = (bits >> 29) as u32 & 0x007f_ffff;
        if fraction & 0x0040_0000 != 0 {
            fraction |= (bits as u32 & 7) << (TAG_SHIFT - 29);
        }
        // A non-widened NaN from arithmetic may have only low payload bits.
        if fraction == 0 { fraction = 1; }
        Some(((bits >> 32) as u32 & 0x8000_0000) | 0x7f80_0000 | fraction)
    }

    /// Creates an integer value.
    ///
    /// Small integers (-2^47 to 2^47-1) are stored inline.
    /// Larger integers are automatically boxed (heap-allocated).
    #[inline]
    pub fn from_i64(i: i64) -> Self {
        if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&i) {
            // Inline: fits in 48-bit payload
            let payload = (i as u64) & PAYLOAD_MASK;
            Value(NAN_BITS | (TAG_INTEGER << TAG_SHIFT) | payload)
        } else {
            // Box: allocate on heap for large integers
            Self::from_i64_boxed(i)
        }
    }

    /// Fallibly creates an integer value, boxing only when outside the 48-bit
    /// inline range. Fails closed with [`BoxedIntegerTableOverflow`] without
    /// mutating `BOXED_INTS` if the side table is full (T6749).
    #[inline]
    pub fn try_from_i64(i: i64) -> Result<Self, BoxedIntegerTableOverflow> {
        if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&i) {
            let masked = (i as u64) & PAYLOAD_MASK;
            Ok(Value(NAN_BITS | (TAG_INTEGER << TAG_SHIFT) | masked))
        } else {
            Self::try_from_i64_boxed(i)
        }
    }

    /// Fallibly creates a boxed 64-bit integer value without ever wrapping an
    /// overflowing index into a corrupted inline integer or stale slot (T6749).
    #[inline]
    pub fn try_from_i64_boxed(i: i64) -> Result<Self, BoxedIntegerTableOverflow> {
        BOXED_INTS.with(|t| {
            let mut table = t.borrow_mut();
            let index = BOXED_I64_MAX_INDEX
                .with(|limit| admit_thread_boxed_index(table.len(), limit, 64))?;
            table.push(i);
            Ok(Value(
                NAN_BITS | (TAG_POINTER << TAG_SHIFT) | BOXED_INT_MARKER | index,
            ))
        })
    }

    /// Creates a boxed integer value (stored in thread-local table).
    ///
    /// Fails closed (panics with an explicit capacity diagnostic) rather than
    /// returning a silently corrupted value if `BOXED_INTS` is exhausted.
    /// Fallible VM paths should prefer [`Self::try_from_i64`].
    #[inline]
    fn from_i64_boxed(i: i64) -> Self {
        Self::try_from_i64_boxed(i).unwrap_or_else(|err| panic!("{err}"))
    }

    /// Fallibly creates a boxed 128-bit integer value from its raw bit pattern
    /// plus signedness flag. Fails closed with [`BoxedIntegerTableOverflow`]
    /// without mutating `BOXED_I128S` or aliasing an existing slot (T6749).
    #[inline]
    pub fn try_from_i128_raw_signed(
        raw: u128,
        signed: bool,
    ) -> Result<Self, BoxedIntegerTableOverflow> {
        BOXED_I128S.with(|t| {
            let mut table = t.borrow_mut();
            let index = BOXED_I128_MAX_INDEX
                .with(|limit| admit_thread_boxed_index(table.len(), limit, 128))?;
            table.push((raw, signed));
            Ok(Value(
                NAN_BITS
                    | (TAG_POINTER << TAG_SHIFT)
                    | BOXED_INT_MARKER
                    | BOXED_I128_WIDTH_BIT
                    | index,
            ))
        })
    }

    /// Fallibly creates a signed 128-bit integer value (`Int128`).
    #[inline]
    pub fn try_from_i128(i: i128) -> Result<Self, BoxedIntegerTableOverflow> {
        Self::try_from_i128_raw_signed(i as u128, true)
    }

    /// Fallibly creates an unsigned 128-bit integer value (`UInt128`).
    #[inline]
    pub fn try_from_u128(u: u128) -> Result<Self, BoxedIntegerTableOverflow> {
        Self::try_from_i128_raw_signed(u, false)
    }

    /// Creates a boxed 128-bit integer value from its raw bit pattern plus a
    /// signedness flag (T0272).
    ///
    /// Fails closed (panics with an explicit capacity diagnostic) rather than
    /// wrapping and aliasing slot 0 if `BOXED_I128S` is exhausted (T6749).
    /// Fallible VM paths should prefer [`Self::try_from_i128_raw_signed`].
    #[inline]
    pub fn from_i128_raw_signed(raw: u128, signed: bool) -> Self {
        Self::try_from_i128_raw_signed(raw, signed).unwrap_or_else(|err| panic!("{err}"))
    }

    /// Creates a boxed 128-bit integer from its raw bits, tagged as signed.
    ///
    /// Retained as the raw-bits entry point (callers that already hold two's-
    /// complement bits — arithmetic results, deserialization). Signedness only
    /// steers display; arithmetic takes it from the opcode.
    #[inline]
    pub fn from_i128_raw(raw: u128) -> Self {
        Self::from_i128_raw_signed(raw, true)
    }

    /// Creates a signed 128-bit integer value (`Int128`).
    #[inline]
    pub fn from_i128(i: i128) -> Self {
        Self::from_i128_raw_signed(i as u128, true)
    }

    /// Creates an unsigned 128-bit integer value (`UInt128`).
    #[inline]
    pub fn from_u128(u: u128) -> Self {
        Self::from_i128_raw_signed(u, false)
    }

    /// Creates a boolean value.
    #[inline]
    pub fn from_bool(b: bool) -> Self {
        Value(NAN_BITS | (TAG_BOOLEAN << TAG_SHIFT) | (b as u64))
    }

    /// Creates a character value.
    /// Characters are stored as integers (Unicode codepoint).
    #[inline]
    pub fn from_char(c: char) -> Self {
        Self::from_i64(c as i64)
    }

    /// Creates the unit value.
    #[inline]
    pub const fn unit() -> Self {
        Value(NAN_BITS | (TAG_UNIT << TAG_SHIFT))
    }

    /// Storage-only empty key. Safe Verum values never encode this payload:
    /// Unit has payload zero and register references require marker bit 47.
    /// An IEEE value matching this sentinel is boxed under TAG_NAN.
    pub(crate) const VACANT_HASH_KEY: Self = Self(nanbox::NAN_UNIT_HEADER | 1);

    #[inline]
    pub(crate) fn is_vacant_hash_key(self) -> bool {
        self == Self::VACANT_HASH_KEY
    }

    /// Creates a pointer value.
    ///
    /// # Safety
    ///
    /// The pointer must fit in 48 bits and remain valid for the
    /// lifetime of this value.
    #[inline]
    pub fn from_ptr<T>(ptr: *mut T) -> Self {
        Value(nanbox::encode_pointer(ptr as u64))
    }

    /// Encode an address supplied by guest arithmetic or a foreign function.
    pub(crate) fn from_exposed_address(address: u128) -> Option<Self> {
        (address <= u128::from(PAYLOAD_MASK)).then(|| Value(nanbox::encode_pointer(address as u64)))
    }

    /// Creates a small string value (up to 6 non-NUL bytes).
    ///
    /// The 48-bit payload holds six bytes with zero padding, without a length
    /// field. Text containing NUL must use the length-bearing heap encoding;
    /// otherwise trailing NUL bytes become indistinguishable from padding.
    /// Returns `None` when the input requires that encoding.
    #[inline]
    pub fn from_small_string(s: &str) -> Option<Self> {
        let bytes = s.as_bytes();
        if bytes.len() > 6 {
            return None;
        }
        // Pack and reject NUL in one traversal. Starting at the end puts
        // the first UTF-8 byte in the low octet on every host.
        let mut payload = 0u64;
        for &byte in bytes.iter().rev() {
            if byte == 0 {
                return None;
            }
            payload = (payload << 8) | u64::from(byte);
        }
        Some(Value(nanbox::NAN_SMALL_STRING_HEADER | payload))
    }

    /// Creates a small string directly from raw bytes (at most 6 non-NUL UTF-8 bytes).
    ///
    /// Uses a single-pass ASCII check so ASCII slices avoid `std::str::from_utf8`,
    /// while non-ASCII slices still validate complete UTF-8 identically to
    /// `std::str::from_utf8(bytes).ok().and_then(Value::from_small_string)`.
    #[inline]
    pub fn from_small_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() > 6 {
            return None;
        }
        let mut payload = 0u64;
        let mut non_ascii = 0u8;
        for &byte in bytes.iter().rev() {
            if byte == 0 {
                return None;
            }
            non_ascii |= byte & 0x80;
            payload = (payload << 8) | u64::from(byte);
        }
        if non_ascii != 0 && std::str::from_utf8(bytes).is_err() {
            return None;
        }
        Some(Value(nanbox::NAN_SMALL_STRING_HEADER | payload))
    }

    /// Creates a type reference value.
    #[inline]
    pub fn from_type(type_id: TypeId) -> Self {
        Value(NAN_BITS | (TAG_TYPE_REF << TAG_SHIFT) | (type_id.0 as u64))
    }

    /// Creates a function reference value.
    #[inline]
    pub fn from_function(func_id: FunctionId) -> Self {
        Value(NAN_BITS | (TAG_FUNC_REF << TAG_SHIFT) | (func_id.0 as u64))
    }

    /// Creates a nil/null value (null pointer).
    #[inline]
    pub fn nil() -> Self {
        Self::from_ptr(std::ptr::null_mut::<u8>())
    }

    /// Returns true if this value is nil (null pointer).
    #[inline]
    pub fn is_nil(&self) -> bool {
        self.0 == nanbox::NAN_POINTER_HEADER
    }

    /// Returns the raw 64-bit NaN-box bit-pattern of this Value.
    ///
    /// Used by interpreter handlers that need to round-trip the
    /// FULL Value through raw memory (e.g. `DerefMutRaw` writing
    /// a heap-allocated Variant pointer to a struct field's
    /// 8-byte slot). Use `as_i64` / `as_ptr` / etc. for the
    /// type-tagged accessors.
    #[inline]
    pub fn bits(&self) -> u64 {
        self.0
    }

    /// Creates a generator reference value.
    ///
    /// Generators are encoded using TAG_POINTER with the GENERATOR_MARKER bit set.
    /// Bits 0-44 hold the generator ID (45 bits total).
    ///
    /// Generator encoding: TAG_POINTER | GENERATOR_MARKER | (id & GENERATOR_ID_MASK).
    /// The generator ID indexes into the interpreter's generator table (Vec<Generator>).
    #[inline]
    pub fn from_generator(generator_id: u64) -> Self {
        debug_assert!(
            generator_id <= GENERATOR_ID_MASK,
            "Generator ID {} exceeds 45-bit limit",
            generator_id
        );
        Value(
            NAN_BITS
                | (TAG_POINTER << TAG_SHIFT)
                | GENERATOR_MARKER
                | (generator_id & GENERATOR_ID_MASK),
        )
    }

    /// Creates a ThinRef value (stored in global table).
    ///
    /// ThinRef is a 16-byte CBGR reference containing:
    /// - Pointer to data (8 bytes)
    /// - Generation counter (4 bytes)
    /// - Epoch + capabilities (4 bytes)
    ///
    /// Since ThinRef doesn't fit in 64 bits, it's stored in a global table
    /// and the index is encoded in the Value.
    #[inline]
    pub fn from_thin_ref(thin_ref: ThinRef) -> Self {
        THIN_REFS.with(|t| {
            let mut table = t.borrow_mut();
            let index = table.len() as u64;
            if index > THIN_INDEX_MASK { return Value::nil(); }
            table.push(thin_ref);
            Value(NAN_BITS | (TAG_POINTER << TAG_SHIFT) | THIN_REF_MARKER | index)
        })
    }

    pub(crate) fn projected_slot(id: u64) -> Option<Self> {
        (id <= THIN_INDEX_MASK).then(|| Value(NAN_BITS | (TAG_POINTER << TAG_SHIFT) | THIN_REF_MARKER | SLOT_REF_BIT | id))
    }

    pub(crate) fn projection_id(self) -> Option<u64> {
        self.is_projected_slot().then_some(self.0 & THIN_INDEX_MASK)
    }

    /// A managed projection cannot be exported as an unchecked address or slice.
    pub(crate) fn raw_thin_ref(&self) -> crate::interpreter::InterpreterResult<ThinRef> {
        self.try_as_thin_ref().ok_or_else(|| crate::interpreter::InterpreterError::InvalidOperand {
            message: "managed slot requires a checked Value access".into()
        })
    }

    /// Creates a FatRef value (stored in global table).
    ///
    /// FatRef is a 32-byte CBGR reference containing:
    /// - ThinRef (16 bytes)
    /// - Metadata (8 bytes) - length for slices, vtable for traits
    /// - Offset (4 bytes) - for interior references
    /// - Reserved (4 bytes)
    ///
    /// Since FatRef doesn't fit in 64 bits, it's stored in a global table
    /// and the index is encoded in the Value.
    #[inline]
    pub fn from_fat_ref(fat_ref: FatRef) -> Self {
        FAT_REFS.with(|t| {
            let mut table = t.borrow_mut();
            let index = table.len() as u64;
            if index > REF_INDEX_MASK {
                // Prevent OOM: return nil to signal overflow (safe fallback)
                return Value::nil();
            }
            table.push(fat_ref);
            Value(NAN_BITS | (TAG_POINTER << TAG_SHIFT) | FAT_REF_MARKER | index)
        })
    }

    /// Creates a CBGR register-reference value (T0367 tagged encoding).
    ///
    /// Encodes an ABSOLUTE interpreter register index, the CBGR generation
    /// captured at borrow time (low 22 bits), and a mutability flag under
    /// `TAG_UNIT` with the register-ref marker bit set — so the result can
    /// never collide with an `Int`, a plain `Unit`, or any other Value kind.
    /// See the `CBGR_REGREF_*` layout notes above.
    ///
    /// `abs_index` must be `< 1<<24` (the interpreter register file is bounded
    /// by `registers::MAX_SIZE = 1<<24`); larger values would alias and are a
    /// caller bug. `generation` is stored modulo 2^22.
    #[inline]
    pub fn cbgr_regref(abs_index: u32, generation: u32, mutable: bool) -> Self {
        debug_assert!(
            (abs_index as u64) <= CBGR_REGREF_ABS_MASK,
            "CBGR register index {} exceeds 24-bit field (register file max is 1<<24)",
            abs_index
        );
        let abs = (abs_index as u64) & CBGR_REGREF_ABS_MASK;
        let gen_field = ((generation as u64) & CBGR_REGREF_GEN_MASK) << CBGR_REGREF_GEN_SHIFT;
        let mut_bit = if mutable { CBGR_REGREF_MUT_BIT } else { 0 };
        Value(NAN_BITS | (TAG_UNIT << TAG_SHIFT) | CBGR_REGREF_MARKER | mut_bit | gen_field | abs)
    }

    // ========================================================================
    // Type Checks
    // ========================================================================

    /// Returns true if this value is a float (not a tagged value).
    #[inline]
    pub fn is_float(&self) -> bool {
        nanbox::unboxed_float(self.0)
    }

    /// True for a boxed quiet NaN of either sign. Signalling NaNs and
    /// unboxed quiet NaNs satisfy `is_float()`. Use `try_as_f64()` to
    /// read every floating representation.
    #[inline]
    pub fn is_nan_float(&self) -> bool {
        nanbox::boxed_nan(self.0)
    }

    /// Returns true if this value is a tagged value (not a pure float).
    #[inline]
    pub fn is_tagged(&self) -> bool {
        !self.is_float()
    }

    /// Returns the tag for tagged values.
    ///
    /// Returns None for pure float values.
    #[inline]
    pub fn tag(&self) -> Option<u8> {
        if self.is_float() {
            None
        } else {
            Some(((self.0 & TAG_MASK) >> TAG_SHIFT) as u8)
        }
    }

    /// Returns true if this is an inline integer (48-bit range).
    #[inline]
    pub fn is_inline_int(&self) -> bool {
        self.tag() == Some(TAG_INTEGER as u8)
    }

    /// Returns true if this is a boxed integer (heap-allocated for large values).
    ///
    /// Boxed integers are stored with both bit 47 and bit 46 set, plus an index
    /// into a global table. This encoding guarantees no collision with:
    /// - Encoded heap pointers: payload bit 47 is clear
    /// - Generators: bit 47 = 1, bit 46 = 0
    ///
    #[inline]
    pub fn is_boxed_int(&self) -> bool {
        self.tag() == Some(TAG_POINTER as u8)
            && (self.0 & BOXED_INT_MARKER) == BOXED_INT_MARKER // bits 47 and 46 set
            && (self.0 & FAT_REF_SUB_MARKER) == 0 // bit 45 clear: a FatRef sets 47|46|45 and must NOT be misread as a boxed int (mirrors is_thin_ref/is_generator, which require the higher sub-marker bit clear)
            && (self.0 & BOXED_I128_WIDTH_BIT) == 0 // bit 44 clear: a boxed-i128 (T0272) shares the 47|46 prefix and must NOT be misread as a boxed-i64
    }

    /// Returns true if this is a boxed 128-bit integer (T0272).
    ///
    /// Same boxed-int-family prefix as `is_boxed_int` (bits 47+46 set, bit 45
    /// clear) but with the width bit (bit 44) set, so the two are disjoint.
    #[inline]
    pub fn is_boxed_i128(&self) -> bool {
        self.tag() == Some(TAG_POINTER as u8)
            && (self.0 & BOXED_INT_MARKER) == BOXED_INT_MARKER // bits 47 and 46 set
            && (self.0 & FAT_REF_SUB_MARKER) == 0 // bit 45 clear: not a FatRef
            && (self.0 & BOXED_I128_WIDTH_BIT) != 0 // bit 44 set: the 128-bit split
    }

    /// Returns true if this is an integer of any width (inline, boxed-i64, or
    /// boxed-i128). Widened for T0272 in this one predicate so every "is this an
    /// integer" call site extends to Int128 without per-site edits.
    #[inline]
    pub fn is_int(&self) -> bool {
        self.is_inline_int() || self.is_boxed_int() || self.is_boxed_i128()
    }

    /// Returns true if this is a boolean.
    #[inline]
    pub fn is_bool(&self) -> bool {
        self.tag() == Some(TAG_BOOLEAN as u8)
    }

    /// Returns true if this is the unit value.
    ///
    /// Tightened for T0367 (CBGR-REGREF-TAG-1): a `TAG_UNIT` value is the unit
    /// value ONLY when its payload is zero. `Value::cbgr_regref` reuses
    /// `TAG_UNIT` with a nonzero marker bit for interpreter register-refs, so
    /// requiring payload == 0 keeps the two disjoint (`Value::unit()` is the
    /// sole payload-zero `TAG_UNIT` inhabitant). This also matches the codegen
    /// `is_unit` lowering, which compares against `NAN_UNIT_HEADER` exactly.
    #[inline]
    pub fn is_unit(&self) -> bool {
        self.tag() == Some(TAG_UNIT as u8) && (self.0 & PAYLOAD_MASK) == 0
    }

    /// Returns true if this is a CBGR register-reference (T0367 tagged form).
    ///
    /// EXACT tag test — the whole point of CBGR-REGREF-TAG-1: `TAG_UNIT` with
    /// the register-ref marker bit (47) set. No arithmetic-range guessing, so a
    /// user `Int` (any value, any sign) can never be misclassified as a ref.
    #[inline]
    pub fn is_cbgr_regref(&self) -> bool {
        self.tag() == Some(TAG_UNIT as u8) && (self.0 & CBGR_REGREF_MARKER) != 0
    }

    /// Absolute register index of a CBGR register-reference (bits 0-23).
    ///
    /// Only meaningful when [`is_cbgr_regref`](Self::is_cbgr_regref) is true.
    #[inline]
    pub fn cbgr_regref_abs(&self) -> u32 {
        (self.0 & CBGR_REGREF_ABS_MASK) as u32
    }

    /// Captured 22-bit CBGR generation of a register-reference (bits 24-45).
    ///
    /// Only meaningful when [`is_cbgr_regref`](Self::is_cbgr_regref) is true.
    #[inline]
    pub fn cbgr_regref_generation(&self) -> u32 {
        ((self.0 >> CBGR_REGREF_GEN_SHIFT) & CBGR_REGREF_GEN_MASK) as u32
    }

    /// True iff this CBGR register-reference is mutable (`&mut`, bit 46 set).
    ///
    /// Only meaningful when [`is_cbgr_regref`](Self::is_cbgr_regref) is true.
    #[inline]
    pub fn cbgr_regref_is_mut(&self) -> bool {
        (self.0 & CBGR_REGREF_MUT_BIT) != 0
    }

    /// Returns true if this is a pointer.
    ///
    /// Note: Boxed integers share the TAG_POINTER tag but are semantically
    /// integers, not pointers. This returns `false` for boxed integers so that
    /// `is_ptr()` callers never attempt to dereference a boxed integer's
    /// encoded index as a raw memory address.
    ///
    /// T0272: the boxed-int family has TWO widths — boxed-i64 (`is_boxed_int`,
    /// bit 44 clear) and boxed-i128 (`is_boxed_i128`, bit 44 set). BOTH must be
    /// excluded. The i128 half was added by the T0272 foundation but this
    /// predicate was not updated, so a boxed-i128 (its low bits an index like
    /// 0/1/2…) reported `is_ptr() == true`; every `is_ptr()`-guarded deref then
    /// read that small index as a raw address and SIGSEGV'd. Excluding it here
    /// fixes the whole class in one place — the many `is_ptr() && !is_boxed_int()`
    /// deref guards downstream inherit the correct answer automatically.
    #[inline]
    pub fn is_ptr(&self) -> bool {
        self.tag() == Some(TAG_POINTER as u8) && !self.is_boxed_int() && !self.is_boxed_i128() && !self.is_projected_slot()
    }

    /// Returns true if this is a small string.
    #[inline]
    pub fn is_small_string(&self) -> bool {
        self.tag() == Some(TAG_SMALL_STRING as u8)
    }

    /// Returns true if this is a type reference.
    #[inline]
    pub fn is_type_ref(&self) -> bool {
        self.tag() == Some(TAG_TYPE_REF as u8)
    }

    /// Returns true if this is a function reference.
    #[inline]
    pub fn is_func_ref(&self) -> bool {
        self.tag() == Some(TAG_FUNC_REF as u8)
    }

    /// Returns true if this is a generator reference.
    ///
    /// Generators use TAG_POINTER with bit 47 set and bit 46 clear.
    /// This distinguishes them from:
    /// - Encoded heap pointers: payload bit 47 is clear
    /// - Boxed integers: bit 47 = 1, bit 46 = 1
    ///
    /// Checks if this value is a generator reference. Distinguished from other pointer-tagged
    /// values by: bit 47 set (SPECIAL_VALUE_MARKER), bit 46 clear (not boxed int), bit 45 clear (not ThinRef).
    #[inline]
    pub fn is_generator(&self) -> bool {
        self.tag() == Some(TAG_POINTER as u8)
            && (self.0 & SPECIAL_VALUE_MARKER) != 0  // bit 47 set
            && (self.0 & BOXED_INT_SUB_MARKER) == 0  // bit 46 clear
            && (self.0 & THIN_REF_SUB_MARKER) == 0 // bit 45 clear (not ThinRef)
    }

    /// Returns true if this is a ThinRef (CBGR managed reference).
    ///
    /// ThinRef values use TAG_POINTER with bit 47 set, bit 46 clear, and bit 45 set.
    /// This distinguishes them from:
    /// - Encoded heap pointers: payload bit 47 is clear
    /// - Generators: bit 47 = 1, bit 46 = 0, bit 45 = 0
    /// - Boxed integers: bit 47 = 1, bit 46 = 1, bit 45 = 0
    /// - FatRef: bit 47 = 1, bit 46 = 1, bit 45 = 1
    #[inline]
    pub fn is_thin_ref(&self) -> bool {
        self.tag() == Some(TAG_POINTER as u8)
            && (self.0 & THIN_REF_MARKER) == THIN_REF_MARKER  // bits 47 and 45 set
            && (self.0 & BOXED_INT_SUB_MARKER) == 0 // bit 46 clear
    }

    /// A protected slot handle can only be dereferenced by its issuing heap.
    pub(crate) fn is_projected_slot(&self) -> bool {
        self.is_thin_ref() && self.0 & SLOT_REF_BIT != 0
    }

    /// Returns true if this is a FatRef (CBGR managed reference with metadata).
    ///
    /// FatRef values use TAG_POINTER with bits 47, 46, and 45 all set.
    /// This distinguishes them from:
    /// - Encoded heap pointers: payload bit 47 is clear
    /// - Generators: bit 47 = 1, bit 46 = 0, bit 45 = 0
    /// - ThinRef: bit 47 = 1, bit 46 = 0, bit 45 = 1
    /// - Boxed integers: bit 47 = 1, bit 46 = 1, bit 45 = 0
    #[inline]
    pub fn is_fat_ref(&self) -> bool {
        self.tag() == Some(TAG_POINTER as u8) && (self.0 & FAT_REF_MARKER) == FAT_REF_MARKER // bits 47, 46, and 45 all set
    }

    /// Returns true if this is any CBGR reference (ThinRef or FatRef).
    #[inline]
    pub fn is_cbgr_ref(&self) -> bool {
        self.is_thin_ref() || self.is_fat_ref()
    }

    /// Returns true if this is a regular pointer (not a generator, boxed int, ThinRef, FatRef, or nil).
    ///
    /// Address classification uses only the encoded value, before projection.
    #[inline]
    pub fn is_regular_ptr(&self) -> bool {
        nanbox::raw_pointer(self.0) && !self.is_nil()
    }

    // ========================================================================
    // Extractors
    // ========================================================================

    /// Extracts as f64.
    ///
    /// # Panics
    ///
    /// Panics if this is not a float value.
    #[inline]
    pub fn as_f64(&self) -> f64 {
        if self.is_float() {
            return f64::from_bits(self.0);
        }
        if self.is_nan_float() {
            return f64::from_bits(self.0 & !TAG_MASK);
        }
        // T1048. An INTEGER reaching here is a caller's mistake — but
        // the behaviour it used to get was strictly worse than the
        // mistake: `debug_assert!` is compiled OUT in release, so a
        // debug build ABORTED while a release build read the integer's
        // NaN-box through `f64::from_bits` and returned a quiet NaN.
        // The two builds disagreed about the VALUE, and the release
        // one lied.
        //
        // Widening an integer is the answer every caller wanted
        // anyway: every site measured was a float method reading an
        // ARGUMENT (`min`, `max`, `clamp`, `pow`), where an Int
        // argument means 2, not NaN. `try_as_f64` remains the strict
        // question for callers that need one.
        if self.is_int() {
            return self.as_i64() as f64;
        }
        // Neither float nor integer is a genuine type confusion — a
        // pointer or a boolean read as a number — and that still trips
        // in debug. `VERUM_TRACE_ASF64=1` names the caller without
        // aborting, because 221 call sites cannot be audited by
        // reading.
        if std::env::var("VERUM_TRACE_ASF64").is_ok() {
            eprintln!(
                "[as_f64] non-numeric tag={:?} raw=0x{:016x}\n{}",
                self.tag(),
                self.0,
                std::backtrace::Backtrace::force_capture()
            );
        }
        debug_assert!(self.is_float(), "Expected float, got {:?}", self.tag());
        f64::from_bits(self.0)
    }

    /// Extracts as i64.
    ///
    /// Handles both inline integers (48-bit) and boxed integers (table-stored).
    ///
    /// # Panics
    ///
    /// Panics if this is not an integer value.
    ///
    /// For boxed integers whose index falls outside the current
    /// `BOXED_INTS` table (e.g. because `reset_global_value_tables()` was
    /// called while the `Value` remained reachable through a cached side
    /// structure like a Mutex-held ConstantEntry, or because a bit pattern
    /// from an adjacent Value family is being misclassified), return `0`
    /// rather than indexing past the end. This is a hard-crash → soft-nil
    /// downgrade: the panic used to take down `vtest-check` threads during
    /// batch L2 runs; the benign fallback lets the surrounding typecheck
    /// carry on and surface any upstream miscoding as normal type errors
    /// instead of an out-of-bounds abort.
    #[inline]
    pub fn as_i64(&self) -> i64 {
        debug_assert!(self.is_int(), "Expected int, got {:?}", self.tag());
        if self.is_boxed_i128() {
            // A 128-bit value read through the i64 window: return the low 64
            // bits (a deliberate, lossy narrowing — full-width reads go through
            // `as_i128_raw`). Without this branch is_boxed_i128 would fall to
            // the inline arm below and decode the tagged bits as garbage.
            return self.as_i128_raw() as i64;
        }
        if self.is_boxed_int() {
            // Boxed: look up in current thread's table
            let index = (self.0 & BOXED_INT_INDEX_MASK) as usize;
            BOXED_INTS.with(|t| t.borrow().get(index).copied().unwrap_or(0))
        } else {
            // Inline: sign-extend from 48 bits to 64 bits
            let payload = (self.0 & PAYLOAD_MASK) as i64;
            (payload << 16) >> 16
        }
    }

    /// Reads a 128-bit integer's raw bit pattern (T0272).
    ///
    /// For a boxed-i128 Value, indexes `BOXED_I128S`. For any narrower integer
    /// (inline or boxed-i64) it widens the i64 value with SIGN extension — the
    /// signed default; an unsigned caller that needs zero-extension of a narrow
    /// value should mask before widening. Non-integers read as 0, mirroring
    /// `as_i64`.
    #[inline]
    pub fn as_i128_raw(&self) -> u128 {
        if self.is_boxed_i128() {
            let index = (self.0 & BOXED_INT_INDEX_MASK) as usize;
            BOXED_I128S.with(|t| t.borrow().get(index).map(|(raw, _)| *raw).unwrap_or(0))
        } else if self.is_int() {
            // Sign-extend the narrower integer into 128 bits.
            (self.as_i64() as i128) as u128
        } else {
            0
        }
    }

    /// True iff this boxed-i128 was produced as a signed `Int128` (T0272).
    ///
    /// Only meaningful when [`is_boxed_i128`](Self::is_boxed_i128) is true; a
    /// non-boxed-i128 (or an out-of-range OOM-wrapped index, whose entry was
    /// never pushed) reports `true` (the signed default), matching
    /// `from_i128_raw`. Consulted only where signedness cannot come from an
    /// opcode — namely display.
    #[inline]
    pub fn boxed_i128_is_signed(&self) -> bool {
        if self.is_boxed_i128() {
            let index = (self.0 & BOXED_INT_INDEX_MASK) as usize;
            BOXED_I128S.with(|t| t.borrow().get(index).map(|(_, signed)| *signed).unwrap_or(true))
        } else {
            true
        }
    }

    /// Extracts as bool.
    ///
    /// # Panics
    ///
    /// Panics if this is not a boolean value.
    #[inline]
    pub fn as_bool(&self) -> bool {
        debug_assert!(self.is_bool(), "Expected bool, got {:?}", self.tag());
        (self.0 & 1) != 0
    }

    /// Returns true if this value is "truthy" for conditional branching.
    ///
    /// - Bool: true/false
    /// - Int: non-zero is truthy
    /// - Nil/Unit: falsy
    /// - Pointer: non-null is truthy
    /// - Other: truthy
    #[inline]
    pub fn is_truthy(&self) -> bool {
        if self.is_bool() {
            (self.0 & 1) != 0
        } else if self.is_int() {
            self.as_i64() != 0
        } else {
            !(self.is_nil() || self.is_unit())
        }
    }

    /// Extracts as i64, accepting both Int and Bool values.
    ///
    /// Bool is coerced to 0 (false) or 1 (true). This is used by integer
    /// comparison handlers which may receive Bool operands from codegen
    /// (Bool is classified as a primitive type).
    ///
    /// # Panics
    ///
    /// Panics if this is neither an integer nor a boolean value.
    #[inline]
    pub fn as_integer_compatible(&self) -> i64 {
        if self.is_bool() {
            (self.0 & 1) as i64
        } else if self.is_float() {
            self.as_f64() as i64
        } else if self.is_int() {
            self.as_i64()
        } else if let Some(address) = nanbox::pointer_address(self.0) {
            address as i64
        } else if self.is_ptr() {
            // VM handles keep their existing comparison by tagged payload.
            (self.0 & PAYLOAD_MASK) as i64
        } else if self.is_unit() || self.is_nil() {
            0
        } else {
            // Fallback: extract raw payload bits as signed integer.
            // Covers TypeRef, FuncRef, SmallString, etc.
            let payload = (self.0 & PAYLOAD_MASK) as i64;
            (payload << 16) >> 16
        }
    }

    /// Extracts as char.
    ///
    /// Characters are stored as integers (Unicode codepoint).
    /// Returns the character corresponding to the stored codepoint.
    ///
    /// # Panics
    ///
    /// Panics if this is not an integer value or the value is not a valid char.
    #[inline]
    pub fn as_char(&self) -> char {
        let codepoint = self.as_i64();
        char::from_u32(codepoint as u32).expect("Invalid character codepoint")
    }

    /// Extracts the address of a raw pointer. Managed references and generators
    /// have no raw address; their typed accessors resolve them separately.
    ///
    /// # Panics
    ///
    /// Panics if this is not a pointer value.
    #[inline]
    pub fn as_ptr<T>(&self) -> *mut T {
        debug_assert!(self.is_ptr(), "Expected pointer, got {:?}", self.tag());
        nanbox::pointer_address(self.0).unwrap_or(0) as *mut T
    }

    /// Extracts as small string.
    ///
    /// # Panics
    ///
    /// Panics if this is not a small string value.
    #[inline]
    pub fn as_small_string(&self) -> SmallString {
        debug_assert!(
            self.is_small_string(),
            "Expected small string, got {:?}",
            self.tag()
        );
        let payload = self.0 & PAYLOAD_MASK;
        // Extract all six bytes directly from little-endian representation.
        // Inline strings contain no NUL, so the highest nonzero byte position
        // equals `(64 - leading_zeros).div_ceil(8)`.
        let le = payload.to_le_bytes();
        let bytes = [le[0], le[1], le[2], le[3], le[4], le[5]];
        let len = if payload == 0 {
            0
        } else {
            (64 - payload.leading_zeros() as usize).div_ceil(8)
        };
        SmallString { bytes, len }
    }

    /// Extracts as TypeId.
    ///
    /// # Panics
    ///
    /// Panics if this is not a type reference.
    #[inline]
    pub fn as_type_id(&self) -> TypeId {
        debug_assert!(
            self.is_type_ref(),
            "Expected type ref, got {:?}",
            self.tag()
        );
        TypeId((self.0 & PAYLOAD_MASK) as u32)
    }

    /// Extracts as FunctionId.
    ///
    /// # Panics
    ///
    /// Panics if this is not a function reference.
    #[inline]
    pub fn as_func_id(&self) -> FunctionId {
        debug_assert!(
            self.is_func_ref(),
            "Expected func ref, got {:?}",
            self.tag()
        );
        FunctionId((self.0 & PAYLOAD_MASK) as u32)
    }

    /// Extracts the generator ID from a generator value.
    ///
    /// # Panics
    ///
    /// Panics if this is not a generator reference.
    ///
    /// Extracts the 45-bit generator ID from bits 0-44 of the NaN-boxed value.
    /// The ID indexes into the interpreter's generator table for state lookup/resume.
    #[inline]
    pub fn as_generator_id(&self) -> u64 {
        debug_assert!(
            self.is_generator(),
            "Expected generator, got {:?}",
            self.tag()
        );
        self.0 & GENERATOR_ID_MASK
    }

    /// Extracts the FatRef from a FatRef value.
    ///
    /// # Panics
    ///
    /// Panics if this is not a FatRef value.
    #[inline]
    pub fn as_fat_ref(&self) -> FatRef {
        debug_assert!(self.is_fat_ref(), "Expected FatRef, got {:?}", self.tag());
        self.try_as_fat_ref()
            .expect("FatRef side-table slot missing on current thread")
    }

    // ========================================================================
    // Safe Extractors (Return Option)
    // ========================================================================

    /// Tries to extract as f64.
    #[inline]
    pub fn try_as_f64(&self) -> Option<f64> {
        if self.is_float() || self.is_nan_float() {
            Some(self.as_f64())
        } else {
            None
        }
    }

    /// Table index of a boxed 64-bit integer (`self.is_boxed_int()` must hold).
    #[inline(always)]
    pub(crate) fn boxed_int_index(self) -> usize {
        debug_assert!(self.is_boxed_int());
        (self.0 & BOXED_INT_INDEX_MASK) as usize
    }

    /// Borrow the current thread's boxed-i64 slice once across a read-only scan
    /// (e.g. `Map` linear probing over 63-bit hashes), avoiding per-bucket TLS
    /// and `RefCell::borrow()` overhead. Callers must not invoke any function
    /// that allocates new boxed integers inside `f`.
    #[inline]
    pub(crate) fn with_boxed_ints<R>(f: impl FnOnce(&[i64]) -> R) -> R {
        BOXED_INTS.with(|t| f(t.borrow().as_slice()))
    }

    /// Exact UInt64 register bits for fixed-width reinterpretation. A high
    /// sign bit belongs to the word. Reject boxed 128-bit values and absent
    /// entries instead of narrowing them or inventing a zero word.
    #[inline]
    pub(crate) fn try_as_u64_bits(self) -> Option<u64> {
        if self.is_inline_int() {
            return Some(self.as_i64() as u64);
        }
        if !self.is_boxed_int() {
            return None;
        }
        let index = (self.0 & BOXED_INT_INDEX_MASK) as usize;
        BOXED_INTS.with(|t| t.borrow().get(index).map(|&value| value as u64))
    }

    /// Exact UInt128 register bits for full-width unsigned arithmetic.
    /// Narrow integers (inline or boxed 64-bit) zero-extend from their exact
    /// 64-bit unsigned bit pattern; boxed 128-bit values return their stored
    /// 128-bit bits. Rejects non-integers and absent table entries instead of
    /// sign-extending or inventing zero.
    #[inline]
    pub(crate) fn try_as_u128_bits(self) -> Option<u128> {
        if self.is_boxed_i128() {
            let index = (self.0 & BOXED_INT_INDEX_MASK) as usize;
            return BOXED_I128S.with(|t| t.borrow().get(index).map(|&(raw, _)| raw));
        }
        self.try_as_u64_bits().map(u128::from)
    }

    /// Project the low word like `as_i64`, but reject missing side-table
    /// entries instead of reporting them as a genuine integer zero.
    #[inline(always)]
    pub fn try_as_i64(&self) -> Option<i64> {
        if self.is_inline_int() {
            let raw = self.0 & PAYLOAD_MASK;
            return Some(((raw << 16) as i64) >> 16);
        }
        self.try_as_i64_slow()
    }

    #[cold]
    fn try_as_i64_slow(self) -> Option<i64> {
        self.try_as_u128_bits().map(|bits| bits as i64)
    }

    /// Tries to extract as bool.
    #[inline]
    pub fn try_as_bool(&self) -> Option<bool> {
        if self.is_bool() {
            Some(self.as_bool())
        } else {
            None
        }
    }

    /// Tries to extract as generator ID.
    ///
    /// Returns Some(generator_id) if this is a generator value, None otherwise.
    #[inline]
    pub fn try_as_generator_id(&self) -> Option<u64> {
        if self.is_generator() {
            Some(self.as_generator_id())
        } else {
            None
        }
    }

    /// Tries to extract as ThinRef.
    #[inline]
    pub fn try_as_thin_ref(&self) -> Option<ThinRef> {
        if !self.is_thin_ref() || self.is_projected_slot() { return None; }
        let index = (self.0 & THIN_INDEX_MASK) as usize;
        THIN_REFS.with(|t| t.borrow().get(index).copied())
    }

    /// Tries to extract as FatRef.
    #[inline]
    pub fn try_as_fat_ref(&self) -> Option<FatRef> {
        if !self.is_fat_ref() {
            return None;
        }
        let index = (self.0 & REF_INDEX_MASK) as usize;
        FAT_REFS.with(|t| t.borrow().get(index).copied())
    }

    // ========================================================================
    // Raw Access
    // ========================================================================

    /// Returns the raw 64-bit representation.
    #[inline]
    pub fn to_bits(&self) -> u64 {
        self.0
    }

    /// Creates a value from raw bits.
    #[inline]
    pub fn from_bits(bits: u64) -> Self {
        Value(bits)
    }
}

impl Default for Value {
    fn default() -> Self {
        Value::unit()
    }
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        // For floats, use bit comparison (handles NaN properly)
        self.0 == other.0
    }
}

impl Eq for Value {}

impl std::hash::Hash for Value {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_float() {
            write!(f, "Value::Float({:?})", self.as_f64())
        } else if self.is_generator() {
            // Check generator before generic pointer (generators use TAG_POINTER)
            write!(f, "Value::Generator({})", self.as_generator_id())
        } else if self.is_thin_ref() {
            // Check ThinRef before generic pointer (uses TAG_POINTER)
            let Some(thin_ref) = self.try_as_thin_ref() else {
                return f.write_str("Value::ManagedSlotRef");
            };
            write!(
                f,
                "Value::ThinRef({:p}, gen={}, epoch={}, caps={:#x})",
                thin_ref.ptr,
                thin_ref.generation,
                thin_ref.epoch(),
                thin_ref.capabilities().0
            )
        } else if self.is_fat_ref() {
            // Check FatRef before boxed int (both have bit 46 set)
            let fat_ref = self.as_fat_ref();
            write!(
                f,
                "Value::FatRef({:p}, gen={}, epoch={}, caps={:#x}, len={})",
                fat_ref.ptr(),
                fat_ref.generation(),
                fat_ref.epoch(),
                fat_ref.capabilities().0,
                fat_ref.len()
            )
        } else if self.is_boxed_int() {
            // Check boxed int before generic pointer (boxed ints use TAG_POINTER)
            write!(f, "Value::BoxedInt({})", self.as_i64())
        } else if self.is_cbgr_regref() {
            // Check register-ref before the generic TAG_UNIT arm (T0367: a
            // register-ref reuses TAG_UNIT with a marker bit) so it never
            // mis-prints as `Value::Unit`.
            write!(
                f,
                "Value::CbgrRegRef(abs={}, gen={}, mut={})",
                self.cbgr_regref_abs(),
                self.cbgr_regref_generation(),
                self.cbgr_regref_is_mut()
            )
        } else {
            match self.tag() {
                Some(tag) if tag == TAG_INTEGER as u8 => {
                    write!(f, "Value::Int({})", self.as_i64())
                }
                Some(tag) if tag == TAG_BOOLEAN as u8 => {
                    write!(f, "Value::Bool({})", self.as_bool())
                }
                Some(tag) if tag == TAG_UNIT as u8 => write!(f, "Value::Unit"),
                Some(tag) if tag == TAG_POINTER as u8 => {
                    write!(f, "Value::Ptr({:p})", self.as_ptr::<u8>())
                }
                Some(tag) if tag == TAG_SMALL_STRING as u8 => {
                    write!(f, "Value::SmallStr({:?})", self.as_small_string())
                }
                Some(tag) if tag == TAG_TYPE_REF as u8 => {
                    write!(f, "Value::Type({:?})", self.as_type_id())
                }
                Some(tag) if tag == TAG_FUNC_REF as u8 => {
                    write!(f, "Value::Func({:?})", self.as_func_id())
                }
                Some(tag) if tag == TAG_NAN as u8 => {
                    write!(f, "Value::NaN({:?})", self.as_f64())
                }
                Some(tag) => write!(f, "Value::Unknown(tag={}, bits={:#x})", tag, self.0),
                None => write!(f, "Value::Float({:?})", self.as_f64()),
            }
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_float() || self.is_nan_float() {
            write!(f, "{}", self.as_f64())
        } else if self.is_generator() {
            write!(f, "<generator#{}>", self.as_generator_id())
        } else if self.is_thin_ref() {
            write!(f, "<ref>")
        } else if self.is_fat_ref() {
            let fat_ref = self.as_fat_ref();
            write!(f, "<ref[{}]>", fat_ref.len())
        } else if self.is_boxed_int() {
            // Boxed integers display as regular integers
            write!(f, "{}", self.as_i64())
        } else if self.is_cbgr_regref() {
            // T0367: register-ref reuses TAG_UNIT with a marker bit.
            write!(f, "<regref>")
        } else {
            match self.tag() {
                Some(tag) if tag == TAG_INTEGER as u8 => write!(f, "{}", self.as_i64()),
                Some(tag) if tag == TAG_BOOLEAN as u8 => write!(f, "{}", self.as_bool()),
                Some(tag) if tag == TAG_UNIT as u8 => write!(f, "()"),
                Some(tag) if tag == TAG_POINTER as u8 => write!(f, "<ptr>"),
                Some(tag) if tag == TAG_SMALL_STRING as u8 => {
                    write!(f, "{}", self.as_small_string())
                }
                Some(tag) if tag == TAG_TYPE_REF as u8 => write!(f, "<type>"),
                Some(tag) if tag == TAG_FUNC_REF as u8 => write!(f, "<func>"),
                _ => write!(f, "<unknown>"),
            }
        }
    }
}

// ============================================================================
// Small String Helper
// ============================================================================

/// Small string extracted from a NaN-boxed value (max 6 bytes).
#[derive(Clone, Copy)]
pub struct SmallString {
    bytes: [u8; 6],
    len: usize,
}

impl SmallString {
    /// Returns the string as a byte slice.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Returns the string as a str.
    pub fn as_str(&self) -> &str {
        // SmallString bytes originate from `&str` via `Value::from_small_string`,
        // which takes `&str` (guaranteed UTF-8). The `as_small_string()` method only
        // extracts those same bytes back. Use checked conversion in release builds
        // to guard against memory corruption.
        #[cfg(debug_assertions)]
        {
            std::str::from_utf8(&self.bytes[..self.len]).unwrap_or_else(|e| {
                panic!(
                    "SmallString contains invalid UTF-8: {:?}, error: {}",
                    &self.bytes[..self.len],
                    e
                )
            })
        }
        #[cfg(not(debug_assertions))]
        {
            // In release: use checked conversion to prevent UB from corruption.
            // Falls back to empty string on invalid UTF-8 rather than UB.
            std::str::from_utf8(&self.bytes[..self.len]).unwrap_or("")
        }
    }

    /// Returns the length.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns true if empty.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl fmt::Debug for SmallString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

impl fmt::Display for SmallString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// CBGR runtime layout drift contract.
    ///
    /// `ThinRef` and `FatRef` are FFI-shared with codegen-emitted LLVM IR
    /// (`verum_codegen::llvm::cbgr`) and the canonical Verum stdlib
    /// declarations in `core/mem/{thin_ref,fat_ref}.vr`. Their on-stack
    /// byte total must equal `verum_common::layout::{THIN_REF_SIZE,
    /// FAT_REF_SIZE}` — drift here means the LLVM lowering writes a
    /// struct of one shape while the runtime reads it as another, and
    /// any cross-tier `&T` round-trip silently corrupts memory.
    ///
    /// The previous codegen lowering emitted a 24-byte 4-field FatRef
    /// while runtime + stdlib used the canonical 32-byte 6-field shape;
    /// these assertions pin the shape so the bug cannot recur silently.
    #[test]
    fn cbgr_runtime_layout_matches_canonical() {
        assert_eq!(
            std::mem::size_of::<ThinRef>(),
            verum_common::layout::THIN_REF_SIZE as usize,
            "ThinRef runtime layout drifted from canonical THIN_REF_SIZE",
        );
        assert_eq!(
            std::mem::size_of::<FatRef>(),
            verum_common::layout::FAT_REF_SIZE as usize,
            "FatRef runtime layout drifted from canonical FAT_REF_SIZE — \
             check `core/mem/fat_ref.vr` and `verum_codegen::llvm::cbgr`",
        );
        // Alignment also matters for FFI: every field must land on its
        // natural boundary, otherwise codegen-emitted struct GEPs will
        // disagree with the Rust layout.
        assert_eq!(
            std::mem::align_of::<FatRef>(),
            std::mem::align_of::<u64>(),
            "FatRef must be 8-byte-aligned (per @repr(C, align(8)) in core/mem/fat_ref.vr)",
        );
    }

    /// CBGR per-field offset drift contract.
    ///
    /// Codegen IR (`verum_codegen::llvm::platform_ir::emit_cbgr_ir` /
    /// `mlir::dialect::cbgr`) loads `generation` / `epoch_and_caps` from
    /// hardcoded byte offsets into the runtime struct. Those offsets are
    /// now declared as named constants in `verum_common::layout`; this
    /// test verifies that the actual Rust `#[repr(C)]` lowering puts
    /// each field at the offset the codegen expects. Reordering a field
    /// in `ThinRef` / `FatRef` without updating the layout module would
    /// be silent miscompilation otherwise.
    #[test]
    fn cbgr_runtime_field_offsets_match_canonical() {
        use verum_common::layout::{
            FAT_REF_METADATA_OFFSET, FAT_REF_OFFSET_FROM_BASE_OFFSET, FAT_REF_RESERVED_OFFSET,
            THIN_REF_EPOCH_CAPS_OFFSET, THIN_REF_GENERATION_OFFSET, THIN_REF_PTR_OFFSET,
        };

        // ThinRef field offsets — read by `verum_cbgr_check` IR.
        assert_eq!(
            std::mem::offset_of!(ThinRef, ptr) as u64,
            THIN_REF_PTR_OFFSET,
            "ThinRef::ptr offset drifted",
        );
        assert_eq!(
            std::mem::offset_of!(ThinRef, generation) as u64,
            THIN_REF_GENERATION_OFFSET,
            "ThinRef::generation offset drifted — check verum_cbgr_check IR emission",
        );
        assert_eq!(
            std::mem::offset_of!(ThinRef, epoch_caps) as u64,
            THIN_REF_EPOCH_CAPS_OFFSET,
            "ThinRef::epoch_caps offset drifted — check verum_cbgr_check IR emission",
        );

        // FatRef extension fields — read by `verum_cbgr_check_fat` IR.
        // Note: FatRef shares the first 3 fields with ThinRef (verified
        // via the embedded `thin: ThinRef` field); checking the
        // extension fields below covers the remaining 16 bytes.
        assert_eq!(
            std::mem::offset_of!(FatRef, metadata) as u64,
            FAT_REF_METADATA_OFFSET,
            "FatRef::metadata offset drifted",
        );
        assert_eq!(
            std::mem::offset_of!(FatRef, offset) as u64,
            FAT_REF_OFFSET_FROM_BASE_OFFSET,
            "FatRef::offset (offset_from_base) offset drifted",
        );
        assert_eq!(
            std::mem::offset_of!(FatRef, reserved) as u64,
            FAT_REF_RESERVED_OFFSET,
            "FatRef::reserved offset drifted",
        );
    }

    /// NaN-box header drift contract.
    ///
    /// Pre-shifted tagged headers MUST equal `NAN_BITS | (TAG << TAG_SHIFT)`.
    /// LLVM codegen reads `verum_vbc::value::nanbox::NAN_*_HEADER` to build
    /// Tier-1 values; the Tier-0 dispatch handlers read the same constants.
    /// Drift between the per-tag values and the pre-shifted headers — or
    /// between the Rust runtime tag-extraction code and the canonical
    /// constants — would silently miscompile every cross-tier Value.
    #[test]
    fn nanbox_headers_pinned() {
        use super::nanbox::*;
        // Pre-shifted headers match the canonical computation.
        assert_eq!(NAN_POINTER_HEADER, NAN_BITS | (TAG_POINTER << TAG_SHIFT));
        assert_eq!(NAN_INTEGER_HEADER, NAN_BITS | (TAG_INTEGER << TAG_SHIFT));
        assert_eq!(NAN_BOOLEAN_HEADER, NAN_BITS | (TAG_BOOLEAN << TAG_SHIFT));
        assert_eq!(NAN_UNIT_HEADER, NAN_BITS | (TAG_UNIT << TAG_SHIFT));
        assert_eq!(
            NAN_SMALL_STRING_HEADER,
            NAN_BITS | (TAG_SMALL_STRING << TAG_SHIFT)
        );
        assert_eq!(NAN_TYPE_REF_HEADER, NAN_BITS | (TAG_TYPE_REF << TAG_SHIFT));
        assert_eq!(NAN_FUNC_REF_HEADER, NAN_BITS | (TAG_FUNC_REF << TAG_SHIFT));
        assert_eq!(NAN_NAN_HEADER, NAN_BITS | (TAG_NAN << TAG_SHIFT));

        // Pin the actual byte patterns — these are the values that
        // appear (post-refactor) in codegen `i64_type.const_int(...)`
        // calls and dispatch handlers' `is_*` predicates.
        assert_eq!(NAN_POINTER_HEADER, 0x7FF8_0000_0000_0000);
        assert_eq!(NAN_INTEGER_HEADER, 0x7FF9_0000_0000_0000);
        assert_eq!(NAN_BOOLEAN_HEADER, 0x7FFA_0000_0000_0000);
        assert_eq!(NAN_UNIT_HEADER, 0x7FFB_0000_0000_0000);
        assert_eq!(NAN_SMALL_STRING_HEADER, 0x7FFC_0000_0000_0000);
        assert_eq!(NAN_TYPE_REF_HEADER, 0x7FFD_0000_0000_0000);
        assert_eq!(NAN_FUNC_REF_HEADER, 0x7FFE_0000_0000_0000);
        assert_eq!(NAN_NAN_HEADER, 0x7FFF_0000_0000_0000);

        // make_header() composition matches manual computation.
        assert_eq!(make_header(TAG_INTEGER), NAN_INTEGER_HEADER);
        assert_eq!(make_header(TAG_UNIT), NAN_UNIT_HEADER);

        // Tag values fit in 3 bits and form a contiguous 0..=7 range.
        for &tag in &[
            TAG_POINTER,
            TAG_INTEGER,
            TAG_BOOLEAN,
            TAG_UNIT,
            TAG_SMALL_STRING,
            TAG_TYPE_REF,
            TAG_FUNC_REF,
            TAG_NAN,
        ] {
            assert!(tag <= 7, "tag {} exceeds 3-bit width", tag);
        }
    }

    /// Round-trip: a Value built through the canonical Integer / Unit /
    /// Boolean constructors classifies correctly via the runtime tag-test
    /// predicates. Since the constructors and the predicates both go
    /// through the centralised constants now, drift between any two
    /// is impossible — but pinning the round-trip explicitly catches
    /// any future refactor that renumbered tags by accident.
    #[test]
    fn nanbox_roundtrip_through_runtime_predicates() {
        use super::nanbox::{NAN_BOOLEAN_HEADER, NAN_INTEGER_HEADER, NAN_UNIT_HEADER};
        // Integer round-trip
        let i = Value::from_i64(42);
        assert!(i.is_int());
        assert_eq!(i.0 & 0x7FFF_0000_0000_0000, NAN_INTEGER_HEADER);
        // Unit round-trip
        let u = Value::unit();
        assert!(u.is_unit());
        assert_eq!(u.0, NAN_UNIT_HEADER);
        // Bool round-trip
        let b = Value::from_bool(true);
        assert!(b.is_bool());
        assert_eq!(b.0 & 0x7FFF_0000_0000_0000, NAN_BOOLEAN_HEADER);
    }

    /// CBGR bit-packing matches the layout-module declarations.
    ///
    /// The runtime `ThinRef::epoch()` / `ThinRef::capabilities()` accessors
    /// shift by `EPOCH_BITS` / `CAPS_BITS` and mask by `CAPS_MASK_U32`.
    /// Codegen IR emits the same shifts/masks. Pinning the runtime
    /// behaviour against the named constants closes the loop.
    #[test]
    fn cbgr_runtime_bit_pack_matches_canonical() {
        use verum_common::layout::{CAPS_BITS, CAPS_MASK_U32, EPOCH_BITS};
        let r = ThinRef::new(std::ptr::null_mut(), 0, 0xABCD, Capabilities(0xBEEF));
        assert_eq!(r.epoch(), 0xABCD, "epoch round-trip through pack/unpack");
        assert_eq!(
            r.capabilities().0, 0xBEEF,
            "caps round-trip through pack/unpack",
        );
        // Pinned widths
        assert_eq!(EPOCH_BITS, 16);
        assert_eq!(CAPS_BITS, 16);
        // Mask covers exactly the lower half.
        assert_eq!(r.epoch_caps & CAPS_MASK_U32, 0xBEEF);
        assert_eq!(r.epoch_caps >> CAPS_BITS, 0xABCD);
    }

    #[test]
    fn test_float_values() {
        let v = Value::from_f64(3.14);
        assert!(v.is_float());
        assert!(!v.is_int());
        assert_eq!(v.as_f64(), 3.14);

        let v = Value::from_f64(-0.0);
        assert!(v.is_float());
        assert_eq!(v.as_f64(), -0.0);

        let v = Value::from_f64(f64::INFINITY);
        assert!(v.is_float());
        assert!(v.as_f64().is_infinite());
    }

    #[test]
    fn test_nan_values() {
        let nan = f64::NAN;
        let v = Value::from_f64(nan);
        assert!(v.as_f64().is_nan());
    }

    #[test]
    fn test_int_values() {
        let v = Value::from_i64(42);
        assert!(v.is_int());
        assert!(!v.is_float());
        assert_eq!(v.as_i64(), 42);

        let v = Value::from_i64(-100);
        assert!(v.is_int());
        assert_eq!(v.as_i64(), -100);

        let v = Value::from_i64(0);
        assert!(v.is_int());
        assert_eq!(v.as_i64(), 0);

        // Test near boundary
        let v = Value::from_i64(MAX_SMALL_INT);
        assert_eq!(v.as_i64(), MAX_SMALL_INT);

        let v = Value::from_i64(MIN_SMALL_INT);
        assert_eq!(v.as_i64(), MIN_SMALL_INT);
    }

    #[test]
    fn test_bool_values() {
        let v = Value::from_bool(true);
        assert!(v.is_bool());
        assert!(v.as_bool());

        let v = Value::from_bool(false);
        assert!(v.is_bool());
        assert!(!v.as_bool());
    }

    #[test]
    fn test_unit_value() {
        let v = Value::unit();
        assert!(
            v.is_unit(),
            "Expected unit, is_float={}, tag={:?}",
            v.is_float(),
            v.tag()
        );
        assert!(!v.is_float());
        assert!(!v.is_int());
        assert!(!v.is_bool());
        assert!(!v.is_ptr());
        assert_eq!(v.tag(), Some(TAG_UNIT as u8));
    }

    #[test]
    fn test_small_string() {
        let v = Value::from_small_string("hello").unwrap();
        assert!(v.is_small_string());
        assert_eq!(v.as_small_string().as_str(), "hello");

        let v = Value::from_small_string("").unwrap();
        assert!(v.as_small_string().is_empty());

        let v = Value::from_small_string("123456").unwrap();
        assert_eq!(v.as_small_string().as_str(), "123456");

        // Too long (> 6 bytes)
        assert!(Value::from_small_string("1234567").is_none());
    }

    #[test]
    fn test_type_ref() {
        let v = Value::from_type(TypeId::INT);
        assert!(v.is_type_ref());
        assert_eq!(v.as_type_id(), TypeId::INT);
    }

    #[test]
    fn test_func_ref() {
        let v = Value::from_function(FunctionId(42));
        assert!(v.is_func_ref());
        assert_eq!(v.as_func_id(), FunctionId(42));
    }

    #[test]
    fn test_pointer() {
        let data: i32 = 42;
        let ptr = &data as *const i32 as *mut i32;
        let v = Value::from_ptr(ptr);
        assert!(v.is_ptr());
        assert_eq!(v.as_ptr::<i32>(), ptr);
    }

    #[test]
    fn test_equality() {
        assert_eq!(Value::from_i64(42), Value::from_i64(42));
        assert_ne!(Value::from_i64(42), Value::from_i64(43));
        assert_eq!(Value::from_f64(3.14), Value::from_f64(3.14));
        assert_eq!(Value::unit(), Value::unit());
    }

    #[test]
    fn test_display() {
        assert_eq!(format!("{}", Value::from_i64(42)), "42");
        assert_eq!(format!("{}", Value::from_bool(true)), "true");
        assert_eq!(format!("{}", Value::unit()), "()");
    }

    // ========================================================================
    // Exhaustive Edge Case Tests
    // ========================================================================

    #[test]
    fn test_int_boundary_values() {
        // Test exact boundaries
        let max = Value::from_i64(MAX_SMALL_INT);
        assert!(max.is_int());
        assert_eq!(max.as_i64(), MAX_SMALL_INT);

        let min = Value::from_i64(MIN_SMALL_INT);
        assert!(min.is_int());
        assert_eq!(min.as_i64(), MIN_SMALL_INT);

        // Test values near boundaries
        let near_max = Value::from_i64(MAX_SMALL_INT - 1);
        assert_eq!(near_max.as_i64(), MAX_SMALL_INT - 1);

        let near_min = Value::from_i64(MIN_SMALL_INT + 1);
        assert_eq!(near_min.as_i64(), MIN_SMALL_INT + 1);

        // Test powers of 2
        for i in 0..46 {
            let pow = 1i64 << i;
            let v = Value::from_i64(pow);
            assert_eq!(v.as_i64(), pow, "Failed for 2^{}", i);

            let neg = Value::from_i64(-pow);
            assert_eq!(neg.as_i64(), -pow, "Failed for -2^{}", i);
        }
    }

    #[test]
    fn test_special_float_values() {
        // Positive and negative infinity
        let pos_inf = Value::from_f64(f64::INFINITY);
        assert!(pos_inf.is_float());
        assert!(pos_inf.as_f64().is_infinite());
        assert!(pos_inf.as_f64().is_sign_positive());

        let neg_inf = Value::from_f64(f64::NEG_INFINITY);
        assert!(neg_inf.is_float());
        assert!(neg_inf.as_f64().is_infinite());
        assert!(neg_inf.as_f64().is_sign_negative());

        // Positive and negative zero
        let pos_zero = Value::from_f64(0.0);
        let neg_zero = Value::from_f64(-0.0);
        assert!(pos_zero.is_float());
        assert!(neg_zero.is_float());
        assert_eq!(pos_zero.as_f64(), 0.0);
        assert_eq!(neg_zero.as_f64(), -0.0);

        // Subnormal numbers
        let subnormal = Value::from_f64(f64::MIN_POSITIVE / 2.0);
        assert!(subnormal.is_float());

        // Epsilon
        let eps = Value::from_f64(f64::EPSILON);
        assert!(eps.is_float());
        assert_eq!(eps.as_f64(), f64::EPSILON);

        // Min/max positive
        let max = Value::from_f64(f64::MAX);
        assert!(max.is_float());
        assert_eq!(max.as_f64(), f64::MAX);

        let min_pos = Value::from_f64(f64::MIN_POSITIVE);
        assert!(min_pos.is_float());
        assert_eq!(min_pos.as_f64(), f64::MIN_POSITIVE);
    }

    #[test]
    fn test_nan_boxing_invariants() {
        // Verify NaN-boxing constants are correct
        assert_eq!(NAN_BITS, 0x7FF8_0000_0000_0000);
        assert_eq!(TAG_MASK, 0x0007_0000_0000_0000);
        assert_eq!(TAG_SHIFT, 48);
        assert_eq!(PAYLOAD_MASK, 0x0000_FFFF_FFFF_FFFF);

        // Verify tag constants are distinct and fit in 3 bits
        let tags = [
            TAG_POINTER,
            TAG_INTEGER,
            TAG_BOOLEAN,
            TAG_UNIT,
            TAG_SMALL_STRING,
            TAG_TYPE_REF,
            TAG_FUNC_REF,
            TAG_NAN,
        ];
        for &tag in &tags {
            assert!(tag < 8, "Tag {} exceeds 3-bit limit", tag);
        }

        // Verify tags are unique
        for i in 0..tags.len() {
            for j in (i + 1)..tags.len() {
                assert_ne!(tags[i], tags[j], "Duplicate tags at {} and {}", i, j);
            }
        }
    }

    #[test]
    fn test_tag_extraction_consistency() {
        // Each value type should have its expected tag
        let unit = Value::unit();
        assert_eq!(unit.tag(), Some(TAG_UNIT as u8));

        let int = Value::from_i64(42);
        assert_eq!(int.tag(), Some(TAG_INTEGER as u8));

        let boolean = Value::from_bool(true);
        assert_eq!(boolean.tag(), Some(TAG_BOOLEAN as u8));

        let string = Value::from_small_string("hi").unwrap();
        assert_eq!(string.tag(), Some(TAG_SMALL_STRING as u8));

        let type_ref = Value::from_type(TypeId::INT);
        assert_eq!(type_ref.tag(), Some(TAG_TYPE_REF as u8));

        let func_ref = Value::from_function(FunctionId(1));
        assert_eq!(func_ref.tag(), Some(TAG_FUNC_REF as u8));
    }

    #[test]
    fn test_bits_roundtrip() {
        let values = [
            Value::unit(),
            Value::from_i64(42),
            Value::from_i64(-100),
            Value::from_i64(MAX_SMALL_INT),
            Value::from_i64(MIN_SMALL_INT),
            Value::from_bool(true),
            Value::from_bool(false),
            Value::from_f64(3.14),
            Value::from_f64(-2.71),
            Value::from_f64(f64::INFINITY),
            Value::from_type(TypeId::FLOAT),
            Value::from_function(FunctionId(123)),
        ];

        for v in values {
            let bits = v.to_bits();
            let restored = Value::from_bits(bits);
            assert_eq!(v, restored, "Bits roundtrip failed");
        }
    }

    #[test]
    fn test_try_methods() {
        let int = Value::from_i64(42);
        assert_eq!(int.try_as_i64(), Some(42));
        assert_eq!(int.try_as_f64(), None);
        assert_eq!(int.try_as_bool(), None);

        let float = Value::from_f64(3.14);
        assert_eq!(float.try_as_i64(), None);
        assert!(float.try_as_f64().is_some());
        assert_eq!(float.try_as_bool(), None);

        let boolean = Value::from_bool(true);
        assert_eq!(boolean.try_as_i64(), None);
        assert_eq!(boolean.try_as_f64(), None);
        assert_eq!(boolean.try_as_bool(), Some(true));
    }

    #[test]
    fn test_default_is_unit() {
        let default = Value::default();
        assert!(default.is_unit());
        assert_eq!(default, Value::unit());
    }

    #[test]
    fn test_hash_consistency() {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};

        fn hash_value(v: &Value) -> u64 {
            let mut hasher = DefaultHasher::new();
            v.hash(&mut hasher);
            hasher.finish()
        }

        // Equal values should have equal hashes
        let v1 = Value::from_i64(42);
        let v2 = Value::from_i64(42);
        assert_eq!(hash_value(&v1), hash_value(&v2));

        // Different values may have different hashes
        let v3 = Value::from_i64(43);
        assert_ne!(hash_value(&v1), hash_value(&v3));
    }

    #[test]
    fn test_small_string_utf8() {
        // Valid UTF-8 strings
        let valid = ["", "a", "ab", "abc", "abcd", "abcde", "abcdef"];
        for s in valid {
            let v = Value::from_small_string(s);
            assert!(v.is_some(), "Failed for {:?}", s);
            assert_eq!(v.unwrap().as_small_string().as_str(), s);
        }

        // String too long (7+ bytes)
        assert!(Value::from_small_string("abcdefg").is_none());
        assert!(Value::from_small_string("12345678").is_none());
    }

    #[test]
    fn test_small_string_lengths() {
        for len in 0..=6 {
            let s: String = (0..len).map(|i| (b'a' + (i as u8 % 26)) as char).collect();
            let v = Value::from_small_string(&s).unwrap();
            let extracted = v.as_small_string();
            assert_eq!(extracted.len(), len);
            assert_eq!(extracted.as_str(), s);
        }
    }

    #[test]
    fn test_type_predicates_mutual_exclusion() {
        let values = [
            (Value::unit(), "unit"),
            (Value::from_i64(0), "int"),
            (Value::from_bool(false), "bool"),
            (Value::from_f64(0.0), "float"),
            (Value::from_type(TypeId::UNIT), "type"),
            (Value::from_function(FunctionId(0)), "func"),
        ];

        for (v, name) in values {
            let is_unit = v.is_unit();
            let is_int = v.is_int();
            let is_bool = v.is_bool();
            let is_float = v.is_float();
            let is_type = v.is_type_ref();
            let is_func = v.is_func_ref();

            // Count how many predicates are true
            let count = [is_unit, is_int, is_bool, is_float, is_type, is_func]
                .iter()
                .filter(|&&b| b)
                .count();

            assert_eq!(
                count,
                1,
                "Value {:?} ({}) should match exactly one predicate, got {:?}",
                v,
                name,
                (is_unit, is_int, is_bool, is_float, is_type, is_func)
            );
        }
    }

    #[test]
    fn test_debug_format() {
        assert!(format!("{:?}", Value::unit()).contains("Unit"));
        assert!(format!("{:?}", Value::from_i64(42)).contains("Int"));
        assert!(format!("{:?}", Value::from_bool(true)).contains("Bool"));
        assert!(format!("{:?}", Value::from_f64(3.14)).contains("Float"));
    }

    #[test]
    fn test_negative_integer_sign_extension() {
        // Verify negative integers are properly sign-extended
        let values = [-1i64, -2, -128, -256, -1000, -1_000_000];
        for val in values {
            let v = Value::from_i64(val);
            assert_eq!(v.as_i64(), val, "Sign extension failed for {}", val);
        }
    }

    #[test]
    fn test_payload_mask_coverage() {
        // Verify payload mask is exactly 48 bits
        assert_eq!(PAYLOAD_MASK, (1u64 << 48) - 1);
        assert_eq!(PAYLOAD_MASK.count_ones(), 48);
    }

    // ========================================================================
    // Generator Value Tests
    // ========================================================================
    //

    // Generator values: NaN-boxed with TAG_POINTER + GENERATOR_MARKER, 45-bit ID in bits 0-44.

    #[test]
    fn test_generator_value_creation() {
        let v = Value::from_generator(42);
        assert!(v.is_generator());
        assert!(!v.is_float());
        assert!(!v.is_int());
        assert!(!v.is_nil());
        assert_eq!(v.as_generator_id(), 42);
    }

    #[test]
    fn test_generator_value_zero_id() {
        let v = Value::from_generator(0);
        assert!(v.is_generator());
        assert_eq!(v.as_generator_id(), 0);
    }

    #[test]
    fn test_generator_value_large_id() {
        // Test near boundary (45-bit max)
        let max_id = GENERATOR_ID_MASK;
        let v = Value::from_generator(max_id);
        assert!(v.is_generator());
        assert_eq!(v.as_generator_id(), max_id);
    }

    #[test]
    fn test_generator_not_pointer() {
        // Generator uses TAG_POINTER but should not be treated as regular pointer
        let v = Value::from_generator(100);
        assert!(v.is_generator());
        assert!(v.is_ptr()); // Still reports as pointer for tag
        assert!(!v.is_regular_ptr()); // But not a regular pointer
        assert!(!v.is_nil());
    }

    #[test]
    fn test_generator_vs_regular_pointer() {
        let data: i32 = 42;
        let ptr = &data as *const i32 as *mut i32;
        let ptr_val = Value::from_ptr(ptr);
        let gen_val = Value::from_generator(100);

        // Both use TAG_POINTER
        assert!(ptr_val.is_ptr());
        assert!(gen_val.is_ptr());

        // Only generator should be detected as generator
        assert!(!ptr_val.is_generator());
        assert!(gen_val.is_generator());

        // Only regular pointer should be detected as regular
        assert!(ptr_val.is_regular_ptr());
        assert!(!gen_val.is_regular_ptr());
    }

    #[test]
    fn test_generator_try_extractor() {
        let gen_val = Value::from_generator(777);
        let int_val = Value::from_i64(777);

        assert_eq!(gen_val.try_as_generator_id(), Some(777));
        assert_eq!(int_val.try_as_generator_id(), None);
    }

    #[test]
    fn test_generator_debug_format() {
        let v = Value::from_generator(123);
        let debug = format!("{:?}", v);
        assert!(debug.contains("Generator"));
        assert!(debug.contains("123"));
    }

    #[test]
    fn test_generator_display_format() {
        let v = Value::from_generator(456);
        let display = format!("{}", v);
        assert!(display.contains("generator"));
        assert!(display.contains("456"));
    }

    #[test]
    fn test_generator_equality() {
        assert_eq!(Value::from_generator(1), Value::from_generator(1));
        assert_ne!(Value::from_generator(1), Value::from_generator(2));
        assert_ne!(Value::from_generator(1), Value::from_i64(1));
    }

    #[test]
    fn test_generator_roundtrip() {
        for id in [0, 1, 100, 1000, 1_000_000, GENERATOR_ID_MASK] {
            let v = Value::from_generator(id);
            let bits = v.to_bits();
            let restored = Value::from_bits(bits);
            assert!(restored.is_generator());
            assert_eq!(restored.as_generator_id(), id);
        }
    }

    #[test]
    fn test_generator_marker_constant() {
        // Verify GENERATOR_MARKER is exactly bit 47
        assert_eq!(GENERATOR_MARKER, 1u64 << 47);
        assert_eq!(GENERATOR_MARKER.count_ones(), 1);
        assert_eq!(GENERATOR_MARKER.trailing_zeros(), 47);
    }

    #[test]
    fn test_generator_id_mask_constant() {
        // Verify GENERATOR_ID_MASK is exactly 45 bits (bits 45-47 are reserved for markers)
        assert_eq!(GENERATOR_ID_MASK, (1u64 << 45) - 1);
        assert_eq!(GENERATOR_ID_MASK.count_ones(), 45);
    }

    // ========================================================================
    // CBGR register-reference tag encoding (T0367 / CBGR-REGREF-TAG-1)
    // ========================================================================

    /// The soundness property: NO user `Int` — of ANY value, sign, or magnitude
    /// — is ever misclassified as a CBGR register-reference. Pre-T0367 the
    /// int-space encoding false-positived `-(k·2^32 + m)` shapes; the tagged
    /// encoding lives under `TAG_UNIT`, disjoint from `TAG_INTEGER`, so the
    /// class is closed.
    #[test]
    fn cbgr_regref_never_collides_with_int() {
        // The exact T0367 seed-0xc9b value that hit the ICE.
        assert!(!Value::from_i64(-131008744790).is_cbgr_regref());

        // Sweep the whole collision family -(k·2^32 + m) that the legacy
        // encoding decoded to a small abs-index, plus assorted user ints.
        for k in 0..64i64 {
            for m in [0i64, 1, 2, 1647571, 12242261, (1 << 24) - 1, 1 << 23] {
                let bad = -(k * (1i64 << 32) + m) - 1;
                let v = Value::from_i64(bad);
                assert!(
                    !v.is_cbgr_regref(),
                    "user Int {} (k={}, m={}) misclassified as a register-ref",
                    bad,
                    k,
                    m
                );
                assert!(v.is_int(), "collision-form value {} should stay an Int", bad);
            }
        }
        // A broad ordinary sweep, both signs, including inline boundaries.
        for &i in &[
            0i64,
            1,
            -1,
            i64::MIN,
            i64::MAX,
            MIN_SMALL_INT,
            MAX_SMALL_INT,
            -4296614867,
            4296614867,
        ] {
            assert!(
                !Value::from_i64(i).is_cbgr_regref(),
                "user Int {} misclassified as a register-ref",
                i
            );
        }
    }

    /// A real register-ref round-trips: encode → classified true → decode back
    /// to the same `(abs, generation, mutable)` triple.
    #[test]
    fn cbgr_regref_roundtrip() {
        let cases = [
            (0u32, 1u32, false),
            (5, 1, false),
            (5, 1, true),
            (1023, 0x7FFE, false), // GEN_NO_CHECK sentinel fits in 22 bits
            ((1 << 24) - 1, (1 << 22) - 1, true),
            (12242261, 42, false), // the T0367 abs, now a *legitimate* ref
        ];
        for (abs, generation, mutable) in cases {
            let v = Value::cbgr_regref(abs, generation, mutable);
            assert!(
                v.is_cbgr_regref(),
                "abs={} gen={} not a regref",
                abs,
                generation
            );
            assert_eq!(v.cbgr_regref_abs(), abs, "abs round-trip");
            assert_eq!(
                v.cbgr_regref_generation(),
                generation & ((1 << 22) - 1),
                "gen round-trip (mod 2^22)"
            );
            assert_eq!(v.cbgr_regref_is_mut(), mutable, "mutability round-trip");
            // A register-ref classifies as NOTHING else.
            assert!(!v.is_unit(), "regref must not be Unit");
            assert!(!v.is_int(), "regref must not be Int");
            assert!(!v.is_inline_int());
            assert!(!v.is_boxed_int());
            assert!(!v.is_float());
            assert!(!v.is_bool());
            assert!(!v.is_ptr());
            assert!(!v.is_nil());
            assert!(!v.is_thin_ref());
            assert!(!v.is_fat_ref());
            assert!(!v.is_generator());
        }
    }

    #[test]
    fn vacant_hash_key_is_disjoint_from_unit_register_refs_and_float_nans() {
        let vacant = Value::VACANT_HASH_KEY;
        assert!(vacant.is_vacant_hash_key());
        assert!(!vacant.is_unit());
        assert!(!vacant.is_cbgr_regref());
        assert!(!Value::unit().is_vacant_hash_key());
        assert!(!Value::cbgr_regref(1, 0, false).is_vacant_hash_key());
        assert!(!Value::from_f64(f64::from_bits(vacant.to_bits())).is_vacant_hash_key());
    }

    /// Tightening `is_unit` keeps `Value::unit()` classified while excluding
    /// every register-ref (which reuses `TAG_UNIT` with a nonzero payload).
    #[test]
    fn cbgr_regref_disjoint_from_unit() {
        let u = Value::unit();
        assert!(u.is_unit());
        assert!(!u.is_cbgr_regref());
        assert_eq!(u.0 & PAYLOAD_MASK, 0);

        // Even the all-zero-field register-ref (abs=0, gen=0, immutable) has the
        // marker bit set, so it is never confused with Unit.
        let r = Value::cbgr_regref(0, 0, false);
        assert!(!r.is_unit());
        assert!(r.is_cbgr_regref());
        assert_ne!(r.0 & PAYLOAD_MASK, 0);

        // Both share the TAG_UNIT header nibble but differ in the payload.
        assert_eq!(u.tag(), Some(TAG_UNIT as u8));
        assert_eq!(r.tag(), Some(TAG_UNIT as u8));
    }

    /// The register-ref bit-field layout is exactly the 47-bit payload split
    /// documented above: abs(24) + gen(22) + mut(1), marker at bit 47.
    #[test]
    fn cbgr_regref_field_layout_pinned() {
        assert_eq!(CBGR_REGREF_MARKER, 1u64 << 47);
        assert_eq!(CBGR_REGREF_MUT_BIT, 1u64 << 46);
        assert_eq!(CBGR_REGREF_ABS_BITS + CBGR_REGREF_GEN_BITS, 46);
        assert_eq!(CBGR_REGREF_GEN_SHIFT, 24);
        // Fields tile bits 0..=45; mut is 46; marker is 47 — the full payload.
        let abs_field = CBGR_REGREF_ABS_MASK;
        let gen_field = CBGR_REGREF_GEN_MASK << CBGR_REGREF_GEN_SHIFT;
        assert_eq!(abs_field & gen_field, 0, "abs/gen fields must not overlap");
        assert_eq!(
            abs_field | gen_field | CBGR_REGREF_MUT_BIT | CBGR_REGREF_MARKER,
            PAYLOAD_MASK,
            "abs|gen|mut|marker must tile the whole 48-bit payload",
        );
    }

    // ========================================================================
    // Boxed 128-bit integers (T0272)
    // ========================================================================

    #[test]
    fn test_boxed_i128_round_trips_extremes() {
        // The values that motivate a real 128-bit representation: they cannot
        // survive an i64 collapse.
        for raw in [
            0u128,
            1u128,
            u128::MAX,                 // UInt128::MAX — unrepresentable if stored as i128
            (i128::MAX as u128),       // Int128::MAX
            (i128::MIN as u128),       // Int128::MIN
            0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128,
            (u64::MAX as u128) + 1,    // just past the 64-bit boundary
        ] {
            let v = Value::from_i128_raw(raw);
            assert!(v.is_boxed_i128(), "raw {raw:#x} must be a boxed i128");
            assert!(v.is_int(), "boxed i128 must count as an integer");
            assert!(!v.is_boxed_int(), "boxed i128 must NOT read as a boxed i64");
            assert_eq!(v.as_i128_raw(), raw, "raw {raw:#x} must round-trip");
            // The i64 window is a deliberate low-64-bit narrowing.
            assert_eq!(v.as_i64() as u64, raw as u64, "i64 window is the low 64 bits");
        }
    }

    #[test]
    fn test_boxed_i128_disjoint_from_boxed_i64_and_fatref() {
        // A boxed i64 must never satisfy is_boxed_i128, and vice versa — the
        // bit-44 width split is what keeps the two boxed-int families disjoint.
        let big_i64 = Value::from_i64(i64::MAX); // forces the boxed-i64 path
        assert!(big_i64.is_boxed_int() || big_i64.is_inline_int());
        assert!(!big_i64.is_boxed_i128(), "a boxed/inline i64 is not a boxed i128");

        let i128v = Value::from_u128(u128::MAX);
        assert!(i128v.is_boxed_i128());
        assert!(!i128v.is_boxed_int(), "the i128 is excluded from the i64 family");
    }

    #[test]
    fn test_from_i128_and_from_u128_sign_agnostic_storage() {
        // -1 as i128 and u128::MAX share the same raw bit pattern; storage is
        // raw, so both produce the same Value bits and the caller's type decides
        // the reading.
        assert_eq!(
            Value::from_i128(-1).as_i128_raw(),
            Value::from_u128(u128::MAX).as_i128_raw()
        );
    }

    #[test]
    fn test_boxed_i128_is_never_a_ptr_regression_t0272() {
        // SIGSEGV root cause: `is_ptr()` excluded only the boxed-i64 half of the
        // boxed-int family, so a boxed-i128 (TAG_POINTER + width bit) reported as
        // a pointer, and every `is_ptr()`-guarded deref read its small table
        // index as a raw address. A boxed-i128 must NEVER be a pointer.
        for raw in [0u128, 1u128, u128::MAX, (i128::MAX as u128), (i128::MIN as u128)] {
            let v = Value::from_i128_raw(raw);
            assert!(v.is_boxed_i128());
            assert!(!v.is_ptr(), "boxed i128 raw {raw:#x} must not read as a pointer");
        }
    }

    #[test]
    fn test_boxed_i128_signedness_flag_round_trips_t0272() {
        // The sign flag drives value-only display (UInt128 high-bit vs Int128).
        let signed = Value::from_i128(-1);
        assert!(signed.is_boxed_i128());
        assert!(signed.boxed_i128_is_signed(), "from_i128 marks signed");

        let unsigned = Value::from_u128(u128::MAX);
        assert!(unsigned.is_boxed_i128());
        assert!(!unsigned.boxed_i128_is_signed(), "from_u128 marks unsigned");

        // Same raw bits, opposite signedness — the flag is the only difference.
        assert_eq!(signed.as_i128_raw(), unsigned.as_i128_raw());

        // The raw-bits entry point defaults to signed.
        assert!(Value::from_i128_raw(7).boxed_i128_is_signed());
    }
}
