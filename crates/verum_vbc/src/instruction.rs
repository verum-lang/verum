//! VBC instruction set definitions.
//!
//! VBC uses a register-based instruction set with variable-length encoding.
//! Each function has a fixed number of registers allocated at compile time.
//!
//! # Opcode Categories (v2)
//!
//! | Range | Category | Description |
//! |-------|----------|-------------|
//! | 0x00-0x0F | Data Movement | MOV, LOAD_*, CVT_* |
//! | 0x10-0x1F | Integer Arithmetic | ADD_I, SUB_I, CVT_TO_I |
//! | 0x20-0x2F | Float Arithmetic | ADD_F, SUB_F, CVT_TO_F |
//! | 0x30-0x3F | Bitwise + Generic Arith | BAND, BOR, ADD_G |
//! | 0x40-0x4F | Comparison | EQ_I, LT_F, CMP_G |
//! | 0x50-0x5F | Control Flow | JMP, RET, CALL, CALL_R |
//! | 0x60-0x6F | Memory + Collections | NEW, GET_F, NEW_LIST, CLONE |
//! | 0x70-0x7F | CBGR | REF, DEREF, CHK, CBGR_EXTENDED |
//! | 0x80-0x8F | Generic + Variant | CALL_G, MAKE_VARIANT, NEW_CLOSURE |
//! | 0x90-0x9F | Pattern + Logic | IS_VAR, AND, OR, XOR, NOT |
//! | 0xA0-0xAF | Async + Nursery | SPAWN, AWAIT, NURSERY_* |
//! | 0xB0-0xBF | Context + Meta | CTX_GET, META_*, FFI_EXT, ARITH_EXT |
//! | 0xC0-0xCF | Iterator + Generator + String | ITER_*, GEN_*, TO_STRING, CONCAT |
//! | 0xD0-0xDF | Exception + Debug | THROW, TRY_*, SPEC, ASSERT |
//! | 0xE0-0xEF | System (V-LLSI) + Autodiff | SYSCALL, MMAP, GRAD_* |
//! | 0xF0-0xFF | Tensor + GPU | TENSOR_*, GPU_*, ML_EXTENDED |

use serde::{Deserialize, Serialize};

use crate::types::TypeRef;

/// Indices in a concrete type's protocol table for a VBC `CallV` operand.
pub fn virtual_dispatch_indices(slot: u32) -> (usize, usize) {
    ((slot >> 16) as usize, (slot & 0xffff) as usize)
}

/// Wire capability bitmask for `Instruction::Attenuate`: read-only access
/// (`caps::READ`, strips write/exclusive permission monotonically).
pub const ATTENUATE_READ_ONLY: u32 = verum_common::cbgr::caps::READ;

/// Wire capability bitmask for `Instruction::Attenuate`: read-write access
/// (`caps::READ | caps::WRITE`, preserves existing write permission without
/// ever widening a read-only carrier).
pub const ATTENUATE_READ_WRITE: u32 =
    verum_common::cbgr::caps::READ | verum_common::cbgr::caps::WRITE;

/// Validate an encoded `Instruction::Attenuate` capability bitmask.
///
/// Returns `Ok(false)` for `ATTENUATE_READ_ONLY` (`0x01`) and `Ok(true)` for
/// `ATTENUATE_READ_WRITE` (`0x03`). Rejects zero, bare `WRITE`, unknown high
/// bits, and legacy string-table indices explicitly.
pub fn validate_attenuate_mask(mask: u32) -> Result<bool, verum_common::Text> {
    match mask {
        ATTENUATE_READ_ONLY => Ok(false),
        ATTENUATE_READ_WRITE => Ok(true),
        _ => Err(verum_common::Text::from(format!(
            "unsupported VBC Attenuate capability mask 0x{mask:x}"
        ))),
    }
}

/// Encode an AST `CapabilitySet` into the authoritative wire bitmask for
/// `Instruction::Attenuate`, matching the Verum capability lattice.
///
/// Capabilities without runtime carrier transport bits (bare `WriteOnly`,
/// domain-specific capabilities, or custom capabilities) are rejected
/// explicitly rather than silently coerced or dropped.
pub fn encode_attenuate_capabilities(
    caps: &verum_ast::CapabilitySet,
) -> Result<u32, verum_common::Text> {
    use verum_ast::expr::Capability;

    if caps.capabilities.is_empty() {
        return Err(verum_common::Text::from(
            "VBC Attenuate requires at least one capability",
        ));
    }

    let mut mask: u32 = 0;
    for cap in &caps.capabilities {
        match cap {
            Capability::ReadOnly => mask |= verum_common::cbgr::caps::READ,
            Capability::WriteOnly => mask |= verum_common::cbgr::caps::WRITE,
            Capability::ReadWrite | Capability::Admin => {
                mask |= verum_common::cbgr::caps::READ | verum_common::cbgr::caps::WRITE;
            }
            Capability::Transaction
            | Capability::Network
            | Capability::FileSystem
            | Capability::Query
            | Capability::Execute
            | Capability::Logging
            | Capability::Metrics
            | Capability::Config
            | Capability::Cache
            | Capability::Auth
            | Capability::Custom(_) => {
                return Err(verum_common::Text::from(format!(
                    "unsupported capability '{}' for runtime VBC Attenuate transport",
                    cap.as_str()
                )));
            }
        }
    }

    if mask == verum_common::cbgr::caps::WRITE {
        return Err(verum_common::Text::from(
            "unsupported capability 'WriteOnly' for runtime VBC Attenuate transport",
        ));
    }

    let _ = validate_attenuate_mask(mask)?;
    Ok(mask)
}

/// Register reference.
///
/// Registers are encoded as:
/// - r0-r127: Single byte (0x00-0x7F)
/// - r128-r16383: Two bytes (0x80 | high7, low8)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct Reg(pub u16);

impl Reg {
    /// Maximum register index.
    pub const MAX: u16 = 16383;

    /// Creates a new register reference.
    pub fn new(index: u16) -> Self {
        debug_assert!(index <= Self::MAX, "Register index out of bounds");
        Reg(index)
    }

    /// Returns true if this register can be encoded in a single byte.
    pub fn is_short(&self) -> bool {
        self.0 < 128
    }
}

/// Register range for function calls.
///
/// Encodes a contiguous range of registers: `start..start+count`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct RegRange {
    /// First register in range.
    pub start: Reg,
    /// Number of registers.
    pub count: u8,
}

impl RegRange {
    /// Creates a new register range.
    pub fn new(start: Reg, count: u8) -> Self {
        Self { start, count }
    }

    /// CallR encodes only a count. Its arguments immediately follow the
    /// function register, which must itself be live even for a nullary call.
    pub(crate) fn for_call_r(func: Reg, argc: u8, frame_size: u16) -> Result<Self, Reg> {
        if func.0 >= frame_size {
            return Err(func);
        }
        if argc == 0 {
            return Ok(Self::new(Reg(0), 0));
        }
        // An overflowing end saturates to an index outside any u16-sized frame.
        let last = func.0.saturating_add(u16::from(argc));
        if last >= frame_size {
            return Err(Reg(last));
        }
        Ok(Self::new(Reg(func.0 + 1), argc))
    }

    /// Returns an iterator over the registers in this range.
    pub fn iter(&self) -> impl Iterator<Item = Reg> {
        let start = self.start.0;
        let count = self.count as u16;
        (0..count).map(move |i| Reg(start + i))
    }
}

// Define the wire discriminants and checked decoder together. A retired
// byte must never become a different opcode or an invalid enum value.
macro_rules! define_opcodes {
    ($(#[$attr:meta])* pub enum $name:ident {
        $($(#[$doc:meta])* $variant:ident = $byte:literal,)*
    }) => {
        $(#[$attr])*
        pub enum $name {
            $($(#[$doc])* $variant = $byte,)*
        }

        impl $name {
            /// Decode a top-level opcode. Unassigned bytes have no instruction.
            #[inline]
            pub const fn from_byte(byte: u8) -> Option<Self> {
                match byte {
                    $($byte => Some(Self::$variant),)*
                    _ => None,
                }
            }
        }
    };
}

define_opcodes! {
/// VBC opcode enumeration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum Opcode {
    // ========================================================================
    // Data Movement (0x00-0x0F)
    // ========================================================================
    /// Move register: `dst = src`
    Mov = 0x00,
    /// Load constant: `dst = const_pool[id]`
    LoadK = 0x01,
    /// Load immediate integer: `dst = imm`
    LoadI = 0x02,
    /// Load immediate float: `dst = imm`
    LoadF = 0x03,
    /// Load true: `dst = true`
    LoadTrue = 0x04,
    /// Load false: `dst = false`
    LoadFalse = 0x05,
    /// Load unit: `dst = ()`
    LoadUnit = 0x06,
    /// Load type reference: `dst = TypeRef`
    LoadT = 0x07,
    /// Load small immediate (-64..63): `dst = simm`
    LoadSmallI = 0x08,
    /// Load nil/null: `dst = nil`
    LoadNil = 0x09,
    /// No operation (useful for padding/debugging).
    Nop = 0x0A,
    /// Convert Int to Float: `dst = src as Float`
    CvtIF = 0x0B,
    /// Convert Float to Int: `dst = src as Int` with mode (0=trunc, 1=floor, 2=ceil, 3=round)
    CvtFI = 0x0C,
    /// Convert Int to Char: `dst = src as Char`
    CvtIC = 0x0D,
    /// Convert Char to Int: `dst = src as Int`
    CvtCI = 0x0E,
    /// Convert Bool to Int: `dst = src as Int` (false → 0, true → 1)
    CvtBI = 0x0F,

    // ========================================================================
    // Integer Arithmetic (0x10-0x1F)
    // ========================================================================
    /// Integer add: `dst = a + b`
    AddI = 0x10,
    /// Integer subtract: `dst = a - b`
    SubI = 0x11,
    /// Integer multiply: `dst = a * b`
    MulI = 0x12,
    /// Integer divide: `dst = a / b` (traps on zero)
    DivI = 0x13,
    /// Integer modulo: `dst = a % b` (traps on zero)
    ModI = 0x14,
    /// Integer negate: `dst = -src`
    NegI = 0x15,
    /// Absolute value (int): `dst = |src|`
    AbsI = 0x16,
    /// Integer power: `dst = a ** b`
    PowI = 0x17,
    /// Increment: `dst = src + 1`
    Inc = 0x18,
    /// Decrement: `dst = src - 1`
    Dec = 0x19,
    /// Dynamic Convert to Int: runtime type dispatch
    /// Handles: Float→Int (truncate), Bool→Int (0/1), Char→Int (codepoint), Int→Int (identity)
    CvtToI = 0x1A,
    /// Unsigned integer division: `dst = (a as u64) wrapping_div (b as u64)`.
    ///
    /// Distinct from `DivI` because signed and unsigned division
    /// disagree once either operand has the high bit set: e.g.
    /// `(u64::MAX) / 10 = 1844674407370955161` but `(i64)(-1) / 10 = 0`.
    /// VBC stores both i64 and u64 in the same NaN-boxed `Value::Int`
    /// payload; the *operation* carries the signedness, not the value.
    /// Codegen selects this opcode when both operand inferred types
    /// are unsigned (`UInt8`/`UInt16`/`UInt32`/`UInt64`/`USize`/
    /// `Byte`) — same precedent as `Shr` → `Ushr`.
    UDivI = 0x1B,
    /// Unsigned integer remainder: `dst = (a as u64) wrapping_rem (b as u64)`.
    /// See `UDivI` for the rationale; `UModI` is its sister opcode for
    /// the modulo operation.
    UModI = 0x1C,
    /// Reserved integer arithmetic.
    IntArith1D = 0x1D,
    /// Reserved integer arithmetic.
    IntArith1E = 0x1E,
    /// General-purpose extension opcode (#167 Part A).
    ///
    /// Encoded as `[0x1F] [sub_op:u8] [operands...]`. The sub-op byte
    /// selects the extended-instruction kind, giving us a clean
    /// 256-entry sub-op space carved out of the previously-reserved
    /// `IntArith1F` slot. Used as the home for new first-class
    /// instructions that don't fit any existing extension namespace
    /// (Math/Tensor/Cbgr/Ffi/etc.) — first occupant is
    /// `MakeVariantTyped` (#146 Phase 3, Extended sub-op `0x01`).
    /// Sub-op `0x00` is reserved as a no-op for forward-compat.
    Extended = 0x1F,

    // ========================================================================
    // Float Arithmetic (0x20-0x2F)
    // ========================================================================
    /// Float add: `dst = a + b`
    AddF = 0x20,
    /// Float subtract: `dst = a - b`
    SubF = 0x21,
    /// Float multiply: `dst = a * b`
    MulF = 0x22,
    /// Float divide: `dst = a / b`
    DivF = 0x23,
    /// Float modulo: `dst = a % b`
    ModF = 0x24,
    /// Float negate: `dst = -src`
    NegF = 0x25,
    /// Absolute value (float): `dst = |src|`
    AbsF = 0x26,
    /// Float power: `dst = a ** b`
    PowF = 0x27,
    /// Dynamic Convert to Float: runtime type dispatch
    /// Handles: Int→Float, Float→Float (identity)
    CvtToF = 0x28,
    /// Math Extended operations prefix for transcendental and special functions.
    ///
    /// This opcode is followed by a sub-opcode byte (MathSubOpcode) that specifies
    /// the specific math operation. All operations use native Rust/LLVM implementations
    /// for zero-cost execution in both interpreter and AOT compilation.
    ///
    /// # Sub-opcode Ranges
    ///
    /// - 0x00-0x0F: Trigonometric (sin, cos, tan, asin, acos, atan, atan2)
    /// - 0x10-0x1F: Hyperbolic (sinh, cosh, tanh, asinh, acosh, atanh)
    /// - 0x20-0x2F: Exponential/Logarithmic (exp, exp2, expm1, log, log2, log10, log1p, pow)
    /// - 0x30-0x3F: Root/Power (sqrt, cbrt, hypot)
    /// - 0x40-0x4F: Rounding (floor, ceil, round, trunc)
    /// - 0x50-0x5F: Special (abs, copysign, fma, fmod, remainder, fdim, minnum, maxnum)
    /// - 0x60-0x6F: Classification (is_nan, is_inf, is_finite)
    ///
    /// # Encoding
    ///
    /// ```text
    /// [0x29] [sub_opcode:u8] [dst:reg] [src:reg] [src2:reg]?
    /// ```
    ///
    /// # Performance
    ///
    /// - Interpreter: ~2ns per operation (native Rust method call)
    /// - AOT: 0ns overhead (maps to LLVM intrinsics)
    MathExtended = 0x29,
    /// SIMD Extended operations prefix for vector operations.
    ///
    /// This opcode is followed by a sub-opcode byte (SimdSubOpcode) that specifies
    /// the SIMD operation. Platform-agnostic operations that lower to:
    /// - x86: AVX2/AVX-512 intrinsics
    /// - ARM: NEON intrinsics
    /// - MLIR: vector dialect
    ///
    /// Format: `[0x2A] [sub_opcode:u8] [operands...]`
    SimdExtended = 0x2A,
    /// Char Extended operations prefix for character operations.
    ///
    /// This opcode is followed by a sub-opcode byte (CharSubOpcode) that specifies
    /// the character operation. ASCII operations are inline, Unicode operations
    /// use runtime lookup.
    ///
    /// Format: `[0x2B] [sub_opcode:u8] [dst:reg] [src:reg]`
    CharExtended = 0x2B,
    /// Reserved float arithmetic.
    FloatArith2C = 0x2C,
    /// Reserved float arithmetic.
    FloatArith2D = 0x2D,
    /// Reserved float arithmetic.
    FloatArith2E = 0x2E,
    /// Reserved float arithmetic.
    FloatArith2F = 0x2F,

    // ========================================================================
    // Bitwise + Generic Arithmetic (0x30-0x3F)
    // ========================================================================
    /// Bitwise AND: `dst = a & b`
    Band = 0x30,
    /// Bitwise OR: `dst = a | b`
    Bor = 0x31,
    /// Bitwise XOR: `dst = a ^ b`
    Bxor = 0x32,
    /// Bitwise NOT: `dst = ~src`
    Bnot = 0x33,
    /// Shift left: `dst = a << b`
    Shl = 0x34,
    /// Arithmetic shift right: `dst = a >> b`
    Shr = 0x35,
    /// Logical shift right: `dst = a >>> b`
    Ushr = 0x36,
    /// Reserved bitwise.
    Bitwise37 = 0x37,
    /// Generic add via Add protocol.
    AddG = 0x38,
    /// Generic subtract via Sub protocol.
    SubG = 0x39,
    /// Generic multiply via Mul protocol.
    MulG = 0x3A,
    /// Generic divide via Div protocol.
    DivG = 0x3B,
    /// Reserved generic arithmetic.
    GenArith3C = 0x3C,
    /// Reserved generic arithmetic.
    GenArith3D = 0x3D,
    /// Reserved generic arithmetic.
    GenArith3E = 0x3E,
    /// Reserved generic arithmetic.
    GenArith3F = 0x3F,

    // ========================================================================
    // Comparison (0x40-0x4F)
    // ========================================================================
    /// Integer equal: `dst = (a == b)`
    EqI = 0x40,
    /// Integer not equal: `dst = (a != b)`
    NeI = 0x41,
    /// Integer less than: `dst = (a < b)`
    LtI = 0x42,
    /// Integer less or equal: `dst = (a <= b)`
    LeI = 0x43,
    /// Integer greater than: `dst = (a > b)`
    GtI = 0x44,
    /// Integer greater or equal: `dst = (a >= b)`
    GeI = 0x45,
    /// Float equal: `dst = (a == b)`
    EqF = 0x46,
    /// Float not equal: `dst = (a != b)`
    NeF = 0x47,
    /// Float less than: `dst = (a < b)`
    LtF = 0x48,
    /// Float less or equal: `dst = (a <= b)`
    LeF = 0x49,
    /// Float greater than: `dst = (a > b)`
    GtF = 0x4A,
    /// Float greater or equal: `dst = (a >= b)`
    GeF = 0x4B,
    /// Generic equal via Eq protocol.
    EqG = 0x4C,
    /// Generic compare via Ord protocol -> Ordering.
    CmpG = 0x4D,
    /// Reference equality (pointer compare).
    EqRef = 0x4E,
    /// Extended comparison operations (unsigned integer comparisons).
    ///
    /// Uses sub-opcodes for operations that don't fit in the primary comparison range.
    /// Encoding: `[0x4F] [sub_opcode:u8] [dst:reg] [a:reg] [b:reg]`
    ///
    /// Sub-opcodes:
    /// - 0x00: LtU (unsigned less than)
    /// - 0x01: LeU (unsigned less or equal)
    /// - 0x02: GtU (unsigned greater than)
    /// - 0x03: GeU (unsigned greater or equal)
    CmpExtended = 0x4F,

    // ========================================================================
    // Control Flow (0x50-0x5F)
    // ========================================================================
    /// Unconditional jump.
    Jmp = 0x50,
    /// Jump if true: `if cond { jmp offset }`
    JmpIf = 0x51,
    /// Jump if false: `if !cond { jmp offset }`
    JmpNot = 0x52,
    /// Fused compare and jump: `if a == b { jmp }`
    JmpEq = 0x53,
    /// Fused compare and jump: `if a != b { jmp }`
    JmpNe = 0x54,
    /// Fused compare and jump: `if a < b { jmp }`
    JmpLt = 0x55,
    /// Fused compare and jump: `if a <= b { jmp }`
    JmpLe = 0x56,
    /// Fused compare and jump: `if a > b { jmp }`
    JmpGt = 0x57,
    /// Fused compare and jump: `if a >= b { jmp }`
    JmpGe = 0x58,
    /// Return with value.
    Ret = 0x59,
    /// Return void.
    RetV = 0x5A,
    /// Call function: `dst = fn(args...)`
    Call = 0x5B,
    /// Tail call (reuses stack frame).
    TailCall = 0x5C,
    /// Method call: `dst = receiver.method(args...)`
    CallM = 0x5D,
    /// Call closure.
    CallClosure = 0x5E,
    /// Indirect call (via register).
    CallR = 0x5F,

    // ========================================================================
    // Memory + Collections (0x60-0x6F)
    // ========================================================================
    /// Allocate object: `dst = new Type`
    New = 0x60,
    /// Allocate generic: `dst = new Type<args>`
    NewG = 0x61,
    /// Get field: `dst = obj.field`
    GetF = 0x62,
    /// Set field: `obj.field = val`
    SetF = 0x63,
    /// Get element: `dst = arr[idx]`
    GetE = 0x64,
    /// Set element: `arr[idx] = val`
    SetE = 0x65,
    /// Get length: `dst = arr.len()`
    Len = 0x66,
    /// Allocate array: `dst = [elem; len]`
    NewArray = 0x67,
    /// Allocate list with capacity.
    NewList = 0x68,
    /// Push to list: `list.push(val)`
    ListPush = 0x69,
    /// Pop from list: `dst = list.pop()`
    ListPop = 0x6A,
    /// Allocate map.
    NewMap = 0x6B,
    /// Map get: `dst = map[key]`
    MapGet = 0x6C,
    /// Map set: `map[key] = val`
    MapSet = 0x6D,
    /// Map contains: `dst = key in map`
    MapContains = 0x6E,
    /// Clone value.
    Clone = 0x6F,

    // ========================================================================
    // CBGR Instructions (0x70-0x7F)
    // ========================================================================
    /// Create immutable reference: `dst = &src`
    Ref = 0x70,
    /// Create mutable reference: `dst = &mut src`
    RefMut = 0x71,
    /// Dereference: `dst = *ref`
    Deref = 0x72,
    /// Dereference mutable.
    DerefMut = 0x73,
    /// CBGR validation check.
    ChkRef = 0x74,
    /// Create checked reference (Tier 1).
    RefChecked = 0x75,
    /// Create unsafe reference (Tier 2).
    RefUnsafe = 0x76,
    /// Drop reference.
    DropRef = 0x77,
    /// CBGR extended operations prefix.
    ///
    /// This opcode is followed by a sub-opcode byte (CbgrSubOpcode) that specifies
    /// the actual CBGR operation. This design allows extended CBGR functionality
    /// without consuming main opcode space.
    ///
    /// Format: `[0x78] [sub_opcode:u8] [operands...]`
    CbgrExtended = 0x78,
    /// Text Extended instruction for text parsing and conversion operations.
    ///
    /// This opcode is followed by a sub-opcode byte (TextSubOpcode) that specifies
    /// the actual text operation. This design provides ~2ns zero-cost dispatch
    /// for text operations instead of string-based library calls (~15ns).
    ///
    /// Format: `[0x79] [sub_opcode:u8] [operands...]`
    TextExtended = 0x79,
    /// Create mutable reference to a STACK-LOCAL SCALAR slot (typed split of
    /// `RefMut` — Pillar 1, tier-coherence-pillars.md).  Emitted only when
    /// the checker/codegen statically knows the referent is a scalar local.
    /// Tier-0: identical CBGR register-ref semantics to `RefMut`.  Tier-1:
    /// alloca-address semantics — no heap-type heuristics consulted.
    RefLocal = 0x7A,
    /// Create mutable reference carrying HEAP-OBJECT IDENTITY (typed split
    /// of `RefMut` — Pillar 1).  Emitted only when the checker/codegen
    /// statically knows the referent is a heap object (Text/List/record/…).
    /// Tier-0: identical CBGR register-ref semantics to `RefMut`.  Tier-1:
    /// pointer MOV (value passthrough) — no heap-type heuristics consulted.
    RefObj = 0x7B,
    /// Create a mutable checked reference.
    RefCheckedMut = 0x7C,
    /// Create a mutable unsafe reference.
    RefUnsafeMut = 0x7D,
    /// Reserved CBGR.
    Cbgr7E = 0x7E,
    /// Reserved CBGR.
    Cbgr7F = 0x7F,

    // ========================================================================
    // Generic + Variant (0x80-0x8F)
    // ========================================================================
    /// Generic function call.
    CallG = 0x80,
    /// Virtual dispatch.
    CallV = 0x81,
    // 0x82 permanently retired. A cache slot cannot identify a callee.
    // Keep call-site caches out of the wire format.
    /// Size of generic type.
    SizeOfG = 0x83,
    /// Align of generic type.
    AlignOfG = 0x84,
    /// Instantiate generic.
    Instantiate = 0x85,
    /// Create variant with tag.
    MakeVariant = 0x86,
    /// Set variant data field.
    SetVariantData = 0x87,
    /// Get variant data field.
    GetVariantData = 0x88,
    /// Get variant/enum tag.
    GetTag = 0x89,
    /// Create closure: `dst = closure(fn_id, captures...)`
    ///
    /// Creates a closure object with the specified function and captured values.
    /// The closure layout is: [function_id: u32, capture_count: u16, pad: u16, captures: Value[]]
    NewClosure = 0x8A,
    /// Get pointer to variant data field (for ref/ref mut pattern bindings).
    /// Unlike GetVariantData which copies the value, this returns a pointer
    /// to the field location enabling mutation through references.
    GetVariantDataRef = 0x8B,
    /// TypeOf: return runtime type tag of a value.
    TypeOf = 0x8C,
    /// **MakePi** — construct a dependent function value `Π(x: T). U(x)` (T1-H).
    ///
    /// At Tier-0 the dependent function is represented as a closure over the
    /// parameter value plus a type-representing pointer. The opcode takes
    /// (param_value, return_type_id) and packs a PiValue for the interpreter.
    /// Typecheck enforces dependent-typing rules; at runtime the opcode
    /// behaves like an ordinary closure call but preserves the type-level
    /// indexing for reflection (`typeof`, @verify pipelines).
    MakePi = 0x8D,
    /// **MakeSigma** — construct a dependent pair `Σ(x: T). U(x)` (T1-H).
    ///
    /// The witness is the first component (value of type T); the payload
    /// is the second component (of type `U(witness)`). The opcode takes
    /// (witness, payload) and packs a SigmaValue carrying both alongside
    /// the dependent-type descriptor for reflection and pattern elimination.
    MakeSigma = 0x8E,
    /// **MakeWitness** — attach a proof to a refined value (T1-H).
    ///
    /// Used for refinement-type constructs that carry a proof obligation,
    /// e.g. `Int { self > 0 }`: the opcode pairs the value with the
    /// statically-generated proof hash so the interpreter can validate
    /// refinement predicates lazily at gradual-verification boundaries
    /// (T1-F). Erased at Tier-1 (AOT) when the predicate is discharged
    /// by SMT; retained at Tier-0 for runtime assertions.
    MakeWitness = 0x8F,

    // ========================================================================
    // Pattern Matching + Logic (0x90-0x9F)
    // ========================================================================
    /// Check variant: `dst = (val.tag == tag)`
    IsVar = 0x90,
    /// Extract variant payload.
    AsVar = 0x91,
    /// Unpack tuple: `(r0, r1, ...) = tuple`
    Unpack = 0x92,
    /// Pack into tuple: `dst = (r0, r1, ...)`
    Pack = 0x93,
    /// Switch/jump table.
    Switch = 0x94,
    /// Match guard check.
    MatchGuard = 0x95,
    /// Logical AND: `dst = a && b`
    And = 0x96,
    /// Logical OR: `dst = a || b`
    Or = 0x97,
    /// Logical XOR: `dst = a ^^ b`
    Xor = 0x98,
    /// Boolean not: `dst = !src`
    Not = 0x99,
    /// Runtime type test: `dst = (typeof(value) == type_id)`.
    ///
    /// The check `x is Type` in pattern position.  Distinct from `IsVar`,
    /// which compares a VARIANT TAG: a tag is an index within one sum type,
    /// a `TypeId` names the type itself.  Codegen used `IsVar` for both until
    /// T1425, passing a string-table index where a tag was expected, so the
    /// test compared an interned string id against a discriminant and was
    /// false for every value that was not a variant with that accidental tag.
    IsType = 0x9A,
    /// Reserved pattern/logic.
    Pattern9B = 0x9B,
    /// Reserved pattern/logic.
    Pattern9C = 0x9C,
    /// Reserved pattern/logic.
    Pattern9D = 0x9D,
    /// Reserved pattern/logic.
    Pattern9E = 0x9E,
    /// Reserved pattern/logic.
    Pattern9F = 0x9F,

    // ========================================================================
    // Async + Nursery (0xA0-0xAF)
    // ========================================================================
    /// Spawn async task.
    Spawn = 0xA0,
    /// Await task completion.
    Await = 0xA1,
    /// Yield from generator.
    Yield = 0xA2,
    /// Select on multiple futures.
    Select = 0xA3,
    /// Join multiple futures.
    Join = 0xA4,
    /// Check if future is ready.
    FutureReady = 0xA5,
    /// Get future result.
    FutureGet = 0xA6,
    /// Get next from async iterator.
    AsyncNext = 0xA7,
    /// Initialize a new nursery scope for structured concurrency.
    NurseryInit = 0xA8,
    /// Spawn a task into nursery.
    NurserySpawn = 0xA9,
    /// Wait for all nursery tasks to complete.
    NurseryAwait = 0xAA,
    /// Cancel all tasks in nursery.
    NurseryCancel = 0xAB,
    /// Configure nursery options (timeout, max_tasks, error_behavior).
    NurseryConfig = 0xAC,
    /// Get nursery error (if any task failed).
    NurseryError = 0xAD,
    /// Cooperative yield-point at `.await` site (T-DEFER-ASYNC-FN-SM V0).
    /// Pumps one ready sibling task off the FIFO end of the
    /// task queue without suspending the current task. Lets
    /// async fns interleave with siblings even before full
    /// state-machine lowering ships.
    AsyncYield = 0xAE,
    /// Reserved async.
    AsyncAF = 0xAF,

    // ========================================================================
    // Context + Meta (0xB0-0xBF)
    // ========================================================================
    /// Get context value.
    CtxGet = 0xB0,
    /// Provide context.
    CtxProvide = 0xB1,
    /// End context scope.
    CtxEnd = 0xB2,
    /// Push context handler.
    PushContext = 0xB3,
    /// Pop context handler.
    PopContext = 0xB4,
    /// Attenuate context capabilities.
    Attenuate = 0xB5,
    /// Check if reference has specific capability.
    HasCapability = 0xB6,
    /// Require capability, panic if not present.
    RequireCapability = 0xB7,
    /// Meta evaluation.
    MetaEval = 0xB8,
    /// Quote AST.
    MetaQuote = 0xB9,
    /// Splice into AST.
    MetaSplice = 0xBA,
    /// Type reflection.
    MetaReflect = 0xBB,
    /// FFI Extended operations - foreign function interface.
    ///
    /// Uses sub-opcodes for different FFI operations:
    /// - 0x00: LoadSymbol - Resolve FFI symbol, cache address
    /// - 0x10: CallFfiC - Call with C calling convention
    /// - 0x11: CallFfiStdcall - Call with stdcall (Windows)
    /// - 0x12: CallFfiSysV64 - Call with System V AMD64 ABI
    /// - 0x14: CallFfiVariadic - Variadic call (printf-style)
    /// - 0x15: CallFfiIndirect - Indirect call through fn pointer
    /// - 0x20: MarshalToC - Marshal Verum value to C
    /// - 0x21: MarshalFromC - Marshal C value to Verum
    /// - 0x30: GetErrno - Read errno after FFI call
    ///
    /// Format: `[0xBC] [sub_opcode:u8] [operands...]`
    FfiExtended = 0xBC,
    /// Arithmetic Extended operations - checked, overflowing, and polymorphic arithmetic.
    ///
    /// Uses sub-opcodes for different arithmetic operations:
    /// - 0x00-0x0F: Checked arithmetic (returns Maybe<T>)
    /// - 0x10-0x1F: Overflowing arithmetic (returns (result, overflow_flag))
    /// - 0x20-0x2F: Polymorphic arithmetic (type-dispatched)
    /// - 0x30-0x3F: Saturating arithmetic (future)
    /// - 0x40-0x4F: Wrapping arithmetic (future)
    ///
    /// Format: `[0xBD] [sub_opcode:u8] [operands...]`
    ArithExtended = 0xBD,
    /// Logging Extended operations prefix for structured logging.
    ///
    /// This opcode is followed by a sub-opcode byte (LogSubOpcode) that specifies
    /// the log level. Logging operations are low-frequency and I/O-bound, so
    /// runtime call overhead (~50ns) is acceptable.
    ///
    /// Format: `[0xBE] [sub_opcode:u8] [msg:reg]`
    LogExtended = 0xBE,
    /// Memory extended operations - heap allocation, swap, replace.
    ///
    /// Uses sub-opcodes for different memory operations:
    /// - 0x00: Alloc - allocate heap memory
    /// - 0x01: AllocZeroed - allocate zeroed heap memory
    /// - 0x02: Dealloc - deallocate heap memory
    /// - 0x03: Realloc - reallocate heap memory
    /// - 0x04: Swap - swap two values in place
    /// - 0x05: Replace - replace value and return old
    MemExtended = 0xBF,

    // ========================================================================
    // Iterator + Generator + String + Set (0xC0-0xCF)
    // ========================================================================
    /// Create iterator from iterable.
    IterNew = 0xC0,
    /// Get next element from iterator.
    IterNext = 0xC1,
    /// Create a generator from a generator function.
    GenCreate = 0xC2,
    /// Get next value from a generator (Iterator protocol).
    GenNext = 0xC3,
    /// Check if generator has more values (Iterator protocol).
    GenHasNext = 0xC4,
    /// Convert to string.
    ToString = 0xC5,
    /// Concatenate strings.
    Concat = 0xC6,
    /// Create new set.
    NewSet = 0xC7,
    /// Insert into set.
    SetInsert = 0xC8,
    /// Check set contains.
    SetContains = 0xC9,
    /// Remove from set.
    SetRemove = 0xCA,
    /// Convert Char to string (1-character string).
    CharToStr = 0xCB,
    /// Create new range (for iteration).
    NewRange = 0xCC,
    /// Create a new deque with capacity.
    NewDeque = 0xCD,
    /// Push value to argument stack.
    Push = 0xCE,
    /// Pop value from argument stack.
    Pop = 0xCF,

    // ========================================================================
    // Exception + Debug/Verify (0xD0-0xDF)
    // ========================================================================
    /// Throw exception.
    Throw = 0xD0,
    /// Begin try block.
    TryBegin = 0xD1,
    /// End try block.
    TryEnd = 0xD2,
    /// Get caught exception.
    GetException = 0xD3,
    /// Type specialization hint.
    Spec = 0xD4,
    /// Type guard (deopt if mismatch).
    Guard = 0xD5,
    /// Assert condition.
    Assert = 0xD6,
    /// Panic with message.
    Panic = 0xD7,
    /// Unreachable.
    Unreachable = 0xD8,
    /// Debug print.
    DebugPrint = 0xD9,
    /// Contract precondition.
    Requires = 0xDA,
    /// Contract postcondition.
    Ensures = 0xDB,
    /// Loop invariant.
    Invariant = 0xDC,
    /// Create a new channel with capacity.
    NewChannel = 0xDD,
    /// Cubical type theory extended operations prefix.
    ///
    /// This opcode is followed by a sub-opcode byte (CubicalSubOpcode) that specifies
    /// the actual cubical type theory operation.
    ///
    /// Format: `[0xDE] [sub_opcode:u8] [operands...]`
    CubicalExtended = 0xDE,
    /// Reserved debug.
    DebugDF = 0xDF,

    // ========================================================================
    // System (V-LLSI) + Autodiff (0xE0-0xEF)
    // ========================================================================
    /// Raw Linux syscall: `dst = syscall(num, a1, a2, a3, a4, a5, a6)`
    SyscallLinux = 0xE0,
    /// Memory map region: `dst = mmap(addr, len, prot, flags, fd, offset)`
    Mmap = 0xE1,
    /// Unmap memory region: `result = munmap(addr, len)`
    Munmap = 0xE2,
    /// Atomic load: `dst = atomic_load(ptr, ordering)`
    AtomicLoad = 0xE3,
    /// Atomic store: `atomic_store(ptr, val, ordering)`
    AtomicStore = 0xE4,
    /// Atomic compare-and-swap: `(success, old) = atomic_cas(ptr, expected, new)`
    AtomicCas = 0xE5,
    /// Memory fence: `fence(ordering)`
    AtomicFence = 0xE6,
    /// Submit I/O operation to IOEngine: `token = io_submit(ops)`
    IoSubmit = 0xE7,
    /// Poll IOEngine for completions: `results = io_poll(timeout)`
    IoPoll = 0xE8,
    /// Get thread-local storage: `dst = tls_get(slot)`
    TlsGet = 0xE9,
    /// Set thread-local storage: `tls_set(slot, val)`
    TlsSet = 0xEA,
    /// Begin gradient scope.
    GradBegin = 0xEB,
    /// End gradient scope.
    GradEnd = 0xEC,
    /// Gradient checkpoint.
    GradCheckpoint = 0xED,
    /// Accumulate gradients.
    GradAccumulate = 0xEE,
    /// Stop gradient flow.
    GradStop = 0xEF,

    // ========================================================================
    // Tensor + GPU (0xF0-0xFF)
    // ========================================================================
    //
    // Phase 4 (sub-opcode refactor close-out, 2026-05-02): bytes
    // 0xF0-0xF7 + 0xFE + 0xFF were occupied by ten legacy
    // top-level Tensor* opcodes (TensorNew/Binop/Unop/Matmul/
    // Reduce/Reshape/Transpose/Slice/Full/FromSlice).  Codegen
    // now routes ALL of them through `TensorExtended` (0xFC) +
    // `TensorSubOpcode::*FromArgs` since the immediate-encoding
    // form they used couldn't represent register-arg intrinsics.
    // Reclaiming the bytes opens 10 free top-level slots for
    // future extended-byte gateways (e.g. dedicated `Async*` /
    // `Stream*` / `Fast*` prefixes).  See
    // `docs/architecture/sub-opcode-refactor-plan.md`.
    // ========================================================================
    // Family gateways 0xF0-0xF3 — T0852 opcode-map audit.
    //
    // These are the honest homes for the ~50 SystemSubOpcode squatters
    // that had nothing to do with FFI (owner mandate 2026-08-22).  Each
    // uses the standard extended envelope
    // `[opcode][sub_op:u8][len:varint][operands]` (dispatch_enveloped),
    // with its own sub-op enum: TimeSubOpcode / SysSubOpcode /
    // MachSubOpcode / SyncSubOpcode.  0xF4-0xF7 remain the growth
    // reserve for future families.
    // ========================================================================
    /// Time-clock operations (TimeSubOpcode): monotonic/realtime reads,
    /// sleeps, cpu-time clocks.
    /// Format: `[0xF0] [sub_opcode:u8] [len:varint] [operands...]`
    TimeExtended = 0xF0,
    /// POSIX-process operations (SysSubOpcode): pid/tid, mmap family,
    /// entropy, environment, tier introspection.
    /// Format: `[0xF1] [sub_opcode:u8] [len:varint] [operands...]`
    SysExtended = 0xF1,
    /// Mach kernel operations, Apple-specific (MachSubOpcode).
    /// Format: `[0xF2] [sub_opcode:u8] [len:varint] [operands...]`
    MachExtended = 0xF2,
    /// Cross-platform synchronization (SyncSubOpcode): futex, spinlock,
    /// waitgroup, atomic-RMW, TLS slots.
    /// Format: `[0xF3] [sub_opcode:u8] [len:varint] [operands...]`
    SyncExtended = 0xF3,

    /// GPU extended operations prefix.
    ///
    /// This opcode is followed by a sub-opcode byte (GpuSubOpcode) that specifies
    /// the actual GPU operation.
    ///
    /// Format: `[0xF8] [sub_opcode:u8] [operands...]`
    GpuExtended = 0xF8,
    /// Sync GPU stream (fast path).
    GpuSync = 0xF9,
    /// GPU memory copy (fast path).
    GpuMemcpy = 0xFA,
    /// GPU memory allocate (fast path).
    GpuAlloc = 0xFB,
    /// Tensor extended operations prefix.
    ///
    /// This opcode is followed by a sub-opcode byte (TensorSubOpcode) that specifies
    /// additional tensor operations like: TensorFull, TensorArange, TensorLinspace,
    /// TensorRand, TensorClone, TensorIdentity, TensorIndex, TensorConcat, TensorStack,
    /// TensorBroadcast, TensorSqueeze, TensorCmp, TensorWhere, TensorClamp, TensorCast,
    /// TensorMaskedFill, TensorLerp, TensorDot, TensorConv, TensorBatchMatmul, TensorEinsum,
    /// TensorOuter, TensorTriSolve, TensorCholesky, TensorArgmax, TensorTopk, TensorCumulative,
    /// TensorSoftmax, TensorLayerNorm, TensorBatchNorm, TensorRmsNorm, TensorFlashAttention,
    /// TensorFft, TensorScatter, TensorFromSlice.
    ///
    /// Format: `[0xFC] [sub_opcode:u8] [operands...]`
    TensorExtended = 0xFC,
    /// ML Extended operations prefix for ML/AI operations.
    ///
    /// This opcode is followed by a sub-opcode byte (MlSubOpcode) that specifies
    /// ML-specific operations:
    /// - 0x00-0x0F: Tokenizer ops
    /// - 0x10-0x1F: Sampling ops
    /// - 0x20-0x2F: Inference ops
    /// - 0x30-0x3F: Distributed ops
    ///
    /// Format: `[0xFD] [sub_opcode:u8] [operands...]`
    MlExtended = 0xFD,
    // 0xFE + 0xFF: free (Phase 4 reclaim — were TensorFull / TensorFromSlice)
}
}

// ============================================================================
// Cubical Type Theory Extended Sub-Opcodes
// ============================================================================

/// Cubical type theory sub-opcodes for use with `CubicalExtended` (0xDE) prefix.
///
/// These opcodes implement the runtime semantics of cubical type theory
/// primitives: Path types, transport, homogeneous composition (hcomp),
/// and computational univalence.
///
/// At runtime, Path values are represented as closures (functions I → A),
/// and cubical operations manipulate these closures according to the
/// CCHM reduction rules implemented in `verum_types::cubical`.
///
/// # Encoding
///
/// ```text
/// [0xDE] [sub_opcode:u8] [operands...]
/// ```
///
/// # Sub-opcode Ranges
///
/// - `0x00-0x0F`: Path construction (refl, lambda, app, sym, trans, ap)
/// - `0x10-0x1F`: Transport and homogeneous composition
/// - `0x20-0x2F`: Interval operations (i0, i1, meet, join, rev)
/// - `0x30-0x3F`: Univalence (ua, ua_inv, equiv forward/backward)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum CubicalSubOpcode {
    // ========================================================================
    // Path Construction (0x00-0x0F)
    // ========================================================================
    /// Create a reflexivity path: refl(x) = λi. x
    ///
    /// Format: `dst:reg, value:reg`
    PathRefl = 0x00,
    /// Create a path lambda: λ(i:I). body
    ///
    /// Format: `dst:reg, body_func:reg`
    PathLambda = 0x01,
    /// Apply a path at an interval point: p @ r
    ///
    /// Format: `dst:reg, path:reg, point:reg`
    PathApp = 0x02,
    /// Path symmetry: sym(p) = λi. p @ (1-i)
    ///
    /// Format: `dst:reg, path:reg`
    PathSym = 0x03,
    /// Path transitivity: trans(p, q) = composition
    ///
    /// Format: `dst:reg, path_p:reg, path_q:reg`
    PathTrans = 0x04,
    /// Action on paths: ap(f, p) = λi. f(p @ i)
    ///
    /// Format: `dst:reg, func:reg, path:reg`
    PathAp = 0x05,

    // ========================================================================
    // Transport and Composition (0x10-0x1F)
    // ========================================================================
    /// Transport along a type path: transport(p, x)
    ///
    /// Key reductions: transport(refl, x) → x; transport(ua(e), x) → e.forward(x)
    ///
    /// Format: `dst:reg, type_path:reg, value:reg`
    Transport = 0x10,
    /// Homogeneous composition: hcomp(φ, walls, base)
    ///
    /// Key reduction: hcomp(φ, const, base) → base (trivial)
    ///
    /// Format: `dst:reg, face:reg, walls:reg, base:reg`
    Hcomp = 0x11,

    // ========================================================================
    // Interval Operations (0x20-0x2F)
    // ========================================================================
    /// Load interval endpoint i0
    ///
    /// Format: `dst:reg`
    IntervalI0 = 0x20,
    /// Load interval endpoint i1
    ///
    /// Format: `dst:reg`
    IntervalI1 = 0x21,
    /// Interval meet: i ∧ j
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    IntervalMeet = 0x22,
    /// Interval join: i ∨ j
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    IntervalJoin = 0x23,
    /// Interval reversal: 1 - i
    ///
    /// Format: `dst:reg, src:reg`
    IntervalRev = 0x24,

    // ========================================================================
    // Univalence (0x30-0x3F)
    // ========================================================================
    /// Computational univalence: ua(equiv) — equivalence → type path
    ///
    /// Format: `dst:reg, equiv:reg`
    Ua = 0x30,
    /// Univalence inverse: ua_inv(path) — type path → equivalence
    ///
    /// Format: `dst:reg, path:reg`
    UaInv = 0x31,
    /// Equiv forward: e.forward(x)
    ///
    /// Format: `dst:reg, equiv:reg, value:reg`
    EquivFwd = 0x32,
    /// Equiv backward: e.inverse(x)
    ///
    /// Format: `dst:reg, equiv:reg, value:reg`
    EquivBwd = 0x33,
    /// Form a graph with no boundary components: dst, i0, base.
    GlueEmpty = 0x34,
    /// Project the checked global component: dst, graph.
    Unglue = 0x35,
}

// =========================================================================
// CubicalSubOpcode metadata — single source of truth for the 19 variants.
//
// Same drift-collapse pattern as CharSubOpcode.meta() (d45d7ace5) and
// the rest of the sub-opcode meta() series.  `category()` was driven
// by `match self as u8` over 16-byte windows so renumbering a variant
// could silently shift its band.
// =========================================================================

/// Functional band a `CubicalSubOpcode` belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CubicalCategory {
    /// `PathRefl` / `PathLambda` / `PathApp` / `PathSym` /
    /// `PathTrans` / `PathAp`.
    PathConstruction,
    /// `Transport` (path-indexed type transport) and `Hcomp`
    /// (homogeneous composition).
    TransportComposition,
    /// Interval algebra: `I0` / `I1` / `Meet` / `Join` / `Rev`.
    IntervalOperations,
    /// `Ua` / `UaInv` / `EquivFwd` / `EquivBwd`.
    Univalence,
}

impl CubicalCategory {
    /// Stable human-readable label for this cubical-category axis.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PathConstruction     => "Path Construction",
            Self::TransportComposition => "Transport and Composition",
            Self::IntervalOperations   => "Interval Operations",
            Self::Univalence           => "Univalence",
        }
    }
}

/// Co-located metadata for one `CubicalSubOpcode` variant.
#[derive(Debug, Clone, Copy)]
pub struct CubicalOpMeta {
    /// All-caps mnemonic prefixed with `"CUB_"`.
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: CubicalCategory,
    /// Number of input registers encoded by the operation.
    pub arity: u8,
}

impl CubicalSubOpcode {
    /// Creates a cubical sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Path Construction
            0x00 => Some(Self::PathRefl),
            0x01 => Some(Self::PathLambda),
            0x02 => Some(Self::PathApp),
            0x03 => Some(Self::PathSym),
            0x04 => Some(Self::PathTrans),
            0x05 => Some(Self::PathAp),
            // Transport and Composition
            0x10 => Some(Self::Transport),
            0x11 => Some(Self::Hcomp),
            // Interval Operations
            0x20 => Some(Self::IntervalI0),
            0x21 => Some(Self::IntervalI1),
            0x22 => Some(Self::IntervalMeet),
            0x23 => Some(Self::IntervalJoin),
            0x24 => Some(Self::IntervalRev),
            // Univalence
            0x30 => Some(Self::Ua),
            0x31 => Some(Self::UaInv),
            0x32 => Some(Self::EquivFwd),
            0x33 => Some(Self::EquivBwd),
            0x34 => Some(Self::GlueEmpty),
            0x35 => Some(Self::Unglue),
            _ => None,
        }
    }

    /// Returns the byte value of this cubical sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for the mnemonic, category and operand count.
    pub const fn meta(self) -> CubicalOpMeta {
        use CubicalCategory::{
            IntervalOperations, PathConstruction, TransportComposition, Univalence,
        };
        macro_rules! m {
            ($mn:expr, $cat:ident, $arity:expr $(,)?) => {
                CubicalOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    arity: $arity,
                }
            };
        }
        match self {
            // ===== Path Construction (0x00-0x0F) =====
            Self::PathRefl     => m!("CUB_PATH_REFL",      PathConstruction, 1),
            Self::PathLambda   => m!("CUB_PATH_LAMBDA",    PathConstruction, 1),
            Self::PathApp      => m!("CUB_PATH_APP",       PathConstruction, 2),
            Self::PathSym      => m!("CUB_PATH_SYM",       PathConstruction, 1),
            Self::PathTrans    => m!("CUB_PATH_TRANS",     PathConstruction, 2),
            Self::PathAp       => m!("CUB_PATH_AP",        PathConstruction, 2),

            // ===== Transport and Composition (0x10-0x1F) =====
            Self::Transport    => m!("CUB_TRANSPORT",      TransportComposition, 2),
            Self::Hcomp        => m!("CUB_HCOMP",          TransportComposition, 3),

            // ===== Interval Operations (0x20-0x2F) =====
            Self::IntervalI0   => m!("CUB_INTERVAL_I0",    IntervalOperations, 0),
            Self::IntervalI1   => m!("CUB_INTERVAL_I1",    IntervalOperations, 0),
            Self::IntervalMeet => m!("CUB_INTERVAL_MEET",  IntervalOperations, 2),
            Self::IntervalJoin => m!("CUB_INTERVAL_JOIN",  IntervalOperations, 2),
            Self::IntervalRev  => m!("CUB_INTERVAL_REV",   IntervalOperations, 1),

            // ===== Univalence (0x30-0x3F) =====
            Self::Ua           => m!("CUB_UA",             Univalence, 1),
            Self::UaInv        => m!("CUB_UA_INV",         Univalence, 1),
            Self::EquivFwd     => m!("CUB_EQUIV_FWD",      Univalence, 2),
            Self::EquivBwd     => m!("CUB_EQUIV_BWD",      Univalence, 2),
            Self::GlueEmpty    => m!("CUB_GLUE_EMPTY",     Univalence, 2),
            Self::Unglue       => m!("CUB_UNGLUE",         Univalence, 1),
        }
    }

    /// Returns the mnemonic string for this cubical sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category of this cubical sub-opcode.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }
}

// ============================================================================
// GPU Extended Sub-Opcodes
// ============================================================================

/// GPU extended sub-opcodes for use with `GpuExtended` (0xF8) prefix.
///
/// This provides a comprehensive GPU instruction set for:
/// - Kernel execution and cooperative launches
/// - Stream management with priorities
/// - Event-based synchronization and profiling
/// - Advanced memory operations (async, pinned, managed)
/// - Multi-GPU device management and peer access
///
/// # Encoding
///
/// ```text
/// [0xF8] [sub_opcode:u8] [operands...]
/// ```
///
/// # Example
///
/// ```text
/// // Create stream with priority
/// GpuExtended StreamCreateWithPriority dst:r0, priority:r1
///
/// // Async memcpy on stream
/// GpuExtended MemcpyAsync dst:r2, src:r3, size:r4, stream:r0
///
/// // Record event
/// GpuExtended EventRecord event:r5, stream:r0
///
/// // Elapsed time between events
/// GpuExtended EventElapsed dst:r6, start:r5, end:r7
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum GpuSubOpcode {
    // ========================================================================
    // Kernel Execution (0x00-0x0F)
    // ========================================================================
    /// Launch GPU kernel on stream.
    ///
    /// Format: `kernel_id:u32, grid:[reg;3], block:[reg;3], shared_mem:reg, stream:reg, args:vec<reg>`
    Launch = 0x00,

    /// Cooperative kernel launch with grid-wide synchronization.
    ///
    /// Enables `__syncthreads()` across entire grid. Limited by device occupancy.
    /// Format: `kernel_id:u32, grid:[reg;3], block:[reg;3], shared_mem:reg, stream:reg, args:vec<reg>`
    LaunchCooperative = 0x01,

    /// Launch kernel on multiple devices simultaneously.
    ///
    /// Format: `kernel_id:u32, device_count:u8, configs:vec<LaunchConfig>`
    LaunchMultiDevice = 0x02,

    // ========================================================================
    // Synchronization (0x10-0x1F)
    // ========================================================================
    /// Synchronize specific stream.
    ///
    /// Format: `stream:reg`
    SyncStream = 0x10,

    /// Synchronize entire device (all streams).
    ///
    /// Format: (no operands)
    SyncDevice = 0x11,

    /// Wait for event to complete.
    ///
    /// Format: `event:reg`
    SyncEvent = 0x12,

    /// Check if stream is idle (non-blocking).
    ///
    /// Format: `dst:reg, stream:reg`
    QueryStream = 0x13,

    // ========================================================================
    // Memory Operations (0x20-0x2F)
    // ========================================================================
    /// Synchronous memory copy.
    ///
    /// Format: `dst:reg, src:reg, size:reg, direction:u8`
    /// Direction: 0=H2D, 1=D2H, 2=D2D, 3=H2H
    Memcpy = 0x20,

    /// Asynchronous memory copy on stream.
    ///
    /// Format: `dst:reg, src:reg, size:reg, direction:u8, stream:reg`
    MemcpyAsync = 0x21,

    /// Allocate device memory.
    ///
    /// Format: `dst:reg, size:reg, device:reg`
    Alloc = 0x22,

    /// Free device memory.
    ///
    /// Format: `ptr:reg`
    Free = 0x23,

    /// Pin host memory for faster transfers.
    ///
    /// Format: `ptr:reg, size:reg`
    PinMemory = 0x24,

    /// Unpin previously pinned host memory.
    ///
    /// Format: `ptr:reg`
    UnpinMemory = 0x25,

    /// Prefetch memory to device.
    ///
    /// Format: `ptr:reg, size:reg, device:reg, stream:reg`
    Prefetch = 0x26,

    /// Set memory to value (synchronous).
    ///
    /// Format: `ptr:reg, value:u8, size:reg`
    Memset = 0x27,

    /// Set memory to value (asynchronous).
    ///
    /// Format: `ptr:reg, value:u8, size:reg, stream:reg`
    MemsetAsync = 0x28,

    /// 2D memory copy for pitched allocations.
    ///
    /// Format: `dst:reg, dst_pitch:reg, src:reg, src_pitch:reg, width:reg, height:reg, direction:u8`
    Memcpy2D = 0x29,

    /// 2D async memory copy.
    ///
    /// Format: `dst:reg, dst_pitch:reg, src:reg, src_pitch:reg, width:reg, height:reg, direction:u8, stream:reg`
    Memcpy2DAsync = 0x2A,

    /// Host-to-device memory copy (synchronous).
    ///
    /// Format: `dst:reg, src:reg, size:reg`
    /// Semantic: Copy `size` bytes from host pointer `src` to device pointer `dst`.
    MemcpyH2D = 0x2B,

    /// Device-to-host memory copy (synchronous).
    ///
    /// Format: `dst:reg, src:reg, size:reg`
    /// Semantic: Copy `size` bytes from device pointer `src` to host pointer `dst`.
    MemcpyD2H = 0x2C,

    /// Device-to-device memory copy (synchronous).
    ///
    /// Format: `dst:reg, src:reg, size:reg`
    /// Semantic: Copy `size` bytes from device pointer `src` to device pointer `dst`.
    MemcpyD2D = 0x2D,

    /// Host-to-device async memory copy.
    ///
    /// Format: `dst:reg, src:reg, size:reg, stream:reg`
    MemcpyAsyncH2D = 0x2E,

    /// Device-to-host async memory copy.
    ///
    /// Format: `dst:reg, src:reg, size:reg, stream:reg`
    MemcpyAsyncD2H = 0x2F,

    // ========================================================================
    // Stream Management (0x30-0x3F)
    // ========================================================================
    /// Create new stream.
    ///
    /// Format: `dst:reg`
    StreamCreate = 0x30,

    /// Destroy stream.
    ///
    /// Format: `stream:reg`
    StreamDestroy = 0x31,

    /// Query stream completion status (non-blocking).
    ///
    /// Format: `dst:reg, stream:reg`
    /// Returns: 1 if complete, 0 if still executing
    StreamQuery = 0x32,

    /// Make stream wait for event.
    ///
    /// Format: `stream:reg, event:reg`
    StreamWaitEvent = 0x33,

    /// Create stream with priority.
    ///
    /// Format: `dst:reg, priority:reg`
    /// Priority: lower number = higher priority
    StreamCreateWithPriority = 0x34,

    /// Get stream priority.
    ///
    /// Format: `dst:reg, stream:reg`
    StreamGetPriority = 0x35,

    /// Create non-blocking stream.
    ///
    /// Format: `dst:reg`
    StreamCreateNonBlocking = 0x36,

    /// Add callback to stream.
    ///
    /// Format: `stream:reg, callback_id:u32, user_data:reg`
    StreamAddCallback = 0x37,

    // ========================================================================
    // Event Management (0x40-0x4F)
    // ========================================================================
    /// Create event.
    ///
    /// Format: `dst:reg`
    EventCreate = 0x40,

    /// Destroy event.
    ///
    /// Format: `event:reg`
    EventDestroy = 0x41,

    /// Record event on stream.
    ///
    /// Format: `event:reg, stream:reg`
    EventRecord = 0x42,

    /// Synchronize on event (blocking).
    ///
    /// Format: `event:reg`
    EventSynchronize = 0x43,

    /// Query event status (non-blocking).
    ///
    /// Format: `dst:reg, event:reg`
    /// Returns: 1 if recorded event completed, 0 otherwise
    EventQuery = 0x44,

    /// Compute elapsed time between events (milliseconds).
    ///
    /// Format: `dst:reg, start_event:reg, end_event:reg`
    EventElapsed = 0x45,

    /// Create event with flags.
    ///
    /// Format: `dst:reg, flags:u8`
    /// Flags: 0x01=BlockingSync, 0x02=DisableTiming, 0x04=Interprocess
    EventCreateWithFlags = 0x46,

    /// Record event with flags.
    ///
    /// Format: `event:reg, stream:reg, flags:u8`
    EventRecordWithFlags = 0x47,

    // ========================================================================
    // Device Management (0x50-0x5F)
    // ========================================================================
    /// Get current device ID.
    ///
    /// Format: `dst:reg`
    GetDevice = 0x50,

    /// Set current device.
    ///
    /// Format: `device:reg`
    SetDevice = 0x51,

    /// Get device count.
    ///
    /// Format: `dst:reg`
    GetDeviceCount = 0x52,

    /// Get device properties.
    ///
    /// Format: `dst:reg, device:reg, prop_id:u8`
    /// prop_id: 0=name, 1=compute_cap, 2=multiprocessors, 3=max_threads,
    ///  4=warp_size, 5=global_mem, 6=shared_mem, 7=max_blocks
    GetDeviceProperty = 0x53,

    /// Get device memory info.
    ///
    /// Format: `free:reg, total:reg, device:reg`
    GetMemoryInfo = 0x54,

    /// Check if device can access peer memory.
    ///
    /// Format: `dst:reg, device:reg, peer_device:reg`
    CanAccessPeer = 0x55,

    /// Enable peer memory access.
    ///
    /// Format: `device:reg, peer_device:reg`
    EnablePeerAccess = 0x56,

    /// Disable peer memory access.
    ///
    /// Format: `device:reg, peer_device:reg`
    DisablePeerAccess = 0x57,

    /// Reset device (free all allocations).
    ///
    /// Format: `device:reg`
    DeviceReset = 0x58,

    /// Set device flags.
    ///
    /// Format: `flags:u8`
    /// Flags: 0x01=ScheduleSpin, 0x02=ScheduleYield, 0x04=ScheduleBlocking
    SetDeviceFlags = 0x59,

    // ========================================================================
    // Unified/Managed Memory (0x60-0x6F)
    // ========================================================================
    /// Allocate managed (unified) memory.
    ///
    /// Format: `dst:reg, size:reg, flags:u8`
    /// Flags: 0x01=AttachGlobal, 0x02=AttachHost
    MallocManaged = 0x60,

    /// Set memory advise hint.
    ///
    /// Format: `ptr:reg, size:reg, advice:u8, device:reg`
    /// Advice: 0=SetReadMostly, 1=UnsetReadMostly, 2=SetPreferredLocation,
    ///  3=UnsetPreferredLocation, 4=SetAccessedBy, 5=UnsetAccessedBy
    MemAdvise = 0x61,

    /// Prefetch managed memory asynchronously.
    ///
    /// Format: `ptr:reg, size:reg, device:reg, stream:reg`
    PrefetchAsync = 0x62,

    /// Get memory attributes.
    ///
    /// Format: `dst:reg, ptr:reg, attr_id:u8`
    /// attr_id: 0=type, 1=device, 2=is_managed
    MemGetAttribute = 0x63,

    // ========================================================================
    // Graph API (0x70-0x7F) - For CUDA Graphs / Metal ICB
    // ========================================================================
    /// Create execution graph.
    ///
    /// Format: `dst:reg`
    GraphCreate = 0x70,

    /// Begin graph capture on stream.
    ///
    /// Format: `graph:reg, stream:reg, mode:u8`
    /// Mode: 0=Global, 1=ThreadLocal, 2=Relaxed
    GraphBeginCapture = 0x71,

    /// End graph capture.
    ///
    /// Format: `graph:reg, stream:reg`
    GraphEndCapture = 0x72,

    /// Instantiate graph for execution.
    ///
    /// Format: `dst:reg, graph:reg`
    GraphInstantiate = 0x73,

    /// Launch instantiated graph.
    ///
    /// Format: `graph_exec:reg, stream:reg`
    GraphLaunch = 0x74,

    /// Destroy graph.
    ///
    /// Format: `graph:reg`
    GraphDestroy = 0x75,

    /// Destroy graph executable.
    ///
    /// Format: `graph_exec:reg`
    GraphExecDestroy = 0x76,

    /// Update graph executable with new graph.
    ///
    /// Format: `graph_exec:reg, graph:reg`
    GraphExecUpdate = 0x77,

    // ========================================================================
    // Profiling (0x80-0x8F)
    // ========================================================================
    /// Start profiling range.
    ///
    /// Format: `name_id:u32`
    ProfileRangeStart = 0x80,

    /// End profiling range.
    ///
    /// Format: (no operands)
    ProfileRangeEnd = 0x81,

    /// Push profiling marker.
    ///
    /// Format: `name_id:u32`
    ProfileMarkerPush = 0x82,

    /// Pop profiling marker.
    ///
    /// Format: (no operands)
    ProfileMarkerPop = 0x83,

    // ========================================================================
    // Device Enumeration (0x90-0x9F)
    // ========================================================================
    /// Enumerate available CUDA devices.
    ///
    /// Format: `dst:reg`
    /// Returns: List of device IDs available for CUDA backend
    EnumerateCuda = 0x90,

    /// Enumerate available Metal devices.
    ///
    /// Format: `dst:reg`
    /// Returns: List of device IDs available for Metal backend
    EnumerateMetal = 0x91,

    /// Enumerate available ROCm devices.
    ///
    /// Format: `dst:reg`
    /// Returns: List of device IDs available for ROCm backend
    EnumerateRocm = 0x92,

    /// Enumerate available Vulkan devices.
    ///
    /// Format: `dst:reg`
    /// Returns: List of device IDs available for Vulkan backend
    EnumerateVulkan = 0x93,

    // ========================================================================
    // Thread Intrinsics (0xA0-0xAF) - CPU-Fallback GPU Thread Model
    // ========================================================================
    /// Get thread index X within the current block.
    ///
    /// Format: `dst:reg`
    /// Returns: threadIdx.x (u32 as i64)
    ThreadIdX = 0xA0,

    /// Get thread index Y within the current block.
    ///
    /// Format: `dst:reg`
    ThreadIdY = 0xA1,

    /// Get thread index Z within the current block.
    ///
    /// Format: `dst:reg`
    ThreadIdZ = 0xA2,

    /// Get block index X within the grid.
    ///
    /// Format: `dst:reg`
    BlockIdX = 0xA3,

    /// Get block index Y within the grid.
    ///
    /// Format: `dst:reg`
    BlockIdY = 0xA4,

    /// Get block index Z within the grid.
    ///
    /// Format: `dst:reg`
    BlockIdZ = 0xA5,

    /// Get block dimension X (number of threads per block in X).
    ///
    /// Format: `dst:reg`
    BlockDimX = 0xA6,

    /// Get block dimension Y.
    ///
    /// Format: `dst:reg`
    BlockDimY = 0xA7,

    /// Get block dimension Z.
    ///
    /// Format: `dst:reg`
    BlockDimZ = 0xA8,

    /// Get grid dimension X (number of blocks in X).
    ///
    /// Format: `dst:reg`
    GridDimX = 0xA9,

    /// Get grid dimension Y.
    ///
    /// Format: `dst:reg`
    GridDimY = 0xAA,

    /// Get grid dimension Z.
    ///
    /// Format: `dst:reg`
    GridDimZ = 0xAB,

    /// Block-level barrier synchronization (__syncthreads).
    ///
    /// Format: (no operands)
    /// In CPU fallback: no-op (threads execute sequentially within a block).
    SyncThreads = 0xAC,

    /// Warp-level barrier synchronization (__syncwarp).
    ///
    /// Format: `mask:reg` (optional, defaults to full warp mask)
    /// In CPU fallback: no-op.
    SyncWarp = 0xAD,

    /// Get warp size.
    ///
    /// Format: `dst:reg`
    /// Returns: 32 (standard warp size for CPU simulation)
    WarpSize = 0xAE,

    /// Get linear thread ID (threadIdx.x + threadIdx.y * blockDim.x + ...).
    ///
    /// Format: `dst:reg`
    LinearThreadId = 0xAF,

    // ========================================================================
    // Shared Memory Operations (0xB0-0xBF)
    // ========================================================================
    /// Allocate shared memory (returns base offset).
    ///
    /// Format: `dst:reg, size:reg`
    /// Returns: byte offset into shared memory block
    SharedMemAlloc = 0xB0,

    /// Load i64 from shared memory.
    ///
    /// Format: `dst:reg, offset:reg`
    SharedMemLoadI64 = 0xB1,

    /// Store i64 to shared memory.
    ///
    /// Format: `offset:reg, value:reg`
    SharedMemStoreI64 = 0xB2,

    /// Load f64 from shared memory.
    ///
    /// Format: `dst:reg, offset:reg`
    SharedMemLoadF64 = 0xB3,

    /// Store f64 to shared memory.
    ///
    /// Format: `offset:reg, value:reg`
    SharedMemStoreF64 = 0xB4,

    /// Atomic add on shared memory i64.
    ///
    /// Format: `dst:reg, offset:reg, value:reg`
    /// Returns: previous value
    SharedMemAtomicAddI64 = 0xB5,

    /// Atomic add on shared memory f64.
    ///
    /// Format: `dst:reg, offset:reg, value:reg`
    /// Returns: previous value
    SharedMemAtomicAddF64 = 0xB6,

    /// Atomic CAS on shared memory i64.
    ///
    /// Format: `dst:reg, offset:reg, expected:reg, desired:reg`
    /// Returns: previous value
    SharedMemAtomicCasI64 = 0xB7,

    /// Atomic max on shared memory i64.
    ///
    /// Format: `dst:reg, offset:reg, value:reg`
    SharedMemAtomicMaxI64 = 0xB8,

    /// Atomic min on shared memory i64.
    ///
    /// Format: `dst:reg, offset:reg, value:reg`
    SharedMemAtomicMinI64 = 0xB9,

    /// Load u32 from shared memory.
    ///
    /// Format: `dst:reg, offset:reg`
    SharedMemLoadU32 = 0xBA,

    /// Store u32 to shared memory.
    ///
    /// Format: `offset:reg, value:reg`
    SharedMemStoreU32 = 0xBB,
}

// =========================================================================
// GpuSubOpcode metadata — single source of truth for the 97 variants.
//
// The legacy implementation maintained six parallel match-arm
// methods (`mnemonic`, `category`, `requires_stream`, `is_sync`,
// `allocates`, `deallocates`).  `category()` was driven by a `match
// self as u8` over 16-byte windows so renumbering a variant could
// silently move it between bands.  `requires_stream()` had a
// latent undercount: the explicitly-named `MemcpyAsyncH2D` /
// `MemcpyAsyncD2H` variants take a `stream:reg` argument but were
// not flagged.
//
// Same drift-collapse pattern as SystemSubOpcode.meta() (60b4cc3b9),
// MathSubOpcode.meta() (4b2792881), KernelRule.meta() (ec9cfc411).
// =========================================================================

/// Functional band a `GpuSubOpcode` belongs to.  Each band aligns
/// with a 16-byte window in the discriminant encoding, but the band
/// a variant belongs to is now stamped per-variant in `meta()`
/// rather than inferred from byte-range arithmetic — renumbering a
/// variant can no longer silently move it between bands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GpuCategory {
    /// `Launch` / `LaunchCooperative` / `LaunchMultiDevice`.
    KernelExecution,
    /// `SyncStream` / `SyncDevice` / `SyncEvent` / `QueryStream`.
    Synchronization,
    /// `Memcpy` / `Alloc` / `Free` / `Memset` / pinned memory ops.
    MemoryOperations,
    /// Stream lifecycle + priority + callback ops.
    StreamManagement,
    /// CUDA/Metal event lifecycle + record + query.
    EventManagement,
    /// Device id / property / peer-access / reset.
    DeviceManagement,
    /// Managed (unified) memory ops.
    UnifiedMemory,
    /// CUDA Graph / Metal ICB lifecycle.
    GraphApi,
    /// Profiling range / marker push/pop.
    Profiling,
    /// Per-backend device enumeration.
    DeviceEnumeration,
    /// CPU-fallback GPU thread model intrinsics.
    ThreadIntrinsics,
    /// `__shared__` memory load/store/atomic ops.
    SharedMemory,
}

impl GpuCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::KernelExecution    => "Kernel Execution",
            Self::Synchronization    => "Synchronization",
            Self::MemoryOperations   => "Memory Operations",
            Self::StreamManagement   => "Stream Management",
            Self::EventManagement    => "Event Management",
            Self::DeviceManagement   => "Device Management",
            Self::UnifiedMemory      => "Unified Memory",
            Self::GraphApi           => "Graph API",
            Self::Profiling          => "Profiling",
            Self::DeviceEnumeration  => "Device Enumeration",
            Self::ThreadIntrinsics   => "Thread Intrinsics",
            Self::SharedMemory       => "Shared Memory",
        }
    }
}

/// Co-located metadata for one `GpuSubOpcode` variant.
///
/// Every reference-data field a caller might ask for is captured
/// here; `GpuSubOpcode::meta()` is the only site that constructs
/// values of this type, so a single match keeps every accessor
/// consistent.
#[derive(Debug, Clone, Copy)]
pub struct GpuOpMeta {
    /// All-caps mnemonic (`"GPU_LAUNCH"`).
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: GpuCategory,
    /// The dispatch path takes a stream argument and must be
    /// scheduled on a queue (vs synchronous ops which block).
    pub requires_stream: bool,
    /// The op blocks until prior work on its target completes.
    pub is_sync: bool,
    /// The op allocates a runtime-tracked GPU resource (memory,
    /// stream, event, graph) that must later be released by a
    /// matching deallocator.
    pub allocates: bool,
    /// The op releases a previously-allocated GPU resource.
    pub deallocates: bool,
}

impl GpuSubOpcode {
    /// Creates a GPU sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Kernel Execution
            0x00 => Some(Self::Launch),
            0x01 => Some(Self::LaunchCooperative),
            0x02 => Some(Self::LaunchMultiDevice),
            // Synchronization
            0x10 => Some(Self::SyncStream),
            0x11 => Some(Self::SyncDevice),
            0x12 => Some(Self::SyncEvent),
            0x13 => Some(Self::QueryStream),
            // Memory Operations
            0x20 => Some(Self::Memcpy),
            0x21 => Some(Self::MemcpyAsync),
            0x22 => Some(Self::Alloc),
            0x23 => Some(Self::Free),
            0x24 => Some(Self::PinMemory),
            0x25 => Some(Self::UnpinMemory),
            0x26 => Some(Self::Prefetch),
            0x27 => Some(Self::Memset),
            0x28 => Some(Self::MemsetAsync),
            0x29 => Some(Self::Memcpy2D),
            0x2A => Some(Self::Memcpy2DAsync),
            0x2B => Some(Self::MemcpyH2D),
            0x2C => Some(Self::MemcpyD2H),
            0x2D => Some(Self::MemcpyD2D),
            0x2E => Some(Self::MemcpyAsyncH2D),
            0x2F => Some(Self::MemcpyAsyncD2H),
            // Stream Management
            0x30 => Some(Self::StreamCreate),
            0x31 => Some(Self::StreamDestroy),
            0x32 => Some(Self::StreamQuery),
            0x33 => Some(Self::StreamWaitEvent),
            0x34 => Some(Self::StreamCreateWithPriority),
            0x35 => Some(Self::StreamGetPriority),
            0x36 => Some(Self::StreamCreateNonBlocking),
            0x37 => Some(Self::StreamAddCallback),
            // Event Management
            0x40 => Some(Self::EventCreate),
            0x41 => Some(Self::EventDestroy),
            0x42 => Some(Self::EventRecord),
            0x43 => Some(Self::EventSynchronize),
            0x44 => Some(Self::EventQuery),
            0x45 => Some(Self::EventElapsed),
            0x46 => Some(Self::EventCreateWithFlags),
            0x47 => Some(Self::EventRecordWithFlags),
            // Device Management
            0x50 => Some(Self::GetDevice),
            0x51 => Some(Self::SetDevice),
            0x52 => Some(Self::GetDeviceCount),
            0x53 => Some(Self::GetDeviceProperty),
            0x54 => Some(Self::GetMemoryInfo),
            0x55 => Some(Self::CanAccessPeer),
            0x56 => Some(Self::EnablePeerAccess),
            0x57 => Some(Self::DisablePeerAccess),
            0x58 => Some(Self::DeviceReset),
            0x59 => Some(Self::SetDeviceFlags),
            // Unified/Managed Memory
            0x60 => Some(Self::MallocManaged),
            0x61 => Some(Self::MemAdvise),
            0x62 => Some(Self::PrefetchAsync),
            0x63 => Some(Self::MemGetAttribute),
            // Graph API
            0x70 => Some(Self::GraphCreate),
            0x71 => Some(Self::GraphBeginCapture),
            0x72 => Some(Self::GraphEndCapture),
            0x73 => Some(Self::GraphInstantiate),
            0x74 => Some(Self::GraphLaunch),
            0x75 => Some(Self::GraphDestroy),
            0x76 => Some(Self::GraphExecDestroy),
            0x77 => Some(Self::GraphExecUpdate),
            // Profiling
            0x80 => Some(Self::ProfileRangeStart),
            0x81 => Some(Self::ProfileRangeEnd),
            0x82 => Some(Self::ProfileMarkerPush),
            0x83 => Some(Self::ProfileMarkerPop),
            // Device Enumeration
            0x90 => Some(Self::EnumerateCuda),
            0x91 => Some(Self::EnumerateMetal),
            0x92 => Some(Self::EnumerateRocm),
            0x93 => Some(Self::EnumerateVulkan),
            // Thread Intrinsics
            0xA0 => Some(Self::ThreadIdX),
            0xA1 => Some(Self::ThreadIdY),
            0xA2 => Some(Self::ThreadIdZ),
            0xA3 => Some(Self::BlockIdX),
            0xA4 => Some(Self::BlockIdY),
            0xA5 => Some(Self::BlockIdZ),
            0xA6 => Some(Self::BlockDimX),
            0xA7 => Some(Self::BlockDimY),
            0xA8 => Some(Self::BlockDimZ),
            0xA9 => Some(Self::GridDimX),
            0xAA => Some(Self::GridDimY),
            0xAB => Some(Self::GridDimZ),
            0xAC => Some(Self::SyncThreads),
            0xAD => Some(Self::SyncWarp),
            0xAE => Some(Self::WarpSize),
            0xAF => Some(Self::LinearThreadId),
            // Shared Memory Operations
            0xB0 => Some(Self::SharedMemAlloc),
            0xB1 => Some(Self::SharedMemLoadI64),
            0xB2 => Some(Self::SharedMemStoreI64),
            0xB3 => Some(Self::SharedMemLoadF64),
            0xB4 => Some(Self::SharedMemStoreF64),
            0xB5 => Some(Self::SharedMemAtomicAddI64),
            0xB6 => Some(Self::SharedMemAtomicAddF64),
            0xB7 => Some(Self::SharedMemAtomicCasI64),
            0xB8 => Some(Self::SharedMemAtomicMaxI64),
            0xB9 => Some(Self::SharedMemAtomicMinI64),
            0xBA => Some(Self::SharedMemLoadU32),
            0xBB => Some(Self::SharedMemStoreU32),
            _ => None,
        }
    }

    /// Returns the byte value of this GPU sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `requires_stream` / `is_sync` / `allocates` / `deallocates`.
    /// Adding a new variant requires exactly one entry here;
    /// sibling accessors are `#[inline]` projections through this
    /// method's return value.
    pub const fn meta(self) -> GpuOpMeta {
        use GpuCategory::{
            DeviceEnumeration, DeviceManagement, EventManagement, GraphApi, KernelExecution,
            MemoryOperations, Profiling, SharedMemory, StreamManagement, Synchronization,
            ThreadIntrinsics, UnifiedMemory,
        };

        // Field order: mnemonic, category, requires_stream, is_sync,
        // allocates, deallocates.  Single-line entries keep drift
        // between sibling rows obvious.
        macro_rules! m {
            ($mn:expr, $cat:ident,
             stream=$stream:literal, sync=$sync:literal,
             alloc=$alloc:literal, dealloc=$dealloc:literal $(,)?) => {
                GpuOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    requires_stream: $stream,
                    is_sync: $sync,
                    allocates: $alloc,
                    deallocates: $dealloc,
                }
            };
        }

        match self {
            // ===== Kernel Execution (0x00-0x0F) =====
            Self::Launch                  => m!("GPU_LAUNCH",              KernelExecution,  stream=true,  sync=false, alloc=false, dealloc=false),
            Self::LaunchCooperative       => m!("GPU_LAUNCH_COOP",         KernelExecution,  stream=true,  sync=false, alloc=false, dealloc=false),
            Self::LaunchMultiDevice       => m!("GPU_LAUNCH_MULTI",        KernelExecution,  stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Synchronization (0x10-0x1F) =====
            // QueryStream is a *non-blocking* status read — it sits
            // in the synchronization band but is not itself a sync.
            Self::SyncStream              => m!("GPU_SYNC_STREAM",         Synchronization,  stream=false, sync=true,  alloc=false, dealloc=false),
            Self::SyncDevice              => m!("GPU_SYNC_DEVICE",         Synchronization,  stream=false, sync=true,  alloc=false, dealloc=false),
            Self::SyncEvent               => m!("GPU_SYNC_EVENT",          Synchronization,  stream=false, sync=true,  alloc=false, dealloc=false),
            Self::QueryStream             => m!("GPU_QUERY_STREAM",        Synchronization,  stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Memory Operations (0x20-0x2F) =====
            // Closes the legacy requires_stream undercount on the
            // explicitly-named `*Async*` H2D/D2H variants.
            Self::Memcpy                  => m!("GPU_MEMCPY",              MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::MemcpyAsync             => m!("GPU_MEMCPY_ASYNC",        MemoryOperations, stream=true,  sync=false, alloc=false, dealloc=false),
            Self::Alloc                   => m!("GPU_ALLOC",               MemoryOperations, stream=false, sync=false, alloc=true,  dealloc=false),
            Self::Free                    => m!("GPU_FREE",                MemoryOperations, stream=false, sync=false, alloc=false, dealloc=true),
            Self::PinMemory               => m!("GPU_PIN",                 MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::UnpinMemory             => m!("GPU_UNPIN",               MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::Prefetch                => m!("GPU_PREFETCH",            MemoryOperations, stream=true,  sync=false, alloc=false, dealloc=false),
            Self::Memset                  => m!("GPU_MEMSET",              MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::MemsetAsync             => m!("GPU_MEMSET_ASYNC",        MemoryOperations, stream=true,  sync=false, alloc=false, dealloc=false),
            Self::Memcpy2D                => m!("GPU_MEMCPY_2D",           MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::Memcpy2DAsync           => m!("GPU_MEMCPY_2D_ASYNC",     MemoryOperations, stream=true,  sync=false, alloc=false, dealloc=false),
            Self::MemcpyH2D               => m!("GPU_MEMCPY_H2D",          MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::MemcpyD2H               => m!("GPU_MEMCPY_D2H",          MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::MemcpyD2D               => m!("GPU_MEMCPY_D2D",          MemoryOperations, stream=false, sync=false, alloc=false, dealloc=false),
            Self::MemcpyAsyncH2D          => m!("GPU_MEMCPY_ASYNC_H2D",    MemoryOperations, stream=true,  sync=false, alloc=false, dealloc=false),
            Self::MemcpyAsyncD2H          => m!("GPU_MEMCPY_ASYNC_D2H",    MemoryOperations, stream=true,  sync=false, alloc=false, dealloc=false),

            // ===== Stream Management (0x30-0x3F) =====
            Self::StreamCreate            => m!("GPU_STREAM_CREATE",       StreamManagement, stream=false, sync=false, alloc=true,  dealloc=false),
            Self::StreamDestroy           => m!("GPU_STREAM_DESTROY",      StreamManagement, stream=false, sync=false, alloc=false, dealloc=true),
            Self::StreamQuery             => m!("GPU_STREAM_QUERY",        StreamManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::StreamWaitEvent         => m!("GPU_STREAM_WAIT_EVENT",   StreamManagement, stream=true,  sync=false, alloc=false, dealloc=false),
            Self::StreamCreateWithPriority=> m!("GPU_STREAM_CREATE_PRIO",  StreamManagement, stream=false, sync=false, alloc=true,  dealloc=false),
            Self::StreamGetPriority       => m!("GPU_STREAM_GET_PRIO",     StreamManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::StreamCreateNonBlocking => m!("GPU_STREAM_CREATE_NB",    StreamManagement, stream=false, sync=false, alloc=true,  dealloc=false),
            Self::StreamAddCallback       => m!("GPU_STREAM_CALLBACK",     StreamManagement, stream=true,  sync=false, alloc=false, dealloc=false),

            // ===== Event Management (0x40-0x4F) =====
            Self::EventCreate             => m!("GPU_EVENT_CREATE",        EventManagement,  stream=false, sync=false, alloc=true,  dealloc=false),
            Self::EventDestroy            => m!("GPU_EVENT_DESTROY",       EventManagement,  stream=false, sync=false, alloc=false, dealloc=true),
            Self::EventRecord             => m!("GPU_EVENT_RECORD",        EventManagement,  stream=true,  sync=false, alloc=false, dealloc=false),
            Self::EventSynchronize        => m!("GPU_EVENT_SYNC",          EventManagement,  stream=false, sync=true,  alloc=false, dealloc=false),
            Self::EventQuery              => m!("GPU_EVENT_QUERY",         EventManagement,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::EventElapsed            => m!("GPU_EVENT_ELAPSED",       EventManagement,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::EventCreateWithFlags    => m!("GPU_EVENT_CREATE_F",      EventManagement,  stream=false, sync=false, alloc=true,  dealloc=false),
            Self::EventRecordWithFlags    => m!("GPU_EVENT_RECORD_F",      EventManagement,  stream=true,  sync=false, alloc=false, dealloc=false),

            // ===== Device Management (0x50-0x5F) =====
            Self::GetDevice               => m!("GPU_GET_DEVICE",          DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::SetDevice               => m!("GPU_SET_DEVICE",          DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::GetDeviceCount          => m!("GPU_DEVICE_COUNT",        DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::GetDeviceProperty       => m!("GPU_DEVICE_PROP",         DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::GetMemoryInfo           => m!("GPU_MEM_INFO",            DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::CanAccessPeer           => m!("GPU_CAN_PEER",            DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::EnablePeerAccess        => m!("GPU_ENABLE_PEER",         DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::DisablePeerAccess       => m!("GPU_DISABLE_PEER",        DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::DeviceReset             => m!("GPU_DEVICE_RESET",        DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),
            Self::SetDeviceFlags          => m!("GPU_SET_FLAGS",           DeviceManagement, stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Unified/Managed Memory (0x60-0x6F) =====
            Self::MallocManaged           => m!("GPU_MALLOC_MANAGED",      UnifiedMemory,    stream=false, sync=false, alloc=true,  dealloc=false),
            Self::MemAdvise               => m!("GPU_MEM_ADVISE",          UnifiedMemory,    stream=false, sync=false, alloc=false, dealloc=false),
            Self::PrefetchAsync           => m!("GPU_PREFETCH_ASYNC",      UnifiedMemory,    stream=true,  sync=false, alloc=false, dealloc=false),
            Self::MemGetAttribute         => m!("GPU_MEM_ATTR",            UnifiedMemory,    stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Graph API (0x70-0x7F) =====
            Self::GraphCreate             => m!("GPU_GRAPH_CREATE",        GraphApi,         stream=false, sync=false, alloc=true,  dealloc=false),
            Self::GraphBeginCapture       => m!("GPU_GRAPH_BEGIN",         GraphApi,         stream=true,  sync=false, alloc=false, dealloc=false),
            Self::GraphEndCapture         => m!("GPU_GRAPH_END",           GraphApi,         stream=true,  sync=false, alloc=false, dealloc=false),
            Self::GraphInstantiate        => m!("GPU_GRAPH_INST",          GraphApi,         stream=false, sync=false, alloc=true,  dealloc=false),
            Self::GraphLaunch             => m!("GPU_GRAPH_LAUNCH",        GraphApi,         stream=true,  sync=false, alloc=false, dealloc=false),
            Self::GraphDestroy            => m!("GPU_GRAPH_DESTROY",       GraphApi,         stream=false, sync=false, alloc=false, dealloc=true),
            Self::GraphExecDestroy        => m!("GPU_GRAPH_EXEC_DESTROY",  GraphApi,         stream=false, sync=false, alloc=false, dealloc=true),
            Self::GraphExecUpdate         => m!("GPU_GRAPH_EXEC_UPDATE",   GraphApi,         stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Profiling (0x80-0x8F) =====
            Self::ProfileRangeStart       => m!("GPU_PROF_START",          Profiling,        stream=false, sync=false, alloc=false, dealloc=false),
            Self::ProfileRangeEnd         => m!("GPU_PROF_END",            Profiling,        stream=false, sync=false, alloc=false, dealloc=false),
            Self::ProfileMarkerPush       => m!("GPU_MARKER_PUSH",         Profiling,        stream=false, sync=false, alloc=false, dealloc=false),
            Self::ProfileMarkerPop        => m!("GPU_MARKER_POP",          Profiling,        stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Device Enumeration (0x90-0x9F) =====
            Self::EnumerateCuda           => m!("GPU_ENUM_CUDA",           DeviceEnumeration, stream=false, sync=false, alloc=false, dealloc=false),
            Self::EnumerateMetal          => m!("GPU_ENUM_METAL",          DeviceEnumeration, stream=false, sync=false, alloc=false, dealloc=false),
            Self::EnumerateRocm           => m!("GPU_ENUM_ROCM",           DeviceEnumeration, stream=false, sync=false, alloc=false, dealloc=false),
            Self::EnumerateVulkan         => m!("GPU_ENUM_VULKAN",         DeviceEnumeration, stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Thread Intrinsics (0xA0-0xAF) =====
            Self::ThreadIdX               => m!("GPU_THREAD_ID_X",         ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::ThreadIdY               => m!("GPU_THREAD_ID_Y",         ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::ThreadIdZ               => m!("GPU_THREAD_ID_Z",         ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::BlockIdX                => m!("GPU_BLOCK_ID_X",          ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::BlockIdY                => m!("GPU_BLOCK_ID_Y",          ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::BlockIdZ                => m!("GPU_BLOCK_ID_Z",          ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::BlockDimX               => m!("GPU_BLOCK_DIM_X",         ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::BlockDimY               => m!("GPU_BLOCK_DIM_Y",         ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::BlockDimZ               => m!("GPU_BLOCK_DIM_Z",         ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::GridDimX                => m!("GPU_GRID_DIM_X",          ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::GridDimY                => m!("GPU_GRID_DIM_Y",          ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::GridDimZ                => m!("GPU_GRID_DIM_Z",          ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            // SyncThreads / SyncWarp are block / warp-level barriers
            // — `is_sync=true` matches the legacy intent (thread
            // group blocks), even though `is_sync` historically only
            // covered the host-side `SyncStream/Device/Event` set.
            // Keep the legacy interpretation: only host-side syncs
            // are flagged; thread-level barriers carry their own
            // semantics (no-op on CPU fallback).
            Self::SyncThreads             => m!("GPU_SYNC_THREADS",        ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::SyncWarp                => m!("GPU_SYNC_WARP",           ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::WarpSize                => m!("GPU_WARP_SIZE",           ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),
            Self::LinearThreadId          => m!("GPU_LINEAR_THREAD_ID",    ThreadIntrinsics,  stream=false, sync=false, alloc=false, dealloc=false),

            // ===== Shared Memory Operations (0xB0-0xBF) =====
            Self::SharedMemAlloc          => m!("GPU_SMEM_ALLOC",          SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemLoadI64        => m!("GPU_SMEM_LOAD_I64",       SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemStoreI64       => m!("GPU_SMEM_STORE_I64",      SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemLoadF64        => m!("GPU_SMEM_LOAD_F64",       SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemStoreF64       => m!("GPU_SMEM_STORE_F64",      SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemAtomicAddI64   => m!("GPU_SMEM_ATOMIC_ADD_I64", SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemAtomicAddF64   => m!("GPU_SMEM_ATOMIC_ADD_F64", SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemAtomicCasI64   => m!("GPU_SMEM_ATOMIC_CAS_I64", SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemAtomicMaxI64   => m!("GPU_SMEM_ATOMIC_MAX_I64", SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemAtomicMinI64   => m!("GPU_SMEM_ATOMIC_MIN_I64", SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemLoadU32        => m!("GPU_SMEM_LOAD_U32",       SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
            Self::SharedMemStoreU32       => m!("GPU_SMEM_STORE_U32",      SharedMemory,      stream=false, sync=false, alloc=false, dealloc=false),
        }
    }

    /// Returns the mnemonic string for this GPU sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category of this GPU sub-opcode.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this operation requires a stream.
    #[inline]
    pub fn requires_stream(self) -> bool {
        self.meta().requires_stream
    }

    /// Returns true if this operation is a synchronization operation.
    #[inline]
    pub fn is_sync(self) -> bool {
        self.meta().is_sync
    }

    /// Returns true if this operation allocates resources.
    #[inline]
    pub fn allocates(self) -> bool {
        self.meta().allocates
    }

    /// Returns true if this operation frees resources.
    #[inline]
    pub fn deallocates(self) -> bool {
        self.meta().deallocates
    }
}

// ============================================================================
// Tensor Extended Sub-Opcodes
// ============================================================================

/// Tensor extended sub-opcodes for use with `TensorExtended` (0xFC) prefix.
///
/// This provides an extensible tensor instruction set for advanced operations:
/// - Pooling operations (max, avg, adaptive)
/// - Linear algebra decompositions (QR, SVD, LU, Cholesky)
/// - Eigenvalue/eigenvector computation
/// - Linear system solvers (general, least squares)
/// - Advanced indexing (gather, scatter, permute)
/// - Reduction variants (argmin)
///
/// # Encoding
///
/// ```text
/// [0xFC] [sub_opcode:u8] [operands...]
/// ```
///
/// # Example
///
/// ```text
/// // Pooling operation
/// TensorExtended Pool dst:r0, src:r1, op:max, kernel:[2,2], stride:[2,2], pad:[0,0]
///
/// // QR decomposition
/// TensorExtended QR q:r0, r:r1, src:r2, mode:reduced
///
/// // General linear solve
/// TensorExtended Solve dst:r0, a:r1, b:r2
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorSubOpcode {
    // ========================================================================
    // Pooling Operations (0x00-0x0F)
    // ========================================================================
    /// Pooling operation (max, avg, sum, adaptive).
    ///
    /// Format: `op:u8, dst:reg, src:reg, kernel_size:vec, stride:vec, padding:vec`
    Pool = 0x00,

    // ========================================================================
    // Register-based Tensor Operations (0x0D-0x0F, 0x13-0x1B)
    // These handle intrinsic calls where all arguments are registers.
    // Values 0x01-0x09 are RESERVED for TensorExtSubOpcode fallthrough.
    // ========================================================================
    /// Create zero tensor from register args.
    ///
    /// Format: `dst:reg, shape_reg:reg, dtype_reg:reg`
    NewFromArgs = 0x0D,

    /// Fill tensor from register args.
    ///
    /// Format: `dst:reg, shape_reg:reg, value_reg:reg, dtype_reg:reg`
    FillFromArgs = 0x0E,

    /// Create tensor from data+shape registers.
    ///
    /// Format: `dst:reg, data_reg:reg, shape_reg:reg, dtype_reg:reg`
    FromSliceArgs = 0x0F,

    // ========================================================================
    // Reduction Variants (0x10-0x1F)
    // ========================================================================
    /// Argmin along axis.
    ///
    /// Format: `dst:reg, src:reg, axis:i8, keepdim:bool`
    Argmin = 0x10,

    /// Nansum (sum ignoring NaN values).
    ///
    /// Format: `dst:reg, src:reg, axis:i8, keepdim:bool`
    Nansum = 0x11,

    /// Nanmean (mean ignoring NaN values).
    ///
    /// Format: `dst:reg, src:reg, axis:i8, keepdim:bool`
    Nanmean = 0x12,

    /// Element-wise binary op from register args.
    ///
    /// Format: `dst:reg, a_reg:reg, b_reg:reg, op_reg:reg`
    BinopFromArgs = 0x13,

    /// Element-wise unary op from register args.
    ///
    /// Format: `dst:reg, src_reg:reg, op_reg:reg`
    UnopFromArgs = 0x14,

    /// Matrix multiply from register args.
    ///
    /// Format: `dst:reg, a_reg:reg, b_reg:reg`
    MatmulFromArgs = 0x15,

    /// Reduce from register args.
    ///
    /// Format: `dst:reg, src_reg:reg, op_reg:reg, axis_reg:reg`
    ReduceFromArgs = 0x16,

    /// Reshape from register args.
    ///
    /// Format: `dst:reg, src_reg:reg, shape_reg:reg`
    ReshapeFromArgs = 0x17,

    /// Transpose from register args.
    ///
    /// Format: `dst:reg, src_reg:reg`
    TransposeFromArgs = 0x18,

    /// Slice from register args.
    ///
    /// Format: `dst:reg, src_reg:reg, ranges_reg:reg`
    SliceFromArgs = 0x19,

    /// Get element at flat index from register args.
    ///
    /// Format: `dst:reg, src_reg:reg, index_reg:reg`
    GetElementFromArgs = 0x1A,

    /// Set element at flat index from register args.
    ///
    /// Format: `dst:reg, src_reg:reg, index_reg:reg, value_reg:reg`
    SetElementFromArgs = 0x1B,

    // ========================================================================
    // Advanced Indexing (0x20-0x2F)
    // ========================================================================
    /// Gather elements along axis using indices.
    ///
    /// Format: `dst:reg, src:reg, index:reg, axis:i8`
    Gather = 0x20,

    /// General axis permutation.
    ///
    /// Format: `dst:reg, src:reg, axes:vec<u8>`
    Permute = 0x21,

    /// Flip tensor along axes.
    ///
    /// Format: `dst:reg, src:reg, axes:vec<u8>`
    Flip = 0x22,

    /// Roll tensor along axis.
    ///
    /// Format: `dst:reg, src:reg, shift:i32, axis:i8`
    Roll = 0x23,

    /// Read a U64 or nonnegative I64 entry from a rank-one index tensor.
    /// Format: `dst:reg, src:reg, index:reg`.
    IndexValue = 0x24,

    /// Read a property of a kernel-issued tensor header.
    /// Encoding: destination, field byte, tensor and optional axis register.
    StorageGeometry = 0x25,

    /// Pack a trailing pair of F64 lanes as each Complex128 element: destination, source.
    Complex128FromComponents = 0x26,
    /// Append the real and imaginary lanes of Complex128 elements: destination, source.
    Complex128Components = 0x27,

    // ========================================================================
    // Linear System Solvers (0x30-0x3F)
    // ========================================================================
    /// General linear system solve: A @ x = B.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    /// Solves for x given A and B matrices.
    Solve = 0x30,

    /// Least squares solve: minimize ||A @ x - B||.
    ///
    /// Format: `x:reg, residuals:reg, rank:reg, s:reg, a:reg, b:reg, rcond:f64`
    Lstsq = 0x31,

    /// Triangular solve with custom options.
    ///
    /// Format: `dst:reg, a:reg, b:reg, upper:bool, trans:bool, unit_diag:bool`
    TriSolve = 0x32,

    // ========================================================================
    // Matrix Decompositions (0x40-0x5F)
    // ========================================================================
    /// QR decomposition.
    ///
    /// Format: `q:reg, r:reg, src:reg, mode:u8`
    /// Mode: 0=reduced, 1=complete, 2=r_only
    QR = 0x40,

    /// Singular Value Decomposition.
    ///
    /// Format: `u:reg, s:reg, vh:reg, src:reg, full_matrices:bool, compute_uv:bool`
    SVD = 0x41,

    /// LU decomposition with pivoting.
    ///
    /// Format: `p:reg, l:reg, u:reg, src:reg`
    LU = 0x42,

    /// Eigenvalue decomposition (general).
    ///
    /// Format: `eigenvalues:reg, eigenvectors:reg, src:reg, compute_v:bool`
    Eig = 0x43,

    /// Symmetric/Hermitian eigenvalue decomposition.
    ///
    /// Format: `eigenvalues:reg, eigenvectors:reg, src:reg, upper:bool`
    EigSymmetric = 0x44,

    /// Schur decomposition.
    ///
    /// Format: `t:reg, z:reg, src:reg`
    Schur = 0x45,

    // ========================================================================
    // Matrix Properties (0x60-0x6F)
    // ========================================================================
    /// Matrix determinant.
    ///
    /// Format: `dst:reg, src:reg`
    Det = 0x60,

    /// Matrix rank.
    ///
    /// Format: `dst:reg, src:reg, tol:f64`
    Rank = 0x61,

    /// Matrix condition number.
    ///
    /// Format: `dst:reg, src:reg, p:u8`
    /// p: 1=1-norm, 2=2-norm (default), -1=inf-norm
    Cond = 0x62,

    /// Matrix trace.
    ///
    /// Format: `dst:reg, src:reg`
    Trace = 0x63,

    /// Matrix norm.
    ///
    /// Format: `dst:reg, src:reg, ord:i8`
    /// ord: -2=min singular, -1=min row sum, 0=Frobenius, 1=max row sum, 2=max singular
    Norm = 0x64,

    // ========================================================================
    // Advanced Operations (0x70-0x7F)
    // ========================================================================
    /// Kronecker product.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    Kron = 0x70,

    /// Cross product.
    ///
    /// Format: `dst:reg, a:reg, b:reg, axis:i8`
    Cross = 0x71,

    /// Tensor contraction.
    ///
    /// Format: `dst:reg, a:reg, b:reg, axes_a:vec, axes_b:vec`
    Contract = 0x72,

    /// Matrix power.
    ///
    /// Format: `dst:reg, src:reg, n:i32`
    MatrixPower = 0x73,

    /// Matrix exponential.
    ///
    /// Format: `dst:reg, src:reg`
    Expm = 0x74,

    /// Matrix logarithm.
    ///
    /// Format: `dst:reg, src:reg`
    Logm = 0x75,

    /// Matrix inverse.
    ///
    /// Format: `dst:reg, src:reg`
    Inverse = 0x76,

    /// Real FFT (real-to-complex).
    ///
    /// Format: `dst:reg, src:reg, n:u32`
    Rfft = 0x77,

    /// Inverse real FFT (complex-to-real).
    ///
    /// Format: `dst:reg, src:reg, n:u32`
    Irfft = 0x78,

    /// Complex multiplication.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ComplexMul = 0x79,

    /// Complex power.
    ///
    /// Format: `dst:reg, base:reg, exp:reg`
    ComplexPow = 0x7A,

    /// Parallel associative scan (SSM).
    ///
    /// Format: `dst:reg, op:u8, init:reg, elements:reg, dim:i8`
    SsmScan = 0x7B,

    /// Uniform random tensor.
    ///
    /// Format: `dst:reg, shape_len:u8, shape..., low:reg, high:reg`
    Uniform = 0x7C,

    /// Bincount (histogram binning).
    ///
    /// Format: `dst:reg, indices:reg, num_bins:u32`
    Bincount = 0x7D,

    /// N-dimensional gather.
    ///
    /// Format: `dst:reg, src:reg, indices:reg`
    GatherNd = 0x7E,

    /// Integer range tensor.
    ///
    /// Format: `dst:reg, start:reg, end:reg, step:reg`
    ArangeUsize = 0x7F,

    // ========================================================================
    // Extended Tensor Operations (0x80-0x8F)
    // ========================================================================
    /// Repeat tensor along new dimension.
    ///
    /// Format: `dst:reg, src:reg, times:u32`
    Repeat = 0x80,

    /// Element-wise hyperbolic tangent.
    ///
    /// Format: `dst:reg, src:reg`
    Tanh = 0x81,

    // 0x82 is permanently reserved. See RETIRED_TENSOR_SUM_SUB_OP.

    /// Create tensor from array.
    ///
    /// Format: `dst:reg, len:u32, values...`
    FromArray = 0x83,

    /// Check if in training mode.
    ///
    /// Format: `dst:reg`
    IsTraining = 0x84,

    /// Random float in [0, 1).
    ///
    /// Format: `dst:reg`
    RandomFloat01 = 0x85,

    /// Select elements from tensor using boolean mask.
    ///
    /// Format: `dst:reg, src:reg, mask:reg`
    MaskedSelect = 0x86,

    /// Leaky ReLU activation.
    ///
    /// Format: `dst:reg, src:reg, negative_slope:reg`
    LeakyRelu = 0x87,

    /// Extract diagonal from tensor or create diagonal tensor.
    ///
    /// Format: `dst:reg, src:reg, offset:i32`
    Diag = 0x88,

    /// Upper triangular matrix.
    ///
    /// Format: `dst:reg, src:reg, diagonal:i32`
    Triu = 0x89,

    /// Lower triangular matrix.
    ///
    /// Format: `dst:reg, src:reg, diagonal:i32`
    Tril = 0x8A,

    /// Indices of non-zero elements.
    ///
    /// Format: `dst:reg, src:reg`
    Nonzero = 0x8B,

    /// One-hot encoding.
    ///
    /// Format: `dst:reg, indices:reg, num_classes:u32`
    OneHot = 0x8C,

    /// Split tensor into chunks.
    ///
    /// Format: `dst:reg, src:reg, num_chunks:u32, dim:i8`
    Split = 0x8D,

    /// Split tensor at a specific index.
    ///
    /// Format: `dst_a:reg, dst_b:reg, src:reg, index:u32, dim:i8`
    SplitAt = 0x8E,

    /// Get scalar value from tensor at index.
    ///
    /// Format: `dst:reg, src:reg, indices:reg`
    GetScalar = 0x8F,

    // ========================================================================
    // Tokenizer Operations (0x90-0x9F)
    // ========================================================================
    /// Load BPE tokenizer from files.
    ///
    /// Format: `dst:reg, vocab_path:reg, merges_path:reg`
    TokenizerLoadBpe = 0x90,

    /// Load pretrained tokenizer by model name.
    ///
    /// Format: `dst:reg, model_name:reg`
    TokenizerLoadPretrained = 0x91,

    /// Encode text to tokens.
    ///
    /// Format: `dst:reg, tokenizer:reg, text:reg`
    TokenizerEncode = 0x92,

    /// Decode tokens to text.
    ///
    /// Format: `dst:reg, tokenizer:reg, tokens:reg`
    TokenizerDecode = 0x93,

    /// Load SentencePiece model.
    ///
    /// Format: `dst:reg, model_path:reg`
    TokenizerLoadSpm = 0x94,

    /// Encode with SentencePiece.
    ///
    /// Format: `dst:reg, tokenizer:reg, text:reg`
    TokenizerSpmEncode = 0x95,

    /// Decode with SentencePiece.
    ///
    /// Format: `dst:reg, tokenizer:reg, tokens:reg`
    TokenizerSpmDecode = 0x96,

    // ========================================================================
    // Sampling Operations (0xA0-0xAF)
    // ========================================================================
    /// Top-p (nucleus) sampling.
    ///
    /// Format: `dst:reg, logits:reg, p:reg`
    SampleTopP = 0xA0,

    /// Temperature sampling.
    ///
    /// Format: `dst:reg, logits:reg, temperature:reg`
    SampleTemperature = 0xA1,

    /// Paged attention for KV cache.
    ///
    /// Format: `dst:reg, q:reg, kv_cache:reg, block_table:reg, context_len:reg`
    PagedAttention = 0xA2,

    // ========================================================================
    // Inference Utility Operations (0xB0-0xBF)
    // ========================================================================
    /// Parse tool call from action string.
    ///
    /// Format: `dst:reg, action:reg`
    ParseToolCall = 0xB0,

    /// Format value for display.
    ///
    /// Format: `dst:reg, value:reg`
    FormatValue = 0xB1,

    /// Create tensor from USize slice.
    ///
    /// Format: `dst:reg, values:reg`
    TensorFromSliceUsize = 0xB2,

    /// Quantized matrix multiplication.
    ///
    /// Format: `dst:reg, input:reg, weight:reg, scale:reg, zero_point:reg`
    QuantizedMatmul = 0xB3,

    /// Tensor norm.
    ///
    /// Format: `dst:reg, x:reg`
    TensorNorm = 0xB4,

    /// Generate unique request ID.
    ///
    /// Format: `dst:reg`
    GenerateRequestId = 0xB5,

    /// Convert JSON schema to JSON.
    ///
    /// Format: `dst:reg, schema:reg`
    JsonSchemaToJson = 0xB6,

    /// Convert function schema to JSON.
    ///
    /// Format: `dst:reg, schema:reg`
    FunctionSchemaToJson = 0xB7,

    /// Parse function calls from response.
    ///
    /// Format: `dst:reg, response:reg`
    ParseFunctionCalls = 0xB8,

    /// Batch normalization.
    ///
    /// Format: `dst:reg, src:reg, running_mean:reg, running_var:reg, weight:reg, bias:reg`
    ///
    /// Placed at `0xB9` (relocated from `0xFF`) so `0xFF` remains exclusively
    /// reserved as [`TENSOR_EXT_ESCAPE_SUB_OP`] for `TensorExtSubOpcode`
    /// escape envelopes without colliding with `BatchNorm` operands.
    BatchNorm = 0xB9,

    // ========================================================================
    // Distributed/Collective Operations (0xC0-0xCF)
    // ========================================================================
    /// All-reduce: reduce tensor across all ranks and distribute result.
    ///
    /// Format: `dst:reg, tensor:reg, group:reg, op:u8`
    /// Op: 0=Sum, 1=Mean, 2=Max, 3=Min, 4=Prod
    AllReduce = 0xC0,

    /// All-gather: gather tensors from all ranks to all ranks.
    ///
    /// Format: `dst:reg, tensor:reg, group:reg`
    AllGather = 0xC1,

    /// Broadcast: send tensor from src rank to all ranks.
    ///
    /// Format: `dst:reg, tensor:reg, src:reg, group:reg`
    Broadcast = 0xC2,

    /// Reduce-scatter: reduce then scatter result.
    ///
    /// Format: `dst:reg, tensor:reg, group:reg, op:u8`
    ReduceScatter = 0xC3,

    /// Barrier: synchronize all ranks.
    ///
    /// Format: `group:reg`
    Barrier = 0xC4,

    /// Pmap parallel sum collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapPsum = 0xC5,

    /// Pmap parallel mean collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapPmean = 0xC6,

    /// Pmap parallel max collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapPmax = 0xC7,

    /// Pmap all-gather collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapAllGather = 0xC8,

    /// Vmap transformation.
    ///
    /// Format: `dst:reg, func:reg, in_axes:reg, out_axes:reg`
    VmapTransform = 0xC9,

    /// Pmap transformation.
    ///
    /// Format: `dst:reg, func:reg, axis_name:reg, in_axes:reg, out_axes:reg`
    PmapTransform = 0xCA,

    // ========================================================================
    // Process Group Operations (0xCB-0xCD)
    // ========================================================================
    /// Get the world process group (all ranks).
    ///
    /// Format: `dst:reg`
    /// Returns a handle to the default process group containing all ranks.
    DistWorldGroup = 0xCB,

    /// Create a new process group from a subset of ranks.
    ///
    /// Format: `dst:reg, ranks:reg`
    /// ranks: List of rank IDs to include in the new group.
    DistNewGroup = 0xCC,

    /// Get the rank of the current process in a group.
    ///
    /// Format: `dst:reg, group:reg`
    /// Returns the local rank ID within the specified group.
    DistGetRank = 0xCD,

    // ========================================================================
    // Point-to-Point Operations (0xCE-0xCF)
    // ========================================================================
    /// Send tensor to a specific rank.
    ///
    /// Format: `tensor:reg, dst_rank:reg, group:reg`
    /// Blocking send operation.
    P2PSend = 0xCE,

    /// Receive tensor from a specific rank.
    ///
    /// Format: `dst:reg, src_rank:reg, group:reg`
    /// Blocking receive operation.
    P2PRecv = 0xCF,

    // ========================================================================
    // Additional Collective Operations (0xD0-0xD1)
    // ========================================================================
    /// Collective gather: collect tensors from all ranks to one rank.
    ///
    /// Format: `dst:reg, tensor:reg, dst_rank:reg, group:reg`
    /// Only dst_rank receives the gathered result.
    CollectiveGather = 0xD0,

    /// Collective scatter: distribute tensor chunks from one rank to all ranks.
    ///
    /// Format: `dst:reg, tensor:reg, src_rank:reg, group:reg`
    /// Only src_rank provides the tensor to scatter.
    CollectiveScatter = 0xD1,

    // ========================================================================
    // Gradient Operations (0xD2-0xD5)
    // ========================================================================
    /// Bucket gradients for communication efficiency.
    ///
    /// Format: `dst:reg, gradients:reg, bucket_size:reg`
    /// Groups small gradients into larger communication buckets.
    BucketGradients = 0xD2,

    /// Get gradient from a parameter.
    ///
    /// Format: `dst:reg, param:reg`
    /// Returns the accumulated gradient for the parameter.
    GetGrad = 0xD3,

    /// Set gradient on a parameter.
    ///
    /// Format: `param:reg, grad:reg`
    /// Sets or accumulates gradient on the parameter.
    SetGrad = 0xD4,

    /// Execute backward pass on a module.
    ///
    /// Format: `dst:reg, module:reg, grad_output:reg`
    /// Returns gradients for module inputs.
    ModuleBackward = 0xD5,

    // ========================================================================
    // Actor Mesh Operations (0xD6-0xD7)
    // ========================================================================
    /// Select actors from a mesh by coordinates.
    ///
    /// Format: `dst:reg, mesh:reg, coords:reg`
    /// Returns a submesh or actor set from the mesh.
    MeshSelect = 0xD6,

    /// Create a new actor ID.
    ///
    /// Format: `dst:reg`
    /// Generates a unique actor identifier.
    ActorNewId = 0xD7,

    // ========================================================================
    // RDMA Operations (0xD8-0xDB)
    // ========================================================================
    /// Create an RDMA reference to a tensor.
    ///
    /// Format: `dst:reg, tensor:reg, actor_id:reg`
    /// Returns a remote-accessible reference.
    RdmaCreateRef = 0xD8,

    /// Fetch tensor data via RDMA.
    ///
    /// Format: `dst:reg, rdma_ref:reg`
    /// Zero-copy read from remote memory.
    RdmaFetch = 0xD9,

    /// Write tensor data via RDMA.
    ///
    /// Format: `dst:reg, rdma_ref:reg, tensor:reg` (unit result)
    /// Zero-copy write to remote memory.
    RdmaWrite = 0xDA,

    /// Check if RDMA reference is still valid.
    ///
    /// Format: `dst:reg, rdma_ref:reg`
    /// Returns true if the reference is valid and accessible.
    RdmaCheckValid = 0xDB,

    // ========================================================================
    // Shape Manipulation Operations (0xDC-0xDF)
    // ========================================================================
    /// Unsqueeze tensor (add dimension of size 1).
    ///
    /// Format: `dst:reg, src:reg, dim:i8`
    /// Adds a dimension of size 1 at the specified position.
    Unsqueeze = 0xDC,

    /// Set scalar value in tensor at index.
    ///
    /// Format: `dst:reg, src:reg, indices:reg, value:reg`
    SetScalar = 0xDD,

    /// Make tensor contiguous in memory.
    ///
    /// Format: `dst:reg, src:reg`
    Contiguous = 0xDE,

    /// Move tensor to specified device.
    ///
    /// Format: `dst:reg, src:reg, device:reg`
    ToDevice = 0xDF,

    // ========================================================================
    // Regex Operations (0xE0-0xE3)
    // ========================================================================
    /// Find all matches of a regex pattern in text.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg`
    /// Returns a list of match strings.
    RegexFindAll = 0xE0,

    /// Replace all matches of a regex pattern in text.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg, replacement:reg`
    /// Returns the text with all matches replaced.
    RegexReplaceAll = 0xE1,

    /// Check if a regex pattern matches text.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg`
    /// Returns true if the pattern matches anywhere in text.
    RegexIsMatch = 0xE2,

    /// Split text by a regex pattern.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg`
    /// Returns a list of parts.
    RegexSplit = 0xE3,

    // ========================================================================
    // Tensor Creation & Utility Operations (0xE4-0xFF)
    // These operations provide tensor factory methods and utilities.
    // ========================================================================
    /// Create tensor with evenly spaced values (arange).
    ///
    /// Format: `dst:reg, start:reg, end:reg, step:reg, dtype:u8`
    Arange = 0xE4,

    /// Create tensor with evenly spaced values (linspace).
    ///
    /// Format: `dst:reg, start:reg, end:reg, steps:reg, dtype:u8`
    Linspace = 0xE5,

    /// Create random tensor.
    ///
    /// Format: `dst:reg, shape:reg, dtype:u8`
    Rand = 0xE6,

    /// Clone tensor.
    ///
    /// Format: `dst:reg, src:reg`
    Clone = 0xE7,

    /// Create identity matrix.
    ///
    /// Format: `dst:reg, size:reg, dtype:u8`
    Identity = 0xE8,

    /// Index tensor with indices.
    ///
    /// Format: `dst:reg, src:reg, indices:reg`
    Index = 0xE9,

    /// Concatenate tensors along axis.
    ///
    /// Format: `dst:reg, tensors:reg, axis:i8`
    Concat = 0xEA,

    /// Stack tensors along new axis.
    ///
    /// Format: `dst:reg, tensors:reg, axis:i8`
    Stack = 0xEB,

    /// Broadcast tensor to shape.
    ///
    /// Format: `dst:reg, src:reg, shape:reg`
    BroadcastToShape = 0xEC,

    /// Squeeze tensor dimensions.
    ///
    /// Format: `dst:reg, src:reg, axis:i8`
    Squeeze = 0xED,

    /// Compare tensors element-wise.
    ///
    /// Format: `dst:reg, a:reg, b:reg, op:u8`
    Cmp = 0xEE,

    /// Conditional select (where).
    ///
    /// Format: `dst:reg, cond:reg, a:reg, b:reg`
    Where = 0xEF,

    /// Clamp tensor values.
    ///
    /// Format: `dst:reg, src:reg, min:reg, max:reg`
    Clamp = 0xF0,

    /// Cast tensor to dtype.
    ///
    /// Format: `dst:reg, src:reg, dtype:u8`
    Cast = 0xF1,

    /// Masked fill.
    ///
    /// Format: `dst:reg, src:reg, mask:reg, value:reg`
    MaskedFill = 0xF2,

    /// Linear interpolation.
    ///
    /// Format: `dst:reg, a:reg, b:reg, t:reg`
    Lerp = 0xF3,

    /// Dot product.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    Dot = 0xF4,

    /// Convolution.
    ///
    /// Format: `dst:reg, input:reg, weight:reg, stride:reg, padding:reg`
    Conv = 0xF5,

    /// Batch matrix multiplication.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    BatchMatmul = 0xF6,

    /// Einsum.
    ///
    /// Format: `dst:reg, equation:reg, operands:reg`
    Einsum = 0xF7,

    /// Outer product.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    Outer = 0xF8,

    /// Cholesky decomposition.
    ///
    /// Format: `dst:reg, src:reg, upper:bool`
    Cholesky = 0xF9,

    /// Argmax along axis.
    ///
    /// Format: `dst:reg, src:reg, axis:i8, keepdim:bool`
    Argmax = 0xFA,

    /// Top-k elements.
    ///
    /// Format: `values:reg, indices:reg, src:reg, k:reg, dim:i8`
    Topk = 0xFB,

    /// Cumulative operation (sum, prod, max, min).
    ///
    /// Format: `dst:reg, src:reg, op:u8, axis:i8`
    Cumulative = 0xFC,

    /// Softmax.
    ///
    /// Format: `dst:reg, src:reg, axis:i8`
    Softmax = 0xFD,

    /// Layer normalization.
    ///
    /// Format: `dst:reg, src:reg, normalized_shape:reg, weight:reg, bias:reg, eps:f64`
    LayerNorm = 0xFE,
}

/// Reserved `Opcode::TensorExtended` sub-opcode byte (`0xFF`) marking a
/// length-prefixed `TensorExtSubOpcode` escape envelope:
/// `[0xFC, 0xFF, varint(1 + payload_len), ext_sub_op, payload...]`.
///
/// No `TensorSubOpcode` variant may use `0xFF` (`TensorSubOpcode::from_byte(0xFF)`
/// is permanently `None`), eliminating the historical `BatchNorm`/`0xFF`
/// wire and dispatch collision.
pub const TENSOR_EXT_ESCAPE_SUB_OP: u8 = 0xFF;

/// Ambiguous legacy SUM result. Never interpret its two registers as a new operation.
pub const RETIRED_TENSOR_SUM_SUB_OP: u8 = 0x82;

/// Additional tensor sub-opcodes that overflow the u8 range.
/// These use a two-byte encoding: [0xFC] [0x00] [ext_opcode:u8] [operands...]
///
/// This enum provides extended tensor operations beyond the 256-opcode limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorExtSubOpcode {
    /// RMS normalization.
    ///
    /// Format: `dst:reg, src:reg, weight:reg, eps:f64`
    RmsNorm = 0x00,

    /// Flash attention.
    ///
    /// Format: `dst:reg, q:reg, k:reg, v:reg, mask:reg, scale:f64`
    FlashAttention = 0x01,

    /// FFT (Fast Fourier Transform).
    ///
    /// Format: `dst:reg, src:reg, dim:i8`
    Fft = 0x02,

    /// Scatter operation.
    ///
    /// Format: `dst:reg, src:reg, index:reg, dim:i8`
    Scatter = 0x03,

    /// Create a contiguous view of tensor without copying.
    ///
    /// Format: `dst:reg, src:reg`
    ContiguousView = 0x04,

    /// Random unsigned 64-bit integer.
    ///
    /// Format: `dst:reg`
    RandomU64 = 0x05,

    /// Random float in custom range.
    ///
    /// Format: `dst:reg, low:reg, high:reg`
    RandomFloat = 0x06,

    /// Global allocator reference.
    ///
    /// Format: `dst:reg`
    GlobalAllocator = 0x07,

    /// Memory new ID allocation.
    ///
    /// Format: `dst:reg`
    MemNewId = 0x08,

    /// Memory allocate tensor.
    ///
    /// Format: `dst:reg, shape:reg, dtype:u8`
    MemAllocTensor = 0x09,

    // ========================================================================
    // Regex Single-Match / Capture Operations (0x0A-0x0C)
    // The four bulk regex ops (find_all, replace_all, is_match, split) live
    // in `TensorSubOpcode` 0xE0-0xE3; that range filled before the single-
    // match counterparts landed, so these three placed in the ext-extended
    // space (TensorExtended 0xFC + sub_op 0xFF + ext_sub_op).
    // ========================================================================
    /// Find the FIRST regex match in text.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg`
    /// Returns `Maybe<Text>` — the first match, or None.
    RegexFind = 0x0A,

    /// Replace the FIRST regex match in text.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg, replacement:reg`
    /// Returns the text with at most one match replaced.
    RegexReplace = 0x0B,

    /// Run a capturing regex and return ordered group captures of
    /// the first match.
    ///
    /// Format: `dst:reg, pattern:reg, text:reg`
    /// Returns `Maybe<List<Text>>` — the capture-group list (group
    /// 0 = whole match), or None if no match. Non-participating
    /// groups are emitted as empty strings; callers needing
    /// `Maybe<Text>` per group can re-check via the regex API.
    RegexCaptures = 0x0C,

    /// Wire-level permission check (#12 / P3.2).
    ///
    /// Format: `dst:reg, scope_tag:reg, target_id:reg`
    /// Routes a (scope_tag: u32, target_id: u64) pair through the
    /// runtime `PermissionRouter` and writes the decision tag
    /// into `dst` (0 = Allow, 1 = Deny). The Rust-side router
    /// holds the warm-path cache so repeats hit ≤2ns regardless
    /// of caller. NOT itself permission-gated — gating the
    /// gating intrinsic would create an infinite recursion in
    /// the dispatch path.
    ///
    /// Byte chosen at 0x1C — outside both `TensorSubOpcode`
    /// (0x00, 0x0D-0x1B, 0x20-…) and the regex window
    /// (0x0A-0x0C) so the decoder's TensorSubOpcode probe
    /// returns `None` and falls through to the extended
    /// dispatch path.
    PermissionCheckWire = 0x1C,

    /// Atomic permission assert (#12 / P3.2).
    ///
    /// Format: `scope_tag:u8, target_id:reg`
    /// Routes the check through `PermissionRouter`; on Allow
    /// proceeds to the next instruction with no observable
    /// effect, on Deny raises an interpreter `PermissionDenied`
    /// runtime error that surfaces to the catch frame as a
    /// typed Verum exception.
    ///
    /// The single-instruction shape lets the codegen emit a
    /// gate prologue without branching machinery — the dispatch
    /// handler holds all the deny-path logic. Designed to be
    /// auto-emitted by the AST→VBC pass before any intrinsic
    /// carrying `IntrinsicHint::RequiresPermission`.
    ///
    /// Byte 0x1D, picked one past `PermissionCheckWire` for
    /// locality.
    PermissionAssert = 0x1D,

    /// Read a single field of the runtime
    /// `PermissionRouterStats` struct (#101).
    ///
    /// Format: `dst:reg, selector:reg`
    /// Selector encoding (matches the field order in
    /// `verum_vbc::interpreter::permission::PermissionRouterStats`):
    ///  * 0 → total
    ///  * 1 → last_entry_hits
    ///  * 2 → map_hits
    ///  * 3 → policy_invocations
    ///  * 4 → denials
    ///
    /// Out-of-range selectors return 0 — the dispatch handler
    /// treats unknown selectors as "no such stat" rather than
    /// raising, so version-skew between callers and runtime
    /// fails open instead of crashing. Stdlib's typed
    /// `permission_stats()` wrapper sources its 5 fields by
    /// calling this intrinsic five times.
    PermissionStatsRead = 0x1E,

    /// Clear the runtime `PermissionRouter` stats (#101).
    ///
    /// Format: `dst:reg`
    /// Resets total / hits / misses / denials to zero;
    /// preserves the cache itself (use the dedicated
    /// `clear_permission_cache` API for that). The `dst`
    /// receives Unit so the opcode round-trips through the
    /// register-allocator like every other intrinsic call.
    PermissionStatsClear = 0x1F,
}

impl TensorExtSubOpcode {
    /// Creates a tensor ext sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::RmsNorm),
            0x01 => Some(Self::FlashAttention),
            0x02 => Some(Self::Fft),
            0x03 => Some(Self::Scatter),
            0x04 => Some(Self::ContiguousView),
            0x05 => Some(Self::RandomU64),
            0x06 => Some(Self::RandomFloat),
            0x07 => Some(Self::GlobalAllocator),
            0x08 => Some(Self::MemNewId),
            0x09 => Some(Self::MemAllocTensor),
            0x0A => Some(Self::RegexFind),
            0x0B => Some(Self::RegexReplace),
            0x0C => Some(Self::RegexCaptures),
            0x1C => Some(Self::PermissionCheckWire),
            0x1D => Some(Self::PermissionAssert),
            0x1E => Some(Self::PermissionStatsRead),
            0x1F => Some(Self::PermissionStatsClear),
            _ => None,
        }
    }

    /// Returns the byte value of this tensor ext sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns the mnemonic string for this tensor ext sub-opcode.
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::RmsNorm => "TENSOR_RMS_NORM",
            Self::FlashAttention => "TENSOR_FLASH_ATTENTION",
            Self::Fft => "TENSOR_FFT",
            Self::Scatter => "TENSOR_SCATTER",
            Self::ContiguousView => "TENSOR_CONTIGUOUS_VIEW",
            Self::RandomU64 => "RANDOM_U64",
            Self::RandomFloat => "RANDOM_FLOAT",
            Self::GlobalAllocator => "GLOBAL_ALLOCATOR",
            Self::MemNewId => "MEM_NEW_ID",
            Self::MemAllocTensor => "MEM_ALLOC_TENSOR",
            Self::RegexFind => "REGEX_FIND",
            Self::RegexReplace => "REGEX_REPLACE",
            Self::RegexCaptures => "REGEX_CAPTURES",
            Self::PermissionCheckWire => "PERMISSION_CHECK_WIRE",
            Self::PermissionAssert => "PERMISSION_ASSERT",
            Self::PermissionStatsRead => "PERMISSION_STATS_READ",
            Self::PermissionStatsClear => "PERMISSION_STATS_CLEAR",
        }
    }
}

// =========================================================================
// TensorSubOpcode metadata — one row per variant.
//
// The legacy implementation maintained four parallel match-arm
// methods (`mnemonic`, `category`, `has_multiple_outputs`,
// `requires_square`).  `category()` was driven by `match self as
// u8` over irregular byte ranges (mostly 16-byte windows but with
// a 32-byte band for matrix decompositions and a 4/28-byte split
// at the top), so renumbering a variant could silently move it
// between bands.  Three latent drift defects:
//
// * Duplicate mnemonic: both `Self::Norm` (matrix norm, 0x64) and
//   `Self::TensorNorm` (general tensor norm, 0xB4) returned
//   `"TENSOR_NORM"` — diagnostic output is ambiguous and the
//   uniqueness pin would have caught a renumbering long ago.
// * `has_multiple_outputs()` missed `Self::Topk` (whose format is
//   `values:reg, indices:reg, src:reg, k:reg, dim:i8` — two
//   outputs) and `Self::SplitAt` (whose format is `dst_a:reg,
//   dst_b:reg, src:reg, index:u32, dim:i8` — two outputs).
// * `requires_square()` missed `Self::Inverse` (matrix inverse is
//   only defined for square matrices), `Self::LU` (LU
//   decomposition with pivoting on a non-square matrix is rare
//   and not what callers expect), and `Self::Cholesky` (requires
//   symmetric positive-definite, which is square).
//
// Same drift-collapse pattern as GpuSubOpcode.meta() (dd84a929b),
// SystemSubOpcode.meta() (60b4cc3b9), MathSubOpcode.meta()
// (4b2792881), KernelRule.meta() (ec9cfc411).
// =========================================================================

/// Functional band a `TensorSubOpcode` belongs to.  Bands are
/// stamped per-variant in `meta()` rather than inferred from
/// byte-range arithmetic, so renumbering a variant can no longer
/// silently move it between bands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TensorCategory {
    /// `Pool` (single op + register-based factory carryovers).
    Pooling,
    /// `Argmin` / `Nansum` / `Nanmean` (and register-based op
    /// carryovers in the same 16-byte band).
    ReductionVariants,
    /// `Gather` / `Permute` / `Flip` / `Roll`.
    AdvancedIndexing,
    /// `Solve` / `Lstsq` / `TriSolve`.
    LinearSystemSolvers,
    /// `QR` / `SVD` / `LU` / `Eig` / `EigSymmetric` / `Schur`.
    MatrixDecompositions,
    /// `Det` / `Rank` / `Cond` / `Trace` / `Norm`.
    MatrixProperties,
    /// `Kron` / `Cross` / `Contract` / `MatrixPower` / `Expm` /
    /// `Logm` / `Inverse` / `Rfft` / `Irfft` / `ComplexMul` /
    /// `ComplexPow` / `SsmScan` / `Uniform` / `Bincount` /
    /// `GatherNd` / `ArangeUsize`.
    AdvancedOperations,
    /// `Repeat` / `Tanh` / `FromArray` / `IsTraining`
    /// / `RandomFloat01` / `MaskedSelect` / `LeakyRelu` / `Diag`
    /// / `Triu` / `Tril` / `Nonzero` / `OneHot` / `Split` /
    /// `SplitAt` / `GetScalar`.
    ExtendedTensorOperations,
    /// BPE/SPM tokenizer load + encode + decode.
    TokenizerOperations,
    /// `SampleTopP` / `SampleTemperature` / `PagedAttention`.
    SamplingOperations,
    /// `ParseToolCall` / `FormatValue` / `TensorFromSliceUsize`
    /// / `QuantizedMatmul` / `TensorNorm` / `GenerateRequestId`
    /// / `JsonSchemaToJson` / `FunctionSchemaToJson` /
    /// `ParseFunctionCalls`.
    InferenceUtility,
    /// All-reduce / all-gather / broadcast / reduce-scatter +
    /// pmap/vmap collectives + process-group / point-to-point.
    DistributedCollective,
    /// Gradient bucketing / get/set / module backward + actor
    /// mesh + RDMA + shape-manipulation ops collected in the
    /// 0xD0-0xDF band.
    GradientRdma,
    /// `RegexFindAll` / `RegexReplaceAll` / `RegexIsMatch` /
    /// `RegexSplit`.
    Regex,
    /// `Arange` / `Linspace` / `Rand` / `Clone` / `Identity` /
    /// `Index` / `Concat` / `Stack` / `BroadcastToShape` /
    /// `Squeeze` / `Cmp` / `Where` / `Clamp` / `Cast` /
    /// `MaskedFill` / `Lerp` / `Dot` / `Conv` / `BatchMatmul` /
    /// `Einsum` / `Outer` / `Cholesky` / `Argmax` / `Topk` /
    /// `Cumulative` / `Softmax` / `LayerNorm` / `BatchNorm`.
    TensorCreationUtility,
}

impl TensorCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pooling                  => "Pooling",
            Self::ReductionVariants        => "Reduction Variants",
            Self::AdvancedIndexing         => "Advanced Indexing",
            Self::LinearSystemSolvers      => "Linear System Solvers",
            Self::MatrixDecompositions     => "Matrix Decompositions",
            Self::MatrixProperties         => "Matrix Properties",
            Self::AdvancedOperations       => "Advanced Operations",
            Self::ExtendedTensorOperations => "Extended Tensor Operations",
            Self::TokenizerOperations      => "Tokenizer Operations",
            Self::SamplingOperations       => "Sampling Operations",
            Self::InferenceUtility         => "Inference Utility Operations",
            Self::DistributedCollective    => "Distributed/Collective Operations",
            Self::GradientRdma             => "Gradient/RDMA Operations",
            Self::Regex                    => "Regex Operations",
            Self::TensorCreationUtility    => "Tensor Creation & Utility Operations",
        }
    }
}

/// Co-located metadata for one `TensorSubOpcode` variant.
///
/// Every reference-data field a caller might ask for is captured
/// here; `TensorSubOpcode::meta()` is the only site that
/// constructs values of this type, so a single match keeps every
/// accessor consistent.
#[derive(Debug, Clone, Copy)]
pub struct TensorOpMeta {
    /// All-caps mnemonic (`"TENSOR_QR"`, `"COLLECTIVE_BROADCAST"`).
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: TensorCategory,
    /// The op writes more than one destination register.
    /// Ownership of the additional outputs is part of the op's
    /// contract — codegen + dispatch must reserve regs for each.
    pub has_multiple_outputs: bool,
    /// The op is only well-defined on a square matrix
    /// (n×n).  Diagnostics + verification surfaces use this to
    /// flag shape mismatches early.
    pub requires_square: bool,
}

impl TensorSubOpcode {
    /// Creates a tensor sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Pooling
            0x00 => Some(Self::Pool),
            // Register-based Tensor Operations
            0x0D => Some(Self::NewFromArgs),
            0x0E => Some(Self::FillFromArgs),
            0x0F => Some(Self::FromSliceArgs),
            // Reduction Variants
            0x10 => Some(Self::Argmin),
            0x11 => Some(Self::Nansum),
            0x12 => Some(Self::Nanmean),
            // Register-based Tensor Operations (cont.)
            0x13 => Some(Self::BinopFromArgs),
            0x14 => Some(Self::UnopFromArgs),
            0x15 => Some(Self::MatmulFromArgs),
            0x16 => Some(Self::ReduceFromArgs),
            0x17 => Some(Self::ReshapeFromArgs),
            0x18 => Some(Self::TransposeFromArgs),
            0x19 => Some(Self::SliceFromArgs),
            0x1A => Some(Self::GetElementFromArgs),
            0x1B => Some(Self::SetElementFromArgs),
            // Advanced Indexing
            0x20 => Some(Self::Gather),
            0x21 => Some(Self::Permute),
            0x22 => Some(Self::Flip),
            0x23 => Some(Self::Roll),
            0x24 => Some(Self::IndexValue),
            0x25 => Some(Self::StorageGeometry),
            0x26 => Some(Self::Complex128FromComponents),
            0x27 => Some(Self::Complex128Components),
            // Linear System Solvers
            0x30 => Some(Self::Solve),
            0x31 => Some(Self::Lstsq),
            0x32 => Some(Self::TriSolve),
            // Matrix Decompositions
            0x40 => Some(Self::QR),
            0x41 => Some(Self::SVD),
            0x42 => Some(Self::LU),
            0x43 => Some(Self::Eig),
            0x44 => Some(Self::EigSymmetric),
            0x45 => Some(Self::Schur),
            // Matrix Properties
            0x60 => Some(Self::Det),
            0x61 => Some(Self::Rank),
            0x62 => Some(Self::Cond),
            0x63 => Some(Self::Trace),
            0x64 => Some(Self::Norm),
            // Advanced Operations
            0x70 => Some(Self::Kron),
            0x71 => Some(Self::Cross),
            0x72 => Some(Self::Contract),
            0x73 => Some(Self::MatrixPower),
            0x74 => Some(Self::Expm),
            0x75 => Some(Self::Logm),
            0x76 => Some(Self::Inverse),
            0x77 => Some(Self::Rfft),
            0x78 => Some(Self::Irfft),
            0x79 => Some(Self::ComplexMul),
            0x7A => Some(Self::ComplexPow),
            0x7B => Some(Self::SsmScan),
            0x7C => Some(Self::Uniform),
            0x7D => Some(Self::Bincount),
            0x7E => Some(Self::GatherNd),
            0x7F => Some(Self::ArangeUsize),
            // Extended Tensor Operations
            0x80 => Some(Self::Repeat),
            0x81 => Some(Self::Tanh),
            0x83 => Some(Self::FromArray),
            0x84 => Some(Self::IsTraining),
            0x85 => Some(Self::RandomFloat01),
            0x86 => Some(Self::MaskedSelect),
            0x87 => Some(Self::LeakyRelu),
            0x88 => Some(Self::Diag),
            0x89 => Some(Self::Triu),
            0x8A => Some(Self::Tril),
            0x8B => Some(Self::Nonzero),
            0x8C => Some(Self::OneHot),
            0x8D => Some(Self::Split),
            0x8E => Some(Self::SplitAt),
            0x8F => Some(Self::GetScalar),
            // Tokenizer Operations
            0x90 => Some(Self::TokenizerLoadBpe),
            0x91 => Some(Self::TokenizerLoadPretrained),
            0x92 => Some(Self::TokenizerEncode),
            0x93 => Some(Self::TokenizerDecode),
            0x94 => Some(Self::TokenizerLoadSpm),
            0x95 => Some(Self::TokenizerSpmEncode),
            0x96 => Some(Self::TokenizerSpmDecode),
            // Sampling Operations
            0xA0 => Some(Self::SampleTopP),
            0xA1 => Some(Self::SampleTemperature),
            0xA2 => Some(Self::PagedAttention),
            // Inference Utility Operations
            0xB0 => Some(Self::ParseToolCall),
            0xB1 => Some(Self::FormatValue),
            0xB2 => Some(Self::TensorFromSliceUsize),
            0xB3 => Some(Self::QuantizedMatmul),
            0xB4 => Some(Self::TensorNorm),
            0xB5 => Some(Self::GenerateRequestId),
            0xB6 => Some(Self::JsonSchemaToJson),
            0xB7 => Some(Self::FunctionSchemaToJson),
            0xB8 => Some(Self::ParseFunctionCalls),
            0xB9 => Some(Self::BatchNorm),
            // Distributed/Collective Operations
            0xC0 => Some(Self::AllReduce),
            0xC1 => Some(Self::AllGather),
            0xC2 => Some(Self::Broadcast),
            0xC3 => Some(Self::ReduceScatter),
            0xC4 => Some(Self::Barrier),
            0xC5 => Some(Self::PmapPsum),
            0xC6 => Some(Self::PmapPmean),
            0xC7 => Some(Self::PmapPmax),
            0xC8 => Some(Self::PmapAllGather),
            0xC9 => Some(Self::VmapTransform),
            0xCA => Some(Self::PmapTransform),
            // Process Group Operations
            0xCB => Some(Self::DistWorldGroup),
            0xCC => Some(Self::DistNewGroup),
            0xCD => Some(Self::DistGetRank),
            // Point-to-Point Operations
            0xCE => Some(Self::P2PSend),
            0xCF => Some(Self::P2PRecv),
            // Additional Collective Operations
            0xD0 => Some(Self::CollectiveGather),
            0xD1 => Some(Self::CollectiveScatter),
            // Gradient Operations
            0xD2 => Some(Self::BucketGradients),
            0xD3 => Some(Self::GetGrad),
            0xD4 => Some(Self::SetGrad),
            0xD5 => Some(Self::ModuleBackward),
            // Actor Mesh Operations
            0xD6 => Some(Self::MeshSelect),
            0xD7 => Some(Self::ActorNewId),
            // RDMA Operations
            0xD8 => Some(Self::RdmaCreateRef),
            0xD9 => Some(Self::RdmaFetch),
            0xDA => Some(Self::RdmaWrite),
            0xDB => Some(Self::RdmaCheckValid),
            // Shape Manipulation Operations
            0xDC => Some(Self::Unsqueeze),
            0xDD => Some(Self::SetScalar),
            0xDE => Some(Self::Contiguous),
            0xDF => Some(Self::ToDevice),
            // Regex Operations
            0xE0 => Some(Self::RegexFindAll),
            0xE1 => Some(Self::RegexReplaceAll),
            0xE2 => Some(Self::RegexIsMatch),
            0xE3 => Some(Self::RegexSplit),
            // Tensor Creation & Utility Operations
            0xE4 => Some(Self::Arange),
            0xE5 => Some(Self::Linspace),
            0xE6 => Some(Self::Rand),
            0xE7 => Some(Self::Clone),
            0xE8 => Some(Self::Identity),
            0xE9 => Some(Self::Index),
            0xEA => Some(Self::Concat),
            0xEB => Some(Self::Stack),
            0xEC => Some(Self::BroadcastToShape),
            0xED => Some(Self::Squeeze),
            0xEE => Some(Self::Cmp),
            0xEF => Some(Self::Where),
            0xF0 => Some(Self::Clamp),
            0xF1 => Some(Self::Cast),
            0xF2 => Some(Self::MaskedFill),
            0xF3 => Some(Self::Lerp),
            0xF4 => Some(Self::Dot),
            0xF5 => Some(Self::Conv),
            0xF6 => Some(Self::BatchMatmul),
            0xF7 => Some(Self::Einsum),
            0xF8 => Some(Self::Outer),
            0xF9 => Some(Self::Cholesky),
            0xFA => Some(Self::Argmax),
            0xFB => Some(Self::Topk),
            0xFC => Some(Self::Cumulative),
            0xFD => Some(Self::Softmax),
            0xFE => Some(Self::LayerNorm),
            _ => None,
        }
    }

    /// Returns the byte value of this tensor sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `has_multiple_outputs` / `requires_square`.  Adding a new
    /// variant requires exactly one entry here; sibling accessors
    /// are `#[inline]` projections through this method's return
    /// value.
    pub const fn meta(self) -> TensorOpMeta {
        use TensorCategory::{
            AdvancedIndexing, AdvancedOperations, DistributedCollective,
            ExtendedTensorOperations, GradientRdma, InferenceUtility, LinearSystemSolvers,
            MatrixDecompositions, MatrixProperties, Pooling, ReductionVariants, Regex,
            SamplingOperations, TensorCreationUtility, TokenizerOperations,
        };

        // Field order: mnemonic, category, has_multiple_outputs,
        // requires_square.  Single-line entries keep drift between
        // sibling rows obvious.
        macro_rules! m {
            ($mn:expr, $cat:ident, multi=$multi:literal, square=$square:literal $(,)?) => {
                TensorOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    has_multiple_outputs: $multi,
                    requires_square: $square,
                }
            };
        }

        match self {
            // ===== Pooling (0x00-0x0F) =====
            Self::Pool                  => m!("TENSOR_POOL",               Pooling,                  multi=false, square=false),
            Self::NewFromArgs           => m!("TENSOR_NEW_ARGS",           Pooling,                  multi=false, square=false),
            Self::FillFromArgs          => m!("TENSOR_FILL_ARGS",          Pooling,                  multi=false, square=false),
            Self::FromSliceArgs         => m!("TENSOR_FROM_SLICE_ARGS",    Pooling,                  multi=false, square=false),

            // ===== Reduction Variants (0x10-0x1F) =====
            Self::Argmin                => m!("TENSOR_ARGMIN_EXT",         ReductionVariants,        multi=false, square=false),
            Self::Nansum                => m!("TENSOR_NANSUM",             ReductionVariants,        multi=false, square=false),
            Self::Nanmean               => m!("TENSOR_NANMEAN",            ReductionVariants,        multi=false, square=false),
            Self::BinopFromArgs         => m!("TENSOR_BINOP_ARGS",         ReductionVariants,        multi=false, square=false),
            Self::UnopFromArgs          => m!("TENSOR_UNOP_ARGS",          ReductionVariants,        multi=false, square=false),
            Self::MatmulFromArgs        => m!("TENSOR_MATMUL_ARGS",        ReductionVariants,        multi=false, square=false),
            Self::ReduceFromArgs        => m!("TENSOR_REDUCE_ARGS",        ReductionVariants,        multi=false, square=false),
            Self::ReshapeFromArgs       => m!("TENSOR_RESHAPE_ARGS",       ReductionVariants,        multi=false, square=false),
            Self::TransposeFromArgs     => m!("TENSOR_TRANSPOSE_ARGS",     ReductionVariants,        multi=false, square=false),
            Self::SliceFromArgs         => m!("TENSOR_SLICE_ARGS",         ReductionVariants,        multi=false, square=false),
            Self::GetElementFromArgs    => m!("TENSOR_GET_ELEMENT_ARGS",   ReductionVariants,        multi=false, square=false),
            Self::SetElementFromArgs    => m!("TENSOR_SET_ELEMENT_ARGS",   ReductionVariants,        multi=false, square=false),

            // ===== Advanced Indexing (0x20-0x2F) =====
            Self::Gather                => m!("TENSOR_GATHER",             AdvancedIndexing,         multi=false, square=false),
            Self::Permute               => m!("TENSOR_PERMUTE",            AdvancedIndexing,         multi=false, square=false),
            Self::Flip                  => m!("TENSOR_FLIP",               AdvancedIndexing,         multi=false, square=false),
            Self::Roll                  => m!("TENSOR_ROLL",               AdvancedIndexing,         multi=false, square=false),
            Self::IndexValue            => m!("TENSOR_INDEX_VALUE",        AdvancedIndexing,         multi=false, square=false),
            Self::StorageGeometry       => m!("TENSOR_STORAGE_GEOMETRY",   AdvancedIndexing,         multi=false, square=false),
            Self::Complex128FromComponents => m!("TENSOR_COMPLEX128_FROM_COMPONENTS", AdvancedIndexing, multi=false, square=false),
            Self::Complex128Components  => m!("TENSOR_COMPLEX128_COMPONENTS", AdvancedIndexing, multi=false, square=false),

            // ===== Linear System Solvers (0x30-0x3F) =====
            // Lstsq returns (x, residuals, rank, s) — multi-output.
            Self::Solve                 => m!("TENSOR_SOLVE",              LinearSystemSolvers,      multi=false, square=false),
            Self::Lstsq                 => m!("TENSOR_LSTSQ",              LinearSystemSolvers,      multi=true,  square=false),
            Self::TriSolve              => m!("TENSOR_TRI_SOLVE_EXT",      LinearSystemSolvers,      multi=false, square=false),

            // ===== Matrix Decompositions (0x40-0x5F) =====
            // QR/SVD work on rectangular too; LU pivoting is
            // square-only by convention; Eig/EigSym/Schur strictly
            // square.  Closes the legacy requires_square gap on LU.
            Self::QR                    => m!("TENSOR_QR",                 MatrixDecompositions,     multi=true,  square=false),
            Self::SVD                   => m!("TENSOR_SVD",                MatrixDecompositions,     multi=true,  square=false),
            Self::LU                    => m!("TENSOR_LU",                 MatrixDecompositions,     multi=true,  square=true),
            Self::Eig                   => m!("TENSOR_EIG",                MatrixDecompositions,     multi=true,  square=true),
            Self::EigSymmetric          => m!("TENSOR_EIG_SYM",            MatrixDecompositions,     multi=true,  square=true),
            Self::Schur                 => m!("TENSOR_SCHUR",              MatrixDecompositions,     multi=true,  square=true),

            // ===== Matrix Properties (0x60-0x6F) =====
            // Disambiguate: rename Norm → TENSOR_MATRIX_NORM so
            // the inference-utility TensorNorm at 0xB4 keeps its
            // canonical "TENSOR_NORM".  The matrix-norm op takes a
            // distinguishing `ord:i8` parameter.
            Self::Det                   => m!("TENSOR_DET",                MatrixProperties,         multi=false, square=true),
            Self::Rank                  => m!("TENSOR_RANK",               MatrixProperties,         multi=false, square=false),
            Self::Cond                  => m!("TENSOR_COND",               MatrixProperties,         multi=false, square=false),
            Self::Trace                 => m!("TENSOR_TRACE",              MatrixProperties,         multi=false, square=false),
            Self::Norm                  => m!("TENSOR_MATRIX_NORM",        MatrixProperties,         multi=false, square=false),

            // ===== Advanced Operations (0x70-0x7F) =====
            // Inverse, MatrixPower, Expm, Logm all square-only.
            // Closes the legacy requires_square gap on Inverse.
            Self::Kron                  => m!("TENSOR_KRON",               AdvancedOperations,       multi=false, square=false),
            Self::Cross                 => m!("TENSOR_CROSS",              AdvancedOperations,       multi=false, square=false),
            Self::Contract              => m!("TENSOR_CONTRACT",           AdvancedOperations,       multi=false, square=false),
            Self::MatrixPower           => m!("TENSOR_MATRIX_POW",         AdvancedOperations,       multi=false, square=true),
            Self::Expm                  => m!("TENSOR_EXPM",               AdvancedOperations,       multi=false, square=true),
            Self::Logm                  => m!("TENSOR_LOGM",               AdvancedOperations,       multi=false, square=true),
            Self::Inverse               => m!("TENSOR_INVERSE",            AdvancedOperations,       multi=false, square=true),
            Self::Rfft                  => m!("TENSOR_RFFT",               AdvancedOperations,       multi=false, square=false),
            Self::Irfft                 => m!("TENSOR_IRFFT",              AdvancedOperations,       multi=false, square=false),
            Self::ComplexMul            => m!("TENSOR_COMPLEX_MUL",        AdvancedOperations,       multi=false, square=false),
            Self::ComplexPow            => m!("TENSOR_COMPLEX_POW",        AdvancedOperations,       multi=false, square=false),
            Self::SsmScan               => m!("TENSOR_SSM_SCAN",           AdvancedOperations,       multi=false, square=false),
            Self::Uniform               => m!("TENSOR_UNIFORM",            AdvancedOperations,       multi=false, square=false),
            Self::Bincount              => m!("TENSOR_BINCOUNT",           AdvancedOperations,       multi=false, square=false),
            Self::GatherNd              => m!("TENSOR_GATHER_ND",          AdvancedOperations,       multi=false, square=false),
            Self::ArangeUsize           => m!("TENSOR_ARANGE_USIZE",       AdvancedOperations,       multi=false, square=false),

            // ===== Extended Tensor Operations (0x80-0x8F) =====
            // SplitAt returns (dst_a, dst_b) — closes the legacy
            // has_multiple_outputs undercount.
            Self::Repeat                => m!("TENSOR_REPEAT",             ExtendedTensorOperations, multi=false, square=false),
            Self::Tanh                  => m!("TENSOR_TANH",               ExtendedTensorOperations, multi=false, square=false),
            Self::FromArray             => m!("TENSOR_FROM_ARRAY",         ExtendedTensorOperations, multi=false, square=false),
            Self::IsTraining            => m!("TENSOR_IS_TRAINING",        ExtendedTensorOperations, multi=false, square=false),
            Self::RandomFloat01         => m!("TENSOR_RANDOM_FLOAT_01",    ExtendedTensorOperations, multi=false, square=false),
            Self::MaskedSelect          => m!("TENSOR_MASKED_SELECT",      ExtendedTensorOperations, multi=false, square=false),
            Self::LeakyRelu             => m!("TENSOR_LEAKY_RELU",         ExtendedTensorOperations, multi=false, square=false),
            Self::Diag                  => m!("TENSOR_DIAG",               ExtendedTensorOperations, multi=false, square=false),
            Self::Triu                  => m!("TENSOR_TRIU",               ExtendedTensorOperations, multi=false, square=false),
            Self::Tril                  => m!("TENSOR_TRIL",               ExtendedTensorOperations, multi=false, square=false),
            Self::Nonzero               => m!("TENSOR_NONZERO",            ExtendedTensorOperations, multi=false, square=false),
            Self::OneHot                => m!("TENSOR_ONE_HOT",            ExtendedTensorOperations, multi=false, square=false),
            Self::Split                 => m!("TENSOR_SPLIT",              ExtendedTensorOperations, multi=false, square=false),
            Self::SplitAt               => m!("TENSOR_SPLIT_AT",           ExtendedTensorOperations, multi=true,  square=false),
            Self::GetScalar             => m!("TENSOR_GET_SCALAR",         ExtendedTensorOperations, multi=false, square=false),

            // ===== Tokenizer Operations (0x90-0x9F) =====
            Self::TokenizerLoadBpe         => m!("TOKENIZER_LOAD_BPE",         TokenizerOperations,      multi=false, square=false),
            Self::TokenizerLoadPretrained  => m!("TOKENIZER_LOAD_PRETRAINED",  TokenizerOperations,      multi=false, square=false),
            Self::TokenizerEncode          => m!("TOKENIZER_ENCODE",           TokenizerOperations,      multi=false, square=false),
            Self::TokenizerDecode          => m!("TOKENIZER_DECODE",           TokenizerOperations,      multi=false, square=false),
            Self::TokenizerLoadSpm         => m!("TOKENIZER_LOAD_SPM",         TokenizerOperations,      multi=false, square=false),
            Self::TokenizerSpmEncode       => m!("TOKENIZER_SPM_ENCODE",       TokenizerOperations,      multi=false, square=false),
            Self::TokenizerSpmDecode       => m!("TOKENIZER_SPM_DECODE",       TokenizerOperations,      multi=false, square=false),

            // ===== Sampling Operations (0xA0-0xAF) =====
            Self::SampleTopP            => m!("SAMPLE_TOP_P",              SamplingOperations,       multi=false, square=false),
            Self::SampleTemperature     => m!("SAMPLE_TEMPERATURE",        SamplingOperations,       multi=false, square=false),
            Self::PagedAttention        => m!("PAGED_ATTENTION",           SamplingOperations,       multi=false, square=false),

            // ===== Inference Utility (0xB0-0xBF) =====
            Self::ParseToolCall         => m!("PARSE_TOOL_CALL",           InferenceUtility,         multi=false, square=false),
            Self::FormatValue           => m!("FORMAT_VALUE",              InferenceUtility,         multi=false, square=false),
            Self::TensorFromSliceUsize  => m!("TENSOR_FROM_SLICE_USIZE",   InferenceUtility,         multi=false, square=false),
            Self::QuantizedMatmul       => m!("QUANTIZED_MATMUL",          InferenceUtility,         multi=false, square=false),
            Self::TensorNorm            => m!("TENSOR_NORM",               InferenceUtility,         multi=false, square=false),
            Self::GenerateRequestId     => m!("GENERATE_REQUEST_ID",       InferenceUtility,         multi=false, square=false),
            Self::JsonSchemaToJson      => m!("JSON_SCHEMA_TO_JSON",       InferenceUtility,         multi=false, square=false),
            Self::FunctionSchemaToJson  => m!("FUNCTION_SCHEMA_TO_JSON",   InferenceUtility,         multi=false, square=false),
            Self::ParseFunctionCalls    => m!("PARSE_FUNCTION_CALLS",      InferenceUtility,         multi=false, square=false),
            Self::BatchNorm             => m!("TENSOR_BATCH_NORM",         InferenceUtility,         multi=false, square=false),

            // ===== Distributed/Collective (0xC0-0xCF) =====
            Self::AllReduce             => m!("COLLECTIVE_ALL_REDUCE",     DistributedCollective,    multi=false, square=false),
            Self::AllGather             => m!("COLLECTIVE_ALL_GATHER",     DistributedCollective,    multi=false, square=false),
            Self::Broadcast             => m!("COLLECTIVE_BROADCAST",      DistributedCollective,    multi=false, square=false),
            Self::ReduceScatter         => m!("COLLECTIVE_REDUCE_SCATTER", DistributedCollective,    multi=false, square=false),
            Self::Barrier               => m!("COLLECTIVE_BARRIER",        DistributedCollective,    multi=false, square=false),
            Self::PmapPsum              => m!("PMAP_PSUM",                 DistributedCollective,    multi=false, square=false),
            Self::PmapPmean             => m!("PMAP_PMEAN",                DistributedCollective,    multi=false, square=false),
            Self::PmapPmax              => m!("PMAP_PMAX",                 DistributedCollective,    multi=false, square=false),
            Self::PmapAllGather         => m!("PMAP_ALL_GATHER",           DistributedCollective,    multi=false, square=false),
            Self::VmapTransform         => m!("VMAP_TRANSFORM",            DistributedCollective,    multi=false, square=false),
            Self::PmapTransform         => m!("PMAP_TRANSFORM",            DistributedCollective,    multi=false, square=false),
            Self::DistWorldGroup        => m!("DIST_WORLD_GROUP",          DistributedCollective,    multi=false, square=false),
            Self::DistNewGroup          => m!("DIST_NEW_GROUP",            DistributedCollective,    multi=false, square=false),
            Self::DistGetRank           => m!("DIST_GET_RANK",             DistributedCollective,    multi=false, square=false),
            Self::P2PSend               => m!("P2P_SEND",                  DistributedCollective,    multi=false, square=false),
            Self::P2PRecv               => m!("P2P_RECV",                  DistributedCollective,    multi=false, square=false),

            // ===== Gradient/RDMA (0xD0-0xDF) =====
            Self::CollectiveGather      => m!("COLLECTIVE_GATHER",         GradientRdma,             multi=false, square=false),
            Self::CollectiveScatter     => m!("COLLECTIVE_SCATTER",        GradientRdma,             multi=false, square=false),
            Self::BucketGradients       => m!("BUCKET_GRADIENTS",          GradientRdma,             multi=false, square=false),
            Self::GetGrad               => m!("GET_GRAD",                  GradientRdma,             multi=false, square=false),
            Self::SetGrad               => m!("SET_GRAD",                  GradientRdma,             multi=false, square=false),
            Self::ModuleBackward        => m!("MODULE_BACKWARD",           GradientRdma,             multi=false, square=false),
            Self::MeshSelect            => m!("MESH_SELECT",               GradientRdma,             multi=false, square=false),
            Self::ActorNewId            => m!("ACTOR_NEW_ID",              GradientRdma,             multi=false, square=false),
            Self::RdmaCreateRef         => m!("RDMA_CREATE_REF",           GradientRdma,             multi=false, square=false),
            Self::RdmaFetch             => m!("RDMA_FETCH",                GradientRdma,             multi=false, square=false),
            Self::RdmaWrite             => m!("RDMA_WRITE",                GradientRdma,             multi=false, square=false),
            Self::RdmaCheckValid        => m!("RDMA_CHECK_VALID",          GradientRdma,             multi=false, square=false),
            Self::Unsqueeze             => m!("TENSOR_UNSQUEEZE",          GradientRdma,             multi=false, square=false),
            Self::SetScalar             => m!("TENSOR_SET_SCALAR",         GradientRdma,             multi=false, square=false),
            Self::Contiguous            => m!("TENSOR_CONTIGUOUS",         GradientRdma,             multi=false, square=false),
            Self::ToDevice              => m!("TENSOR_TO_DEVICE",          GradientRdma,             multi=false, square=false),

            // ===== Regex Operations (0xE0-0xE3) =====
            Self::RegexFindAll          => m!("REGEX_FIND_ALL",            Regex,                    multi=false, square=false),
            Self::RegexReplaceAll       => m!("REGEX_REPLACE_ALL",         Regex,                    multi=false, square=false),
            Self::RegexIsMatch          => m!("REGEX_IS_MATCH",            Regex,                    multi=false, square=false),
            Self::RegexSplit            => m!("REGEX_SPLIT",               Regex,                    multi=false, square=false),

            // ===== Tensor Creation & Utility (0xE4-0xFF) =====
            // Cholesky requires symmetric positive-definite (square).
            // Topk returns (values, indices) — closes the legacy
            // has_multiple_outputs gap.
            Self::Arange                => m!("TENSOR_ARANGE",             TensorCreationUtility,    multi=false, square=false),
            Self::Linspace              => m!("TENSOR_LINSPACE",           TensorCreationUtility,    multi=false, square=false),
            Self::Rand                  => m!("TENSOR_RAND",               TensorCreationUtility,    multi=false, square=false),
            Self::Clone                 => m!("TENSOR_CLONE",              TensorCreationUtility,    multi=false, square=false),
            Self::Identity              => m!("TENSOR_IDENTITY",           TensorCreationUtility,    multi=false, square=false),
            Self::Index                 => m!("TENSOR_INDEX",              TensorCreationUtility,    multi=false, square=false),
            Self::Concat                => m!("TENSOR_CONCAT",             TensorCreationUtility,    multi=false, square=false),
            Self::Stack                 => m!("TENSOR_STACK",              TensorCreationUtility,    multi=false, square=false),
            Self::BroadcastToShape      => m!("TENSOR_BROADCAST_TO_SHAPE", TensorCreationUtility,    multi=false, square=false),
            Self::Squeeze               => m!("TENSOR_SQUEEZE",            TensorCreationUtility,    multi=false, square=false),
            Self::Cmp                   => m!("TENSOR_CMP",                TensorCreationUtility,    multi=false, square=false),
            Self::Where                 => m!("TENSOR_WHERE",              TensorCreationUtility,    multi=false, square=false),
            Self::Clamp                 => m!("TENSOR_CLAMP",              TensorCreationUtility,    multi=false, square=false),
            Self::Cast                  => m!("TENSOR_CAST",               TensorCreationUtility,    multi=false, square=false),
            Self::MaskedFill            => m!("TENSOR_MASKED_FILL",        TensorCreationUtility,    multi=false, square=false),
            Self::Lerp                  => m!("TENSOR_LERP",               TensorCreationUtility,    multi=false, square=false),
            Self::Dot                   => m!("TENSOR_DOT",                TensorCreationUtility,    multi=false, square=false),
            Self::Conv                  => m!("TENSOR_CONV",               TensorCreationUtility,    multi=false, square=false),
            Self::BatchMatmul           => m!("TENSOR_BATCH_MATMUL",       TensorCreationUtility,    multi=false, square=false),
            Self::Einsum                => m!("TENSOR_EINSUM",             TensorCreationUtility,    multi=false, square=false),
            Self::Outer                 => m!("TENSOR_OUTER",              TensorCreationUtility,    multi=false, square=false),
            Self::Cholesky              => m!("TENSOR_CHOLESKY",           TensorCreationUtility,    multi=false, square=true),
            Self::Argmax                => m!("TENSOR_ARGMAX",             TensorCreationUtility,    multi=false, square=false),
            Self::Topk                  => m!("TENSOR_TOPK",               TensorCreationUtility,    multi=true,  square=false),
            Self::Cumulative            => m!("TENSOR_CUMULATIVE",         TensorCreationUtility,    multi=false, square=false),
            Self::Softmax               => m!("TENSOR_SOFTMAX",            TensorCreationUtility,    multi=false, square=false),
            Self::LayerNorm             => m!("TENSOR_LAYER_NORM",         TensorCreationUtility,    multi=false, square=false),
        }
    }

    /// Returns the mnemonic string for this tensor sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category of this tensor sub-opcode.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this operation produces multiple outputs.
    #[inline]
    pub fn has_multiple_outputs(self) -> bool {
        self.meta().has_multiple_outputs
    }

    /// Returns true if this operation requires square input.
    #[inline]
    pub fn requires_square(self) -> bool {
        self.meta().requires_square
    }
}

// ============================================================================
// ML Extended Sub-Opcodes
// ============================================================================

/// ML extended sub-opcodes for use with `MlExtended` (0xFD) prefix.
///
/// Provides specialized ML/AI operations separated from tensor ops:
/// - Tokenizer operations for text processing
/// - Sampling operations for inference
/// - Inference utilities for LLM serving
/// - Distributed training operations
///
/// # Encoding
///
/// ```text
/// [0xFD] [sub_opcode:u8] [operands...]
/// ```
///
/// # Example
///
/// ```text
/// // Encode text to tokens
/// MlExtended TokenizerEncode dst:r0, tokenizer:r1, text:r2
///
/// // Top-p sampling
/// MlExtended SampleTopP dst:r0, logits:r1, p:r2
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum MlSubOpcode {    // ========================================================================
    // Tokenizer Operations (0x00-0x0F)
    // ========================================================================
    /// Load BPE tokenizer from files.
    ///
    /// Format: `dst:reg, vocab_path:reg, merges_path:reg`
    TokenizerLoadBpe = 0x00,

    /// Load pretrained tokenizer by model name.
    ///
    /// Format: `dst:reg, model_name:reg`
    TokenizerLoadPretrained = 0x01,

    /// Encode text to tokens.
    ///
    /// Format: `dst:reg, tokenizer:reg, text:reg`
    TokenizerEncode = 0x02,

    /// Decode tokens to text.
    ///
    /// Format: `dst:reg, tokenizer:reg, tokens:reg`
    TokenizerDecode = 0x03,

    /// Load SentencePiece model.
    ///
    /// Format: `dst:reg, model_path:reg`
    TokenizerLoadSpm = 0x04,

    /// Encode with SentencePiece.
    ///
    /// Format: `dst:reg, tokenizer:reg, text:reg`
    TokenizerSpmEncode = 0x05,

    /// Decode with SentencePiece.
    ///
    /// Format: `dst:reg, tokenizer:reg, tokens:reg`
    TokenizerSpmDecode = 0x06,

    // ========================================================================
    // Sampling Operations (0x10-0x1F)
    // ========================================================================
    /// Top-p (nucleus) sampling.
    ///
    /// Format: `dst:reg, logits:reg, p:reg`
    SampleTopP = 0x10,

    /// Temperature sampling.
    ///
    /// Format: `dst:reg, logits:reg, temperature:reg`
    SampleTemperature = 0x11,

    /// Paged attention for KV cache.
    ///
    /// Format: `dst:reg, q:reg, kv_cache:reg, block_table:reg, context_len:reg`
    PagedAttention = 0x12,

    /// Top-k sampling.
    ///
    /// Format: `dst:reg, logits:reg, k:reg`
    SampleTopK = 0x13,

    /// Combined top-k + top-p sampling.
    ///
    /// Format: `dst:reg, logits:reg, k:reg, p:reg`
    SampleTopKTopP = 0x14,

    /// Repetition penalty.
    ///
    /// Format: `dst:reg, logits:reg, past_tokens:reg, penalty:reg`
    RepetitionPenalty = 0x15,

    // ========================================================================
    // Inference Utility Operations (0x20-0x2F)
    // ========================================================================
    /// Parse tool call from action string.
    ///
    /// Format: `dst:reg, action:reg`
    ParseToolCall = 0x20,

    /// Format value for display.
    ///
    /// Format: `dst:reg, value:reg`
    FormatValue = 0x21,

    /// Quantized matrix multiplication.
    ///
    /// Format: `dst:reg, input:reg, weight:reg, scale:reg, zero_point:reg`
    QuantizedMatmul = 0x22,

    /// Generate unique request ID.
    ///
    /// Format: `dst:reg`
    GenerateRequestId = 0x23,

    /// Convert JSON schema to JSON.
    ///
    /// Format: `dst:reg, schema:reg`
    JsonSchemaToJson = 0x24,

    /// Convert function schema to JSON.
    ///
    /// Format: `dst:reg, schema:reg`
    FunctionSchemaToJson = 0x25,

    /// Parse function calls from response.
    ///
    /// Format: `dst:reg, response:reg`
    ParseFunctionCalls = 0x26,

    /// KV cache operations.
    ///
    /// Format: `dst:reg, op:u8, cache:reg, [operands...]`
    /// op: 0=create, 1=append, 2=truncate, 3=clear
    KvCacheOp = 0x27,

    /// Speculative decoding accept/reject.
    ///
    /// Format: `dst:reg, draft_tokens:reg, target_probs:reg`
    SpeculativeVerify = 0x28,

    // ========================================================================
    // Distributed/Collective Operations (0x30-0x3F)
    // ========================================================================
    /// All-reduce: reduce tensor across all ranks and distribute result.
    ///
    /// Format: `dst:reg, tensor:reg, group:reg, op:u8`
    /// Op: 0=Sum, 1=Mean, 2=Max, 3=Min, 4=Prod
    AllReduce = 0x30,

    /// All-gather: gather tensors from all ranks to all ranks.
    ///
    /// Format: `dst:reg, tensor:reg, group:reg`
    AllGather = 0x31,

    /// Broadcast: send tensor from src rank to all ranks.
    ///
    /// Format: `dst:reg, tensor:reg, src:reg, group:reg`
    Broadcast = 0x32,

    /// Reduce-scatter: reduce then scatter result.
    ///
    /// Format: `dst:reg, tensor:reg, group:reg, op:u8`
    ReduceScatter = 0x33,

    /// Barrier: synchronize all ranks.
    ///
    /// Format: `group:reg`
    Barrier = 0x34,

    /// Pmap parallel sum collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapPsum = 0x35,

    /// Pmap parallel mean collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapPmean = 0x36,

    /// Pmap parallel max collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapPmax = 0x37,

    /// Pmap all-gather collective.
    ///
    /// Format: `dst:reg, tensor:reg, axis_name:reg`
    PmapAllGather = 0x38,

    /// Vmap transformation.
    ///
    /// Format: `dst:reg, func:reg, in_axes:reg, out_axes:reg`
    VmapTransform = 0x39,

    /// Pmap transformation.
    ///
    /// Format: `dst:reg, func:reg, axis_name:reg, in_axes:reg, out_axes:reg`
    PmapTransform = 0x3A,

    // ========================================================================
    // Process Group Operations (0x40-0x4F)
    // ========================================================================
    /// Get the world process group (all ranks).
    ///
    /// Format: `dst:reg`
    DistWorldGroup = 0x40,

    /// Create a new process group from a subset of ranks.
    ///
    /// Format: `dst:reg, ranks:reg`
    DistNewGroup = 0x41,

    /// Get the rank of the current process in a group.
    ///
    /// Format: `dst:reg, group:reg`
    DistGetRank = 0x42,

    /// Get the world size (total number of ranks).
    ///
    /// Format: `dst:reg`
    DistWorldSize = 0x43,

    /// Get the local rank (within a node).
    ///
    /// Format: `dst:reg`
    DistLocalRank = 0x44,

    // ========================================================================
    // Point-to-Point Operations (0x50-0x5F)
    // ========================================================================
    /// Send tensor to a specific rank.
    ///
    /// Format: `tensor:reg, dst_rank:reg, group:reg`
    P2PSend = 0x50,

    /// Receive tensor from a specific rank.
    ///
    /// Format: `dst:reg, src_rank:reg, group:reg`
    P2PRecv = 0x51,

    /// Async send (returns handle).
    ///
    /// Format: `handle:reg, tensor:reg, dst_rank:reg, group:reg`
    P2PIsend = 0x52,

    /// Async receive (returns handle).
    ///
    /// Format: `handle:reg, dst:reg, src_rank:reg, group:reg`
    P2PIrecv = 0x53,

    /// Wait for async operation.
    ///
    /// Format: `handle:reg`
    P2PWait = 0x54,

    // ========================================================================
    // Gradient Operations (0x60-0x6F)
    // ========================================================================
    /// Bucket gradients for communication efficiency.
    ///
    /// Format: `dst:reg, gradients:reg, bucket_size:reg`
    BucketGradients = 0x60,

    /// Get gradient from a parameter.
    ///
    /// Format: `dst:reg, param:reg`
    GetGrad = 0x61,

    /// Set gradient on a parameter.
    ///
    /// Format: `param:reg, grad:reg`
    SetGrad = 0x62,

    /// Execute backward pass on a module.
    ///
    /// Format: `dst:reg, module:reg, grad_output:reg`
    ModuleBackward = 0x63,

    /// Zero gradients.
    ///
    /// Format: `params:reg`
    ZeroGrad = 0x64,

    /// Gradient clipping.
    ///
    /// Format: `params:reg, max_norm:reg`
    ClipGradNorm = 0x65,

    /// Begin forward-mode autodiff (JVP - Jacobian-Vector Product).
    ///
    /// Format: `dst:reg, primals:reg, tangents:reg`
    JvpBegin = 0x66,

    /// End forward-mode autodiff scope.
    ///
    /// Format: `dst:reg, scope:reg`
    JvpEnd = 0x67,

    /// Register custom gradient function.
    ///
    /// Format: `dst:reg, forward_fn:reg, backward_fn:reg`
    GradCustom = 0x68,

    /// Zero out tangent vectors (forward-mode specific).
    ///
    /// Format: `tangents:reg`
    GradZeroTangent = 0x69,

    /// Recompute forward pass during backward (activation checkpointing).
    ///
    /// Format: `dst:reg, checkpoint:reg, grad_output:reg`
    GradRecompute = 0x6A,

    /// Begin a recording with an explicit primal register and its tangent.
    ///
    /// Format: `dst:reg, primal:reg, tangent:reg`
    JvpSeed = 0x6B,

    /// Return the tangent of the designated output and retire its forward scope.
    ///
    /// Format: `dst:reg, scope:reg, output:reg`
    JvpFinish = 0x6C,

    /// Push an enabled or disabled recording policy. Operands: destination, Bool.
    GradScopePush = 0x6D,
    /// Enter inference mode, which excludes recording until this guard closes.
    GradScopeInference = 0x6E,
    /// Restore the previous recording policy using the innermost guard's token.
    GradScopePop = 0x6F,
    /// Open a second-order tape for the coordinates of a borrowed Float list.
    HessianBegin = 0x90,
    /// Read the exact row-major Hessian and retire the matching tape.
    HessianFinish = 0x91,
    /// Apply the recorded Hessian to one Float direction without allocating a matrix.
    HessianProduct = 0x92,

    // ========================================================================
    // Actor/Mesh Operations (0x70-0x7F)
    // ========================================================================
    /// Select actors from a mesh by coordinates.
    ///
    /// Format: `dst:reg, mesh:reg, coords:reg`
    MeshSelect = 0x70,

    /// Create a new actor ID.
    ///
    /// Format: `dst:reg`
    ActorNewId = 0x71,

    /// Create actor mesh.
    ///
    /// Format: `dst:reg, shape:reg`
    MeshCreate = 0x72,

    /// Get mesh shape.
    ///
    /// Format: `dst:reg, mesh:reg`
    MeshShape = 0x73,

    // ========================================================================
    // RDMA Operations (0x80-0x8F)
    // ========================================================================
    /// Create an RDMA reference to a tensor.
    ///
    /// Format: `dst:reg, tensor:reg`
    RdmaCreateRef = 0x80,

    /// Fetch tensor data via RDMA.
    ///
    /// Format: `dst:reg, rdma_ref:reg`
    RdmaFetch = 0x81,

    /// Write tensor data via RDMA.
    ///
    /// Format: `rdma_ref:reg, tensor:reg`
    RdmaWrite = 0x82,

    /// Check if RDMA reference is still valid.
    ///
    /// Format: `dst:reg, rdma_ref:reg`
    RdmaCheckValid = 0x83,
}

// =========================================================================
// MlSubOpcode metadata — one row per variant.
//
// The legacy implementation maintained four parallel match-arm
// methods (`mnemonic`, `category`, `is_collective`, `is_p2p`).
// `category()` was driven by `match self as u8` over 16-byte
// windows so renumbering a variant could silently move it
// between bands.
//
// Same drift-collapse pattern as ArithSubOpcode.meta()
// (06d64018d), TensorSubOpcode (79369267d), GpuSubOpcode
// (dd84a929b), SystemSubOpcode (60b4cc3b9), MathSubOpcode
// (4b2792881), KernelRule (ec9cfc411).
// =========================================================================

/// Functional band an `MlSubOpcode` belongs to.  Bands are stamped
/// per-variant in `meta()` rather than inferred from byte-range
/// arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MlCategory {
    /// BPE / SentencePiece tokenizer load + encode + decode.
    TokenizerOperations,
    /// `SampleTopP` / `SampleTopK` / `RepetitionPenalty` /
    /// `PagedAttention` etc.
    SamplingOperations,
    /// `ParseToolCall` / `FormatValue` / `KvCacheOp` /
    /// `SpeculativeVerify` / JSON schema bridges.
    InferenceUtility,
    /// `AllReduce` / `AllGather` / `Broadcast` / `Barrier` /
    /// pmap collectives + `Vmap*Transform` / `Pmap*Transform`
    /// higher-order transformations.
    DistributedCollective,
    /// `DistWorldGroup` / `DistNewGroup` / `DistGetRank` /
    /// `DistWorldSize` / `DistLocalRank`.
    ProcessGroup,
    /// `P2PSend` / `P2PRecv` / `P2PIsend` / `P2PIrecv` / `P2PWait`.
    PointToPoint,
    /// `BucketGradients` / `GetGrad` / `SetGrad` /
    /// `ModuleBackward` / `ZeroGrad` / `ClipGradNorm` / JVP
    /// scopes / `GradCustom` / `GradRecompute` / Hessian operations.
    GradientOperations,
    /// `MeshSelect` / `ActorNewId` / `MeshCreate` / `MeshShape`.
    ActorMesh,
    /// `RdmaCreateRef` / `RdmaFetch` / `RdmaWrite` /
    /// `RdmaCheckValid`.
    Rdma,
}

impl MlCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::TokenizerOperations    => "Tokenizer Operations",
            Self::SamplingOperations     => "Sampling Operations",
            Self::InferenceUtility       => "Inference Utility Operations",
            Self::DistributedCollective  => "Distributed/Collective Operations",
            Self::ProcessGroup           => "Process Group Operations",
            Self::PointToPoint           => "Point-to-Point Operations",
            Self::GradientOperations     => "Gradient Operations",
            Self::ActorMesh              => "Actor/Mesh Operations",
            Self::Rdma                   => "RDMA Operations",
        }
    }
}

/// Co-located metadata for one `MlSubOpcode` variant.
///
/// Every reference-data field a caller might ask for is captured
/// here; `MlSubOpcode::meta()` is the only site that constructs
/// values of this type.
#[derive(Debug, Clone, Copy)]
pub struct MlOpMeta {
    /// All-caps mnemonic prefixed with `"ML_"`.
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: MlCategory,
    /// True for cross-rank collectives that produce the same
    /// result on all participating ranks (all-reduce / all-gather
    /// / broadcast / reduce-scatter / barrier / pmap-aggregates).
    /// `Vmap*Transform` / `Pmap*Transform` are higher-order
    /// transformations that *produce* collective-using functions
    /// rather than performing the collective themselves —
    /// intentionally excluded.
    pub is_collective: bool,
    /// True for synchronous and async point-to-point primitives
    /// (`P2PSend` / `P2PRecv` / `P2PIsend` / `P2PIrecv` /
    /// `P2PWait`).
    pub is_p2p: bool,
}

impl MlSubOpcode {
    /// Creates an ML sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Tokenizer Operations
            0x00 => Some(Self::TokenizerLoadBpe),
            0x01 => Some(Self::TokenizerLoadPretrained),
            0x02 => Some(Self::TokenizerEncode),
            0x03 => Some(Self::TokenizerDecode),
            0x04 => Some(Self::TokenizerLoadSpm),
            0x05 => Some(Self::TokenizerSpmEncode),
            0x06 => Some(Self::TokenizerSpmDecode),
            // Sampling Operations
            0x10 => Some(Self::SampleTopP),
            0x11 => Some(Self::SampleTemperature),
            0x12 => Some(Self::PagedAttention),
            0x13 => Some(Self::SampleTopK),
            0x14 => Some(Self::SampleTopKTopP),
            0x15 => Some(Self::RepetitionPenalty),
            // Inference Utility Operations
            0x20 => Some(Self::ParseToolCall),
            0x21 => Some(Self::FormatValue),
            0x22 => Some(Self::QuantizedMatmul),
            0x23 => Some(Self::GenerateRequestId),
            0x24 => Some(Self::JsonSchemaToJson),
            0x25 => Some(Self::FunctionSchemaToJson),
            0x26 => Some(Self::ParseFunctionCalls),
            0x27 => Some(Self::KvCacheOp),
            0x28 => Some(Self::SpeculativeVerify),
            // Distributed/Collective Operations
            0x30 => Some(Self::AllReduce),
            0x31 => Some(Self::AllGather),
            0x32 => Some(Self::Broadcast),
            0x33 => Some(Self::ReduceScatter),
            0x34 => Some(Self::Barrier),
            0x35 => Some(Self::PmapPsum),
            0x36 => Some(Self::PmapPmean),
            0x37 => Some(Self::PmapPmax),
            0x38 => Some(Self::PmapAllGather),
            0x39 => Some(Self::VmapTransform),
            0x3A => Some(Self::PmapTransform),
            // Process Group Operations
            0x40 => Some(Self::DistWorldGroup),
            0x41 => Some(Self::DistNewGroup),
            0x42 => Some(Self::DistGetRank),
            0x43 => Some(Self::DistWorldSize),
            0x44 => Some(Self::DistLocalRank),
            // Point-to-Point Operations
            0x50 => Some(Self::P2PSend),
            0x51 => Some(Self::P2PRecv),
            0x52 => Some(Self::P2PIsend),
            0x53 => Some(Self::P2PIrecv),
            0x54 => Some(Self::P2PWait),
            // Gradient Operations
            0x60 => Some(Self::BucketGradients),
            0x61 => Some(Self::GetGrad),
            0x62 => Some(Self::SetGrad),
            0x63 => Some(Self::ModuleBackward),
            0x64 => Some(Self::ZeroGrad),
            0x65 => Some(Self::ClipGradNorm),
            0x66 => Some(Self::JvpBegin),
            0x67 => Some(Self::JvpEnd),
            0x68 => Some(Self::GradCustom),
            0x69 => Some(Self::GradZeroTangent),
            0x6A => Some(Self::GradRecompute),
            0x6B => Some(Self::JvpSeed),
            0x6C => Some(Self::JvpFinish),
            0x6D => Some(Self::GradScopePush),
            0x6E => Some(Self::GradScopeInference),
            0x6F => Some(Self::GradScopePop),
            0x90 => Some(Self::HessianBegin),
            0x91 => Some(Self::HessianFinish),
            0x92 => Some(Self::HessianProduct),
            // Actor/Mesh Operations
            0x70 => Some(Self::MeshSelect),
            0x71 => Some(Self::ActorNewId),
            0x72 => Some(Self::MeshCreate),
            0x73 => Some(Self::MeshShape),
            // RDMA Operations
            0x80 => Some(Self::RdmaCreateRef),
            0x81 => Some(Self::RdmaFetch),
            0x82 => Some(Self::RdmaWrite),
            0x83 => Some(Self::RdmaCheckValid),
            _ => None,
        }
    }

    /// Returns the byte value of this ML sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `is_collective` / `is_p2p`.  Sibling accessors are
    /// `#[inline]` projections through this method's return value.
    pub const fn meta(self) -> MlOpMeta {
        use MlCategory::{
            ActorMesh, DistributedCollective, GradientOperations, InferenceUtility,
            PointToPoint, ProcessGroup, Rdma, SamplingOperations, TokenizerOperations,
        };

        // Field order: mnemonic, category, is_collective, is_p2p.
        macro_rules! m {
            ($mn:expr, $cat:ident, coll=$coll:literal, p2p=$p2p:literal $(,)?) => {
                MlOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    is_collective: $coll,
                    is_p2p: $p2p,
                }
            };
        }

        match self {
            // ===== Tokenizer Operations (0x00-0x0F) =====
            Self::TokenizerLoadBpe        => m!("ML_TOKENIZER_LOAD_BPE",        TokenizerOperations,   coll=false, p2p=false),
            Self::TokenizerLoadPretrained => m!("ML_TOKENIZER_LOAD_PRETRAINED", TokenizerOperations,   coll=false, p2p=false),
            Self::TokenizerEncode         => m!("ML_TOKENIZER_ENCODE",          TokenizerOperations,   coll=false, p2p=false),
            Self::TokenizerDecode         => m!("ML_TOKENIZER_DECODE",          TokenizerOperations,   coll=false, p2p=false),
            Self::TokenizerLoadSpm        => m!("ML_TOKENIZER_LOAD_SPM",        TokenizerOperations,   coll=false, p2p=false),
            Self::TokenizerSpmEncode      => m!("ML_TOKENIZER_SPM_ENCODE",      TokenizerOperations,   coll=false, p2p=false),
            Self::TokenizerSpmDecode      => m!("ML_TOKENIZER_SPM_DECODE",      TokenizerOperations,   coll=false, p2p=false),

            // ===== Sampling Operations (0x10-0x1F) =====
            Self::SampleTopP              => m!("ML_SAMPLE_TOP_P",              SamplingOperations,    coll=false, p2p=false),
            Self::SampleTemperature       => m!("ML_SAMPLE_TEMPERATURE",        SamplingOperations,    coll=false, p2p=false),
            Self::PagedAttention          => m!("ML_PAGED_ATTENTION",           SamplingOperations,    coll=false, p2p=false),
            Self::SampleTopK              => m!("ML_SAMPLE_TOP_K",              SamplingOperations,    coll=false, p2p=false),
            Self::SampleTopKTopP          => m!("ML_SAMPLE_TOP_K_TOP_P",        SamplingOperations,    coll=false, p2p=false),
            Self::RepetitionPenalty       => m!("ML_REPETITION_PENALTY",        SamplingOperations,    coll=false, p2p=false),

            // ===== Inference Utility (0x20-0x2F) =====
            Self::ParseToolCall           => m!("ML_PARSE_TOOL_CALL",           InferenceUtility,      coll=false, p2p=false),
            Self::FormatValue             => m!("ML_FORMAT_VALUE",              InferenceUtility,      coll=false, p2p=false),
            Self::QuantizedMatmul         => m!("ML_QUANTIZED_MATMUL",          InferenceUtility,      coll=false, p2p=false),
            Self::GenerateRequestId       => m!("ML_GENERATE_REQUEST_ID",       InferenceUtility,      coll=false, p2p=false),
            Self::JsonSchemaToJson        => m!("ML_JSON_SCHEMA_TO_JSON",       InferenceUtility,      coll=false, p2p=false),
            Self::FunctionSchemaToJson    => m!("ML_FUNCTION_SCHEMA_TO_JSON",   InferenceUtility,      coll=false, p2p=false),
            Self::ParseFunctionCalls      => m!("ML_PARSE_FUNCTION_CALLS",      InferenceUtility,      coll=false, p2p=false),
            Self::KvCacheOp               => m!("ML_KV_CACHE_OP",               InferenceUtility,      coll=false, p2p=false),
            Self::SpeculativeVerify       => m!("ML_SPECULATIVE_VERIFY",        InferenceUtility,      coll=false, p2p=false),

            // ===== Distributed/Collective (0x30-0x3F) =====
            // Vmap*Transform / Pmap*Transform are higher-order
            // transformations and intentionally NOT tagged
            // is_collective.
            Self::AllReduce               => m!("ML_ALL_REDUCE",                DistributedCollective, coll=true,  p2p=false),
            Self::AllGather               => m!("ML_ALL_GATHER",                DistributedCollective, coll=true,  p2p=false),
            Self::Broadcast               => m!("ML_BROADCAST",                 DistributedCollective, coll=true,  p2p=false),
            Self::ReduceScatter           => m!("ML_REDUCE_SCATTER",            DistributedCollective, coll=true,  p2p=false),
            Self::Barrier                 => m!("ML_BARRIER",                   DistributedCollective, coll=true,  p2p=false),
            Self::PmapPsum                => m!("ML_PMAP_PSUM",                 DistributedCollective, coll=true,  p2p=false),
            Self::PmapPmean               => m!("ML_PMAP_PMEAN",                DistributedCollective, coll=true,  p2p=false),
            Self::PmapPmax                => m!("ML_PMAP_PMAX",                 DistributedCollective, coll=true,  p2p=false),
            Self::PmapAllGather           => m!("ML_PMAP_ALL_GATHER",           DistributedCollective, coll=true,  p2p=false),
            Self::VmapTransform           => m!("ML_VMAP_TRANSFORM",            DistributedCollective, coll=false, p2p=false),
            Self::PmapTransform           => m!("ML_PMAP_TRANSFORM",            DistributedCollective, coll=false, p2p=false),

            // ===== Process Group (0x40-0x4F) =====
            Self::DistWorldGroup          => m!("ML_DIST_WORLD_GROUP",          ProcessGroup,          coll=false, p2p=false),
            Self::DistNewGroup            => m!("ML_DIST_NEW_GROUP",            ProcessGroup,          coll=false, p2p=false),
            Self::DistGetRank             => m!("ML_DIST_GET_RANK",             ProcessGroup,          coll=false, p2p=false),
            Self::DistWorldSize           => m!("ML_DIST_WORLD_SIZE",           ProcessGroup,          coll=false, p2p=false),
            Self::DistLocalRank           => m!("ML_DIST_LOCAL_RANK",           ProcessGroup,          coll=false, p2p=false),

            // ===== Point-to-Point (0x50-0x5F) =====
            Self::P2PSend                 => m!("ML_P2P_SEND",                  PointToPoint,          coll=false, p2p=true),
            Self::P2PRecv                 => m!("ML_P2P_RECV",                  PointToPoint,          coll=false, p2p=true),
            Self::P2PIsend                => m!("ML_P2P_ISEND",                 PointToPoint,          coll=false, p2p=true),
            Self::P2PIrecv                => m!("ML_P2P_IRECV",                 PointToPoint,          coll=false, p2p=true),
            Self::P2PWait                 => m!("ML_P2P_WAIT",                  PointToPoint,          coll=false, p2p=true),

            // ===== Gradient Operations (0x60-0x6F) =====
            Self::BucketGradients         => m!("ML_BUCKET_GRADIENTS",          GradientOperations,    coll=false, p2p=false),
            Self::GetGrad                 => m!("ML_GET_GRAD",                  GradientOperations,    coll=false, p2p=false),
            Self::SetGrad                 => m!("ML_SET_GRAD",                  GradientOperations,    coll=false, p2p=false),
            Self::ModuleBackward          => m!("ML_MODULE_BACKWARD",           GradientOperations,    coll=false, p2p=false),
            Self::ZeroGrad                => m!("ML_ZERO_GRAD",                 GradientOperations,    coll=false, p2p=false),
            Self::ClipGradNorm            => m!("ML_CLIP_GRAD_NORM",            GradientOperations,    coll=false, p2p=false),
            Self::JvpBegin                => m!("ML_JVP_BEGIN",                 GradientOperations,    coll=false, p2p=false),
            Self::JvpEnd                  => m!("ML_JVP_END",                   GradientOperations,    coll=false, p2p=false),
            Self::GradCustom              => m!("ML_GRAD_CUSTOM",               GradientOperations,    coll=false, p2p=false),
            Self::GradZeroTangent         => m!("ML_GRAD_ZERO_TANGENT",         GradientOperations,    coll=false, p2p=false),
            Self::GradRecompute           => m!("ML_GRAD_RECOMPUTE",            GradientOperations,    coll=false, p2p=false),
            Self::JvpSeed                 => m!("ML_JVP_SEED",                  GradientOperations,    coll=false, p2p=false),
            Self::JvpFinish               => m!("ML_JVP_FINISH",                GradientOperations,    coll=false, p2p=false),
            Self::GradScopePush           => m!("ML_GRAD_SCOPE_PUSH",           GradientOperations,    coll=false, p2p=false),
            Self::GradScopeInference      => m!("ML_GRAD_SCOPE_INFERENCE",      GradientOperations,    coll=false, p2p=false),
            Self::HessianBegin            => m!("ML_HESSIAN_BEGIN",             GradientOperations,    coll=false, p2p=false),
            Self::HessianProduct          => m!("ML_HESSIAN_PRODUCT",           GradientOperations,    coll=false, p2p=false),
            Self::HessianFinish           => m!("ML_HESSIAN_FINISH",            GradientOperations,    coll=false, p2p=false),
            Self::GradScopePop            => m!("ML_GRAD_SCOPE_POP",            GradientOperations,    coll=false, p2p=false),

            // ===== Actor/Mesh (0x70-0x7F) =====
            Self::MeshSelect              => m!("ML_MESH_SELECT",               ActorMesh,             coll=false, p2p=false),
            Self::ActorNewId              => m!("ML_ACTOR_NEW_ID",              ActorMesh,             coll=false, p2p=false),
            Self::MeshCreate              => m!("ML_MESH_CREATE",               ActorMesh,             coll=false, p2p=false),
            Self::MeshShape               => m!("ML_MESH_SHAPE",                ActorMesh,             coll=false, p2p=false),

            // ===== RDMA (0x80-0x8F) =====
            Self::RdmaCreateRef           => m!("ML_RDMA_CREATE_REF",           Rdma,                  coll=false, p2p=false),
            Self::RdmaFetch               => m!("ML_RDMA_FETCH",                Rdma,                  coll=false, p2p=false),
            Self::RdmaWrite               => m!("ML_RDMA_WRITE",                Rdma,                  coll=false, p2p=false),
            Self::RdmaCheckValid          => m!("ML_RDMA_CHECK_VALID",          Rdma,                  coll=false, p2p=false),
        }
    }

    /// Returns the mnemonic string for this ML sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category of this ML sub-opcode.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this is a collective operation.
    #[inline]
    pub fn is_collective(self) -> bool {
        self.meta().is_collective
    }

    /// Returns true if this is a point-to-point operation.
    #[inline]
    pub fn is_p2p(self) -> bool {
        self.meta().is_p2p
    }
}

// ============================================================================
// FFI Extended Sub-Opcodes
// ============================================================================

/// System extended sub-opcodes for use with `FfiExtended` (0xBC) prefix.
///
/// This gateway covers foreign calls, symbol lookup, marshalling,
/// error state, memory and callbacks. Other system operations have their
/// own gateways, including `MemExtended`, `TimeExtended` and `SysExtended`.
/// The decoder rejects unassigned bytes in this gateway.
///
/// | Assigned bytes | Category |
/// |----------------|----------|
/// | 0x00–0x02 | Symbol resolution |
/// | 0x10–0x17 | Calling conventions |
/// | 0x20–0x27 | Marshalling |
/// | 0x30–0x33 | Error handling |
/// | 0x40–0x46 | C memory operations |
/// | 0x4D–0x4F | Foreign record fields |
/// | 0x50–0x51 | Callbacks |
///
/// # Encoding
///
/// ```text
/// [0xBC] [sub_opcode:u8] [operands...]
/// ```
///
/// # Example
///
/// ```text
/// // Call getpid() from libc (genuine FFI, 0x10 range)
/// FfiExtended CallFfiC symbol_idx:u32, arg_count:0, ret_reg:r0
///
/// // Call printf with variadic args
/// FfiExtended CallFfiVariadic symbol_idx:u32, arg_count:2, ret_reg:r0
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum SystemSubOpcode {
    // ========================================================================
    // Symbol Resolution (0x00-0x0F)
    // ========================================================================
    /// Resolve FFI symbol and cache address.
    ///
    /// Format: `dst:reg, symbol_idx:u32`
    /// Returns: Pointer to resolved symbol (cached for subsequent calls)
    LoadSymbol = 0x00,

    /// Get library handle.
    ///
    /// Format: `dst:reg, library_idx:u16`
    /// Returns: Library handle or null if not loaded
    GetLibrary = 0x01,

    /// Check if symbol is resolved.
    ///
    /// Format: `dst:reg, symbol_idx:u32`
    /// Returns: true if symbol is resolved, false otherwise
    IsSymbolResolved = 0x02,

    // ========================================================================
    // C Calling Convention (0x10-0x1F)
    // ========================================================================
    /// Call with C calling convention.
    ///
    /// Format: `symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// The C calling convention is the default on most Unix systems.
    CallFfiC = 0x10,

    /// Call with stdcall convention (Windows).
    ///
    /// Format: `symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// Callee cleans up the stack.
    CallFfiStdcall = 0x11,

    /// Call with System V AMD64 ABI.
    ///
    /// Format: `symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// First 6 args in registers, rest on stack.
    CallFfiSysV64 = 0x12,

    /// Call with fastcall convention (Windows).
    ///
    /// Format: `symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// First 2 args in registers (ECX, EDX).
    CallFfiFastcall = 0x13,

    /// Call with variadic convention (printf-style).
    ///
    /// Format: `symbol_idx:u32, fixed_count:u8, variadic_count:u8, ret_reg:reg, [arg_regs...]`
    /// First fixed_count args are typed, remaining are variadic.
    CallFfiVariadic = 0x14,

    /// Indirect call through function pointer.
    ///
    /// Format: `ptr_reg:reg, signature_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// Calls the function at the address in ptr_reg.
    CallFfiIndirect = 0x15,

    /// Call with ARM64 AAPCS calling convention.
    ///
    /// Format: `symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// ARM64 Procedure Call Standard - first 8 args in X0-X7/V0-V7 registers.
    CallFfiAarch64 = 0x16,

    /// Call with Windows ARM64 calling convention.
    ///
    /// Format: `symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...]`
    /// Windows ARM64 follows a variant of AAPCS with some differences.
    CallFfiWin64Arm64 = 0x17,

    // ========================================================================
    // Marshalling (0x20-0x2F)
    // ========================================================================
    /// Marshal Verum value to C representation.
    ///
    /// Format: `dst:reg, src:reg, c_type:u8`
    /// c_type: 0=i8, 1=i16, 2=i32, 3=i64, 4=u8, 5=u16, 6=u32, 7=u64,
    ///  8=f32, 9=f64, 10=ptr, 11=bool, 12=void
    MarshalToC = 0x20,

    /// Marshal C value to Verum representation.
    ///
    /// Format: `dst:reg, src:reg, c_type:u8`
    /// Converts C representation back to Verum value.
    MarshalFromC = 0x21,

    /// Marshal string to C (null-terminated).
    ///
    /// Format: `dst:reg, src:reg`
    /// Returns pointer to null-terminated UTF-8 string (caller must free).
    StringToC = 0x22,

    /// Marshal C string to Verum Text.
    ///
    /// Format: `dst:reg, src:reg`
    /// Copies null-terminated C string into Verum Text.
    StringFromC = 0x23,

    /// Marshal array to C pointer.
    ///
    /// Format: `dst:reg, arr:reg, idx:reg, element_type:u8, is_mutable:u8`
    /// `dst` receives a pointer to the array data. The trailing two bytes are
    /// inline immediates, not registers.
    ArrayToC = 0x24,

    /// Marshal C array to Verum List.
    ///
    /// Format: `dst:reg, ptr:reg, len:reg, elem_type:u8`
    /// Copies C array into Verum List.
    ArrayFromC = 0x25,

    /// Marshal struct to C layout.
    ///
    /// Format: `dst:reg, src:reg, layout_idx:u32`
    /// Converts Verum record to C struct layout.
    StructToC = 0x26,

    /// Marshal C struct to Verum record.
    ///
    /// Format: `dst:reg, src:reg, layout_idx:u32`
    /// Converts C struct to Verum record.
    StructFromC = 0x27,

    // ========================================================================
    // Error Handling (0x30-0x3F)
    // ========================================================================
    /// Get errno value.
    ///
    /// Format: `dst:reg`
    /// Returns current errno value.
    GetErrno = 0x30,

    /// Set errno value.
    ///
    /// Format: `value:reg`
    /// Sets errno to the specified value.
    SetErrno = 0x31,

    /// Clear errno.
    ///
    /// Format: (no operands)
    /// Sets errno to 0.
    ClearErrno = 0x32,

    /// Get last Win32 error (Windows).
    ///
    /// Format: `dst:reg`
    /// Returns GetLastError() value.
    GetLastError = 0x33,

    // ========================================================================
    // Memory Operations (0x40-0x4F)
    // ========================================================================
    /// Allocate C memory (malloc).
    ///
    /// Format: `dst:reg, size:reg`
    /// Returns pointer to allocated memory.
    CAlloc = 0x40,

    /// Free C memory (free).
    ///
    /// Format: `ptr:reg, size:reg`
    /// Frees memory allocated by CAlloc.
    CFree = 0x41,

    /// Reallocate C memory (realloc).
    ///
    /// Format: `dst:reg, ptr:reg, size:reg`
    /// Returns pointer to reallocated memory.
    CRealloc = 0x42,

    /// Copy C memory (memcpy).
    ///
    /// Format: `dst:reg, src:reg, size:reg`
    CMemcpy = 0x43,

    /// Set C memory (memset).
    ///
    /// Format: `dst:reg, value:reg, size:reg`
    CMemset = 0x44,

    /// Move C memory (memmove) - handles overlapping regions.
    ///
    /// Format: `dst:reg, src:reg, size:reg`
    CMemmove = 0x45,

    /// Compare C memory (memcmp).
    ///
    /// Format: `dst:reg, ptr1:reg, ptr2:reg, size:reg`
    /// Returns: negative if ptr1 < ptr2, 0 if equal, positive if ptr1 > ptr2
    CMemcmp = 0x46,

    /// Read a declared scalar in a foreign record or its managed VM slot.
    StructFieldLoad = 0x4D,
    /// Replace a declared scalar in a foreign record or its managed VM slot.
    StructFieldStore = 0x4E,










    /// Get raw address of a struct field.
    ///
    /// Format: `dst:reg, obj:reg, field_offset:u16`
    /// Returns: `obj_heap_ptr + OBJECT_HEADER_SIZE + field_offset`
    ///  (or, for register-encoded scalars stored in a Value-typed
    ///  field, the address of the Value's u64 storage so atomic
    ///  sub-byte reads of the inline-int payload land correctly
    ///  on little-endian targets)
    ///
    /// Generalises ByteArrayElementAddr / TypedArrayElementAddr to
    /// the struct-field surface so `&self.field as *const T` lowers
    /// to a real heap address — required by every atomic stdlib op
    /// (AtomicU8 / AtomicU16 / AtomicU32) that takes
    /// `&self.value as *const Byte` and feeds it to the typed
    /// `atomic_load_*` / `atomic_cas_*` intrinsics. Without this,
    /// `&self.value` produces a register-encoded CBGR ref whose
    /// bit-pattern is meaningless when cast to a raw pointer (the
    /// historical bug — every Tier-0 atomic was a silent no-op).
    ///
    /// # Safety
    /// Caller must ensure obj is a valid heap-allocated object and
    /// field_offset stays within the object's data section.
    StructFieldAddr = 0x4F,

    // ========================================================================
    // Callback Support (0x50-0x5F)
    // ========================================================================
    /// Create callback trampoline.
    ///
    /// Format: `dst:reg, fn_id:u32, signature_idx:u32`
    /// Creates a C-callable function pointer that invokes Verum function.
    CreateCallback = 0x50,

    /// Free callback trampoline.
    ///
    /// Format: `trampoline:reg`
    /// Frees resources associated with callback.
    FreeCallback = 0x51,




    // ========================================================================
    // Raw Pointer Operations (0x60-0x6F)
    // ========================================================================
    // These operations bypass CBGR validation for FFI-returned raw pointers.
    // They provide direct memory access similar to C pointers.
    //

    // SAFETY: These operations are inherently unsafe. The caller must ensure:
    // - The pointer is valid and points to accessible memory
    // - The memory is properly aligned for the target type
    // - The memory is not freed or moved during the operation
    // - No data races occur when using mutable operations
    //

    // These are semantically equivalent to Rust's `*const T` and `*mut T`.
    // ========================================================================










    // ========================================================================
    // Time Operations (0x70-0x7F)
    // ========================================================================






    // ========================================================================
    // System Call Operations (0x80-0x8F)
    // ========================================================================











    // =========================================================================
    // Mach Kernel Operations (macOS)
    // =========================================================================









    // ========================================================================
    // CBGR Memory Operations (0xA0-0xAF) — tracked allocation/deallocation
    // with generation-and-epoch metadata. Distinct from the raw C allocator
    // at 0x40-0x42: these return a Result tuple `(ptr, generation, epoch)`
    // and register the allocation in the CBGR validation table.
    // ========================================================================









    // ========================================================================
    // Synchronization Primitives (0xB0-0xBF)
    // ========================================================================


}

/// Which read-modify-write a [`SyncSubOpcode::AtomicRmw`] performs.
///
/// Byte values are wire format — they are serialized into VBC operand
/// bytes and must never be renumbered.  The set mirrors the LLVM
/// `atomicrmw` binary operators Verum exposes through `core/sync/atomic.vr`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum AtomicRmwOp {
    /// `*ptr += val`
    Add = 0,
    /// `*ptr -= val`
    Sub = 1,
    /// `*ptr &= val`
    And = 2,
    /// `*ptr |= val`
    Or = 3,
    /// `*ptr ^= val`
    Xor = 4,
    /// `*ptr = val` (atomic exchange)
    Xchg = 5,
    /// Store the greater operand under signed comparison at the cell width.
    Max = 6,
    /// Store the lesser operand under signed comparison at the cell width.
    Min = 7,
    /// Store the greater operand under unsigned comparison at the cell width.
    UMax = 8,
    /// Store the lesser operand under unsigned comparison at the cell width.
    UMin = 9,
    /// Complement the conjunction, truncated to the cell width.
    Nand = 10,
}

impl AtomicRmwOp {
    /// Decode a wire byte into an operation, or `None` if unknown.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Add),
            1 => Some(Self::Sub),
            2 => Some(Self::And),
            3 => Some(Self::Or),
            4 => Some(Self::Xor),
            5 => Some(Self::Xchg),
            6 => Some(Self::Max),
            7 => Some(Self::Min),
            8 => Some(Self::UMax),
            9 => Some(Self::UMin),
            10 => Some(Self::Nand),
            _ => None,
        }
    }

    /// Wire byte for this operation.
    #[inline]
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Apply the operation to a loaded value — the ONE definition of
    /// what each `AtomicRmwOp` computes, shared by the interpreter's
    /// retry loop and by the opcode's own conformance tests so the two
    /// cannot drift.
    #[inline]
    pub fn apply(self, current: i64, operand: i64) -> i64 {
        match self {
            Self::Add => current.wrapping_add(operand),
            Self::Sub => current.wrapping_sub(operand),
            Self::And => current & operand,
            Self::Or => current | operand,
            Self::Xor => current ^ operand,
            Self::Xchg => operand,
            Self::Max => current.max(operand),
            Self::Min => current.min(operand),
            Self::UMax => (current as u64).max(operand as u64) as i64,
            Self::UMin => (current as u64).min(operand as u64) as i64,
            Self::Nand => !(current & operand),
        }
    }

    /// Encode the three registers, operation and cell format in SyncExtended.
    /// The original width bytes remain valid for untyped integer operations.
    pub fn encode(self, dst: Reg, ptr: Reg, val: Reg, size: u8) -> Instruction {
        let mut operands = Vec::with_capacity(8);
        for reg in [dst, ptr, val] {
            crate::encoding::encode_reg(reg, &mut operands);
        }
        operands.push(self.to_byte());
        operands.push(size);
        Instruction::SyncExtended {
            sub_op: SyncSubOpcode::AtomicRmw as u8,
            operands,
        }
    }
}

/// Backward-compatibility alias.  The enum was renamed
/// `FfiSubOpcode` → `SystemSubOpcode` on 2026-05-02 because the
/// 30/77 misplaced entries (Time/Sys/Mach/CBGR/Sync) made the
/// FFI name semantically wrong.  This alias preserves source
/// compatibility for the 7 consumer files (`ffi_extended.rs`,
/// `verum_codegen/src/llvm/ffi.rs`, codegen `expressions.rs` /
/// `statements.rs`, AOT `instruction.rs`, etc.) — they continue
/// to work without a token-level rename, and the underlying
/// `Instruction::FfiExtended` opcode + byte ABI is unchanged.
///
/// New code should reference `SystemSubOpcode` directly.
pub type FfiSubOpcode = SystemSubOpcode;

// ============================================================================
// Phase 1 (sub-opcode refactor) — dedicated enums for misplaced groups
// ============================================================================
//
// These enums are DEFINED here (Phase 1 prep) but not yet WIRED — full
// activation requires reclaiming a top-level Opcode byte for each new
// `Instruction::*Extended` gateway (Phase 4 of the migration plan in
// `docs/architecture/sub-opcode-refactor-plan.md`).
//
// Defining them now:
//   * Pins the byte layout (forward compatibility).
//   * Lets future codegen/interpreter/AOT diff against a stable target.
//   * Documents the canonical names users should reach for in spec
//     references, even before the dispatch path lands.
//
// Until Phase 4, the same operations remain reachable via the
// corresponding `SystemSubOpcode` byte values (0x70-0xBF range).

/// Memory-operation sub-opcodes for `Opcode::MemExtended` (0xBF) —
/// the heap/pointer family's honest home (T0852).  Bands:
/// 0x00-0x0F allocator and storage verbs, 0x10-0x1F
/// pointer arithmetic + deref leaves, 0x20-0x2F raw fixed-width
/// load/store, 0x30-0x3F byte/typed array primitives, 0x40-0x4F
/// static-mut cells.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum MemSubOpcode {
    /// Allocate heap memory (dst, size, align).
    Alloc = 0x00,
    /// Allocate zeroed heap memory (dst, size, align).
    AllocZeroed = 0x01,
    /// Deallocate heap memory (ptr, size, align).
    Dealloc = 0x02,
    /// Reallocate heap memory (dst, ptr, old_size, new_size, align).
    Realloc = 0x03,
    /// Swap two values in place (a, b).
    Swap = 0x04,
    /// Replace value, returning the old one (dst, place, value).
    Replace = 0x05,
    /// Packed byte-list allocator (red-team §4).
    NewByteList = 0x06,
    /// Query actual List storage width (dst, list), independently of T.size.
    /// Only canonical LIST/BYTE_LIST runtime carriers are accepted.
    ListStorageStride = 0x07,
    /// Read one initialized element from owned storage (dst, list, index).
    ListStorageRead = 0x08,
    /// Write one element into owned capacity (dst-unit, list, index, value).
    ListStorageWrite = 0x09,
    /// Move overlapping element ranges (dst-unit, list, source, target, count).
    ListStorageMove = 0x0A,
    /// Resize owned storage without changing initialized length; returns success.
    ListStorageResize = 0x0B,
    /// Transfer an initialized Value from a physical ring slot (dst, owner, index).
    DequeStorageTake = 0x0C,
    /// Install an owned Value in a vacant ring slot (dst-unit, owner, index, value).
    DequeStorageWrite = 0x0D,
    /// Shared projection of a live ring element (dst, owner, physical index).
    DequeStorageRef = 0x0E,
    /// Mutable projection of a live ring element (dst, owner, physical index).
    DequeStorageRefMut = 0x0F,
    /// Project a contiguous initialized span (dst, owner, physical start, length).
    DequeStorageSlice = 0x50,
    /// Project a contiguous writable span (dst, owner, physical start, length).
    DequeStorageSliceMut = 0x51,
    /// X25519: dst receives [Byte; 32] from eight scalar and eight coordinate words.
    X25519ScalarMult = 0x54,
    /// Source, destination, element count, validated scalar width.
    VolatileCopy = 0x55,
    /// Destination, scalar bits, element count, validated scalar width.
    VolatileSet = 0x56,
    /// Initialize the counters and the owned value at a Shared allocation base.
    SharedSlotInit = 0x57,
    /// Extract the value from a uniquely claimed Shared allocation.
    SharedSlotTake = 0x58,
    /// Destroy the value on the last strong release, retaining the weak counters.
    SharedSlotDrop = 0x59,
    /// Make an empty List from a validated owner's encoding and initialized length (dst, owner).
    ListStorageEmptyLike = 0x52,
    /// Resize the ring and place its first live element at zero (dst, owner, capacity).
    DequeStorageResize = 0x53,
    // -- Pointer arithmetic + deref leaves (0x10-0x1F), carried over
    //    from SystemSubOpcode 0x60-0x6C (T0852).
    /// Unsigned raw-pointer load (dst, addr, size-imm).
    DerefRaw = 0x10,
    /// Raw-pointer store (addr, value, size-imm).
    DerefMutRaw = 0x11,
    /// Pointer-of-pointer load (dst, addr).
    DerefRawPtr = 0x12,
    /// `ptr + byte_offset` (dst, ptr, offset).
    PtrAdd = 0x13,
    /// `ptr - byte_offset` (dst, ptr, offset).
    PtrSub = 0x14,
    /// `ptr_a - ptr_b` byte distance (dst, a, b).
    PtrDiff = 0x15,
    /// Null test (dst, ptr).
    PtrIsNull = 0x16,
    /// Sign-extending raw load (dst, addr, size-imm).
    DerefRawSigned = 0x17,
    /// Volatile read (dst, addr, size-imm) — T0188.
    PtrReadVolatile = 0x18,
    /// Volatile write (addr, value, size-imm) — T0188.
    PtrWriteVolatile = 0x19,
    /// Plain machine-semantics pointer read (dst, addr, size-imm) — T0108.
    PtrRead = 0x1A,
    /// Plain machine-semantics pointer write (addr, value, size-imm) — T0108.
    PtrWrite = 0x1B,
    /// Width-aware pointer add — `ptr + count × width` (T0108
    /// byte-stride law).  Emitted at CALL SITES where `ptr_add<T>`'s
    /// pointee is a concrete scalar; the baked generic wrapper keeps
    /// the legacy ×8 `PtrAdd` body for erased `T`.
    /// Format: `dst:reg, ptr:reg, count:reg, width:imm-u8`
    PtrAddT = 0x1C,
    /// Width-aware pointer sub — `ptr - count × width` (T0108).
    /// Format: `dst:reg, ptr:reg, count:reg, width:imm-u8`
    PtrSubT = 0x1D,
    /// Load the 8-byte `Value` a raw address names (dst, addr) — T1492.
    ///
    /// NOT `DerefRaw` at width 8.  That opcode answers the FFI
    /// question ("what integer do these bytes spell?") and decides
    /// between a NaN box and a C `int64_t` by inspecting the bits;
    /// a `Float` element, whose slot holds a raw IEEE double with no
    /// tag, comes back through it as an integer with the double's bit
    /// pattern.  This opcode answers the LANGUAGE question: the
    /// address names a `Value` slot — a List backing element, a record
    /// field — so the eight bytes ARE a `Value` and are taken verbatim.
    /// No exception for bridge memory: every pointer-tagged arm of
    /// `handle_deref` — the CBGR one, the variant-field one and the
    /// bridge one — already reads its target as a `Value`, and a second
    /// reader of the same storage that disagreed would be the defect
    /// this opcode exists to remove.
    DerefValue = 0x1E,
    /// Read a narrow scalar reference from managed value storage or foreign
    /// pointer storage (destination, reference, scalar TypeId).
    DerefScalarRef = 0x1F,
    // -- Raw fixed-width leaves (0x20-0x2F), carried over from
    //    SystemSubOpcode 0x53-0x58.
    /// Load u8 (dst, addr).
    RawLoadU8 = 0x20,
    /// Store u8 (dst, addr, value).
    RawStoreU8 = 0x21,
    /// Load i32 (dst, addr).
    RawLoadI32 = 0x22,
    /// Store i32 (dst, addr, value).
    RawStoreI32 = 0x23,
    /// Load i64 (dst, addr).
    RawLoadI64 = 0x24,
    /// Store i64 (dst, addr, value).
    RawStoreI64 = 0x25,
    /// Initialize a language value in its owning allocation (unit, address, value).
    HeapSlotInit = 0x26,
    /// Transfer its initialized value to a register (destination, address).
    HeapSlotTake = 0x27,
    /// Read a managed reference to a complete 128-bit integer (dst, reference).
    DerefWideRef = 0x28,
    /// Borrow the complete value slot in an owning allocation.
    HeapSlotBorrow = 0x29,
    /// Mutably borrow the complete value slot in an owning allocation.
    HeapSlotBorrowMut = 0x2A,
    /// Transfer a complete owned record into raw storage (address, owner, declaration).
    PtrWriteRecord = 0x2B,
    /// Vacate a Heap callback slot only if its actual environment has no captures.
    HeapSlotTryReleaseCallable = 0x2C,
    /// Destroy a Heap value using its allocating declaration and vacate the slot.
    HeapSlotDrop = 0x2D,
    /// As PtrWriteRecord, with no destination alignment promise.
    PtrWriteUnalignedRecord = 0x2E,
    // -- Byte/typed array primitives (0x30-0x3F), carried over from
    //    SystemSubOpcode 0x49-0x4E / 0x5E / 0x5F.
    /// Allocate a packed byte array (dst, len).
    NewByteArray = 0x30,
    /// Element address of a byte array (dst, arr, idx).
    ByteArrayElementAddr = 0x31,
    /// Load a byte-array element (dst, arr, idx).
    ByteArrayLoad = 0x32,
    /// Store a byte-array element (arr, idx, value).
    ByteArrayStore = 0x33,
    /// Allocate a typed array (dst, len, elem_size).
    NewTypedArray = 0x34,
    /// Element address of a typed array (dst, arr, idx, elem_size).
    TypedArrayElementAddr = 0x35,
    /// Load a typed-array element (dst, arr, idx, width-imm).
    TypedArrayLoad = 0x36,
    /// Store a typed-array element (arr, idx, value, width-imm).
    TypedArrayStore = 0x37,
    /// Search a checked byte subrange for the first occurrence of a byte
    /// (dst, haystack, start, len, needle) -> absolute index or -1 (T6609).
    BytesFindByte = 0x38,
    /// Lexicographically compare two checked unsigned byte subranges
    /// (dst, lhs, lhs_start, lhs_len, rhs, rhs_start, rhs_len) -> -1 | 0 | 1 (T6609).
    BytesCmp = 0x39,
    /// Capacity- and width-checked contiguous transfer between two Lists
    /// (dst_unit, dst_list, dst_offset, src_list, src_offset, count) -> Unit (T6610).
    ListStorageTransfer = 0x3A,
    /// Checked linear-probe hash scan over canonical Map slot storage
    /// (dst_probed, entries, cap, start_probed, target_hash, slot_size: u8, hash_offset: u8) -> Int (T6610).
    MapProbeHash = 0x3B,
    /// Checked bulk scalar fill of an empty Value-slot List
    /// (list, value, count) -> Unit (T6610).
    ListFill = 0x3C,
    /// Checked Map probe with direct built-in key equality (Text/Int/Bool/Char)
    /// and fallback candidate probe distance `-(probed + 2)` for user `Eq`
    /// (dst, entries, cap, start_probed, target_hash, key, slot_size: u8, hash_offset: u8, key_offset: u8, key_type: TypeRef) -> Int (T6999).
    MapProbeKey = 0x3D,
    /// Checked direct read of a trivial Value word from a canonical Map bucket
    /// (dst, entries, cap, index, slot_size: u8, value_offset: u8) -> V (T6999).
    MapReadValue = 0x3E,
    /// Checked direct in-place exchange of a canonical Map bucket's value field
    /// (dst, entries, cap, index, new_value, slot_size: u8, value_offset: u8) -> V (T6999).
    MapReplaceValue = 0x3F,
    // -- Static-mut cells (0x40-0x4F), carried over from
    //    SystemSubOpcode 0x52 / 0x6A.
    /// Address of a static-mut cell (dst, static-id operands).
    StaticMutAddr = 0x40,
    /// Sized variant carrying the cell width (T0133).
    StaticMutAddrSized = 0x41,
}

impl MemSubOpcode {
    /// Creates a mem sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::Alloc),
            0x01 => Some(Self::AllocZeroed),
            0x02 => Some(Self::Dealloc),
            0x03 => Some(Self::Realloc),
            0x04 => Some(Self::Swap),
            0x05 => Some(Self::Replace),
            0x06 => Some(Self::NewByteList),
            0x07 => Some(Self::ListStorageStride),
            0x08 => Some(Self::ListStorageRead),
            0x09 => Some(Self::ListStorageWrite),
            0x0A => Some(Self::ListStorageMove),
            0x0B => Some(Self::ListStorageResize),
            0x0C => Some(Self::DequeStorageTake),
            0x0D => Some(Self::DequeStorageWrite),
            0x0E => Some(Self::DequeStorageRef),
            0x0F => Some(Self::DequeStorageRefMut),
            0x50 => Some(Self::DequeStorageSlice),
            0x51 => Some(Self::DequeStorageSliceMut),
            0x52 => Some(Self::ListStorageEmptyLike),
            0x53 => Some(Self::DequeStorageResize),
            0x54 => Some(Self::X25519ScalarMult),
            0x55 => Some(Self::VolatileCopy),
            0x56 => Some(Self::VolatileSet),
            0x57 => Some(Self::SharedSlotInit),
            0x58 => Some(Self::SharedSlotTake),
            0x59 => Some(Self::SharedSlotDrop),
            0x10 => Some(Self::DerefRaw),
            0x11 => Some(Self::DerefMutRaw),
            0x12 => Some(Self::DerefRawPtr),
            0x13 => Some(Self::PtrAdd),
            0x14 => Some(Self::PtrSub),
            0x15 => Some(Self::PtrDiff),
            0x16 => Some(Self::PtrIsNull),
            0x17 => Some(Self::DerefRawSigned),
            0x18 => Some(Self::PtrReadVolatile),
            0x19 => Some(Self::PtrWriteVolatile),
            0x1A => Some(Self::PtrRead),
            0x1B => Some(Self::PtrWrite),
            0x1C => Some(Self::PtrAddT),
            0x1D => Some(Self::PtrSubT),
            0x1E => Some(Self::DerefValue),
            0x1F => Some(Self::DerefScalarRef),
            0x20 => Some(Self::RawLoadU8),
            0x21 => Some(Self::RawStoreU8),
            0x22 => Some(Self::RawLoadI32),
            0x23 => Some(Self::RawStoreI32),
            0x24 => Some(Self::RawLoadI64),
            0x25 => Some(Self::RawStoreI64),
            0x26 => Some(Self::HeapSlotInit),
            0x27 => Some(Self::HeapSlotTake),
            0x28 => Some(Self::DerefWideRef),
            0x29 => Some(Self::HeapSlotBorrow),
            0x2A => Some(Self::HeapSlotBorrowMut),
            0x2B => Some(Self::PtrWriteRecord),
            0x2C => Some(Self::HeapSlotTryReleaseCallable),
            0x2D => Some(Self::HeapSlotDrop),
            0x2E => Some(Self::PtrWriteUnalignedRecord),
            0x30 => Some(Self::NewByteArray),
            0x31 => Some(Self::ByteArrayElementAddr),
            0x32 => Some(Self::ByteArrayLoad),
            0x33 => Some(Self::ByteArrayStore),
            0x34 => Some(Self::NewTypedArray),
            0x35 => Some(Self::TypedArrayElementAddr),
            0x36 => Some(Self::TypedArrayLoad),
            0x37 => Some(Self::TypedArrayStore),
            0x38 => Some(Self::BytesFindByte),
            0x39 => Some(Self::BytesCmp),
            0x3A => Some(Self::ListStorageTransfer),
            0x3B => Some(Self::MapProbeHash),
            0x3C => Some(Self::ListFill),
            0x3D => Some(Self::MapProbeKey),
            0x3E => Some(Self::MapReadValue),
            0x3F => Some(Self::MapReplaceValue),
            0x40 => Some(Self::StaticMutAddr),
            0x41 => Some(Self::StaticMutAddrSized),
            _ => None,
        }
    }

    /// Returns the byte value of this sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }
}

/// Time clock operations — extracted from `SystemSubOpcode::Time*`.
///
/// Bytecode home (post-Phase-4): `Instruction::TimeExtended { sub_op,
/// operands }`.  Until then, callers route through
/// `SystemSubOpcode::TimeMonotonicNanos` (0x70) etc. via FfiExtended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TimeSubOpcode {
    /// `clock_gettime(CLOCK_MONOTONIC)` — nanoseconds since boot.
    MonotonicNanos = 0x00,
    /// `clock_gettime(CLOCK_REALTIME)` — wall-clock nanoseconds.
    RealtimeNanos = 0x01,
    /// `clock_gettime(CLOCK_MONOTONIC_RAW)` — raw monotonic
    /// (excludes NTP adjustments on Linux/macOS).
    MonotonicRawNanos = 0x02,
    /// `nanosleep` — sleep for N nanoseconds.
    SleepNanos = 0x03,
    /// `clock_gettime(CLOCK_THREAD_CPUTIME_ID)`.
    ThreadCpuNanos = 0x04,
    /// `clock_gettime(CLOCK_PROCESS_CPUTIME_ID)`.
    ProcessCpuNanos = 0x05,
    /// Sleep for N milliseconds (convenience twin of `SleepNanos`,
    /// carried over from `SystemSubOpcode::TimeSleepMillis`).
    SleepMillis = 0x06,
    // 0x07-0x1F  RESERVED for cross-platform time
    //              (Windows QueryPerformanceCounter, POSIX
    //               timer_create, monotonic-since-epoch helpers).
    /// x86_64 RDTSCP writes one (UInt64, UInt32) tuple to the destination.
    Rdtscp = 0x20,
    // 0x21-0xFF  RESERVED for general future growth.
}

impl TimeSubOpcode {
    /// Creates a time sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::MonotonicNanos),
            0x01 => Some(Self::RealtimeNanos),
            0x02 => Some(Self::MonotonicRawNanos),
            0x03 => Some(Self::SleepNanos),
            0x04 => Some(Self::ThreadCpuNanos),
            0x05 => Some(Self::ProcessCpuNanos),
            0x06 => Some(Self::SleepMillis),
            0x20 => Some(Self::Rdtscp),
            _ => None,
        }
    }

    /// Returns the byte value of this sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }
}

/// POSIX-syscall operations — extracted from `SystemSubOpcode::Sys*`.
///
/// Bytecode home (post-Phase-4): `Instruction::SysExtended { sub_op,
/// operands }`.  Until then, callers route through
/// `SystemSubOpcode::SysGetpid` (0x80) etc. via FfiExtended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum SysSubOpcode {
    /// `getpid()`.
    GetPid = 0x00,
    /// `gettid()` (Linux) / `pthread_threadid_np` (Darwin).
    GetTid = 0x01,
    /// `mmap()` — direct-syscall path, no libc.
    Mmap = 0x02,
    /// `munmap()`.
    Munmap = 0x03,
    /// `madvise()`.
    Madvise = 0x04,
    /// `getentropy()` — fill buffer with cryptographically-secure bytes.
    GetEntropy = 0x05,
    /// Fast non-crypto random u64 (xorshift-class; NOT secure — see
    /// the csprng tier-divergence dossier).
    RandomU64 = 0x06,
    /// Fast non-crypto random f64 in [0, 1).
    RandomFloat = 0x07,
    /// Linux signal observation: operation byte, destination and operand registers.
    LinuxSignalWatch = 0x08,
    // 0x09-0x1F  RESERVED for syscalls
    //              (fork, exec*, signal, sigaction, waitpid,
    //               prctl, ptrace, etc.).
    /// Which execution tier is running: 0 = interpreter, 1 = AOT.
    /// Per-tier constant answers (TIER-DETECT-AOT-1).
    ExecutionTier = 0x20,
    /// `true` on the interpreter, `false` in AOT output.
    IsInterpreted = 0x21,
    /// Capture the caller's available stack frames in innermost-first order.
    BacktraceFrames = 0x22,
    /// Read the number of instructions since the last observation reset, including this one.
    DebugInstructionCount = 0x23,
    /// Begin a new observation after this instruction without modifying execution limits.
    DebugResetInstructionCount = 0x24,
    /// Return a Text listing of one linked VBC function (dst, UInt32 ID).
    DebugDisassemble = 0x25,
    // 0x26-0x2F  RESERVED for runtime introspection.
    /// Read an environment variable (dst, name) → Text | Unit.
    EnvGet = 0x30,
    /// Set an environment variable (name, value).
    EnvSet = 0x31,
    /// Remove an environment variable (name).
    EnvUnset = 0x32,
    /// Number of arguments in this program invocation (including argv[0]).
    ArgumentCount = 0x33,
    /// Read the original bytes of an in-range program argument.
    ArgumentBytes = 0x34,
    /// Owned bytes of the current process environment, each entry terminated by NUL.
    EnvironmentBytes = 0x35,
    /// Read the visible binding of a numeric context slot, or zero if absent.
    ContextSlotGet = 0x36,
    /// Set a context slot with an explicit lifetime.
    ContextSlotSet = 0x37,
    /// Clear a context slot within the current inherited frame.
    ContextSlotClear = 0x38,
    /// Fork the current context, yielding a live token or zero on overflow.
    ContextFramePush = 0x39,
    /// Restore the enclosing context frame, returning whether one was present.
    ContextFramePop = 0x3a,
    /// Read a raw pointer with its original referent and borrowed capabilities.
    ContextSlotGetPointer = 0x3b,
    /// Store a raw pointer without converting its managed carrier to an integer.
    ContextSlotSetPointer = 0x3c,
    /// Wait for a readable descriptor. Registers are status, descriptor and timeout in ms.
    IoWaitReadable = 0x3d,
    /// Wait for a writable descriptor with the same register layout.
    IoWaitWritable = 0x3e,
    /// Read binding presence independently of the value (dst, slot).
    ContextSlotPresent = 0x3f,
    /// Install a scoped integer, including zero (status, slot, value).
    ContextSlotBind = 0x40,
    // 0x41-0xFF  RESERVED.
}

impl SysSubOpcode {
    /// Creates a sys sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::GetPid),
            0x01 => Some(Self::GetTid),
            0x02 => Some(Self::Mmap),
            0x03 => Some(Self::Munmap),
            0x04 => Some(Self::Madvise),
            0x05 => Some(Self::GetEntropy),
            0x06 => Some(Self::RandomU64),
            0x07 => Some(Self::RandomFloat),
            0x08 => Some(Self::LinuxSignalWatch),
            0x20 => Some(Self::ExecutionTier),
            0x21 => Some(Self::IsInterpreted),
            0x22 => Some(Self::BacktraceFrames),
            0x23 => Some(Self::DebugInstructionCount),
            0x24 => Some(Self::DebugResetInstructionCount),
            0x25 => Some(Self::DebugDisassemble),
            0x30 => Some(Self::EnvGet),
            0x31 => Some(Self::EnvSet),
            0x32 => Some(Self::EnvUnset),
            0x33 => Some(Self::ArgumentCount),
            0x34 => Some(Self::ArgumentBytes),
            0x35 => Some(Self::EnvironmentBytes),
            0x36 => Some(Self::ContextSlotGet),
            0x37 => Some(Self::ContextSlotSet),
            0x38 => Some(Self::ContextSlotClear),
            0x39 => Some(Self::ContextFramePush),
            0x3a => Some(Self::ContextFramePop),
            0x3b => Some(Self::ContextSlotGetPointer),
            0x3c => Some(Self::ContextSlotSetPointer),
            0x3d => Some(Self::IoWaitReadable),
            0x3e => Some(Self::IoWaitWritable),
            0x3f => Some(Self::ContextSlotPresent),
            0x40 => Some(Self::ContextSlotBind),
            _ => None,
        }
    }

    /// Register count including the destination of a context-store operation.
    pub fn context_register_count(self) -> Option<usize> {
        match self {
            Self::ContextSlotGet | Self::ContextSlotClear | Self::ContextSlotGetPointer | Self::ContextSlotPresent => Some(2),
            Self::ContextSlotSet | Self::ContextSlotSetPointer | Self::ContextSlotBind => Some(3),
            Self::ContextFramePush | Self::ContextFramePop => Some(1),
            _ => None,
        }
    }

    /// Returns the byte value of this sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }
}

/// Mach kernel operations (Apple-specific) — extracted from
/// `SystemSubOpcode::Mach*`.
///
/// Bytecode home (post-Phase-4): `Instruction::MachExtended { sub_op,
/// operands }`.  Until then, callers route through
/// `SystemSubOpcode::MachVmAllocate` (0x90) etc. via FfiExtended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum MachSubOpcode {
    /// `vm_allocate(task, &addr, size, flags)`.
    VmAllocate = 0x00,
    /// `vm_deallocate(task, addr, size)`.
    VmDeallocate = 0x01,
    /// `vm_protect(task, addr, size, set_max, prot)`.
    VmProtect = 0x02,
    /// `semaphore_create(task, &sem, policy, init)`.
    SemCreate = 0x10,
    /// `semaphore_destroy(task, sem)`.
    SemDestroy = 0x11,
    /// `semaphore_signal(sem)`.
    SemSignal = 0x12,
    /// `semaphore_wait(sem)`.
    SemWait = 0x13,
    /// `mach_error_string(kr)` — error code → human-readable string.
    ErrorString = 0x20,
    /// `mach_wait_until(deadline)` — sleep until absolute Mach
    /// timebase deadline (used by `core/sys/darwin/clock.vr`).
    SleepUntil = 0x21,
    // 0x22-0xFF  RESERVED for Mach kernel additions
    //              (port rights, IPC primitives, host_info, etc.).
}

/// Scalar ordering ABI used by Verum atomic instructions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
#[allow(missing_docs)]
pub enum MemoryOrdering {
    Relaxed = 0,
    Acquire = 1,
    Release = 2,
    AcqRel = 3,
    SeqCst = 4,
}

impl MemoryOrdering {
    /// All encodable orders, in wire order. Dynamic operands are checked before narrowing.
    pub const ALL: [Self; 5] = [Self::Relaxed, Self::Acquire, Self::Release, Self::AcqRel, Self::SeqCst];

    /// Decode a scalar ABI operand. A negative or out-of-range order is invalid.
    pub fn from_scalar(value: i64) -> Option<Self> {
        usize::try_from(value).ok().and_then(|index| Self::ALL.get(index)).copied()
    }

    /// Older producers also emitted LLVM ordering bytes 5 and 7 as full fences.
    pub fn from_immediate(value: u8) -> Option<Self> {
        match value {
            5 | 7 => Some(Self::SeqCst),
            code => Self::from_scalar(i64::from(code)),
        }
    }
}

/// Cross-platform synchronization primitives — extracted from
/// `SystemSubOpcode::Futex*` / `Spinlock*`.
///
/// Bytecode home (post-Phase-4): `Instruction::SyncExtended { sub_op,
/// operands }`.  Until then, callers route through
/// `SystemSubOpcode::FutexWait` (0xB0) etc. via FfiExtended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum SyncSubOpcode {
    /// `futex(addr, FUTEX_WAIT, val, timeout)` — Linux.
    /// On macOS routes through `__ulock_wait`.
    FutexWait = 0x00,
    /// `futex(addr, FUTEX_WAKE, count)` — wake up to N waiters.
    FutexWake = 0x01,
    /// Wake all waiters (count = `INT_MAX`).
    FutexWakeAll = 0x02,
    /// Acquire the same UInt32 word as try-lock and release, with spin/yield backoff.
    SpinlockLock = 0x10,
    /// Try-lock variant — returns immediately if contended.
    SpinlockTryLock = 0x11,
    /// Spinlock release — atomic store with release ordering.
    SpinlockUnlock = 0x12,
    /// Non-blocking spinlock state probe.
    SpinlockIsLocked = 0x13,
    /// `thread.park(ns)` — park current thread for N nanoseconds
    /// (Rust-style park, distinct from `nanosleep` because parks
    /// can be unparked early).
    ParkNs = 0x20,
    /// `thread.unpark(handle)` — wake a parked thread.
    Unpark = 0x21,
    // -- Waitgroup family (0x30-0x3F) — carried over from
    //    SystemSubOpcode::Waitgroup* (T0852).
    /// Create a waitgroup; returns its handle.
    WaitgroupNew = 0x30,
    /// Add N to the waitgroup counter.
    WaitgroupAdd = 0x31,
    /// Decrement the waitgroup counter by 1.
    WaitgroupDone = 0x32,
    /// Block until the counter reaches 0.
    WaitgroupWait = 0x33,
    /// Non-blocking wait probe — 1 when the counter is 0.
    WaitgroupTryWait = 0x34,
    /// Destroy a waitgroup handle.
    WaitgroupDestroy = 0x35,
    /// Atomic read-modify-write envelope (AtomicRmwOp sub-operation +
    /// width byte in the operand stream — see the atomic-rmw-family
    /// envelope contract).
    AtomicRmw = 0x40,
    /// Cross-thread fence, ordering supplied by one scalar register.
    ThreadFence = 0x41,
    /// Same-thread compiler fence, using the same ordering contract.
    CompilerFence = 0x42,
    // -- Thread-local slots (0x50-0x5F) — carried over from
    //    SystemSubOpcode::TlsSlot* (T0852).
    /// Read a TLS slot (dst, slot).
    TlsSlotGet = 0x50,
    /// Write a TLS slot (slot, value).
    TlsSlotSet = 0x51,
    /// Probe a TLS slot (dst, slot) → Bool.
    TlsSlotHas = 0x52,
    /// Clear a TLS slot (slot).
    TlsSlotClear = 0x53,
    /// Base address of the TLS block (dst).
    TlsGetBase = 0x54,
    // 0x55-0xFF  RESERVED for sync primitives (semaphore,
    //              condvar, atomic memory-ordering helpers,
    //              cross-platform shims).
}

impl SyncSubOpcode {
    /// Creates a sync sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::FutexWait),
            0x01 => Some(Self::FutexWake),
            0x02 => Some(Self::FutexWakeAll),
            0x10 => Some(Self::SpinlockLock),
            0x11 => Some(Self::SpinlockTryLock),
            0x12 => Some(Self::SpinlockUnlock),
            0x13 => Some(Self::SpinlockIsLocked),
            0x20 => Some(Self::ParkNs),
            0x21 => Some(Self::Unpark),
            0x30 => Some(Self::WaitgroupNew),
            0x31 => Some(Self::WaitgroupAdd),
            0x32 => Some(Self::WaitgroupDone),
            0x33 => Some(Self::WaitgroupWait),
            0x34 => Some(Self::WaitgroupTryWait),
            0x35 => Some(Self::WaitgroupDestroy),
            0x40 => Some(Self::AtomicRmw),
            0x41 => Some(Self::ThreadFence),
            0x42 => Some(Self::CompilerFence),
            0x50 => Some(Self::TlsSlotGet),
            0x51 => Some(Self::TlsSlotSet),
            0x52 => Some(Self::TlsSlotHas),
            0x53 => Some(Self::TlsSlotClear),
            0x54 => Some(Self::TlsGetBase),
            _ => None,
        }
    }

    /// Returns the byte value of this sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }
}

impl MachSubOpcode {
    /// Creates a mach sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::VmAllocate),
            0x01 => Some(Self::VmDeallocate),
            0x02 => Some(Self::VmProtect),
            0x10 => Some(Self::SemCreate),
            0x11 => Some(Self::SemDestroy),
            0x12 => Some(Self::SemSignal),
            0x13 => Some(Self::SemWait),
            0x20 => Some(Self::ErrorString),
            0x21 => Some(Self::SleepUntil),
            _ => None,
        }
    }

    /// Returns the byte value of this sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }
}

// ============================================================================
// Note for Phase 4 implementer
// ============================================================================
//
// To wire these enums into bytecode dispatch you need:
//
//   1. Reclaim a top-level `Opcode` byte (e.g., `TensorFromSlice =
//      0xFF` migrates to `TensorExtended { sub_op:
//      TensorSubOpcode::TensorFromSliceUsize }`).
//
//   2. Define a new gateway opcode at the reclaimed byte, e.g.:
//        SystemExtendedV2 = 0xFF
//
//   3. Add new `Instruction` variant:
//        SystemExtendedV2 {
//            category: u8,   // 0=Time, 1=Sys, 2=Mach, 3=Sync
//            sub_op: u8,
//            operands: Vec<u8>,
//        }
//
//   4. Cascade to:
//        * `crates/verum_vbc/src/codegen/`: emit_intrinsic_*
//        * `crates/verum_vbc/src/interpreter/dispatch_table/`: handle_*
//        * `crates/verum_codegen/src/llvm/instruction.rs`: lower_*
//
//   5. Run `verum audit --subop-cleanliness` to catch any
//      remaining FfiExtended emit-site for a migrated op.

// =========================================================================
// SystemSubOpcode metadata — one row per variant.
//
// The legacy implementation maintained six parallel match-arm methods
// (`mnemonic`, `category`, `is_call`, `is_marshal`, `allocates`,
// `deallocates`); `category()` was driven by a `match self.to_byte()`
// over 16-byte windows so renumbering a variant could silently move it
// to a different category band.  `is_call()` and `allocates()` had
// drift-defect undercounts (the latently-added CallFfiAarch64 /
// CallFfiWin64Arm64 weren't tagged as calls; the heap-allocating
// NewByteArray / NewTypedArray / Mach* / Cbgr* ops weren't tagged as
// allocates), which the new structural per-variant tagging closes.
//
// Same drift-collapse pattern as MathSubOpcode.meta() (4b2792881),
// KernelRule.meta() (ec9cfc411), AntiPatternCode.meta() (c7e4cbb7f),
// Lifecycle.meta() (02b920ce2).
// =========================================================================

/// Functional band a `SystemSubOpcode` belongs to.  Each band aligns
/// with a 16-byte window in the discriminant encoding, but the band a
/// variant belongs to is now stamped per-variant in `meta()` rather
/// than inferred from byte-range arithmetic — renumbering a variant
/// can no longer silently move it between bands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SystemCategory {
    /// `LoadSymbol` / `GetLibrary` / `IsSymbolResolved`.
    SymbolResolution,
    /// `CallFfiC` / `CallFfiStdcall` / `CallFfiSysV64` / etc.
    CallingConvention,
    /// `MarshalToC` / `StringToC` / `ArrayFromC` / etc.
    Marshalling,
    /// `GetErrno` / `SetErrno` / `ClearErrno` / `GetLastError`.
    ErrorHandling,
    /// C memory operations and foreign record field access.
    MemoryOperations,
    /// `CreateCallback` / `FreeCallback`.
    CallbackSupport,
    /// `DerefRaw` / `PtrAdd` / `PtrIsNull` / etc.
    RawPointerOperations,
    /// `TimeMonotonicNanos` / `TimeSleepNanos` / etc.
    TimeOperations,
    /// `SysGetpid` / `SysMmap` / `SysMadvise` / etc.
    SystemCallOperations,
    /// `MachVmAllocate` / `MachSemCreate` / etc.
    MachKernelOperations,
    /// `CbgrAlloc` / `CbgrAllocZeroed` / `CbgrDealloc` / `CSecureZero`.
    CbgrMemoryOperations,
    /// `FutexWait` / `FutexWake` / `SpinlockLock`.
    SynchronizationPrimitives,
}

impl SystemCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SymbolResolution          => "Symbol Resolution",
            Self::CallingConvention         => "Calling Convention",
            Self::Marshalling               => "Marshalling",
            Self::ErrorHandling             => "Error Handling",
            Self::MemoryOperations          => "Memory Operations",
            Self::CallbackSupport           => "Callback Support",
            Self::RawPointerOperations      => "Raw Pointer Operations",
            Self::TimeOperations            => "Time Operations",
            Self::SystemCallOperations      => "System Call Operations",
            Self::MachKernelOperations      => "Mach Kernel Operations",
            Self::CbgrMemoryOperations      => "CBGR Memory Operations",
            Self::SynchronizationPrimitives => "Synchronization Primitives",
        }
    }
}

/// Co-located metadata for one `SystemSubOpcode` variant.
///
/// Every reference-data field a caller might ask for is captured here;
/// `SystemSubOpcode::meta()` is the only site that constructs values
/// of this type, so a single match keeps every accessor consistent.
#[derive(Debug, Clone, Copy)]
pub struct SystemOpMeta {
    /// All-caps mnemonic (`"FFI_LOAD_SYMBOL"` / `"SYS_GETPID"`).
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: SystemCategory,
    /// Performs an FFI call.
    pub is_call: bool,
    /// Marshals a value across the Verum/C boundary.
    pub is_marshal: bool,
    /// Allocates memory the runtime is responsible for tracking.
    pub allocates: bool,
    /// Releases memory the runtime is responsible for tracking.
    pub deallocates: bool,
}

impl SystemSubOpcode {
    /// Creates an FFI sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Symbol Resolution
            0x00 => Some(Self::LoadSymbol),
            0x01 => Some(Self::GetLibrary),
            0x02 => Some(Self::IsSymbolResolved),
            // C Calling Convention
            0x10 => Some(Self::CallFfiC),
            0x11 => Some(Self::CallFfiStdcall),
            0x12 => Some(Self::CallFfiSysV64),
            0x13 => Some(Self::CallFfiFastcall),
            0x14 => Some(Self::CallFfiVariadic),
            0x15 => Some(Self::CallFfiIndirect),
            0x16 => Some(Self::CallFfiAarch64),
            0x17 => Some(Self::CallFfiWin64Arm64),
            // Marshalling
            0x20 => Some(Self::MarshalToC),
            0x21 => Some(Self::MarshalFromC),
            0x22 => Some(Self::StringToC),
            0x23 => Some(Self::StringFromC),
            0x24 => Some(Self::ArrayToC),
            0x25 => Some(Self::ArrayFromC),
            0x26 => Some(Self::StructToC),
            0x27 => Some(Self::StructFromC),
            // Error Handling
            0x30 => Some(Self::GetErrno),
            0x31 => Some(Self::SetErrno),
            0x32 => Some(Self::ClearErrno),
            0x33 => Some(Self::GetLastError),
            // Memory Operations
            0x40 => Some(Self::CAlloc),
            0x41 => Some(Self::CFree),
            0x42 => Some(Self::CRealloc),
            0x43 => Some(Self::CMemcpy),
            0x44 => Some(Self::CMemset),
            0x45 => Some(Self::CMemmove),
            0x46 => Some(Self::CMemcmp),
            0x4D => Some(Self::StructFieldLoad),
            0x4E => Some(Self::StructFieldStore),
            0x4F => Some(Self::StructFieldAddr),
            // Callback Support
            0x50 => Some(Self::CreateCallback),
            0x51 => Some(Self::FreeCallback),
            // Raw Pointer Operations
            // Time Operations
            // System Call Operations
            // Mach Kernel Operations
            // CBGR Memory Operations
            // Synchronization Primitives
            _ => None,
        }
    }

    /// Returns the byte value of this FFI sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` / `is_call`
    /// / `is_marshal` / `allocates` / `deallocates`.  Adding a new
    /// variant requires exactly one entry here; sibling accessors are
    /// `#[inline]` projections through this method's return value.
    pub const fn meta(self) -> SystemOpMeta {
        use SystemCategory::{
            CallbackSupport, CallingConvention, ErrorHandling, Marshalling, MemoryOperations,
            SymbolResolution,
        };

        // Field order: mnemonic, category, is_call, is_marshal,
        // allocates, deallocates.  Single-line entries keep drift
        // between sibling rows obvious — categorisation, capability
        // flags, and the mnemonic spelling all sit on one row.
        macro_rules! m {
            ($mn:expr, $cat:ident,
             call=$call:literal, marshal=$marshal:literal,
             alloc=$alloc:literal, dealloc=$dealloc:literal $(,)?) => {
                SystemOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    is_call: $call,
                    is_marshal: $marshal,
                    allocates: $alloc,
                    deallocates: $dealloc,
                }
            };
        }

        match self {
            // ===== Symbol Resolution (0x00-0x0F) =====
            Self::LoadSymbol             => m!("FFI_LOAD_SYMBOL",            SymbolResolution,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::GetLibrary             => m!("FFI_GET_LIBRARY",            SymbolResolution,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::IsSymbolResolved       => m!("FFI_IS_RESOLVED",            SymbolResolution,         call=false, marshal=false, alloc=false, dealloc=false),

            // ===== Calling Convention (0x10-0x1F) =====
            // is_call=true on every variant — closes the legacy gap
            // where CallFfiAarch64 / CallFfiWin64Arm64 (added later)
            // weren't tagged as calls.
            Self::CallFfiC               => m!("FFI_CALL_C",                 CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiStdcall         => m!("FFI_CALL_STDCALL",           CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiSysV64          => m!("FFI_CALL_SYSV64",            CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiFastcall        => m!("FFI_CALL_FASTCALL",          CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiVariadic        => m!("FFI_CALL_VARIADIC",          CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiIndirect        => m!("FFI_CALL_INDIRECT",          CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiAarch64         => m!("FFI_CALL_AARCH64",           CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),
            Self::CallFfiWin64Arm64      => m!("FFI_CALL_WIN64_ARM64",       CallingConvention,        call=true,  marshal=false, alloc=false, dealloc=false),

            // ===== Marshalling (0x20-0x2F) =====
            Self::MarshalToC             => m!("FFI_MARSHAL_TO_C",           Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::MarshalFromC           => m!("FFI_MARSHAL_FROM_C",         Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::StringToC              => m!("FFI_STRING_TO_C",            Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::StringFromC            => m!("FFI_STRING_FROM_C",          Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::ArrayToC               => m!("FFI_ARRAY_TO_C",             Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::ArrayFromC             => m!("FFI_ARRAY_FROM_C",           Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::StructToC              => m!("FFI_STRUCT_TO_C",            Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),
            Self::StructFromC            => m!("FFI_STRUCT_FROM_C",          Marshalling,              call=false, marshal=true,  alloc=false, dealloc=false),

            // ===== Error Handling (0x30-0x3F) =====
            Self::GetErrno               => m!("FFI_GET_ERRNO",              ErrorHandling,            call=false, marshal=false, alloc=false, dealloc=false),
            Self::SetErrno               => m!("FFI_SET_ERRNO",              ErrorHandling,            call=false, marshal=false, alloc=false, dealloc=false),
            Self::ClearErrno             => m!("FFI_CLEAR_ERRNO",            ErrorHandling,            call=false, marshal=false, alloc=false, dealloc=false),
            Self::GetLastError           => m!("FFI_GET_LAST_ERROR",         ErrorHandling,            call=false, marshal=false, alloc=false, dealloc=false),

            // ===== Memory Operations (0x40-0x4F) =====
            // Heap-array constructors (NewByteArray / NewTypedArray)
            // also allocate — closes the legacy `allocates()`
            // undercount.
            Self::CAlloc                 => m!("FFI_C_ALLOC",                MemoryOperations,         call=false, marshal=false, alloc=true,  dealloc=false),
            Self::CFree                  => m!("FFI_C_FREE",                 MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=true),
            Self::CRealloc               => m!("FFI_C_REALLOC",              MemoryOperations,         call=false, marshal=false, alloc=true,  dealloc=false),
            Self::CMemcpy                => m!("FFI_C_MEMCPY",               MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::CMemset                => m!("FFI_C_MEMSET",               MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::CMemmove               => m!("FFI_C_MEMMOVE",              MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::CMemcmp                => m!("FFI_C_MEMCMP",               MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::StructFieldLoad        => m!("FFI_STRUCT_FIELD_LOAD",      MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::StructFieldStore       => m!("FFI_STRUCT_FIELD_STORE",     MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),
            Self::StructFieldAddr        => m!("FFI_STRUCT_FIELD_ADDR",      MemoryOperations,         call=false, marshal=false, alloc=false, dealloc=false),

            // ===== Callback Support (0x50-0x5F) =====
            Self::CreateCallback         => m!("FFI_CREATE_CALLBACK",        CallbackSupport,          call=false, marshal=false, alloc=true,  dealloc=false),
            Self::FreeCallback           => m!("FFI_FREE_CALLBACK",          CallbackSupport,          call=false, marshal=false, alloc=false, dealloc=true),

            // ===== Raw Pointer Operations (0x60-0x6F) =====

            // ===== Time Operations (0x70-0x7F) =====

            // ===== System Call Operations (0x80-0x8F) =====

            // ===== Mach Kernel Operations (0x90-0x9F) =====

            // ===== CBGR Memory Operations (0xA0-0xAF) =====

            // ===== Synchronization Primitives (0xB0-0xBF) =====
        }
    }

    /// Returns the mnemonic string for this FFI sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category name for this sub-opcode range.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this operation performs a call.
    #[inline]
    pub fn is_call(self) -> bool {
        self.meta().is_call
    }

    /// Returns true if this operation marshals data.
    #[inline]
    pub fn is_marshal(self) -> bool {
        self.meta().is_marshal
    }

    /// Returns true if this operation allocates memory.
    #[inline]
    pub fn allocates(self) -> bool {
        self.meta().allocates
    }

    /// Returns true if this operation frees memory.
    #[inline]
    pub fn deallocates(self) -> bool {
        self.meta().deallocates
    }
}

// ============================================================================
// Arithmetic Extended Sub-Opcodes
// ============================================================================

/// Arithmetic extended sub-opcodes for use with `ArithExtended` (0xBD) prefix.
///
/// This provides extended arithmetic operations that were previously misplaced
/// in FfiSubOpcode space. Moving them to dedicated ArithSubOpcode space provides:
/// - Clean semantic separation (arithmetic vs FFI)
/// - Optimized dispatch path for arithmetic operations
/// - Room for future expansion (saturating, SIMD, etc.)
///
/// # Sub-opcode Ranges
///
/// - 0x00-0x0F: Checked arithmetic (returns Maybe<T>)
/// - 0x10-0x1F: Overflowing arithmetic (returns (result, overflow_flag))
/// - 0x20-0x2F: Polymorphic arithmetic (type-dispatched)
/// - 0x30-0x3F: Reserved for saturating arithmetic
/// - 0x40-0x4F: Reserved for wrapping arithmetic
///
/// # Encoding
///
/// ```text
/// [0xBD] [sub_opcode:u8] [operands...]
/// ```
///
/// # Example
///
/// ```text
/// // Checked addition: dst = Some(a + b) or None if overflow
/// ArithExtended CheckedAddI dst:r0, a:r1, b:r2
///
/// // Overflowing multiplication: (result, did_overflow) = a * b
/// ArithExtended OverflowingMulI dst:r3, a:r4, b:r5
///
/// // Polymorphic addition (dispatches based on operand type)
/// ArithExtended PolyAdd dst:r6, a:r7, b:r8
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum ArithSubOpcode {
    // ========================================================================
    // Checked Arithmetic (0x00-0x0F) - Returns Maybe<T>
    // ========================================================================
    /// Checked integer addition returning Maybe<Int>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if no overflow, `None` if overflow.
    /// Uses Rust's `checked_add` internally for correct overflow detection.
    CheckedAddI = 0x00,

    /// Checked integer subtraction returning Maybe<Int>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if no overflow, `None` if overflow.
    CheckedSubI = 0x01,

    /// Checked integer multiplication returning Maybe<Int>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if no overflow, `None` if overflow.
    CheckedMulI = 0x02,

    /// Checked integer division returning Maybe<Int>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if divisor != 0 and no overflow, `None` otherwise.
    /// Handles both division by zero and MIN / -1 overflow.
    CheckedDivI = 0x03,

    /// Checked unsigned integer addition returning Maybe<UInt64>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if no overflow, `None` if overflow.
    /// Uses Rust's u64::checked_add internally for correct unsigned overflow detection.
    CheckedAddU = 0x04,

    /// Checked unsigned integer subtraction returning Maybe<UInt64>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if no underflow, `None` if underflow.
    CheckedSubU = 0x05,

    /// Checked unsigned integer multiplication returning Maybe<UInt64>.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns `Some(result)` if no overflow, `None` if overflow.
    CheckedMulU = 0x06,

    /// Checked signed integer negation returning Maybe<T>.
    ///
    /// Format: `dst:reg, src:reg, width:u8, signed:u8`
    ///
    /// Returns `Some(-src)` for every value EXCEPT signed `T::MIN`,
    /// for which the mathematical result `|T::MIN|` is unrepresentable
    /// in two's complement. `None` is returned for the unrepresentable
    /// case. The closes the gap where `core/intrinsics/arithmetic.vr`
    /// declared `checked_neg<T>` but the compiler had no lowering for
    /// it (calls would panic at codegen).
    CheckedNeg = 0x07,

    /// Checked signed integer absolute value returning Maybe<T>.
    ///
    /// Format: `dst:reg, src:reg, width:u8, signed:u8`
    ///
    /// Returns `Some(|src|)` for every value EXCEPT signed `T::MIN`
    /// (same overflow as `CheckedNeg`). Symmetric with `CheckedNeg`;
    /// previously absent from both the .vr surface and the compiler
    /// — closes the API completeness gap.
    CheckedAbs = 0x08,

    // ========================================================================
    // Overflowing Arithmetic (0x10-0x1F) - Returns (result, overflow_flag)
    // ========================================================================
    /// Overflowing integer addition returning (result, overflowed).
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns a tuple (wrapped_result: Int, did_overflow: Bool).
    /// Always produces a result using wrapping semantics.
    OverflowingAddI = 0x10,

    /// Overflowing integer subtraction returning (result, overflowed).
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns a tuple (wrapped_result: Int, did_overflow: Bool).
    OverflowingSubI = 0x11,

    /// Overflowing integer multiplication returning (result, overflowed).
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Returns a tuple (wrapped_result: Int, did_overflow: Bool).
    OverflowingMulI = 0x12,

    // ========================================================================
    // Polymorphic Arithmetic (0x20-0x2F) - Type-dispatched
    // ========================================================================
    // High-performance type-dispatched arithmetic for generic intrinsics.
    // These check the first operand's type at runtime and dispatch to the
    // appropriate integer or float operation. Overhead: ~1-2 cycles for type check.
    /// Polymorphic addition - dispatches to AddI or AddF based on operand type.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    PolyAdd = 0x20,

    /// Polymorphic subtraction - dispatches to SubI or SubF based on operand type.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    PolySub = 0x21,

    /// Polymorphic multiplication - dispatches to MulI or MulF based on operand type.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    PolyMul = 0x22,

    /// Polymorphic division - dispatches to DivI or DivF based on operand type.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    PolyDiv = 0x23,

    /// Polymorphic negation - dispatches to NegI or NegF based on operand type.
    ///
    /// Format: `dst:reg, src:reg`
    PolyNeg = 0x24,

    /// Polymorphic remainder - dispatches to ModI or ModF based on operand type.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    PolyRem = 0x25,

    /// Polymorphic absolute value - works for all signed numeric types.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Returns |src|. For integers, uses wrapping_abs to handle MIN value.
    PolyAbs = 0x26,

    /// Polymorphic signum - returns -1, 0, or 1 based on sign.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Returns -1 if src < 0, 0 if src == 0, 1 if src > 0.
    PolySignum = 0x27,

    /// Polymorphic minimum - returns the smaller of two values.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Works for all Ord types (integers and floats).
    PolyMin = 0x28,

    /// Polymorphic maximum - returns the larger of two values.
    ///
    /// Format: `dst:reg, a:reg, b:reg`
    ///
    /// Works for all Ord types (integers and floats).
    PolyMax = 0x29,

    /// Polymorphic clamp - clamps value to a range [min, max].
    ///
    /// Format: `dst:reg, val:reg, min:reg, max:reg`
    ///
    /// Returns min if val < min, max if val > max, otherwise val.
    PolyClamp = 0x2A,

    // ========================================================================
    // Saturating Arithmetic (0x30-0x3F) - Clamps to type bounds
    // ========================================================================
    // Operations that saturate at MIN/MAX instead of wrapping on overflow.
    // Format includes bit-width: `dst:reg, a:reg, b:reg, width:u8`
    // Width values: 8, 16, 32, 64 (128 for Int128/UInt128)
    /// Saturating addition - clamps to MAX on overflow, MIN on underflow.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8, signed:u8`
    SaturatingAdd = 0x30,

    /// Saturating subtraction - clamps to MIN on underflow, MAX on overflow.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8, signed:u8`
    SaturatingSub = 0x31,

    /// Saturating signed negation - clamps `T::MIN` to `T::MAX`.
    ///
    /// Format: `dst:reg, src:reg, width:u8, signed:u8`
    ///
    /// Mathematically `-T::MIN = T::MAX + 1` is unrepresentable in
    /// two's complement; rather than wrapping (WrappingNeg) or
    /// returning Maybe<T> (CheckedNeg), this saturates to `T::MAX`
    /// — the safe-but-lossy choice for code that prefers a
    /// definite value over an Option.
    SaturatingNeg = 0x33,

    /// Saturating signed absolute value - clamps `T::MIN` to `T::MAX`.
    ///
    /// Format: `dst:reg, src:reg, width:u8, signed:u8`
    ///
    /// `|T::MIN|` overflows for the same reason as `-T::MIN`;
    /// saturates to `T::MAX` instead of wrapping or panicking.
    SaturatingAbs = 0x34,

    /// Saturating multiplication - clamps to MAX/MIN on overflow.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8, signed:u8`
    SaturatingMul = 0x32,

    // ========================================================================
    // Wrapping Arithmetic (0x40-0x4F) - Modular arithmetic
    // ========================================================================
    // Operations that wrap around on overflow (modular arithmetic).
    // Format includes bit-width: `dst:reg, a:reg, b:reg, width:u8`
    /// Wrapping addition - result mod 2^width.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8`
    WrappingAdd = 0x40,

    /// Wrapping subtraction - result mod 2^width.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8`
    WrappingSub = 0x41,

    /// Wrapping multiplication - result mod 2^width.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8`
    WrappingMul = 0x42,

    /// Wrapping negation - handles MIN value correctly.
    ///
    /// Format: `dst:reg, src:reg, width:u8, signed:u8`
    WrappingNeg = 0x43,

    /// Wrapping left shift - shift amount mod width.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8`
    WrappingShl = 0x44,

    /// Wrapping right shift - shift amount mod width.
    ///
    /// Format: `dst:reg, a:reg, b:reg, width:u8`
    WrappingShr = 0x45,
    /// Wrapping division. Format `dst, a, b, width, signed`. Caller traps
    /// `b == 0`; `T::MIN / -1` wraps to `T::MIN`.
    WrappingDiv = 0x46,
    /// Wrapping remainder. Format `dst, a, b, width, signed`. Caller traps
    /// `b == 0`; `T::MIN % -1` wraps to `0`.
    WrappingRem = 0x47,
    /// Wrapping absolute value. Format `dst, src, width, signed`. `T::MIN`
    /// wraps to `T::MIN`.
    WrappingAbs = 0x48,

    // ========================================================================
    // Bit Counting Operations (0x50-0x5F) - Leading/trailing zeros, popcount
    // ========================================================================
    /// Count leading zeros - number of 0 bits from MSB.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Returns the number of leading zero bits in the 64-bit value.
    Clz = 0x50,

    /// Count trailing zeros - number of 0 bits from LSB.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Returns the number of trailing zero bits in the 64-bit value.
    Ctz = 0x51,

    /// Population count - number of 1 bits.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Returns the number of set bits (Hamming weight) in the 64-bit value.
    Popcnt = 0x52,

    /// Byte swap - reverse byte order.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Reverses the byte order of a 64-bit value (big-endian <-> little-endian).
    Bswap = 0x53,

    /// Bit reverse - reverse all bits.
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Reverses the order of all 64 bits.
    BitReverse = 0x54,

    /// Rotate left - circular shift left.
    ///
    /// Format: `dst:reg, val:reg, amount:reg`
    ///
    /// Rotates bits left by (amount mod 64). Bits shifted out from the left
    /// wrap around to the right.
    RotateLeft = 0x55,

    /// Rotate right - circular shift right.
    ///
    /// Format: `dst:reg, val:reg, amount:reg`
    ///
    /// Rotates bits right by (amount mod 64). Bits shifted out from the right
    /// wrap around to the left.
    RotateRight = 0x56,

    /// Funnel shift left — 3-operand bit-concatenation shift.
    ///
    /// Format: `dst:reg, hi:reg, lo:reg, amount:reg`
    ///
    /// Conceptually concatenates `hi:lo` into a 128-bit value, shifts
    /// left by `amount mod 64`, returns the high 64 bits.  Tier-0:
    /// `(hi << n) | (lo >> (64 - n))` with degenerate-`n=0` returning
    /// `hi`.  When `hi == lo` reduces to `rotate_left(hi, n)`.  The
    /// 3-operand form is load-bearing for crypto / hashing routines
    /// (SHA-512, BLAKE3) that funnel-shift across word boundaries.
    ///
    /// Pre-fix the `@intrinsic("fshl", a, b, c)` macro in
    /// `core/intrinsics/bitwise.vr` aliased to `rotate_left` which
    /// dropped the third argument — silently wrong.
    FunnelShiftLeft = 0x57,

    /// Funnel shift right — 3-operand bit-concatenation shift.
    ///
    /// Format: `dst:reg, hi:reg, lo:reg, amount:reg`
    ///
    /// Concatenates `hi:lo` into 128 bits, shifts right by `amount mod 64`,
    /// returns the low 64 bits.  Symmetric counterpart to `FunnelShiftLeft`.
    FunnelShiftRight = 0x58,

    /// Fold an immutable byte slice into a wrapping 64-bit FxHash accumulator.
    /// Format: `dst:reg, seed:reg, bytes:reg`. The empty slice is the identity.
    FxHashBytes = 0x59,

    // ========================================================================
    // Binary Float Operations (0x60-0x6F) - Two-argument float functions
    // ========================================================================
    // Standard binary floating-point operations that require two operands.
    // These are float-only operations (no integer dispatch).
    /// atan2(y, x) - Two-argument arctangent.
    ///
    /// Format: `dst:reg, y:reg, x:reg`
    ///
    /// Computes the angle in radians between the positive x-axis and the point (x, y).
    /// Returns a value in the range [-π, π].
    Atan2 = 0x60,

    /// hypot(x, y) - Hypotenuse calculation.
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    ///
    /// Computes sqrt(x² + y²) without intermediate overflow or underflow.
    /// More numerically stable than computing sqrt(x*x + y*y) directly.
    Hypot = 0x61,

    /// copysign(magnitude, sign) - Copy sign of a number.
    ///
    /// Format: `dst:reg, mag:reg, sign:reg`
    ///
    /// Returns a value with the magnitude of `mag` and the sign of `sign`.
    Copysign = 0x62,

    /// pow(base, exp) - Raise base to exponent power.
    ///
    /// Format: `dst:reg, base:reg, exp:reg`
    ///
    /// Computes base^exp for floating-point values.
    Pow = 0x63,

    /// log(x, base) - Logarithm with arbitrary base.
    ///
    /// Format: `dst:reg, x:reg, base:reg`
    ///
    /// Computes log_base(x) = ln(x) / ln(base).
    LogBase = 0x64,

    /// fmod(x, y) - Floating-point remainder (C-style).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    ///
    /// Returns x - n*y where n = trunc(x/y).
    /// Different from % which uses floor division.
    Fmod = 0x65,

    /// remainder(x, y) - IEEE 754 remainder.
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    ///
    /// Returns x - n*y where n = round(x/y) to nearest integer.
    Remainder = 0x66,

    /// fdim(x, y) - Positive difference.
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    ///
    /// Returns max(x - y, 0). Returns x - y if x > y, otherwise 0.
    Fdim = 0x67,

    // ========================================================================
    // Type Conversions (0x70-0x7F) - Width and precision conversions
    // ========================================================================
    // Operations that change the bit width or precision of values.
    // These map directly to LLVM sext/zext/trunc/fptrunc/fpext instructions.
    /// Sign-extend integer to wider type.
    ///
    /// Format: `dst:reg, src:reg, from_bits:u8, to_bits:u8`
    ///
    /// Extends a signed integer from `from_bits` to `to_bits`, preserving sign.
    /// The high bits of the result are filled with copies of the sign bit.
    /// Maps to LLVM `sext` instruction.
    SextI = 0x70,

    /// Zero-extend integer to wider type.
    ///
    /// Format: `dst:reg, src:reg, from_bits:u8, to_bits:u8`
    ///
    /// Extends an unsigned integer from `from_bits` to `to_bits`.
    /// The high bits of the result are filled with zeros.
    /// Maps to LLVM `zext` instruction.
    ZextI = 0x71,

    /// Truncate float precision (f64 -> f32).
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Truncates a 64-bit float to 32-bit float, potentially losing precision.
    /// Maps to LLVM `fptrunc double to float` instruction.
    FptruncF = 0x72,

    /// Extend float precision (f32 -> f64).
    ///
    /// Format: `dst:reg, src:reg`
    ///
    /// Extends a 32-bit float to 64-bit float without loss of precision.
    /// Maps to LLVM `fpext float to double` instruction.
    FpextF = 0x73,

    /// Truncate integer to narrower type.
    ///
    /// Format: `dst:reg, src:reg, to_bits:u8`
    ///
    /// Truncates an integer to a narrower bit width by discarding high bits.
    /// Maps to LLVM `trunc` instruction.
    IntTrunc = 0x74,

    /// Reinterpret f32 bits as u32.
    ///
    /// Format: `dst:reg, src:reg`
    F32ToBits = 0x75,

    /// Reinterpret u32 bits as f32.
    ///
    /// Format: `dst:reg, src:reg`
    F32FromBits = 0x76,

    /// Reinterpret f64 bits as u64.
    ///
    /// Format: `dst:reg, src:reg`
    F64ToBits = 0x77,

    /// Reinterpret u64 bits as f64.
    ///
    /// Format: `dst:reg, src:reg`
    F64FromBits = 0x78,
}

// =========================================================================
// ArithSubOpcode metadata — single source of truth for the 58 variants.
//
// The legacy implementation maintained seven parallel match-arm
// methods (`mnemonic`, `category`, `is_checked`, `is_overflowing`,
// `is_polymorphic`, `is_binary_float`, `operand_count`).
// `category()` was driven by `match self.to_byte()` over 16-byte
// windows so renumbering a variant could silently move it between
// bands.  Three latent drift-defect undercounts:
//
// * `is_checked()` flagged 7 of the 9 Checked-band variants —
//   `CheckedNeg` and `CheckedAbs` (added later for the T::MIN
//   gap) weren't tagged as checked.
// * `is_polymorphic()` flagged 6 of the 11 Polymorphic-band
//   variants — `PolyAbs`, `PolySignum`, `PolyMin`, `PolyMax`,
//   `PolyClamp` (added later) weren't tagged as polymorphic.
// * `operand_count()` defaulted everything that wasn't a hand-
//   listed unary/ternary variant to 2.  This silently
//   misclassified 13 unary variants — `CheckedNeg`, `CheckedAbs`,
//   `SaturatingNeg`, `SaturatingAbs`, plus nine type-conversion
//   ops (`SextI`, `ZextI`, `FptruncF`, `FpextF`, `IntTrunc`,
//   `F32ToBits`, `F32FromBits`, `F64ToBits`, `F64FromBits`) — as
//   binary, breaking diagnostic / scheduler / verifier passes
//   that consumed the count.
//
// Same drift-collapse pattern as TensorSubOpcode.meta()
// (79369267d), GpuSubOpcode.meta() (dd84a929b), SystemSubOpcode
// (60b4cc3b9), MathSubOpcode (4b2792881), KernelRule (ec9cfc411).
// =========================================================================

/// Functional band an `ArithSubOpcode` belongs to.  Bands are
/// stamped per-variant in `meta()` rather than inferred from
/// byte-range arithmetic, so renumbering a variant cannot
/// silently move it between bands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArithCategory {
    /// `Checked*` ops returning `Maybe<T>` on overflow.
    CheckedArithmetic,
    /// `Overflowing*` ops returning `(result, overflow_flag)`.
    OverflowingArithmetic,
    /// `Poly*` ops dispatching on operand type at runtime.
    PolymorphicArithmetic,
    /// `Saturating*` ops clamping at type bounds.
    SaturatingArithmetic,
    /// `Wrapping*` ops with modular arithmetic semantics.
    WrappingArithmetic,
    /// Bit-counting ops: `Clz`, `Ctz`, `Popcnt`, `Bswap`,
    /// `BitReverse`, `RotateLeft`, `RotateRight`.
    BitCounting,
    /// Two-argument float-only ops: `Atan2`, `Hypot`, `Copysign`,
    /// `Pow`, `LogBase`, `Fmod`, `Remainder`, `Fdim`.
    BinaryFloat,
    /// Width / precision / bit-pattern conversions: `SextI`,
    /// `ZextI`, `FptruncF`, `FpextF`, `IntTrunc`, `F*ToBits`,
    /// `F*FromBits`.
    TypeConversions,
}

impl ArithCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CheckedArithmetic     => "Checked Arithmetic",
            Self::OverflowingArithmetic => "Overflowing Arithmetic",
            Self::PolymorphicArithmetic => "Polymorphic Arithmetic",
            Self::SaturatingArithmetic  => "Saturating Arithmetic",
            Self::WrappingArithmetic    => "Wrapping Arithmetic",
            Self::BitCounting           => "Bit Counting",
            Self::BinaryFloat           => "Binary Float",
            Self::TypeConversions       => "Type Conversions",
        }
    }
}

/// Co-located metadata for one `ArithSubOpcode` variant.
///
/// Every reference-data field a caller might ask for is captured
/// here; `ArithSubOpcode::meta()` is the only site that
/// constructs values of this type, so a single match keeps every
/// accessor consistent.
#[derive(Debug, Clone, Copy)]
pub struct ArithOpMeta {
    /// All-caps mnemonic (`"CHECKED_ADD_I"`, `"WRAPPING_NEG"`).
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: ArithCategory,
    /// The op returns `Maybe<T>` (None on overflow).
    pub is_checked: bool,
    /// The op returns `(result, did_overflow)`.
    pub is_overflowing: bool,
    /// The op dispatches on operand type at runtime.
    pub is_polymorphic: bool,
    /// The op is a two-argument float-only operation.
    pub is_binary_float: bool,
    /// Number of source operands (1 = unary, 2 = binary, 3 = ternary).
    pub operand_count: u8,
}

impl ArithSubOpcode {
    /// Creates an arithmetic sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Checked Arithmetic (signed)
            0x00 => Some(Self::CheckedAddI),
            0x01 => Some(Self::CheckedSubI),
            0x02 => Some(Self::CheckedMulI),
            0x03 => Some(Self::CheckedDivI),
            // Checked Arithmetic (unsigned)
            0x04 => Some(Self::CheckedAddU),
            0x05 => Some(Self::CheckedSubU),
            0x06 => Some(Self::CheckedMulU),
            // Checked unary signed (closes T::MIN gap)
            0x07 => Some(Self::CheckedNeg),
            0x08 => Some(Self::CheckedAbs),
            // Overflowing Arithmetic
            0x10 => Some(Self::OverflowingAddI),
            0x11 => Some(Self::OverflowingSubI),
            0x12 => Some(Self::OverflowingMulI),
            // Polymorphic Arithmetic
            0x20 => Some(Self::PolyAdd),
            0x21 => Some(Self::PolySub),
            0x22 => Some(Self::PolyMul),
            0x23 => Some(Self::PolyDiv),
            0x24 => Some(Self::PolyNeg),
            0x25 => Some(Self::PolyRem),
            0x26 => Some(Self::PolyAbs),
            0x27 => Some(Self::PolySignum),
            0x28 => Some(Self::PolyMin),
            0x29 => Some(Self::PolyMax),
            0x2A => Some(Self::PolyClamp),
            // Saturating Arithmetic
            0x30 => Some(Self::SaturatingAdd),
            0x31 => Some(Self::SaturatingSub),
            0x32 => Some(Self::SaturatingMul),
            0x33 => Some(Self::SaturatingNeg),
            0x34 => Some(Self::SaturatingAbs),
            // Wrapping Arithmetic
            0x40 => Some(Self::WrappingAdd),
            0x41 => Some(Self::WrappingSub),
            0x42 => Some(Self::WrappingMul),
            0x43 => Some(Self::WrappingNeg),
            0x44 => Some(Self::WrappingShl),
            0x45 => Some(Self::WrappingShr),
            0x46 => Some(Self::WrappingDiv),
            0x47 => Some(Self::WrappingRem),
            0x48 => Some(Self::WrappingAbs),
            // Bit Counting Operations
            0x50 => Some(Self::Clz),
            0x51 => Some(Self::Ctz),
            0x52 => Some(Self::Popcnt),
            0x53 => Some(Self::Bswap),
            0x54 => Some(Self::BitReverse),
            0x55 => Some(Self::RotateLeft),
            0x56 => Some(Self::RotateRight),
            0x57 => Some(Self::FunnelShiftLeft),
            0x58 => Some(Self::FunnelShiftRight),
            0x59 => Some(Self::FxHashBytes),
            // Binary Float Operations
            0x60 => Some(Self::Atan2),
            0x61 => Some(Self::Hypot),
            0x62 => Some(Self::Copysign),
            0x63 => Some(Self::Pow),
            0x64 => Some(Self::LogBase),
            0x65 => Some(Self::Fmod),
            0x66 => Some(Self::Remainder),
            0x67 => Some(Self::Fdim),
            // Type Conversions
            0x70 => Some(Self::SextI),
            0x71 => Some(Self::ZextI),
            0x72 => Some(Self::FptruncF),
            0x73 => Some(Self::FpextF),
            0x74 => Some(Self::IntTrunc),
            // Float bit reinterpretation
            0x75 => Some(Self::F32ToBits),
            0x76 => Some(Self::F32FromBits),
            0x77 => Some(Self::F64ToBits),
            0x78 => Some(Self::F64FromBits),
            _ => None,
        }
    }

    /// Returns the byte value of this arithmetic sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `is_checked` / `is_overflowing` / `is_polymorphic` /
    /// `is_binary_float` / `operand_count`.  Adding a new variant
    /// requires exactly one entry here; sibling accessors are
    /// `#[inline]` projections through this method's return value.
    pub const fn meta(self) -> ArithOpMeta {
        use ArithCategory::{
            BinaryFloat, BitCounting, CheckedArithmetic, OverflowingArithmetic,
            PolymorphicArithmetic, SaturatingArithmetic, TypeConversions, WrappingArithmetic,
        };

        // Field order: mnemonic, category, checked, overflowing,
        // polymorphic, binary_float, operand_count.  Single-line
        // entries keep drift between sibling rows obvious.
        macro_rules! m {
            ($mn:expr, $cat:ident,
             ck=$ck:literal, ov=$ov:literal, poly=$poly:literal,
             bf=$bf:literal, oc=$oc:expr $(,)?) => {
                ArithOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    is_checked: $ck,
                    is_overflowing: $ov,
                    is_polymorphic: $poly,
                    is_binary_float: $bf,
                    operand_count: $oc,
                }
            };
        }

        match self {
            // ===== Checked Arithmetic (0x00-0x0F) — Returns Maybe<T> =====
            // is_checked=true uniformly across the band — closes
            // the legacy CheckedNeg / CheckedAbs undercount.
            Self::CheckedAddI       => m!("CHECKED_ADD_I",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            Self::CheckedSubI       => m!("CHECKED_SUB_I",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            Self::CheckedMulI       => m!("CHECKED_MUL_I",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            Self::CheckedDivI       => m!("CHECKED_DIV_I",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            Self::CheckedAddU       => m!("CHECKED_ADD_U",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            Self::CheckedSubU       => m!("CHECKED_SUB_U",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            Self::CheckedMulU       => m!("CHECKED_MUL_U",      CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=2),
            // CheckedNeg / CheckedAbs are unary — closes legacy
            // operand_count gap that defaulted them to 2.
            Self::CheckedNeg        => m!("CHECKED_NEG",        CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=1),
            Self::CheckedAbs        => m!("CHECKED_ABS",        CheckedArithmetic,     ck=true,  ov=false, poly=false, bf=false, oc=1),

            // ===== Overflowing Arithmetic (0x10-0x1F) =====
            Self::OverflowingAddI   => m!("OVERFLOWING_ADD_I",  OverflowingArithmetic, ck=false, ov=true,  poly=false, bf=false, oc=2),
            Self::OverflowingSubI   => m!("OVERFLOWING_SUB_I",  OverflowingArithmetic, ck=false, ov=true,  poly=false, bf=false, oc=2),
            Self::OverflowingMulI   => m!("OVERFLOWING_MUL_I",  OverflowingArithmetic, ck=false, ov=true,  poly=false, bf=false, oc=2),

            // ===== Polymorphic Arithmetic (0x20-0x2F) =====
            // is_polymorphic=true uniformly across the band —
            // closes the legacy PolyAbs / PolySignum / PolyMin /
            // PolyMax / PolyClamp undercount.
            Self::PolyAdd           => m!("POLY_ADD",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolySub           => m!("POLY_SUB",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolyMul           => m!("POLY_MUL",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolyDiv           => m!("POLY_DIV",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolyNeg           => m!("POLY_NEG",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=1),
            Self::PolyRem           => m!("POLY_REM",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolyAbs           => m!("POLY_ABS",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=1),
            Self::PolySignum        => m!("POLY_SIGNUM",        PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=1),
            Self::PolyMin           => m!("POLY_MIN",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolyMax           => m!("POLY_MAX",           PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=2),
            Self::PolyClamp         => m!("POLY_CLAMP",         PolymorphicArithmetic, ck=false, ov=false, poly=true,  bf=false, oc=3),

            // ===== Saturating Arithmetic (0x30-0x3F) =====
            // SaturatingNeg / SaturatingAbs are unary — closes
            // legacy operand_count default-to-2 gap.
            Self::SaturatingAdd     => m!("SATURATING_ADD",     SaturatingArithmetic,  ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::SaturatingSub     => m!("SATURATING_SUB",     SaturatingArithmetic,  ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::SaturatingMul     => m!("SATURATING_MUL",     SaturatingArithmetic,  ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::SaturatingNeg     => m!("SATURATING_NEG",     SaturatingArithmetic,  ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::SaturatingAbs     => m!("SATURATING_ABS",     SaturatingArithmetic,  ck=false, ov=false, poly=false, bf=false, oc=1),

            // ===== Wrapping Arithmetic (0x40-0x4F) =====
            Self::WrappingAdd       => m!("WRAPPING_ADD",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingSub       => m!("WRAPPING_SUB",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingMul       => m!("WRAPPING_MUL",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingNeg       => m!("WRAPPING_NEG",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::WrappingShl       => m!("WRAPPING_SHL",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingShr       => m!("WRAPPING_SHR",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingDiv       => m!("WRAPPING_DIV",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingRem       => m!("WRAPPING_REM",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::WrappingAbs       => m!("WRAPPING_ABS",       WrappingArithmetic,    ck=false, ov=false, poly=false, bf=false, oc=1),

            // ===== Bit Counting (0x50-0x5F) =====
            Self::Clz               => m!("CLZ",                BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::Ctz               => m!("CTZ",                BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::Popcnt            => m!("POPCNT",             BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::Bswap             => m!("BSWAP",              BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::BitReverse        => m!("BIT_REVERSE",        BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::RotateLeft        => m!("ROTATE_LEFT",        BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::RotateRight       => m!("ROTATE_RIGHT",       BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::FunnelShiftLeft   => m!("FUNNEL_SHIFT_LEFT",  BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=3),
            Self::FxHashBytes       => m!("FXHASH_BYTES",       BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=2),
            Self::FunnelShiftRight  => m!("FUNNEL_SHIFT_RIGHT", BitCounting,           ck=false, ov=false, poly=false, bf=false, oc=3),

            // ===== Binary Float (0x60-0x6F) =====
            // is_binary_float=true uniformly across the band.
            Self::Atan2             => m!("ATAN2",              BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::Hypot             => m!("HYPOT",              BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::Copysign          => m!("COPYSIGN",           BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::Pow               => m!("POW",                BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::LogBase           => m!("LOG_BASE",           BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::Fmod              => m!("FMOD",               BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::Remainder         => m!("REMAINDER",          BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),
            Self::Fdim              => m!("FDIM",               BinaryFloat,           ck=false, ov=false, poly=false, bf=true,  oc=2),

            // ===== Type Conversions (0x70-0x7F) =====
            // All unary — closes the legacy operand_count default-
            // to-2 gap on every entry in this band.
            Self::SextI             => m!("SEXT_I",             TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::ZextI             => m!("ZEXT_I",             TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::FptruncF          => m!("FPTRUNC_F",          TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::FpextF            => m!("FPEXT_F",            TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::IntTrunc          => m!("INT_TRUNC",          TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::F32ToBits         => m!("F32_TO_BITS",        TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::F32FromBits       => m!("F32_FROM_BITS",      TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::F64ToBits         => m!("F64_TO_BITS",        TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
            Self::F64FromBits       => m!("F64_FROM_BITS",      TypeConversions,       ck=false, ov=false, poly=false, bf=false, oc=1),
        }
    }

    /// Returns the mnemonic string for this arithmetic sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category name for this sub-opcode range.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this is a checked operation (returns Maybe<T>).
    #[inline]
    pub fn is_checked(self) -> bool {
        self.meta().is_checked
    }

    /// Returns true if this is an overflowing operation (returns (result, flag)).
    #[inline]
    pub fn is_overflowing(self) -> bool {
        self.meta().is_overflowing
    }

    /// Returns true if this is a polymorphic operation (type-dispatched).
    #[inline]
    pub fn is_polymorphic(self) -> bool {
        self.meta().is_polymorphic
    }

    /// Returns true if this is a binary float operation (float-only, two operands).
    #[inline]
    pub fn is_binary_float(self) -> bool {
        self.meta().is_binary_float
    }

    /// Returns the number of source operands for this operation.
    #[inline]
    pub fn operand_count(self) -> usize {
        self.meta().operand_count as usize
    }
}

// ============================================================================
// Comparison Extended Sub-Opcodes
// ============================================================================

/// Comparison extended sub-opcodes for unsigned integer comparisons.
///
/// Used with `CmpExtended` (0x4F) prefix opcode.
///
/// # Encoding
///
/// ```text
/// [0x4F] [sub_opcode:u8] [dst:reg] [a:reg] [b:reg]
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum CmpSubOpcode {
    /// Unsigned less than: `dst = (a <u b)`
    LtU = 0x00,
    /// Unsigned less or equal: `dst = (a <=u b)`
    LeU = 0x01,
    /// Unsigned greater than: `dst = (a >u b)`
    GtU = 0x02,
    /// Unsigned greater or equal: `dst = (a >=u b)`
    GeU = 0x03,
}

impl CmpSubOpcode {
    /// Creates a comparison sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::LtU),
            0x01 => Some(Self::LeU),
            0x02 => Some(Self::GtU),
            0x03 => Some(Self::GeU),
            _ => None,
        }
    }

    /// Returns the byte value of this sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns a human-readable name for this sub-opcode.
    pub fn name(self) -> &'static str {
        match self {
            Self::LtU => "LT_U",
            Self::LeU => "LE_U",
            Self::GtU => "GT_U",
            Self::GeU => "GE_U",
        }
    }
}

// ============================================================================
// Math Extended Sub-Opcodes
// ============================================================================

/// Math Extended sub-opcodes for transcendental and special functions.
///
/// Used with `MathExtended` (0x29) opcode prefix. All operations are implemented
/// using native Rust methods which map directly to LLVM intrinsics for AOT compilation.
///
/// # Sub-opcode Ranges
///
/// - 0x00-0x07: Trigonometric F64 (sin, cos, tan, asin, acos, atan, atan2)
/// - 0x08-0x0F: Trigonometric F32
/// - 0x10-0x17: Hyperbolic F64 (sinh, cosh, tanh, asinh, acosh, atanh)
/// - 0x18-0x1F: Hyperbolic F32
/// - 0x20-0x28: Exponential F64 (exp, exp2, expm1, log, log2, log10, log1p, pow, powi)
/// - 0x29-0x2F: Exponential F32
/// - 0x30-0x37: Root/Power F64 (sqrt, cbrt, hypot)
/// - 0x38-0x3F: Root/Power F32
/// - 0x40-0x47: Rounding F64 (floor, ceil, round, trunc)
/// - 0x48-0x4F: Rounding F32
/// - 0x50-0x57: Special F64 (abs, copysign, fma, fmod, remainder, fdim, minnum, maxnum)
/// - 0x58-0x5F: Special F32
/// - 0x60-0x67: Classification F64 (is_nan, is_inf, is_finite)
/// - 0x68-0x6F: Classification F32
///
/// # Performance
///
/// - Interpreter: ~2ns per operation (native Rust method call)
/// - AOT (LLVM): Maps to `llvm.sin.f64`, `llvm.sqrt.f64`, etc.
/// - AOT (MLIR): Maps to `math.sin`, `math.sqrt`, etc.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum MathSubOpcode {
    // ========================================================================
    // Trigonometric F64 (0x00-0x07)
    // ========================================================================
    /// sin(x) - Sine (F64).
    ///
    /// Format: `dst:reg, src:reg`
    SinF64 = 0x00,
    /// cos(x) - Cosine (F64).
    ///
    /// Format: `dst:reg, src:reg`
    CosF64 = 0x01,
    /// tan(x) - Tangent (F64).
    ///
    /// Format: `dst:reg, src:reg`
    TanF64 = 0x02,
    /// asin(x) - Arc sine (F64).
    ///
    /// Format: `dst:reg, src:reg`
    AsinF64 = 0x03,
    /// acos(x) - Arc cosine (F64).
    ///
    /// Format: `dst:reg, src:reg`
    AcosF64 = 0x04,
    /// atan(x) - Arc tangent (F64).
    ///
    /// Format: `dst:reg, src:reg`
    AtanF64 = 0x05,
    /// atan2(y, x) - Two-argument arc tangent (F64).
    ///
    /// Format: `dst:reg, y:reg, x:reg`
    Atan2F64 = 0x06,

    // ========================================================================
    // Trigonometric F32 (0x08-0x0F)
    // ========================================================================
    /// sin(x) - Sine (F32).
    SinF32 = 0x08,
    /// cos(x) - Cosine (F32).
    CosF32 = 0x09,
    /// tan(x) - Tangent (F32).
    TanF32 = 0x0A,
    /// asin(x) - Arc sine (F32).
    AsinF32 = 0x0B,
    /// acos(x) - Arc cosine (F32).
    AcosF32 = 0x0C,
    /// atan(x) - Arc tangent (F32).
    AtanF32 = 0x0D,
    /// atan2(y, x) - Two-argument arc tangent (F32).
    Atan2F32 = 0x0E,

    // ========================================================================
    // Hyperbolic F64 (0x10-0x17)
    // ========================================================================
    /// sinh(x) - Hyperbolic sine (F64).
    SinhF64 = 0x10,
    /// cosh(x) - Hyperbolic cosine (F64).
    CoshF64 = 0x11,
    /// tanh(x) - Hyperbolic tangent (F64).
    TanhF64 = 0x12,
    /// asinh(x) - Inverse hyperbolic sine (F64).
    AsinhF64 = 0x13,
    /// acosh(x) - Inverse hyperbolic cosine (F64).
    AcoshF64 = 0x14,
    /// atanh(x) - Inverse hyperbolic tangent (F64).
    AtanhF64 = 0x15,

    // ========================================================================
    // Hyperbolic F32 (0x18-0x1F)
    // ========================================================================
    /// sinh(x) - Hyperbolic sine (F32).
    SinhF32 = 0x18,
    /// cosh(x) - Hyperbolic cosine (F32).
    CoshF32 = 0x19,
    /// tanh(x) - Hyperbolic tangent (F32).
    TanhF32 = 0x1A,
    /// asinh(x) - Inverse hyperbolic sine (F32).
    AsinhF32 = 0x1B,
    /// acosh(x) - Inverse hyperbolic cosine (F32).
    AcoshF32 = 0x1C,
    /// atanh(x) - Inverse hyperbolic tangent (F32).
    AtanhF32 = 0x1D,

    // ========================================================================
    // Exponential/Logarithmic F64 (0x20-0x28)
    // ========================================================================
    /// exp(x) - e^x (F64).
    ExpF64 = 0x20,
    /// exp2(x) - 2^x (F64).
    Exp2F64 = 0x21,
    /// expm1(x) - e^x - 1 (F64). More accurate for small x.
    Expm1F64 = 0x22,
    /// log(x) - Natural logarithm (F64).
    LogF64 = 0x23,
    /// log2(x) - Base-2 logarithm (F64).
    Log2F64 = 0x24,
    /// log10(x) - Base-10 logarithm (F64).
    Log10F64 = 0x25,
    /// log1p(x) - ln(1 + x) (F64). More accurate for small x.
    Log1pF64 = 0x26,
    /// pow(base, exp) - base^exp (F64).
    ///
    /// Format: `dst:reg, base:reg, exp:reg`
    PowF64 = 0x27,
    /// powi(base, int_exp) - base^int_exp (F64, i32).
    ///
    /// Format: `dst:reg, base:reg, exp:reg`
    PowiF64 = 0x28,

    // ========================================================================
    // Exponential/Logarithmic F32 (0x29-0x2F)
    // ========================================================================
    /// exp(x) - e^x (F32).
    ExpF32 = 0x29,
    /// exp2(x) - 2^x (F32).
    Exp2F32 = 0x2A,
    /// expm1(x) - e^x - 1 (F32).
    Expm1F32 = 0x2B,
    /// log(x) - Natural logarithm (F32).
    LogF32 = 0x2C,
    /// log2(x) - Base-2 logarithm (F32).
    Log2F32 = 0x2D,
    /// log10(x) - Base-10 logarithm (F32).
    Log10F32 = 0x2E,
    /// log1p(x) - ln(1 + x) (F32).
    Log1pF32 = 0x2F,

    // ========================================================================
    // Root/Power Functions F64 (0x30-0x37)
    // ========================================================================
    /// sqrt(x) - Square root (F64).
    SqrtF64 = 0x30,
    /// cbrt(x) - Cube root (F64).
    CbrtF64 = 0x31,
    /// hypot(x, y) - sqrt(x² + y²) without overflow (F64).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    HypotF64 = 0x32,

    // ========================================================================
    // Root/Power Functions F32 (0x38-0x3F)
    // ========================================================================
    /// sqrt(x) - Square root (F32).
    SqrtF32 = 0x38,
    /// cbrt(x) - Cube root (F32).
    CbrtF32 = 0x39,
    /// hypot(x, y) - sqrt(x² + y²) without overflow (F32).
    HypotF32 = 0x3A,
    /// pow(base, exp) - base^exp (F32).
    PowF32 = 0x3B,
    /// powi(base, int_exp) - base^int_exp (F32).
    PowiF32 = 0x3C,

    // ========================================================================
    // Rounding F64 (0x40-0x47)
    // ========================================================================
    /// floor(x) - Round toward negative infinity (F64).
    FloorF64 = 0x40,
    /// ceil(x) - Round toward positive infinity (F64).
    CeilF64 = 0x41,
    /// round(x) - Round to nearest integer (F64).
    RoundF64 = 0x42,
    /// trunc(x) - Round toward zero (F64).
    TruncF64 = 0x43,
    /// roundeven(x) - Round to nearest integer, ties to even (F64).
    /// Backs `roundeven` / `rint` / `nearbyint` (all round-ties-to-even in
    /// the default rounding mode). (FLOAT-ROUNDMODES-1)
    RoundEvenF64 = 0x44,

    // ========================================================================
    // Rounding F32 (0x48-0x4F)
    // ========================================================================
    /// floor(x) - Round toward negative infinity (F32).
    FloorF32 = 0x48,
    /// ceil(x) - Round toward positive infinity (F32).
    CeilF32 = 0x49,
    /// round(x) - Round to nearest integer (F32).
    RoundF32 = 0x4A,
    /// trunc(x) - Round toward zero (F32).
    TruncF32 = 0x4B,

    // ========================================================================
    // Special Functions F64 (0x50-0x57)
    // ========================================================================
    /// abs(x) - Absolute value (F64).
    AbsF64 = 0x50,
    /// copysign(magnitude, sign) - Copy sign (F64).
    ///
    /// Format: `dst:reg, mag:reg, sign:reg`
    CopysignF64 = 0x51,
    /// fma(a, b, c) - Fused multiply-add: a*b + c (F64).
    ///
    /// Format: `dst:reg, a:reg, b:reg, c:reg`
    FmaF64 = 0x52,
    /// fmod(x, y) - Floating-point remainder (F64).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    FmodF64 = 0x53,
    /// remainder(x, y) - IEEE 754 remainder (F64).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    RemainderF64 = 0x54,
    /// fdim(x, y) - Positive difference: max(x-y, 0) (F64).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    FdimF64 = 0x55,
    /// minnum(x, y) - Minimum (NaN-propagating) (F64).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    MinnumF64 = 0x56,
    /// maxnum(x, y) - Maximum (NaN-propagating) (F64).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    MaxnumF64 = 0x57,

    // ========================================================================
    // Special Functions F32 (0x58-0x5F)
    // ========================================================================
    /// abs(x) - Absolute value (F32).
    AbsF32 = 0x58,
    /// copysign(magnitude, sign) - Copy sign (F32).
    CopysignF32 = 0x59,
    /// fma(a, b, c) - Fused multiply-add (F32).
    FmaF32 = 0x5A,
    /// minnum(x, y) - Minimum (NaN-propagating) (F32).
    MinnumF32 = 0x5B,
    /// maxnum(x, y) - Maximum (NaN-propagating) (F32).
    MaxnumF32 = 0x5C,
    /// fmod(x, y) - Floating-point remainder (F32).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    FmodF32 = 0x5D,
    /// remainder(x, y) - IEEE 754 remainder (F32).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    RemainderF32 = 0x5E,
    /// fdim(x, y) - Positive difference: max(x-y, 0) (F32).
    ///
    /// Format: `dst:reg, x:reg, y:reg`
    FdimF32 = 0x5F,

    // ========================================================================
    // Classification F64 (0x60-0x67)
    // ========================================================================
    /// is_nan(x) - Check if NaN (F64).
    IsNanF64 = 0x60,
    /// is_infinite(x) - Check if infinite (F64).
    IsInfF64 = 0x61,
    /// is_finite(x) - Check if finite (F64).
    IsFiniteF64 = 0x62,
    /// is_subnormal(x) - Check if subnormal/denormal (F64). (FLOAT-CLASSIFY-1)
    IsSubnormalF64 = 0x63,
    /// is_sign_negative(x) - Check sign bit set, incl. -0.0/-NaN (F64).
    IsSignNegativeF64 = 0x64,
    /// is_sign_positive(x) - Check sign bit clear, incl. +0.0/+NaN (F64).
    IsSignPositiveF64 = 0x65,

    // ========================================================================
    // Classification F32 (0x68-0x6F)
    // ========================================================================
    /// is_nan(x) - Check if NaN (F32).
    IsNanF32 = 0x68,
    /// is_infinite(x) - Check if infinite (F32).
    IsInfF32 = 0x69,
    /// is_finite(x) - Check if finite (F32).
    IsFiniteF32 = 0x6A,
}

// =========================================================================
// MathSubOpcode metadata — single source of truth for the 80 variants.
//
// The legacy implementation maintained nine parallel match arms (one per
// `mnemonic` / `category` / `is_f64` / `is_f32` / `operand_count` /
// `llvm_intrinsic` / `mlir_op` accessor) plus byte-range matches on top
// of `to_byte()` for `category` / `is_f64` — three independently-spelled
// places where each variant's metadata lived.  The old `category()`
// + `is_f64()` byte-range tests also coupled the categorisation to the
// raw discriminant assignment, so renumbering a variant silently moved
// its category.
//
// `MathOpMeta` collapses every reference-data field into one struct and
// `MathSubOpcode::meta()` is the sole match site that maps variant →
// metadata.  All seven reference accessors become single-line
// projections; drift between mnemonic / llvm-name / category / width is
// structurally impossible because the entries are co-located.
//
// Drift-pin tests sit alongside the type definitions — see the
// `math_meta_drift` test module further down in this file.
// =========================================================================

/// Width of an IEEE-754 floating-point operation handled by `MathSubOpcode`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FloatWidth {
    /// Single-precision (32-bit) IEEE-754.
    F32,
    /// Double-precision (64-bit) IEEE-754.
    F64,
}

impl FloatWidth {
    /// Mnemonic suffix matching the spelling baked into variant names
    /// (`SIN_F64`, `SIN_F32`).
    pub const fn mnemonic_suffix(self) -> &'static str {
        match self {
            Self::F32 => "F32",
            Self::F64 => "F64",
        }
    }

    /// LLVM intrinsic suffix (`f64`, `f32`).
    pub const fn llvm_suffix(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }
}

/// Functional grouping a `MathSubOpcode` belongs to.  Mirrors the
/// 0x00-aligned 16-byte encoding bands but is now driven from the
/// per-variant `meta()` table — *not* from byte-range arithmetic — so
/// renumbering a variant can never silently move it between bands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MathCategory {
    /// `sin` / `cos` / `tan` / `asin` / `acos` / `atan` / `atan2`.
    Trigonometric,
    /// Hyperbolic forms of the trig functions.
    Hyperbolic,
    /// `exp` / `expm1` / `log` family + `pow` / `powi`.
    ExpLog,
    /// `sqrt` / `cbrt` / `hypot`.
    RootPower,
    /// `floor` / `ceil` / `round` / `trunc`.
    Rounding,
    /// `abs` / `copysign` / `fma` / `fmod` / `remainder` / `fdim`
    /// / `minnum` / `maxnum`.
    Special,
    /// `is_nan` / `is_infinite` / `is_finite`.
    Classification,
}

impl MathCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Trigonometric => "Trigonometric",
            Self::Hyperbolic => "Hyperbolic",
            Self::ExpLog => "Exponential/Logarithmic",
            Self::RootPower => "Root/Power",
            Self::Rounding => "Rounding",
            Self::Special => "Special",
            Self::Classification => "Classification",
        }
    }
}

/// Co-located metadata for one `MathSubOpcode` variant.
///
/// Every reference-data field a caller might ask for is captured here;
/// `MathSubOpcode::meta()` is the only site that constructs values of
/// this type, so a single match keeps every accessor consistent.
#[derive(Debug, Clone, Copy)]
pub struct MathOpMeta {
    /// All-caps mnemonic (`"SIN_F64"`).
    pub mnemonic: &'static str,
    /// Functional category for diagnostics / docs.
    pub category: MathCategory,
    /// IEEE-754 width.
    pub width: FloatWidth,
    /// Number of source operands (1 = unary, 2 = binary, 3 = ternary).
    pub operand_count: u8,
    /// Fully-qualified LLVM intrinsic name (`"llvm.sin.f64"`).
    pub llvm_intrinsic: &'static str,
    /// Equivalent MLIR `math` dialect op (`Some("math.sin")`), or
    /// `None` when LLVM is the only lowering path.
    pub mlir_op: Option<&'static str>,
}

impl MathSubOpcode {
    /// Creates a math sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Trigonometric F64
            0x00 => Some(Self::SinF64),
            0x01 => Some(Self::CosF64),
            0x02 => Some(Self::TanF64),
            0x03 => Some(Self::AsinF64),
            0x04 => Some(Self::AcosF64),
            0x05 => Some(Self::AtanF64),
            0x06 => Some(Self::Atan2F64),
            // Trigonometric F32
            0x08 => Some(Self::SinF32),
            0x09 => Some(Self::CosF32),
            0x0A => Some(Self::TanF32),
            0x0B => Some(Self::AsinF32),
            0x0C => Some(Self::AcosF32),
            0x0D => Some(Self::AtanF32),
            0x0E => Some(Self::Atan2F32),
            // Hyperbolic F64
            0x10 => Some(Self::SinhF64),
            0x11 => Some(Self::CoshF64),
            0x12 => Some(Self::TanhF64),
            0x13 => Some(Self::AsinhF64),
            0x14 => Some(Self::AcoshF64),
            0x15 => Some(Self::AtanhF64),
            // Hyperbolic F32
            0x18 => Some(Self::SinhF32),
            0x19 => Some(Self::CoshF32),
            0x1A => Some(Self::TanhF32),
            0x1B => Some(Self::AsinhF32),
            0x1C => Some(Self::AcoshF32),
            0x1D => Some(Self::AtanhF32),
            // Exponential F64
            0x20 => Some(Self::ExpF64),
            0x21 => Some(Self::Exp2F64),
            0x22 => Some(Self::Expm1F64),
            0x23 => Some(Self::LogF64),
            0x24 => Some(Self::Log2F64),
            0x25 => Some(Self::Log10F64),
            0x26 => Some(Self::Log1pF64),
            0x27 => Some(Self::PowF64),
            0x28 => Some(Self::PowiF64),
            // Exponential F32
            0x29 => Some(Self::ExpF32),
            0x2A => Some(Self::Exp2F32),
            0x2B => Some(Self::Expm1F32),
            0x2C => Some(Self::LogF32),
            0x2D => Some(Self::Log2F32),
            0x2E => Some(Self::Log10F32),
            0x2F => Some(Self::Log1pF32),
            // Root F64
            0x30 => Some(Self::SqrtF64),
            0x31 => Some(Self::CbrtF64),
            0x32 => Some(Self::HypotF64),
            // Root F32
            0x38 => Some(Self::SqrtF32),
            0x39 => Some(Self::CbrtF32),
            0x3A => Some(Self::HypotF32),
            0x3B => Some(Self::PowF32),
            0x3C => Some(Self::PowiF32),
            // Rounding F64
            0x40 => Some(Self::FloorF64),
            0x41 => Some(Self::CeilF64),
            0x42 => Some(Self::RoundF64),
            0x43 => Some(Self::TruncF64),
            0x44 => Some(Self::RoundEvenF64),
            // Rounding F32
            0x48 => Some(Self::FloorF32),
            0x49 => Some(Self::CeilF32),
            0x4A => Some(Self::RoundF32),
            0x4B => Some(Self::TruncF32),
            // Special F64
            0x50 => Some(Self::AbsF64),
            0x51 => Some(Self::CopysignF64),
            0x52 => Some(Self::FmaF64),
            0x53 => Some(Self::FmodF64),
            0x54 => Some(Self::RemainderF64),
            0x55 => Some(Self::FdimF64),
            0x56 => Some(Self::MinnumF64),
            0x57 => Some(Self::MaxnumF64),
            // Special F32
            0x58 => Some(Self::AbsF32),
            0x59 => Some(Self::CopysignF32),
            0x5A => Some(Self::FmaF32),
            0x5B => Some(Self::MinnumF32),
            0x5C => Some(Self::MaxnumF32),
            0x5D => Some(Self::FmodF32),
            0x5E => Some(Self::RemainderF32),
            0x5F => Some(Self::FdimF32),
            // Classification F64
            0x60 => Some(Self::IsNanF64),
            0x61 => Some(Self::IsInfF64),
            0x62 => Some(Self::IsFiniteF64),
            0x63 => Some(Self::IsSubnormalF64),
            0x64 => Some(Self::IsSignNegativeF64),
            0x65 => Some(Self::IsSignPositiveF64),
            // Classification F32
            0x68 => Some(Self::IsNanF32),
            0x69 => Some(Self::IsInfF32),
            0x6A => Some(Self::IsFiniteF32),
            _ => None,
        }
    }

    /// Returns the byte value of this math sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` / `width` /
    /// `operand_count` / `llvm_intrinsic` / `mlir_op`.  All sibling
    /// accessors are thin projections of this method's return value;
    /// new variants must be added here once and only once.
    pub const fn meta(self) -> MathOpMeta {
        use FloatWidth::{F32, F64};
        use MathCategory::{
            Classification, ExpLog, Hyperbolic, Rounding, RootPower, Special, Trigonometric,
        };

        // One-line entries.  Field order matches the MathOpMeta struct
        // declaration (mnemonic, category, width, operand_count,
        // llvm_intrinsic, mlir_op) so each variant fits on a single
        // visual row and drift between sibling variants is obvious.
        macro_rules! m {
            ($mn:expr, $cat:ident, $w:ident, $oc:expr, $llvm:expr, $mlir:expr $(,)?) => {
                MathOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    width: $w,
                    operand_count: $oc,
                    llvm_intrinsic: $llvm,
                    mlir_op: $mlir,
                }
            };
        }

        match self {
            // ===== Trigonometric =====
            Self::SinF64    => m!("SIN_F64",    Trigonometric, F64, 1, "llvm.sin.f64",    Some("math.sin")),
            Self::CosF64    => m!("COS_F64",    Trigonometric, F64, 1, "llvm.cos.f64",    Some("math.cos")),
            Self::TanF64    => m!("TAN_F64",    Trigonometric, F64, 1, "llvm.tan.f64",    Some("math.tan")),
            Self::AsinF64   => m!("ASIN_F64",   Trigonometric, F64, 1, "llvm.asin.f64",   Some("math.asin")),
            Self::AcosF64   => m!("ACOS_F64",   Trigonometric, F64, 1, "llvm.acos.f64",   Some("math.acos")),
            Self::AtanF64   => m!("ATAN_F64",   Trigonometric, F64, 1, "llvm.atan.f64",   Some("math.atan")),
            Self::Atan2F64  => m!("ATAN2_F64",  Trigonometric, F64, 2, "llvm.atan2.f64",  Some("math.atan2")),
            Self::SinF32    => m!("SIN_F32",    Trigonometric, F32, 1, "llvm.sin.f32",    Some("math.sin")),
            Self::CosF32    => m!("COS_F32",    Trigonometric, F32, 1, "llvm.cos.f32",    Some("math.cos")),
            Self::TanF32    => m!("TAN_F32",    Trigonometric, F32, 1, "llvm.tan.f32",    Some("math.tan")),
            Self::AsinF32   => m!("ASIN_F32",   Trigonometric, F32, 1, "llvm.asin.f32",   Some("math.asin")),
            Self::AcosF32   => m!("ACOS_F32",   Trigonometric, F32, 1, "llvm.acos.f32",   Some("math.acos")),
            Self::AtanF32   => m!("ATAN_F32",   Trigonometric, F32, 1, "llvm.atan.f32",   Some("math.atan")),
            Self::Atan2F32  => m!("ATAN2_F32",  Trigonometric, F32, 2, "llvm.atan2.f32",  Some("math.atan2")),

            // ===== Hyperbolic =====
            Self::SinhF64   => m!("SINH_F64",   Hyperbolic,    F64, 1, "llvm.sinh.f64",   None),
            Self::CoshF64   => m!("COSH_F64",   Hyperbolic,    F64, 1, "llvm.cosh.f64",   None),
            Self::TanhF64   => m!("TANH_F64",   Hyperbolic,    F64, 1, "llvm.tanh.f64",   Some("math.tanh")),
            Self::AsinhF64  => m!("ASINH_F64",  Hyperbolic,    F64, 1, "llvm.asinh.f64",  None),
            Self::AcoshF64  => m!("ACOSH_F64",  Hyperbolic,    F64, 1, "llvm.acosh.f64",  None),
            Self::AtanhF64  => m!("ATANH_F64",  Hyperbolic,    F64, 1, "llvm.atanh.f64",  None),
            Self::SinhF32   => m!("SINH_F32",   Hyperbolic,    F32, 1, "llvm.sinh.f32",   None),
            Self::CoshF32   => m!("COSH_F32",   Hyperbolic,    F32, 1, "llvm.cosh.f32",   None),
            Self::TanhF32   => m!("TANH_F32",   Hyperbolic,    F32, 1, "llvm.tanh.f32",   Some("math.tanh")),
            Self::AsinhF32  => m!("ASINH_F32",  Hyperbolic,    F32, 1, "llvm.asinh.f32",  None),
            Self::AcoshF32  => m!("ACOSH_F32",  Hyperbolic,    F32, 1, "llvm.acosh.f32",  None),
            Self::AtanhF32  => m!("ATANH_F32",  Hyperbolic,    F32, 1, "llvm.atanh.f32",  None),

            // ===== Exponential / Logarithmic =====
            Self::ExpF64    => m!("EXP_F64",    ExpLog,        F64, 1, "llvm.exp.f64",        Some("math.exp")),
            Self::Exp2F64   => m!("EXP2_F64",   ExpLog,        F64, 1, "llvm.exp2.f64",       Some("math.exp2")),
            Self::Expm1F64  => m!("EXPM1_F64",  ExpLog,        F64, 1, "llvm.expm1.f64",      Some("math.expm1")),
            Self::LogF64    => m!("LOG_F64",    ExpLog,        F64, 1, "llvm.log.f64",        Some("math.log")),
            Self::Log2F64   => m!("LOG2_F64",   ExpLog,        F64, 1, "llvm.log2.f64",       Some("math.log2")),
            Self::Log10F64  => m!("LOG10_F64",  ExpLog,        F64, 1, "llvm.log10.f64",      Some("math.log10")),
            Self::Log1pF64  => m!("LOG1P_F64",  ExpLog,        F64, 1, "llvm.log1p.f64",      Some("math.log1p")),
            Self::PowF64    => m!("POW_F64",    ExpLog,        F64, 2, "llvm.pow.f64",        Some("math.powf")),
            Self::PowiF64   => m!("POWI_F64",   ExpLog,        F64, 2, "llvm.powi.f64.i32",   Some("math.ipowi")),
            Self::ExpF32    => m!("EXP_F32",    ExpLog,        F32, 1, "llvm.exp.f32",        Some("math.exp")),
            Self::Exp2F32   => m!("EXP2_F32",   ExpLog,        F32, 1, "llvm.exp2.f32",       Some("math.exp2")),
            Self::Expm1F32  => m!("EXPM1_F32",  ExpLog,        F32, 1, "llvm.expm1.f32",      Some("math.expm1")),
            Self::LogF32    => m!("LOG_F32",    ExpLog,        F32, 1, "llvm.log.f32",        Some("math.log")),
            Self::Log2F32   => m!("LOG2_F32",   ExpLog,        F32, 1, "llvm.log2.f32",       Some("math.log2")),
            Self::Log10F32  => m!("LOG10_F32",  ExpLog,        F32, 1, "llvm.log10.f32",      Some("math.log10")),
            Self::Log1pF32  => m!("LOG1P_F32",  ExpLog,        F32, 1, "llvm.log1p.f32",      Some("math.log1p")),

            // ===== Root / Power =====
            Self::SqrtF64   => m!("SQRT_F64",   RootPower,     F64, 1, "llvm.sqrt.f64",   Some("math.sqrt")),
            Self::CbrtF64   => m!("CBRT_F64",   RootPower,     F64, 1, "llvm.cbrt.f64",   Some("math.cbrt")),
            Self::HypotF64  => m!("HYPOT_F64",  RootPower,     F64, 2, "llvm.hypot.f64",  None),
            Self::SqrtF32   => m!("SQRT_F32",   RootPower,     F32, 1, "llvm.sqrt.f32",   Some("math.sqrt")),
            Self::CbrtF32   => m!("CBRT_F32",   RootPower,     F32, 1, "llvm.cbrt.f32",   Some("math.cbrt")),
            Self::HypotF32  => m!("HYPOT_F32",  RootPower,     F32, 2, "llvm.hypot.f32",  None),
            Self::PowF32    => m!("POW_F32",    RootPower,     F32, 2, "llvm.pow.f32",    Some("math.powf")),
            Self::PowiF32   => m!("POWI_F32",   RootPower,     F32, 2, "llvm.powi.f32.i32", Some("math.ipowi")),

            // ===== Rounding =====
            Self::FloorF64  => m!("FLOOR_F64",  Rounding,      F64, 1, "llvm.floor.f64",  Some("math.floor")),
            Self::CeilF64   => m!("CEIL_F64",   Rounding,      F64, 1, "llvm.ceil.f64",   Some("math.ceil")),
            Self::RoundF64  => m!("ROUND_F64",  Rounding,      F64, 1, "llvm.round.f64",  Some("math.round")),
            Self::TruncF64  => m!("TRUNC_F64",  Rounding,      F64, 1, "llvm.trunc.f64",  Some("math.trunc")),
            Self::RoundEvenF64 => m!("ROUNDEVEN_F64", Rounding, F64, 1, "llvm.roundeven.f64", Some("math.roundeven")),
            Self::FloorF32  => m!("FLOOR_F32",  Rounding,      F32, 1, "llvm.floor.f32",  Some("math.floor")),
            Self::CeilF32   => m!("CEIL_F32",   Rounding,      F32, 1, "llvm.ceil.f32",   Some("math.ceil")),
            Self::RoundF32  => m!("ROUND_F32",  Rounding,      F32, 1, "llvm.round.f32",  Some("math.round")),
            Self::TruncF32  => m!("TRUNC_F32",  Rounding,      F32, 1, "llvm.trunc.f32",  Some("math.trunc")),

            // ===== Special =====
            Self::AbsF64       => m!("ABS_F64",       Special, F64, 1, "llvm.fabs.f64",      Some("math.absf")),
            Self::CopysignF64  => m!("COPYSIGN_F64",  Special, F64, 2, "llvm.copysign.f64",  Some("math.copysign")),
            Self::FmaF64       => m!("FMA_F64",       Special, F64, 3, "llvm.fma.f64",       Some("math.fma")),
            Self::FmodF64      => m!("FMOD_F64",      Special, F64, 2, "llvm.fmod.f64",      None),
            Self::RemainderF64 => m!("REMAINDER_F64", Special, F64, 2, "llvm.remainder.f64", None),
            Self::FdimF64      => m!("FDIM_F64",      Special, F64, 2, "llvm.fdim.f64",      None),
            Self::MinnumF64    => m!("MINNUM_F64",    Special, F64, 2, "llvm.minnum.f64",    None),
            Self::MaxnumF64    => m!("MAXNUM_F64",    Special, F64, 2, "llvm.maxnum.f64",    None),
            Self::AbsF32       => m!("ABS_F32",       Special, F32, 1, "llvm.fabs.f32",      Some("math.absf")),
            Self::CopysignF32  => m!("COPYSIGN_F32",  Special, F32, 2, "llvm.copysign.f32",  Some("math.copysign")),
            Self::FmaF32       => m!("FMA_F32",       Special, F32, 3, "llvm.fma.f32",       Some("math.fma")),
            Self::MinnumF32    => m!("MINNUM_F32",    Special, F32, 2, "llvm.minnum.f32",    None),
            Self::MaxnumF32    => m!("MAXNUM_F32",    Special, F32, 2, "llvm.maxnum.f32",    None),
            Self::FmodF32      => m!("FMOD_F32",      Special, F32, 2, "llvm.fmod.f32",      None),
            Self::RemainderF32 => m!("REMAINDER_F32", Special, F32, 2, "llvm.remainder.f32", None),
            Self::FdimF32      => m!("FDIM_F32",      Special, F32, 2, "llvm.fdim.f32",      None),

            // ===== Classification =====
            Self::IsNanF64    => m!("IS_NAN_F64",    Classification, F64, 1, "llvm.is.fpclass.f64", None),
            Self::IsInfF64    => m!("IS_INF_F64",    Classification, F64, 1, "llvm.is.fpclass.f64", None),
            Self::IsFiniteF64 => m!("IS_FINITE_F64", Classification, F64, 1, "llvm.is.fpclass.f64", None),
            Self::IsSubnormalF64    => m!("IS_SUBNORMAL_F64",    Classification, F64, 1, "llvm.is.fpclass.f64", None),
            Self::IsSignNegativeF64 => m!("IS_SIGN_NEGATIVE_F64", Classification, F64, 1, "llvm.is.fpclass.f64", None),
            Self::IsSignPositiveF64 => m!("IS_SIGN_POSITIVE_F64", Classification, F64, 1, "llvm.is.fpclass.f64", None),
            Self::IsNanF32    => m!("IS_NAN_F32",    Classification, F32, 1, "llvm.is.fpclass.f32", None),
            Self::IsInfF32    => m!("IS_INF_F32",    Classification, F32, 1, "llvm.is.fpclass.f32", None),
            Self::IsFiniteF32 => m!("IS_FINITE_F32", Classification, F32, 1, "llvm.is.fpclass.f32", None),
        }
    }

    /// Returns the mnemonic string for this math sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category name for this sub-opcode.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns the IEEE-754 width of this operation.
    #[inline]
    pub fn width(self) -> FloatWidth {
        self.meta().width
    }

    /// Returns true if this is an F64 operation.
    #[inline]
    pub fn is_f64(self) -> bool {
        matches!(self.meta().width, FloatWidth::F64)
    }

    /// Returns true if this is an F32 operation.
    #[inline]
    pub fn is_f32(self) -> bool {
        matches!(self.meta().width, FloatWidth::F32)
    }

    /// Returns the number of source operands for this operation.
    #[inline]
    pub fn operand_count(self) -> usize {
        self.meta().operand_count as usize
    }

    /// Returns the LLVM intrinsic name for this operation.
    #[inline]
    pub fn llvm_intrinsic(self) -> &'static str {
        self.meta().llvm_intrinsic
    }

    /// Returns the MLIR operation name for this operation (if available).
    #[inline]
    pub fn mlir_op(self) -> Option<&'static str> {
        self.meta().mlir_op
    }

    /// Returns the F64 variant of this operation.
    ///
    /// For F64 variants, returns `self`.  For F32 variants,
    /// returns the structurally-paired F64 sibling (`SinF32 →
    /// SinF64`, `PowF32 → PowF64`, etc.).
    ///
    /// Used by the LLVM codegen lowering path
    /// (`lower_math_extended` in
    /// `crates/verum_codegen/src/llvm/instruction.rs`) which
    /// converts every floating-point operand through f64
    /// representation before invoking the corresponding LLVM
    /// intrinsic.  Calling `op.f64_sibling().llvm_intrinsic()`
    /// at the lowering site produces the canonical
    /// `@llvm.<op>.f64` name; routing through this method
    /// closes the legacy drift defect where 26 lowering arms
    /// hardcoded *libc* names (`"tan"`, `"asin"`, `"sinh"`,
    /// `"cbrt"`, `"hypot"`, `"remainder"`, `"fdim"`, `"expm1"`,
    /// `"log1p"`, `"pow"` for powi) — declaring external libc
    /// symbols at AOT link, violating the no-libc invariant.
    pub const fn f64_sibling(self) -> Self {
        match self {
            // ===== Trigonometric F32 → F64 =====
            Self::SinF32    => Self::SinF64,
            Self::CosF32    => Self::CosF64,
            Self::TanF32    => Self::TanF64,
            Self::AsinF32   => Self::AsinF64,
            Self::AcosF32   => Self::AcosF64,
            Self::AtanF32   => Self::AtanF64,
            Self::Atan2F32  => Self::Atan2F64,
            // ===== Hyperbolic F32 → F64 =====
            Self::SinhF32   => Self::SinhF64,
            Self::CoshF32   => Self::CoshF64,
            Self::TanhF32   => Self::TanhF64,
            Self::AsinhF32  => Self::AsinhF64,
            Self::AcoshF32  => Self::AcoshF64,
            Self::AtanhF32  => Self::AtanhF64,
            // ===== Exponential / Logarithmic F32 → F64 =====
            Self::ExpF32    => Self::ExpF64,
            Self::Exp2F32   => Self::Exp2F64,
            Self::Expm1F32  => Self::Expm1F64,
            Self::LogF32    => Self::LogF64,
            Self::Log2F32   => Self::Log2F64,
            Self::Log10F32  => Self::Log10F64,
            Self::Log1pF32  => Self::Log1pF64,
            // ===== Root / Power F32 → F64 =====
            Self::SqrtF32   => Self::SqrtF64,
            Self::CbrtF32   => Self::CbrtF64,
            Self::HypotF32  => Self::HypotF64,
            Self::PowF32    => Self::PowF64,
            Self::PowiF32   => Self::PowiF64,
            // ===== Rounding F32 → F64 =====
            Self::FloorF32  => Self::FloorF64,
            Self::CeilF32   => Self::CeilF64,
            Self::RoundF32  => Self::RoundF64,
            Self::TruncF32  => Self::TruncF64,
            // ===== Special F32 → F64 =====
            Self::AbsF32       => Self::AbsF64,
            Self::CopysignF32  => Self::CopysignF64,
            Self::FmaF32       => Self::FmaF64,
            Self::FmodF32      => Self::FmodF64,
            Self::RemainderF32 => Self::RemainderF64,
            Self::FdimF32      => Self::FdimF64,
            Self::MinnumF32    => Self::MinnumF64,
            Self::MaxnumF32    => Self::MaxnumF64,
            // ===== Classification F32 → F64 =====
            Self::IsNanF32    => Self::IsNanF64,
            Self::IsInfF32    => Self::IsInfF64,
            Self::IsFiniteF32 => Self::IsFiniteF64,
            // ===== F64 variants are their own sibling =====
            other => other,
        }
    }
}

// ============================================================================
// SIMD Extended Sub-Opcodes
// ============================================================================

/// SIMD Extended sub-opcodes for use with `SimdExtended` (0x2A) prefix.
///
/// Platform-agnostic SIMD operations that lower to:
/// - x86: AVX2/AVX-512 intrinsics
/// - ARM: NEON intrinsics
/// - MLIR: vector dialect
///
/// # Encoding
///
/// ```text
/// [0x2A] [sub_opcode:u8] [operands...]
/// ```
///
/// # Vector Widths
///
/// Operations work on the widest available SIMD register (128/256/512-bit).
/// The type and width are determined by operand types at compile time.
///
/// # Example
///
/// ```text
/// // Vector addition: r0 = r1 + r2
/// SimdExtended Add r0:v4f64, r1:v4f64, r2:v4f64
///
/// // Broadcast scalar to vector
/// SimdExtended Splat r0:v4f64, r1:f64
///
/// // Horizontal sum
/// SimdExtended ReduceAdd r0:f64, r1:v4f64
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum SimdSubOpcode {
    // ========================================================================
    // Vector Creation (0x00-0x0F)
    // ========================================================================
    /// Broadcast scalar to all lanes.
    ///
    /// Format: `dst:reg, src:reg`
    Splat = 0x00,
    /// Extract single lane.
    ///
    /// Format: `dst:reg, src:reg, lane:u8`
    Extract = 0x01,
    /// Insert into single lane.
    ///
    /// Format: `dst:reg, src:reg, lane:u8, val:reg`
    Insert = 0x02,
    /// Create vector from scalars.
    ///
    /// Format: `dst:reg, elements:reg_range`
    FromScalars = 0x03,

    // ========================================================================
    // Arithmetic (0x10-0x2F)
    // ========================================================================
    /// Vector addition.
    Add = 0x10,
    /// Vector subtraction.
    Sub = 0x11,
    /// Vector multiplication.
    Mul = 0x12,
    /// Vector division.
    Div = 0x13,
    /// Vector negation.
    Neg = 0x14,
    /// Vector absolute value.
    Abs = 0x15,
    /// Vector square root.
    Sqrt = 0x16,
    /// Fused multiply-add: a*b + c.
    Fma = 0x17,
    /// Element-wise minimum.
    Min = 0x18,
    /// Element-wise maximum.
    Max = 0x19,
    /// Vector remainder (fmod).
    Rem = 0x1A,
    /// Reciprocal (1/x).
    Recip = 0x1B,
    /// Reciprocal square root (1/sqrt(x)).
    Rsqrt = 0x1C,

    // ========================================================================
    // Reductions (0x30-0x3F)
    // ========================================================================
    /// Horizontal sum.
    ReduceAdd = 0x30,
    /// Horizontal product.
    ReduceMul = 0x31,
    /// Horizontal minimum.
    ReduceMin = 0x32,
    /// Horizontal maximum.
    ReduceMax = 0x33,
    /// Horizontal AND.
    ReduceAnd = 0x34,
    /// Horizontal OR.
    ReduceOr = 0x35,
    /// Horizontal XOR.
    ReduceXor = 0x36,

    // ========================================================================
    // Comparisons (0x40-0x4F)
    // ========================================================================
    /// Element-wise equality.
    CmpEq = 0x40,
    /// Element-wise not-equal.
    CmpNe = 0x41,
    /// Element-wise less-than.
    CmpLt = 0x42,
    /// Element-wise less-or-equal.
    CmpLe = 0x43,
    /// Element-wise greater-than.
    CmpGt = 0x44,
    /// Element-wise greater-or-equal.
    CmpGe = 0x45,
    /// Blend based on mask.
    Select = 0x46,

    // ========================================================================
    // Memory (0x50-0x5F)
    // ========================================================================
    /// Load aligned vector.
    LoadAligned = 0x50,
    /// Load unaligned vector.
    LoadUnaligned = 0x51,
    /// Store aligned vector.
    StoreAligned = 0x52,
    /// Store unaligned vector.
    StoreUnaligned = 0x53,
    /// Masked load.
    MaskedLoad = 0x54,
    /// Masked store.
    MaskedStore = 0x55,
    /// Gather (indexed load).
    Gather = 0x56,
    /// Scatter (indexed store).
    Scatter = 0x57,

    // ========================================================================
    // Shuffle/Permute (0x60-0x6F)
    // ========================================================================
    /// Shuffle elements within vector.
    Shuffle = 0x60,
    /// Permute elements across vectors.
    Permute = 0x61,
    /// Reverse element order.
    Reverse = 0x62,
    /// Rotate elements.
    Rotate = 0x63,
    /// Interleave two vectors (low).
    InterleaveLow = 0x64,
    /// Interleave two vectors (high).
    InterleaveHigh = 0x65,
    /// Concatenate vectors.
    Concat = 0x66,

    // ========================================================================
    // Bitwise (0x70-0x7F)
    // ========================================================================
    /// Bitwise AND.
    BitwiseAnd = 0x70,
    /// Bitwise OR.
    BitwiseOr = 0x71,
    /// Bitwise XOR.
    BitwiseXor = 0x72,
    /// Bitwise NOT.
    BitwiseNot = 0x73,
    /// Shift left (each element).
    ShiftLeft = 0x74,
    /// Shift right (each element).
    ShiftRight = 0x75,
    /// Arithmetic shift right.
    ShiftRightArith = 0x76,
    /// And-not: a & ~b.
    AndNot = 0x77,

    // ========================================================================
    // Mask Operations (0x80-0x8F)
    // ========================================================================
    /// All lanes true.
    MaskAll = 0x80,
    /// No lanes true.
    MaskNone = 0x81,
    /// Any lane true.
    MaskAny = 0x82,
    /// Count true lanes.
    MaskCount = 0x83,
    /// First true lane index.
    MaskFirstTrue = 0x84,
    /// Compress (pack true lanes).
    Compress = 0x85,
    /// Expand (unpack with mask).
    Expand = 0x86,

    // ========================================================================
    // Type Conversion (0x90-0x9F)
    // ========================================================================
    /// Convert to different element type.
    Cast = 0x90,
    /// Convert f32 to f64 (widening).
    ConvertF32ToF64 = 0x91,
    /// Convert f64 to f32 (narrowing).
    ConvertF64ToF32 = 0x92,
    /// Convert int to float.
    ConvertIntToFloat = 0x93,
    /// Convert float to int.
    ConvertFloatToInt = 0x94,
    /// Reinterpret bits as different type.
    Bitcast = 0x95,
}

// =========================================================================
// SimdSubOpcode metadata — single source of truth for the 67 variants.
//
// The legacy implementation maintained five parallel match-arm
// methods (`mnemonic`, `category`, `operand_count`,
// `llvm_intrinsic`, `mlir_op`).  `category()` was driven by
// `match self.to_byte()` over irregular byte ranges (most 16-byte
// windows but with a 32-byte 0x10-0x2F window for Arithmetic), so
// renumbering a variant could silently move it between bands —
// the irregular Arithmetic band is particularly drift-prone.
//
// Same drift-collapse pattern as CbgrSubOpcode.meta() (8e6c4cb93),
// MlSubOpcode (ae5bc5896), ArithSubOpcode (06d64018d),
// TensorSubOpcode (79369267d), GpuSubOpcode (dd84a929b),
// SystemSubOpcode (60b4cc3b9), MathSubOpcode (4b2792881),
// KernelRule (ec9cfc411).
// =========================================================================

/// Functional band a `SimdSubOpcode` belongs to.  Bands are
/// stamped per-variant in `meta()` rather than inferred from
/// byte-range arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SimdCategory {
    /// `Splat` / `Extract` / `Insert` / `FromScalars`.
    VectorCreation,
    /// Element-wise arithmetic ops (Add / Sub / Mul / Div /
    /// Neg / Abs / Sqrt / Fma / Min / Max / Rem / Recip /
    /// Rsqrt) — occupies a 32-byte 0x10-0x2F band.
    Arithmetic,
    /// Horizontal reductions (`ReduceAdd` / `ReduceMul` /
    /// `ReduceMin` / `ReduceMax` / `ReduceAnd` / `ReduceOr` /
    /// `ReduceXor`).
    Reduction,
    /// Element-wise comparisons + `Select` blend.
    Comparison,
    /// Vector load/store (aligned / unaligned / masked / gather /
    /// scatter).
    Memory,
    /// `Shuffle` / `Permute` / `Reverse` / `Rotate` /
    /// `Interleave*` / `Concat`.
    ShufflePermute,
    /// Bitwise: AND / OR / XOR / NOT / shifts / AndNot.
    Bitwise,
    /// Mask helpers: predicate aggregation + compress/expand.
    Mask,
    /// Element-type / bit-pattern conversions.
    TypeConversion,
}

impl SimdCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::VectorCreation  => "Vector Creation",
            Self::Arithmetic      => "Arithmetic",
            Self::Reduction       => "Reduction",
            Self::Comparison      => "Comparison",
            Self::Memory          => "Memory",
            Self::ShufflePermute  => "Shuffle/Permute",
            Self::Bitwise         => "Bitwise",
            Self::Mask            => "Mask",
            Self::TypeConversion  => "Type Conversion",
        }
    }
}

/// Co-located metadata for one `SimdSubOpcode` variant.
#[derive(Debug, Clone, Copy)]
pub struct SimdOpMeta {
    /// All-caps mnemonic.  Bare names (no `SIMD_*` prefix) by
    /// design — these are platform-agnostic operations whose
    /// names map directly to LLVM / MLIR / target-ISA
    /// (AVX/NEON) terminology.
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: SimdCategory,
    /// Number of source operands consumed (0 = nullary,
    /// 1 = unary, 2 = binary, 3 = ternary).
    pub operand_count: u8,
    /// Stem of the LLVM intrinsic name when this op lowers to a
    /// `@llvm.*` intrinsic; `None` when codegen produces an
    /// instruction directly (e.g. `fadd <N x float>`).
    pub llvm_intrinsic: Option<&'static str>,
    /// MLIR dialect op when this op lowers via the MLIR pipeline;
    /// `None` when there's no canonical MLIR-side mirror.
    pub mlir_op: Option<&'static str>,
}

impl SimdSubOpcode {
    /// Creates a SIMD sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Vector Creation
            0x00 => Some(Self::Splat),
            0x01 => Some(Self::Extract),
            0x02 => Some(Self::Insert),
            0x03 => Some(Self::FromScalars),
            // Arithmetic
            0x10 => Some(Self::Add),
            0x11 => Some(Self::Sub),
            0x12 => Some(Self::Mul),
            0x13 => Some(Self::Div),
            0x14 => Some(Self::Neg),
            0x15 => Some(Self::Abs),
            0x16 => Some(Self::Sqrt),
            0x17 => Some(Self::Fma),
            0x18 => Some(Self::Min),
            0x19 => Some(Self::Max),
            0x1A => Some(Self::Rem),
            0x1B => Some(Self::Recip),
            0x1C => Some(Self::Rsqrt),
            // Reductions
            0x30 => Some(Self::ReduceAdd),
            0x31 => Some(Self::ReduceMul),
            0x32 => Some(Self::ReduceMin),
            0x33 => Some(Self::ReduceMax),
            0x34 => Some(Self::ReduceAnd),
            0x35 => Some(Self::ReduceOr),
            0x36 => Some(Self::ReduceXor),
            // Comparisons
            0x40 => Some(Self::CmpEq),
            0x41 => Some(Self::CmpNe),
            0x42 => Some(Self::CmpLt),
            0x43 => Some(Self::CmpLe),
            0x44 => Some(Self::CmpGt),
            0x45 => Some(Self::CmpGe),
            0x46 => Some(Self::Select),
            // Memory
            0x50 => Some(Self::LoadAligned),
            0x51 => Some(Self::LoadUnaligned),
            0x52 => Some(Self::StoreAligned),
            0x53 => Some(Self::StoreUnaligned),
            0x54 => Some(Self::MaskedLoad),
            0x55 => Some(Self::MaskedStore),
            0x56 => Some(Self::Gather),
            0x57 => Some(Self::Scatter),
            // Shuffle/Permute
            0x60 => Some(Self::Shuffle),
            0x61 => Some(Self::Permute),
            0x62 => Some(Self::Reverse),
            0x63 => Some(Self::Rotate),
            0x64 => Some(Self::InterleaveLow),
            0x65 => Some(Self::InterleaveHigh),
            0x66 => Some(Self::Concat),
            // Bitwise
            0x70 => Some(Self::BitwiseAnd),
            0x71 => Some(Self::BitwiseOr),
            0x72 => Some(Self::BitwiseXor),
            0x73 => Some(Self::BitwiseNot),
            0x74 => Some(Self::ShiftLeft),
            0x75 => Some(Self::ShiftRight),
            0x76 => Some(Self::ShiftRightArith),
            0x77 => Some(Self::AndNot),
            // Mask Operations
            0x80 => Some(Self::MaskAll),
            0x81 => Some(Self::MaskNone),
            0x82 => Some(Self::MaskAny),
            0x83 => Some(Self::MaskCount),
            0x84 => Some(Self::MaskFirstTrue),
            0x85 => Some(Self::Compress),
            0x86 => Some(Self::Expand),
            // Type Conversion
            0x90 => Some(Self::Cast),
            0x91 => Some(Self::ConvertF32ToF64),
            0x92 => Some(Self::ConvertF64ToF32),
            0x93 => Some(Self::ConvertIntToFloat),
            0x94 => Some(Self::ConvertFloatToInt),
            0x95 => Some(Self::Bitcast),
            _ => None,
        }
    }

    /// Returns the byte value of this SIMD sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `operand_count` / `llvm_intrinsic` / `mlir_op`.  Sibling
    /// accessors are `#[inline]` projections through this method.
    pub const fn meta(self) -> SimdOpMeta {
        use SimdCategory::{
            Arithmetic, Bitwise, Comparison, Mask, Memory, Reduction, ShufflePermute,
            TypeConversion, VectorCreation,
        };

        // Field order: mnemonic, category, operand_count,
        // llvm_intrinsic, mlir_op.
        macro_rules! m {
            ($mn:expr, $cat:ident, oc=$oc:expr, llvm=$llvm:expr, mlir=$mlir:expr $(,)?) => {
                SimdOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    operand_count: $oc,
                    llvm_intrinsic: $llvm,
                    mlir_op: $mlir,
                }
            };
        }

        match self {
            // ===== Vector Creation (0x00-0x0F) =====
            Self::Splat            => m!("SPLAT",            VectorCreation,  oc=1, llvm=None, mlir=Some("vector.splat")),
            Self::Extract          => m!("EXTRACT",          VectorCreation,  oc=2, llvm=None, mlir=Some("vector.extract")),
            Self::Insert           => m!("INSERT",           VectorCreation,  oc=3, llvm=None, mlir=Some("vector.insert")),
            // FromScalars takes a reg_range — counted as 1
            // logical operand (the range itself).
            Self::FromScalars      => m!("FROM_SCALARS",     VectorCreation,  oc=1, llvm=None, mlir=None),

            // ===== Arithmetic (0x10-0x2F — 32-byte band) =====
            Self::Add              => m!("ADD",              Arithmetic,      oc=2, llvm=None,                  mlir=Some("arith.addf")),
            Self::Sub              => m!("SUB",              Arithmetic,      oc=2, llvm=None,                  mlir=Some("arith.subf")),
            Self::Mul              => m!("MUL",              Arithmetic,      oc=2, llvm=None,                  mlir=Some("arith.mulf")),
            Self::Div              => m!("DIV",              Arithmetic,      oc=2, llvm=None,                  mlir=Some("arith.divf")),
            Self::Neg              => m!("NEG",              Arithmetic,      oc=1, llvm=None,                  mlir=Some("arith.negf")),
            Self::Abs              => m!("ABS",              Arithmetic,      oc=1, llvm=Some("llvm.fabs"),     mlir=None),
            Self::Sqrt             => m!("SQRT",             Arithmetic,      oc=1, llvm=Some("llvm.sqrt"),     mlir=None),
            Self::Fma              => m!("FMA",              Arithmetic,      oc=3, llvm=Some("llvm.fma"),      mlir=Some("math.fma")),
            Self::Min              => m!("MIN",              Arithmetic,      oc=2, llvm=Some("llvm.minnum"),   mlir=Some("arith.minimumf")),
            Self::Max              => m!("MAX",              Arithmetic,      oc=2, llvm=Some("llvm.maxnum"),   mlir=Some("arith.maximumf")),
            Self::Rem              => m!("REM",              Arithmetic,      oc=2, llvm=None,                  mlir=None),
            Self::Recip            => m!("RECIP",            Arithmetic,      oc=1, llvm=None,                  mlir=None),
            Self::Rsqrt            => m!("RSQRT",            Arithmetic,      oc=1, llvm=None,                  mlir=None),

            // ===== Reduction (0x30-0x3F) =====
            Self::ReduceAdd        => m!("REDUCE_ADD",       Reduction,       oc=1, llvm=Some("llvm.vector.reduce.fadd"), mlir=Some("vector.reduction")),
            Self::ReduceMul        => m!("REDUCE_MUL",       Reduction,       oc=1, llvm=Some("llvm.vector.reduce.fmul"), mlir=Some("vector.reduction")),
            Self::ReduceMin        => m!("REDUCE_MIN",       Reduction,       oc=1, llvm=Some("llvm.vector.reduce.fmin"), mlir=Some("vector.reduction")),
            Self::ReduceMax        => m!("REDUCE_MAX",       Reduction,       oc=1, llvm=Some("llvm.vector.reduce.fmax"), mlir=Some("vector.reduction")),
            Self::ReduceAnd        => m!("REDUCE_AND",       Reduction,       oc=1, llvm=Some("llvm.vector.reduce.and"),  mlir=None),
            Self::ReduceOr         => m!("REDUCE_OR",        Reduction,       oc=1, llvm=Some("llvm.vector.reduce.or"),   mlir=None),
            Self::ReduceXor        => m!("REDUCE_XOR",       Reduction,       oc=1, llvm=Some("llvm.vector.reduce.xor"),  mlir=None),

            // ===== Comparison (0x40-0x4F) =====
            Self::CmpEq            => m!("CMP_EQ",           Comparison,      oc=2, llvm=None, mlir=Some("arith.cmpf")),
            Self::CmpNe            => m!("CMP_NE",           Comparison,      oc=2, llvm=None, mlir=Some("arith.cmpf")),
            Self::CmpLt            => m!("CMP_LT",           Comparison,      oc=2, llvm=None, mlir=Some("arith.cmpf")),
            Self::CmpLe            => m!("CMP_LE",           Comparison,      oc=2, llvm=None, mlir=Some("arith.cmpf")),
            Self::CmpGt            => m!("CMP_GT",           Comparison,      oc=2, llvm=None, mlir=Some("arith.cmpf")),
            Self::CmpGe            => m!("CMP_GE",           Comparison,      oc=2, llvm=None, mlir=Some("arith.cmpf")),
            Self::Select           => m!("SELECT",           Comparison,      oc=3, llvm=None, mlir=Some("arith.select")),

            // ===== Memory (0x50-0x5F) =====
            Self::LoadAligned      => m!("LOAD_ALIGNED",     Memory,          oc=1, llvm=None,                            mlir=Some("vector.load")),
            Self::LoadUnaligned    => m!("LOAD_UNALIGNED",   Memory,          oc=1, llvm=None,                            mlir=Some("vector.load")),
            Self::StoreAligned     => m!("STORE_ALIGNED",    Memory,          oc=2, llvm=None,                            mlir=Some("vector.store")),
            Self::StoreUnaligned   => m!("STORE_UNALIGNED",  Memory,          oc=2, llvm=None,                            mlir=Some("vector.store")),
            Self::MaskedLoad       => m!("MASKED_LOAD",      Memory,          oc=3, llvm=Some("llvm.masked.load"),        mlir=None),
            Self::MaskedStore      => m!("MASKED_STORE",     Memory,          oc=3, llvm=Some("llvm.masked.store"),       mlir=None),
            Self::Gather           => m!("GATHER",           Memory,          oc=3, llvm=Some("llvm.masked.gather"),      mlir=Some("vector.gather")),
            Self::Scatter          => m!("SCATTER",          Memory,          oc=3, llvm=Some("llvm.masked.scatter"),     mlir=Some("vector.scatter")),

            // ===== Shuffle/Permute (0x60-0x6F) =====
            Self::Shuffle          => m!("SHUFFLE",          ShufflePermute,  oc=2, llvm=None, mlir=Some("vector.shuffle")),
            Self::Permute          => m!("PERMUTE",          ShufflePermute,  oc=2, llvm=None, mlir=None),
            Self::Reverse          => m!("REVERSE",          ShufflePermute,  oc=1, llvm=None, mlir=None),
            Self::Rotate           => m!("ROTATE",           ShufflePermute,  oc=2, llvm=None, mlir=None),
            Self::InterleaveLow    => m!("INTERLEAVE_LOW",   ShufflePermute,  oc=2, llvm=None, mlir=None),
            Self::InterleaveHigh   => m!("INTERLEAVE_HIGH",  ShufflePermute,  oc=2, llvm=None, mlir=None),
            Self::Concat           => m!("CONCAT",           ShufflePermute,  oc=2, llvm=None, mlir=None),

            // ===== Bitwise (0x70-0x7F) =====
            Self::BitwiseAnd       => m!("AND",              Bitwise,         oc=2, llvm=None, mlir=Some("arith.andi")),
            Self::BitwiseOr        => m!("OR",               Bitwise,         oc=2, llvm=None, mlir=Some("arith.ori")),
            Self::BitwiseXor       => m!("XOR",              Bitwise,         oc=2, llvm=None, mlir=Some("arith.xori")),
            Self::BitwiseNot       => m!("NOT",              Bitwise,         oc=1, llvm=None, mlir=None),
            Self::ShiftLeft        => m!("SHL",              Bitwise,         oc=2, llvm=None, mlir=Some("arith.shli")),
            Self::ShiftRight       => m!("SHR",              Bitwise,         oc=2, llvm=None, mlir=Some("arith.shrui")),
            Self::ShiftRightArith  => m!("SAR",              Bitwise,         oc=2, llvm=None, mlir=Some("arith.shrsi")),
            Self::AndNot           => m!("ANDNOT",           Bitwise,         oc=2, llvm=None, mlir=None),

            // ===== Mask (0x80-0x8F) =====
            // MaskAll/MaskNone are nullary constants (no source
            // mask operand consumed).
            Self::MaskAll          => m!("MASK_ALL",         Mask,            oc=0, llvm=None,                                mlir=None),
            Self::MaskNone         => m!("MASK_NONE",        Mask,            oc=0, llvm=None,                                mlir=None),
            Self::MaskAny          => m!("MASK_ANY",         Mask,            oc=1, llvm=None,                                mlir=None),
            Self::MaskCount        => m!("MASK_COUNT",       Mask,            oc=1, llvm=None,                                mlir=None),
            Self::MaskFirstTrue    => m!("MASK_FIRST_TRUE",  Mask,            oc=1, llvm=None,                                mlir=None),
            Self::Compress         => m!("COMPRESS",         Mask,            oc=2, llvm=Some("llvm.masked.compressstore"),   mlir=Some("vector.compressstore")),
            Self::Expand           => m!("EXPAND",           Mask,            oc=2, llvm=Some("llvm.masked.expandload"),      mlir=Some("vector.expandload")),

            // ===== Type Conversion (0x90-0x9F) =====
            Self::Cast             => m!("CAST",             TypeConversion,  oc=1, llvm=None, mlir=Some("arith.extf")),
            Self::ConvertF32ToF64  => m!("CVTF32_F64",       TypeConversion,  oc=1, llvm=None, mlir=None),
            Self::ConvertF64ToF32  => m!("CVTF64_F32",       TypeConversion,  oc=1, llvm=None, mlir=None),
            Self::ConvertIntToFloat=> m!("CVTI_F",           TypeConversion,  oc=1, llvm=None, mlir=None),
            Self::ConvertFloatToInt=> m!("CVTF_I",           TypeConversion,  oc=1, llvm=None, mlir=None),
            Self::Bitcast          => m!("BITCAST",          TypeConversion,  oc=1, llvm=None, mlir=Some("arith.bitcast")),
        }
    }

    /// Returns the mnemonic string for this SIMD sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category name for this sub-opcode.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns the number of source operands for this operation.
    #[inline]
    pub fn operand_count(self) -> usize {
        self.meta().operand_count as usize
    }

    /// Returns the LLVM intrinsic name for this operation, if available.
    #[inline]
    pub fn llvm_intrinsic(self) -> Option<&'static str> {
        self.meta().llvm_intrinsic
    }

    /// Returns the MLIR operation name for this operation (if available).
    #[inline]
    pub fn mlir_op(self) -> Option<&'static str> {
        self.meta().mlir_op
    }
}

// ============================================================================
// CBGR Extended Sub-Opcodes
// ============================================================================

/// CBGR extended sub-opcodes for use with `CbgrExtended` (0x8F) prefix.
///
/// This provides extended CBGR (Capability-Based Generational References)
/// operations for:
/// - Slice and interior references (fat pointers)
/// - Capability management (attenuate, transfer)
/// - Generation and epoch operations
/// - Advanced reference patterns
///
/// # Encoding
///
/// ```text
/// [0x8F] [sub_opcode:u8] [operands...]
/// ```
///
/// # Reference Types (as per CBGR spec)
///
/// - ThinRef<T> (16 bytes): ptr:8 + generation:4 + epoch_caps:4
/// - FatRef<T> (32 bytes): ptr:8 + generation:4 + epoch_caps:4 + metadata:8 + offset:4 + reserved:4
///
/// # Example
///
/// ```text
/// // Create slice reference from array
/// CbgrExtended RefSlice dst:r0, src:r1, start:r2, len:r3
///
/// // Create interior reference to struct field
/// CbgrExtended RefInterior dst:r4, base:r5, field_offset:16
///
/// // Attenuate capabilities (remove WRITE)
/// CbgrExtended CapAttenuate dst:r6, src:r7, mask:0x1E
///
/// // Transfer ownership
/// CbgrExtended CapTransfer dst:r8, src:r9
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum CbgrSubOpcode {
    // ========================================================================
    // Slice and Interior References (0x00-0x0F)
    // ========================================================================
    /// Create slice reference from array/buffer.
    ///
    /// Creates a FatRef with length metadata from a contiguous buffer.
    /// Format: `dst:reg, src:reg, start:reg, len:reg [, stride [, shared]]`.
    /// The optional layout is encoded by `SliceProjectionLayout`.
    RefSlice = 0x00,

    /// Create interior reference to struct field.
    ///
    /// Creates a reference to a field within a struct, maintaining
    /// the generation and capabilities of the parent reference.
    /// Format: `dst:reg, base:reg, field_offset:u32`
    RefInterior = 0x01,

    /// Create interior reference to array element.
    ///
    /// Creates a reference to an element within an array/slice.
    /// Format: `dst:reg, base:reg, index:reg`
    RefArrayElement = 0x02,

    /// Create reference to trait object (fat pointer with vtable).
    ///
    /// Format: `dst:reg, src:reg, vtable_id:u32`
    RefTrait = 0x03,

    /// Unslice: get underlying pointer from slice reference.
    ///
    /// Extracts the raw pointer from a FatRef, checking bounds.
    /// Format: `dst:reg, slice_ref:reg`
    Unslice = 0x04,

    /// Get slice length from FatRef.
    ///
    /// Format: `dst:reg, slice_ref:reg`
    SliceLen = 0x05,

    /// Get element at index from slice (bounds-checked).
    ///
    /// Returns element value at the given index.
    /// Panics if index is out of bounds.
    /// Format: `dst:reg, slice_ref:reg, index:reg`
    SliceGet = 0x06,

    /// Get element at index from slice (unchecked).
    ///
    /// Returns element value at the given index.
    /// SAFETY: Caller must ensure index is within bounds.
    /// Format: `dst:reg, slice_ref:reg, index:reg`
    SliceGetUnchecked = 0x07,

    /// Create subslice from existing slice.
    ///
    /// Creates a new FatRef pointing to a subrange of the original slice.
    /// Format: `dst:reg, src:reg, start:reg, end:reg`
    SliceSubslice = 0x08,

    /// Split slice at index into two slices.
    ///
    /// Returns two FatRefs: [0..mid) and [mid..len).
    /// Format: `dst1:reg, dst2:reg, src:reg, mid:reg`
    SliceSplitAt = 0x09,

    /// Create a slice reference (FatRef) directly from a raw pointer + length.
    ///
    /// Unlike `RefSlice`, this does not read the source's ObjectHeader to infer
    /// element size — the raw pointer may point into the middle of an allocation
    /// (e.g. past the heap string header), so reading an ObjectHeader at that
    /// offset would be incorrect. The operand carries the declared element
    /// stride, selected from 1, 2, 4 or 8 bytes. The shared raw-parts
    /// constructor restricts the resulting view with a shared projection.
    ///
    /// Format: `dst:reg, ptr:reg, len:reg, stride:u8`
    RefSliceRaw = 0x0A,

    /// Create interior reference to a List<T> element by element-index.
    ///
    /// `RefArrayElement` (0x02) assumes the source is already a pointer to
    /// the first element; that contract fits raw arrays but not the List
    /// heap layout `[header][len][cap][backing_ptr]` → `[header][V0, V1, …]`.
    /// `RefListElement` walks the indirection: it reads `backing_ptr` from
    /// the List object, adds `OBJECT_HEADER_SIZE + index * size_of::<Value>()`,
    /// and stores the resulting element pointer as a `Value::from_ptr(…)`.
    /// A later `DerefMut` on that ptr writes directly into arr[index].
    ///
    /// This is the lowering target for `&mut arr[i]` / `&arr[i]` when the
    /// receiver is a List — without it, the generic RefMut path would
    /// produce a reference to a register holding a *copy* of the element,
    /// so `*r = v` would write to the copy instead of the underlying List.
    ///
    /// Format: `dst:reg, list:reg, index:reg [, shared]`. The shared
    /// operand restricts the incoming rights before the view is issued.
    RefListElement = 0x0B,

    /// Create interior reference to a record field by field-index, with
    /// heap-anchored pointer semantics.
    ///
    /// Unlike `RefInterior` (which takes a pre-computed byte offset and
    /// only handles bare raw-pointer bases), `RefField` accepts any
    /// pointer-bearing receiver — raw `Value::from_ptr`, CBGR register
    /// reference, `ThinRef`, `FatRef` — and routes through the same
    /// auto-deref chain as `GetF` (CBGR allocation header, Heap<T>
    /// wrapper, mutable interior ptr, Shared<T> refcount slot, variant
    /// wrapper).  The resulting `Value::from_ptr(field_ptr)` is
    /// inserted into `cbgr_mutable_ptrs` so the generic `Deref` /
    /// `DerefMut` handlers read and write through it.
    ///
    /// Closes the `&self.field` return-ref defect (task #121): the
    /// generic `Ref` path encoded the method-frame's stack-slot
    /// abs_index, which `pop_frame`'s generation bump invalidated even
    /// when the heap object was alive in the caller.  This opcode
    /// produces a heap-anchored pointer that survives frame teardown.
    ///
    /// Format: `dst:reg, base:reg, field_idx:varint`
    RefField = 0x0C,
    /// Interior reference from a RAW ADDRESS already computed as an
    /// integer (`&*self.ptr.offset(i)` — pointer arithmetic yields the
    /// element address in an int register). Registers the address as a
    /// heap-interior pointer (Task#7 `cbgr_mutable_ptrs` discipline) and
    /// produces `Value::from_ptr(addr)`, so every downstream consumer
    /// (generic Deref, method dispatch, GetVariantData) reads the
    /// pointee Value instead of printing/propagating the address int
    /// (#48: `f"{[7]:?}"` rendered `[45710041792]`).
    /// Format: `dst:reg, addr:reg`.
    RefRawAddr = 0x0D,
    /// #42: interior reference to a record field resolved BY NAME at
    /// runtime (TypeDescriptor position) — the `&obj.field` twin of
    /// GetFieldNamed/SetFieldNamed for receivers whose static type the
    /// codegen could not name (a positional RefField on a GUESSED index
    /// is an interior pointer into the WRONG field: memory-unsafe).
    /// Format: dst:reg, base:reg, name:varint(StringId).
    RefFieldNamed = 0x0E,

    // ========================================================================
    // Capability Operations (0x10-0x1F)
    // ========================================================================
    /// Attenuate capabilities (remove permissions).
    ///
    /// Creates a new reference with reduced capabilities.
    /// Capabilities can only be removed, never added.
    /// Format: `dst:reg, src:reg, cap_mask:u16`
    CapAttenuate = 0x10,

    /// Transfer ownership (move semantics).
    ///
    /// Transfers ownership and invalidates the source reference.
    /// Format: `dst:reg, src:reg`
    CapTransfer = 0x11,

    /// Check if reference has specific capability.
    ///
    /// Format: `dst:reg, src:reg, cap:u8`
    /// Capabilities: READ=0x01, WRITE=0x02, ADD=0x04, REMOVE=0x08,
    ///  EXCLUSIVE=0x10, DELEGATE=0x20, ALIAS=0x40, DROP=0x80
    CapCheck = 0x12,

    /// Get current capability mask from reference.
    ///
    /// Format: `dst:reg, src:reg`
    CapGet = 0x13,

    /// Create shared reference (add ALIAS capability).
    ///
    /// Format: `dst:reg, src:reg`
    MakeShared = 0x14,

    /// Create exclusive reference (ensure EXCLUSIVE).
    ///
    /// Fails if reference is currently aliased.
    /// Format: `dst:reg, src:reg`
    MakeExclusive = 0x15,

    // ========================================================================
    // Generation and Epoch Operations (0x20-0x2F)
    // ========================================================================
    /// Get generation counter from reference.
    ///
    /// Format: `dst:reg, src:reg`
    GetGeneration = 0x20,

    /// Get epoch from reference.
    ///
    /// Format: `dst:reg, src:reg`
    GetEpoch = 0x21,

    /// Validate reference against current epoch.
    ///
    /// Returns true if reference is valid in current epoch.
    /// Format: `dst:reg, src:reg`
    ValidateEpoch = 0x22,

    /// Advance thread-local epoch.
    ///
    /// Invalidates all references from previous epochs.
    /// Format: `(no operands)`
    AdvanceEpoch = 0x23,

    /// Get current thread-local epoch.
    ///
    /// Format: `dst:reg`
    CurrentEpoch = 0x24,

    /// Pin reference to current epoch.
    ///
    /// Prevents automatic invalidation during epoch advance.
    /// Format: `dst:reg, src:reg`
    PinToEpoch = 0x25,

    /// Begin a new epoch: advance the global epoch counter and return
    /// the NEW value — the read-modify-write twin of `AdvanceEpoch`
    /// (which returns nothing) + `CurrentEpoch` (which reads only),
    /// atomic as one step.  Carrier of `cbgr_epoch_begin()` (T0846).
    /// Format: `dst:reg`
    EpochBegin = 0x26,

    // ========================================================================
    // Reference Conversion (0x30-0x3F)
    // ========================================================================
    /// Convert thin reference to fat reference (with metadata).
    ///
    /// Format: `dst:reg, src:reg, metadata:reg`
    ThinToFat = 0x30,

    /// Convert fat reference to thin reference (discard metadata).
    ///
    /// Format: `dst:reg, src:reg`
    FatToThin = 0x31,

    /// Create raw pointer from reference (unchecked).
    ///
    /// Bypasses CBGR validation. Use with caution.
    /// Format: `dst:reg, src:reg`
    ToRawPtr = 0x32,

    /// Create reference from raw pointer (unsafe).
    ///
    /// Requires explicit generation and capabilities.
    /// Format: `dst:reg, ptr:reg, generation:reg, caps:reg`
    FromRawPtr = 0x33,

    /// Reborrow reference with same capabilities.
    ///
    /// Creates a new reference that tracks the original.
    /// Format: `dst:reg, src:reg`
    Reborrow = 0x34,

    // ========================================================================
    // Debugging and Introspection (0x40-0x4F)
    // ========================================================================
    /// Dump reference metadata for debugging.
    ///
    /// Format: `src:reg`
    DebugRef = 0x40,

    /// Get reference tier (0=managed, 1=checked, 2=unsafe).
    ///
    /// Format: `dst:reg, src:reg`
    GetTier = 0x41,

    /// Check if reference is valid (not dangling).
    ///
    /// Format: `dst:reg, src:reg`
    IsValid = 0x42,

    /// Get reference count (for shared references).
    ///
    /// Format: `dst:reg, src:reg`
    RefCount = 0x43,

    /// Validate a FAT reference (32-byte: thin + metadata + offset),
    /// including the slice-bounds metadata.  Byte value 0x44 matches
    /// the pre-existing AOT lowering arm — the interpreter and enum
    /// joined it under T0846 (the byte was Tier-1-only before).
    /// Carrier of `cbgr_check_fat(fat_ref_ptr) -> Int`.
    /// Format: `dst:reg, src:reg`
    CheckFat = 0x44,

    /// Validate WRITE capability: reference is valid AND its
    /// capability set permits mutation.  Read-only references pass
    /// `IsValid` but fail this.  Byte matches the pre-existing AOT
    /// arm (T0846).  Carrier of `cbgr_check_write(thin_ref_ptr) -> Int`.
    /// Format: `dst:reg, src:reg`
    CheckWrite = 0x45,

    // ========================================================================
    // CBGR Management (0x50-0x5F)
    // ========================================================================
    /// Create new generation counter.
    ///
    /// Allocates a new generation for tracking reference validity.
    /// Format: `dst:reg`
    NewGeneration = 0x50,

    /// Invalidate a reference.
    ///
    /// Marks the reference as invalid, preventing future access.
    /// Format: `src:reg`
    Invalidate = 0x51,

    /// Read a preserved reference's packed32 snapshot as an unsigned integer.
    ///
    /// Epoch occupies the high 16 bits, capabilities the low 16 bits.
    /// A carrier without a saved snapshot is refused; neither a current
    /// allocation header nor a raw address can supply a reference snapshot.
    /// Format: `dst:reg, src:reg`
    GetEpochCaps = 0x52,

    /// Begin CBGR bypass mode.
    ///
    /// Temporarily disables CBGR validation for performance.
    /// Use with extreme caution.
    /// Format: `(no operands)`
    BypassBegin = 0x53,

    /// End CBGR bypass mode.
    ///
    /// Re-enables CBGR validation.
    /// Format: `(no operands)`
    BypassEnd = 0x54,

    // 0x55 is retired. Its packed integer is not a reference to a snapshot.

    /// Revoke an allocation: invalidate every outstanding reference
    /// (generation bump) AND deallocate, as one step — the .vr-doc'd
    /// semantics of `cbgr_revoke(user_ptr)` (core/intrinsics/runtime/
    /// cbgr.vr).  Byte value matches the pre-existing AOT arm (T0846).
    /// Format: `ptr:reg` (no dst — void)
    Revoke = 0x56,

    /// Register a pointer as a long-lived root.  No collector
    /// consumes roots on either tier today, so the DEFINED observable
    /// behaviour is: operand is evaluated, no crash, no value — the
    /// registration is an accounting no-op until an epoch-based
    /// reclaimer exists.  Byte matches the pre-existing AOT arm.
    /// Format: `ptr:reg` (no dst — void)
    RegisterRoot = 0x57,

    /// Decrement the refcount at the canonical rc@24 header slot and
    /// return the NEW count; frees the allocation when it reaches 0.
    /// Carrier of `cbgr_ref_release(user_ptr) -> Int` (T0846 — the
    /// rc@24 field is canonical on BOTH tiers: Tier-0 stamps 1 at
    /// allocation, this op is the decrement side).
    /// Format: `dst:reg, ptr:reg`
    RefRelease = 0x58,

    /// Validate `user_ptr` against an expected generation+epoch pair
    /// packed as `generation | (epoch << 32)` (low 32: generation,
    /// mid 16: epoch — the packing documented in cbgr.vr).  Returns
    /// 1 when both match the allocation header, else 0.
    /// Carrier of `cbgr_validate_ref(user_ptr, expected) -> Int`.
    /// Format: `dst:reg, ptr:reg, expected:reg`
    ValidateRef = 0x59,

    /// Snapshot executed reference instructions as (managed, checked, unsafe).
    /// Format: `dst:reg`. Each field is a wrapping U64 counter.
    GetStats = 0x5A,

    // ========================================================================
    // CBGR Allocator (0x60-0x6F) — added 2026-05-02 per sub-opcode
    // refactor plan.  These are the canonical home for the entries
    // currently misplaced at `SystemSubOpcode::CbgrAlloc` (0xA0) /
    // `CbgrAllocZeroed` (0xA1) / `CbgrDealloc` (0xA2) / `CSecureZero`
    // (0xA3).  Phase 4 of the migration plan re-homes the codegen +
    // interpreter dispatch + AOT lowering to these byte values.  The
    // `SystemSubOpcode` entries remain as deprecated aliases for
    // bytecode backward-compat until at least one release cycle
    // post-migration.
    // ========================================================================

    /// Allocate uninitialised CBGR-tracked memory.
    ///
    /// Format: `dst:reg, size:reg, align:reg`
    /// Returns: Pointer to allocated region (with allocation header).
    Alloc = 0x60,

    /// Allocate zero-initialised CBGR-tracked memory.
    ///
    /// Format: `dst:reg, size:reg, align:reg`
    /// Returns: Pointer to allocated region (zeroed).
    AllocZeroed = 0x61,

    /// Deallocate CBGR-tracked memory.
    ///
    /// Format: `ptr:reg, size:reg, align:reg`
    /// Invalidates the allocation generation; subsequent
    /// dereferences via Tier-0 refs will fail validation.
    Dealloc = 0x62,

    /// Securely zero a memory region (compiler can't elide).
    ///
    /// Format: `ptr:reg, size:reg`
    /// Used for cryptographic zeroization (key material, etc.).
    /// Maps to `explicit_bzero` / `SecureZeroMemory` per platform.
    SecureZero = 0x63,
    /// Allocator-internal 4-arg realloc `(ptr, old_size, new_size,
    /// align)` used by `core/mem/allocator.vr` — carried over from
    /// `SystemSubOpcode::CbgrRealloc` (T0852).
    /// Format: `dst:reg, ptr:reg, old_size:reg, new_size:reg, align:reg`
    ReallocInternal = 0x64,
    /// Public bridge: allocate; returns user pointer (0 on failure).
    /// Carried over from `SystemSubOpcode::CbgrAllocateUser`.
    /// Format: `dst:reg, size:reg, align:reg`
    AllocateUser = 0x65,
    /// Public bridge: free a user-pointer allocation (no-op on 0).
    /// Format: `dst:reg, ptr:reg` (dst unused — kept for wire shape)
    DeallocUser = 0x66,
    /// Public bridge: 2-arg realloc preserving min(old, new) bytes.
    /// Format: `dst:reg, ptr:reg, new_size:reg`
    ReallocUser = 0x67,
    /// Non-trapping reference validation → Bool (`cbgr_validate`).
    /// Format: `dst:reg, ref:reg`
    ValidateBool = 0x68,
    /// Allocation-header address of a pointer (`get_header_from_ptr`):
    /// `ptr - ALLOCATION_HEADER_SIZE`.
    /// Format: `dst:reg, ptr:reg`
    GetHeader = 0x69,
    /// Read the canonical gen@8 header slot of a USER pointer
    /// (`cbgr_get_generation`) — distinct from `GetGeneration` (0x20),
    /// which takes a reference VALUE.
    /// Format: `dst:reg, ptr:reg`
    GetGenerationUser = 0x6A,
    // 0x6B-0x6F  RESERVED for allocator-side primitives
    //              (e.g. realloc-in-place, alloc-with-tag,
    //               heap-statistics-snapshot).
}

// =========================================================================
// CbgrSubOpcode metadata — single source of truth for the 57 variants.
//
// The legacy implementation maintained five parallel match-arm
// methods (`mnemonic`, `category`, `creates_reference`,
// `modifies_capabilities`, `is_validation`).  `category()` was
// driven by `match self.to_byte()` over 16-byte windows so
// renumbering a variant could silently move it between bands.
//
// Latent drift defect closed: `creates_reference()` flagged 11
// of the 14 actual reference-creating variants.  Three were
// missed:
//   * `SliceSubslice` — explicitly creates a new `FatRef`
//     pointing to a subrange of the source.
//   * `SliceSplitAt` — explicitly returns two new `FatRef`s.
//   * `FatToThin` — converts a fat reference to a thin
//     reference (parallel structure with `ThinToFat`, which IS
//     tagged).
//
// Same drift-collapse pattern as MlSubOpcode.meta() (ae5bc5896),
// ArithSubOpcode (06d64018d), TensorSubOpcode (79369267d),
// GpuSubOpcode (dd84a929b), SystemSubOpcode (60b4cc3b9),
// MathSubOpcode (4b2792881), KernelRule (ec9cfc411).
// =========================================================================

/// Functional band a `CbgrSubOpcode` belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CbgrCategory {
    /// `RefSlice` / `RefInterior` / `RefArrayElement` /
    /// `SliceGet` / `SliceSubslice` / `SliceSplitAt` etc.
    SliceInteriorReferences,
    /// `CapAttenuate` / `CapTransfer` / `CapCheck` / `CapGet` /
    /// `MakeShared` / `MakeExclusive`.
    CapabilityOperations,
    /// `GetGeneration` / `GetEpoch` / `ValidateEpoch` /
    /// `AdvanceEpoch` / `CurrentEpoch` / `PinToEpoch`.
    GenerationEpoch,
    /// `ThinToFat` / `FatToThin` / `ToRawPtr` / `FromRawPtr` /
    /// `Reborrow`.
    ReferenceConversion,
    /// `DebugRef` / `GetTier` / `IsValid` / `RefCount`.
    DebugIntrospection,
    /// `NewGeneration` / `Invalidate` / `GetEpochCaps` /
    /// `Bypass*` / `GetStats`.
    Management,
    /// `Alloc` / `AllocZeroed` / `Dealloc` / `SecureZero`.
    /// Canonical home for the CBGR allocator entries (the
    /// `SystemSubOpcode::Cbgr*` aliases at 0xA0-0xA3 are
    /// deprecated bytecode-compat shims per the 2026-05-02
    /// sub-opcode refactor plan).
    Allocator,
}

impl CbgrCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SliceInteriorReferences => "Slice/Interior References",
            Self::CapabilityOperations    => "Capability Operations",
            Self::GenerationEpoch         => "Generation/Epoch",
            Self::ReferenceConversion     => "Reference Conversion",
            Self::DebugIntrospection      => "Debug/Introspection",
            Self::Management              => "CBGR Management",
            Self::Allocator               => "CBGR Allocator",
        }
    }
}

/// Co-located metadata for one `CbgrSubOpcode` variant.
#[derive(Debug, Clone, Copy)]
pub struct CbgrOpMeta {
    /// All-caps mnemonic prefixed with `"CBGR_"`.
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: CbgrCategory,
    /// True if the op produces a new reference value (slice
    /// constructor, sub-slice, split-at, conversion between
    /// thin/fat/raw shapes, capability-modified clone).
    pub creates_reference: bool,
    /// True if the op produces a reference whose capability set
    /// differs from the source — `CapAttenuate` / `CapTransfer`
    /// / `MakeShared` / `MakeExclusive`.
    pub modifies_capabilities: bool,
    /// True if the op is a read-only safety predicate
    /// (`CapCheck` / `ValidateEpoch` / `IsValid`).
    pub is_validation: bool,
}

/// ABI shared by the intrinsic registry and the bytecode result type.
pub fn reference_counts_type() -> TypeRef {
    let counter = TypeRef::Concrete(crate::types::TypeId::U64);
    TypeRef::Tuple(vec![counter; 3])
}

impl CbgrSubOpcode {
    /// Creates a CBGR sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // Slice and Interior References
            0x00 => Some(Self::RefSlice),
            0x01 => Some(Self::RefInterior),
            0x02 => Some(Self::RefArrayElement),
            0x03 => Some(Self::RefTrait),
            0x04 => Some(Self::Unslice),
            0x05 => Some(Self::SliceLen),
            0x06 => Some(Self::SliceGet),
            0x07 => Some(Self::SliceGetUnchecked),
            0x08 => Some(Self::SliceSubslice),
            0x09 => Some(Self::SliceSplitAt),
            0x0A => Some(Self::RefSliceRaw),
            0x0B => Some(Self::RefListElement),
            0x0C => Some(Self::RefField),
            0x0D => Some(Self::RefRawAddr),
            0x0E => Some(Self::RefFieldNamed),
            // Capability Operations
            0x10 => Some(Self::CapAttenuate),
            0x11 => Some(Self::CapTransfer),
            0x12 => Some(Self::CapCheck),
            0x13 => Some(Self::CapGet),
            0x14 => Some(Self::MakeShared),
            0x15 => Some(Self::MakeExclusive),
            // Generation and Epoch Operations
            0x20 => Some(Self::GetGeneration),
            0x21 => Some(Self::GetEpoch),
            0x22 => Some(Self::ValidateEpoch),
            0x23 => Some(Self::AdvanceEpoch),
            0x24 => Some(Self::CurrentEpoch),
            0x25 => Some(Self::PinToEpoch),
            0x26 => Some(Self::EpochBegin),
            // Reference Conversion
            0x30 => Some(Self::ThinToFat),
            0x31 => Some(Self::FatToThin),
            0x32 => Some(Self::ToRawPtr),
            0x33 => Some(Self::FromRawPtr),
            0x34 => Some(Self::Reborrow),
            // Debugging and Introspection
            0x40 => Some(Self::DebugRef),
            0x41 => Some(Self::GetTier),
            0x42 => Some(Self::IsValid),
            0x43 => Some(Self::RefCount),
            0x44 => Some(Self::CheckFat),
            0x45 => Some(Self::CheckWrite),
            // CBGR Management
            0x50 => Some(Self::NewGeneration),
            0x51 => Some(Self::Invalidate),
            0x52 => Some(Self::GetEpochCaps),
            0x53 => Some(Self::BypassBegin),
            0x54 => Some(Self::BypassEnd),
            0x56 => Some(Self::Revoke),
            0x57 => Some(Self::RegisterRoot),
            0x58 => Some(Self::RefRelease),
            0x59 => Some(Self::ValidateRef),
            0x5A => Some(Self::GetStats),

            // Allocator (0x60-0x6F) — added 2026-05-02 per refactor plan
            0x60 => Some(Self::Alloc),
            0x61 => Some(Self::AllocZeroed),
            0x62 => Some(Self::Dealloc),
            0x63 => Some(Self::SecureZero),
            0x64 => Some(Self::ReallocInternal),
            0x65 => Some(Self::AllocateUser),
            0x66 => Some(Self::DeallocUser),
            0x67 => Some(Self::ReallocUser),
            0x68 => Some(Self::ValidateBool),
            0x69 => Some(Self::GetHeader),
            0x6A => Some(Self::GetGenerationUser),

            _ => None,
        }
    }

    /// Returns the byte value of this CBGR sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `creates_reference` / `modifies_capabilities` /
    /// `is_validation`.  Sibling accessors are `#[inline]`
    /// projections through this method's return value.
    pub const fn meta(self) -> CbgrOpMeta {
        use CbgrCategory::{
            Allocator, CapabilityOperations, DebugIntrospection, GenerationEpoch, Management,
            ReferenceConversion, SliceInteriorReferences,
        };

        // Field order: mnemonic, category, creates_ref,
        // modifies_caps, is_validation.
        macro_rules! m {
            ($mn:expr, $cat:ident,
             cref=$cref:literal, mcaps=$mcaps:literal, val=$val:literal $(,)?) => {
                CbgrOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    creates_reference: $cref,
                    modifies_capabilities: $mcaps,
                    is_validation: $val,
                }
            };
        }

        match self {
            // ===== Slice/Interior References (0x00-0x0F) =====
            // creates_reference=true on every reference-producing
            // variant.  Closes the legacy SliceSubslice /
            // SliceSplitAt undercount (both explicitly create new
            // FatRefs per their format docs).
            Self::RefSlice           => m!("CBGR_REF_SLICE",         SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefInterior        => m!("CBGR_REF_INTERIOR",      SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefArrayElement    => m!("CBGR_REF_ARRAY_ELEM",    SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefTrait           => m!("CBGR_REF_TRAIT",         SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            // Unslice extracts the raw pointer (yields a non-ref
            // value) — explicitly NOT a reference creator.
            Self::Unslice            => m!("CBGR_UNSLICE",           SliceInteriorReferences, cref=false, mcaps=false, val=false),
            Self::SliceLen           => m!("CBGR_SLICE_LEN",         SliceInteriorReferences, cref=false, mcaps=false, val=false),
            Self::SliceGet           => m!("CBGR_SLICE_GET",         SliceInteriorReferences, cref=false, mcaps=false, val=false),
            Self::SliceGetUnchecked  => m!("CBGR_SLICE_GET_UNCHECKED", SliceInteriorReferences, cref=false, mcaps=false, val=false),
            Self::SliceSubslice      => m!("CBGR_SLICE_SUBSLICE",    SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::SliceSplitAt       => m!("CBGR_SLICE_SPLIT_AT",    SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefSliceRaw        => m!("CBGR_REF_SLICE_RAW",     SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefListElement     => m!("CBGR_REF_LIST_ELEM",     SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefField           => m!("CBGR_REF_FIELD",         SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefRawAddr          => m!("CBGR_REF_RAW_ADDR",      SliceInteriorReferences, cref=true,  mcaps=false, val=false),
            Self::RefFieldNamed       => m!("CBGR_REF_FIELD_NAMED",   SliceInteriorReferences, cref=true,  mcaps=false, val=false),

            // ===== Capability Operations (0x10-0x1F) =====
            Self::CapAttenuate       => m!("CBGR_CAP_ATTENUATE",     CapabilityOperations,    cref=false, mcaps=true,  val=false),
            Self::CapTransfer        => m!("CBGR_CAP_TRANSFER",      CapabilityOperations,    cref=false, mcaps=true,  val=false),
            Self::CapCheck           => m!("CBGR_CAP_CHECK",         CapabilityOperations,    cref=false, mcaps=false, val=true),
            Self::CapGet             => m!("CBGR_CAP_GET",           CapabilityOperations,    cref=false, mcaps=false, val=false),
            Self::MakeShared         => m!("CBGR_MAKE_SHARED",       CapabilityOperations,    cref=true,  mcaps=true,  val=false),
            Self::MakeExclusive      => m!("CBGR_MAKE_EXCLUSIVE",    CapabilityOperations,    cref=true,  mcaps=true,  val=false),

            // ===== Generation/Epoch (0x20-0x2F) =====
            Self::GetGeneration      => m!("CBGR_GET_GEN",           GenerationEpoch,         cref=false, mcaps=false, val=false),
            Self::GetEpoch           => m!("CBGR_GET_EPOCH",         GenerationEpoch,         cref=false, mcaps=false, val=false),
            Self::ValidateEpoch      => m!("CBGR_VALIDATE_EPOCH",    GenerationEpoch,         cref=false, mcaps=false, val=true),
            Self::AdvanceEpoch       => m!("CBGR_ADVANCE_EPOCH",     GenerationEpoch,         cref=false, mcaps=false, val=false),
            Self::CurrentEpoch       => m!("CBGR_CURRENT_EPOCH",     GenerationEpoch,         cref=false, mcaps=false, val=false),
            Self::PinToEpoch         => m!("CBGR_PIN_EPOCH",         GenerationEpoch,         cref=false, mcaps=false, val=false),
            Self::EpochBegin         => m!("CBGR_EPOCH_BEGIN",       GenerationEpoch,         cref=false, mcaps=false, val=false),

            // ===== Reference Conversion (0x30-0x3F) =====
            // FatToThin produces a new thin reference value —
            // closes the legacy creates_reference undercount.
            Self::ThinToFat          => m!("CBGR_THIN_TO_FAT",       ReferenceConversion,     cref=true,  mcaps=false, val=false),
            Self::FatToThin          => m!("CBGR_FAT_TO_THIN",       ReferenceConversion,     cref=true,  mcaps=false, val=false),
            Self::ToRawPtr           => m!("CBGR_TO_RAW",            ReferenceConversion,     cref=false, mcaps=false, val=false),
            Self::FromRawPtr         => m!("CBGR_FROM_RAW",          ReferenceConversion,     cref=true,  mcaps=false, val=false),
            Self::Reborrow           => m!("CBGR_REBORROW",          ReferenceConversion,     cref=true,  mcaps=false, val=false),

            // ===== Debug/Introspection (0x40-0x4F) =====
            Self::DebugRef           => m!("CBGR_DEBUG_REF",         DebugIntrospection,      cref=false, mcaps=false, val=false),
            Self::GetTier            => m!("CBGR_GET_TIER",          DebugIntrospection,      cref=false, mcaps=false, val=false),
            Self::IsValid            => m!("CBGR_IS_VALID",          DebugIntrospection,      cref=false, mcaps=false, val=true),
            Self::RefCount           => m!("CBGR_REF_COUNT",         DebugIntrospection,      cref=false, mcaps=false, val=false),
            Self::CheckFat           => m!("CBGR_CHECK_FAT",         DebugIntrospection,      cref=false, mcaps=false, val=true),
            Self::CheckWrite         => m!("CBGR_CHECK_WRITE",       DebugIntrospection,      cref=false, mcaps=false, val=true),

            // ===== CBGR Management (0x50-0x5F) =====
            Self::NewGeneration      => m!("CBGR_NEW_GEN",           Management,              cref=false, mcaps=false, val=false),
            Self::Invalidate         => m!("CBGR_INVALIDATE",        Management,              cref=false, mcaps=false, val=false),
            Self::GetEpochCaps       => m!("CBGR_GET_EPOCH_CAPS",    Management,              cref=false, mcaps=false, val=false),
            Self::BypassBegin        => m!("CBGR_BYPASS_BEGIN",      Management,              cref=false, mcaps=false, val=false),
            Self::BypassEnd          => m!("CBGR_BYPASS_END",        Management,              cref=false, mcaps=false, val=false),
            Self::GetStats           => m!("CBGR_GET_STATS",         Management,              cref=false, mcaps=false, val=false),
            Self::Revoke             => m!("CBGR_REVOKE",            Management,              cref=false, mcaps=false, val=false),
            Self::RegisterRoot       => m!("CBGR_REGISTER_ROOT",     Management,              cref=false, mcaps=false, val=false),
            Self::RefRelease         => m!("CBGR_REF_RELEASE",       Management,              cref=false, mcaps=false, val=false),
            Self::ValidateRef        => m!("CBGR_VALIDATE_REF",      Management,              cref=false, mcaps=false, val=true),

            // ===== CBGR Allocator (0x60-0x6F) =====
            Self::Alloc              => m!("CBGR_ALLOC",             Allocator,               cref=false, mcaps=false, val=false),
            Self::AllocZeroed        => m!("CBGR_ALLOC_ZEROED",      Allocator,               cref=false, mcaps=false, val=false),
            Self::Dealloc            => m!("CBGR_DEALLOC",           Allocator,               cref=false, mcaps=false, val=false),
            Self::SecureZero         => m!("CBGR_SECURE_ZERO",       Allocator,               cref=false, mcaps=false, val=false),
            Self::ReallocInternal    => m!("CBGR_REALLOC_INTERNAL",  Allocator,               cref=false, mcaps=false, val=false),
            Self::AllocateUser       => m!("CBGR_ALLOCATE_USER",     Allocator,               cref=false, mcaps=false, val=false),
            Self::DeallocUser        => m!("CBGR_DEALLOC_USER",      Allocator,               cref=false, mcaps=false, val=false),
            Self::ReallocUser        => m!("CBGR_REALLOC_USER",      Allocator,               cref=false, mcaps=false, val=false),
            Self::ValidateBool       => m!("CBGR_VALIDATE_BOOL",     Allocator,               cref=false, mcaps=false, val=true),
            Self::GetHeader          => m!("CBGR_GET_HEADER",        Allocator,               cref=false, mcaps=false, val=false),
            Self::GetGenerationUser  => m!("CBGR_GET_GEN_USER",      Allocator,               cref=false, mcaps=false, val=false),
        }
    }

    /// Returns the mnemonic string for this CBGR sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category name for this sub-opcode range.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this operation creates a new reference.
    #[inline]
    pub fn creates_reference(self) -> bool {
        self.meta().creates_reference
    }

    /// Returns true if this operation modifies capabilities.
    #[inline]
    pub fn modifies_capabilities(self) -> bool {
        self.meta().modifies_capabilities
    }

    /// Returns true if this operation is a validation check.
    #[inline]
    pub fn is_validation(self) -> bool {
        self.meta().is_validation
    }
}

// =============================================================================
// CharSubOpcode — Character Operations (CharExtended 0x2B)
// =============================================================================

/// Character Extended sub-opcodes for character classification and conversion.
///
/// The CharExtended opcode (0x2B) provides efficient character operations with
/// ASCII fast paths (inline implementation) and Unicode fallbacks (runtime lookup).
///
/// # Performance Characteristics
///
/// | Operation | ASCII | Unicode |
/// |---------------|---------|---------|
/// | Classification | ~2ns | ~20ns |
/// | Case convert | ~2ns | ~50ns |
///
/// # Example Usage
///
/// ```text
/// // ASCII fast path: is_alphabetic for ASCII char
/// CharExtended IsAlphabeticAscii r0, r1
///
/// // Unicode fallback: is_alphabetic for any char
/// CharExtended IsAlphabeticUnicode r0, r1
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum CharSubOpcode {
    // ========================================================================
    // ASCII Classification (0x00-0x0F) - Inline fast path
    // ========================================================================
    /// Check if char is ASCII alphabetic (a-z, A-Z).
    ///
    /// Format: `dst:reg, src:reg`
    IsAlphabeticAscii = 0x00,

    /// Check if char is ASCII digit (0-9).
    ///
    /// Format: `dst:reg, src:reg`
    IsNumericAscii = 0x01,

    /// Check if char is ASCII alphanumeric (a-z, A-Z, 0-9).
    ///
    /// Format: `dst:reg, src:reg`
    IsAlphanumericAscii = 0x02,

    /// Check if char is ASCII whitespace (space, tab, newline, etc.).
    ///
    /// Format: `dst:reg, src:reg`
    IsWhitespaceAscii = 0x03,

    /// Check if char is ASCII control character (0x00-0x1F, 0x7F).
    ///
    /// Format: `dst:reg, src:reg`
    IsControlAscii = 0x04,

    /// Check if char is ASCII punctuation.
    ///
    /// Format: `dst:reg, src:reg`
    IsPunctuationAscii = 0x05,

    /// Check if char is ASCII graphic (visible character).
    ///
    /// Format: `dst:reg, src:reg`
    IsGraphicAscii = 0x06,

    /// Check if char is ASCII hexadecimal digit (0-9, a-f, A-F).
    ///
    /// Format: `dst:reg, src:reg`
    IsHexDigitAscii = 0x07,

    /// Check if char is ASCII lowercase (a-z).
    ///
    /// Format: `dst:reg, src:reg`
    IsLowercaseAscii = 0x08,

    /// Check if char is ASCII uppercase (A-Z).
    ///
    /// Format: `dst:reg, src:reg`
    IsUppercaseAscii = 0x09,

    /// Check if char is ASCII (0x00-0x7F).
    ///
    /// Format: `dst:reg, src:reg`
    IsAscii = 0x0A,

    // ========================================================================
    // ASCII Case Conversion (0x10-0x1F) - Inline fast path
    // ========================================================================
    /// Convert char to ASCII uppercase.
    ///
    /// Non-ASCII chars are unchanged.
    /// Format: `dst:reg, src:reg`
    ToUppercaseAscii = 0x10,

    /// Convert char to ASCII lowercase.
    ///
    /// Non-ASCII chars are unchanged.
    /// Format: `dst:reg, src:reg`
    ToLowercaseAscii = 0x11,

    /// Check if char equals its ASCII uppercase form.
    ///
    /// Format: `dst:reg, src:reg`
    EqIgnoreCaseAscii = 0x12,

    // ========================================================================
    // Unicode Classification (0x20-0x2F) - Runtime lookup
    // ========================================================================
    /// Check if char is Unicode alphabetic.
    ///
    /// Uses Unicode derived property Alphabetic.
    /// Format: `dst:reg, src:reg`
    IsAlphabeticUnicode = 0x20,

    /// Check if char is Unicode numeric (Nd, Nl, No categories).
    ///
    /// Format: `dst:reg, src:reg`
    IsNumericUnicode = 0x21,

    /// Check if char is Unicode alphanumeric.
    ///
    /// Format: `dst:reg, src:reg`
    IsAlphanumericUnicode = 0x22,

    /// Check if char is Unicode whitespace.
    ///
    /// Format: `dst:reg, src:reg`
    IsWhitespaceUnicode = 0x23,

    /// Check if char is Unicode control character.
    ///
    /// Format: `dst:reg, src:reg`
    IsControlUnicode = 0x24,

    /// Check if char is Unicode lowercase.
    ///
    /// Format: `dst:reg, src:reg`
    IsLowercaseUnicode = 0x25,

    /// Check if char is Unicode uppercase.
    ///
    /// Format: `dst:reg, src:reg`
    IsUppercaseUnicode = 0x26,

    // ========================================================================
    // Unicode Case Conversion (0x30-0x3F) - Runtime lookup
    // ========================================================================
    /// Convert char to Unicode uppercase.
    ///
    /// Returns first char of uppercase mapping.
    /// Format: `dst:reg, src:reg`
    ToUppercaseUnicode = 0x30,

    /// Convert char to Unicode lowercase.
    ///
    /// Returns first char of lowercase mapping.
    /// Format: `dst:reg, src:reg`
    ToLowercaseUnicode = 0x31,

    /// Convert char to Unicode titlecase.
    ///
    /// Returns first char of titlecase mapping.
    /// Format: `dst:reg, src:reg`
    ToTitlecaseUnicode = 0x32,

    // ========================================================================
    // Char Value Operations (0x40-0x4F)
    // ========================================================================
    /// Get Unicode code point value.
    ///
    /// Format: `dst:reg, src:reg`
    ToCodePoint = 0x40,

    /// Create char from Unicode code point.
    ///
    /// Returns None/error if invalid code point.
    /// Format: `dst:reg, src:reg`
    FromCodePoint = 0x41,

    /// Get char length in UTF-8 bytes.
    ///
    /// Format: `dst:reg, src:reg`
    LenUtf8 = 0x42,

    /// Get char length in UTF-16 code units.
    ///
    /// Format: `dst:reg, src:reg`
    LenUtf16 = 0x43,

    // ========================================================================
    // UTF-8 Encoding/Decoding (0x50-0x5F)
    // ========================================================================
    /// Encode char as UTF-8 bytes.
    ///
    /// Returns the UTF-8 byte sequence for the character.
    /// Format: `dst:reg, src:reg`
    EncodeUtf8 = 0x50,

    /// Decode UTF-8 bytes to char.
    ///
    /// Returns the character from UTF-8 byte sequence.
    /// Format: `dst:reg, src:reg`
    DecodeUtf8 = 0x51,

    /// Escape char for debug output.
    ///
    /// Returns an escaped string representation.
    /// Format: `dst:reg, src:reg`
    EscapeDebug = 0x52,

    /// Get Unicode general category.
    ///
    /// Reads a Unicode scalar and writes its general-category code as an Int.
    /// Format: `dst:reg, src:reg`
    GeneralCategory = 0x53,
}

// =========================================================================
// CharSubOpcode metadata — single source of truth for the 32 variants.
//
// The legacy implementation maintained five parallel match-arm
// methods (`mnemonic`, `category`, `is_ascii_fast_path`,
// `returns_bool`, `returns_char`).  `category()` and
// `is_ascii_fast_path()` were both driven by `match self.to_byte()`
// over byte-range windows so renumbering a variant could silently
// reclassify it.
//
// Latent drift defect closed: `returns_char()` flagged 6 of the
// 7 variants that actually produce a `Char` result.  `DecodeUtf8`
// (0x51) was missed — its doc explicitly says "Returns the
// character from UTF-8 byte sequence" but the method body
// excluded it from the matches!() list.
//
// Same drift-collapse pattern as SimdSubOpcode.meta() (cbaf0b9d8),
// CbgrSubOpcode (8e6c4cb93), MlSubOpcode (ae5bc5896),
// ArithSubOpcode (06d64018d), TensorSubOpcode (79369267d),
// GpuSubOpcode (dd84a929b), SystemSubOpcode (60b4cc3b9),
// MathSubOpcode (4b2792881), KernelRule (ec9cfc411).
// =========================================================================

/// Functional band a `CharSubOpcode` belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CharCategory {
    /// `IsAlphabeticAscii` / `IsNumericAscii` / `IsAscii` / etc.
    /// (the inline ASCII-fast-path classifier band).
    AsciiClassification,
    /// `ToUppercaseAscii` / `ToLowercaseAscii` /
    /// `EqIgnoreCaseAscii` (inline ASCII case conversions).
    AsciiCaseConversion,
    /// `IsAlphabeticUnicode` etc. (runtime-table classifiers).
    UnicodeClassification,
    /// `ToUppercaseUnicode` / `ToLowercaseUnicode` /
    /// `ToTitlecaseUnicode` (runtime-table case conversions).
    UnicodeCaseConversion,
    /// `ToCodePoint` / `FromCodePoint` / `LenUtf8` / `LenUtf16`.
    CharValueOperations,
    /// `EncodeUtf8` / `DecodeUtf8` / `EscapeDebug` /
    /// `GeneralCategory`.
    Utf8EncodingDecoding,
}

impl CharCategory {
    /// Display string used by the legacy `category()` accessor.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AsciiClassification    => "ASCII Classification",
            Self::AsciiCaseConversion    => "ASCII Case Conversion",
            Self::UnicodeClassification  => "Unicode Classification",
            Self::UnicodeCaseConversion  => "Unicode Case Conversion",
            Self::CharValueOperations    => "Char Value Operations",
            Self::Utf8EncodingDecoding   => "UTF-8 Encoding/Decoding",
        }
    }
}

/// Co-located metadata for one `CharSubOpcode` variant.
#[derive(Debug, Clone, Copy)]
pub struct CharOpMeta {
    /// All-caps mnemonic prefixed with `"CHAR_"`.
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: CharCategory,
    /// True for the inline-implementable ASCII-only fast-path
    /// variants (`AsciiClassification` + `AsciiCaseConversion`
    /// bands); false for variants that need a runtime Unicode
    /// table.
    pub is_ascii_fast_path: bool,
    /// True for predicate variants that yield a `Bool` result.
    pub returns_bool: bool,
    /// True for variants that yield a `Char` result (case
    /// conversions + `FromCodePoint` + `DecodeUtf8`).
    pub returns_char: bool,
}

impl CharSubOpcode {
    /// Creates a Char sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            // ASCII Classification
            0x00 => Some(Self::IsAlphabeticAscii),
            0x01 => Some(Self::IsNumericAscii),
            0x02 => Some(Self::IsAlphanumericAscii),
            0x03 => Some(Self::IsWhitespaceAscii),
            0x04 => Some(Self::IsControlAscii),
            0x05 => Some(Self::IsPunctuationAscii),
            0x06 => Some(Self::IsGraphicAscii),
            0x07 => Some(Self::IsHexDigitAscii),
            0x08 => Some(Self::IsLowercaseAscii),
            0x09 => Some(Self::IsUppercaseAscii),
            0x0A => Some(Self::IsAscii),
            // ASCII Case Conversion
            0x10 => Some(Self::ToUppercaseAscii),
            0x11 => Some(Self::ToLowercaseAscii),
            0x12 => Some(Self::EqIgnoreCaseAscii),
            // Unicode Classification
            0x20 => Some(Self::IsAlphabeticUnicode),
            0x21 => Some(Self::IsNumericUnicode),
            0x22 => Some(Self::IsAlphanumericUnicode),
            0x23 => Some(Self::IsWhitespaceUnicode),
            0x24 => Some(Self::IsControlUnicode),
            0x25 => Some(Self::IsLowercaseUnicode),
            0x26 => Some(Self::IsUppercaseUnicode),
            // Unicode Case Conversion
            0x30 => Some(Self::ToUppercaseUnicode),
            0x31 => Some(Self::ToLowercaseUnicode),
            0x32 => Some(Self::ToTitlecaseUnicode),
            // Char Value Operations
            0x40 => Some(Self::ToCodePoint),
            0x41 => Some(Self::FromCodePoint),
            0x42 => Some(Self::LenUtf8),
            0x43 => Some(Self::LenUtf16),
            // UTF-8 Encoding/Decoding
            0x50 => Some(Self::EncodeUtf8),
            0x51 => Some(Self::DecodeUtf8),
            0x52 => Some(Self::EscapeDebug),
            0x53 => Some(Self::GeneralCategory),
            _ => None,
        }
    }

    /// Returns the byte value of this Char sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    ///
    /// Single source of truth for `mnemonic` / `category` /
    /// `is_ascii_fast_path` / `returns_bool` / `returns_char`.
    /// Sibling accessors are `#[inline]` projections through this
    /// method.
    pub const fn meta(self) -> CharOpMeta {
        use CharCategory::{
            AsciiCaseConversion, AsciiClassification, CharValueOperations,
            UnicodeCaseConversion, UnicodeClassification, Utf8EncodingDecoding,
        };

        // Field order: mnemonic, category, ascii_fast,
        // returns_bool, returns_char.
        macro_rules! m {
            ($mn:expr, $cat:ident,
             ascii=$ascii:literal, rbool=$rbool:literal, rchar=$rchar:literal $(,)?) => {
                CharOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    is_ascii_fast_path: $ascii,
                    returns_bool: $rbool,
                    returns_char: $rchar,
                }
            };
        }

        match self {
            // ===== ASCII Classification (0x00-0x0F) — fast path =====
            Self::IsAlphabeticAscii    => m!("CHAR_IS_ALPHA_ASCII",    AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsNumericAscii       => m!("CHAR_IS_NUMERIC_ASCII",  AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsAlphanumericAscii  => m!("CHAR_IS_ALNUM_ASCII",    AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsWhitespaceAscii    => m!("CHAR_IS_WS_ASCII",       AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsControlAscii       => m!("CHAR_IS_CTRL_ASCII",     AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsPunctuationAscii   => m!("CHAR_IS_PUNCT_ASCII",    AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsGraphicAscii       => m!("CHAR_IS_GRAPH_ASCII",    AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsHexDigitAscii      => m!("CHAR_IS_HEX_ASCII",      AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsLowercaseAscii     => m!("CHAR_IS_LOWER_ASCII",    AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsUppercaseAscii     => m!("CHAR_IS_UPPER_ASCII",    AsciiClassification,   ascii=true,  rbool=true,  rchar=false),
            Self::IsAscii              => m!("CHAR_IS_ASCII",          AsciiClassification,   ascii=true,  rbool=true,  rchar=false),

            // ===== ASCII Case Conversion (0x10-0x1F) — fast path =====
            Self::ToUppercaseAscii     => m!("CHAR_TO_UPPER_ASCII",    AsciiCaseConversion,   ascii=true,  rbool=false, rchar=true),
            Self::ToLowercaseAscii     => m!("CHAR_TO_LOWER_ASCII",    AsciiCaseConversion,   ascii=true,  rbool=false, rchar=true),
            Self::EqIgnoreCaseAscii    => m!("CHAR_EQ_ICASE_ASCII",    AsciiCaseConversion,   ascii=true,  rbool=true,  rchar=false),

            // ===== Unicode Classification (0x20-0x2F) =====
            Self::IsAlphabeticUnicode  => m!("CHAR_IS_ALPHA_UNI",      UnicodeClassification, ascii=false, rbool=true,  rchar=false),
            Self::IsNumericUnicode     => m!("CHAR_IS_NUMERIC_UNI",    UnicodeClassification, ascii=false, rbool=true,  rchar=false),
            Self::IsAlphanumericUnicode=> m!("CHAR_IS_ALNUM_UNI",      UnicodeClassification, ascii=false, rbool=true,  rchar=false),
            Self::IsWhitespaceUnicode  => m!("CHAR_IS_WS_UNI",         UnicodeClassification, ascii=false, rbool=true,  rchar=false),
            Self::IsControlUnicode     => m!("CHAR_IS_CTRL_UNI",       UnicodeClassification, ascii=false, rbool=true,  rchar=false),
            Self::IsLowercaseUnicode   => m!("CHAR_IS_LOWER_UNI",      UnicodeClassification, ascii=false, rbool=true,  rchar=false),
            Self::IsUppercaseUnicode   => m!("CHAR_IS_UPPER_UNI",      UnicodeClassification, ascii=false, rbool=true,  rchar=false),

            // ===== Unicode Case Conversion (0x30-0x3F) =====
            Self::ToUppercaseUnicode   => m!("CHAR_TO_UPPER_UNI",      UnicodeCaseConversion, ascii=false, rbool=false, rchar=true),
            Self::ToLowercaseUnicode   => m!("CHAR_TO_LOWER_UNI",      UnicodeCaseConversion, ascii=false, rbool=false, rchar=true),
            Self::ToTitlecaseUnicode   => m!("CHAR_TO_TITLE_UNI",      UnicodeCaseConversion, ascii=false, rbool=false, rchar=true),

            // ===== Char Value Operations (0x40-0x4F) =====
            Self::ToCodePoint          => m!("CHAR_TO_CODEPOINT",      CharValueOperations,   ascii=false, rbool=false, rchar=false),
            Self::FromCodePoint        => m!("CHAR_FROM_CODEPOINT",    CharValueOperations,   ascii=false, rbool=false, rchar=true),
            Self::LenUtf8              => m!("CHAR_LEN_UTF8",          CharValueOperations,   ascii=false, rbool=false, rchar=false),
            Self::LenUtf16             => m!("CHAR_LEN_UTF16",         CharValueOperations,   ascii=false, rbool=false, rchar=false),

            // ===== UTF-8 Encoding/Decoding (0x50-0x5F) =====
            // DecodeUtf8 returns a char per its doc — closes the
            // legacy `returns_char` 6→7 undercount.
            Self::EncodeUtf8           => m!("CHAR_ENCODE_UTF8",       Utf8EncodingDecoding,  ascii=false, rbool=false, rchar=false),
            Self::DecodeUtf8           => m!("CHAR_DECODE_UTF8",       Utf8EncodingDecoding,  ascii=false, rbool=false, rchar=true),
            Self::EscapeDebug          => m!("CHAR_ESCAPE_DEBUG",      Utf8EncodingDecoding,  ascii=false, rbool=false, rchar=false),
            Self::GeneralCategory      => m!("CHAR_GENERAL_CATEGORY",  Utf8EncodingDecoding,  ascii=false, rbool=false, rchar=false),
        }
    }

    /// Returns the mnemonic string for this Char sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the category name for this sub-opcode range.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this is an ASCII fast path operation.
    #[inline]
    pub fn is_ascii_fast_path(self) -> bool {
        self.meta().is_ascii_fast_path
    }

    /// Returns true if this operation returns a boolean.
    #[inline]
    pub fn returns_bool(self) -> bool {
        self.meta().returns_bool
    }

    /// Returns true if this operation returns a char.
    #[inline]
    pub fn returns_char(self) -> bool {
        self.meta().returns_char
    }
}

// =============================================================================
// LogSubOpcode — Logging Operations (LogExtended 0xBE)
// =============================================================================

/// Logging Extended sub-opcodes for structured logging operations.
///
/// The LogExtended opcode (0xBE) provides structured logging with different
/// severity levels. Logging is inherently I/O-bound, so the runtime call
/// overhead (~50ns) is negligible compared to actual I/O operations.
///
/// # Performance Characteristics
///
/// | Operation | Overhead | Notes |
/// |-----------|----------|-------|
/// | Log call | ~50ns | Acceptable for low-frequency I/O |
/// | Format | ~100ns | String interpolation |
/// | Flush | ~1ms+ | Actual I/O |
///
/// # Example Usage
///
/// ```text
/// // Log info message
/// LogExtended Info r0 // r0 contains message string
///
/// // Log warning with formatted message
/// LogExtended Warning r1
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum LogSubOpcode {
    /// Log at INFO level.
    ///
    /// Format: `msg:reg`
    Info = 0x00,

    /// Log at WARNING level.
    ///
    /// Format: `msg:reg`
    Warning = 0x01,

    /// Log at ERROR level.
    ///
    /// Format: `msg:reg`
    Error = 0x02,

    /// Log at DEBUG level.
    ///
    /// Format: `msg:reg`
    Debug = 0x03,

    /// Log at TRACE level (most verbose).
    ///
    /// Format: `msg:reg`
    Trace = 0x04,

    /// Structured log with key-value pairs.
    ///
    /// Format: `level:u8, msg:reg, kvs:reg` (kvs is a map/object)
    Structured = 0x10,

    /// Flush log buffer to output.
    ///
    /// Format: `(no operands)`
    Flush = 0x20,

    /// Set current log level filter.
    ///
    /// Format: `level:reg`
    SetLevel = 0x21,

    /// Get current log level filter.
    ///
    /// Format: `dst:reg`
    GetLevel = 0x22,
}

// =========================================================================
// LogSubOpcode metadata — single source of truth for the 9 variants.
//
// Same drift-collapse pattern as the rest of the sub-opcode meta()
// series.  No drift defects in the pre-fix state — every accessor
// already had structural definitions; meta() consolidation is purely
// for symmetry with the other sub-opcodes.
// =========================================================================

/// Co-located metadata for one `LogSubOpcode` variant.
#[derive(Debug, Clone, Copy)]
pub struct LogOpMeta {
    /// All-caps mnemonic prefixed with `"LOG_"`.
    pub mnemonic: &'static str,
    /// Numeric severity (lower = more severe).  `255` for control
    /// ops (Structured / Flush / SetLevel / GetLevel) that aren't
    /// themselves a level.
    pub severity: u8,
    /// True for ops that actually emit a log entry at a level
    /// (the five named levels + Structured); false for the
    /// control ops.
    pub is_log_level: bool,
}

impl LogSubOpcode {
    /// Creates a Log sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::Info),
            0x01 => Some(Self::Warning),
            0x02 => Some(Self::Error),
            0x03 => Some(Self::Debug),
            0x04 => Some(Self::Trace),
            0x10 => Some(Self::Structured),
            0x20 => Some(Self::Flush),
            0x21 => Some(Self::SetLevel),
            0x22 => Some(Self::GetLevel),
            _ => None,
        }
    }

    /// Returns the byte value of this Log sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    pub const fn meta(self) -> LogOpMeta {
        macro_rules! m {
            ($mn:expr, sev=$sev:expr, lvl=$lvl:literal $(,)?) => {
                LogOpMeta {
                    mnemonic: $mn,
                    severity: $sev,
                    is_log_level: $lvl,
                }
            };
        }
        match self {
            // Severity-named log entries (lower number = more severe).
            Self::Error      => m!("LOG_ERROR",      sev=0,   lvl=true),
            Self::Warning    => m!("LOG_WARNING",    sev=1,   lvl=true),
            Self::Info       => m!("LOG_INFO",       sev=2,   lvl=true),
            Self::Debug      => m!("LOG_DEBUG",      sev=3,   lvl=true),
            Self::Trace      => m!("LOG_TRACE",      sev=4,   lvl=true),
            // Structured emits a log entry but at a runtime-chosen
            // level — counts as is_log_level=true with severity=255
            // sentinel.
            Self::Structured => m!("LOG_STRUCTURED", sev=255, lvl=true),
            // Control ops — neither level emitters nor severity-
            // ordered.
            Self::Flush      => m!("LOG_FLUSH",      sev=255, lvl=false),
            Self::SetLevel   => m!("LOG_SET_LEVEL",  sev=255, lvl=false),
            Self::GetLevel   => m!("LOG_GET_LEVEL",  sev=255, lvl=false),
        }
    }

    /// Returns the mnemonic string for this Log sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the log level as a numeric value (lower = more severe).
    #[inline]
    pub fn severity(self) -> u8 {
        self.meta().severity
    }

    /// Returns true if this is a log level operation (not a control operation).
    #[inline]
    pub fn is_log_level(self) -> bool {
        self.meta().is_log_level
    }
}

// =============================================================================
// TextSubOpcode — Text Parsing and Conversion Operations (TextExtended 0x79)
// =============================================================================

/// Text Extended sub-opcodes for text parsing and conversion operations.
///
/// The TextExtended opcode (0x79) provides zero-cost dispatch (~2ns) for text
/// operations that would otherwise require string-based library calls (~15ns).
///
/// # Sub-opcode Space Allocation
///
/// - 0x00-0x0F: Text construction
/// - 0x10-0x1F: Parse from text
/// - 0x20-0x2F: Convert to text
/// - 0x30-0x3F: Text manipulation
///
/// # Performance
///
/// | Operation | Old (LibraryCall) | New (TextExtended) |
/// |-----------|-------------------|---------------------|
/// | Dispatch | ~15ns | ~2ns |
/// | Parse Int | ~50ns | ~40ns |
/// | Int->Text | ~100ns | ~90ns |
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TextSubOpcode {
    /// Copy the borrowed Text into an independent value: dst:reg, source:reg.
    Copy = 0x00,
    /// Transfer a complete CBGR allocation into Text: dst, ptr, len, capacity.
    /// The unsafe caller owns capacity+1 bytes (or null for empty storage).
    AdoptOwned = 0x01,
    /// Release the contents of an exclusively borrowed Text: dst(Unit), text.
    /// Its descriptor remains live and empty for a later automatic destruction.
    ReleaseStorage = 0x02,

    /// Parse integer from Text.
    ///
    /// Format: `dst:reg, text:reg`
    /// Returns parsed integer or error.
    ParseInt = 0x10,

    /// Parse float from Text.
    ///
    /// Format: `dst:reg, text:reg`
    /// Returns parsed float or error.
    ParseFloat = 0x11,

    /// Convert integer to Text.
    ///
    /// Format: `dst:reg, value:reg`
    /// Returns decimal string representation.
    IntToText = 0x20,

    /// Convert float to Text.
    ///
    /// Format: `dst:reg, value:reg`
    /// Returns decimal string representation.
    FloatToText = 0x21,

    /// Convert an UNSIGNED integer to Text.
    ///
    /// Format: `dst:reg, value:reg`
    /// Sibling of `IntToText` (0x20) that renders the operand's raw
    /// bits as a `u64` decimal — a `UInt64`/`Byte`/… value with the
    /// high bit set prints as its full unsigned magnitude, not the
    /// i64 two's-complement negative.  Emitted by codegen's
    /// `emit_value_to_text` when the display operand's static type is
    /// an unsigned integer (the one signedness authority,
    /// `is_unsigned_integer_type`).  Value/tag carry no signedness at
    /// runtime, so the choice must be carried in the bytecode — the
    /// same design rule the `FloatToText` leg follows so AOT formats
    /// correctly without register marks. (T0364)
    UIntToText = 0x22,

    /// Get Text length in bytes.
    ///
    /// Format: `dst:reg, text:reg`
    /// Returns byte length of UTF-8 encoded text.
    ByteLen = 0x30,

    /// Get Text length in characters.
    ///
    /// Format: `dst:reg, text:reg`
    /// Returns number of Unicode scalar values.
    CharLen = 0x31,

    /// Check if Text is empty.
    ///
    /// Format: `dst:reg, text:reg`
    /// Returns true if text has zero length.
    IsEmpty = 0x32,

    /// Check if Text is valid UTF-8.
    ///
    /// Format: `dst:reg, text:reg`
    /// Always returns true for Text type (guaranteed valid).
    IsUtf8 = 0x33,

    /// Borrow the Text as a byte slice (FatRef with elem_size=1).
    ///
    /// Produces a proper slice value so that downstream `.len()` and
    /// `slice[i]` calls read the correct byte count / byte value regardless
    /// of whether the Text is NaN-boxed as a small string or heap-allocated.
    /// For small strings, a fresh heap buffer is materialised and copied
    /// into so the returned FatRef has a stable address.
    ///
    /// Format: `dst:reg, text:reg`
    AsBytes = 0x34,
    /// Read the receiver's byte capacity: dst:reg, source:reg.
    Capacity = 0x35,
    /// Volatile-zero the initialized bytes of an exclusively borrowed Text.
    /// Returns false for storage owned by another producer: dst:reg, text:reg.
    TryZeroOwned = 0x36,
    /// Append a borrowed Text to an exclusive Text with sufficient storage.
    /// Format: dst:reg (Unit), destination:reg (&mut Text), source:reg (&Text).
    AppendReserved = 0x37,
    /// Slice a borrowed Text by checked UTF-8 byte range [start, end).
    /// Format: dst:reg (Text), text:reg (&Text), start:reg (Int), end:reg (Int).
    Slice = 0x38,
    /// Test whether a borrowed Text starts with a borrowed prefix (byte-exact, NUL-safe).
    /// Format: dst:reg (Bool), text:reg (&Text), prefix:reg (&Text).
    HasPrefix = 0x39,
    /// Test whether a borrowed Text ends with a borrowed suffix (byte-exact, NUL-safe).
    /// Format: dst:reg (Bool), text:reg (&Text), suffix:reg (&Text).
    HasSuffix = 0x3A,
    /// Trim whitespace from a borrowed Text (mode: 0=both, 1=start, 2=end).
    /// Preserves leading ASCII whitespace and trailing Unicode White_Space semantics.
    /// Format: dst:reg (Text), text:reg (&Text), mode:reg (Int).
    Trim = 0x3B,
    /// Split a borrowed Text by a borrowed delimiter into an owned `List<Text>`.
    /// Empty delimiter returns a single-element list holding an independent copy.
    /// Format: dst:reg (List<Text>), text:reg (&Text), sep:reg (&Text).
    Split = 0x3C,
    /// Compute the canonical FxHash (`DefaultHasher` seed 0) over a borrowed Text's bytes.
    /// Format: dst:reg (Int), text:reg (&Text).
    FxHash = 0x3D,
    /// Byte-exact equality comparison between two borrowed Text values (NUL-safe, zero byte-slice alloc).
    /// Format: dst:reg (Bool), lhs:reg (&Text), rhs:reg (&Text).
    Eq = 0x3E,
    /// Lexicographic unsigned byte comparison between two borrowed Text values (-1, 0, or 1).
    /// Format: dst:reg (Int), lhs:reg (&Text), rhs:reg (&Text).
    Cmp = 0x3F,
}

// =========================================================================
// TextSubOpcode metadata — single source of truth for the variants.
//
// Same drift-collapse pattern as the rest of the sub-opcode meta()
// series.  Variants are scattered across four byte ranges
// (0x00-0x0F construction, 0x10-0x1F parse, 0x20-0x2F to-text,
// 0x30-0x3F manipulation) but only `mnemonic` / `returns_text` /
// `is_parse_operation` were exposed; `category()` was never
// implemented.  meta() now adds it for symmetry.
// =========================================================================

/// Functional band a `TextSubOpcode` belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TextCategory {
    /// `Copy` — Text constructors.
    Construction,
    /// `ParseInt` / `ParseFloat`.
    ParseFromText,
    /// `IntToText` / `FloatToText`.
    ConvertToText,
    /// `ByteLen` / `CharLen` / `IsEmpty` / `IsUtf8` / `AsBytes`.
    Manipulation,
}

impl TextCategory {
    /// Returns the display string for this category — used by Debug
    /// formatting and category-grouped intrinsic-registry reports.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Construction   => "Construction",
            Self::ParseFromText  => "Parse from Text",
            Self::ConvertToText  => "Convert to Text",
            Self::Manipulation   => "Manipulation",
        }
    }
}

/// Co-located metadata for one `TextSubOpcode` variant.
#[derive(Debug, Clone, Copy)]
pub struct TextOpMeta {
    /// All-caps mnemonic prefixed with `"TEXT_"`.
    pub mnemonic: &'static str,
    /// Functional band the variant belongs to.
    pub category: TextCategory,
    /// True for ops that produce a `Text` result
    /// (`Copy` / `IntToText` / `FloatToText`).
    pub returns_text: bool,
    /// True for parse-from-text ops (`ParseInt` / `ParseFloat`).
    pub is_parse_operation: bool,
}

impl TextSubOpcode {
    /// The borrowing result of AsBytes is known before instruction emission.
    pub(crate) fn as_bytes_result() -> TypeRef {
        use crate::types::{CbgrTier, Mutability, TypeId};
        TypeRef::reference(
            TypeRef::Slice(verum_common::Heap::new(TypeRef::Concrete(TypeId::BYTE))),
            Mutability::Immutable,
            CbgrTier::Tier0,
        )
    }

    /// Creates a Text sub-opcode from a byte value.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::Copy),
            0x01 => Some(Self::AdoptOwned),
            0x02 => Some(Self::ReleaseStorage),
            0x10 => Some(Self::ParseInt),
            0x11 => Some(Self::ParseFloat),
            0x20 => Some(Self::IntToText),
            0x21 => Some(Self::FloatToText),
            0x22 => Some(Self::UIntToText),
            0x30 => Some(Self::ByteLen),
            0x31 => Some(Self::CharLen),
            0x32 => Some(Self::IsEmpty),
            0x33 => Some(Self::IsUtf8),
            0x34 => Some(Self::AsBytes),
            0x35 => Some(Self::Capacity),
            0x36 => Some(Self::TryZeroOwned),
            0x37 => Some(Self::AppendReserved),
            0x38 => Some(Self::Slice),
            0x39 => Some(Self::HasPrefix),
            0x3A => Some(Self::HasSuffix),
            0x3B => Some(Self::Trim),
            0x3C => Some(Self::Split),
            0x3D => Some(Self::FxHash),
            0x3E => Some(Self::Eq),
            0x3F => Some(Self::Cmp),
            _ => None,
        }
    }

    /// Returns the byte value of this Text sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns co-located metadata for this sub-opcode.
    pub const fn meta(self) -> TextOpMeta {
        use TextCategory::{Construction, ConvertToText, Manipulation, ParseFromText};
        macro_rules! m {
            ($mn:expr, $cat:ident,
             rtext=$rtext:literal, parse=$parse:literal $(,)?) => {
                TextOpMeta {
                    mnemonic: $mn,
                    category: $cat,
                    returns_text: $rtext,
                    is_parse_operation: $parse,
                }
            };
        }
        match self {
            // ===== Construction (0x00-0x0F) =====
            Self::Copy   => m!("TEXT_COPY",    Construction,   rtext=true,  parse=false),
            Self::AdoptOwned => m!("TEXT_ADOPT_OWNED", Construction, rtext=true, parse=false),
            Self::ReleaseStorage => m!("TEXT_RELEASE_STORAGE", Manipulation, rtext=false, parse=false),

            // ===== Parse from Text (0x10-0x1F) =====
            Self::ParseInt     => m!("TEXT_PARSE_INT",      ParseFromText,  rtext=false, parse=true),
            Self::ParseFloat   => m!("TEXT_PARSE_FLOAT",    ParseFromText,  rtext=false, parse=true),

            // ===== Convert to Text (0x20-0x2F) =====
            Self::IntToText    => m!("TEXT_INT_TO_TEXT",    ConvertToText,  rtext=true,  parse=false),
            Self::FloatToText  => m!("TEXT_FLOAT_TO_TEXT",  ConvertToText,  rtext=true,  parse=false),
            Self::UIntToText   => m!("TEXT_UINT_TO_TEXT",   ConvertToText,  rtext=true,  parse=false),

            // ===== Manipulation (0x30-0x3F) =====
            Self::ByteLen      => m!("TEXT_BYTE_LEN",       Manipulation,   rtext=false, parse=false),
            Self::CharLen      => m!("TEXT_CHAR_LEN",       Manipulation,   rtext=false, parse=false),
            Self::IsEmpty      => m!("TEXT_IS_EMPTY",       Manipulation,   rtext=false, parse=false),
            Self::IsUtf8       => m!("TEXT_IS_UTF8",        Manipulation,   rtext=false, parse=false),
            Self::Capacity     => m!("TEXT_CAPACITY",       Manipulation,   rtext=false, parse=false),
            Self::TryZeroOwned => m!("TEXT_TRY_ZERO_OWNED", Manipulation,   rtext=false, parse=false),
            Self::AppendReserved => m!("TEXT_APPEND_RESERVED", Manipulation, rtext=false, parse=false),
            Self::Slice        => m!("TEXT_SLICE",          Construction,   rtext=true,  parse=false),
            Self::HasPrefix    => m!("TEXT_HAS_PREFIX",     Manipulation,   rtext=false, parse=false),
            Self::HasSuffix    => m!("TEXT_HAS_SUFFIX",     Manipulation,   rtext=false, parse=false),
            Self::Trim         => m!("TEXT_TRIM",           Construction,   rtext=true,  parse=false),
            Self::Split        => m!("TEXT_SPLIT",          Manipulation,   rtext=false, parse=false),
            Self::FxHash       => m!("TEXT_FXHASH",         Manipulation,   rtext=false, parse=false),
            Self::Eq           => m!("TEXT_EQ",             Manipulation,   rtext=false, parse=false),
            Self::Cmp          => m!("TEXT_CMP",            Manipulation,   rtext=false, parse=false),
            Self::AsBytes      => m!("TEXT_AS_BYTES",       Manipulation,   rtext=false, parse=false),
        }
    }

    /// Returns the mnemonic string for this Text sub-opcode.
    #[inline]
    pub fn mnemonic(self) -> &'static str {
        self.meta().mnemonic
    }

    /// Returns the functional band of this Text sub-opcode.
    ///
    /// Newly added accessor — completes the meta() symmetry across
    /// every sub-opcode in the file.
    #[inline]
    pub fn category(self) -> &'static str {
        self.meta().category.as_str()
    }

    /// Returns true if this operation returns a Text value.
    #[inline]
    pub fn returns_text(self) -> bool {
        self.meta().returns_text
    }

    /// Returns true if this operation parses input.
    #[inline]
    pub fn is_parse_operation(self) -> bool {
        self.meta().is_parse_operation
    }
}

// Keep the single-byte representation of top-level opcodes.
const _: () = {
    // The enum must be exactly 1 byte (u8-sized)
    assert!(
        std::mem::size_of::<Opcode>() == 1,
        "Opcode must be repr(u8) and 1 byte"
    );
};

/// Sub-opcodes for the general-purpose `Opcode::Extended` (`0x1F`) instruction
/// (#167 Part A).
///
/// Each sub-op carves out one of 256 entries in the secondary opcode space.
/// `Reserved` (`0x00`) is a forward-compat anchor — encoders must never emit
/// it; decoders accept and skip the (length-prefixed) operand block. Future
/// first-class instructions land here as they're wired through codegen /
/// interpreter / LLVM (see #167 Part B for `MakeVariantTyped` 0x01).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum ExtendedSubOpcode {    /// Reserved no-op — forward-compat anchor. Always sub-op `0x00`.
    /// Encoders must not emit this; decoders must accept and skip its
    /// (length-prefixed) operand block.
    Reserved = 0x00,

    /// Typed variant construction (#146 Phase 3). Sub-op `0x01`.
    /// Wire format: `[0x1F][0x01][reg:dst][varint:type_id]
    /// [varint:tag][varint:field_count]`.
    ///
    /// Behavioural superset of [`Opcode::MakeVariant`] (`0x86`):
    /// allocates the variant heap object, populates the tag, and
    /// reserves `field_count` payload slots (subsequently filled
    /// via `SetVariantData`). Adds the `type_id` operand so the
    /// interpreter / runtime can validate the (type_id, tag,
    /// field_count) tuple against the global type table at
    /// allocation time — closes the soundness gap where a
    /// downstream lowering bug could mint a variant whose
    /// in-memory layout disagrees with what every consumer
    /// (pattern matching, GetVariantData, derive(Eq)) assumes.
    ///
    /// Release builds: layout-identical to MakeVariant (the
    /// type_id is consumed and discarded in zero-cost form once
    /// codegen has proved the tuple consistent).
    /// Debug builds: a `verum_runtime::variant_layout_check`
    /// call is emitted before the allocation, trapping mismatches
    /// via `verum_panic`.
    MakeVariantTyped = 0x01,
    /// Generic-witness sidecar (#44-B). Sub-op `0x02`. Wire format:
    /// `[0x1F][0x02][varint:count][TypeRef * count]`.
    ///
    /// Carries the call site's STATIC type arguments to the NEXT
    /// frame-pushing `CallM` dispatch without changing the CallM wire
    /// format — the string-keyed dynamic dispatch (and every builtin
    /// runtime intercept behind it) is preserved. The interpreter
    /// stores the vector in a pending slot; `handle_call_method` takes
    /// it at entry and attaches it to the callee frame it pushes (a
    /// builtin-intercept outcome simply drops it). Emitted by codegen
    /// immediately before the CallM it annotates; `Generic` entries are
    /// resolved against the CURRENT frame's witness table at execution
    /// time (nested generic chains).
    SetCallWitness = 0x02,
    /// Layout query: `[0x1F][0x05][dst:reg][property:u8][TypeRef]`.
    TypeLayout = 0x05,
    /// Declared physical storage of an address-taken, fixed local. The register
    /// keeps its language value. Native references and raw pointers alias this place.
    LocalStorage = 0x1a,
    /// Borrow the initialized persistent Value slot selected by a declaration.
    StaticSlotRef = 0x1b,
    /// Read a program-owned static, independent of the worker execution context.
    ProgramStaticGet = 0x1c,
    /// Initialize or update the one program-owned static.
    ProgramStaticSet = 0x1d,
    /// Install a lexical context and the inherent declarations selected for this provider.
    ProvideContextMethods = 0x1e,
    /// Invoke an ordinal of the declared context on its currently installed provider.
    CallContextMethod = 0x1f,
    /// Declared resource query: `[0x1F][0x06][dst:reg][TypeRef]`.
    TypeResource = 0x06,
    /// Closure creation with declaration-owned capture types in creator scope.
    NewClosureTyped = 0x07,
    /// Closure with capture declarations and lexical generic arguments.
    NewClosureWitnessed = 0x08,
    /// Declared destruction: `[0x1F][0x09][src:reg][TypeRef]`.
    DropTyped = 0x09,
    /// Carry a caller-scoped receiver declaration to the immediately following instance call.
    BindMethodReceiver = 0x0a,
    /// Caller-scoped receiver and applied protocol of the immediately following method call.
    BindProtocolReceiver = 0x15,
    /// Target atomic support: destination and declaration-owned TypeRef.
    TargetHasAtomic = 0x0b,
    /// Target CPU feature: destination and Text operand registers.
    TargetHasFeature = 0x0c,
    /// Checked program-local type identity: destination and complete TypeRef.
    TypeIdentity = 0x0d,
    /// Type inspection: destination, query discriminator, complete TypeRef.
    TypeInspect = 0x0e,
    /// Failure-atomic shallow handle copy with an explicit UInt32 counter.
    RetainCopy = 0x12,
    /// Copy a value using its complete declaration and witness.
    CloneTyped = 0x0f,

    /// Process termination — reads one `Int` register and terminates
    /// the process with that exit code. Format: `[0x1F][0x10][reg:u16]`.
    ///
    /// This is the first-class VBC primitive for `core.base.env::exit`.
    /// Under the AOT tier the codegen lowers it to a `_exit` / `exit_group`
    /// / `ExitProcess` call (zero-cost at the OS boundary). Under the
    /// VBC interpreter it dispatches to `std::process::exit`, giving
    /// uniform termination semantics regardless of whether the FFI
    /// runtime is linked into the interpreter binary.
    ///
    /// Mirrors the symmetry of `Opcode::Panic` / `Opcode::Unreachable`:
    /// every divergent control-flow primitive in the language is a
    /// dedicated VBC instruction, not a soft convention layered over
    /// FFI calls.
    ProcessExit = 0x10,

    /// Raise a panic using the Text stored in the operand register.
    PanicValue = 0x11,

    /// Raise a panic with a dynamic message, source file, line and column.
    PanicAt = 0x16,
    /// Transfer the message and source site of a runtime panic at catch entry.
    TakePanic = 0x17,
    /// Call a stored function value under a closed source signature.
    CallClosureTyped = 0x18,
    /// Deferred task carrying its target's complete declaration-ordered type arguments.
    SpawnWitnessed = 0x19,

    // ========================================================================
    // Embedded scripting engine (0x20-0x5C) — backing for `core.script`.
    // ========================================================================
    // These dispatch to `dispatch_table::handlers::script_runtime`, which
    // drives the in-process `ScriptEngine` (a thin wrapper over the VBC
    // interpreter; no second VM).  Value-returning ops carry their
    // destination register FIRST in the operand block, then their argument
    // registers (see `expressions.rs::emit_intrinsic_instructions`).
    /// Create a script engine. Format: `[0x1F][0x20][reg:dst]`.
    /// Returns an opaque `*const Byte` handle to a host-owned `ScriptEngine`.
    ScriptEngineNew = 0x20,

    /// Destroy a script engine. Format: `[0x1F][0x21][reg:engine]`.
    ScriptEngineFree = 0x21,

    /// Compile + run a source string on an engine.
    /// Format: `[0x1F][0x22][reg:dst][reg:engine][reg:src_text]`.
    /// Returns an opaque `*const Byte` handle to a host-owned `ScriptOutcome`.
    ScriptEngineEval = 0x22,

    /// Whether an outcome succeeded. Format: `[0x1F][0x23][reg:dst][reg:outcome]`.
    ScriptOutcomeIsOk = 0x23,

    /// An outcome value's dynamic-kind tag.
    /// Format: `[0x1F][0x24][reg:dst][reg:outcome]`.
    ScriptOutcomeKind = 0x24,

    /// An outcome value as `Int`. Format: `[0x1F][0x25][reg:dst][reg:outcome]`.
    ScriptOutcomeAsInt = 0x25,

    /// An outcome value as `Float`. Format: `[0x1F][0x26][reg:dst][reg:outcome]`.
    ScriptOutcomeAsFloat = 0x26,

    /// An outcome value as `Bool`. Format: `[0x1F][0x27][reg:dst][reg:outcome]`.
    ScriptOutcomeAsBool = 0x27,

    /// Destroy an outcome. Format: `[0x1F][0x28][reg:outcome]`.
    ScriptOutcomeFree = 0x28,

    /// An outcome value as `Text`. Format: `[0x1F][0x29][reg:dst][reg:outcome]`.
    ScriptOutcomeAsText = 0x29,

    /// An outcome's error message as `Text` (empty if none).
    /// Format: `[0x1F][0x2A][reg:dst][reg:outcome]`.
    ScriptOutcomeError = 0x2A,

    /// An outcome's captured stdout as `Text`.
    /// Format: `[0x1F][0x2B][reg:dst][reg:outcome]`.
    ScriptOutcomeStdout = 0x2B,

    /// Create a sandboxed engine with resource limits (memory, instructions,
    /// time-ms; 0 = unlimited per dimension).
    /// Format: `[0x1F][0x2C][reg:dst][reg:mem][reg:instr][reg:time]`.
    ScriptEngineNewSandboxed = 0x2C,

    /// Host sets an `Int` global on an engine (read by the next script run).
    /// Format: `[0x1F][0x2D][reg:engine][reg:name][reg:value]`.
    ScriptEngineSetGlobalInt = 0x2D,

    /// Host sets a `Text` global on an engine.
    /// Format: `[0x1F][0x2E][reg:engine][reg:name][reg:value]`.
    ScriptEngineSetGlobalText = 0x2E,

    /// Script reads a host global's dynamic-kind tag.
    /// Format: `[0x1F][0x2F][reg:dst][reg:name]`.
    ScriptGlobalKind = 0x2F,

    /// Script reads a host global as `Int`. Format: `[0x1F][0x30][reg:dst][reg:name]`.
    ScriptGlobalInt = 0x30,

    /// Script reads a host global as `Text`. Format: `[0x1F][0x31][reg:dst][reg:name]`.
    ScriptGlobalText = 0x31,

    /// Host registers a callback function on an engine (a `fn(Int)->Int`
    /// closure value) under a name.
    /// Format: `[0x1F][0x32][reg:engine][reg:name][reg:fn]`.
    ScriptEngineRegister = 0x32,

    /// Script calls a host-registered `Int -> Int` function by name,
    /// re-entering the host interpreter.
    /// Format: `[0x1F][0x33][reg:dst][reg:name][reg:arg]`.
    ScriptHostCallInt = 0x33,

    // Shared-world (P2): a persistent interpreter where scripts share data by
    // reference (zero-copy) through the shared-global table.
    /// Create a persistent shared world. Format: `[0x1F][0x34][reg:dst]`.
    ScriptWorldNew = 0x34,

    /// Compile + run a script on a world's persistent interpreter.
    /// Format: `[0x1F][0x35][reg:dst][reg:world][reg:src]`.
    ScriptWorldEval = 0x35,

    /// Destroy a shared world. Format: `[0x1F][0x36][reg:world]`.
    ScriptWorldFree = 0x36,

    /// Script writes an `Int` into the shared-global table (visible to other
    /// scripts in the same world). Format: `[0x1F][0x37][reg:name][reg:value]`.
    ScriptSetInt = 0x37,

    /// Script writes a `Text` into the shared-global table (visible to other
    /// scripts in the same world). Format: `[0x1F][0x38][reg:name][reg:value]`.
    ScriptSetText = 0x38,

    // Float / Bool completions of the host<->script value exchange.
    /// Host sets a `Bool` global. Format: `[0x1F][0x39][reg:engine][reg:name][reg:value]`.
    ScriptEngineSetGlobalBool = 0x39,

    /// Host sets a `Float` global. Format: `[0x1F][0x3A][reg:engine][reg:name][reg:value]`.
    ScriptEngineSetGlobalFloat = 0x3A,

    /// Script reads a `Bool` global. Format: `[0x1F][0x3B][reg:dst][reg:name]`.
    ScriptGlobalBool = 0x3B,

    /// Script reads a `Float` global. Format: `[0x1F][0x3C][reg:dst][reg:name]`.
    ScriptGlobalFloat = 0x3C,

    /// Script writes a `Bool` into the shared-global table.
    /// Format: `[0x1F][0x3D][reg:name][reg:value]`.
    ScriptSetBool = 0x3D,

    /// Script writes a `Float` into the shared-global table.
    /// Format: `[0x1F][0x3E][reg:name][reg:value]`.
    ScriptSetFloat = 0x3E,

    // Structural marshaling of a `List` outcome value.
    /// Element count of a list outcome. Format: `[0x1F][0x3F][reg:dst][reg:outcome]`.
    ScriptOutcomeListLen = 0x3F,

    /// Kind tag of list element `i`. Format: `[0x1F][0x40][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeListElemKind = 0x40,

    /// List element `i` as `Int`. Format: `[0x1F][0x41][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeListElemInt = 0x41,

    /// List element `i` as `Float`. Format: `[0x1F][0x42][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeListElemFloat = 0x42,

    /// List element `i` as `Bool`. Format: `[0x1F][0x43][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeListElemBool = 0x43,

    /// List element `i` as `Text`. Format: `[0x1F][0x44][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeListElemText = 0x44,

    // Structural marshaling of a `Map` outcome value (entries as key/value pairs).
    /// Entry count of a map outcome. Format: `[0x1F][0x45][reg:dst][reg:outcome]`.
    ScriptOutcomeMapLen = 0x45,
    /// Kind tag of entry `i`'s key. Format: `[0x1F][0x46][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapKeyKind = 0x46,
    /// Entry `i`'s key as `Int`. `[0x1F][0x47][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapKeyInt = 0x47,
    /// Entry `i`'s key as `Float`. `[0x1F][0x48][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapKeyFloat = 0x48,
    /// Entry `i`'s key as `Bool`. `[0x1F][0x49][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapKeyBool = 0x49,
    /// Entry `i`'s key as `Text`. `[0x1F][0x4A][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapKeyText = 0x4A,
    /// Kind tag of entry `i`'s value. `[0x1F][0x4B][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapValueKind = 0x4B,
    /// Entry `i`'s value as `Int`. `[0x1F][0x4C][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapValueInt = 0x4C,
    /// Entry `i`'s value as `Float`. `[0x1F][0x4D][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapValueFloat = 0x4D,
    /// Entry `i`'s value as `Bool`. `[0x1F][0x4E][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapValueBool = 0x4E,
    /// Entry `i`'s value as `Text`. `[0x1F][0x4F][reg:dst][reg:outcome][reg:idx]`.
    ScriptOutcomeMapValueText = 0x4F,

    // Nested-collection marshaling: wrap a nested List/Map element in a fresh
    // outcome handle so the host marshaler recurses to arbitrary depth.
    /// List element `i` as a sub-outcome handle. `[0x1F][0x50][dst][outcome][idx]`.
    ScriptOutcomeListElemSub = 0x50,
    /// Map entry `i`'s key as a sub-outcome handle. `[0x1F][0x51][dst][outcome][idx]`.
    ScriptOutcomeMapKeySub = 0x51,
    /// Map entry `i`'s value as a sub-outcome handle. `[0x1F][0x52][dst][outcome][idx]`.
    ScriptOutcomeMapValueSub = 0x52,

    // Host↔script seeding of heap collections (build_value reconstruction).
    /// A host global as a `List`. `[0x1F][0x53][reg:dst][reg:name]`.
    ScriptGlobalList = 0x53,
    /// A host global as a `Map`. `[0x1F][0x54][reg:dst][reg:name]`.
    ScriptGlobalMap = 0x54,
    /// Script shares a `List` to the world/host. `[0x1F][0x55][reg:name][reg:value]`.
    ScriptSetList = 0x55,
    /// Script shares a `Map` to the world/host. `[0x1F][0x56][reg:name][reg:value]`.
    ScriptSetMap = 0x56,

    /// Compile + run a named entry (not `main`): host calls a script function.
    /// `[0x1F][0x57][reg:dst][reg:engine][reg:source][reg:fn_name]`.
    ScriptEngineCall = 0x57,
    /// FIELD-ACCESS-BYNAME-1 (task #42): runtime-resolved field READ.
    /// Stream operands: dst:reg, obj:reg, name:varint(StringId).
    /// Resolves the field POSITION against the receiver's RUNTIME
    /// TypeDescriptor by comparing field-name STRINGS — the sound
    /// replacement for codegen's global most-fields index GUESS when
    /// the static type is unknown (D2 read 40 bytes into a 16-byte
    /// BigInt via a guessed index).  Emission lands in phase 2; a
    /// resolution miss is a LOUD panic naming type+field.
    GetFieldNamed = 0x03,
    /// FIELD-ACCESS-BYNAME-1: runtime-resolved field WRITE.
    /// Stream operands: obj:reg, name:varint(StringId), value:reg.
    SetFieldNamed = 0x04,
    /// Named entry call with positional args from a list.
    /// `[0x1F][0x58][reg:dst][reg:engine][reg:source][reg:fn_name][reg:args]`.
    ScriptEngineCallArgs = 0x58,

    // Zero-copy interop tier: a persistent linked session (shared heap).
    /// Merge two scripts + open a session. `[0x1F][0x59][dst][engine][srcA][srcB]`.
    ScriptEngineLink2 = 0x59,
    /// Run a named fn on a session. `[0x1F][0x5A][reg:dst][reg:session][reg:fn]`.
    ScriptSessionCall = 0x5A,
    /// Free a session handle. `[0x1F][0x5B][reg:session]`.
    ScriptSessionFree = 0x5B,
    /// Merge N scripts (a list of sources) into a session.
    /// `[0x1F][0x5C][reg:dst][reg:engine][reg:sources]`.
    ScriptEngineLink = 0x5C,
    /// The engine's most-recent-run captured stdout. `[0x1F][0x5D][dst][engine]`.
    ScriptEngineStdout = 0x5D,
    /// The engine's most-recent link/link2 error message. `[0x1F][0x5E][dst][engine]`.
    ScriptEngineLastError = 0x5E,
    /// The engine's most-recent failure kind code. `[0x1F][0x5F][dst][engine]`.
    ScriptEngineLastErrorKind = 0x5F,
    /// Host: set ANY value (List/Map/nested/scalar) as a global.
    /// `[0x1F][0x60][reg:engine][reg:name][reg:value]`.
    ScriptEngineSetGlobalValue = 0x60,
    /// Stop execution immediately without unwinding.
    Trap = 0x61,
    /// Break into a debugger.
    DebugTrap = 0x62,
    /// Require a true condition at this point.
    Assume = 0x63,
    /// Hint a future data read.
    PrefetchRead = 0x64,
    /// Hint a future data write.
    PrefetchWrite = 0x65,
    /// Equal-width scalar reinterpretation: dst, src, source and destination declarations.
    ScalarBitcast = 0x66,
    /// Decimal exponential with one declared floating operand.
    Exp10 = 0x67,
    /// IEEE remainder and signed low quotient bits for a common floating type.
    RemQuo = 0x68,
    /// Declared checked or saturating arithmetic: op, dst, lhs, rhs, TypeRef.
    BoundedInteger = 0x69,
    /// Write a Text string to stderr: `[0x1F][0x6a][reg:text]`.
    WriteStderr = 0x6a,
    /// Enforce negative context exclusion (`using [!Context]`): `[0x1F][0x6b][ctx_type:varint][func_name:varint]`.
    CtxCheckNegative = 0x6b,
    /// Allocate or materialize declared zeroed/uninit storage: `[0x1F][0x6c][dst:reg][zeroed:u8][type_ref]`.
    InitMemory = 0x6c,

    /// Discard the pending exception according to its issuer and write Unit to dst.
    DiscardException = 0x13,
    /// Forward the pending exception with its original ownership.
    RethrowException = 0x14,
}

impl ExtendedSubOpcode {
    /// The selected script operation fixes its input-register count and scalar or Text result.
    /// Opaque handles and polymorphic script values require their own declarations.
    pub(crate) fn script_value_signature(self) -> Option<(usize, crate::types::TypeId)> {
        use crate::types::TypeId;
        Some(match self {
            Self::ScriptOutcomeKind | Self::ScriptOutcomeAsInt | Self::ScriptGlobalKind
                | Self::ScriptGlobalInt | Self::ScriptOutcomeListLen | Self::ScriptOutcomeMapLen
                | Self::ScriptEngineLastErrorKind => (1, TypeId::INT),
            Self::ScriptOutcomeIsOk | Self::ScriptOutcomeAsBool | Self::ScriptGlobalBool => (1, TypeId::BOOL),
            Self::ScriptOutcomeAsFloat | Self::ScriptGlobalFloat => (1, TypeId::FLOAT),
            Self::ScriptOutcomeAsText | Self::ScriptOutcomeError | Self::ScriptOutcomeStdout
                | Self::ScriptGlobalText | Self::ScriptEngineStdout | Self::ScriptEngineLastError => (1, TypeId::TEXT),
            Self::ScriptHostCallInt | Self::ScriptOutcomeListElemKind
                | Self::ScriptOutcomeListElemInt | Self::ScriptOutcomeMapKeyKind
                | Self::ScriptOutcomeMapKeyInt | Self::ScriptOutcomeMapValueKind
                | Self::ScriptOutcomeMapValueInt => (2, TypeId::INT),
            Self::ScriptOutcomeListElemBool | Self::ScriptOutcomeMapKeyBool
                | Self::ScriptOutcomeMapValueBool => (2, TypeId::BOOL),
            Self::ScriptOutcomeListElemFloat | Self::ScriptOutcomeMapKeyFloat
                | Self::ScriptOutcomeMapValueFloat => (2, TypeId::FLOAT),
            Self::ScriptOutcomeListElemText | Self::ScriptOutcomeMapKeyText
                | Self::ScriptOutcomeMapValueText => (2, TypeId::TEXT),
            _ => return None,
        })
    }

    /// Creates an extension sub-opcode from a byte, or `None` if the byte
    /// is not a known sub-op.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x00 => Some(Self::Reserved),
            0x01 => Some(Self::MakeVariantTyped),
            0x02 => Some(Self::SetCallWitness),
            0x05 => Some(Self::TypeLayout),
            0x1a => Some(Self::LocalStorage),
            0x1b => Some(Self::StaticSlotRef),
            0x1c => Some(Self::ProgramStaticGet),
            0x1d => Some(Self::ProgramStaticSet),
            0x1e => Some(Self::ProvideContextMethods),
            0x1f => Some(Self::CallContextMethod),
            0x06 => Some(Self::TypeResource),
            0x07 => Some(Self::NewClosureTyped),
            0x08 => Some(Self::NewClosureWitnessed),
            0x09 => Some(Self::DropTyped),
            0x0a => Some(Self::BindMethodReceiver),
            0x15 => Some(Self::BindProtocolReceiver),
            0x0b => Some(Self::TargetHasAtomic),
            0x0c => Some(Self::TargetHasFeature),
            0x0d => Some(Self::TypeIdentity),
            0x0e => Some(Self::TypeInspect),
            0x12 => Some(Self::RetainCopy),
            0x13 => Some(Self::DiscardException),
            0x14 => Some(Self::RethrowException),
            0x0f => Some(Self::CloneTyped),
            0x66 => Some(Self::ScalarBitcast),
            0x67 => Some(Self::Exp10),
            0x68 => Some(Self::RemQuo),
            0x69 => Some(Self::BoundedInteger),
            0x10 => Some(Self::ProcessExit),
            0x11 => Some(Self::PanicValue),
            0x16 => Some(Self::PanicAt),
            0x17 => Some(Self::TakePanic),
            0x18 => Some(Self::CallClosureTyped),
            0x19 => Some(Self::SpawnWitnessed),
            0x20 => Some(Self::ScriptEngineNew),
            0x21 => Some(Self::ScriptEngineFree),
            0x22 => Some(Self::ScriptEngineEval),
            0x23 => Some(Self::ScriptOutcomeIsOk),
            0x24 => Some(Self::ScriptOutcomeKind),
            0x25 => Some(Self::ScriptOutcomeAsInt),
            0x26 => Some(Self::ScriptOutcomeAsFloat),
            0x27 => Some(Self::ScriptOutcomeAsBool),
            0x28 => Some(Self::ScriptOutcomeFree),
            0x29 => Some(Self::ScriptOutcomeAsText),
            0x2A => Some(Self::ScriptOutcomeError),
            0x2B => Some(Self::ScriptOutcomeStdout),
            0x2C => Some(Self::ScriptEngineNewSandboxed),
            0x2D => Some(Self::ScriptEngineSetGlobalInt),
            0x2E => Some(Self::ScriptEngineSetGlobalText),
            0x2F => Some(Self::ScriptGlobalKind),
            0x30 => Some(Self::ScriptGlobalInt),
            0x31 => Some(Self::ScriptGlobalText),
            0x32 => Some(Self::ScriptEngineRegister),
            0x33 => Some(Self::ScriptHostCallInt),
            0x34 => Some(Self::ScriptWorldNew),
            0x35 => Some(Self::ScriptWorldEval),
            0x36 => Some(Self::ScriptWorldFree),
            0x37 => Some(Self::ScriptSetInt),
            0x38 => Some(Self::ScriptSetText),
            0x39 => Some(Self::ScriptEngineSetGlobalBool),
            0x3A => Some(Self::ScriptEngineSetGlobalFloat),
            0x3B => Some(Self::ScriptGlobalBool),
            0x3C => Some(Self::ScriptGlobalFloat),
            0x3D => Some(Self::ScriptSetBool),
            0x3E => Some(Self::ScriptSetFloat),
            0x3F => Some(Self::ScriptOutcomeListLen),
            0x40 => Some(Self::ScriptOutcomeListElemKind),
            0x41 => Some(Self::ScriptOutcomeListElemInt),
            0x42 => Some(Self::ScriptOutcomeListElemFloat),
            0x43 => Some(Self::ScriptOutcomeListElemBool),
            0x44 => Some(Self::ScriptOutcomeListElemText),
            0x45 => Some(Self::ScriptOutcomeMapLen),
            0x46 => Some(Self::ScriptOutcomeMapKeyKind),
            0x47 => Some(Self::ScriptOutcomeMapKeyInt),
            0x48 => Some(Self::ScriptOutcomeMapKeyFloat),
            0x49 => Some(Self::ScriptOutcomeMapKeyBool),
            0x4A => Some(Self::ScriptOutcomeMapKeyText),
            0x4B => Some(Self::ScriptOutcomeMapValueKind),
            0x4C => Some(Self::ScriptOutcomeMapValueInt),
            0x4D => Some(Self::ScriptOutcomeMapValueFloat),
            0x4E => Some(Self::ScriptOutcomeMapValueBool),
            0x4F => Some(Self::ScriptOutcomeMapValueText),
            0x50 => Some(Self::ScriptOutcomeListElemSub),
            0x51 => Some(Self::ScriptOutcomeMapKeySub),
            0x52 => Some(Self::ScriptOutcomeMapValueSub),
            0x53 => Some(Self::ScriptGlobalList),
            0x54 => Some(Self::ScriptGlobalMap),
            0x55 => Some(Self::ScriptSetList),
            0x56 => Some(Self::ScriptSetMap),
            0x57 => Some(Self::ScriptEngineCall),
            0x03 => Some(Self::GetFieldNamed),
            0x04 => Some(Self::SetFieldNamed),
            0x58 => Some(Self::ScriptEngineCallArgs),
            0x59 => Some(Self::ScriptEngineLink2),
            0x5A => Some(Self::ScriptSessionCall),
            0x5B => Some(Self::ScriptSessionFree),
            0x5C => Some(Self::ScriptEngineLink),
            0x5D => Some(Self::ScriptEngineStdout),
            0x5E => Some(Self::ScriptEngineLastError),
            0x5F => Some(Self::ScriptEngineLastErrorKind),
            0x60 => Some(Self::ScriptEngineSetGlobalValue),
            0x61 => Some(Self::Trap),
            0x62 => Some(Self::DebugTrap),
            0x63 => Some(Self::Assume),
            0x64 => Some(Self::PrefetchRead),
            0x65 => Some(Self::PrefetchWrite),
            0x6a => Some(Self::WriteStderr),
            0x6b => Some(Self::CtxCheckNegative),
            0x6c => Some(Self::InitMemory),

            _ => None,
        }
    }

    /// Returns the byte value of this extension sub-opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns the mnemonic string for this extension sub-opcode.
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::Reserved => "EXT_RESERVED",
            Self::MakeVariantTyped => "EXT_MAKE_VARIANT_TYPED",
            Self::SetCallWitness => "EXT_SET_CALL_WITNESS",
            Self::TypeLayout => "EXT_TYPE_LAYOUT",
            Self::LocalStorage => "EXT_LOCAL_STORAGE",
            Self::StaticSlotRef => "EXT_STATIC_SLOT_REF",
            Self::ProgramStaticGet => "EXT_PROGRAM_STATIC_GET",
            Self::ProgramStaticSet => "EXT_PROGRAM_STATIC_SET",
            Self::ProvideContextMethods => "EXT_PROVIDE_CONTEXT_METHODS",
            Self::CallContextMethod => "EXT_CALL_CONTEXT_METHOD",
            Self::TypeResource => "EXT_TYPE_RESOURCE",
            Self::NewClosureTyped => "EXT_NEW_CLOSURE_TYPED",
            Self::NewClosureWitnessed => "EXT_NEW_CLOSURE_WITNESSED",
            Self::DropTyped => "EXT_DROP_TYPED",
            Self::BindMethodReceiver => "EXT_BIND_METHOD_RECEIVER",
            Self::BindProtocolReceiver => "EXT_BIND_PROTOCOL_RECEIVER",
            Self::TargetHasAtomic => "EXT_TARGET_HAS_ATOMIC",
            Self::TargetHasFeature => "EXT_TARGET_HAS_FEATURE",
            Self::TypeIdentity => "EXT_TYPE_IDENTITY",
            Self::TypeInspect => "EXT_TYPE_INSPECT",
            Self::RetainCopy => "EXT_RETAIN_COPY",
            Self::DiscardException => "EXT_DISCARD_EXCEPTION",
            Self::RethrowException => "EXT_RETHROW_EXCEPTION",
            Self::CloneTyped => "EXT_CLONE_TYPED",
            Self::ScalarBitcast => "EXT_SCALAR_BITCAST",
            Self::Exp10 => "EXT_EXP10",
            Self::RemQuo => "EXT_REMQUO",
            Self::BoundedInteger => "EXT_BOUNDED_INTEGER",
            Self::GetFieldNamed => "EXT_GET_FIELD_NAMED",
            Self::SetFieldNamed => "EXT_SET_FIELD_NAMED",
            Self::ProcessExit => "EXT_PROCESS_EXIT",
            Self::WriteStderr => "EXT_WRITE_STDERR",
            Self::CtxCheckNegative => "EXT_CTX_CHECK_NEGATIVE",
            Self::InitMemory => "EXT_INIT_MEMORY",
            Self::Trap => "EXT_TRAP",
            Self::DebugTrap => "EXT_DEBUGTRAP",
            Self::Assume => "EXT_ASSUME",
            Self::PrefetchRead => "EXT_PREFETCH_READ",
            Self::PrefetchWrite => "EXT_PREFETCH_WRITE",

            Self::PanicValue => "EXT_PANIC_VALUE",
            Self::PanicAt => "EXT_PANIC_AT",
            Self::TakePanic => "EXT_TAKE_PANIC",
            Self::CallClosureTyped => "EXT_CALL_CLOSURE_TYPED",
            Self::SpawnWitnessed => "EXT_SPAWN_WITNESSED",
            Self::ScriptEngineNew => "EXT_SCRIPT_ENGINE_NEW",
            Self::ScriptEngineFree => "EXT_SCRIPT_ENGINE_FREE",
            Self::ScriptEngineEval => "EXT_SCRIPT_ENGINE_EVAL",
            Self::ScriptOutcomeIsOk => "EXT_SCRIPT_OUTCOME_IS_OK",
            Self::ScriptOutcomeKind => "EXT_SCRIPT_OUTCOME_KIND",
            Self::ScriptOutcomeAsInt => "EXT_SCRIPT_OUTCOME_AS_INT",
            Self::ScriptOutcomeAsFloat => "EXT_SCRIPT_OUTCOME_AS_FLOAT",
            Self::ScriptOutcomeAsBool => "EXT_SCRIPT_OUTCOME_AS_BOOL",
            Self::ScriptOutcomeFree => "EXT_SCRIPT_OUTCOME_FREE",
            Self::ScriptOutcomeAsText => "EXT_SCRIPT_OUTCOME_AS_TEXT",
            Self::ScriptOutcomeError => "EXT_SCRIPT_OUTCOME_ERROR",
            Self::ScriptOutcomeStdout => "EXT_SCRIPT_OUTCOME_STDOUT",
            Self::ScriptEngineNewSandboxed => "EXT_SCRIPT_ENGINE_NEW_SANDBOXED",
            Self::ScriptEngineSetGlobalInt => "EXT_SCRIPT_ENGINE_SET_GLOBAL_INT",
            Self::ScriptEngineSetGlobalText => "EXT_SCRIPT_ENGINE_SET_GLOBAL_TEXT",
            Self::ScriptGlobalKind => "EXT_SCRIPT_GLOBAL_KIND",
            Self::ScriptGlobalInt => "EXT_SCRIPT_GLOBAL_INT",
            Self::ScriptGlobalText => "EXT_SCRIPT_GLOBAL_TEXT",
            Self::ScriptEngineRegister => "EXT_SCRIPT_ENGINE_REGISTER",
            Self::ScriptHostCallInt => "EXT_SCRIPT_HOST_CALL_INT",
            Self::ScriptWorldNew => "EXT_SCRIPT_WORLD_NEW",
            Self::ScriptWorldEval => "EXT_SCRIPT_WORLD_EVAL",
            Self::ScriptWorldFree => "EXT_SCRIPT_WORLD_FREE",
            Self::ScriptSetInt => "EXT_SCRIPT_SET_INT",
            Self::ScriptSetText => "EXT_SCRIPT_SET_TEXT",
            Self::ScriptEngineSetGlobalBool => "EXT_SCRIPT_ENGINE_SET_GLOBAL_BOOL",
            Self::ScriptEngineSetGlobalFloat => "EXT_SCRIPT_ENGINE_SET_GLOBAL_FLOAT",
            Self::ScriptGlobalBool => "EXT_SCRIPT_GLOBAL_BOOL",
            Self::ScriptGlobalFloat => "EXT_SCRIPT_GLOBAL_FLOAT",
            Self::ScriptSetBool => "EXT_SCRIPT_SET_BOOL",
            Self::ScriptSetFloat => "EXT_SCRIPT_SET_FLOAT",
            Self::ScriptOutcomeListLen => "EXT_SCRIPT_OUTCOME_LIST_LEN",
            Self::ScriptOutcomeListElemKind => "EXT_SCRIPT_OUTCOME_LIST_ELEM_KIND",
            Self::ScriptOutcomeListElemInt => "EXT_SCRIPT_OUTCOME_LIST_ELEM_INT",
            Self::ScriptOutcomeListElemFloat => "EXT_SCRIPT_OUTCOME_LIST_ELEM_FLOAT",
            Self::ScriptOutcomeListElemBool => "EXT_SCRIPT_OUTCOME_LIST_ELEM_BOOL",
            Self::ScriptOutcomeListElemText => "EXT_SCRIPT_OUTCOME_LIST_ELEM_TEXT",
            Self::ScriptOutcomeMapLen => "EXT_SCRIPT_OUTCOME_MAP_LEN",
            Self::ScriptOutcomeMapKeyKind => "EXT_SCRIPT_OUTCOME_MAP_KEY_KIND",
            Self::ScriptOutcomeMapKeyInt => "EXT_SCRIPT_OUTCOME_MAP_KEY_INT",
            Self::ScriptOutcomeMapKeyFloat => "EXT_SCRIPT_OUTCOME_MAP_KEY_FLOAT",
            Self::ScriptOutcomeMapKeyBool => "EXT_SCRIPT_OUTCOME_MAP_KEY_BOOL",
            Self::ScriptOutcomeMapKeyText => "EXT_SCRIPT_OUTCOME_MAP_KEY_TEXT",
            Self::ScriptOutcomeMapValueKind => "EXT_SCRIPT_OUTCOME_MAP_VALUE_KIND",
            Self::ScriptOutcomeMapValueInt => "EXT_SCRIPT_OUTCOME_MAP_VALUE_INT",
            Self::ScriptOutcomeMapValueFloat => "EXT_SCRIPT_OUTCOME_MAP_VALUE_FLOAT",
            Self::ScriptOutcomeMapValueBool => "EXT_SCRIPT_OUTCOME_MAP_VALUE_BOOL",
            Self::ScriptOutcomeMapValueText => "EXT_SCRIPT_OUTCOME_MAP_VALUE_TEXT",
            Self::ScriptOutcomeListElemSub => "EXT_SCRIPT_OUTCOME_LIST_ELEM_SUB",
            Self::ScriptOutcomeMapKeySub => "EXT_SCRIPT_OUTCOME_MAP_KEY_SUB",
            Self::ScriptOutcomeMapValueSub => "EXT_SCRIPT_OUTCOME_MAP_VALUE_SUB",
            Self::ScriptGlobalList => "EXT_SCRIPT_GLOBAL_LIST",
            Self::ScriptGlobalMap => "EXT_SCRIPT_GLOBAL_MAP",
            Self::ScriptSetList => "EXT_SCRIPT_SET_LIST",
            Self::ScriptSetMap => "EXT_SCRIPT_SET_MAP",
            Self::ScriptEngineCall => "EXT_SCRIPT_ENGINE_CALL",
            Self::ScriptEngineCallArgs => "EXT_SCRIPT_ENGINE_CALL_ARGS",
            Self::ScriptEngineLink2 => "EXT_SCRIPT_ENGINE_LINK2",
            Self::ScriptSessionCall => "EXT_SCRIPT_SESSION_CALL",
            Self::ScriptSessionFree => "EXT_SCRIPT_SESSION_FREE",
            Self::ScriptEngineLink => "EXT_SCRIPT_ENGINE_LINK",
            Self::ScriptEngineStdout => "EXT_SCRIPT_ENGINE_STDOUT",
            Self::ScriptEngineLastError => "EXT_SCRIPT_ENGINE_LAST_ERROR",
            Self::ScriptEngineLastErrorKind => "EXT_SCRIPT_ENGINE_LAST_ERROR_KIND",
            Self::ScriptEngineSetGlobalValue => "EXT_SCRIPT_ENGINE_SET_GLOBAL_VALUE",
        }
    }
}

impl Opcode {
    /// Returns the byte value of this opcode.
    pub fn to_byte(self) -> u8 {
        self as u8
    }

    /// Returns the mnemonic string for this opcode.
    pub fn mnemonic(self) -> &'static str {
        match self {
            // Data Movement (0x00-0x0F)
            Opcode::Mov => "MOV",
            Opcode::LoadK => "LOAD_K",
            Opcode::LoadI => "LOAD_I",
            Opcode::LoadF => "LOAD_F",
            Opcode::LoadTrue => "LOAD_TRUE",
            Opcode::LoadFalse => "LOAD_FALSE",
            Opcode::LoadUnit => "LOAD_UNIT",
            Opcode::LoadT => "LOAD_T",
            Opcode::LoadSmallI => "LOAD_SI",
            Opcode::LoadNil => "LOAD_NIL",
            Opcode::Nop => "NOP",
            Opcode::CvtIF => "CVT_IF",
            Opcode::CvtFI => "CVT_FI",
            Opcode::CvtIC => "CVT_IC",
            Opcode::CvtCI => "CVT_CI",
            Opcode::CvtBI => "CVT_BI",
            // Integer Arithmetic (0x10-0x1F)
            Opcode::AddI => "ADD_I",
            Opcode::SubI => "SUB_I",
            Opcode::MulI => "MUL_I",
            Opcode::DivI => "DIV_I",
            Opcode::ModI => "MOD_I",
            Opcode::NegI => "NEG_I",
            Opcode::AbsI => "ABS_I",
            Opcode::PowI => "POW_I",
            Opcode::Inc => "INC",
            Opcode::Dec => "DEC",
            Opcode::CvtToI => "CVT_TO_I",
            // Float Arithmetic (0x20-0x2F)
            Opcode::AddF => "ADD_F",
            Opcode::SubF => "SUB_F",
            Opcode::MulF => "MUL_F",
            Opcode::DivF => "DIV_F",
            Opcode::ModF => "MOD_F",
            Opcode::NegF => "NEG_F",
            Opcode::AbsF => "ABS_F",
            Opcode::PowF => "POW_F",
            Opcode::CvtToF => "CVT_TO_F",
            // Bitwise + Generic Arithmetic (0x30-0x3F)
            Opcode::Band => "BAND",
            Opcode::Bor => "BOR",
            Opcode::Bxor => "BXOR",
            Opcode::Bnot => "BNOT",
            Opcode::Shl => "SHL",
            Opcode::Shr => "SHR",
            Opcode::Ushr => "USHR",
            Opcode::AddG => "ADD_G",
            Opcode::SubG => "SUB_G",
            Opcode::MulG => "MUL_G",
            Opcode::DivG => "DIV_G",
            // Comparison (0x40-0x4F)
            Opcode::EqI => "EQ_I",
            Opcode::NeI => "NE_I",
            Opcode::LtI => "LT_I",
            Opcode::LeI => "LE_I",
            Opcode::GtI => "GT_I",
            Opcode::GeI => "GE_I",
            Opcode::EqF => "EQ_F",
            Opcode::NeF => "NE_F",
            Opcode::LtF => "LT_F",
            Opcode::LeF => "LE_F",
            Opcode::GtF => "GT_F",
            Opcode::GeF => "GE_F",
            Opcode::EqG => "EQ_G",
            Opcode::CmpG => "CMP_G",
            Opcode::EqRef => "EQ_REF",
            Opcode::CmpExtended => "CMP_EXTENDED",
            // Control Flow (0x50-0x5F)
            Opcode::Jmp => "JMP",
            Opcode::JmpIf => "JMP_IF",
            Opcode::JmpNot => "JMP_NOT",
            Opcode::JmpEq => "JMP_EQ",
            Opcode::JmpNe => "JMP_NE",
            Opcode::JmpLt => "JMP_LT",
            Opcode::JmpLe => "JMP_LE",
            Opcode::JmpGt => "JMP_GT",
            Opcode::JmpGe => "JMP_GE",
            Opcode::Ret => "RET",
            Opcode::RetV => "RET_V",
            Opcode::Call => "CALL",
            Opcode::TailCall => "TAIL_CALL",
            Opcode::CallM => "CALL_M",
            Opcode::CallClosure => "CALL_CLOSURE",
            Opcode::CallR => "CALL_R",
            // Memory + Collections (0x60-0x6F)
            Opcode::New => "NEW",
            Opcode::NewG => "NEW_G",
            Opcode::GetF => "GET_F",
            Opcode::SetF => "SET_F",
            Opcode::GetE => "GET_E",
            Opcode::SetE => "SET_E",
            Opcode::Len => "LEN",
            Opcode::NewArray => "NEW_ARRAY",
            Opcode::NewList => "NEW_LIST",
            Opcode::ListPush => "LIST_PUSH",
            Opcode::ListPop => "LIST_POP",
            Opcode::NewMap => "NEW_MAP",
            Opcode::MapGet => "MAP_GET",
            Opcode::MapSet => "MAP_SET",
            Opcode::MapContains => "MAP_CONTAINS",
            Opcode::Clone => "CLONE",
            // CBGR (0x70-0x7F)
            Opcode::Ref => "REF",
            Opcode::RefMut => "REF_MUT",
            Opcode::RefLocal => "REF_LOCAL",
            Opcode::RefObj => "REF_OBJ",
            Opcode::Deref => "DEREF",
            Opcode::DerefMut => "DEREF_MUT",
            Opcode::ChkRef => "CHK_REF",
            Opcode::RefCheckedMut => "REF_CHECKED_MUT",
            Opcode::RefChecked => "REF_CHECKED",
            Opcode::RefUnsafeMut => "REF_UNSAFE_MUT",
            Opcode::RefUnsafe => "REF_UNSAFE",
            Opcode::DropRef => "DROP_REF",
            Opcode::CbgrExtended => "CBGR_EXTENDED",
            Opcode::TextExtended => "TEXT_EXTENDED",
            // Generic + Variant (0x80-0x8F)
            Opcode::CallG => "CALL_G",
            Opcode::CallV => "CALL_V",
            Opcode::SizeOfG => "SIZE_OF_G",
            Opcode::AlignOfG => "ALIGN_OF_G",
            Opcode::Instantiate => "INSTANTIATE",
            Opcode::MakeVariant => "MAKE_VARIANT",
            Opcode::SetVariantData => "SET_VARIANT_DATA",
            Opcode::GetVariantData => "GET_VARIANT_DATA",
            Opcode::GetVariantDataRef => "GET_VARIANT_DATA_REF",
            Opcode::GetTag => "GET_TAG",
            Opcode::TypeOf => "TYPE_OF",
            Opcode::MakePi => "MAKE_PI",
            Opcode::MakeSigma => "MAKE_SIGMA",
            Opcode::MakeWitness => "MAKE_WITNESS",
            Opcode::NewClosure => "NEW_CLOSURE",
            // Pattern + Logic (0x90-0x9F)
            Opcode::IsVar => "IS_VAR",
            Opcode::AsVar => "AS_VAR",
            Opcode::Unpack => "UNPACK",
            Opcode::Pack => "PACK",
            Opcode::Switch => "SWITCH",
            Opcode::MatchGuard => "MATCH_GUARD",
            Opcode::And => "AND",
            Opcode::Or => "OR",
            Opcode::Xor => "XOR",
            Opcode::Not => "NOT",
            Opcode::IsType => "IS_TYPE",
            // Async + Nursery (0xA0-0xAF)
            Opcode::Spawn => "SPAWN",
            Opcode::Await => "AWAIT",
            Opcode::Yield => "YIELD",
            Opcode::Select => "SELECT",
            Opcode::Join => "JOIN",
            Opcode::FutureReady => "FUTURE_READY",
            Opcode::FutureGet => "FUTURE_GET",
            Opcode::AsyncNext => "ASYNC_NEXT",
            Opcode::NurseryInit => "NURSERY_INIT",
            Opcode::NurserySpawn => "NURSERY_SPAWN",
            Opcode::NurseryAwait => "NURSERY_AWAIT",
            Opcode::NurseryCancel => "NURSERY_CANCEL",
            Opcode::NurseryConfig => "NURSERY_CONFIG",
            Opcode::NurseryError => "NURSERY_ERROR",
            Opcode::AsyncYield => "ASYNC_YIELD",
            Opcode::AsyncAF => "ASYNC_AF",
            // Context + Meta (0xB0-0xBF)
            Opcode::CtxGet => "CTX_GET",
            Opcode::CtxProvide => "CTX_PROVIDE",
            Opcode::CtxEnd => "CTX_END",
            Opcode::PushContext => "PUSH_CONTEXT",
            Opcode::PopContext => "POP_CONTEXT",
            Opcode::Attenuate => "ATTENUATE",
            Opcode::HasCapability => "HAS_CAP",
            Opcode::RequireCapability => "REQ_CAP",
            Opcode::MetaEval => "META_EVAL",
            Opcode::MetaQuote => "META_QUOTE",
            Opcode::MetaSplice => "META_SPLICE",
            Opcode::MetaReflect => "META_REFLECT",
            Opcode::FfiExtended => "FFI_EXTENDED",
            Opcode::ArithExtended => "ARITH_EXTENDED",
            // Iterator + Generator + String + Set (0xC0-0xCF)
            Opcode::IterNew => "ITER_NEW",
            Opcode::IterNext => "ITER_NEXT",
            Opcode::GenCreate => "GEN_CREATE",
            Opcode::GenNext => "GEN_NEXT",
            Opcode::GenHasNext => "GEN_HAS_NEXT",
            Opcode::ToString => "TO_STRING",
            Opcode::Concat => "CONCAT",
            Opcode::NewSet => "NEW_SET",
            Opcode::SetInsert => "SET_INSERT",
            Opcode::SetContains => "SET_CONTAINS",
            Opcode::SetRemove => "SET_REMOVE",
            Opcode::CharToStr => "CHAR_TO_STR",
            Opcode::NewRange => "NEW_RANGE",
            Opcode::NewDeque => "NEW_DEQUE",
            // Exception + Debug (0xD0-0xDF)
            Opcode::Throw => "THROW",
            Opcode::TryBegin => "TRY_BEGIN",
            Opcode::TryEnd => "TRY_END",
            Opcode::GetException => "GET_EXCEPTION",
            Opcode::Spec => "SPEC",
            Opcode::Guard => "GUARD",
            Opcode::Assert => "ASSERT",
            Opcode::Panic => "PANIC",
            Opcode::Unreachable => "UNREACHABLE",
            Opcode::DebugPrint => "DEBUG_PRINT",
            Opcode::Requires => "REQUIRES",
            Opcode::Ensures => "ENSURES",
            Opcode::Invariant => "INVARIANT",
            Opcode::NewChannel => "NEW_CHANNEL",
            Opcode::CubicalExtended => "CUBICAL_EXTENDED",
            // System (V-LLSI) + Autodiff (0xE0-0xEF)
            Opcode::SyscallLinux => "SYSCALL_LINUX",
            Opcode::Mmap => "MMAP",
            Opcode::Munmap => "MUNMAP",
            Opcode::AtomicLoad => "ATOMIC_LOAD",
            Opcode::AtomicStore => "ATOMIC_STORE",
            Opcode::AtomicCas => "ATOMIC_CAS",
            Opcode::AtomicFence => "ATOMIC_FENCE",
            Opcode::IoSubmit => "IO_SUBMIT",
            Opcode::IoPoll => "IO_POLL",
            Opcode::TlsGet => "TLS_GET",
            Opcode::TlsSet => "TLS_SET",
            Opcode::GradBegin => "GRAD_BEGIN",
            Opcode::GradEnd => "GRAD_END",
            Opcode::GradCheckpoint => "GRAD_CHECKPOINT",
            Opcode::GradAccumulate => "GRAD_ACCUMULATE",
            Opcode::GradStop => "GRAD_STOP",
            // Tensor + GPU (0xF0-0xFF) — Phase 4: legacy
            // TensorNew/Binop/Unop/Matmul/Reduce/Reshape/Transpose/
            // Slice mnemonics deleted along with their Opcode bytes.
            Opcode::TimeExtended => "TIME_EXTENDED",
            Opcode::SysExtended => "SYS_EXTENDED",
            Opcode::MachExtended => "MACH_EXTENDED",
            Opcode::SyncExtended => "SYNC_EXTENDED",
            Opcode::GpuExtended => "GPU_EXTENDED",
            Opcode::GpuSync => "GPU_SYNC",
            Opcode::GpuMemcpy => "GPU_MEMCPY",
            Opcode::GpuAlloc => "GPU_ALLOC",
            Opcode::TensorExtended => "TENSOR_EXTENDED",
            Opcode::MlExtended => "ML_EXTENDED",
            Opcode::Extended => "EXTENDED",
            _ => "RESERVED",
        }
    }

    /// Returns true if this opcode is a jump/branch instruction.
    pub fn is_branch(self) -> bool {
        matches!(
            self,
            Opcode::Jmp
                | Opcode::JmpIf
                | Opcode::JmpNot
                | Opcode::JmpEq
                | Opcode::JmpNe
                | Opcode::JmpLt
                | Opcode::JmpLe
                | Opcode::JmpGt
                | Opcode::JmpGe
                | Opcode::Switch
        )
    }

    /// Returns true if this opcode is a return instruction.
    pub fn is_return(self) -> bool {
        matches!(self, Opcode::Ret | Opcode::RetV)
    }

    /// Returns true if this opcode is a call instruction.
    pub fn is_call(self) -> bool {
        matches!(
            self,
            Opcode::Call
                | Opcode::TailCall
                | Opcode::CallM
                | Opcode::CallClosure
                | Opcode::CallR
                | Opcode::CallG
                | Opcode::CallV
        )
    }

    /// Returns true if this opcode is a tensor operation.
    pub fn is_tensor(self) -> bool {
        // Tensor ops are now in 0xF0-0xFF range
        (0xF0..=0xFF).contains(&(self as u8))
    }

    /// Returns true if this opcode is a GPU operation.
    pub fn is_gpu(self) -> bool {
        matches!(
            self,
            Opcode::GpuExtended | Opcode::GpuSync | Opcode::GpuMemcpy | Opcode::GpuAlloc
        )
    }

    /// Returns true if this opcode is a system/V-LLSI operation.
    pub fn is_system(self) -> bool {
        matches!(
            self,
            Opcode::SyscallLinux
                | Opcode::Mmap
                | Opcode::Munmap
                | Opcode::AtomicLoad
                | Opcode::AtomicStore
                | Opcode::AtomicCas
                | Opcode::AtomicFence
                | Opcode::IoSubmit
                | Opcode::IoPoll
                | Opcode::TlsGet
                | Opcode::TlsSet
        )
    }
}

/// Declaration layout property evaluated after generic substitution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum LayoutProperty {
    /// Declared byte size.
    Size = 0,
    /// Declared byte alignment.
    Alignment = 1,
    /// Aligned element stride.
    Stride = 2,
    /// Whether a declared scalar is a signed integer or floating-point type.
    IsSigned = 3,
    /// Declared storage size in bits.
    Bits = 4,
    /// Packed-array scalar format, or zero for elements held in ordinary Value slots.
    PackedArrayFormat = 5,
    /// Primitive scalar behind an addressed place, or Unit for non-scalar storage.
    NativeScalarType = 6,
}

impl LayoutProperty {
    /// Decode the canonical wire discriminant; unknown queries are rejected.
    pub fn from_byte(value: u8) -> Option<Self> {
        match value { 0 => Some(Self::Size), 1 => Some(Self::Alignment), 2 => Some(Self::Stride),
            3 => Some(Self::IsSigned), 4 => Some(Self::Bits), 5 => Some(Self::PackedArrayFormat),
            6 => Some(Self::NativeScalarType), _ => None }
    }
}

/// Declaration inspection evaluated after generic substitution.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum TypeInspection {
    /// Diagnostic name of the complete type, never a cast authority.
    Name = 0,
    /// Whether the selected destruction plan performs cleanup.
    NeedsDrop = 1,
    /// Finite lower bound of the resolved numeric scalar.
    Min = 2,
    /// Finite upper bound of the resolved numeric scalar.
    Max = 3,
}

impl TypeInspection {
    /// Decode the wire query, refusing unsupported values.
    pub fn from_byte(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::Name),
            1 => Some(Self::NeedsDrop),
            2 => Some(Self::Min),
            3 => Some(Self::Max),
            _ => None,
        }
    }
}

/// Access to the one declared language value in a Heap allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HeapSlotAction {
    /// Initialize vacant storage by transferring the source register's value.
    Init(Reg),
    /// Transfer the stored value and vacate the slot.
    Take,
    /// Issue a reference tied to the live allocation.
    Borrow {
        /// Request exclusive write access when true, or a shared read when false.
        mutable: bool
    },
    /// Return true after releasing the stored callback, or false with its owner intact.
    TryReleaseCallable,
    /// Vacate the slot and destroy its value with the allocating type's glue.
    Drop,
    /// Transfer a value to fresh Shared storage and create its two counts.
    SharedInit(Reg),
    /// Transfer the last strong owner's payload out of Shared storage.
    SharedTake,
    /// Release the last strong owner's payload with its issuing declaration.
    SharedDrop,
}

impl HeapSlotAction {
    /// Shared actions own a payload following two separately managed counters.
    pub fn is_shared(self) -> bool {
        matches!(self, Self::SharedInit(_) | Self::SharedTake | Self::SharedDrop)
    }

    /// Register whose value moves into this allocation, if this is an initializer.
    pub fn initializer(self) -> Option<Reg> {
        match self {
            Self::Init(value) | Self::SharedInit(value) => Some(value),
            _ => None,
        }
    }
}

/// A checked result is Maybe<T>. Saturating operations return T directly.
/// The operation and the declared T travel together through specialization.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[repr(u8)]
pub enum BoundedIntegerOp {
    /// Checked addition.
    CheckedAdd = 0,
    /// Checked subtraction.
    CheckedSub = 1,
    /// Checked multiplication.
    CheckedMul = 2,
    /// Saturating addition.
    SaturatingAdd = 3,
    /// Saturating subtraction.
    SaturatingSub = 4,
    /// Saturating multiplication.
    SaturatingMul = 5,
}

impl BoundedIntegerOp {
    /// Decode only published operations.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::CheckedAdd),
            1 => Some(Self::CheckedSub),
            2 => Some(Self::CheckedMul),
            3 => Some(Self::SaturatingAdd),
            4 => Some(Self::SaturatingSub),
            5 => Some(Self::SaturatingMul),
            _ => None,
        }
    }

    /// True when the result wraps a payload in Maybe.
    pub fn checked(self) -> bool {
        matches!(self, Self::CheckedAdd | Self::CheckedSub | Self::CheckedMul)
    }
}
/// Full instruction with opcode and operands.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Instruction {    // ========================================================================
    // Data Movement
    // ========================================================================
    /// Move: `dst = src`
    Mov {
        /// Destination register.
        dst: Reg,
        /// Source register.
        src: Reg,
    },
    /// Load constant: `dst = const_pool[id]`
    LoadK {
        /// Destination register.
        dst: Reg,
        /// Index into the constant pool.
        const_id: u32,
    },
    /// Load immediate integer.
    LoadI {
        /// Destination register.
        dst: Reg,
        /// Integer value to load.
        value: i64,
    },
    /// Load immediate float.
    LoadF {
        /// Destination register.
        dst: Reg,
        /// Float value to load.
        value: f64,
    },
    /// Load boolean true.
    LoadTrue {
        /// Destination register.
        dst: Reg,
    },
    /// Load boolean false.
    LoadFalse {
        /// Destination register.
        dst: Reg,
    },
    /// Load unit value.
    LoadUnit {
        /// Destination register.
        dst: Reg,
    },
    /// Compute 10 raised to the declared floating input.
    Exp10 {
        /// Result with the input precision.
        dst: Reg,
        /// Floating input.
        src: Reg,
        /// Binary32 or binary64 after witness substitution.
        type_ref: TypeRef,
    },
    /// Produce the nearest-even remainder and the signed low seven quotient bits.
    RemQuo {
        /// Pair (T, Int).
        dst: Reg,
        /// Dividend.
        a: Reg,
        /// Divisor.
        b: Reg,
        /// Common floating declaration of both operands.
        type_ref: TypeRef,
    },
    /// Reinterpret a scalar after substituting both declarations in the same scope.
    ScalarBitcast {
        /// Destination register.
        dst: Reg,
        /// Input register, read before publication.
        src: Reg,
        /// Declaration of the source operand.
        source: TypeRef,
        /// Declaration of the resulting scalar.
        target: TypeRef,
    },
    /// Materialize zeroed or uninitialized storage according to the declared type.
    InitMemory {
        /// Destination register.
        dst: Reg,
        /// Full declared storage type, substituted by frame witness or monomorphizer.
        type_ref: TypeRef,
        /// True for `zeroed`, false for `uninit`.
        zeroed: bool,
    },
    /// Load type reference.
    LoadT {
        /// Destination register.
        dst: Reg,
        /// Type reference to load.
        type_ref: TypeRef,
    },
    /// Checked compact identity of the complete declaration-owned type.
    TypeIdentity {
        /// Destination UInt64 register.
        dst: Reg,
        /// Full type, substituted by the current frame or monomorphizer.
        type_ref: TypeRef,
    },
    /// Inspect the complete declaration after frame or monomorphizer substitution.
    TypeInspect {
        /// Destination Text or Bool register, as selected by the query.
        dst: Reg,
        /// Full declaration-owned type.
        type_ref: TypeRef,
        /// The requested semantic information.
        query: TypeInspection,
    },
    /// Query a declared type layout without erasing generic parameter identity.
    TypeLayout {
        /// Destination integer register.
        dst: Reg,
        /// Full type identity, substituted by the current frame or monomorphizer.
        type_ref: TypeRef,
        /// The requested layout property.
        property: LayoutProperty,
    },
    /// Declare the source type of a stable address-taken local without changing its value.
    LocalStorage {
        /// Register reserved for this source binding.
        local: Reg,
        /// Source declaration, substituted during specialization.
        type_ref: TypeRef,
    },
    /// Borrow the same persistent slot that ordinary TLS reads and writes select.
    StaticSlotRef {
        /// Destination managed reference.
        dst: Reg,
        /// Declaration-owned slot, remapped when importing its archive.
        slot: u16,
        /// Type stored by the declaration's initializer.
        type_ref: TypeRef,
        /// Explicitly thread-local declarations use the current execution context.
        thread_local: bool,
        /// Whether the source borrow permits writing this slot.
        mutable: bool,
    },
    /// Read the word retained by a program-owned declaration.
    ProgramStaticGet {
        /// Destination register.
        dst: Reg,
        /// Declaring slot, relocated on archive import.
        slot: u16,
    },
    /// Install a word in a program-owned declaration.
    ProgramStaticSet {
        /// Declaring slot, relocated on archive import.
        slot: u16,
        /// Source register.
        value: Reg,
    },
    /// Query resource discipline from exact declarations and generic witnesses.
    /// Returns the ResourceDiscipline wire value; Unknown grants no permission.
    TypeResource {
        /// Destination integer register.
        dst: Reg,
        /// Declaration-owned type, substituted by the frame or monomorphizer.
        type_ref: TypeRef,
    },
    /// Query atomic storage support after substituting the exact type witness.
    TargetHasAtomic {
        /// Destination Bool register.
        dst: Reg,
        /// Exact operand type; aliases preserve their declaration identity.
        type_ref: TypeRef,
    },
    /// Query the configured target's enabled CPU features.
    TargetHasFeature {
        /// Destination Bool register.
        dst: Reg,
        /// Text containing an LLVM CPU feature name.
        feature: Reg,
    },
    /// Load small immediate (-64..63).
    LoadSmallI {
        /// Destination register.
        dst: Reg,
        /// Small integer value (-64..63).
        value: i8,
    },

    // ========================================================================
    // Type Conversions
    // ========================================================================
    /// Convert Int to Float: `dst = src as Float`
    CvtIF {
        /// Destination register.
        dst: Reg,
        /// Source register (Int value).
        src: Reg,
    },
    /// Convert Float to Int: `dst = src as Int` with rounding mode
    CvtFI {
        /// Conversion mode: 0=trunc, 1=floor, 2=ceil, 3=round
        mode: FloatToIntMode,
        /// Destination register.
        dst: Reg,
        /// Source register (Float value).
        src: Reg,
    },
    /// Convert Int to Char: `dst = src as Char`
    /// Runtime validation: 0 <= src <= 0x10FFFF, not surrogate
    CvtIC {
        /// Destination register.
        dst: Reg,
        /// Source register (Int value).
        src: Reg,
    },
    /// Convert Char to Int: `dst = src as Int`
    /// Returns Unicode codepoint (0 to 0x10FFFF)
    CvtCI {
        /// Destination register.
        dst: Reg,
        /// Source register (Char value).
        src: Reg,
    },
    /// Convert Bool to Int: `dst = src as Int`
    /// false → 0, true → 1
    CvtBI {
        /// Destination register.
        dst: Reg,
        /// Source register (Bool value).
        src: Reg,
    },

    /// Dynamic Convert to Int: runtime type dispatch
    /// Checks source type and converts appropriately:
    /// - Float → truncate to Int
    /// - Bool → 0 or 1
    /// - Char (stored as Int) → identity
    /// - Int → identity
    CvtToI {
        /// Destination register.
        dst: Reg,
        /// Source register (any numeric type).
        src: Reg,
    },

    /// Dynamic Convert to Float: runtime type dispatch
    /// Checks source type and converts appropriately:
    /// - Int → Float
    /// - Float → identity
    CvtToF {
        /// Destination register.
        dst: Reg,
        /// Source register (Int or Float).
        src: Reg,
    },

    // ========================================================================
    // Arithmetic
    // ========================================================================
    /// Integer arithmetic: `dst = a op b`
    BinaryI {
        /// Binary integer operation type.
        op: BinaryIntOp,
        /// Destination register.
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
    },
    /// Float arithmetic: `dst = a op b`
    BinaryF {
        /// Binary float operation type.
        op: BinaryFloatOp,
        /// Destination register.
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
    },
    /// Generic arithmetic via protocol.
    BinaryG {
        /// Binary generic operation type.
        op: BinaryGenericOp,
        /// Destination register.
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
        /// Protocol table index for the operation.
        protocol_id: u32,
    },
    /// Unary integer: `dst = op(src)`
    UnaryI {
        /// Unary integer operation type.
        op: UnaryIntOp,
        /// Destination register.
        dst: Reg,
        /// Source operand register.
        src: Reg,
    },
    /// Unary float: `dst = op(src)`
    UnaryF {
        /// Unary float operation type.
        op: UnaryFloatOp,
        /// Destination register.
        dst: Reg,
        /// Source operand register.
        src: Reg,
    },
    /// Boolean not: `dst = !src`
    Not {
        /// Destination register.
        dst: Reg,
        /// Source operand register.
        src: Reg,
    },
    /// Bitwise operation.
    Bitwise {
        /// Bitwise operation type.
        op: BitwiseOp,
        /// Destination register.
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register (ignored for NOT).
        b: Reg,
    },

    // ========================================================================
    // Comparison
    // ========================================================================
    /// Integer comparison: `dst = a cmp b`
    CmpI {
        /// Comparison operation type.
        op: CompareOp,
        /// Destination register (boolean result).
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
    },
    /// Float comparison: `dst = a cmp b`
    CmpF {
        /// Comparison operation type.
        op: CompareOp,
        /// Destination register (boolean result).
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
    },
    /// Generic comparison via Eq/Ord protocol.
    CmpG {
        /// True for equality (Eq protocol), false for ordering (Ord protocol).
        eq: bool,
        /// Destination register (boolean or Ordering result).
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
        /// Protocol table index for the comparison.
        protocol_id: u32,
    },
    /// Unsigned integer comparison: `dst = a cmp_unsigned b`
    ///
    /// Interprets operands as unsigned 64-bit integers for ordering comparisons.
    /// Encoded via CmpExtended (0x4F) prefix with CmpSubOpcode.
    CmpU {
        /// Comparison sub-opcode (LtU, LeU, GtU, GeU).
        sub_op: CmpSubOpcode,
        /// Destination register (boolean result).
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
    },

    // ========================================================================
    // Control Flow
    // ========================================================================
    /// No operation.
    Nop,
    /// Unconditional jump.
    Jmp {
        /// Signed offset in instructions from current position.
        offset: i32,
    },
    /// Conditional jump if true.
    JmpIf {
        /// Condition register (boolean).
        cond: Reg,
        /// Signed offset in instructions from current position.
        offset: i32,
    },
    /// Conditional jump if false.
    JmpNot {
        /// Condition register (boolean).
        cond: Reg,
        /// Signed offset in instructions from current position.
        offset: i32,
    },
    /// Fused compare-and-jump.
    JmpCmp {
        /// Comparison operation type.
        op: CompareOp,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
        /// Signed offset in instructions from current position.
        offset: i32,
    },
    /// Return with value.
    Ret {
        /// Register containing return value.
        value: Reg,
    },
    /// Return void.
    RetV,
    /// Call function.
    Call {
        /// Destination register for return value.
        dst: Reg,
        /// Function table index.
        func_id: u32,
        /// Argument registers.
        args: RegRange,
    },
    /// Tail call (reuses stack frame).
    TailCall {
        /// Function table index.
        func_id: u32,
        /// Argument registers.
        args: RegRange,
    },
    /// Method call.
    CallM {
        /// Destination register for return value.
        dst: Reg,
        /// Object register for method receiver.
        receiver: Reg,
        /// Method table index.
        method_id: u32,
        /// Argument registers (excluding receiver).
        args: RegRange,
    },
    /// Call closure.
    CallClosure {
        /// Destination register for return value.
        dst: Reg,
        /// Closure register.
        closure: Reg,
        /// Argument registers.
        args: RegRange,
    },
    /// Call a producer-issued function carrier under its consumer's closed signature.
    CallClosureTyped {
        /// Register that receives the invocation result.
        dst: Reg,
        /// Register holding the callable supplied by the producer.
        closure: Reg,
        /// Consecutive argument registers in parameter order.
        args: RegRange,
        /// Function signature required at the call site, including the result type.
        type_ref: TypeRef
    },
    /// Create closure.
    ///
    /// Creates a new closure object on the heap with the specified function ID
    /// and captured values. The closure layout in memory is:
    /// - function_id: u32 (4 bytes)
    /// - capture_count: u32 (4 bytes)
    /// - captures: [Value; capture_count] (8 bytes each)
    /// - optional lexical TypeRef trailer, bounded by the object payload size
    ///
    /// # Operands
    /// - `dst`: Destination register for the closure pointer
    /// - `func_id`: Function table index for the closure body
    /// - `captures`: Registers containing captured values (in order)
    NewClosure {
        /// Destination register for closure pointer.
        dst: Reg,
        /// Function table index for the closure body.
        func_id: u32,
        /// Registers containing captured values.
        captures: Vec<Reg>,
        /// The producer copies immutable captures into an owned shared environment.
        /// Mutable cells require their own declared lifecycle and cannot set this.
        #[serde(default)]
        owns_captures: bool,
        /// Original capture declarations in this creation site's generic scope.
        /// None is legacy evidence; only empty legacy environments are shareable.
        capture_types: Option<Vec<Option<TypeRef>>>,
        /// Creator-scope arguments in the lifted descriptor's binder order.
        /// These belong to the environment, independently of captured values.
        #[serde(default)]
        lexical_types: Vec<TypeRef>,
    },

    // ========================================================================
    // Memory
    // ========================================================================
    /// Allocate object of type.
    New {
        /// Destination register for new object.
        dst: Reg,
        /// Type table index.
        type_id: u32,
        /// Number of Value slots to allocate for this object's data area.
        /// For record types, this is max(field_indices) + 1.
        field_count: u32,
    },
    /// Allocate generic type.
    NewG {
        /// Destination register for new object.
        dst: Reg,
        /// Type table index.
        type_id: u32,
        /// Registers containing type arguments.
        type_args: Vec<Reg>,
    },
    /// Get field value.
    GetF {
        /// Destination register for field value.
        dst: Reg,
        /// Object register.
        obj: Reg,
        /// Field index within the type.
        field_idx: u32,
    },
    /// Set field value.
    SetF {
        /// Object register.
        obj: Reg,
        /// Field index within the type.
        field_idx: u32,
        /// Value register to assign.
        value: Reg,
    },
    /// Get array element.
    GetE {
        /// Destination register for element value.
        dst: Reg,
        /// Array register.
        arr: Reg,
        /// Index register.
        idx: Reg,
    },
    /// Set array element.
    SetE {
        /// Array register.
        arr: Reg,
        /// Index register.
        idx: Reg,
        /// Value register to assign.
        value: Reg,
    },
    /// Get length.
    Len {
        /// Destination register for length.
        dst: Reg,
        /// Array or collection register.
        arr: Reg,
        /// Type hint for the collection (0=unknown, 1=List, 2=Map, 3=Set, 4=Deque, 5=Text, 6=Channel, 7=Slice).
        /// Allows LLVM lowering to read from the correct offset without relying on
        /// register tracking (which is unreliable after function calls clear type marks).
        type_hint: u8,
    },
    /// Create new list with optional capacity hint.
    ///
    /// `capacity_hint = 0` requests the runtime default (an empty list with
    /// no pre-allocation). Non-zero values pre-allocate that capacity to
    /// avoid re-grow churn for known-size literals. Wire format:
    /// `opcode + dst + varint(capacity_hint)`.
    NewList {
        /// Destination register for new list.
        dst: Reg,
        /// Initial capacity hint (0 = runtime default).
        capacity_hint: u16,
    },
    /// Push value to list.
    ListPush {
        /// List register.
        list: Reg,
        /// Value register to push.
        val: Reg,
    },
    /// Pop value from list.
    ListPop {
        /// Destination register for popped value.
        dst: Reg,
        /// List register.
        list: Reg,
    },
    /// Create new map with optional capacity hint.
    ///
    /// See `NewList` for capacity_hint semantics. Wire format:
    /// `opcode + dst + varint(capacity_hint)`.
    NewMap {
        /// Destination register for new map.
        dst: Reg,
        /// Initial capacity hint (0 = runtime default).
        capacity_hint: u16,
    },
    /// Get value from map.
    MapGet {
        /// Destination register for value.
        dst: Reg,
        /// Map register.
        map: Reg,
        /// Key register.
        key: Reg,
    },
    /// Set value in map.
    MapSet {
        /// Map register.
        map: Reg,
        /// Key register.
        key: Reg,
        /// Value register.
        val: Reg,
    },
    /// Check if map contains key.
    MapContains {
        /// Destination register (boolean result).
        dst: Reg,
        /// Map register.
        map: Reg,
        /// Key register.
        key: Reg,
    },
    /// Create iterator from iterable.
    IterNew {
        /// Destination register for iterator.
        dst: Reg,
        /// Iterable register.
        iterable: Reg,
    },
    /// Get next element from iterator.
    IterNext {
        /// Destination register for element.
        dst: Reg,
        /// Destination register for has_next flag.
        has_next: Reg,
        /// Iterator register.
        iter: Reg,
    },
    /// Clone value.
    Clone {
        /// Destination register for cloned value.
        dst: Reg,
        /// Source register to clone.
        src: Reg,
    },

    // ========================================================================
    // CBGR
    // ========================================================================
    /// Create immutable reference.
    Ref {
        /// Destination register for reference.
        dst: Reg,
        /// Source value register.
        src: Reg,
    },
    /// Create mutable reference.
    RefMut {
        /// Destination register for mutable reference.
        dst: Reg,
        /// Source value register.
        src: Reg,
    },
    /// Create mutable reference to a stack-local scalar slot (typed split of
    /// `RefMut` — Pillar 1).  Tier-0 executes the RefMut path unchanged;
    /// Tier-1 lowers to the alloca-address semantics without consulting
    /// heap-type heuristics.
    RefLocal {
        /// Destination register for the reference.
        dst: Reg,
        /// Source value register (statically known scalar local).
        src: Reg,
    },
    /// Create mutable reference carrying heap-object identity (typed split
    /// of `RefMut` — Pillar 1).  Tier-0 executes the RefMut path unchanged;
    /// Tier-1 lowers to a pointer MOV (value passthrough) without consulting
    /// heap-type heuristics.
    RefObj {
        /// Destination register for the reference.
        dst: Reg,
        /// Source value register (statically known heap object).
        src: Reg,
    },
    /// Dereference (read through reference).
    Deref {
        /// Destination register for dereferenced value.
        dst: Reg,
        /// Reference register to dereference.
        ref_reg: Reg,
    },
    /// Dereference mutable (write through reference).
    ///
    /// Stores a value through a mutable reference: `*ref_reg = value`
    DerefMut {
        /// Mutable reference register.
        ref_reg: Reg,
        /// Value to store.
        value: Reg,
    },
    /// CBGR validation check.
    ChkRef {
        /// Reference register to validate.
        ref_reg: Reg,
    },
    /// Create checked (Tier 1) reference.
    RefChecked {
        /// Destination register for checked reference.
        dst: Reg,
        /// Source value register.
        src: Reg,
        /// Whether this borrow permits writes to its referent.
        mutable: bool,
    },
    /// Create unsafe (Tier 2) reference.
    RefUnsafe {
        /// Destination register for unsafe reference.
        dst: Reg,
        /// Source value register.
        src: Reg,
        /// Whether this borrow permits writes to its referent.
        mutable: bool,
    },
    /// Drop a value, bumping CBGR generation to invalidate references.
    DropRef {
        /// Register holding the value to drop.
        src: Reg,
    },
    /// Copy an unrestricted value without sharing its owned components.
    CloneTyped {
        /// Destination of the complete independent copy.
        dst: Reg,
        /// Source owner, preserved unchanged.
        src: Reg,
        /// Actual declaration, including lexical generic witnesses.
        type_ref: TypeRef,
    },
    /// Copy a shallow handle only after retaining its associated strong counter.
    /// The unsafe source contract binds that counter to the handle's release.
    RetainCopy {
        /// Complete copied handle. Published only after successful retain.
        dst: Reg,
        /// Borrowed handle with an exact shallow declaration.
        src: Reg,
        /// Live mutable reference to the associated UInt32 strong counter.
        counter: Reg,
        /// Exact handle declaration, including generic arguments.
        type_ref: TypeRef,
    },
    /// Dereference a managed 128-bit numeric place at its physical width.
    DerefWideRef {
        /// Register that receives the full 128-bit numeric value.
        dst: Reg,
        /// Register holding the managed reference to the wide value.
        reference: Reg
    },
    /// Move all declared slots into raw storage and retire the source allocation.
    PtrWriteRecord {
        /// Register holding the raw destination address.
        address: Reg,
        /// Register owning the record consumed by this transfer.
        value: Reg,
        /// Record declaration that determines which fields move to the destination.
        type_ref: TypeRef,
        /// Permit a destination without the record's natural alignment.
        unaligned: bool
    },
    /// Access the complete declared value in a Heap allocation.
    HeapSlot {
        /// Destination for the action's result, such as a borrowed reference or a taken value.
        dst: Reg,
        /// Register holding the address of the allocation containing the slot.
        address: Reg,
        /// Operation to perform, including the source register for initialization.
        action: HeapSlotAction,
        /// Declared payload type used to interpret and destroy the stored value.
        type_ref: TypeRef,
    },
    /// Destroy a value using its declaration-owned type and clear its register.
    /// Generic arguments are resolved by the current frame or monomorphizer;
    /// an erased runtime carrier never establishes payload ownership.
    DropTyped {
        /// Register whose owned value is consumed and replaced with Unit.
        src: Reg,
        /// Exact declared type, including reference qualifiers and arguments.
        type_ref: TypeRef,
    },

    // ========================================================================
    // Generic
    // ========================================================================
    /// Generic function call.
    CallG {
        /// Destination register for return value.
        dst: Reg,
        /// Function table index.
        func_id: u32,
        /// Concrete type arguments (STATIC types, not runtime registers).
        ///
        /// Pre-fix this was `Vec<Reg>` and the encoder wrote a register vector,
        /// but BOTH decoders (`bytecode::decode`/`parse_call_g` and
        /// `mono::specializer::specialize_call_g`) read `TypeRef`s — an
        /// encode/decode mismatch that made CallG unusable, which is why the
        /// codegen never emitted it and generic AOT monomorphization never ran.
        /// Type arguments are static (known at compile time), so `TypeRef` is
        /// the correct representation; the interpreter consumes and ignores
        /// them (it dispatches dynamically), while the AOT monomorphization pass
        /// keys specializations on them and `specialize_call_g` routes the call
        /// to the specialized function.
        type_args: Vec<crate::types::TypeRef>,
        /// Argument registers.
        args: RegRange,
    },
    /// Virtual dispatch.
    CallV {
        /// Destination register for return value.
        dst: Reg,
        /// Object register for method receiver.
        receiver: Reg,
        /// Vtable slot index.
        vtable_slot: u32,
        /// Argument registers (excluding receiver).
        args: RegRange,
    },
    // ========================================================================
    // Pattern Matching
    // ========================================================================
    /// Check if value is specific variant.
    IsVar {
        /// Destination register (boolean result).
        dst: Reg,
        /// Value register to check.
        value: Reg,
        /// Variant tag to match against.
        tag: u32,
    },
    /// Check if a value's RUNTIME TYPE is the given one — `x is Type`.
    ///
    /// `IsVar` above answers "is this variant tag N"; this answers "is this
    /// value a Type".  Two different questions, and conflating them is what
    /// T1425 fixed.
    IsType {
        /// Destination register (boolean result).
        dst: Reg,
        /// Value register to check.
        value: Reg,
        /// Expected type id, resolved by codegen from the written type name.
        type_id: u32,
    },
    /// Extract variant payload.
    AsVar {
        /// Destination register for payload.
        dst: Reg,
        /// Value register containing variant.
        value: Reg,
        /// Variant tag to extract.
        tag: u32,
    },
    /// Unpack tuple into consecutive registers.
    Unpack {
        /// First destination register.
        dst_start: Reg,
        /// Tuple register to unpack.
        tuple: Reg,
        /// Number of elements to unpack.
        count: u8,
    },
    /// Pack consecutive registers into tuple.
    Pack {
        /// Destination register for tuple.
        dst: Reg,
        /// First source register.
        src_start: Reg,
        /// Number of elements to pack.
        count: u8,
    },
    /// Switch/jump table.
    Switch {
        /// Value register to switch on.
        value: Reg,
        /// Signed offset for default case.
        default_offset: i32,
        /// Vector of (case_value, offset) pairs.
        cases: Vec<(u32, i32)>,
    },

    // ========================================================================
    // Generator Operations (Iterator Protocol)
    // ========================================================================
    //

    // Generator State Machine: `fn*` functions compile to generator bytecode.
    // GenCreate (0x9E) allocates a Generator struct with saved_pc/registers/contexts.
    // GenNext (0x9F) resumes execution from the saved state; Yield saves state and returns.
    // GenHasNext (0xC9) checks if the generator can produce more values (status != Completed).
    // Generators implement the Iterator protocol for lazy value production.
    /// Create a generator from a generator function.
    ///
    /// Creates a new generator instance that can be iterated via GenNext.
    /// The generator starts in Created state and must be resumed to begin execution.
    /// Arguments are stored in the generator's initial register state for use when
    /// first resumed via GenNext.
    GenCreate {
        /// Destination register for generator value.
        dst: Reg,
        /// Generator function ID.
        func_id: u32,
        /// Argument registers to initialize the generator with.
        args: RegRange,
    },

    /// Get the next value from a generator (Iterator::next).
    ///
    /// Returns the next yielded value wrapped in Some, or None if exhausted.
    /// The result is stored as a variant: Some(value) if yielded, None if completed.
    GenNext {
        /// Destination register for Option<Value> result.
        dst: Reg,
        /// Generator value register.
        generator: Reg,
    },

    /// Check if a generator has more values (Iterator::has_next).
    ///
    /// Returns true if the generator can produce more values, false otherwise.
    GenHasNext {
        /// Destination register for boolean result.
        dst: Reg,
        /// Generator value register.
        generator: Reg,
    },

    // ========================================================================
    // Async
    // ========================================================================
    /// Spawn async task.
    Spawn {
        /// Destination register for task handle.
        dst: Reg,
        /// Async function table index.
        func_id: u32,
        /// Witnesses resolved in the spawning frame, ordered by target declaration.
        #[serde(default)]
        lexical_types: Vec<TypeRef>,
        /// Argument registers.
        args: RegRange,
    },
    /// Await task.
    Await {
        /// Destination register for task result.
        dst: Reg,
        /// Task handle register.
        task: Reg,
    },
    /// Yield value.
    Yield {
        /// Value register to yield.
        value: Reg,
    },
    /// Cooperative yield at `.await` site (T-DEFER-ASYNC-FN-SM V0).
    ///
    /// Pumps one ready sibling task off the FIFO end of the
    /// task queue (via `pump_one_ready_task` from VBC-COOP-SCHED-1)
    /// before continuing execution. Lets async fns interleave
    /// with siblings even though the body still runs to
    /// completion synchronously (full state-machine lowering is
    /// V2). No-operand opcode.
    AsyncYield,
    /// Select on multiple futures.
    Select {
        /// Destination register for completed future index.
        dst: Reg,
        /// Registers containing futures.
        futures: Vec<Reg>,
        /// Jump offsets for each future's handler.
        handlers: Vec<i32>,
    },

    // ========================================================================
    // Structured Concurrency (Nursery)
    // ========================================================================
    /// Initialize a new nursery scope for structured concurrency.
    /// The nursery tracks all spawned tasks and ensures they complete
    /// before the scope exits.
    NurseryInit {
        /// Destination register for nursery handle.
        dst: Reg,
    },
    /// Set timeout for nursery scope.
    NurserySetTimeout {
        /// Nursery handle register.
        nursery: Reg,
        /// Timeout value register (Duration).
        timeout: Reg,
    },
    /// Set maximum concurrent tasks for nursery.
    NurserySetMaxTasks {
        /// Nursery handle register.
        nursery: Reg,
        /// Maximum tasks register (Int).
        max_tasks: Reg,
    },
    /// Set error handling behavior for nursery.
    /// behavior values: 0 = CancelAll, 1 = WaitAll, 2 = FailFast
    NurserySetErrorBehavior {
        /// Nursery handle register.
        nursery: Reg,
        /// Behavior code register.
        behavior: Reg,
    },
    /// Enter nursery scope (push onto runtime context).
    NurseryEnter {
        /// Nursery handle register.
        nursery: Reg,
    },
    /// Exit nursery scope (pop from runtime context).
    NurseryExit {
        /// Nursery handle register.
        nursery: Reg,
    },
    /// Spawn a task into the current nursery.
    NurserySpawn {
        /// Destination register for task handle.
        dst: Reg,
        /// Nursery handle register.
        nursery: Reg,
        /// Task function closure register.
        task: Reg,
    },
    /// Wait for all tasks in nursery to complete.
    /// Returns success=true if all tasks completed without error.
    NurseryAwaitAll {
        /// Nursery handle register.
        nursery: Reg,
        /// Destination register for success boolean.
        success: Reg,
    },
    /// Get the collected error from nursery (if any task failed).
    NurseryGetError {
        /// Nursery handle register.
        nursery: Reg,
        /// Destination register for error value.
        dst: Reg,
    },
    /// Cancel all running tasks in nursery.
    NurseryCancel {
        /// Nursery handle register.
        nursery: Reg,
    },

    // ========================================================================
    // Autodiff
    // ========================================================================
    /// Begin gradient scope.
    GradBegin {
        /// Gradient scope identifier.
        scope_id: u32,
        /// Differentiation mode (forward, reverse, auto).
        mode: GradMode,
        /// Registers of variables to differentiate with respect to.
        wrt: Vec<Reg>,
    },
    /// End gradient scope and compute.
    GradEnd {
        /// Gradient scope identifier.
        scope_id: u32,
        /// Output tensor register.
        output: Reg,
        /// Output gradient register (for reverse mode).
        grad_out: Reg,
        /// Destination registers for computed gradients.
        grad_regs: Vec<Reg>,
    },
    /// Gradient checkpoint.
    GradCheckpoint {
        /// Checkpoint identifier.
        id: u32,
        /// Tensor registers to checkpoint.
        tensors: Vec<Reg>,
    },
    /// Accumulate gradients.
    GradAccumulate {
        /// Destination register for accumulated gradient.
        dst: Reg,
        /// Source gradient register to add.
        src: Reg,
    },
    /// Stop gradient flow (detach).
    GradStop {
        /// Destination register for detached tensor.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
    },

    // ========================================================================
    // Context
    // ========================================================================
    /// Bind the checked receiver and its declaration-ordered methods to this lexical entry.
    ProvideContextMethods {
        /// String table index of the structural context's name.
        ctx_type: u32,
        /// Register holding the provider value bound to this context.
        value: Reg,
        /// Signed offset from this instruction to the end of the provided scope.
        body_offset: i32,
        /// Provider type used to validate the selected implementations.
        receiver: TypeRef,
        /// Function IDs in the context declaration's member order.
        methods: verum_common::List<crate::module::FunctionId>,
    },
    /// Invoke the method at the declared ordinal with the receiver loaded by CtxGet.
    CallContextMethod {
        /// Register that receives the selected method's result.
        dst: Reg,
        /// Register containing the provider value retrieved by `CtxGet`.
        receiver: Reg,
        /// String table index identifying the context whose method table to use.
        ctx_type: u32,
        /// Zero-based position of the method in the context declaration.
        member: u16,
        /// Explicit argument registers, excluding the separately supplied receiver.
        args: RegRange,
    },
    /// Get context value.
    CtxGet {
        /// Destination register for context value.
        dst: Reg,
        /// Context type table index.
        ctx_type: u32,
    },
    /// Provide context for body.
    CtxProvide {
        /// Context type table index.
        ctx_type: u32,
        /// Context value register.
        value: Reg,
        /// Signed offset to body end instruction.
        body_offset: i32,
    },
    /// End context scope (for scoped provide).
    CtxEnd,

    /// Assert that a context is NOT present in the context stack (negative constraint).
    ///
    /// Emitted at function entry for each `!Context` in the `using` clause.
    /// At runtime, checks the context stack and panics if the excluded context
    /// is found, enforcing the negative context constraint declared by the function.
    CtxCheckNegative {
        /// Context type table index (the context that must NOT be present).
        ctx_type: u32,
        /// Interned function name (for error messages).
        func_name: u32,
    },

    // ========================================================================
    // Debug/Verify
    // ========================================================================
    /// Type assertion hint.
    Spec {
        /// Register to specialize.
        reg: Reg,
        /// Expected type table index.
        expected_type: u32,
    },
    /// Type guard with deoptimization.
    Guard {
        /// Register to guard.
        reg: Reg,
        /// Expected type table index.
        expected_type: u32,
        /// Signed offset to deoptimization handler.
        deopt_offset: i32,
    },
    /// Assert condition.
    Assert {
        /// Condition register (boolean).
        cond: Reg,
        /// Message string pool index.
        message_id: u32,
    },
    /// Panic with message.
    Panic {
        /// Message string pool index.
        message_id: u32,
    },
    /// Panic with a Text value supplied at runtime.
    PanicValue {
        /// Register holding the message.
        message: Reg,
    },
    /// Raise a panic with the two Text and two Int source operands.
    PanicAt {
        /// Source register containing the panic message as `Text`.
        message: Reg,
        /// Source register containing the file name as `Text`.
        file: Reg,
        /// Source register containing the line number as `Int`.
        line: Reg,
        /// Source register containing the column number as `Int`.
        column: Reg
    },
    /// Transfer the pending panic's message and source site. An empty file means
    /// that its issuer supplied no site. A language throw continues unwinding.
    TakePanic {
        /// Destination for the pending panic's message.
        message: Reg,
        /// Destination for the source file name or the empty string if unknown.
        file: Reg,
        /// Destination for the line number recorded at the panic site.
        line: Reg,
        /// Destination for the column number recorded at the panic site.
        column: Reg
    },
    /// Stop immediately, outside language exception handling.
    Trap,
    /// Break into a debugger. The native debugger may resume this instruction.
    DebugTrap,
    /// The caller guarantees that the condition holds.
    Assume {
        /// Boolean condition.
        cond: Reg,
    },
    /// A source-level prefetch with a runtime locality operand.
    Prefetch {
        /// Address hint. The operation never reads the referenced value.
        addr: Reg,
        /// Read for true, write for false.
        is_read: bool,
        /// Unsigned locality in 0..=3. Other values issue no hint.
        locality: Reg,
    },
    /// Unreachable marker.
    Unreachable,
    /// Debug print value.
    DebugPrint {
        /// Value register to print.
        value: Reg,
    },

    // ========================================================================
    // Set Operations
    // ========================================================================
    /// Create new set with optional capacity hint.
    ///
    /// See `NewList` for capacity_hint semantics. Wire format:
    /// `opcode + dst + varint(capacity_hint)`.
    NewSet {
        /// Destination register for new set.
        dst: Reg,
        /// Initial capacity hint (0 = runtime default).
        capacity_hint: u16,
    },

    // ========================================================================
    // Deque Operations
    // ========================================================================
    /// Create new empty deque with default capacity.
    /// Layout: [data, head, len, cap] — matches
    /// `type Deque<T> is { data, head, len, cap }` in
    /// `core/collections/deque.vr`. Interpreter handler
    /// (`handle_new_deque` @ opcode 0xCD) allocates with
    /// `TypeId::DEQUE` so every subsequent `push_back`/`pop_back`/…
    /// dispatches through the builtin Deque handlers instead of
    /// the stdlib's raw-pointer `self.data.offset(…)` path (which
    /// can't work against the builtin layout).
    NewDeque {
        /// Destination register for new deque.
        dst: Reg,
        /// Initial capacity hint (0 = runtime default).
        capacity_hint: u16,
    },
    /// Insert element into set.
    SetInsert {
        /// Set register.
        set: Reg,
        /// Element register to insert.
        elem: Reg,
    },
    /// Check if set contains element.
    SetContains {
        /// Destination register (boolean result).
        dst: Reg,
        /// Set register.
        set: Reg,
        /// Element register to check.
        elem: Reg,
    },
    /// Remove element from set.
    SetRemove {
        /// Set register.
        set: Reg,
        /// Element register to remove.
        elem: Reg,
    },

    // ========================================================================
    // String Operations
    // ========================================================================
    /// Convert value to string.
    ToString {
        /// Destination register for string.
        dst: Reg,
        /// Source value register.
        src: Reg,
    },
    /// Concatenate strings.
    Concat {
        /// Destination register for concatenated string.
        dst: Reg,
        /// First string register.
        a: Reg,
        /// Second string register.
        b: Reg,
    },
    /// Convert Char to string (1-character string).
    CharToStr {
        /// Destination register for string.
        dst: Reg,
        /// Source Char register (stored as Int).
        src: Reg,
    },

    /// Create a new range for iteration.
    /// Range layout: [start: Int, end: Int, step: Int (always 1), inclusive: Bool]
    NewRange {
        /// Destination register for new range.
        dst: Reg,
        /// Start value register.
        start: Reg,
        /// End value register.
        end: Reg,
        /// Whether range is inclusive (includes end value).
        inclusive: bool,
    },

    // ========================================================================
    // Stack Operations
    // ========================================================================
    /// Push value to argument stack.
    Push {
        /// Source register to push.
        src: Reg,
    },
    /// Pop value from argument stack.
    Pop {
        /// Destination register for popped value.
        dst: Reg,
    },

    // ========================================================================
    // Indirect Calls
    // ========================================================================
    /// Call via register (indirect call).
    CallR {
        /// Destination register for return value.
        dst: Reg,
        /// Bare function reference. Closures use CallClosure or CallClosureTyped.
        func: Reg,
        /// Number of consecutive arguments starting immediately after `func`.
        argc: u8,
    },

    // ========================================================================
    // Nil/None Value
    // ========================================================================
    /// Load nil/null value.
    LoadNil {
        /// Destination register.
        dst: Reg,
    },

    // ========================================================================
    // Exception Handling
    // ========================================================================
    /// Throw exception.
    Throw {
        /// Error value register.
        error: Reg,
    },
    /// Begin try block (sets up exception handler).
    TryBegin {
        /// Signed offset to exception handler from this instruction.
        handler_offset: i32,
    },
    /// End try block (clears exception handler).
    TryEnd,
    /// Get caught exception value.
    GetException {
        /// Destination register for exception value.
        dst: Reg,
    },

    // ========================================================================
    // Future/Async Operations (extended)
    // ========================================================================
    /// Check if future is ready (poll).
    FutureReady {
        /// Destination register (boolean result).
        dst: Reg,
        /// Future register to check.
        future: Reg,
    },
    /// Get future result (blocking if not ready).
    FutureGet {
        /// Destination register for result.
        dst: Reg,
        /// Future register.
        future: Reg,
    },
    /// Get next element from async iterator.
    AsyncNext {
        /// Destination register for Option<T> result.
        dst: Reg,
        /// Async iterator register.
        iter: Reg,
    },

    // ========================================================================
    // Context System (extended)
    // ========================================================================
    /// Push context handler onto context stack.
    PushContext {
        /// Context type name index.
        name: u32,
        /// Handler/value register.
        handler: Reg,
    },
    /// Pop context handler from context stack.
    PopContext {
        /// Context type name index.
        name: u32,
    },
    /// Attenuate context/reference capabilities.
    Attenuate {
        /// Destination register for attenuated value.
        dst: Reg,
        /// Source context/reference register.
        context: Reg,
        /// Encoded CBGR capability bitmask (`ATTENUATE_READ_ONLY` or `ATTENUATE_READ_WRITE`).
        capabilities: u32,
    },

    // ========================================================================
    // Meta-Programming
    // ========================================================================
    /// Create TokenStream from serialized token data.
    ///
    /// Quote expressions compile to this instruction. The serialized bytes
    /// are stored in the constant pool and decoded at runtime to create
    /// a TokenStream heap object.
    ///
    /// Format: `dst = quote(bytes_const_id)`
    ///
    /// Staged meta-compilation: captures a code fragment as a TokenStream at compile time.
    /// The serialized token data is stored in the constant pool and deserialized at expansion.
    /// Used by `@` macro invocations and `meta fn` procedural macros.
    MetaQuote {
        /// Destination register for TokenStream object.
        dst: Reg,
        /// Constant pool index containing serialized token data.
        bytes_const_id: u32,
    },
    /// Splice TokenStream into code.
    ///
    /// Used during meta expansion to insert generated code.
    MetaSplice {
        /// TokenStream to splice.
        src: Reg,
    },
    /// Evaluate meta expression.
    ///
    /// Forces compile-time evaluation of the expression.
    MetaEval {
        /// Destination register for evaluated result.
        dst: Reg,
        /// Expression to evaluate.
        expr: Reg,
    },
    /// Reflect on type information.
    ///
    /// Returns type metadata as a runtime value.
    MetaReflect {
        /// Destination register for type info.
        dst: Reg,
        /// Type table index.
        type_id: u32,
    },

    // ========================================================================
    // Collection Operations (extended)
    // ========================================================================
    /// Create iterator from iterable (simplified IterNew).
    Iter {
        /// Destination register for iterator.
        dst: Reg,
        /// Iterable register.
        iterable: Reg,
    },
    /// Get variant tag.
    GetTag {
        /// Destination register for tag value (u32).
        dst: Reg,
        /// Variant register.
        variant: Reg,
    },
    /// Create variant with tag and allocate space for fields.
    MakeVariant {
        /// Destination register for variant.
        dst: Reg,
        /// Variant tag.
        tag: u32,
        /// Number of payload fields to allocate space for.
        field_count: u32,
    },
    /// Bind the selected implementation's self pattern to this call site's declaration.
    /// The immediately following instruction must be an instance call.
    BindMethodReceiver {
        /// Exact type of the value receiver in the caller’s generic scope.
        type_ref: TypeRef,
    },
    /// Select an instance member through this complete caller-declared protocol application.
    BindProtocolReceiver {
        /// Type of the value receiving the next instance call in the caller's scope.
        receiver: TypeRef,
        /// Protocol and its applied type arguments used to select the implementation.
        application: TypeRef
    },
    /// Stage positional generic arguments for the next call.
    SetCallWitness {
        /// Positional type arguments (TypeParamId order of the callee).
        type_args: Vec<crate::types::TypeRef>,
    },

    /// `ExtendedSubOpcode::MakeVariantTyped = 0x01`. Wire format:
    /// `[0x1F][0x01][reg:dst][varint:type_id][varint:tag]
    /// [varint:field_count]`.
    ///
    /// Behaves identically to `MakeVariant` at the heap-allocation
    /// level (same object header, same field-count reservation,
    /// same tag store). The added `type_id` operand lets the
    /// interpreter cross-check the `(type_id, tag, field_count)`
    /// tuple against the global type table at allocation time —
    /// codegen drift that would otherwise produce a layout-
    /// inconsistent variant traps with `LayoutMismatch` instead of
    /// surviving until pattern-matching reads the wrong field.
    ///
    /// Codegen prefers this variant whenever the constructor's
    /// parent type has a stable type_id assigned (the common
    /// case post-monomorphisation). Falls back to `MakeVariant`
    /// when the type_id is unresolvable.
    MakeVariantTyped {
        /// Destination register for variant.
        dst: Reg,
        /// Stable type-table index of the variant's parent type.
        type_id: u32,
        /// Variant tag.
        tag: u32,
        /// Number of payload fields to allocate space for.
        field_count: u32,
    },
    /// `ExtendedSubOpcode::GetFieldNamed = 0x03` (FIELD-ACCESS-BYNAME-1).
    /// Wire format: `[0x1F][0x03][reg:dst][reg:obj][varint:name]`.
    ///
    /// Runtime-resolved field READ: the receiver's RUNTIME
    /// TypeDescriptor is the authority; the field position is found by
    /// comparing field-name STRINGS against the module type table. A
    /// miss is a LOUD typed error naming type+field — never a guessed
    /// slot. Emitted ONLY where static resolution would otherwise
    /// GUESS (position-disagreeing multi-candidate / global-intern
    /// fallback). Tier-1 lowers this as a closed-world switch over the
    /// module's candidate type-ids (same authority, partial-evaluated).
    GetFieldNamed {
        /// Destination register for field value.
        dst: Reg,
        /// Object register.
        obj: Reg,
        /// Field name as a STRING id (module string table — the
        /// `CallM.method_id` precedent: NOT a func-id, NOT a field
        /// index; remapped at every string-table boundary).
        name: u32,
    },
    /// `ExtendedSubOpcode::SetFieldNamed = 0x04` (FIELD-ACCESS-BYNAME-1).
    /// Wire format: `[0x1F][0x04][reg:obj][varint:name][reg:value]`.
    /// Runtime-resolved field WRITE — see `GetFieldNamed`.
    SetFieldNamed {
        /// Object register.
        obj: Reg,
        /// Field name as a STRING id (see `GetFieldNamed::name`).
        name: u32,
        /// Value register to store.
        value: Reg,
    },
    /// Set variant data field.
    SetVariantData {
        /// Variant register.
        variant: Reg,
        /// Field index within variant.
        field: u32,
        /// Value register to set.
        value: Reg,
    },
    /// Get variant data field.
    GetVariantData {
        /// Destination register for field value.
        dst: Reg,
        /// Variant register.
        variant: Reg,
        /// Field index within variant.
        field: u32,
    },
    /// Get pointer to variant data field (for ref/ref mut pattern bindings).
    /// Unlike GetVariantData which copies the value, this returns a pointer
    /// to the field location enabling mutation through references.
    GetVariantDataRef {
        /// Destination register for field pointer.
        dst: Reg,
        /// Variant register.
        variant: Reg,
        /// Field index within variant.
        field: u32,
    },
    /// **MakePi** — construct a dependent function value `Π(x: T). U(x)`.
    ///
    /// At Tier-0 a dependent function is represented as a 2-slot heap
    /// record tagged `TypeId::PI` with layout `[header | param : Value |
    /// type_id : u64]`. The `param` slot captures the pre-image value
    /// (an ordinary NaN-boxed `Value`) and `type_id` carries the
    /// return-type descriptor's 32-bit id widened to 64 bits so the
    /// interpreter and future reflection tactics can recover the
    /// dependent return type.
    ///
    /// The opcode does *not* perform any dependent-type coercion by
    /// itself — upstream typecheck has already validated the call
    /// site. This is purely the runtime packaging primitive.
    MakePi {
        /// Destination register receiving the packed Pi value.
        dst: Reg,
        /// Register holding the parameter value captured by the Pi.
        param: Reg,
        /// Return-type descriptor id.
        return_type_id: u32,
    },
    /// **MakeSigma** — construct a dependent pair `Σ(x: T). U(x)`.
    ///
    /// At Tier-0 a dependent pair is a 2-slot heap record tagged
    /// `TypeId::SIGMA` with layout `[header | witness : Value |
    /// payload : Value]`. The `witness` is the first component (value
    /// of type `T`) and `payload` the second (of type `U(witness)`).
    /// Projection is performed by `GetVariantData` with field index 0
    /// (witness) or 1 (payload), or by dedicated `PiProj` / `SigmaFst`
    /// / `SigmaSnd` opcodes once they land.
    MakeSigma {
        /// Destination register receiving the packed Sigma pair.
        dst: Reg,
        /// Register holding the first component (the witness).
        witness: Reg,
        /// Register holding the second component (the dependent payload).
        payload: Reg,
    },
    /// **MakeWitness** — attach a proof hash to a refined value.
    ///
    /// At Tier-0 a witness is a 2-slot heap record tagged
    /// `TypeId::WITNESS` with layout `[header | value : Value |
    /// proof_hash : u64]`. The hash is emitted by the static verifier
    /// at compile time and uniquely identifies the proof term that
    /// discharged the refinement obligation. Runtime consumers
    /// (gradual verification boundaries, tier-promotion checks) can
    /// compare hashes to decide whether to re-verify or accept.
    ///
    /// At Tier-1 the opcode is elided when the predicate was
    /// SMT-discharged during compilation — only the underlying value
    /// survives into LLVM IR.
    MakeWitness {
        /// Destination register receiving the packed witness.
        dst: Reg,
        /// Register holding the refined value.
        value: Reg,
        /// 32-bit hash of the static proof term that discharged the
        /// predicate (widened to u64 on the wire for future growth).
        proof_hash: u32,
    },
    // MakeList / MakeMap / MakeSet were removed in favour of the unified
    // NewList / NewMap / NewSet variants with `capacity_hint: u16`.  They
    // shared opcodes anyway (NewList=0x68, NewMap=0x6B, NewSet=0xC7) and
    // the duplication caused encode/decode asymmetry — encoding NewMap
    // and decoding back produced MakeMap{capacity:0}.  See bytecode.rs
    // and codegen/expressions.rs migration.
    /// Insert key-value pair into map.
    MapInsert {
        /// Map register.
        map: Reg,
        /// Key register.
        key: Reg,
        /// Value register.
        value: Reg,
    },
    // ========================================================================
    // Tensor Operations
    // ========================================================================
    //
    // Phase 4 (sub-opcode refactor close-out, 2026-05-02): the legacy
    // top-level `TensorNew/Binop/Unop/Matmul/Reduce/Reshape/Transpose/
    // Slice/Full/FromSlice` Instruction variants were deleted along
    // with their Opcode bytes (0xF0-0xF7, 0xFE, 0xFF).  All tensor
    // operations now flow through `Instruction::TensorExtended` (0xFC)
    // + `TensorSubOpcode::*FromArgs` — see codegen path
    // `emit_intrinsic_tensor_extended` which is the single canonical
    // emission point.  Higher-level tensor ops (FlashAttention,
    // RmsNorm, etc.) that retained dedicated Instruction variants
    // because they encode richer operand structure are kept below.
    /// Flash attention.
    TensorFlashAttention {
        /// Destination register for attention output tensor.
        dst: Reg,
        /// Query tensor register.
        q: Reg,
        /// Key tensor register.
        k: Reg,
        /// Value tensor register.
        v: Reg,
        /// Optional attention mask tensor register.
        mask: Option<Reg>,
        /// Scale factor register.
        scale: Reg,
        /// Whether to apply causal masking.
        causal: bool,
    },

    /// Contiguous view of tensor (no copy if possible).
    TensorContiguousView {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
    },

    /// Generate random unsigned 64-bit integer.
    RandomU64 {
        /// Destination register.
        dst: Reg,
    },

    /// Generate random float in custom range [low, high).
    RandomFloat {
        /// Destination register.
        dst: Reg,
        /// Low bound register.
        low: Reg,
        /// High bound register.
        high: Reg,
    },

    /// Get reference to global allocator.
    GlobalAllocator {
        /// Destination register.
        dst: Reg,
    },

    /// Generate new memory allocation ID.
    MemNewId {
        /// Destination register.
        dst: Reg,
    },

    /// Allocate tensor in memory.
    MemAllocTensor {
        /// Destination register.
        dst: Reg,
        /// Shape register.
        shape: Reg,
        /// Data type.
        dtype: u8,
    },

    /// Wire-level bridge to the runtime `PermissionRouter`
    /// (#12 / P3.2). Reads `scope_tag: u32` and `target_id: u64`
    /// from the named registers, routes through
    /// `InterpreterState::check_permission`, and writes the
    /// decision tag (`0` = Allow, `1` = Deny) into `dst`.
    ///
    /// NOT itself permission-gated — gating the gating
    /// intrinsic would create an infinite recursion in the
    /// dispatch path. The Rust-side router holds the warm-path
    /// cache so repeated invocations hit ≤2ns.
    PermissionCheckWire {
        /// Destination register receiving the decision tag.
        dst: Reg,
        /// Register holding the scope wire tag (u32).
        scope_tag: Reg,
        /// Register holding the target id (u64).
        target_id: Reg,
    },

    /// Atomic permission assert (#12 / P3.2).
    ///
    /// Routes the check through the runtime `PermissionRouter`;
    /// on Allow proceeds to the next instruction with no
    /// observable effect, on Deny raises a typed Verum
    /// `PermissionDenied` exception that the surrounding catch
    /// frame can intercept.
    ///
    /// The single-instruction shape lets the codegen emit a
    /// gate prologue without branching machinery — the dispatch
    /// handler holds all the deny-path logic. Designed to be
    /// auto-emitted by the AST→VBC pass before any intrinsic
    /// carrying `IntrinsicHint::RequiresPermission`.
    PermissionAssert {
        /// Compile-time-known scope tag (0..=6 mirroring
        /// `PermissionScope::to_wire_tag`). Picked at the
        /// emission site from the intrinsic's
        /// `IntrinsicCategory`.
        scope_tag: u8,
        /// Register holding the target id (u64).
        target_id: Reg,
    },

    /// Read a single field of `PermissionRouterStats` (#101).
    /// `selector` selects: 0=total, 1=last_entry_hits,
    /// 2=map_hits, 3=policy_invocations, 4=denials.
    /// Out-of-range selectors return 0.
    PermissionStatsRead {
        /// Destination register receiving the u64 stat.
        dst: Reg,
        /// Register holding the field selector (UInt32).
        selector: Reg,
    },

    /// Reset `PermissionRouter` stats to zero (#101).
    /// Cache itself is preserved.
    PermissionStatsClear {
        /// Destination register receiving Unit.
        dst: Reg,
    },

    // ========================================================================
    // GPU
    // ========================================================================
    //
    // WIRE AUTHORITY (T0177 / GPU-OPERAND-SHAPE-1): the `GpuExtended { sub_op,
    // operands }` carrier is the ONLY 0xF8 wire format. Its `operands` are the
    // flat `[dst][args...]` register encoding produced by
    // `emit_intrinsic_gpu_extended` (length-prefixed) and consumed by both the
    // interpreter (`handle_gpu_extended`) and the AOT (`lower_gpu_extended`).
    //
    // The structured `Gpu*` variants below (GpuMemset, GpuStreamCreate, …) are
    // a RICHER legacy shape (u8 immediates, `[Reg;3]` dims, varint kernel ids).
    // They are retained ONLY as the match targets of the AOT/MLIR lowering (in
    // verum_codegen) and a couple of unit tests; NO codegen path constructs
    // them, and the sequential decoder never produces them — structured 0xF8
    // decode was removed (see `decode_instruction`'s GpuExtended arm), leaving
    // the carrier as the sole authority. Their `bytecode.rs` encode arms are
    // therefore vestigial and their byte layouts must NOT be treated as a live
    // wire format. Do not add emitters that construct these variants: route new
    // GPU ops through `emit_intrinsic_gpu_extended` + the carrier so all four
    // consumers (emitter, structured codec, interpreter, AOT) stay in one shape.
    /// Launch GPU kernel.
    GpuLaunch {
        /// Kernel function table index.
        kernel_id: u32,
        /// Grid dimensions (x, y, z) registers.
        grid: [Reg; 3],
        /// Block dimensions (x, y, z) registers.
        block: [Reg; 3],
        /// Shared memory size register.
        shared_mem: Reg,
        /// CUDA stream register.
        stream: Reg,
        /// Kernel argument registers.
        args: Vec<Reg>,
    },
    /// Sync GPU stream.
    GpuSync {
        /// CUDA stream register to synchronize.
        stream: Reg,
    },
    /// GPU memory copy (H2D, D2H, D2D).
    GpuMemcpy {
        /// Destination register (tensor).
        dst: Reg,
        /// Source register (tensor).
        src: Reg,
        /// Copy direction: 0=H2D, 1=D2H, 2=D2D.
        direction: u8,
    },
    /// GPU memory allocation.
    GpuAlloc {
        /// Destination register for allocated tensor.
        dst: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Device ID register.
        device: Reg,
    },

    // ========================================================================
    // GPU Extended - Streams
    // ========================================================================
    /// Create new GPU stream.
    GpuStreamCreate {
        /// Destination register for stream handle.
        dst: Reg,
    },
    /// Create GPU stream with priority.
    GpuStreamCreateWithPriority {
        /// Destination register for stream handle.
        dst: Reg,
        /// Priority register (lower = higher priority).
        priority: Reg,
    },
    /// Create non-blocking GPU stream.
    GpuStreamCreateNonBlocking {
        /// Destination register for stream handle.
        dst: Reg,
    },
    /// Destroy GPU stream.
    GpuStreamDestroy {
        /// Stream handle register.
        stream: Reg,
    },
    /// Query stream completion status (non-blocking).
    GpuStreamQuery {
        /// Destination register for status (1=complete, 0=executing).
        dst: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Make stream wait for event.
    GpuStreamWaitEvent {
        /// Stream handle register.
        stream: Reg,
        /// Event handle register.
        event: Reg,
    },
    /// Get stream priority.
    GpuStreamGetPriority {
        /// Destination register for priority value.
        dst: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Add callback to stream (called when stream operations complete).
    GpuStreamAddCallback {
        /// Stream handle register.
        stream: Reg,
        /// Callback function table index.
        callback_id: u32,
        /// User data register.
        user_data: Reg,
    },

    // ========================================================================
    // GPU Extended - Events
    // ========================================================================
    /// Create GPU event.
    GpuEventCreate {
        /// Destination register for event handle.
        dst: Reg,
    },
    /// Create GPU event with flags.
    GpuEventCreateWithFlags {
        /// Destination register for event handle.
        dst: Reg,
        /// Flags: 0x01=BlockingSync, 0x02=DisableTiming, 0x04=Interprocess.
        flags: u8,
    },
    /// Destroy GPU event.
    GpuEventDestroy {
        /// Event handle register.
        event: Reg,
    },
    /// Record event on stream.
    GpuEventRecord {
        /// Event handle register.
        event: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Record event with flags.
    GpuEventRecordWithFlags {
        /// Event handle register.
        event: Reg,
        /// Stream handle register.
        stream: Reg,
        /// Flags register.
        flags: u8,
    },
    /// Synchronize on event (blocking).
    GpuEventSynchronize {
        /// Event handle register.
        event: Reg,
    },
    /// Query event status (non-blocking).
    GpuEventQuery {
        /// Destination register for status (1=completed, 0=pending).
        dst: Reg,
        /// Event handle register.
        event: Reg,
    },
    /// Compute elapsed time between events (milliseconds).
    GpuEventElapsed {
        /// Destination register for elapsed time (Float).
        dst: Reg,
        /// Start event register.
        start_event: Reg,
        /// End event register.
        end_event: Reg,
    },

    // ========================================================================
    // GPU Extended - Device Management
    // ========================================================================
    /// Get current device ID.
    GpuGetDevice {
        /// Destination register for device ID.
        dst: Reg,
    },
    /// Set current device.
    GpuSetDevice {
        /// Device ID register.
        device: Reg,
    },
    /// Get device count.
    GpuGetDeviceCount {
        /// Destination register for count.
        dst: Reg,
    },
    /// Get device property.
    GpuGetDeviceProperty {
        /// Destination register for property value.
        dst: Reg,
        /// Device ID register.
        device: Reg,
        /// Property ID: 0=name, 1=compute_cap, 2=multiprocessors, 3=max_threads,
        /// 4=warp_size, 5=global_mem, 6=shared_mem, 7=max_blocks.
        property_id: u8,
    },
    /// Get device memory info.
    GpuGetMemoryInfo {
        /// Destination register for free bytes.
        free: Reg,
        /// Destination register for total bytes.
        total: Reg,
        /// Device ID register.
        device: Reg,
    },
    /// Check if device can access peer memory.
    GpuCanAccessPeer {
        /// Destination register for result (1=can access, 0=cannot).
        dst: Reg,
        /// Device ID register.
        device: Reg,
        /// Peer device ID register.
        peer_device: Reg,
    },
    /// Enable peer memory access between devices.
    GpuEnablePeerAccess {
        /// Device ID register.
        device: Reg,
        /// Peer device ID register.
        peer_device: Reg,
    },
    /// Disable peer memory access.
    GpuDisablePeerAccess {
        /// Device ID register.
        device: Reg,
        /// Peer device ID register.
        peer_device: Reg,
    },
    /// Reset device (free all allocations).
    GpuDeviceReset {
        /// Device ID register.
        device: Reg,
    },
    /// Set device flags.
    GpuSetDeviceFlags {
        /// Flags: 0x01=ScheduleSpin, 0x02=ScheduleYield, 0x04=ScheduleBlocking.
        flags: u8,
    },

    // ========================================================================
    // GPU Extended - Memory Operations
    // ========================================================================
    /// Asynchronous memory copy.
    GpuMemcpyAsync {
        /// Destination register (tensor).
        dst: Reg,
        /// Source register (tensor).
        src: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Copy direction: 0=H2D, 1=D2H, 2=D2D, 3=H2H.
        direction: u8,
        /// Stream handle register.
        stream: Reg,
    },
    /// Free GPU memory.
    GpuFree {
        /// Pointer register.
        ptr: Reg,
    },
    /// Pin host memory for faster transfers.
    GpuPinMemory {
        /// Pointer register.
        ptr: Reg,
        /// Size in bytes register.
        size: Reg,
    },
    /// Unpin previously pinned host memory.
    GpuUnpinMemory {
        /// Pointer register.
        ptr: Reg,
    },
    /// Prefetch memory to device.
    GpuPrefetch {
        /// Pointer register.
        ptr: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Device ID register.
        device: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Set memory to value (synchronous).
    GpuMemset {
        /// Pointer register.
        ptr: Reg,
        /// Value to set.
        value: u8,
        /// Size in bytes register.
        size: Reg,
    },
    /// Set memory to value (asynchronous).
    GpuMemsetAsync {
        /// Pointer register.
        ptr: Reg,
        /// Value to set.
        value: u8,
        /// Size in bytes register.
        size: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// 2D memory copy for pitched allocations.
    GpuMemcpy2D {
        /// Destination register.
        dst: Reg,
        /// Destination pitch register.
        dst_pitch: Reg,
        /// Source register.
        src: Reg,
        /// Source pitch register.
        src_pitch: Reg,
        /// Width register.
        width: Reg,
        /// Height register.
        height: Reg,
        /// Copy direction: 0=H2D, 1=D2H, 2=D2D, 3=H2H.
        direction: u8,
    },
    /// 2D async memory copy.
    GpuMemcpy2DAsync {
        /// Destination register.
        dst: Reg,
        /// Destination pitch register.
        dst_pitch: Reg,
        /// Source register.
        src: Reg,
        /// Source pitch register.
        src_pitch: Reg,
        /// Width register.
        width: Reg,
        /// Height register.
        height: Reg,
        /// Copy direction: 0=H2D, 1=D2H, 2=D2D, 3=H2H.
        direction: u8,
        /// Stream handle register.
        stream: Reg,
    },

    /// Host-to-device memory copy (synchronous, direction-specific).
    GpuMemcpyH2D {
        /// Destination register (device pointer).
        dst: Reg,
        /// Source register (host pointer).
        src: Reg,
        /// Size in bytes register.
        size: Reg,
    },

    /// Device-to-host memory copy (synchronous, direction-specific).
    GpuMemcpyD2H {
        /// Destination register (host pointer).
        dst: Reg,
        /// Source register (device pointer).
        src: Reg,
        /// Size in bytes register.
        size: Reg,
    },

    /// Device-to-device memory copy (synchronous, direction-specific).
    GpuMemcpyD2D {
        /// Destination register (device pointer).
        dst: Reg,
        /// Source register (device pointer).
        src: Reg,
        /// Size in bytes register.
        size: Reg,
    },

    /// Host-to-device async memory copy (direction-specific).
    GpuMemcpyAsyncH2D {
        /// Destination register (device pointer).
        dst: Reg,
        /// Source register (host pointer).
        src: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Stream handle register.
        stream: Reg,
    },

    /// Device-to-host async memory copy (direction-specific).
    GpuMemcpyAsyncD2H {
        /// Destination register (host pointer).
        dst: Reg,
        /// Source register (device pointer).
        src: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Stream handle register.
        stream: Reg,
    },

    // ========================================================================
    // GPU Extended - Unified Memory
    // ========================================================================
    /// Allocate managed memory (accessible from host and device).
    GpuMallocManaged {
        /// Destination register for pointer.
        dst: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Attach flags: 0=Global, 1=Host.
        attach_flags: u8,
    },
    /// Set memory advice for managed memory.
    GpuMemAdvise {
        /// Pointer register.
        ptr: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Advice type: 0=SetReadMostly, 1=UnsetReadMostly, 2=SetPreferredLocation,
        /// 3=UnsetPreferredLocation, 4=SetAccessedBy, 5=UnsetAccessedBy.
        advice: u8,
        /// Device ID register.
        device: Reg,
    },
    /// Asynchronous prefetch for managed memory.
    GpuPrefetchAsync {
        /// Pointer register.
        ptr: Reg,
        /// Size in bytes register.
        size: Reg,
        /// Device ID register.
        device: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Get memory attribute for managed memory.
    GpuMemGetAttribute {
        /// Destination register for attribute value.
        dst: Reg,
        /// Pointer register.
        ptr: Reg,
        /// Attribute ID: 0=Type, 1=Device, 2=BaseAddr, 3=Size.
        attribute: u8,
    },

    // ========================================================================
    // GPU Extended - CUDA Graphs / Metal ICB
    // ========================================================================
    /// Create new graph.
    GpuGraphCreate {
        /// Destination register for graph handle.
        dst: Reg,
    },
    /// Begin capturing operations into graph.
    GpuGraphBeginCapture {
        /// Stream handle register (operations on this stream are captured).
        stream: Reg,
        /// Capture mode: 0=Global, 1=ThreadLocal, 2=Relaxed.
        mode: u8,
    },
    /// End capturing and produce graph.
    GpuGraphEndCapture {
        /// Destination register for graph handle.
        dst: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Instantiate graph into executable form.
    GpuGraphInstantiate {
        /// Destination register for graph exec handle.
        dst: Reg,
        /// Graph handle register.
        graph: Reg,
    },
    /// Launch instantiated graph on stream.
    GpuGraphLaunch {
        /// Graph exec handle register.
        graph_exec: Reg,
        /// Stream handle register.
        stream: Reg,
    },
    /// Destroy graph.
    GpuGraphDestroy {
        /// Graph handle register.
        graph: Reg,
    },
    /// Destroy instantiated graph.
    GpuGraphExecDestroy {
        /// Graph exec handle register.
        graph_exec: Reg,
    },
    /// Update graph exec with new graph.
    GpuGraphExecUpdate {
        /// Graph exec handle register.
        graph_exec: Reg,
        /// New graph handle register.
        graph: Reg,
    },

    // ========================================================================
    // GPU Extended - Profiling
    // ========================================================================
    /// Start profiling range.
    GpuProfileRangeStart {
        /// Range name constant pool index.
        name_id: u32,
    },
    /// End profiling range.
    GpuProfileRangeEnd,
    /// Push profiling marker.
    GpuProfileMarkerPush {
        /// Marker name constant pool index.
        name_id: u32,
    },
    /// Pop profiling marker.
    GpuProfileMarkerPop,

    // ========================================================================
    // GPU Extended - Device Enumeration
    // ========================================================================
    /// Enumerate available GPU devices for a specific backend.
    GpuEnumerateDevices {
        /// Destination register for device list.
        dst: Reg,
        /// Backend type: 0=CUDA, 1=Metal, 2=ROCm, 3=Vulkan.
        backend: u8,
    },

    // ========================================================================
    // GPU Extended - Kernel Execution (Advanced)
    // ========================================================================
    /// Launch cooperative kernel (grid-wide synchronization).
    GpuLaunchCooperative {
        /// Kernel function table index.
        kernel_id: u32,
        /// Grid dimensions (x, y, z) registers.
        grid: [Reg; 3],
        /// Block dimensions (x, y, z) registers.
        block: [Reg; 3],
        /// Shared memory size register.
        shared_mem: Reg,
        /// Stream handle register.
        stream: Reg,
        /// Kernel argument registers.
        args: Vec<Reg>,
    },
    /// Launch kernel across multiple devices.
    GpuLaunchMultiDevice {
        /// Kernel function table index.
        kernel_id: u32,
        /// Device IDs register (array).
        devices: Reg,
        /// Grid dimensions (x, y, z) registers.
        grid: [Reg; 3],
        /// Block dimensions (x, y, z) registers.
        block: [Reg; 3],
        /// Shared memory size register.
        shared_mem: Reg,
        /// Kernel argument registers.
        args: Vec<Reg>,
    },
    /// Synchronize device (block until all operations complete).
    GpuDeviceSync,

    // ========================================================================
    // Additional Tensor Operations
    // ========================================================================
    // Phase 4: TensorFull / TensorFromSlice — see header comment;
    // routed through `TensorExtended` + FillFromArgs / FromSliceArgs.
    /// Create range tensor [start, end) with step.
    TensorArange {
        /// Destination register.
        dst: Reg,
        /// Start value register.
        start: Reg,
        /// End value register.
        end: Reg,
        /// Step value register.
        step: Reg,
        /// Data type.
        dtype: TensorDType,
    },
    /// Create linearly-spaced tensor.
    TensorLinspace {
        /// Destination register.
        dst: Reg,
        /// Start value register.
        start: Reg,
        /// End value register.
        end: Reg,
        /// Number of points register.
        num: Reg,
        /// Data type.
        dtype: TensorDType,
    },
    /// Create random tensor with uniform distribution [0, 1).
    TensorRand {
        /// Destination register.
        dst: Reg,
        /// Shape registers.
        shape: Vec<Reg>,
        /// Data type.
        dtype: TensorDType,
    },
    /// Deep clone tensor.
    TensorClone {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
    },
    /// Create identity matrix.
    TensorIdentity {
        /// Destination register.
        dst: Reg,
        /// Size register (n for n×n matrix).
        size: Reg,
        /// Data type.
        dtype: TensorDType,
    },
    // Phase 4: TensorReshape / TensorTranspose / TensorSlice — see
    // header comment; routed through `TensorExtended` + ReshapeFromArgs
    // / TransposeFromArgs / SliceFromArgs.
    /// Index selection.
    TensorIndex {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Index tensor register.
        indices: Reg,
        /// Axis to index along.
        axis: u8,
    },
    /// Concatenate tensors along axis.
    TensorConcat {
        /// Destination register.
        dst: Reg,
        /// Source tensor registers.
        tensors: Vec<Reg>,
        /// Axis to concatenate along.
        axis: u8,
    },
    /// Stack tensors along new axis.
    TensorStack {
        /// Destination register.
        dst: Reg,
        /// Source tensor registers.
        tensors: Vec<Reg>,
        /// Axis to stack along.
        axis: u8,
    },
    /// Broadcast tensor to shape.
    TensorBroadcast {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Target shape registers.
        shape: Vec<Reg>,
    },
    /// Remove size-1 dimensions.
    TensorSqueeze {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Axes to squeeze (empty = all).
        axes: Vec<u8>,
    },
    /// Element-wise comparison.
    TensorCmp {
        /// Comparison operation.
        op: CompareOp,
        /// Destination register (bool tensor).
        dst: Reg,
        /// Left operand register.
        a: Reg,
        /// Right operand register.
        b: Reg,
    },
    /// Conditional selection: where(cond, x, y).
    TensorWhere {
        /// Destination register.
        dst: Reg,
        /// Condition tensor register.
        cond: Reg,
        /// True-branch tensor register.
        x: Reg,
        /// False-branch tensor register.
        y: Reg,
    },
    /// Clamp values to [min, max].
    TensorClamp {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Minimum value register.
        min: Reg,
        /// Maximum value register.
        max: Reg,
    },
    /// Type cast.
    TensorCast {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Target data type.
        dtype: TensorDType,
    },
    /// Masked fill: fill where mask is true.
    TensorMaskedFill {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Mask tensor register (bool).
        mask: Reg,
        /// Fill value register.
        value: Reg,
    },
    /// Linear interpolation: a + t * (b - a).
    TensorLerp {
        /// Destination register.
        dst: Reg,
        /// Start tensor register.
        a: Reg,
        /// End tensor register.
        b: Reg,
        /// Interpolation factor register.
        t: Reg,
    },
    /// Tensor dot product along axes.
    TensorDot {
        /// Destination register.
        dst: Reg,
        /// Left tensor register.
        a: Reg,
        /// Right tensor register.
        b: Reg,
        /// Axes of a to sum over.
        axes_a: Vec<u8>,
        /// Axes of b to sum over.
        axes_b: Vec<u8>,
    },
    /// Convolution (1D/2D/3D).
    TensorConv {
        /// Destination register.
        dst: Reg,
        /// Input tensor register.
        input: Reg,
        /// Kernel tensor register.
        kernel: Reg,
        /// Optional bias register.
        bias: Option<Reg>,
        /// Stride (per dimension).
        stride: Vec<u8>,
        /// Padding (per dimension).
        padding: Vec<u8>,
        /// Dilation (per dimension).
        dilation: Vec<u8>,
        /// Number of groups.
        groups: u8,
    },
    /// Batched matrix multiplication.
    TensorBatchMatmul {
        /// Destination register.
        dst: Reg,
        /// Left tensor register [..., M, K].
        a: Reg,
        /// Right tensor register [..., K, N].
        b: Reg,
    },
    /// Einstein summation.
    TensorEinsum {
        /// Destination register.
        dst: Reg,
        /// Input tensor registers.
        inputs: Vec<Reg>,
        /// Einsum equation string index in constant pool.
        equation_id: u32,
    },
    /// Outer product.
    TensorOuter {
        /// Destination register.
        dst: Reg,
        /// Left vector register.
        a: Reg,
        /// Right vector register.
        b: Reg,
    },
    /// Triangular solve: solve A @ x = b.
    TensorTriSolve {
        /// Destination register (x).
        dst: Reg,
        /// Matrix A register (triangular).
        a: Reg,
        /// Vector/matrix b register.
        b: Reg,
        /// True = upper triangular, False = lower.
        upper: bool,
    },
    /// Cholesky decomposition.
    TensorCholesky {
        /// Destination register (L or L^T).
        dst: Reg,
        /// Input symmetric positive-definite matrix register.
        src: Reg,
        /// True = upper triangular result, False = lower.
        upper: bool,
    },
    /// Argmax along axis.
    TensorArgmax {
        /// Destination register (index tensor).
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Axis to reduce (-1 = all).
        axis: i8,
        /// Keep dimension as size 1.
        keepdim: bool,
    },
    /// Top-k values and indices.
    TensorTopk {
        /// Destination values register.
        values: Reg,
        /// Destination indices register.
        indices: Reg,
        /// Source tensor register.
        src: Reg,
        /// Number of top elements.
        k: Reg,
        /// Axis to find top-k along.
        axis: i8,
        /// True = largest, False = smallest.
        largest: bool,
    },
    /// Cumulative operation (cumsum, cumprod).
    TensorCumulative {
        /// Cumulative operation type.
        op: TensorCumulativeOp,
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Axis to accumulate along.
        axis: i8,
    },
    /// Softmax along axis.
    TensorSoftmax {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Axis for softmax (-1 = last).
        axis: i8,
    },
    /// Layer normalization.
    TensorLayerNorm {
        /// Destination register.
        dst: Reg,
        /// Input tensor register.
        input: Reg,
        /// Optional gamma (scale) register.
        gamma: Option<Reg>,
        /// Optional beta (bias) register.
        beta: Option<Reg>,
        /// Normalized shape size (last N dims).
        normalized_shape: u32,
        /// Epsilon for numerical stability.
        eps: f32,
    },
    /// Batch normalization.
    TensorBatchNorm {
        /// Destination register.
        dst: Reg,
        /// Input tensor register.
        input: Reg,
        /// Optional gamma (scale) register.
        gamma: Option<Reg>,
        /// Optional beta (bias) register.
        beta: Option<Reg>,
        /// Running mean register.
        running_mean: Option<Reg>,
        /// Running variance register.
        running_var: Option<Reg>,
        /// Training mode flag.
        training: bool,
        /// Momentum for running stats.
        momentum: f32,
        /// Epsilon for numerical stability.
        eps: f32,
    },
    /// RMS normalization.
    TensorRmsNorm {
        /// Destination register.
        dst: Reg,
        /// Input tensor register.
        input: Reg,
        /// Optional gamma (scale) register.
        gamma: Option<Reg>,
        /// Epsilon for numerical stability.
        eps: f32,
    },
    /// Fast Fourier Transform.
    TensorFft {
        /// Destination register (complex tensor).
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// FFT dimension (-1 = last).
        dim: i8,
        /// True = inverse FFT.
        inverse: bool,
    },
    /// Scatter operation.
    TensorScatter {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Index tensor register.
        index: Reg,
        /// Values tensor register.
        values: Reg,
        /// Axis for scatter.
        axis: i8,
        /// Scatter mode: 0=update, 1=add, 2=mul.
        mode: u8,
    },
    /// Pooling operation (max, avg).
    TensorPool {
        /// Pooling operation type.
        op: TensorPoolOp,
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Kernel size per dimension.
        kernel_size: Vec<u8>,
        /// Stride per dimension.
        stride: Vec<u8>,
        /// Padding per dimension.
        padding: Vec<u8>,
    },

    // ========================================================================
    // TensorExtended Operations (via TensorSubOpcode)
    // ========================================================================
    /// Argmin along axis.
    TensorArgmin {
        /// Destination register (index tensor).
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Axis to reduce (-1 = all).
        axis: i8,
        /// Keep reduced dimension.
        keepdim: bool,
    },

    /// General linear system solve: A @ x = B.
    TensorSolve {
        /// Destination register (solution tensor).
        dst: Reg,
        /// Matrix A register.
        a: Reg,
        /// Matrix B register.
        b: Reg,
    },

    /// Gather elements along axis using indices.
    TensorGather {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Index tensor register.
        index: Reg,
        /// Axis for gather operation.
        axis: i8,
    },

    /// General axis permutation.
    TensorPermute {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// New axis order.
        axes: Vec<u8>,
    },

    /// QR decomposition.
    TensorQR {
        /// Q matrix register.
        q: Reg,
        /// R matrix register.
        r: Reg,
        /// Source matrix register.
        src: Reg,
        /// Mode: 0=reduced, 1=complete, 2=r_only.
        mode: u8,
    },

    /// Singular Value Decomposition.
    TensorSVD {
        /// U matrix register.
        u: Reg,
        /// Singular values register.
        s: Reg,
        /// Vh matrix register.
        vh: Reg,
        /// Source matrix register.
        src: Reg,
        /// Compute full matrices.
        full_matrices: bool,
        /// Compute U and Vh.
        compute_uv: bool,
    },

    /// LU decomposition with pivoting.
    TensorLU {
        /// Permutation matrix register.
        p: Reg,
        /// L matrix register.
        l: Reg,
        /// U matrix register.
        u: Reg,
        /// Source matrix register.
        src: Reg,
    },

    /// Eigenvalue decomposition (general).
    TensorEig {
        /// Eigenvalues register.
        eigenvalues: Reg,
        /// Eigenvectors register.
        eigenvectors: Reg,
        /// Source matrix register.
        src: Reg,
        /// Compute eigenvectors.
        compute_v: bool,
    },

    /// Symmetric eigenvalue decomposition.
    TensorEigSymmetric {
        /// Eigenvalues register.
        eigenvalues: Reg,
        /// Eigenvectors register.
        eigenvectors: Reg,
        /// Source matrix register.
        src: Reg,
        /// Use upper triangle.
        upper: bool,
    },

    /// Least squares solve.
    TensorLstsq {
        /// Solution register.
        x: Reg,
        /// Residuals register.
        residuals: Reg,
        /// Rank register.
        rank: Reg,
        /// Singular values register.
        s: Reg,
        /// Matrix A register.
        a: Reg,
        /// Matrix B register.
        b: Reg,
        /// Reciprocal condition number cutoff.
        rcond: f64,
    },

    /// Matrix determinant.
    TensorDet {
        /// Destination register.
        dst: Reg,
        /// Source matrix register.
        src: Reg,
    },

    /// Matrix trace.
    TensorTrace {
        /// Destination register.
        dst: Reg,
        /// Source matrix register.
        src: Reg,
    },

    /// Matrix/vector norm.
    TensorNorm {
        /// Destination register.
        dst: Reg,
        /// Source tensor register.
        src: Reg,
        /// Norm order: -2=min singular, -1=inf, 0=Frobenius, 1=1-norm, 2=2-norm.
        ord: i8,
    },

    // ========================================================================
    // V-LLSI System Operations
    // ========================================================================
    /// Raw Linux syscall: `dst = syscall(num, a1, a2, a3, a4, a5, a6)`
    /// In VBC interpreter: dispatches to libc syscall
    /// In AOT: compiles to inline syscall instruction
    SyscallLinux {
        /// Destination register for syscall return value.
        dst: Reg,
        /// Syscall number register.
        num: Reg,
        /// Argument 1 register.
        a1: Reg,
        /// Argument 2 register.
        a2: Reg,
        /// Argument 3 register.
        a3: Reg,
        /// Argument 4 register.
        a4: Reg,
        /// Argument 5 register.
        a5: Reg,
        /// Argument 6 register.
        a6: Reg,
    },

    /// Memory map region: `dst = mmap(addr, len, prot, flags, fd, offset)`
    /// Returns pointer to mapped region or error code.
    Mmap {
        /// Destination register for mapped address or error.
        dst: Reg,
        /// Address hint register (0 for kernel choice).
        addr: Reg,
        /// Length register.
        len: Reg,
        /// Protection flags register (PROT_READ, PROT_WRITE, PROT_EXEC).
        prot: Reg,
        /// Mapping flags register (MAP_PRIVATE, MAP_ANONYMOUS, etc.).
        flags: Reg,
        /// File descriptor register (-1 for anonymous).
        fd: Reg,
        /// File offset register.
        offset: Reg,
    },

    /// Unmap memory region: `result = munmap(addr, len)`
    /// Returns 0 on success, -1 on error.
    Munmap {
        /// Destination register for result.
        dst: Reg,
        /// Address of region to unmap.
        addr: Reg,
        /// Length of region to unmap.
        len: Reg,
    },

    /// Atomic load: `dst = atomic_load(ptr, ordering, size)`
    /// Ordering: 0=Relaxed, 1=Acquire, 2=SeqCst
    /// Size: 1=u8, 2=u16, 4=u32, 8=u64
    AtomicLoad {
        /// Destination register.
        dst: Reg,
        /// Pointer to load from.
        ptr: Reg,
        /// Memory ordering (0=Relaxed, 1=Acquire, 2=SeqCst).
        ordering: u8,
        /// Size in bytes (1, 2, 4, or 8).
        size: u8,
    },

    /// Atomic store: `atomic_store(ptr, val, ordering, size)`
    /// Ordering: 0=Relaxed, 1=Release, 2=SeqCst
    /// Size: 1=u8, 2=u16, 4=u32, 8=u64
    AtomicStore {
        /// Pointer to store to.
        ptr: Reg,
        /// Value to store.
        val: Reg,
        /// Memory ordering (0=Relaxed, 1=Release, 2=SeqCst).
        ordering: u8,
        /// Size in bytes (1, 2, 4, or 8).
        size: u8,
    },

    /// Atomic compare-and-swap: `dst = atomic_cas(ptr, expected, desired, ordering, size)`
    /// Returns the original value at ptr. Success if returned == expected.
    /// Size: 1=u8, 2=u16, 4=u32, 8=u64
    AtomicCas {
        /// Destination register (original value).
        dst: Reg,
        /// Pointer to the atomic location.
        ptr: Reg,
        /// Expected value register.
        expected: Reg,
        /// Desired new value register.
        desired: Reg,
        /// Memory ordering (0=Relaxed, 1=Acquire, 2=Release, 3=AcqRel, 4=SeqCst).
        ordering: u8,
        /// Size in bytes (1, 2, 4, or 8).
        size: u8,
    },

    /// Memory fence: `fence(ordering)`
    /// Ordering: 0=Relaxed, 1=Acquire, 2=Release, 3=AcqRel, 4=SeqCst
    AtomicFence {
        /// Memory ordering.
        ordering: u8,
    },

    /// Submit I/O operations to IOEngine: `token = io_submit(engine, ops)`
    /// Returns submission token for later polling.
    IoSubmit {
        /// Destination register for submission token.
        dst: Reg,
        /// IOEngine handle register.
        engine: Reg,
        /// Operations list register.
        ops: Reg,
    },

    /// Poll IOEngine for completions: `results = io_poll(engine, timeout)`
    /// Returns completed operations or empty list if timeout.
    IoPoll {
        /// Destination register for completion results.
        dst: Reg,
        /// IOEngine handle register.
        engine: Reg,
        /// Timeout in nanoseconds register.
        timeout: Reg,
    },

    /// Get thread-local storage: `dst = tls_get(slot)`
    /// Retrieves value from TLS slot.
    TlsGet {
        /// Destination register.
        dst: Reg,
        /// TLS slot index register.
        slot: Reg,
    },

    /// Set thread-local storage: `tls_set(slot, val)`
    /// Stores value into TLS slot.
    TlsSet {
        /// TLS slot index register.
        slot: Reg,
        /// Value to store register.
        val: Reg,
    },

    // ========================================================================
    // Arithmetic Extended
    // ========================================================================
    /// Arithmetic extended operations.
    ///
    /// Uses sub-opcodes for different arithmetic operations:
    /// - Checked arithmetic (CheckedAddI, CheckedSubI, etc.)
    /// - Overflowing arithmetic (OverflowingAddI, OverflowingSubI, etc.)
    /// - Polymorphic arithmetic (PolyAdd, PolySub, etc.)
    ArithExtended {
        /// Arithmetic sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Tensor Extended
    // ========================================================================
    /// Tensor extended operations.
    ///
    /// Uses sub-opcodes for advanced tensor operations:
    /// - Matrix decompositions (QR, SVD, LU, Eig, etc.)
    /// - Linear algebra (Solve, TriSolve, Inverse, etc.)
    /// - Matrix properties (Det, Rank, Cond, Norm, Trace)
    TensorExtended {
        /// Tensor sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Math Extended
    // ========================================================================
    /// Math extended operations for transcendental and special functions.
    ///
    /// Uses MathSubOpcode for zero-cost dispatch (~2ns) of 72+ math operations:
    /// - Trigonometric (sin, cos, tan, asin, acos, atan, atan2)
    /// - Hyperbolic (sinh, cosh, tanh, asinh, acosh, atanh)
    /// - Exponential/Logarithmic (exp, exp2, expm1, log, log2, log10, log1p, pow, powi)
    /// - Root/Power (sqrt, cbrt, hypot)
    /// - Rounding (floor, ceil, round, trunc)
    /// - Special (abs, copysign, fma, fmod, remainder, fdim, minnum, maxnum)
    /// - Classification (is_nan, is_infinite, is_finite)
    ///
    /// All operations map 1:1 to LLVM intrinsics for AOT compilation.
    MathExtended {
        /// Math sub-opcode (MathSubOpcode as u8).
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // SIMD Extended
    // ========================================================================
    /// SIMD extended operations for platform-agnostic vector operations.
    ///
    /// Uses SimdSubOpcode for zero-cost dispatch (~2ns) of SIMD operations:
    /// - Arithmetic (Add, Sub, Mul, Div, FMA)
    /// - Comparison (Min, Max, Eq, Lt, Le, Gt, Ge)
    /// - Data movement (Splat, Broadcast, Shuffle, Extract, Insert)
    /// - Reductions (ReduceAdd, ReduceMul, ReduceMin, ReduceMax)
    /// - Type conversion (CvtIntToFloat, CvtFloatToInt)
    ///
    /// Provides fallback scalar implementations for portability.
    SimdExtended {
        /// SIMD sub-opcode (SimdSubOpcode as u8).
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Char Extended
    // ========================================================================
    /// Character extended operations for classification and conversion.
    ///
    /// Uses CharSubOpcode for zero-cost dispatch (~2ns) of character operations:
    /// - ASCII classification (IsAlphabetic, IsDigit, IsAlphanumeric, IsWhitespace, etc.)
    /// - Unicode classification (IsAlphabeticUnicode, IsNumericUnicode, etc.)
    /// - Case conversion (ToUpper, ToLower, ToTitlecase)
    /// - Character properties (IsControl, IsPunctuation, IsSymbol)
    ///
    /// Optimized for ASCII with Unicode fallbacks.
    CharExtended {
        /// Char sub-opcode (CharSubOpcode as u8).
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // CBGR Extended
    // ========================================================================
    /// CBGR (Capability-Based Generational References) extended operations.
    ///
    /// Uses CbgrSubOpcode for zero-cost dispatch (~2ns) of memory safety operations:
    /// - Reference creation (RefSlice, RefInterior, RefProject)
    /// - Capability manipulation (CapAttenuate, CapTransfer, CapRevoke)
    /// - Generation tracking (GenCheck, GenInvalidate)
    /// - Slice operations (SliceLen, Unslice, SplitAt)
    /// - Lifetime/epoch management (EpochBegin, EpochEnd)
    ///
    /// Core primitive for Verum's memory safety model.
    CbgrExtended {
        /// CBGR sub-opcode (CbgrSubOpcode as u8).
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Text Extended
    // ========================================================================
    /// Text extended operations.
    ///
    /// Uses TextSubOpcode for zero-cost dispatch (~2ns) of text operations:
    /// - Text creation (Copy)
    /// - Parsing (ParseInt, ParseFloat)
    /// - Conversion (IntToText, FloatToText)
    /// - Properties (ByteLen, CharLen, IsEmpty, IsUtf8)
    ///
    /// Opcode: 0x79 (TextExtended)
    TextExtended {
        /// Text sub-opcode (TextSubOpcode as u8).
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Cubical Extended
    // ========================================================================
    /// Cubical type theory extended operations.
    ///
    /// Uses CubicalSubOpcode for cubical type theory operations:
    /// - Path construction (PathRefl, PathLambda, PathApp, PathSym, PathTrans, PathAp)
    /// - Transport and composition (Transport, Hcomp)
    /// - Interval operations (IntervalI0, IntervalI1, IntervalMeet, IntervalJoin, IntervalRev)
    /// - Univalence (Ua, UaInv, EquivFwd, EquivBwd)
    CubicalExtended {
        /// Cubical sub-opcode (CubicalSubOpcode as u8).
        sub_op: u8,
        /// Destination register.
        dst: Reg,
        /// Argument registers.
        args: Vec<Reg>,
    },

    // ========================================================================
    // GPU Extended
    // ========================================================================
    /// GPU extended operations.
    ///
    /// Uses sub-opcodes for GPU operations:
    /// - Device management (GetDevice, SetDevice, DeviceReset)
    /// - Memory (Allocate, Free, CopyHostToDevice, CopyDeviceToHost)
    /// - Streams (StreamCreate, StreamDestroy, StreamSynchronize)
    /// - Kernel launch (LaunchKernel)
    GpuExtended {
        /// GPU sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // FFI Extended
    // ========================================================================
    /// FFI extended operations.
    ///
    /// Uses sub-opcodes for different FFI operations:
    /// - LoadSymbol, CallFfiC, CallFfiStdcall, etc.
    FfiExtended {
        /// FFI sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Family gateways (T0852) — the honest homes for the operations
    // that used to squat in FfiExtended's SystemSubOpcode pocket.
    // Same envelope wire format as FfiExtended.
    // ========================================================================
    /// Time-clock operations (`TimeSubOpcode`).
    TimeExtended {
        /// Time sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },
    /// POSIX-process operations (`SysSubOpcode`).
    SysExtended {
        /// Sys sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },
    /// Mach kernel operations (`MachSubOpcode`).
    MachExtended {
        /// Mach sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },
    /// Cross-platform synchronization (`SyncSubOpcode`).
    SyncExtended {
        /// Sync sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Generic Extended (#167 Part A)
    // ========================================================================
    /// General-purpose extension instruction.
    ///
    /// Encoded as `[0x1F (Opcode::Extended)] [sub_op:u8] [operand_len:u8]
    /// [operands...]`. The `sub_op` byte selects the extended-instruction
    /// kind from the 256-entry sub-op space carved out of what was
    /// previously the reserved `IntArith1F` opcode slot. This is the
    /// home for new first-class instructions that don't fit any
    /// existing extension namespace (Math/Tensor/Cbgr/Ffi/etc.).
    ///
    /// Defined sub-ops:
    /// - 0x00 — reserved no-op (forward-compat anchor; encoder must
    ///  never emit, decoder accepts and skips its operands).
    ///
    /// Future sub-ops (#167 Part B + later work) will land here as
    /// they're wired through codegen / interpreter / LLVM.
    Extended {
        /// Extension sub-opcode (`ExtendedSubOpcode`).
        sub_op: u8,
        /// Operand bytes (length-prefixed; decoded by handler).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Memory Extended
    // ========================================================================
    /// Memory extended operations for heap allocation.
    ///
    /// Uses sub-opcodes for different memory operations:
    /// - 0x00: alloc - allocate heap memory
    /// - 0x01: alloc_zeroed - allocate zeroed heap memory
    /// - 0x02: dealloc - deallocate heap memory
    /// - 0x03: realloc - reallocate heap memory
    /// - 0x04: swap - swap two values in place
    /// - 0x05: replace - replace value and return old
    MemExtended {
        /// Memory sub-opcode.
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    // ========================================================================
    // Logging Extended
    // ========================================================================
    /// Logging extended operations.
    ///
    /// Uses LogSubOpcode for structured logging:
    /// - Info, Warning, Error, Debug levels
    ///
    /// Opcode: 0xBE (LogExtended)
    LogExtended {
        /// Log sub-opcode (LogSubOpcode as u8).
        sub_op: u8,
        /// Operand bytes (decoded by interpreter).
        operands: Vec<u8>,
    },

    /// Loop optimization hint marker. No-op for interpreter.
    /// LLVM codegen reads this to attach loop metadata.
    LoopHint {
        /// Loop hints (unroll, vectorize).
        hints: crate::module::LoopHints,
    },

    /// Branch likelihood hint. No-op for interpreter.
    /// LLVM codegen uses this for branch weight metadata.
    BranchHint {
        /// true = @likely, false = @unlikely
        likely: bool,
    },

    /// Prefetch hint. No-op for interpreter.
    /// LLVM codegen emits `llvm.prefetch` intrinsic.
    PrefetchHint {
        /// Address register to prefetch.
        addr: Reg,
        /// true = read, false = write
        is_read: bool,
        /// Locality hint 0-3
        locality: u8,
    },

    /// Optimization barrier. Prevents optimizations across this point.
    /// LLVM codegen emits an inline asm barrier.
    OptBarrier {
        /// Register whose value must not be optimized away.
        reg: Reg,
    },

    /// Raw bytecode (for opcodes not yet decoded).
    Raw {
        /// Opcode byte value.
        opcode: Opcode,
        /// Raw operand bytes.
        data: Vec<u8>,
    },
    /// Dispose of an unobserved pending exception using its producer's ownership.
    DiscardException {
        /// Destination of the Unit value for the discarded binding.
        dst: Reg,
    },
    /// Forward the existing pending exception without publishing its value.
    RethrowException,
    /// VBC 2.147 integer operation with a common declared input type.
    BoundedInteger {
        /// Operation and result convention.
        op: BoundedIntegerOp,
        /// Receives Maybe<T> or T.
        dst: Reg,
        /// Left operand.
        a: Reg,
        /// Right operand.
        b: Reg,
        /// Width and signedness, after optional generic substitution.
        type_ref: TypeRef,
    },
}

// ============================================================================
// Supporting Enums for Instructions
// ============================================================================

impl Instruction {
    /// Direct executable dependencies of a body, including callable values installed for later use.
    pub fn direct_callable_operands(&self) -> impl Iterator<Item = &u32> {
        let direct = match self {
            Self::Call { func_id, .. } | Self::TailCall { func_id, .. } | Self::NewClosure { func_id, .. }
            | Self::CallG { func_id, .. } | Self::GenCreate { func_id, .. } | Self::Spawn { func_id, .. } => Some(func_id),
            _ => None,
        };
        let table = match self {
            Self::ProvideContextMethods { methods, .. } => methods.as_slice(),
            _ => &[],
        };
        direct.into_iter().chain(table.iter().map(|method| &method.0))
    }

    /// Visit function IDs in place for remapping, including every target in a
    /// `ProvideContextMethods` table in declaration order.
    pub fn direct_callable_operands_mut(&mut self) -> impl Iterator<Item = &mut u32> {
        let (direct, table): (Option<&mut u32>, &mut [crate::module::FunctionId]) = match self {
            Self::Call { func_id, .. } | Self::TailCall { func_id, .. } | Self::NewClosure { func_id, .. }
            | Self::CallG { func_id, .. } | Self::GenCreate { func_id, .. } | Self::Spawn { func_id, .. } => (Some(func_id), &mut []),
            Self::ProvideContextMethods { methods, .. } => (None, methods.as_mut_slice()),
            _ => (None, &mut []),
        };
        direct.into_iter().chain(table.iter_mut().map(|method| &mut method.0))
    }

    /// Results whose semantic type is fixed by the VBC operation itself.
    /// Numeric loads and arithmetic carry several source types through the same
    /// representation and therefore cannot establish a declaration here.
    pub fn intrinsic_result_type(&self) -> Option<(Reg, TypeRef)> {
        let (destination, ty) = match self {
            Self::Len { dst, .. } => (*dst, crate::types::TypeId::I64),
            // The declared stride and resize results are independent of T.
            // Reading a slot or constructing another List still needs its type witness.
            Self::MemExtended { sub_op, operands } => {
                use crate::encoding::decode_exact_registers;
                match MemSubOpcode::from_byte(*sub_op)? {
                    MemSubOpcode::ListStorageStride => {
                        let [dst, _] = decode_exact_registers(operands, "List stride").ok()?;
                        (dst, crate::types::TypeId::INT)
                    }
                    MemSubOpcode::ListStorageResize => {
                        let [dst, _, _] = decode_exact_registers(operands, "List resize").ok()?;
                        (dst, crate::types::TypeId::BOOL)
                    }
                    MemSubOpcode::MapProbeHash => {
                        let ([dst, ..], _, _) = crate::encoding::decode_map_probe(operands, 0, |_| {}).ok()?;
                        (dst, crate::types::TypeId::INT)
                    }
                    MemSubOpcode::MapProbeKey => {
                        let ([dst, ..], _, _, _, _) = crate::encoding::decode_map_probe_key(operands, 0, |_| {}).ok()?;
                        (dst, crate::types::TypeId::INT)
                    }
                    _ => return None,
                }
            }
            Self::TextExtended { sub_op, operands }
                if TextSubOpcode::from_byte(*sub_op) == Some(TextSubOpcode::AsBytes) =>
            {
                let mut cursor = 0;
                let dst = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                let src = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() || dst.0 > Reg::MAX || src.0 > Reg::MAX
                    || cursor != crate::encoding::reg_size(dst) + crate::encoding::reg_size(src)
                {
                    return None;
                }
                return Some((dst, TextSubOpcode::as_bytes_result()));
            }
            Self::TextExtended { sub_op, operands }
                if matches!(
                    TextSubOpcode::from_byte(*sub_op),
                    Some(
                        TextSubOpcode::HasPrefix
                            | TextSubOpcode::HasSuffix
                            | TextSubOpcode::Trim
                            | TextSubOpcode::Split
                            | TextSubOpcode::Eq
                            | TextSubOpcode::Cmp
                    )
                ) =>
            {
                let [dst, _, _] =
                    crate::encoding::decode_text_ternary(operands, "Text op").ok()?;
                return match TextSubOpcode::from_byte(*sub_op)? {
                    TextSubOpcode::HasPrefix
                    | TextSubOpcode::HasSuffix
                    | TextSubOpcode::Eq => Some((dst, TypeRef::Concrete(crate::types::TypeId::BOOL))),
                    TextSubOpcode::Trim => Some((dst, TypeRef::Concrete(crate::types::TypeId::TEXT))),
                    TextSubOpcode::Cmp => Some((dst, TypeRef::Concrete(crate::types::TypeId::INT))),
                    TextSubOpcode::Split => Some((
                        dst,
                        TypeRef::Instantiated {
                            base: crate::types::TypeId::LIST,
                            args: vec![TypeRef::Concrete(crate::types::TypeId::TEXT)],
                        },
                    )),
                    _ => None,
                };
            }
            Self::TextExtended { sub_op, operands }
                if TextSubOpcode::from_byte(*sub_op) == Some(TextSubOpcode::FxHash) =>
            {
                let [dst, _] =
                    crate::encoding::decode_text_binary(operands, "Text FxHash").ok()?;
                return Some((dst, TypeRef::Concrete(crate::types::TypeId::INT)));
            }
            Self::Extended { sub_op, operands } => {
                let (inputs, ty) = ExtendedSubOpcode::from_byte(*sub_op)?.script_value_signature()?;
                let mut cursor = 0;
                let destination = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                for _ in 0..inputs {
                    crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                }
                if cursor != operands.len() { return None; }
                (destination, ty)
            }
            Self::CbgrExtended { sub_op, operands }
                if CbgrSubOpcode::from_byte(*sub_op) == Some(CbgrSubOpcode::GetStats) =>
            {
                let dst = crate::encoding::decode_cbgr_stats_destination(operands, &mut 0).ok()?;
                return Some((dst, reference_counts_type()));
            }
            Self::CbgrExtended { sub_op, operands }
                if CbgrSubOpcode::from_byte(*sub_op) == Some(CbgrSubOpcode::SliceLen) =>
            {
                let mut cursor = 0;
                let destination = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() {
                    return None;
                }
                (destination, crate::types::TypeId::I64)
            }
            Self::ArithExtended { sub_op, operands }
                if matches!(
                    ArithSubOpcode::from_byte(*sub_op),
                    Some(
                        ArithSubOpcode::CheckedAddU
                            | ArithSubOpcode::CheckedSubU
                            | ArithSubOpcode::CheckedMulU
                    )
                ) =>
            {
                let mut cursor = 0;
                let destination = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() {
                    return None;
                }
                return Some((
                    destination,
                    TypeRef::Instantiated {
                        base: crate::types::TypeId::MAYBE,
                        args: vec![TypeRef::Concrete(crate::types::TypeId::U64)],
                    },
                ));
            }
            Self::TargetHasAtomic { dst, .. } | Self::TargetHasFeature { dst, .. } => {
                (*dst, crate::types::TypeId::BOOL)
            }
            Self::SysExtended { sub_op, operands }
                if SysSubOpcode::from_byte(*sub_op) == Some(SysSubOpcode::DebugDisassemble) =>
            {
                let [dst, _] = crate::encoding::decode_disassembly(operands, &mut 0).ok()?;
                (dst, crate::types::TypeId::TEXT)
            }
            Self::SysExtended { sub_op, operands } => {
                let ty = match SysSubOpcode::from_byte(*sub_op)? {
                    SysSubOpcode::DebugInstructionCount => crate::types::TypeId::U64,
                    SysSubOpcode::DebugResetInstructionCount => crate::types::TypeId::UNIT,
                    _ => return None,
                };
                let dst = crate::encoding::decode_instruction_counter_destination(operands, &mut 0).ok()?;
                (dst, ty)
            }
            Self::TimeExtended { sub_op, operands }
                if TimeSubOpcode::from_byte(*sub_op) == Some(TimeSubOpcode::Rdtscp) =>
            {
                let dst = crate::encoding::decode_rdtscp(operands, &mut 0).ok()?;
                return Some((dst, crate::target::rdtscp_result()));
            }
            Self::BoundedInteger { op, dst, type_ref, .. } => {
                let result = if op.checked() {
                    TypeRef::Instantiated {
                        base: crate::types::TypeId::MAYBE,
                        args: vec![type_ref.clone()],
                    }
                } else {
                    type_ref.clone()
                };
                return Some((*dst, result));
            }
            Self::Exp10 { dst, type_ref, .. } => return Some((*dst, type_ref.clone())),
            Self::InitMemory { dst, type_ref, .. } => return Some((*dst, type_ref.clone())),
            Self::RemQuo { dst, type_ref, .. } => return Some((*dst, TypeRef::Tuple(vec![
                type_ref.clone(), TypeRef::Concrete(crate::types::TypeId::I64),
            ]))),
            Self::TypeIdentity { dst, .. } => (*dst, crate::types::TypeId::U64),
            Self::TypeLayout { dst, .. } | Self::TypeResource { dst, .. } => {
                (*dst, crate::types::TypeId::INT)
            }
            Self::TypeInspect { dst, query, type_ref } => match query {
                TypeInspection::Name => (*dst, crate::types::TypeId::TEXT),
                TypeInspection::NeedsDrop => (*dst, crate::types::TypeId::BOOL),
                TypeInspection::Min | TypeInspection::Max => return Some((*dst, type_ref.clone())),
            },
            Self::ToString { dst, .. } | Self::Concat { dst, .. } => {
                (*dst, crate::types::TypeId::TEXT)
            }
            Self::CmpI { dst, .. } | Self::CmpF { dst, .. } | Self::CmpU { dst, .. } => {
                (*dst, crate::types::TypeId::BOOL)
            }
            _ => return None,
        };
        Some((destination, TypeRef::Concrete(ty)))
    }
}

/// Binary integer operations.
///
/// Add/Sub/Mul wrap identically under signed and unsigned semantics
/// at the bit level, so a single opcode covers both. Div/Mod do
/// NOT — `(u64::MAX)/10 ≠ (i64)(-1)/10` — and the language exposes
/// `UInt{8,16,32,64}` / `USize` / `Byte` as proper unsigned types.
/// `UDiv` / `UMod` carry the unsignedness on the operation; the
/// codegen picks them when the inferred operand type is unsigned
/// (mirrors the `Shr` → `Ushr` precedent for arithmetic-vs-logical
/// shifts).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinaryIntOp {
    /// Addition.
    Add,
    /// Subtraction.
    Sub,
    /// Multiplication.
    Mul,
    /// Signed division.
    Div,
    /// Signed modulo.
    Mod,
    /// Power.
    Pow,
    /// Unsigned division (operands reinterpreted as `u64`).
    UDiv,
    /// Unsigned modulo (operands reinterpreted as `u64`).
    UMod,
}

/// Binary float operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinaryFloatOp {
    /// Addition.
    Add,
    /// Subtraction.
    Sub,
    /// Multiplication.
    Mul,
    /// Division.
    Div,
    /// Power.
    Pow,
    /// Modulo.
    Mod,
}

/// Binary generic operations (via protocol).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinaryGenericOp {
    /// Add protocol.
    Add,
    /// Sub protocol.
    Sub,
    /// Mul protocol.
    Mul,
    /// Div protocol.
    Div,
}

/// Float to Int conversion modes.
///
/// Specifies how floating-point values should be rounded when converting to integers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[repr(u8)]
pub enum FloatToIntMode {
    /// Truncate toward zero (default): 3.7 → 3, -3.7 → -3
    #[default]
    Trunc = 0,
    /// Floor (round toward negative infinity): 3.7 → 3, -3.7 → -4
    Floor = 1,
    /// Ceiling (round toward positive infinity): 3.7 → 4, -3.7 → -3
    Ceil = 2,
    /// Round to nearest integer (half away from zero): 3.5 → 4, -3.5 → -4
    Round = 3,
}

impl FloatToIntMode {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Trunc),
            1 => Some(Self::Floor),
            2 => Some(Self::Ceil),
            3 => Some(Self::Round),
            _ => None,
        }
    }

    /// Converts to byte value.
    pub fn to_byte(self) -> u8 {
        self as u8
    }
}

/// Unary integer operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum UnaryIntOp {
    /// Negate.
    Neg,
    /// Absolute value.
    Abs,
    /// Increment.
    Inc,
    /// Decrement.
    Dec,
}

/// Unary float operations.
///
/// Sub-opcode encoding for NegF (0x25) instruction:
/// - Basic (0-10): Neg, Abs, Sqrt, Exp, Log, Sin, Cos, Tan, Floor, Ceil, Round
/// - Inverse trig (11-13): Asin, Acos, Atan
/// - Hyperbolic (14-16): Sinh, Cosh, Tanh
/// - Inverse hyperbolic (17-19): Asinh, Acosh, Atanh
/// - Log/exp variants (20-22): Log10, Log2, Exp2
/// - Special (23-29): Cbrt, Expm1, Ln1p, Signum, Trunc, Fract, Recip
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum UnaryFloatOp {
    // Basic operations (0-10)
    /// Negate.
    Neg = 0,
    /// Absolute value.
    Abs = 1,
    /// Square root.
    Sqrt = 2,
    /// Natural exponential (e^x).
    Exp = 3,
    /// Natural log (ln).
    Log = 4,
    /// Sine.
    Sin = 5,
    /// Cosine.
    Cos = 6,
    /// Tangent.
    Tan = 7,
    /// Floor (round down).
    Floor = 8,
    /// Ceiling (round up).
    Ceil = 9,
    /// Round to nearest.
    Round = 10,

    // Inverse trigonometric (11-13)
    /// Inverse sine (arcsin).
    Asin = 11,
    /// Inverse cosine (arccos).
    Acos = 12,
    /// Inverse tangent (arctan).
    Atan = 13,

    // Hyperbolic (14-16)
    /// Hyperbolic sine.
    Sinh = 14,
    /// Hyperbolic cosine.
    Cosh = 15,
    /// Hyperbolic tangent.
    Tanh = 16,

    // Inverse hyperbolic (17-19)
    /// Inverse hyperbolic sine.
    Asinh = 17,
    /// Inverse hyperbolic cosine.
    Acosh = 18,
    /// Inverse hyperbolic tangent.
    Atanh = 19,

    // Logarithm and exponential variants (20-22)
    /// Base-10 logarithm.
    Log10 = 20,
    /// Base-2 logarithm.
    Log2 = 21,
    /// Base-2 exponential (2^x).
    Exp2 = 22,

    // Special functions (23-29)
    /// Cube root.
    Cbrt = 23,
    /// exp(x) - 1, accurate for small x.
    Expm1 = 24,
    /// ln(1 + x), accurate for small x.
    Ln1p = 25,
    /// Sign function (-1, 0, or 1).
    Signum = 26,
    /// Truncate toward zero.
    Trunc = 27,
    /// Fractional part.
    Fract = 28,
    /// Reciprocal (1/x).
    Recip = 29,
}

/// Bitwise operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BitwiseOp {
    /// Bitwise AND.
    And,
    /// Bitwise OR.
    Or,
    /// Bitwise XOR.
    Xor,
    /// Bitwise NOT (unary, b is ignored).
    Not,
    /// Shift left.
    Shl,
    /// Arithmetic shift right.
    Shr,
    /// Logical shift right.
    Ushr,
}

/// Comparison operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CompareOp {
    /// Equal.
    Eq = 0x00,
    /// Not equal.
    Ne = 0x01,
    /// Less than.
    Lt = 0x02,
    /// Less or equal.
    Le = 0x03,
    /// Greater than.
    Gt = 0x04,
    /// Greater or equal.
    Ge = 0x05,
}

impl CompareOp {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::Eq,
            0x01 => Self::Ne,
            0x02 => Self::Lt,
            0x03 => Self::Le,
            0x04 => Self::Gt,
            0x05 => Self::Ge,
            _ => Self::Eq, // Default
        }
    }
}

impl TryFrom<u8> for CompareOp {
    type Error = ();

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        Ok(Self::from_byte(value))
    }
}

/// Maximum simultaneous recording guards on one execution stack in both tiers.
pub const MAX_RECORDING_GUARDS: usize = 256;

/// Gradient mode for autodiff.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GradMode {
    /// Reverse-mode (VJP) - efficient for few outputs.
    Reverse,
    /// Forward-mode (JVP) - efficient for few inputs.
    Forward,
    /// Compiler chooses optimal mode.
    Auto,
}

/// Tensor data type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorDType {
    /// 64-bit float.
    F64 = 0x00,
    /// 32-bit float.
    F32 = 0x01,
    /// 16-bit float.
    F16 = 0x02,
    /// bfloat16.
    BF16 = 0x03,
    /// 64-bit integer.
    I64 = 0x04,
    /// 32-bit integer.
    I32 = 0x05,
    /// 16-bit integer.
    I16 = 0x06,
    /// 8-bit integer.
    I8 = 0x07,
    /// 64-bit unsigned.
    U64 = 0x08,
    /// 32-bit unsigned.
    U32 = 0x09,
    /// 16-bit unsigned.
    U16 = 0x0A,
    /// 8-bit unsigned.
    U8 = 0x0B,
    /// Boolean.
    Bool = 0x0C,
    /// Complex 64.
    Complex64 = 0x0D,
    /// Complex 128.
    Complex128 = 0x0E,
}

impl TensorDType {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::F64,
            0x01 => Self::F32,
            0x02 => Self::F16,
            0x03 => Self::BF16,
            0x04 => Self::I64,
            0x05 => Self::I32,
            0x06 => Self::I16,
            0x07 => Self::I8,
            0x08 => Self::U64,
            0x09 => Self::U32,
            0x0A => Self::U16,
            0x0B => Self::U8,
            0x0C => Self::Bool,
            0x0D => Self::Complex64,
            0x0E => Self::Complex128,
            _ => Self::F64, // Default
        }
    }
}

/// Properties read directly from the issued tensor handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TensorGeometryField {
    /// Number of axes.
    Rank = 0,
    /// Physical scalar encoding, using the canonical DType code.
    Dtype = 1,
    /// Length of an existing axis.
    Extent = 2,
    /// Signed stride of an existing axis, in elements.
    Stride = 3,
    /// Non-reusable incarnation issued for this kernel result.
    Generation = 4,
    /// Allocated payload bytes, excluding the descriptor.
    StorageBytes = 5,
    /// Owners of the payload allocation at the instant of the read.
    StorageOwners = 6,
    /// Address of the first logical element of a live CPU tensor, or zero for an empty view.
    DataAddress = 7,
    /// As DataAddress, requiring a unique, writable allocation.
    DataAddressMut = 8,
}

impl TensorGeometryField {
    /// Decode the storage query, rejecting unknown field codes.
    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Rank), 1 => Some(Self::Dtype),
            2 => Some(Self::Extent), 3 => Some(Self::Stride),
            4 => Some(Self::Generation), 5 => Some(Self::StorageBytes),
            6 => Some(Self::StorageOwners), 7 => Some(Self::DataAddress),
            8 => Some(Self::DataAddressMut), _ => None,
        }
    }

    /// Extents and strides select one axis of the tensor.
    pub fn needs_axis(self) -> bool { matches!(self, Self::Extent | Self::Stride) }

    /// A legacy module may ask for dimensions, but cannot expose an address.
    pub fn borrows_address(self) -> bool {
        matches!(self, Self::DataAddress | Self::DataAddressMut)
    }
}

/// Tensor binary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorBinaryOp {
    /// Element-wise add.
    Add = 0x00,
    /// Element-wise subtract.
    Sub = 0x01,
    /// Element-wise multiply.
    Mul = 0x02,
    /// Element-wise divide.
    Div = 0x03,
    /// Element-wise power.
    Pow = 0x04,
    /// Element-wise modulo.
    Mod = 0x05,
    /// Element-wise min.
    Min = 0x06,
    /// Element-wise max.
    Max = 0x07,
}

impl TensorBinaryOp {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::Add,
            0x01 => Self::Sub,
            0x02 => Self::Mul,
            0x03 => Self::Div,
            0x04 => Self::Pow,
            0x05 => Self::Mod,
            0x06 => Self::Min,
            0x07 => Self::Max,
            _ => Self::Add, // Default
        }
    }
}

/// Tensor unary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorUnaryOp {
    /// Negate.
    Neg = 0x00,
    /// Absolute value.
    Abs = 0x01,
    /// Square root.
    Sqrt = 0x02,
    /// Exponential.
    Exp = 0x03,
    /// Natural log.
    Log = 0x04,
    /// Sine.
    Sin = 0x05,
    /// Cosine.
    Cos = 0x06,
    /// Tangent.
    Tan = 0x07,
    /// Hyperbolic tangent.
    Tanh = 0x08,
    /// Sigmoid.
    Sigmoid = 0x09,
    /// ReLU.
    Relu = 0x0A,
    /// GELU.
    Gelu = 0x0B,
    /// SiLU (Swish).
    Silu = 0x0C,
    /// Floor.
    Floor = 0x0D,
    /// Ceiling.
    Ceil = 0x0E,
    /// Round.
    Round = 0x0F,
    /// Sign.
    Sign = 0x10,
    /// Reciprocal sqrt.
    Rsqrt = 0x11,
    /// Error function.
    Erf = 0x12,
    /// Log base 2.
    Log2 = 0x13,
    /// Softplus.
    Softplus = 0x14,
    /// Mish activation.
    Mish = 0x15,
    /// Base-2 exponential.
    Exp2 = 0x16,
    /// exp(x) - 1, precise near zero.
    Expm1 = 0x17,
    /// Base-10 logarithm.
    Log10 = 0x18,
    /// ln(1 + x), precise near zero.
    Log1p = 0x19,
    /// Elementwise square.
    Square = 0x1A,
    /// Inverse sine.
    Asin = 0x1B,
    /// Inverse cosine.
    Acos = 0x1C,
    /// Inverse tangent.
    Atan = 0x1D,
    /// Hyperbolic sine.
    Sinh = 0x1E,
    /// Hyperbolic cosine.
    Cosh = 0x1F,
    /// Inverse hyperbolic sine.
    Asinh = 0x20,
    /// Inverse hyperbolic cosine.
    Acosh = 0x21,
    /// Inverse hyperbolic tangent.
    Atanh = 0x22,
    /// Truncate toward zero.
    Trunc = 0x23,
    /// Complementary error function.
    Erfc = 0x24,
}

impl TensorUnaryOp {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::Neg,
            0x01 => Self::Abs,
            0x02 => Self::Sqrt,
            0x03 => Self::Exp,
            0x04 => Self::Log,
            0x05 => Self::Sin,
            0x06 => Self::Cos,
            0x07 => Self::Tan,
            0x08 => Self::Tanh,
            0x09 => Self::Sigmoid,
            0x0A => Self::Relu,
            0x0B => Self::Gelu,
            0x0C => Self::Silu,
            0x0D => Self::Floor,
            0x0E => Self::Ceil,
            0x0F => Self::Round,
            0x10 => Self::Sign,
            0x11 => Self::Rsqrt,
            0x12 => Self::Erf,
            0x13 => Self::Log2,
            0x14 => Self::Softplus,
            0x15 => Self::Mish,
            0x16 => Self::Exp2,
            0x17 => Self::Expm1,
            0x18 => Self::Log10,
            0x19 => Self::Log1p,
            0x1A => Self::Square,
            0x1B => Self::Asin,
            0x1C => Self::Acos,
            0x1D => Self::Atan,
            0x1E => Self::Sinh,
            0x1F => Self::Cosh,
            0x20 => Self::Asinh,
            0x21 => Self::Acosh,
            0x22 => Self::Atanh,
            0x23 => Self::Trunc,
            0x24 => Self::Erfc,
            _ => Self::Neg, // Default
        }
    }
}

/// Tensor reduction operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorReduceOp {
    /// Sum.
    Sum = 0x00,
    /// Product.
    Prod = 0x01,
    /// Maximum.
    Max = 0x02,
    /// Minimum.
    Min = 0x03,
    /// Mean.
    Mean = 0x04,
    /// Variance.
    Var = 0x05,
    /// Standard deviation.
    Std = 0x06,
    /// L2 norm.
    Norm = 0x07,
    /// Log-sum-exp.
    LogSumExp = 0x08,
    /// All (logical and).
    All = 0x09,
    /// Any (logical or).
    Any = 0x0A,
}

impl TensorReduceOp {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::Sum,
            0x01 => Self::Prod,
            0x02 => Self::Max,
            0x03 => Self::Min,
            0x04 => Self::Mean,
            0x05 => Self::Var,
            0x06 => Self::Std,
            0x07 => Self::Norm,
            0x08 => Self::LogSumExp,
            0x09 => Self::All,
            0x0A => Self::Any,
            _ => Self::Sum, // Default
        }
    }
}

/// Cumulative operation type for TensorCumulative.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TensorCumulativeOp {
    /// Cumulative sum.
    Sum = 0x00,
    /// Cumulative product.
    Prod = 0x01,
    /// Cumulative max.
    Max = 0x02,
    /// Cumulative min.
    Min = 0x03,
}

impl TensorCumulativeOp {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::Sum,
            0x01 => Self::Prod,
            0x02 => Self::Max,
            0x03 => Self::Min,
            _ => Self::Sum, // Default
        }
    }
}

/// Pooling operation type for TensorPool.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TensorPoolOp {
    /// Max pooling.
    Max = 0x00,
    /// Average pooling.
    Avg = 0x01,
    /// Sum pooling.
    Sum = 0x02,
    /// Adaptive max pooling.
    AdaptiveMax = 0x03,
    /// Adaptive average pooling.
    AdaptiveAvg = 0x04,
}

impl TensorPoolOp {
    /// Converts from byte value.
    pub fn from_byte(b: u8) -> Self {
        match b {
            0x00 => Self::Max,
            0x01 => Self::Avg,
            0x02 => Self::Sum,
            0x03 => Self::AdaptiveMax,
            0x04 => Self::AdaptiveAvg,
            _ => Self::Max, // Default
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ========================================================================
    // Reg Tests
    // ========================================================================

    #[test]
    fn test_reg_creation() {
        let r0 = Reg::new(0);
        assert_eq!(r0.0, 0);

        let r100 = Reg::new(100);
        assert_eq!(r100.0, 100);

        let r_max = Reg::new(Reg::MAX);
        assert_eq!(r_max.0, Reg::MAX);
    }

    #[test]
    fn test_reg_default() {
        let r: Reg = Default::default();
        assert_eq!(r.0, 0);
    }

    #[test]
    fn test_reg_is_short_boundary() {
        // Short registers: r0-r127
        assert!(Reg(0).is_short());
        assert!(Reg(1).is_short());
        assert!(Reg(63).is_short());
        assert!(Reg(64).is_short());
        assert!(Reg(126).is_short());
        assert!(Reg(127).is_short());

        // Long registers: r128+
        assert!(!Reg(128).is_short());
        assert!(!Reg(129).is_short());
        assert!(!Reg(255).is_short());
        assert!(!Reg(256).is_short());
        assert!(!Reg(1000).is_short());
        assert!(!Reg(16383).is_short());
    }

    #[test]
    fn test_reg_max_value() {
        assert_eq!(Reg::MAX, 16383);
    }

    #[test]
    fn test_reg_equality() {
        let r1 = Reg(42);
        let r2 = Reg(42);
        let r3 = Reg(43);

        assert_eq!(r1, r2);
        assert_ne!(r1, r3);
    }

    #[test]
    fn test_reg_clone_copy() {
        let r1 = Reg(100);
        let r2 = r1; // Copy
        let r3 = r1;

        assert_eq!(r1, r2);
        assert_eq!(r1, r3);
    }

    #[test]
    fn test_reg_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(Reg(0));
        set.insert(Reg(1));
        set.insert(Reg(0)); // Duplicate

        assert_eq!(set.len(), 2);
        assert!(set.contains(&Reg(0)));
        assert!(set.contains(&Reg(1)));
    }

    // ========================================================================
    // RegRange Tests
    // ========================================================================

    #[test]
    fn test_reg_range_creation() {
        let range = RegRange::new(Reg(10), 5);
        assert_eq!(range.start, Reg(10));
        assert_eq!(range.count, 5);
    }

    #[test]
    fn test_reg_range_default() {
        let range: RegRange = Default::default();
        assert_eq!(range.start, Reg(0));
        assert_eq!(range.count, 0);
    }

    #[test]
    fn test_reg_range_iter() {
        let range = RegRange::new(Reg(5), 3);
        let regs: Vec<Reg> = range.iter().collect();
        assert_eq!(regs, vec![Reg(5), Reg(6), Reg(7)]);
    }

    #[test]
    fn test_reg_range_iter_empty() {
        let range = RegRange::new(Reg(5), 0);
        let regs: Vec<Reg> = range.iter().collect();
        assert!(regs.is_empty());
    }

    #[test]
    fn test_reg_range_iter_single() {
        let range = RegRange::new(Reg(100), 1);
        let regs: Vec<Reg> = range.iter().collect();
        assert_eq!(regs, vec![Reg(100)]);
    }

    #[test]
    fn test_reg_range_iter_max_count() {
        let range = RegRange::new(Reg(0), 255);
        let regs: Vec<Reg> = range.iter().collect();
        assert_eq!(regs.len(), 255);
        assert_eq!(regs[0], Reg(0));
        assert_eq!(regs[254], Reg(254));
    }

    #[test]
    fn test_reg_range_equality() {
        let r1 = RegRange::new(Reg(5), 3);
        let r2 = RegRange::new(Reg(5), 3);
        let r3 = RegRange::new(Reg(5), 4);
        let r4 = RegRange::new(Reg(6), 3);

        assert_eq!(r1, r2);
        assert_ne!(r1, r3);
        assert_ne!(r1, r4);
    }

    // ========================================================================
    // Opcode Tests
    // ========================================================================

    #[test]
    fn test_opcode_roundtrip() {
        for byte in 0..=255u8 {
            if matches!(byte, 0x82 | 0xF4..=0xF7 | 0xFE | 0xFF) {
                assert_eq!(Opcode::from_byte(byte), None);
                continue;
            }
            let op = Opcode::from_byte(byte).unwrap();
            assert_eq!(op.to_byte(), byte);
        }
    }

    #[test]
    fn test_opcode_specific_values() {
        // Data Movement (0x00-0x0F)
        assert_eq!(Opcode::Mov.to_byte(), 0x00);
        assert_eq!(Opcode::LoadK.to_byte(), 0x01);
        assert_eq!(Opcode::LoadI.to_byte(), 0x02);
        assert_eq!(Opcode::LoadF.to_byte(), 0x03);
        assert_eq!(Opcode::LoadTrue.to_byte(), 0x04);
        assert_eq!(Opcode::LoadFalse.to_byte(), 0x05);
        assert_eq!(Opcode::LoadUnit.to_byte(), 0x06);
        assert_eq!(Opcode::LoadT.to_byte(), 0x07);
        assert_eq!(Opcode::LoadSmallI.to_byte(), 0x08);
        assert_eq!(Opcode::LoadNil.to_byte(), 0x09);

        // Integer Arithmetic (0x10-0x1F)
        assert_eq!(Opcode::AddI.to_byte(), 0x10);
        assert_eq!(Opcode::SubI.to_byte(), 0x11);
        assert_eq!(Opcode::MulI.to_byte(), 0x12);
        assert_eq!(Opcode::DivI.to_byte(), 0x13);
        assert_eq!(Opcode::ModI.to_byte(), 0x14);

        // Float Arithmetic (0x20-0x2F)
        assert_eq!(Opcode::AddF.to_byte(), 0x20);
        assert_eq!(Opcode::SubF.to_byte(), 0x21);
        assert_eq!(Opcode::MulF.to_byte(), 0x22);
        assert_eq!(Opcode::DivF.to_byte(), 0x23);

        // Comparison (0x40-0x4F)
        assert_eq!(Opcode::EqI.to_byte(), 0x40);
        assert_eq!(Opcode::NeI.to_byte(), 0x41);
        assert_eq!(Opcode::LtI.to_byte(), 0x42);
        assert_eq!(Opcode::LeI.to_byte(), 0x43);
        assert_eq!(Opcode::GtI.to_byte(), 0x44);
        assert_eq!(Opcode::GeI.to_byte(), 0x45);

        // Control Flow (0x50-0x5F)
        assert_eq!(Opcode::Jmp.to_byte(), 0x50);
        assert_eq!(Opcode::JmpIf.to_byte(), 0x51);
        assert_eq!(Opcode::JmpNot.to_byte(), 0x52);
        assert_eq!(Opcode::Ret.to_byte(), 0x59);
        assert_eq!(Opcode::RetV.to_byte(), 0x5A);
        assert_eq!(Opcode::Call.to_byte(), 0x5B);

        // Memory (0x60-0x6F)
        assert_eq!(Opcode::New.to_byte(), 0x60);
        assert_eq!(Opcode::NewG.to_byte(), 0x61);
        assert_eq!(Opcode::GetF.to_byte(), 0x62);
        assert_eq!(Opcode::SetF.to_byte(), 0x63);

        // CBGR (0x70-0x7F)
        assert_eq!(Opcode::Ref.to_byte(), 0x70);
        assert_eq!(Opcode::RefMut.to_byte(), 0x71);
        assert_eq!(Opcode::Deref.to_byte(), 0x72);
        assert_eq!(Opcode::ChkRef.to_byte(), 0x74);
        // Typed reference splits (Pillar 1) — pinned to the reclaimed
        // reserved CBGR bytes; format v2.4.
        assert_eq!(Opcode::RefLocal.to_byte(), 0x7A);
        assert_eq!(Opcode::RefObj.to_byte(), 0x7B);

        // Tensor (0xF0-0xFF) — Phase 4: 0xF0-0xF7 + 0xFE/0xFF reclaimed
        // (legacy TensorNew/Binop/Unop/Matmul/Reduce/Reshape/Transpose/
        // Slice/Full/FromSlice deleted).  Remaining live byte assignments
        // assert below.

        // GPU (0xF8-0xFB)
        assert_eq!(Opcode::GpuExtended.to_byte(), 0xF8);
        assert_eq!(Opcode::GpuSync.to_byte(), 0xF9);
        assert_eq!(Opcode::GpuMemcpy.to_byte(), 0xFA);
        assert_eq!(Opcode::GpuAlloc.to_byte(), 0xFB);
    }

    #[test]
    fn test_opcode_from_byte() {
        assert_eq!(Opcode::from_byte(0x00), Some(Opcode::Mov));
        assert_eq!(Opcode::from_byte(0x50), Some(Opcode::Jmp));
        assert_eq!(Opcode::from_byte(0xFC), Some(Opcode::TensorExtended));
    }

    #[test]
    fn test_opcode_mnemonic() {
        assert_eq!(Opcode::Mov.mnemonic(), "MOV");
        assert_eq!(Opcode::LoadK.mnemonic(), "LOAD_K");
        assert_eq!(Opcode::LoadI.mnemonic(), "LOAD_I");
        assert_eq!(Opcode::AddI.mnemonic(), "ADD_I");
        assert_eq!(Opcode::SubF.mnemonic(), "SUB_F");
        assert_eq!(Opcode::Jmp.mnemonic(), "JMP");
        assert_eq!(Opcode::JmpIf.mnemonic(), "JMP_IF");
        assert_eq!(Opcode::Ret.mnemonic(), "RET");
        assert_eq!(Opcode::Call.mnemonic(), "CALL");
        assert_eq!(Opcode::GpuExtended.mnemonic(), "GPU_EXTENDED");
        assert_eq!(Opcode::GradBegin.mnemonic(), "GRAD_BEGIN");
        assert_eq!(Opcode::CtxGet.mnemonic(), "CTX_GET");
    }

    #[test]
    fn test_opcode_mnemonic_vllsi_ops() {
        // V-LLSI system operations (0x45-0x4F)
        assert_eq!(Opcode::SyscallLinux.mnemonic(), "SYSCALL_LINUX");
        assert_eq!(Opcode::Mmap.mnemonic(), "MMAP");
        assert_eq!(Opcode::TlsGet.mnemonic(), "TLS_GET");
        assert_eq!(Opcode::TlsSet.mnemonic(), "TLS_SET");
        // Context capability operations
        assert_eq!(Opcode::HasCapability.mnemonic(), "HAS_CAP");
    }

    #[test]
    fn test_conversion_opcodes() {
        // Conversion opcodes should have proper mnemonics
        assert_eq!(Opcode::CvtIF.mnemonic(), "CVT_IF");
        assert_eq!(Opcode::CvtFI.mnemonic(), "CVT_FI");
        assert_eq!(Opcode::CvtIC.mnemonic(), "CVT_IC");
        assert_eq!(Opcode::CvtCI.mnemonic(), "CVT_CI");
        assert_eq!(Opcode::CvtBI.mnemonic(), "CVT_BI");
    }

    #[test]
    fn test_opcode_categories() {
        // Branch instructions
        assert!(Opcode::Jmp.is_branch());
        assert!(Opcode::JmpIf.is_branch());
        assert!(Opcode::JmpNot.is_branch());
        assert!(Opcode::JmpEq.is_branch());
        assert!(Opcode::JmpNe.is_branch());
        assert!(Opcode::JmpLt.is_branch());
        assert!(Opcode::JmpLe.is_branch());
        assert!(Opcode::JmpGt.is_branch());
        assert!(Opcode::JmpGe.is_branch());
        assert!(Opcode::Switch.is_branch());
        assert!(!Opcode::Mov.is_branch());
        assert!(!Opcode::Ret.is_branch());
        assert!(!Opcode::Call.is_branch());

        // Return instructions
        assert!(Opcode::Ret.is_return());
        assert!(Opcode::RetV.is_return());
        assert!(!Opcode::Jmp.is_return());
        assert!(!Opcode::Call.is_return());

        // Call instructions
        assert!(Opcode::Call.is_call());
        assert!(Opcode::TailCall.is_call());
        assert!(Opcode::CallM.is_call());
        assert!(Opcode::CallClosure.is_call());
        assert!(Opcode::CallG.is_call());
        assert!(Opcode::CallV.is_call());
        assert!(!Opcode::Ret.is_call());
        assert!(!Opcode::Jmp.is_call());

        // Tensor instructions (0xD0-0xFF) — Phase 4: legacy
        // TensorNew/Full/Reshape/Binop/Matmul/Reduce direct opcode
        // assertions deleted along with the variants.
        assert!(Opcode::GpuExtended.is_tensor()); // GPU ops are in tensor range
        assert!(Opcode::TensorExtended.is_tensor());
        assert!(!Opcode::Call.is_tensor());
        assert!(!Opcode::AddI.is_tensor());

        // GPU instructions
        assert!(Opcode::GpuExtended.is_gpu());
        assert!(Opcode::GpuSync.is_gpu());
        assert!(Opcode::GpuMemcpy.is_gpu());
        assert!(Opcode::GpuAlloc.is_gpu());
        assert!(!Opcode::Call.is_gpu());
    }

    #[test]
    fn test_opcode_equality() {
        assert_eq!(Opcode::Mov, Opcode::Mov);
        assert_ne!(Opcode::Mov, Opcode::LoadK);
    }

    #[test]
    fn test_opcode_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(Opcode::Mov);
        set.insert(Opcode::LoadK);
        set.insert(Opcode::Mov); // Duplicate

        assert_eq!(set.len(), 2);
        assert!(set.contains(&Opcode::Mov));
        assert!(set.contains(&Opcode::LoadK));
    }

    // ========================================================================
    // TensorDType Tests
    // ========================================================================

    #[test]
    fn test_tensor_dtype_values() {
        assert_eq!(TensorDType::F64 as u8, 0x00);
        assert_eq!(TensorDType::F32 as u8, 0x01);
        assert_eq!(TensorDType::F16 as u8, 0x02);
        assert_eq!(TensorDType::BF16 as u8, 0x03);
        assert_eq!(TensorDType::I64 as u8, 0x04);
        assert_eq!(TensorDType::I32 as u8, 0x05);
        assert_eq!(TensorDType::I16 as u8, 0x06);
        assert_eq!(TensorDType::I8 as u8, 0x07);
        assert_eq!(TensorDType::U64 as u8, 0x08);
        assert_eq!(TensorDType::U32 as u8, 0x09);
        assert_eq!(TensorDType::U16 as u8, 0x0A);
        assert_eq!(TensorDType::U8 as u8, 0x0B);
        assert_eq!(TensorDType::Bool as u8, 0x0C);
        assert_eq!(TensorDType::Complex64 as u8, 0x0D);
        assert_eq!(TensorDType::Complex128 as u8, 0x0E);
    }

    #[test]
    fn test_tensor_dtype_equality() {
        assert_eq!(TensorDType::F32, TensorDType::F32);
        assert_ne!(TensorDType::F32, TensorDType::F64);
    }

    #[test]
    fn test_tensor_dtype_clone_copy() {
        let d1 = TensorDType::F32;
        let d2 = d1; // Copy
        let d3 = d1;

        assert_eq!(d1, d2);
        assert_eq!(d1, d3);
    }

    // ========================================================================
    // TensorBinaryOp Tests
    // ========================================================================

    #[test]
    fn test_tensor_binary_op_values() {
        assert_eq!(TensorBinaryOp::Add as u8, 0x00);
        assert_eq!(TensorBinaryOp::Sub as u8, 0x01);
        assert_eq!(TensorBinaryOp::Mul as u8, 0x02);
        assert_eq!(TensorBinaryOp::Div as u8, 0x03);
        assert_eq!(TensorBinaryOp::Pow as u8, 0x04);
        assert_eq!(TensorBinaryOp::Mod as u8, 0x05);
        assert_eq!(TensorBinaryOp::Min as u8, 0x06);
        assert_eq!(TensorBinaryOp::Max as u8, 0x07);
    }

    #[test]
    fn test_tensor_binary_op_equality() {
        assert_eq!(TensorBinaryOp::Add, TensorBinaryOp::Add);
        assert_ne!(TensorBinaryOp::Add, TensorBinaryOp::Sub);
    }

    // ========================================================================
    // TensorUnaryOp Tests
    // ========================================================================

    #[test]
    fn test_tensor_unary_op_values() {
        assert_eq!(TensorUnaryOp::Neg as u8, 0x00);
        assert_eq!(TensorUnaryOp::Abs as u8, 0x01);
        assert_eq!(TensorUnaryOp::Sqrt as u8, 0x02);
        assert_eq!(TensorUnaryOp::Exp as u8, 0x03);
        assert_eq!(TensorUnaryOp::Log as u8, 0x04);
        assert_eq!(TensorUnaryOp::Sin as u8, 0x05);
        assert_eq!(TensorUnaryOp::Cos as u8, 0x06);
        assert_eq!(TensorUnaryOp::Tan as u8, 0x07);
        assert_eq!(TensorUnaryOp::Tanh as u8, 0x08);
        assert_eq!(TensorUnaryOp::Sigmoid as u8, 0x09);
        assert_eq!(TensorUnaryOp::Relu as u8, 0x0A);
        assert_eq!(TensorUnaryOp::Gelu as u8, 0x0B);
        assert_eq!(TensorUnaryOp::Silu as u8, 0x0C);
        assert_eq!(TensorUnaryOp::Floor as u8, 0x0D);
        assert_eq!(TensorUnaryOp::Ceil as u8, 0x0E);
        assert_eq!(TensorUnaryOp::Round as u8, 0x0F);
        assert_eq!(TensorUnaryOp::Sign as u8, 0x10);
        assert_eq!(TensorUnaryOp::Rsqrt as u8, 0x11);
        assert_eq!(TensorUnaryOp::Erf as u8, 0x12);
        assert_eq!(TensorUnaryOp::Log2 as u8, 0x13);
        assert_eq!(TensorUnaryOp::Softplus as u8, 0x14);
        assert_eq!(TensorUnaryOp::Mish as u8, 0x15);
    }

    #[test]
    fn test_tensor_unary_op_equality() {
        assert_eq!(TensorUnaryOp::Relu, TensorUnaryOp::Relu);
        assert_ne!(TensorUnaryOp::Relu, TensorUnaryOp::Gelu);
    }

    // ========================================================================
    // TensorReduceOp Tests
    // ========================================================================

    #[test]
    fn test_tensor_reduce_op_values() {
        assert_eq!(TensorReduceOp::Sum as u8, 0x00);
        assert_eq!(TensorReduceOp::Prod as u8, 0x01);
        assert_eq!(TensorReduceOp::Max as u8, 0x02);
        assert_eq!(TensorReduceOp::Min as u8, 0x03);
        assert_eq!(TensorReduceOp::Mean as u8, 0x04);
        assert_eq!(TensorReduceOp::Var as u8, 0x05);
        assert_eq!(TensorReduceOp::Std as u8, 0x06);
        assert_eq!(TensorReduceOp::Norm as u8, 0x07);
        assert_eq!(TensorReduceOp::LogSumExp as u8, 0x08);
        assert_eq!(TensorReduceOp::All as u8, 0x09);
        assert_eq!(TensorReduceOp::Any as u8, 0x0A);
    }

    #[test]
    fn test_tensor_reduce_op_equality() {
        assert_eq!(TensorReduceOp::Sum, TensorReduceOp::Sum);
        assert_ne!(TensorReduceOp::Sum, TensorReduceOp::Mean);
    }

    // ========================================================================
    // BinaryIntOp Tests
    // ========================================================================

    #[test]
    fn test_binary_int_op_variants() {
        let ops = [
            BinaryIntOp::Add,
            BinaryIntOp::Sub,
            BinaryIntOp::Mul,
            BinaryIntOp::Div,
            BinaryIntOp::Mod,
            BinaryIntOp::Pow,
        ];

        // Ensure all variants are distinct
        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    #[test]
    fn test_binary_int_op_clone_copy() {
        let op1 = BinaryIntOp::Add;
        let op2 = op1; // Copy
        let op3 = op1;

        assert_eq!(op1, op2);
        assert_eq!(op1, op3);
    }

    // ========================================================================
    // UnaryIntOp Tests
    // ========================================================================

    #[test]
    fn test_unary_int_op_variants() {
        let ops = [
            UnaryIntOp::Neg,
            UnaryIntOp::Abs,
            UnaryIntOp::Inc,
            UnaryIntOp::Dec,
        ];

        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    // ========================================================================
    // CompareOp Tests
    // ========================================================================

    #[test]
    fn test_compare_op_variants() {
        let ops = [
            CompareOp::Eq,
            CompareOp::Ne,
            CompareOp::Lt,
            CompareOp::Le,
            CompareOp::Gt,
            CompareOp::Ge,
        ];

        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    #[test]
    fn test_compare_op_hash() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CompareOp::Eq);
        set.insert(CompareOp::Lt);
        set.insert(CompareOp::Eq); // Duplicate

        assert_eq!(set.len(), 2);
    }

    // ========================================================================
    // GradMode Tests
    // ========================================================================

    #[test]
    fn test_grad_mode_variants() {
        let modes = [GradMode::Reverse, GradMode::Forward, GradMode::Auto];

        for (i, m1) in modes.iter().enumerate() {
            for (j, m2) in modes.iter().enumerate() {
                if i == j {
                    assert_eq!(m1, m2);
                } else {
                    assert_ne!(m1, m2);
                }
            }
        }
    }

    #[test]
    fn test_grad_mode_clone_copy() {
        let m1 = GradMode::Reverse;
        let m2 = m1; // Copy
        let m3 = m1;

        assert_eq!(m1, m2);
        assert_eq!(m1, m3);
    }

    // ========================================================================
    // BitwiseOp Tests
    // ========================================================================

    #[test]
    fn test_bitwise_op_variants() {
        let ops = [
            BitwiseOp::And,
            BitwiseOp::Or,
            BitwiseOp::Xor,
            BitwiseOp::Not,
            BitwiseOp::Shl,
            BitwiseOp::Shr,
            BitwiseOp::Ushr,
        ];

        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    // ========================================================================
    // BinaryFloatOp Tests
    // ========================================================================

    #[test]
    fn test_binary_float_op_variants() {
        let ops = [
            BinaryFloatOp::Add,
            BinaryFloatOp::Sub,
            BinaryFloatOp::Mul,
            BinaryFloatOp::Div,
            BinaryFloatOp::Pow,
            BinaryFloatOp::Mod,
        ];

        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    // ========================================================================
    // UnaryFloatOp Tests
    // ========================================================================

    #[test]
    fn test_unary_float_op_variants() {
        let ops = [
            UnaryFloatOp::Neg,
            UnaryFloatOp::Abs,
            UnaryFloatOp::Sqrt,
            UnaryFloatOp::Exp,
            UnaryFloatOp::Log,
            UnaryFloatOp::Sin,
            UnaryFloatOp::Cos,
            UnaryFloatOp::Tan,
            UnaryFloatOp::Floor,
            UnaryFloatOp::Ceil,
            UnaryFloatOp::Round,
        ];

        // Verify all are distinct
        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    // ========================================================================
    // BinaryGenericOp Tests
    // ========================================================================

    #[test]
    fn test_binary_generic_op_variants() {
        let ops = [
            BinaryGenericOp::Add,
            BinaryGenericOp::Sub,
            BinaryGenericOp::Mul,
            BinaryGenericOp::Div,
        ];

        for (i, op1) in ops.iter().enumerate() {
            for (j, op2) in ops.iter().enumerate() {
                if i == j {
                    assert_eq!(op1, op2);
                } else {
                    assert_ne!(op1, op2);
                }
            }
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Data Movement
    // ========================================================================

    #[test]
    fn test_instruction_mov() {
        let instr = Instruction::Mov {
            dst: Reg(0),
            src: Reg(1),
        };

        if let Instruction::Mov { dst, src } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(src, Reg(1));
        } else {
            panic!("Expected Mov instruction");
        }
    }

    #[test]
    fn test_instruction_load_k() {
        let instr = Instruction::LoadK {
            dst: Reg(5),
            const_id: 42,
        };

        if let Instruction::LoadK { dst, const_id } = instr {
            assert_eq!(dst, Reg(5));
            assert_eq!(const_id, 42);
        } else {
            panic!("Expected LoadK instruction");
        }
    }

    #[test]
    fn test_instruction_load_i() {
        let instr = Instruction::LoadI {
            dst: Reg(0),
            value: -12345678901234i64,
        };

        if let Instruction::LoadI { dst, value } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(value, -12345678901234i64);
        } else {
            panic!("Expected LoadI instruction");
        }
    }

    #[test]
    fn test_instruction_load_f() {
        let instr = Instruction::LoadF {
            dst: Reg(0),
            value: 3.14159265358979,
        };

        if let Instruction::LoadF { dst, value } = instr {
            assert_eq!(dst, Reg(0));
            assert!((value - 3.14159265358979).abs() < f64::EPSILON);
        } else {
            panic!("Expected LoadF instruction");
        }
    }

    #[test]
    fn test_instruction_load_true_false() {
        let true_instr = Instruction::LoadTrue { dst: Reg(0) };
        let false_instr = Instruction::LoadFalse { dst: Reg(1) };

        assert!(matches!(true_instr, Instruction::LoadTrue { dst } if dst == Reg(0)));
        assert!(matches!(false_instr, Instruction::LoadFalse { dst } if dst == Reg(1)));
    }

    #[test]
    fn test_instruction_load_unit() {
        let instr = Instruction::LoadUnit { dst: Reg(0) };
        assert!(matches!(instr, Instruction::LoadUnit { dst } if dst == Reg(0)));
    }

    #[test]
    fn test_instruction_load_small_i() {
        let instr = Instruction::LoadSmallI {
            dst: Reg(0),
            value: -64,
        };

        if let Instruction::LoadSmallI { dst, value } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(value, -64);
        } else {
            panic!("Expected LoadSmallI instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Arithmetic
    // ========================================================================

    #[test]
    fn test_instruction_binary_i() {
        let instr = Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        };

        if let Instruction::BinaryI { op, dst, a, b } = instr {
            assert_eq!(op, BinaryIntOp::Add);
            assert_eq!(dst, Reg(0));
            assert_eq!(a, Reg(1));
            assert_eq!(b, Reg(2));
        } else {
            panic!("Expected BinaryI instruction");
        }
    }

    #[test]
    fn test_instruction_binary_f() {
        let instr = Instruction::BinaryF {
            op: BinaryFloatOp::Mul,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        };

        if let Instruction::BinaryF { op, dst, a, b } = instr {
            assert_eq!(op, BinaryFloatOp::Mul);
            assert_eq!(dst, Reg(0));
            assert_eq!(a, Reg(1));
            assert_eq!(b, Reg(2));
        } else {
            panic!("Expected BinaryF instruction");
        }
    }

    #[test]
    fn test_instruction_unary_i() {
        let instr = Instruction::UnaryI {
            op: UnaryIntOp::Neg,
            dst: Reg(0),
            src: Reg(1),
        };

        if let Instruction::UnaryI { op, dst, src } = instr {
            assert_eq!(op, UnaryIntOp::Neg);
            assert_eq!(dst, Reg(0));
            assert_eq!(src, Reg(1));
        } else {
            panic!("Expected UnaryI instruction");
        }
    }

    #[test]
    fn test_instruction_unary_f() {
        let instr = Instruction::UnaryF {
            op: UnaryFloatOp::Sqrt,
            dst: Reg(0),
            src: Reg(1),
        };

        if let Instruction::UnaryF { op, dst, src } = instr {
            assert_eq!(op, UnaryFloatOp::Sqrt);
            assert_eq!(dst, Reg(0));
            assert_eq!(src, Reg(1));
        } else {
            panic!("Expected UnaryF instruction");
        }
    }

    #[test]
    fn test_instruction_not() {
        let instr = Instruction::Not {
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(matches!(instr, Instruction::Not { dst, src } if dst == Reg(0) && src == Reg(1)));
    }

    #[test]
    fn test_instruction_bitwise() {
        let instr = Instruction::Bitwise {
            op: BitwiseOp::Xor,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        };

        if let Instruction::Bitwise { op, dst, a, b } = instr {
            assert_eq!(op, BitwiseOp::Xor);
            assert_eq!(dst, Reg(0));
            assert_eq!(a, Reg(1));
            assert_eq!(b, Reg(2));
        } else {
            panic!("Expected Bitwise instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Comparison
    // ========================================================================

    #[test]
    fn test_instruction_cmp_i() {
        let instr = Instruction::CmpI {
            op: CompareOp::Lt,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        };

        if let Instruction::CmpI { op, dst, a, b } = instr {
            assert_eq!(op, CompareOp::Lt);
            assert_eq!(dst, Reg(0));
            assert_eq!(a, Reg(1));
            assert_eq!(b, Reg(2));
        } else {
            panic!("Expected CmpI instruction");
        }
    }

    #[test]
    fn test_instruction_cmp_f() {
        let instr = Instruction::CmpF {
            op: CompareOp::Ge,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        };

        if let Instruction::CmpF { op, dst, a, b } = instr {
            assert_eq!(op, CompareOp::Ge);
            assert_eq!(dst, Reg(0));
            assert_eq!(a, Reg(1));
            assert_eq!(b, Reg(2));
        } else {
            panic!("Expected CmpF instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Control Flow
    // ========================================================================

    #[test]
    fn test_instruction_jmp() {
        let instr = Instruction::Jmp { offset: -10 };
        assert!(matches!(instr, Instruction::Jmp { offset } if offset == -10));
    }

    #[test]
    fn test_instruction_jmp_if() {
        let instr = Instruction::JmpIf {
            cond: Reg(0),
            offset: 5,
        };

        if let Instruction::JmpIf { cond, offset } = instr {
            assert_eq!(cond, Reg(0));
            assert_eq!(offset, 5);
        } else {
            panic!("Expected JmpIf instruction");
        }
    }

    #[test]
    fn test_instruction_jmp_not() {
        let instr = Instruction::JmpNot {
            cond: Reg(0),
            offset: -3,
        };

        if let Instruction::JmpNot { cond, offset } = instr {
            assert_eq!(cond, Reg(0));
            assert_eq!(offset, -3);
        } else {
            panic!("Expected JmpNot instruction");
        }
    }

    #[test]
    fn test_instruction_jmp_cmp() {
        let instr = Instruction::JmpCmp {
            op: CompareOp::Eq,
            a: Reg(0),
            b: Reg(1),
            offset: 10,
        };

        if let Instruction::JmpCmp { op, a, b, offset } = instr {
            assert_eq!(op, CompareOp::Eq);
            assert_eq!(a, Reg(0));
            assert_eq!(b, Reg(1));
            assert_eq!(offset, 10);
        } else {
            panic!("Expected JmpCmp instruction");
        }
    }

    #[test]
    fn test_instruction_ret() {
        let instr = Instruction::Ret { value: Reg(0) };
        assert!(matches!(instr, Instruction::Ret { value } if value == Reg(0)));
    }

    #[test]
    fn test_instruction_ret_v() {
        let instr = Instruction::RetV;
        assert!(matches!(instr, Instruction::RetV));
    }

    #[test]
    fn test_instruction_call() {
        let instr = Instruction::Call {
            dst: Reg(0),
            func_id: 123,
            args: RegRange::new(Reg(1), 3),
        };

        if let Instruction::Call { dst, func_id, args } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(func_id, 123);
            assert_eq!(args.start, Reg(1));
            assert_eq!(args.count, 3);
        } else {
            panic!("Expected Call instruction");
        }
    }

    #[test]
    fn test_instruction_tail_call() {
        let instr = Instruction::TailCall {
            func_id: 456,
            args: RegRange::new(Reg(0), 2),
        };

        if let Instruction::TailCall { func_id, args } = instr {
            assert_eq!(func_id, 456);
            assert_eq!(args.start, Reg(0));
            assert_eq!(args.count, 2);
        } else {
            panic!("Expected TailCall instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Memory
    // ========================================================================

    #[test]
    fn test_instruction_new() {
        let instr = Instruction::New {
            dst: Reg(0),
            type_id: 42,
            field_count: 3,
        };

        if let Instruction::New {
            dst,
            type_id,
            field_count,
        } = instr
        {
            assert_eq!(dst, Reg(0));
            assert_eq!(type_id, 42);
            assert_eq!(field_count, 3);
        } else {
            panic!("Expected New instruction");
        }
    }

    #[test]
    fn test_instruction_get_f() {
        let instr = Instruction::GetF {
            dst: Reg(0),
            obj: Reg(1),
            field_idx: 3,
        };

        if let Instruction::GetF {
            dst,
            obj,
            field_idx,
        } = instr
        {
            assert_eq!(dst, Reg(0));
            assert_eq!(obj, Reg(1));
            assert_eq!(field_idx, 3);
        } else {
            panic!("Expected GetF instruction");
        }
    }

    #[test]
    fn test_instruction_set_f() {
        let instr = Instruction::SetF {
            obj: Reg(0),
            field_idx: 2,
            value: Reg(1),
        };

        if let Instruction::SetF {
            obj,
            field_idx,
            value,
        } = instr
        {
            assert_eq!(obj, Reg(0));
            assert_eq!(field_idx, 2);
            assert_eq!(value, Reg(1));
        } else {
            panic!("Expected SetF instruction");
        }
    }

    #[test]
    fn test_instruction_get_e() {
        let instr = Instruction::GetE {
            dst: Reg(0),
            arr: Reg(1),
            idx: Reg(2),
        };

        if let Instruction::GetE { dst, arr, idx } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(arr, Reg(1));
            assert_eq!(idx, Reg(2));
        } else {
            panic!("Expected GetE instruction");
        }
    }

    #[test]
    fn test_instruction_set_e() {
        let instr = Instruction::SetE {
            arr: Reg(0),
            idx: Reg(1),
            value: Reg(2),
        };

        if let Instruction::SetE { arr, idx, value } = instr {
            assert_eq!(arr, Reg(0));
            assert_eq!(idx, Reg(1));
            assert_eq!(value, Reg(2));
        } else {
            panic!("Expected SetE instruction");
        }
    }

    #[test]
    fn test_instruction_len() {
        let instr = Instruction::Len {
            dst: Reg(0),
            arr: Reg(1),
            type_hint: 0,
        };

        if let Instruction::Len {
            dst,
            arr,
            type_hint,
        } = instr
        {
            assert_eq!(dst, Reg(0));
            assert_eq!(arr, Reg(1));
            assert_eq!(type_hint, 0);
        } else {
            panic!("Expected Len instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - CBGR
    // ========================================================================

    #[test]
    fn test_instruction_ref() {
        let instr = Instruction::Ref {
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(matches!(instr, Instruction::Ref { dst, src } if dst == Reg(0) && src == Reg(1)));
    }

    #[test]
    fn test_instruction_ref_mut() {
        let instr = Instruction::RefMut {
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::RefMut { dst, src } if dst == Reg(0) && src == Reg(1))
        );
    }

    #[test]
    fn test_instruction_deref() {
        let instr = Instruction::Deref {
            dst: Reg(0),
            ref_reg: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::Deref { dst, ref_reg } if dst == Reg(0) && ref_reg == Reg(1))
        );
    }

    #[test]
    fn test_instruction_chk_ref() {
        let instr = Instruction::ChkRef { ref_reg: Reg(0) };
        assert!(matches!(instr, Instruction::ChkRef { ref_reg } if ref_reg == Reg(0)));
    }

    #[test]
    fn test_instruction_ref_checked() {
        let instr = Instruction::RefChecked {
            mutable: false,
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::RefChecked { dst, src, mutable: false } if dst == Reg(0) && src == Reg(1))
        );
    }

    #[test]
    fn test_instruction_ref_unsafe() {
        let instr = Instruction::RefUnsafe {
            mutable: false,
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::RefUnsafe { dst, src, mutable: false } if dst == Reg(0) && src == Reg(1))
        );
    }

    // ========================================================================
    // Instruction Variant Tests - Pattern Matching
    // ========================================================================

    #[test]
    fn test_instruction_is_var() {
        let instr = Instruction::IsVar {
            dst: Reg(0),
            value: Reg(1),
            tag: 5,
        };

        if let Instruction::IsVar { dst, value, tag } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(value, Reg(1));
            assert_eq!(tag, 5);
        } else {
            panic!("Expected IsVar instruction");
        }
    }

    #[test]
    fn test_instruction_as_var() {
        let instr = Instruction::AsVar {
            dst: Reg(0),
            value: Reg(1),
            tag: 3,
        };

        if let Instruction::AsVar { dst, value, tag } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(value, Reg(1));
            assert_eq!(tag, 3);
        } else {
            panic!("Expected AsVar instruction");
        }
    }

    #[test]
    fn test_instruction_unpack() {
        let instr = Instruction::Unpack {
            dst_start: Reg(0),
            tuple: Reg(5),
            count: 3,
        };

        if let Instruction::Unpack {
            dst_start,
            tuple,
            count,
        } = instr
        {
            assert_eq!(dst_start, Reg(0));
            assert_eq!(tuple, Reg(5));
            assert_eq!(count, 3);
        } else {
            panic!("Expected Unpack instruction");
        }
    }

    #[test]
    fn test_instruction_pack() {
        let instr = Instruction::Pack {
            dst: Reg(5),
            src_start: Reg(0),
            count: 3,
        };

        if let Instruction::Pack {
            dst,
            src_start,
            count,
        } = instr
        {
            assert_eq!(dst, Reg(5));
            assert_eq!(src_start, Reg(0));
            assert_eq!(count, 3);
        } else {
            panic!("Expected Pack instruction");
        }
    }

    #[test]
    fn test_instruction_switch() {
        let instr = Instruction::Switch {
            value: Reg(0),
            default_offset: 100,
            cases: vec![(0, 10), (1, 20), (2, 30)],
        };

        if let Instruction::Switch {
            value,
            default_offset,
            cases,
        } = instr
        {
            assert_eq!(value, Reg(0));
            assert_eq!(default_offset, 100);
            assert_eq!(cases.len(), 3);
            assert_eq!(cases[0], (0, 10));
            assert_eq!(cases[1], (1, 20));
            assert_eq!(cases[2], (2, 30));
        } else {
            panic!("Expected Switch instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Async
    // ========================================================================

    #[test]
    fn test_instruction_spawn() {
        let instr = Instruction::Spawn {
            lexical_types: Vec::new(),
            dst: Reg(0),
            func_id: 42,
            args: RegRange::new(Reg(1), 2),
        };

        if let Instruction::Spawn { dst, func_id, args, .. } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(func_id, 42);
            assert_eq!(args.start, Reg(1));
            assert_eq!(args.count, 2);
        } else {
            panic!("Expected Spawn instruction");
        }
    }

    #[test]
    fn test_instruction_await() {
        let instr = Instruction::Await {
            dst: Reg(0),
            task: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::Await { dst, task } if dst == Reg(0) && task == Reg(1))
        );
    }

    #[test]
    fn test_instruction_yield() {
        let instr = Instruction::Yield { value: Reg(0) };
        assert!(matches!(instr, Instruction::Yield { value } if value == Reg(0)));
    }

    #[test]
    fn test_instruction_select() {
        let instr = Instruction::Select {
            dst: Reg(0),
            futures: vec![Reg(1), Reg(2), Reg(3)],
            handlers: vec![10, 20, 30],
        };

        if let Instruction::Select {
            dst,
            futures,
            handlers,
        } = instr
        {
            assert_eq!(dst, Reg(0));
            assert_eq!(futures, vec![Reg(1), Reg(2), Reg(3)]);
            assert_eq!(handlers, vec![10, 20, 30]);
        } else {
            panic!("Expected Select instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Autodiff
    // ========================================================================

    #[test]
    fn test_instruction_grad_begin() {
        let instr = Instruction::GradBegin {
            scope_id: 1,
            mode: GradMode::Reverse,
            wrt: vec![Reg(0), Reg(1)],
        };

        if let Instruction::GradBegin {
            scope_id,
            mode,
            wrt,
        } = instr
        {
            assert_eq!(scope_id, 1);
            assert_eq!(mode, GradMode::Reverse);
            assert_eq!(wrt, vec![Reg(0), Reg(1)]);
        } else {
            panic!("Expected GradBegin instruction");
        }
    }

    #[test]
    fn test_instruction_grad_end() {
        let instr = Instruction::GradEnd {
            scope_id: 1,
            output: Reg(0),
            grad_out: Reg(1),
            grad_regs: vec![Reg(2), Reg(3)],
        };

        if let Instruction::GradEnd {
            scope_id,
            output,
            grad_out,
            grad_regs,
        } = instr
        {
            assert_eq!(scope_id, 1);
            assert_eq!(output, Reg(0));
            assert_eq!(grad_out, Reg(1));
            assert_eq!(grad_regs, vec![Reg(2), Reg(3)]);
        } else {
            panic!("Expected GradEnd instruction");
        }
    }

    #[test]
    fn test_instruction_grad_checkpoint() {
        let instr = Instruction::GradCheckpoint {
            id: 42,
            tensors: vec![Reg(0), Reg(1), Reg(2)],
        };

        if let Instruction::GradCheckpoint { id, tensors } = instr {
            assert_eq!(id, 42);
            assert_eq!(tensors, vec![Reg(0), Reg(1), Reg(2)]);
        } else {
            panic!("Expected GradCheckpoint instruction");
        }
    }

    #[test]
    fn test_instruction_grad_accumulate() {
        let instr = Instruction::GradAccumulate {
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::GradAccumulate { dst, src } if dst == Reg(0) && src == Reg(1))
        );
    }

    #[test]
    fn test_instruction_grad_stop() {
        let instr = Instruction::GradStop {
            dst: Reg(0),
            src: Reg(1),
        };

        assert!(
            matches!(instr, Instruction::GradStop { dst, src } if dst == Reg(0) && src == Reg(1))
        );
    }

    // ========================================================================
    // Instruction Variant Tests - Context
    // ========================================================================

    #[test]
    fn test_instruction_ctx_get() {
        let instr = Instruction::CtxGet {
            dst: Reg(0),
            ctx_type: 5,
        };

        if let Instruction::CtxGet { dst, ctx_type } = instr {
            assert_eq!(dst, Reg(0));
            assert_eq!(ctx_type, 5);
        } else {
            panic!("Expected CtxGet instruction");
        }
    }

    #[test]
    fn test_instruction_ctx_provide() {
        let instr = Instruction::CtxProvide {
            ctx_type: 5,
            value: Reg(0),
            body_offset: 20,
        };

        if let Instruction::CtxProvide {
            ctx_type,
            value,
            body_offset,
        } = instr
        {
            assert_eq!(ctx_type, 5);
            assert_eq!(value, Reg(0));
            assert_eq!(body_offset, 20);
        } else {
            panic!("Expected CtxProvide instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Debug/Verify
    // ========================================================================

    #[test]
    fn test_instruction_assert() {
        let instr = Instruction::Assert {
            cond: Reg(0),
            message_id: 42,
        };

        if let Instruction::Assert { cond, message_id } = instr {
            assert_eq!(cond, Reg(0));
            assert_eq!(message_id, 42);
        } else {
            panic!("Expected Assert instruction");
        }
    }

    #[test]
    fn test_instruction_panic() {
        let instr = Instruction::Panic { message_id: 99 };
        assert!(matches!(instr, Instruction::Panic { message_id } if message_id == 99));
    }

    #[test]
    fn test_instruction_unreachable() {
        let instr = Instruction::Unreachable;
        assert!(matches!(instr, Instruction::Unreachable));
    }

    #[test]
    fn test_instruction_spec() {
        let instr = Instruction::Spec {
            reg: Reg(0),
            expected_type: 10,
        };

        if let Instruction::Spec { reg, expected_type } = instr {
            assert_eq!(reg, Reg(0));
            assert_eq!(expected_type, 10);
        } else {
            panic!("Expected Spec instruction");
        }
    }

    #[test]
    fn test_instruction_guard() {
        let instr = Instruction::Guard {
            reg: Reg(0),
            expected_type: 10,
            deopt_offset: 50,
        };

        if let Instruction::Guard {
            reg,
            expected_type,
            deopt_offset,
        } = instr
        {
            assert_eq!(reg, Reg(0));
            assert_eq!(expected_type, 10);
            assert_eq!(deopt_offset, 50);
        } else {
            panic!("Expected Guard instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - Tensor Operations
    // ========================================================================

    // Phase 4: per-variant Instruction tests for the deleted legacy
    // TensorNew/Binop/Unop/Matmul/Reduce variants removed.  Coverage
    // for the canonical `TensorExtended` form lives in the codegen
    // tests under `crates/verum_vbc/src/codegen/`.

    #[test]
    fn test_instruction_tensor_flash_attention() {
        let instr = Instruction::TensorFlashAttention {
            dst: Reg(0),
            q: Reg(1),
            k: Reg(2),
            v: Reg(3),
            mask: Some(Reg(4)),
            scale: Reg(5),
            causal: true,
        };

        if let Instruction::TensorFlashAttention {
            dst,
            q,
            k,
            v,
            mask,
            scale,
            causal,
        } = instr
        {
            assert_eq!(dst, Reg(0));
            assert_eq!(q, Reg(1));
            assert_eq!(k, Reg(2));
            assert_eq!(v, Reg(3));
            assert_eq!(mask, Some(Reg(4)));
            assert_eq!(scale, Reg(5));
            assert!(causal);
        } else {
            panic!("Expected TensorFlashAttention instruction");
        }
    }

    #[test]
    fn test_instruction_tensor_flash_attention_no_mask() {
        let instr = Instruction::TensorFlashAttention {
            dst: Reg(0),
            q: Reg(1),
            k: Reg(2),
            v: Reg(3),
            mask: None,
            scale: Reg(4),
            causal: false,
        };

        if let Instruction::TensorFlashAttention { mask, causal, .. } = instr {
            assert_eq!(mask, None);
            assert!(!causal);
        } else {
            panic!("Expected TensorFlashAttention instruction");
        }
    }

    // ========================================================================
    // Instruction Variant Tests - GPU
    // ========================================================================

    #[test]
    fn test_instruction_gpu_launch() {
        let instr = Instruction::GpuLaunch {
            kernel_id: 42,
            grid: [Reg(0), Reg(1), Reg(2)],
            block: [Reg(3), Reg(4), Reg(5)],
            shared_mem: Reg(6),
            stream: Reg(7),
            args: vec![Reg(8), Reg(9), Reg(10)],
        };

        if let Instruction::GpuLaunch {
            kernel_id,
            grid,
            block,
            shared_mem,
            stream,
            args,
        } = instr
        {
            assert_eq!(kernel_id, 42);
            assert_eq!(grid, [Reg(0), Reg(1), Reg(2)]);
            assert_eq!(block, [Reg(3), Reg(4), Reg(5)]);
            assert_eq!(shared_mem, Reg(6));
            assert_eq!(stream, Reg(7));
            assert_eq!(args, vec![Reg(8), Reg(9), Reg(10)]);
        } else {
            panic!("Expected GpuLaunch instruction");
        }
    }

    #[test]
    fn test_instruction_gpu_sync() {
        let instr = Instruction::GpuSync { stream: Reg(0) };
        assert!(matches!(instr, Instruction::GpuSync { stream } if stream == Reg(0)));
    }

    // ========================================================================
    // Instruction Variant Tests - Raw
    // ========================================================================

    #[test]
    fn test_instruction_raw() {
        let instr = Instruction::Raw {
            opcode: Opcode::Nop,
            data: vec![0x01, 0x02, 0x03],
        };

        if let Instruction::Raw { opcode, data } = instr {
            assert_eq!(opcode, Opcode::Nop);
            assert_eq!(data, vec![0x01, 0x02, 0x03]);
        } else {
            panic!("Expected Raw instruction");
        }
    }

    // ========================================================================
    // Instruction Equality and Clone Tests
    // ========================================================================

    #[test]
    fn test_instruction_equality() {
        let i1 = Instruction::Mov {
            dst: Reg(0),
            src: Reg(1),
        };
        let i2 = Instruction::Mov {
            dst: Reg(0),
            src: Reg(1),
        };
        let i3 = Instruction::Mov {
            dst: Reg(0),
            src: Reg(2),
        };

        assert_eq!(i1, i2);
        assert_ne!(i1, i3);
    }

    #[test]
    fn test_instruction_clone() {
        let original = Instruction::Call {
            dst: Reg(0),
            func_id: 42,
            args: RegRange::new(Reg(1), 3),
        };

        let cloned = original.clone();
        assert_eq!(original, cloned);
    }

    // ========================================================================
    // MathSubOpcode meta() drift pins
    //
    // These tests pin the invariants that the consolidated meta() table
    // is meant to enforce.  They walk the full byte range, drive the
    // accessors through every reachable variant, and verify the cross-
    // field invariants that used to live implicitly in nine parallel
    // match arms.
    // ========================================================================

    /// Iterate the eighty defined `MathSubOpcode` discriminants.
    fn for_every_math_sub_opcode<F: FnMut(MathSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = MathSubOpcode::from_byte(byte) {
                assert_eq!(
                    op.to_byte(),
                    byte,
                    "MathSubOpcode::from_byte({:#04x}).to_byte() drift",
                    byte
                );
                f(op);
            }
        }
    }

    #[test]
    fn math_meta_mnemonic_format_matches_width() {
        // Mnemonic must end with the width suffix (`_F32` / `_F64`).
        // Catches `mnemonic` strings that drift away from the variant
        // name on rename, and catches a width field that drifts away
        // from the spelling in `mnemonic`.
        for_every_math_sub_opcode(|op| {
            let m = op.meta();
            let suffix = match m.width {
                FloatWidth::F32 => "_F32",
                FloatWidth::F64 => "_F64",
            };
            assert!(
                m.mnemonic.ends_with(suffix),
                "mnemonic {:?} does not end with {} (variant {:?})",
                m.mnemonic, suffix, op
            );
        });
    }

    #[test]
    fn math_meta_llvm_intrinsic_format_matches_width() {
        // Every LLVM intrinsic ends with the bare width tag matching
        // the meta's width.  `llvm.powi.f64.i32` is special-cased
        // (powi takes an i32 exponent, so the canonical name has a
        // trailing `.i32`), but the *float* slot still has to match.
        for_every_math_sub_opcode(|op| {
            let m = op.meta();
            let suffix = m.width.llvm_suffix(); // "f64" / "f32"
            let core_segment = m.llvm_intrinsic.trim_end_matches(".i32");
            assert!(
                core_segment.ends_with(suffix),
                "llvm_intrinsic {:?} does not encode width {:?} (variant {:?})",
                m.llvm_intrinsic, m.width, op
            );
            assert!(
                m.llvm_intrinsic.starts_with("llvm."),
                "llvm_intrinsic {:?} not in `llvm.*` namespace (variant {:?})",
                m.llvm_intrinsic, op
            );
        });
    }

    #[test]
    fn math_meta_is_f64_xor_is_f32() {
        // The width predicates partition the variant set.
        for_every_math_sub_opcode(|op| {
            assert_ne!(
                op.is_f64(),
                op.is_f32(),
                "is_f64 / is_f32 must be mutually exclusive (variant {:?})",
                op
            );
            assert_eq!(op.is_f64(), op.meta().width == FloatWidth::F64);
            assert_eq!(op.is_f32(), op.meta().width == FloatWidth::F32);
        });
    }

    #[test]
    fn math_meta_operand_count_matches_legacy_table() {
        // The ternary FMA family is the only 3-operand op; the binary
        // arithmetic / classification-adjacent family is exactly the
        // set named below.  Every other variant is unary.
        let ternary = [
            MathSubOpcode::FmaF64,
            MathSubOpcode::FmaF32,
        ];
        let binary = [
            MathSubOpcode::Atan2F64, MathSubOpcode::Atan2F32,
            MathSubOpcode::PowF64,   MathSubOpcode::PowF32,
            MathSubOpcode::PowiF64,  MathSubOpcode::PowiF32,
            MathSubOpcode::HypotF64, MathSubOpcode::HypotF32,
            MathSubOpcode::CopysignF64, MathSubOpcode::CopysignF32,
            MathSubOpcode::FmodF64,  MathSubOpcode::FmodF32,
            MathSubOpcode::RemainderF64, MathSubOpcode::RemainderF32,
            MathSubOpcode::FdimF64,  MathSubOpcode::FdimF32,
            MathSubOpcode::MinnumF64, MathSubOpcode::MinnumF32,
            MathSubOpcode::MaxnumF64, MathSubOpcode::MaxnumF32,
        ];
        for_every_math_sub_opcode(|op| {
            let oc = op.operand_count();
            if ternary.contains(&op) {
                assert_eq!(oc, 3, "{:?} should be ternary", op);
            } else if binary.contains(&op) {
                assert_eq!(oc, 2, "{:?} should be binary", op);
            } else {
                assert_eq!(oc, 1, "{:?} should be unary", op);
            }
        });
    }

    #[test]
    fn math_meta_category_matches_legacy_byte_ranges() {
        // The legacy `category()` accessor inferred the band by
        // matching `to_byte()` against 16-byte windows.  The new
        // category-via-meta() result must agree on every defined
        // variant, so renaming a band remains a single-edit change.
        for_every_math_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => MathCategory::Trigonometric,
                0x10..=0x1F => MathCategory::Hyperbolic,
                0x20..=0x2F => MathCategory::ExpLog,
                0x30..=0x3F => MathCategory::RootPower,
                0x40..=0x4F => MathCategory::Rounding,
                0x50..=0x5F => MathCategory::Special,
                0x60..=0x6F => MathCategory::Classification,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(
                op.meta().category, expected,
                "category drift: {:?} (byte {:#04x}) reports {:?}, byte-range gives {:?}",
                op, op.to_byte(), op.meta().category, expected
            );
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn math_meta_classification_uses_is_fpclass() {
        // The IS_NAN / IS_INF / IS_FINITE family folds onto a single
        // LLVM intrinsic per width.  This test pins that the
        // classification band's lowering is unified — drift here
        // (e.g. someone introducing per-predicate llvm.* names) would
        // miscompile or duplicate codegen support.
        for_every_math_sub_opcode(|op| {
            if op.meta().category == MathCategory::Classification {
                let expected = match op.meta().width {
                    FloatWidth::F64 => "llvm.is.fpclass.f64",
                    FloatWidth::F32 => "llvm.is.fpclass.f32",
                };
                assert_eq!(op.llvm_intrinsic(), expected,
                    "classification {:?} must lower to {} (width-folded fpclass)",
                    op, expected);
            }
        });
    }

    #[test]
    fn math_meta_count_pinned_at_eighty() {
        // Total reachable-variant count.  Bumping this assertion is
        // the explicit signal that a new MathSubOpcode entry has
        // landed and the corresponding meta() arm is in place.
        let mut count = 0;
        for_every_math_sub_opcode(|_| count += 1);
        assert_eq!(count, 84,
            "MathSubOpcode variant count drift: expected 84, got {}",
            count);
    }

    #[test]
    fn math_meta_f64_sibling_invariants() {
        // Every f64_sibling result must have width=F64, and
        // every F64 variant must be its own sibling.  This pins
        // the contract relied on by `lower_math_extended` in the
        // LLVM codegen — passing `op.f64_sibling().llvm_intrinsic()`
        // to the lowering helper must always yield an
        // `@llvm.*.f64` name.
        for_every_math_sub_opcode(|op| {
            let sibling = op.f64_sibling();
            assert_eq!(sibling.meta().width, FloatWidth::F64,
                "{:?}: f64_sibling() yielded {:?} which is not F64-width",
                op, sibling);
            // F64 variants are their own sibling; F32 variants
            // map to a *different* F64 variant.
            match op.meta().width {
                FloatWidth::F64 => assert_eq!(sibling, op,
                    "{:?}: F64 variant must be its own f64_sibling, got {:?}",
                    op, sibling),
                FloatWidth::F32 => assert_ne!(sibling, op,
                    "{:?}: F32 variant must map to a different F64 sibling",
                    op),
            }
            // The sibling's llvm_intrinsic must be a canonical
            // `@llvm.*.f64` name (modulo the powi `.i32` exception).
            let intrinsic = sibling.llvm_intrinsic();
            let core = intrinsic.trim_end_matches(".i32");
            assert!(intrinsic.starts_with("llvm."),
                "{:?}: f64_sibling intrinsic {:?} not in `llvm.*` namespace",
                op, intrinsic);
            assert!(core.ends_with(".f64"),
                "{:?}: f64_sibling intrinsic {:?} not f64-suffixed",
                op, intrinsic);
        });
    }

    // ========================================================================
    // SystemSubOpcode meta() drift pins
    //
    // The legacy `category()` accessor inferred functional bands by
    // matching `to_byte()` over 16-byte windows; `is_call()` /
    // `is_marshal()` / `allocates()` / `deallocates()` were
    // explicit-variant lists with at least two known undercount
    // defects (CallFfiAarch64 / CallFfiWin64Arm64 not flagged as
    // calls; heap-array constructors not flagged as allocations).
    // The new meta() table is the single source of truth — these
    // tests pin its invariants.
    // ========================================================================

    // Wire assignments are independent of from_byte and meta. A move to a
    // reserved byte must fail even if the count and round trips still agree.
    fn assert_wire_layout<T: Copy + std::fmt::Debug>(
        from: fn(u8) -> Option<T>,
        to: fn(T) -> u8,
        assigned: fn(u8) -> bool,
        expected_count: usize,
    ) {
        let family = std::any::type_name::<T>();
        let mut count = 0;
        for byte in 0..=u8::MAX {
            let decoded = from(byte);
            assert_eq!(decoded.is_some(), assigned(byte), "{family} assignment at {byte:#04x}");
            if let Some(op) = decoded {
                assert_eq!(to(op), byte, "{family}::{op:?} byte drift");
                count += 1;
            }
        }
        assert_eq!(count, expected_count, "{family} variant count drift");
    }

    const SYSTEM_OPCODE_COUNT: usize = 35;

    fn for_every_system_sub_opcode<F: FnMut(SystemSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = SystemSubOpcode::from_byte(byte) {
                assert_eq!(
                    op.to_byte(),
                    byte,
                    "SystemSubOpcode::from_byte({:#04x}).to_byte() drift",
                    byte
                );
                f(op);
            }
        }
    }

    #[test]
    fn system_meta_count_and_wire_bytes_pinned() {
        assert_wire_layout(
            SystemSubOpcode::from_byte,
            SystemSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x02 | 0x10..=0x17 | 0x20..=0x27 | 0x30..=0x33
                | 0x40..=0x46 | 0x4D..=0x51),
            SYSTEM_OPCODE_COUNT,
        );
        for (byte, op, mnemonic) in [
            (0x4D, SystemSubOpcode::StructFieldLoad, "FFI_STRUCT_FIELD_LOAD"),
            (0x4E, SystemSubOpcode::StructFieldStore, "FFI_STRUCT_FIELD_STORE"),
            (0x4F, SystemSubOpcode::StructFieldAddr, "FFI_STRUCT_FIELD_ADDR"),
        ] {
            assert_eq!(SystemSubOpcode::from_byte(byte), Some(op));
            assert_eq!(op.mnemonic(), mnemonic);
        }
    }

    #[test]
    fn system_meta_category_matches_byte_range_band() {
        // The legacy `category()` accessor used 16-byte byte-range
        // windows.  Pin that meta()'s structural categorisation
        // agrees with the encoding bands so renumbering a variant
        // either keeps it in the same band or surfaces a test
        // failure.
        // WIRE-LANDED band exceptions: the 0x52-0x5E memory annex
        // that spilled out of the full 0x40 memory window
        // (static-mut cells, the mem_raw load/store family, the
        // TLS-slot family, TypedArrayStore). These bytes shipped in
        // baked archives before the band discipline. Renumbering
        // them is a wire-schema break — the CATEGORY is the semantic
        // truth, the byte is the frozen accident. ADDING an entry
        // here requires the same conscious decision as bumping a
        // count pin: new variants land INSIDE their band; this list
        // only ever shrinks (via a schema bump).
        // T0852: the whole wire-landed 0x52-0x5F memory annex moved to
        // MemSubOpcode — the exception list is EMPTY, and stays a
        // structure (not deleted) so the discipline note above keeps
        // its enforcement point.
        let band_exceptions: &[(u8, SystemCategory)] = &[];
        let mut exceptions_hit = 0usize;
        for_every_system_sub_opcode(|op| {
            let byte = op.to_byte();
            let expected = if let Some((_, cat)) =
                band_exceptions.iter().find(|(b, _)| *b == byte)
            {
                exceptions_hit += 1;
                *cat
            } else {
                match byte {
                    0x00..=0x0F => SystemCategory::SymbolResolution,
                    0x10..=0x1F => SystemCategory::CallingConvention,
                    0x20..=0x2F => SystemCategory::Marshalling,
                    0x30..=0x3F => SystemCategory::ErrorHandling,
                    0x40..=0x4F => SystemCategory::MemoryOperations,
                    0x50..=0x5F => SystemCategory::CallbackSupport,
                    0x60..=0x6F => SystemCategory::RawPointerOperations,
                    0x70..=0x7F => SystemCategory::TimeOperations,
                    0x80..=0x8F => SystemCategory::SystemCallOperations,
                    0x90..=0x9F => SystemCategory::MachKernelOperations,
                    0xA0..=0xAF => SystemCategory::CbgrMemoryOperations,
                    0xB0..=0xBF => SystemCategory::SynchronizationPrimitives,
                    _ => unreachable!("undefined byte {:#04x}", byte),
                }
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, byte, op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
        // Every exception entry must correspond to a live variant —
        // a schema bump that renumbers one of these must delete its
        // row here in the same change.
        assert_eq!(exceptions_hit, band_exceptions.len(),
            "stale band-exception rows: {} listed, {} matched live variants",
            band_exceptions.len(), exceptions_hit);
    }

    #[test]
    fn system_meta_is_call_iff_calling_convention_band() {
        // Every CallingConvention-band variant is a call (closing the
        // legacy CallFfiAarch64 / CallFfiWin64Arm64 undercount), and
        // no other-band variant is.
        for_every_system_sub_opcode(|op| {
            let in_band = op.meta().category == SystemCategory::CallingConvention;
            assert_eq!(op.is_call(), in_band,
                "{:?}: is_call={} but band-membership={}", op, op.is_call(), in_band);
        });
    }

    #[test]
    fn system_meta_is_marshal_iff_marshalling_band() {
        // Symmetric with is_call: the Marshalling band is the
        // canonical home for marshalling ops, and is_marshal() must
        // agree with band membership.
        for_every_system_sub_opcode(|op| {
            let in_band = op.meta().category == SystemCategory::Marshalling;
            assert_eq!(op.is_marshal(), in_band,
                "{:?}: is_marshal={} but Marshalling band={}", op, op.is_marshal(), in_band);
        });
    }

    #[test]
    fn system_meta_alloc_dealloc_disjoint() {
        // No single op both allocates and deallocates — those are
        // distinct verbs and tagging both would flag a drift defect.
        for_every_system_sub_opcode(|op| {
            assert!(!(op.allocates() && op.deallocates()),
                "{:?}: tagged both allocates and deallocates", op);
        });
    }

    #[test]
    fn system_meta_alloc_dealloc_pairing() {
        // Every allocator has a paired deallocator that the runtime
        // must call to reclaim memory.  The pairing is implicit (by
        // operation family) so we list the expected count of each:
        // CAlloc/CRealloc/CreateCallback/NewByteArray/NewTypedArray/
        // SysMmap/MachVmAllocate/MachSemCreate/CbgrAlloc/
        // CbgrAllocZeroed/CbgrRealloc/CbgrAllocateUser/CbgrReallocUser
        // = 13 allocators.  CFree/FreeCallback/SysMunmap/
        // MachVmDeallocate/MachSemDestroy/CbgrDealloc/CbgrDeallocUser
        // = 7 deallocators (realloc + zeroed variants share their
        // family's free; NewByteArray/NewTypedArray are CBGR-tracked
        // and use CbgrDealloc).  Pin both counts.
        //
        // NOT allocators by this contract (alloc=false in meta):
        // StaticMutAddr / StaticMutAddrSized (process-lifetime cells,
        // no reclaim pair by
        // design), the RawLoad/RawStore family and TlsSlot* family
        // (pure loads/stores over existing memory), and EnvGet/EnvSet/
        // EnvUnset (results are CBGR-tracked values, not paired-
        // reclaim resources) — a copy-paste alloc=true stamp on those
        // rows is exactly the drift this pin exists to catch.
        let mut alloc = 0;
        let mut dealloc = 0;
        for_every_system_sub_opcode(|op| {
            if op.allocates()   { alloc += 1; }
            if op.deallocates() { dealloc += 1; }
        });
        // T0852: the Cbgr / Mach / Waitgroup / byte-array allocators
        // moved to their family gateways; the honest FFI surface
        // allocates via CAlloc, CRealloc, CreateCallback and frees via
        // CFree, FreeCallback.
        assert_eq!(alloc, 3, "allocator count drift");
        assert_eq!(dealloc, 2, "deallocator count drift");
    }

    #[test]
    fn system_meta_mnemonic_uniqueness() {
        // Every mnemonic must be distinct so debug output stays
        // unambiguous.
        let mut seen = verum_common::Set::with_capacity(SYSTEM_OPCODE_COUNT);
        for_every_system_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(seen.insert(m), "duplicate mnemonic {m:?} on variant {op:?}");
        });
        assert_eq!(seen.len(), SYSTEM_OPCODE_COUNT);
    }

    // ========================================================================
    // GpuSubOpcode meta() drift pins
    //
    // Mirrors the SystemSubOpcode pin set.  The legacy `category()`
    // accessor inferred bands from `match self as u8` over 16-byte
    // windows, and `requires_stream()` had a latent undercount for
    // the explicitly-named `MemcpyAsyncH2D` / `MemcpyAsyncD2H`
    // variants that take a `stream:reg` argument but were never
    // tagged.
    // ========================================================================

    fn for_every_gpu_sub_opcode<F: FnMut(GpuSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = GpuSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "GpuSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    #[test]
    fn gpu_meta_count_pinned_at_ninety_seven() {
        let mut count = 0;
        for_every_gpu_sub_opcode(|_| count += 1);
        assert_eq!(count, 97,
            "GpuSubOpcode variant count drift: expected 97, got {}", count);
    }

    #[test]
    fn gpu_meta_category_matches_byte_range_band() {
        // Pin that meta()'s structural categorisation agrees with
        // the prior 16-byte encoding window, so renumbering a
        // variant either keeps it in band or surfaces a test
        // failure.
        for_every_gpu_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => GpuCategory::KernelExecution,
                0x10..=0x1F => GpuCategory::Synchronization,
                0x20..=0x2F => GpuCategory::MemoryOperations,
                0x30..=0x3F => GpuCategory::StreamManagement,
                0x40..=0x4F => GpuCategory::EventManagement,
                0x50..=0x5F => GpuCategory::DeviceManagement,
                0x60..=0x6F => GpuCategory::UnifiedMemory,
                0x70..=0x7F => GpuCategory::GraphApi,
                0x80..=0x8F => GpuCategory::Profiling,
                0x90..=0x9F => GpuCategory::DeviceEnumeration,
                0xA0..=0xAF => GpuCategory::ThreadIntrinsics,
                0xB0..=0xBF => GpuCategory::SharedMemory,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn gpu_meta_async_variants_require_stream() {
        // Closes the legacy `requires_stream()` undercount: every
        // explicitly-named `*Async*` variant takes a stream
        // argument and must report `requires_stream=true`.
        for_every_gpu_sub_opcode(|op| {
            if op.mnemonic().contains("ASYNC") {
                assert!(op.requires_stream(),
                    "{:?} ({}) carries ASYNC in its mnemonic — must require a stream",
                    op, op.mnemonic());
            }
        });
    }

    #[test]
    fn gpu_meta_alloc_dealloc_disjoint() {
        // No single op both allocates and deallocates.  An op
        // tagged as both would be a drift defect at the structural
        // level and break ownership tracking.
        for_every_gpu_sub_opcode(|op| {
            assert!(!(op.allocates() && op.deallocates()),
                "{:?}: tagged both allocates and deallocates", op);
        });
    }

    #[test]
    fn gpu_meta_alloc_dealloc_pairing() {
        // Pin the canonical allocator / deallocator counts so a
        // future "Create" without a paired "Destroy" surfaces here.
        // 9 allocators (Alloc / MallocManaged + 3 stream creators
        // + 2 event creators + GraphCreate / GraphInstantiate);
        // 5 deallocators (Free + Stream/Event/Graph/GraphExec
        // destroyers).
        let mut alloc = 0;
        let mut dealloc = 0;
        for_every_gpu_sub_opcode(|op| {
            if op.allocates()   { alloc += 1; }
            if op.deallocates() { dealloc += 1; }
        });
        assert_eq!(alloc, 9, "allocator count drift");
        assert_eq!(dealloc, 5, "deallocator count drift");
    }

    #[test]
    fn gpu_meta_is_sync_set_pinned() {
        // is_sync covers exactly the four host-side synchronisation
        // ops.  Thread-level barriers (SyncThreads / SyncWarp) sit
        // in the ThreadIntrinsics band and are no-ops on CPU
        // fallback — they intentionally do *not* set is_sync per
        // the legacy semantics (kept to preserve callers that
        // count host-side syncs only).
        let mut sync = 0;
        for_every_gpu_sub_opcode(|op| {
            if op.is_sync() { sync += 1; }
        });
        assert_eq!(sync, 4,
            "host-side sync count drift: expected 4 (SyncStream/SyncDevice/SyncEvent/EventSynchronize)");
    }

    #[test]
    fn gpu_meta_mnemonic_uniqueness_and_prefix() {
        // Every mnemonic must be distinct AND start with `"GPU_"`
        // for grep-ability and to match the encoding-class
        // documentation.
        let mut seen: Vec<&'static str> = Vec::with_capacity(97);
        for_every_gpu_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("GPU_"),
                "{:?}: mnemonic {:?} not in `GPU_*` namespace", op, m);
            assert!(!seen.contains(&m),
                "duplicate mnemonic {:?} on variant {:?}", m, op);
            seen.push(m);
        });
        assert_eq!(seen.len(), 97);
    }

    // ========================================================================
    // TensorSubOpcode meta() drift pins
    //
    // The legacy `category()` accessor used `match self as u8` over
    // irregular byte ranges (most 16-byte windows but a 32-byte
    // band for matrix decompositions and a 4/28-byte split at the
    // top).  Three latent drift defects: (a) duplicate mnemonic
    // `"TENSOR_NORM"` between Self::Norm and Self::TensorNorm;
    // (b) `has_multiple_outputs()` undercount on Topk + SplitAt;
    // (c) `requires_square()` undercount on Inverse, LU, Cholesky.
    // ========================================================================

    fn for_every_tensor_sub_opcode<F: FnMut(TensorSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = TensorSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "TensorSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    const TENSOR_OPCODE_COUNT: usize = 152;

    #[test]
    fn tensor_meta_count_and_wire_bytes_pinned() {
        assert_wire_layout(
            TensorSubOpcode::from_byte,
            TensorSubOpcode::to_byte,
            |byte| matches!(byte, 0x00 | 0x0D..=0x1B | 0x20..=0x27 | 0x30..=0x32 | 0x40..=0x45
                | 0x60..=0x64 | 0x70..=0x81 | 0x83..=0x96 | 0xA0..=0xA2 | 0xB0..=0xB9 | 0xC0..=0xFE),
            TENSOR_OPCODE_COUNT,
        );
        assert_eq!(
            TensorSubOpcode::from_byte(TENSOR_EXT_ESCAPE_SUB_OP),
            None,
            "0xFF must stay permanently reserved for TensorExtSubOpcode escape envelopes"
        );
        for (byte, op, mnemonic) in [
            (0x24, TensorSubOpcode::IndexValue, "TENSOR_INDEX_VALUE"),
            (0x25, TensorSubOpcode::StorageGeometry, "TENSOR_STORAGE_GEOMETRY"),
            (0x26, TensorSubOpcode::Complex128FromComponents, "TENSOR_COMPLEX128_FROM_COMPONENTS"),
            (0x27, TensorSubOpcode::Complex128Components, "TENSOR_COMPLEX128_COMPONENTS"),
            (0xB9, TensorSubOpcode::BatchNorm, "TENSOR_BATCH_NORM"),
        ] {
            assert_eq!(TensorSubOpcode::from_byte(byte), Some(op));
            assert_eq!(op.mnemonic(), mnemonic);
        }
    }

    #[test]
    fn tensor_meta_category_matches_byte_range_band() {
        // Pin meta()'s structural categorisation against the prior
        // irregular byte-range table.  The 0x40-0x5F range is a
        // single 32-byte MatrixDecompositions band; 0xE0-0xE3
        // and 0xE4-0xFF split the top quarter into Regex vs
        // TensorCreationUtility.  Renumbering a variant either
        // keeps it in band or surfaces a test failure here.
        for_every_tensor_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => TensorCategory::Pooling,
                0x10..=0x1F => TensorCategory::ReductionVariants,
                0x20..=0x2F => TensorCategory::AdvancedIndexing,
                0x30..=0x3F => TensorCategory::LinearSystemSolvers,
                0x40..=0x5F => TensorCategory::MatrixDecompositions,
                0x60..=0x6F => TensorCategory::MatrixProperties,
                0x70..=0x7F => TensorCategory::AdvancedOperations,
                0x80..=0x8F => TensorCategory::ExtendedTensorOperations,
                0x90..=0x9F => TensorCategory::TokenizerOperations,
                0xA0..=0xAF => TensorCategory::SamplingOperations,
                0xB0..=0xBF => TensorCategory::InferenceUtility,
                0xC0..=0xCF => TensorCategory::DistributedCollective,
                0xD0..=0xDF => TensorCategory::GradientRdma,
                0xE0..=0xE3 => TensorCategory::Regex,
                0xE4..=0xFE => TensorCategory::TensorCreationUtility,
                TENSOR_EXT_ESCAPE_SUB_OP => {
                    panic!("0xFF is reserved as TensorExtSubOpcode escape marker")
                }
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn tensor_meta_mnemonic_uniqueness() {
        // Every mnemonic must be distinct so diagnostic output and
        // grep-driven debugging stay unambiguous.  The legacy
        // implementation had a `"TENSOR_NORM"` collision between
        // Self::Norm (matrix norm @ 0x64) and Self::TensorNorm
        // (general tensor norm @ 0xB4) — Self::Norm is now spelled
        // `"TENSOR_MATRIX_NORM"` to disambiguate.
        let mut seen = verum_common::Set::with_capacity(TENSOR_OPCODE_COUNT);
        for_every_tensor_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(seen.insert(m), "duplicate mnemonic {m:?} on variant {op:?}");
        });
        assert_eq!(seen.len(), TENSOR_OPCODE_COUNT);
    }

    #[test]
    fn tensor_meta_has_multiple_outputs_set_pinned() {
        // The set of multi-output ops:
        //   * Lstsq           — (x, residuals, rank, s)
        //   * QR / SVD / LU   — decomposition factors
        //   * Eig / EigSym    — eigenvalues + eigenvectors
        //   * Schur           — (T, Z)
        //   * SplitAt         — (dst_a, dst_b)        — closes legacy gap
        //   * Topk            — (values, indices)    — closes legacy gap
        // = 9 multi-output variants total (legacy was 7).
        let mut count = 0;
        for_every_tensor_sub_opcode(|op| {
            if op.has_multiple_outputs() { count += 1; }
        });
        assert_eq!(count, 9,
            "multi-output variant count drift: expected 9 (was 7 pre-fix)");

        // Pin specific variants:
        assert!(TensorSubOpcode::Topk.has_multiple_outputs(),
            "Topk returns (values, indices) — must be multi-output");
        assert!(TensorSubOpcode::SplitAt.has_multiple_outputs(),
            "SplitAt returns (dst_a, dst_b) — must be multi-output");
    }

    #[test]
    fn tensor_meta_requires_square_set_pinned() {
        // The set of square-only ops:
        //   * Det                         — determinant
        //   * Eig / EigSymmetric / Schur  — eigendecompositions
        //   * MatrixPower / Expm / Logm   — matrix-function primitives
        //   * Inverse                     — closes legacy gap
        //   * LU                          — closes legacy gap (LU
        //                                    with pivoting on
        //                                    rectangular is rare)
        //   * Cholesky                    — closes legacy gap (SPD
        //                                    is square by
        //                                    definition)
        // = 10 square-only variants total (legacy was 7).
        let mut count = 0;
        for_every_tensor_sub_opcode(|op| {
            if op.requires_square() { count += 1; }
        });
        assert_eq!(count, 10,
            "square-only variant count drift: expected 10 (was 7 pre-fix)");

        // Pin specific variants:
        assert!(TensorSubOpcode::Inverse.requires_square(),
            "matrix Inverse is only defined on square matrices");
        assert!(TensorSubOpcode::LU.requires_square(),
            "LU decomposition with pivoting is square-only by convention");
        assert!(TensorSubOpcode::Cholesky.requires_square(),
            "Cholesky requires symmetric positive-definite (square)");
    }

    #[test]
    fn tensor_meta_norm_mnemonics_disambiguated() {
        // Pin the disambiguation: matrix-specific Norm is
        // "TENSOR_MATRIX_NORM"; general tensor-norm utility is
        // "TENSOR_NORM".  Reverting either spelling brings the
        // collision back.
        assert_eq!(TensorSubOpcode::Norm.mnemonic(), "TENSOR_MATRIX_NORM");
        assert_eq!(TensorSubOpcode::TensorNorm.mnemonic(), "TENSOR_NORM");
    }

    // ========================================================================
    // ArithSubOpcode meta() drift pins
    //
    // Three latent drift defects fixed by structural per-variant
    // tagging: (a) is_checked() was missing CheckedNeg / CheckedAbs
    // (7→9); (b) is_polymorphic() was missing PolyAbs / PolySignum
    // / PolyMin / PolyMax / PolyClamp (6→11); (c) operand_count()
    // defaulted 13 unary variants (CheckedNeg, CheckedAbs,
    // SaturatingNeg, SaturatingAbs, plus 9 type-conversion ops) to
    // 2 instead of 1.
    // ========================================================================

    fn for_every_arith_sub_opcode<F: FnMut(ArithSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = ArithSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "ArithSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    #[test]
    fn arith_meta_count_matches_allocated_operations() {
        let mut count = 0;
        for_every_arith_sub_opcode(|_| count += 1);
        assert_eq!(count, 64,
            "ArithSubOpcode variant count drift: expected 64, got {}", count);
    }

    #[test]
    fn arith_meta_category_matches_byte_range_band() {
        for_every_arith_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => ArithCategory::CheckedArithmetic,
                0x10..=0x1F => ArithCategory::OverflowingArithmetic,
                0x20..=0x2F => ArithCategory::PolymorphicArithmetic,
                0x30..=0x3F => ArithCategory::SaturatingArithmetic,
                0x40..=0x4F => ArithCategory::WrappingArithmetic,
                0x50..=0x5F => ArithCategory::BitCounting,
                0x60..=0x6F => ArithCategory::BinaryFloat,
                0x70..=0x7F => ArithCategory::TypeConversions,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn arith_meta_is_checked_iff_checked_band() {
        // is_checked ⇔ CheckedArithmetic band — closes the legacy
        // CheckedNeg / CheckedAbs undercount.
        for_every_arith_sub_opcode(|op| {
            let in_band = op.meta().category == ArithCategory::CheckedArithmetic;
            assert_eq!(op.is_checked(), in_band,
                "{:?}: is_checked={} but CheckedArithmetic band={}",
                op, op.is_checked(), in_band);
        });
        assert!(ArithSubOpcode::CheckedNeg.is_checked(),
            "CheckedNeg must be tagged checked");
        assert!(ArithSubOpcode::CheckedAbs.is_checked(),
            "CheckedAbs must be tagged checked");
    }

    #[test]
    fn arith_meta_is_polymorphic_iff_polymorphic_band() {
        // is_polymorphic ⇔ PolymorphicArithmetic band — closes the
        // legacy PolyAbs / PolySignum / PolyMin / PolyMax /
        // PolyClamp undercount.
        for_every_arith_sub_opcode(|op| {
            let in_band = op.meta().category == ArithCategory::PolymorphicArithmetic;
            assert_eq!(op.is_polymorphic(), in_band,
                "{:?}: is_polymorphic={} but PolymorphicArithmetic band={}",
                op, op.is_polymorphic(), in_band);
        });
        for op in [
            ArithSubOpcode::PolyAbs,
            ArithSubOpcode::PolySignum,
            ArithSubOpcode::PolyMin,
            ArithSubOpcode::PolyMax,
            ArithSubOpcode::PolyClamp,
        ] {
            assert!(op.is_polymorphic(),
                "{:?} must be tagged polymorphic (closes legacy gap)", op);
        }
    }

    #[test]
    fn arith_meta_is_overflowing_iff_overflowing_band() {
        for_every_arith_sub_opcode(|op| {
            let in_band = op.meta().category == ArithCategory::OverflowingArithmetic;
            assert_eq!(op.is_overflowing(), in_band,
                "{:?}: is_overflowing={} but OverflowingArithmetic band={}",
                op, op.is_overflowing(), in_band);
        });
    }

    #[test]
    fn arith_meta_is_binary_float_iff_binary_float_band() {
        for_every_arith_sub_opcode(|op| {
            let in_band = op.meta().category == ArithCategory::BinaryFloat;
            assert_eq!(op.is_binary_float(), in_band,
                "{:?}: is_binary_float={} but BinaryFloat band={}",
                op, op.is_binary_float(), in_band);
            // Every binary-float op is exactly 2-operand.
            if op.is_binary_float() {
                assert_eq!(op.operand_count(), 2,
                    "{:?}: is_binary_float requires operand_count == 2", op);
            }
        });
    }

    #[test]
    fn arith_meta_operand_count_unary_set_pinned() {
        // The set of unary (1-operand) variants — 23 total after
        // closing the legacy 13-variant default-to-2 gap.  Pinning
        // the set as a whole means a regression on any of these
        // surfaces here as a count mismatch.
        let unary = [
            // Bit counting unary
            ArithSubOpcode::Clz,
            ArithSubOpcode::Ctz,
            ArithSubOpcode::Popcnt,
            ArithSubOpcode::Bswap,
            ArithSubOpcode::BitReverse,
            // Polymorphic unary
            ArithSubOpcode::PolyNeg,
            ArithSubOpcode::PolyAbs,
            ArithSubOpcode::PolySignum,
            // Wrapping unary
            ArithSubOpcode::WrappingNeg,
            ArithSubOpcode::WrappingAbs,
            // Checked unary — closes legacy gap
            ArithSubOpcode::CheckedNeg,
            ArithSubOpcode::CheckedAbs,
            // Saturating unary — closes legacy gap
            ArithSubOpcode::SaturatingNeg,
            ArithSubOpcode::SaturatingAbs,
            // Type conversion unary — closes legacy gap (9 entries)
            ArithSubOpcode::SextI,
            ArithSubOpcode::ZextI,
            ArithSubOpcode::FptruncF,
            ArithSubOpcode::FpextF,
            ArithSubOpcode::IntTrunc,
            ArithSubOpcode::F32ToBits,
            ArithSubOpcode::F32FromBits,
            ArithSubOpcode::F64ToBits,
            ArithSubOpcode::F64FromBits,
        ];
        for op in &unary {
            assert_eq!(op.operand_count(), 1,
                "{:?}: expected unary (1 operand)", op);
        }
        let mut unary_count = 0;
        for_every_arith_sub_opcode(|op| {
            if op.operand_count() == 1 { unary_count += 1; }
        });
        assert_eq!(unary_count, unary.len(),
            "unary count drift: enumerated set has {} variants, count is {}",
            unary.len(), unary_count);
    }

    #[test]
    fn arith_meta_operand_count_ternary_set_pinned() {
        // Ternary (3-operand) variants: PolyClamp plus the funnel
        // shifts (fshl/fshr take a, b, and the shift amount).
        let mut ternary_count = 0;
        for_every_arith_sub_opcode(|op| {
            if op.operand_count() == 3 { ternary_count += 1; }
        });
        assert_eq!(
            ternary_count, 3,
            "ternary count drift: expected 3 (PolyClamp, FunnelShiftLeft, FunnelShiftRight)"
        );
        assert_eq!(ArithSubOpcode::PolyClamp.operand_count(), 3);
        assert_eq!(ArithSubOpcode::FunnelShiftLeft.operand_count(), 3);
        assert_eq!(ArithSubOpcode::FunnelShiftRight.operand_count(), 3);
    }

    #[test]
    fn arith_meta_capability_flags_at_most_one_per_variant() {
        // is_checked / is_overflowing / is_polymorphic /
        // is_binary_float partition the variant set: at most one
        // can be true for any given variant (variants outside the
        // four flagged bands have all four false).
        for_every_arith_sub_opcode(|op| {
            let count = (op.is_checked() as u32)
                + (op.is_overflowing() as u32)
                + (op.is_polymorphic() as u32)
                + (op.is_binary_float() as u32);
            assert!(count <= 1,
                "{:?}: has {} capability flags set; at most one allowed", op, count);
        });
    }

    #[test]
    fn arith_meta_mnemonic_uniqueness() {
        let mut seen = verum_common::List::with_capacity(64);
        for_every_arith_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(!seen.contains(&m),
                "duplicate mnemonic {:?} on variant {:?}", m, op);
            seen.push(m);
        });
        assert_eq!(seen.len(), 64);
    }

    // ========================================================================
    // MlSubOpcode meta() drift pins
    //
    // The legacy `category()` accessor inferred bands via
    // `match self as u8` over 16-byte windows; the new
    // structurally-tagged `meta().category` decouples encoding
    // from semantics.
    // ========================================================================

    fn for_every_ml_sub_opcode<F: FnMut(MlSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = MlSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "MlSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    const ML_OPCODE_COUNT: usize = 70;

    #[test]
    fn ml_meta_count_and_wire_bytes_pinned() {
        assert_wire_layout(
            MlSubOpcode::from_byte,
            MlSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x06 | 0x10..=0x15 | 0x20..=0x28 | 0x30..=0x3A
                | 0x40..=0x44 | 0x50..=0x54 | 0x60..=0x73 | 0x80..=0x83 | 0x90..=0x92),
            ML_OPCODE_COUNT,
        );
        for (byte, op, mnemonic) in [
            (0x6B, MlSubOpcode::JvpSeed, "ML_JVP_SEED"),
            (0x6C, MlSubOpcode::JvpFinish, "ML_JVP_FINISH"),
            (0x6D, MlSubOpcode::GradScopePush, "ML_GRAD_SCOPE_PUSH"),
            (0x6E, MlSubOpcode::GradScopeInference, "ML_GRAD_SCOPE_INFERENCE"),
            (0x6F, MlSubOpcode::GradScopePop, "ML_GRAD_SCOPE_POP"),
            (0x90, MlSubOpcode::HessianBegin, "ML_HESSIAN_BEGIN"),
            (0x91, MlSubOpcode::HessianFinish, "ML_HESSIAN_FINISH"),
            (0x92, MlSubOpcode::HessianProduct, "ML_HESSIAN_PRODUCT"),
        ] {
            assert_eq!(MlSubOpcode::from_byte(byte), Some(op));
            assert_eq!(op.mnemonic(), mnemonic);
        }
    }

    #[test]
    fn ml_meta_category_matches_byte_range_band() {
        for_every_ml_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => MlCategory::TokenizerOperations,
                0x10..=0x1F => MlCategory::SamplingOperations,
                0x20..=0x2F => MlCategory::InferenceUtility,
                0x30..=0x3F => MlCategory::DistributedCollective,
                0x40..=0x4F => MlCategory::ProcessGroup,
                0x50..=0x5F => MlCategory::PointToPoint,
                // The second-order tape occupies a separate three-byte band.
                0x60..=0x6F | 0x90..=0x92 => MlCategory::GradientOperations,
                0x70..=0x7F => MlCategory::ActorMesh,
                0x80..=0x8F => MlCategory::Rdma,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn ml_meta_is_p2p_iff_p2p_band() {
        // is_p2p is fully band-aligned: every PointToPoint-band
        // variant is a p2p op, no other-band variant is.
        for_every_ml_sub_opcode(|op| {
            let in_band = op.meta().category == MlCategory::PointToPoint;
            assert_eq!(op.is_p2p(), in_band,
                "{:?}: is_p2p={} but PointToPoint band={}",
                op, op.is_p2p(), in_band);
        });
    }

    #[test]
    fn ml_meta_is_collective_subset_of_distributed_band() {
        // is_collective is a strict SUBSET of the
        // DistributedCollective band: every collective op sits in
        // the band, but Vmap*Transform / Pmap*Transform also sit
        // in the band yet are *not* collectives (they're
        // higher-order transformations producing
        // collective-using functions).  Pin the directional
        // implication.
        for_every_ml_sub_opcode(|op| {
            if op.is_collective() {
                assert_eq!(op.meta().category, MlCategory::DistributedCollective,
                    "{:?}: is_collective=true but not in DistributedCollective band", op);
            }
        });
        // Pin the canonical 9-collective set.
        let mut count = 0;
        for_every_ml_sub_opcode(|op| {
            if op.is_collective() { count += 1; }
        });
        assert_eq!(count, 9,
            "is_collective count drift: expected 9 (all-reduce/gather/broadcast/reduce-scatter/barrier + 4 pmap-aggregates)");
        // Pin the *exclusion* of the higher-order transformations.
        assert!(!MlSubOpcode::VmapTransform.is_collective(),
            "VmapTransform is a higher-order transformation, not a collective");
        assert!(!MlSubOpcode::PmapTransform.is_collective(),
            "PmapTransform is a higher-order transformation, not a collective");
    }

    #[test]
    fn ml_meta_is_collective_xor_is_p2p() {
        // is_collective and is_p2p partition the
        // distributed-communication surface: an op is at most one
        // of the two.
        for_every_ml_sub_opcode(|op| {
            assert!(!(op.is_collective() && op.is_p2p()),
                "{:?}: tagged both is_collective and is_p2p", op);
        });
    }

    #[test]
    fn ml_meta_mnemonic_uniqueness_and_prefix() {
        // Every mnemonic must be distinct AND start with `"ML_"`
        // for grep-ability and to match the encoding-class
        // documentation.
        let mut seen = verum_common::Set::with_capacity(ML_OPCODE_COUNT);
        for_every_ml_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("ML_"),
                "{:?}: mnemonic {:?} not in `ML_*` namespace", op, m);
            assert!(seen.insert(m), "duplicate mnemonic {m:?} on variant {op:?}");
        });
        assert_eq!(seen.len(), ML_OPCODE_COUNT);
    }

    // ========================================================================
    // CbgrSubOpcode meta() drift pins
    //
    // Latent drift defect closed: `creates_reference()` was 11/14
    // — missing `SliceSubslice` (creates new FatRef on subrange),
    // `SliceSplitAt` (returns two FatRefs), and `FatToThin`
    // (parallel structure with `ThinToFat` which IS tagged).
    // ========================================================================

    fn for_every_cbgr_sub_opcode<F: FnMut(CbgrSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = CbgrSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "CbgrSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    // ========================================================================
    // T0852 family pin-gate — every gateway enum round-trips its byte
    // space and answers for its pinned variant count.  A byte listed in
    // from_byte but absent from the enum (or vice versa) fails here; a
    // new variant landing without a conscious pin bump fails here.
    // ========================================================================
    #[test]
    fn family_gateway_enums_roundtrip_and_counts_pinned() {
        assert_wire_layout(
            TimeSubOpcode::from_byte,
            TimeSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x06 | 0x20),
            8,
        );
        assert_wire_layout(
            SysSubOpcode::from_byte,
            SysSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x08 | 0x20..=0x25 | 0x30..=0x40),
            32,
        );
        for (byte, operation) in [
            (0x22, SysSubOpcode::BacktraceFrames),
            (0x23, SysSubOpcode::DebugInstructionCount),
            (0x24, SysSubOpcode::DebugResetInstructionCount),
            (0x25, SysSubOpcode::DebugDisassemble),
            (0x33, SysSubOpcode::ArgumentCount),
            (0x34, SysSubOpcode::ArgumentBytes),
            (0x35, SysSubOpcode::EnvironmentBytes),
            (0x36, SysSubOpcode::ContextSlotGet),
            (0x37, SysSubOpcode::ContextSlotSet),
            (0x38, SysSubOpcode::ContextSlotClear),
            (0x39, SysSubOpcode::ContextFramePush),
            (0x3a, SysSubOpcode::ContextFramePop),
            (0x3b, SysSubOpcode::ContextSlotGetPointer),
            (0x3c, SysSubOpcode::ContextSlotSetPointer),
            (0x3d, SysSubOpcode::IoWaitReadable),
            (0x3e, SysSubOpcode::IoWaitWritable),
            (0x3f, SysSubOpcode::ContextSlotPresent),
            (0x40, SysSubOpcode::ContextSlotBind),
        ] {
            assert_eq!(SysSubOpcode::from_byte(byte), Some(operation));
            assert_eq!(operation.to_byte(), byte);
        }
        assert_wire_layout(
            MachSubOpcode::from_byte,
            MachSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x02 | 0x10..=0x13 | 0x20..=0x21),
            9,
        );
        assert_wire_layout(
            SyncSubOpcode::from_byte,
            SyncSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x02 | 0x10..=0x13 | 0x20..=0x21
                | 0x30..=0x35 | 0x40..=0x42 | 0x50..=0x54),
            23,
        );
        assert_eq!(SyncSubOpcode::from_byte(0x41), Some(SyncSubOpcode::ThreadFence));
        assert_eq!(SyncSubOpcode::from_byte(0x42), Some(SyncSubOpcode::CompilerFence));
        assert_eq!(
            MemSubOpcode::from_byte(0x07),
            Some(MemSubOpcode::ListStorageStride)
        );
        assert_eq!(MemSubOpcode::from_byte(0x08), Some(MemSubOpcode::ListStorageRead));
        assert_eq!(MemSubOpcode::from_byte(0x09), Some(MemSubOpcode::ListStorageWrite));
        assert_eq!(MemSubOpcode::from_byte(0x0A), Some(MemSubOpcode::ListStorageMove));
        assert_eq!(
            MemSubOpcode::from_byte(0x0B),
            Some(MemSubOpcode::ListStorageResize)
        );
        assert_eq!(MemSubOpcode::from_byte(0x52), Some(MemSubOpcode::ListStorageEmptyLike));
        assert_eq!(MemSubOpcode::from_byte(0x53), Some(MemSubOpcode::DequeStorageResize));
        assert_eq!(
            MemSubOpcode::from_byte(0x1F),
            Some(MemSubOpcode::DerefScalarRef)
        );
        assert_eq!(MemSubOpcode::from_byte(0x55), Some(MemSubOpcode::VolatileCopy));
        assert_eq!(MemSubOpcode::from_byte(0x56), Some(MemSubOpcode::VolatileSet));
        assert_eq!(MemSubOpcode::from_byte(0x57), Some(MemSubOpcode::SharedSlotInit));
        assert_eq!(MemSubOpcode::from_byte(0x58), Some(MemSubOpcode::SharedSlotTake));
        assert_eq!(MemSubOpcode::from_byte(0x59), Some(MemSubOpcode::SharedSlotDrop));
        assert_eq!(MemSubOpcode::from_byte(0x38), Some(MemSubOpcode::BytesFindByte));
        assert_eq!(MemSubOpcode::from_byte(0x39), Some(MemSubOpcode::BytesCmp));
        assert_eq!(MemSubOpcode::from_byte(0x3A), Some(MemSubOpcode::ListStorageTransfer));
        assert_eq!(MemSubOpcode::from_byte(0x3B), Some(MemSubOpcode::MapProbeHash));
        assert_eq!(MemSubOpcode::from_byte(0x3C), Some(MemSubOpcode::ListFill));
        assert_eq!(MemSubOpcode::from_byte(0x3D), Some(MemSubOpcode::MapProbeKey));
        assert_eq!(MemSubOpcode::from_byte(0x3E), Some(MemSubOpcode::MapReadValue));
        assert_eq!(MemSubOpcode::from_byte(0x3F), Some(MemSubOpcode::MapReplaceValue));
        assert_wire_layout(
            MemSubOpcode::from_byte,
            MemSubOpcode::to_byte,
            |byte| matches!(byte, 0x00..=0x2E | 0x30..=0x3C | 0x40..=0x41 | 0x50..=0x59),
            72,
        );
    }

    #[test]
    fn cbgr_meta_count_pinned_at_sixty() {
        // 46 pre-T0846; +7 (EpochBegin/CheckFat/CheckWrite/Revoke/
        // RegisterRoot/RefRelease/ValidateRef, T0846); +7 (the
        // allocator + public-bridge re-homing, T0852) = 60.
        let mut count = 0;
        for_every_cbgr_sub_opcode(|_| count += 1);
        assert_eq!(count, 60,
            "CbgrSubOpcode variant count drift: expected 60, got {}", count);
    }

    #[test]
    fn cbgr_meta_category_matches_byte_range_band() {
        for_every_cbgr_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => CbgrCategory::SliceInteriorReferences,
                0x10..=0x1F => CbgrCategory::CapabilityOperations,
                0x20..=0x2F => CbgrCategory::GenerationEpoch,
                0x30..=0x3F => CbgrCategory::ReferenceConversion,
                0x40..=0x4F => CbgrCategory::DebugIntrospection,
                0x50..=0x5F => CbgrCategory::Management,
                0x60..=0x6F => CbgrCategory::Allocator,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn cbgr_meta_creates_reference_set_pinned() {
        // The set of reference-creating variants — 15 total after
        // adding `RefField` (task #121) and closing the legacy 11/14
        // undercount.  Pinning the count + named regression
        // assertions guards against future drift.
        let mut count = 0;
        for_every_cbgr_sub_opcode(|op| {
            if op.creates_reference() { count += 1; }
        });
        assert_eq!(count, 17,
            "creates_reference count drift: expected 17 (RefField #121, RefRawAddr #48, RefFieldNamed #42)");
        // Named regression assertions for the closed gaps:
        assert!(CbgrSubOpcode::SliceSubslice.creates_reference(),
            "SliceSubslice produces a new FatRef per its format docs");
        assert!(CbgrSubOpcode::SliceSplitAt.creates_reference(),
            "SliceSplitAt returns two FatRefs per its format docs");
        assert!(CbgrSubOpcode::FatToThin.creates_reference(),
            "FatToThin produces a new thin reference (parallels ThinToFat)");
        // Negative pins: confirm non-creators stay non-creators.
        assert!(!CbgrSubOpcode::Unslice.creates_reference(),
            "Unslice extracts a raw pointer, not a reference");
        assert!(!CbgrSubOpcode::ToRawPtr.creates_reference(),
            "ToRawPtr produces a raw pointer, not a reference");
    }

    #[test]
    fn cbgr_meta_modifies_capabilities_set_pinned() {
        // Capability-modifying variants: CapAttenuate /
        // CapTransfer / MakeShared / MakeExclusive.
        let mut count = 0;
        for_every_cbgr_sub_opcode(|op| {
            if op.modifies_capabilities() { count += 1; }
        });
        assert_eq!(count, 4,
            "modifies_capabilities count drift: expected 4");
        for op in [
            CbgrSubOpcode::CapAttenuate,
            CbgrSubOpcode::CapTransfer,
            CbgrSubOpcode::MakeShared,
            CbgrSubOpcode::MakeExclusive,
        ] {
            assert!(op.modifies_capabilities(),
                "{:?} should modify capabilities", op);
        }
        // CapCheck and CapGet are read-only — must not be tagged.
        assert!(!CbgrSubOpcode::CapCheck.modifies_capabilities(),
            "CapCheck is a read-only predicate");
        assert!(!CbgrSubOpcode::CapGet.modifies_capabilities(),
            "CapGet is a read-only accessor");
    }

    #[test]
    fn cbgr_meta_is_validation_set_pinned() {
        // Validation predicates: CapCheck / ValidateEpoch / IsValid,
        // plus T0846's CheckFat / CheckWrite / ValidateRef and T0852's
        // re-homed ValidateBool.
        let mut count = 0;
        for_every_cbgr_sub_opcode(|op| {
            if op.is_validation() { count += 1; }
        });
        assert_eq!(count, 7,
            "is_validation count drift: expected 7");
        for op in [
            CbgrSubOpcode::CapCheck,
            CbgrSubOpcode::ValidateEpoch,
            CbgrSubOpcode::IsValid,
            CbgrSubOpcode::CheckFat,
            CbgrSubOpcode::CheckWrite,
            CbgrSubOpcode::ValidateRef,
            CbgrSubOpcode::ValidateBool,
        ] {
            assert!(op.is_validation(), "{:?} should be a validation op", op);
        }
    }

    #[test]
    fn cbgr_meta_validation_disjoint_from_modify_and_create() {
        // A validation op is read-only and produces no new
        // reference: it can't simultaneously be a creator or
        // capability-modifier.
        for_every_cbgr_sub_opcode(|op| {
            if op.is_validation() {
                assert!(!op.creates_reference(),
                    "{:?}: validation op cannot create a reference", op);
                assert!(!op.modifies_capabilities(),
                    "{:?}: validation op cannot modify capabilities", op);
            }
        });
    }

    #[test]
    fn cbgr_meta_mnemonic_uniqueness_and_prefix() {
        let mut seen: Vec<&'static str> = Vec::with_capacity(43);
        for_every_cbgr_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("CBGR_"),
                "{:?}: mnemonic {:?} not in `CBGR_*` namespace", op, m);
            assert!(!seen.contains(&m),
                "duplicate mnemonic {:?} on variant {:?}", m, op);
            seen.push(m);
        });
        assert_eq!(seen.len(), 60);
    }

    // ========================================================================
    // SimdSubOpcode meta() drift pins
    //
    // The legacy `category()` accessor used `match self.to_byte()`
    // over irregular byte ranges — most 16-byte windows but with
    // a 32-byte 0x10-0x2F window for Arithmetic.  The irregular
    // band is particularly drift-prone; the new meta() table
    // stamps band membership per-variant.
    // ========================================================================

    fn for_every_simd_sub_opcode<F: FnMut(SimdSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = SimdSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "SimdSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    #[test]
    fn simd_meta_count_pinned_at_sixty_seven() {
        let mut count = 0;
        for_every_simd_sub_opcode(|_| count += 1);
        assert_eq!(count, 67,
            "SimdSubOpcode variant count drift: expected 67, got {}", count);
    }

    #[test]
    fn simd_meta_category_matches_byte_range_band() {
        // Pin the irregular byte-range table — the 0x10-0x2F
        // 32-byte Arithmetic band is the canonical layout.
        for_every_simd_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => SimdCategory::VectorCreation,
                0x10..=0x2F => SimdCategory::Arithmetic,
                0x30..=0x3F => SimdCategory::Reduction,
                0x40..=0x4F => SimdCategory::Comparison,
                0x50..=0x5F => SimdCategory::Memory,
                0x60..=0x6F => SimdCategory::ShufflePermute,
                0x70..=0x7F => SimdCategory::Bitwise,
                0x80..=0x8F => SimdCategory::Mask,
                0x90..=0x9F => SimdCategory::TypeConversion,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn simd_meta_operand_count_partition() {
        // Every variant returns operand_count in {0, 1, 2, 3}.
        for_every_simd_sub_opcode(|op| {
            let oc = op.operand_count();
            assert!((0..=3).contains(&oc),
                "{:?}: operand_count {} outside {{0,1,2,3}}", op, oc);
        });
        // Pin the named nullary set (only mask constants).
        let nullary = [
            SimdSubOpcode::MaskAll,
            SimdSubOpcode::MaskNone,
        ];
        let mut nullary_count = 0;
        for_every_simd_sub_opcode(|op| {
            if op.operand_count() == 0 { nullary_count += 1; }
        });
        assert_eq!(nullary_count, nullary.len(),
            "nullary count drift: expected {}", nullary.len());
        for op in &nullary {
            assert_eq!(op.operand_count(), 0, "{:?} should be nullary", op);
        }
        // Pin the canonical ternary set (Fma + Select + Insert +
        // MaskedLoad/Store + Gather + Scatter = 7 ops).
        let ternary = [
            SimdSubOpcode::Fma,
            SimdSubOpcode::Select,
            SimdSubOpcode::Insert,
            SimdSubOpcode::MaskedLoad,
            SimdSubOpcode::MaskedStore,
            SimdSubOpcode::Gather,
            SimdSubOpcode::Scatter,
        ];
        let mut ternary_count = 0;
        for_every_simd_sub_opcode(|op| {
            if op.operand_count() == 3 { ternary_count += 1; }
        });
        assert_eq!(ternary_count, ternary.len(),
            "ternary count drift: expected {}", ternary.len());
        for op in &ternary {
            assert_eq!(op.operand_count(), 3, "{:?} should be ternary", op);
        }
    }

    #[test]
    fn simd_meta_llvm_intrinsic_well_formed() {
        // Every llvm_intrinsic value, when present, starts with
        // `"llvm."` for grep-ability and to match the LLVM
        // intrinsic-name convention.
        for_every_simd_sub_opcode(|op| {
            if let Some(name) = op.llvm_intrinsic() {
                assert!(name.starts_with("llvm."),
                    "{:?}: llvm_intrinsic {:?} not in `llvm.*` namespace", op, name);
            }
        });
    }

    #[test]
    fn simd_meta_mlir_op_well_formed() {
        // Every mlir_op value, when present, contains a `.`
        // separator (dialect.op).
        for_every_simd_sub_opcode(|op| {
            if let Some(name) = op.mlir_op() {
                assert!(name.contains('.'),
                    "{:?}: mlir_op {:?} missing dialect.op separator", op, name);
            }
        });
    }

    #[test]
    fn simd_meta_reduction_band_has_llvm_intrinsics() {
        // Every Reduction-band variant must lower to a
        // `@llvm.vector.reduce.*` intrinsic.  Pin the
        // band-membership ⇒ intrinsic-presence implication.
        for_every_simd_sub_opcode(|op| {
            if op.meta().category == SimdCategory::Reduction {
                let name = op.llvm_intrinsic()
                    .unwrap_or_else(|| panic!("{:?}: Reduction band must define llvm_intrinsic", op));
                assert!(name.starts_with("llvm.vector.reduce."),
                    "{:?}: reduction llvm_intrinsic {:?} doesn't match `llvm.vector.reduce.*`",
                    op, name);
            }
        });
    }

    #[test]
    fn simd_meta_cmp_band_uses_arith_cmpf() {
        // The float-comparison family (CmpEq..CmpGe) shares the
        // single MLIR `arith.cmpf` op (predicate is an attribute).
        // Pin that they all map there.
        let cmp_family = [
            SimdSubOpcode::CmpEq, SimdSubOpcode::CmpNe,
            SimdSubOpcode::CmpLt, SimdSubOpcode::CmpLe,
            SimdSubOpcode::CmpGt, SimdSubOpcode::CmpGe,
        ];
        for op in &cmp_family {
            assert_eq!(op.mlir_op(), Some("arith.cmpf"),
                "{:?} must lower to arith.cmpf", op);
        }
    }

    #[test]
    fn simd_meta_mnemonic_uniqueness() {
        let mut seen: Vec<&'static str> = Vec::with_capacity(67);
        for_every_simd_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(!seen.contains(&m),
                "duplicate mnemonic {:?} on variant {:?}", m, op);
            seen.push(m);
        });
        assert_eq!(seen.len(), 67);
    }

    // ========================================================================
    // CharSubOpcode meta() drift pins
    //
    // Latent drift defect closed: `returns_char()` was 6/7 —
    // missing DecodeUtf8 (which explicitly returns a char per its
    // doc).  Both `category()` and `is_ascii_fast_path()` were
    // also byte-range driven; the new meta() table is structural.
    // ========================================================================

    fn for_every_char_sub_opcode<F: FnMut(CharSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = CharSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte,
                    "CharSubOpcode::from_byte({:#04x}).to_byte() drift", byte);
                f(op);
            }
        }
    }

    #[test]
    fn char_meta_count_pinned_at_thirty_two() {
        let mut count = 0;
        for_every_char_sub_opcode(|_| count += 1);
        assert_eq!(count, 32,
            "CharSubOpcode variant count drift: expected 32, got {}", count);
    }

    #[test]
    fn char_meta_category_matches_byte_range_band() {
        for_every_char_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => CharCategory::AsciiClassification,
                0x10..=0x1F => CharCategory::AsciiCaseConversion,
                0x20..=0x2F => CharCategory::UnicodeClassification,
                0x30..=0x3F => CharCategory::UnicodeCaseConversion,
                0x40..=0x4F => CharCategory::CharValueOperations,
                0x50..=0x5F => CharCategory::Utf8EncodingDecoding,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected,
                "{:?} (byte {:#04x}): meta category {:?} disagrees with byte-range band {:?}",
                op, op.to_byte(), op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn char_meta_is_ascii_fast_path_iff_ascii_band() {
        // is_ascii_fast_path ⇔ AsciiClassification ∪
        // AsciiCaseConversion bands.
        for_every_char_sub_opcode(|op| {
            let in_ascii_band = matches!(op.meta().category,
                CharCategory::AsciiClassification | CharCategory::AsciiCaseConversion);
            assert_eq!(op.is_ascii_fast_path(), in_ascii_band,
                "{:?}: is_ascii_fast_path={} but ASCII band membership={}",
                op, op.is_ascii_fast_path(), in_ascii_band);
        });
    }

    #[test]
    fn char_meta_returns_bool_xor_returns_char() {
        // returns_bool and returns_char are mutually exclusive
        // (an op that returns Bool can't also return Char).
        for_every_char_sub_opcode(|op| {
            assert!(!(op.returns_bool() && op.returns_char()),
                "{:?}: tagged both returns_bool and returns_char", op);
        });
    }

    #[test]
    fn char_meta_returns_bool_set_pinned() {
        // The set of bool-returning predicates: every IsX ASCII
        // + EqIgnoreCaseAscii + every IsX Unicode = 19 total.
        let mut count = 0;
        for_every_char_sub_opcode(|op| {
            if op.returns_bool() { count += 1; }
        });
        assert_eq!(count, 19, "returns_bool count drift: expected 19");
    }

    #[test]
    fn char_meta_returns_char_set_pinned() {
        // The set of char-returning ops — 7 total after closing
        // the legacy 6/7 DecodeUtf8 undercount.
        let mut count = 0;
        for_every_char_sub_opcode(|op| {
            if op.returns_char() { count += 1; }
        });
        assert_eq!(count, 7,
            "returns_char count drift: expected 7 (was 6 pre-fix; DecodeUtf8 closed)");
        // Named regression assertions for the closed gap:
        assert!(CharSubOpcode::DecodeUtf8.returns_char(),
            "DecodeUtf8 returns a char per its format docs");
        // Pin the rest of the set by name:
        for op in [
            CharSubOpcode::ToUppercaseAscii,
            CharSubOpcode::ToLowercaseAscii,
            CharSubOpcode::ToUppercaseUnicode,
            CharSubOpcode::ToLowercaseUnicode,
            CharSubOpcode::ToTitlecaseUnicode,
            CharSubOpcode::FromCodePoint,
        ] {
            assert!(op.returns_char(), "{:?} should return a char", op);
        }
        // Negative pins:
        assert!(!CharSubOpcode::EncodeUtf8.returns_char(),
            "EncodeUtf8 returns bytes, not a char");
        assert!(!CharSubOpcode::ToCodePoint.returns_char(),
            "ToCodePoint returns u32 code-point, not a char");
    }

    #[test]
    fn char_meta_mnemonic_uniqueness_and_prefix() {
        let mut seen: Vec<&'static str> = Vec::with_capacity(32);
        for_every_char_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("CHAR_"),
                "{:?}: mnemonic {:?} not in `CHAR_*` namespace", op, m);
            assert!(!seen.contains(&m),
                "duplicate mnemonic {:?} on variant {:?}", m, op);
            seen.push(m);
        });
        assert_eq!(seen.len(), 32);
    }

    // ========================================================================
    // CubicalSubOpcode meta() drift pins
    // ========================================================================

    fn for_every_cubical_sub_opcode<F: FnMut(CubicalSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = CubicalSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte);
                f(op);
            }
        }
    }

    #[test]
    fn cubical_meta_count_pinned_at_nineteen() {
        let mut count = 0;
        for_every_cubical_sub_opcode(|_| count += 1);
        assert_eq!(count, 19,
            "CubicalSubOpcode variant count drift: expected 19, got {}", count);
    }

    #[test]
    fn cubical_meta_category_matches_byte_range_band() {
        for_every_cubical_sub_opcode(|op| {
            let expected = match op.to_byte() {
                0x00..=0x0F => CubicalCategory::PathConstruction,
                0x10..=0x1F => CubicalCategory::TransportComposition,
                0x20..=0x2F => CubicalCategory::IntervalOperations,
                0x30..=0x3F => CubicalCategory::Univalence,
                _ => unreachable!("undefined byte {:#04x}", op.to_byte()),
            };
            assert_eq!(op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn cubical_meta_mnemonic_uniqueness_and_prefix() {
        let mut seen: Vec<&'static str> = Vec::with_capacity(19);
        for_every_cubical_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("CUB_"),
                "{:?}: mnemonic {:?} not in `CUB_*` namespace", op, m);
            assert!(!seen.contains(&m), "duplicate mnemonic {:?}", m);
            seen.push(m);
        });
        assert_eq!(seen.len(), 19);
    }

    // ========================================================================
    // LogSubOpcode meta() drift pins
    // ========================================================================

    fn for_every_log_sub_opcode<F: FnMut(LogSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = LogSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte);
                f(op);
            }
        }
    }

    #[test]
    fn log_meta_count_pinned_at_nine() {
        let mut count = 0;
        for_every_log_sub_opcode(|_| count += 1);
        assert_eq!(count, 9,
            "LogSubOpcode variant count drift: expected 9, got {}", count);
    }

    #[test]
    fn log_meta_severity_ordering() {
        // Strict severity ordering: Error < Warning < Info < Debug < Trace.
        // (Lower number = more severe.)
        assert_eq!(LogSubOpcode::Error.severity(), 0);
        assert_eq!(LogSubOpcode::Warning.severity(), 1);
        assert_eq!(LogSubOpcode::Info.severity(), 2);
        assert_eq!(LogSubOpcode::Debug.severity(), 3);
        assert_eq!(LogSubOpcode::Trace.severity(), 4);
        // Non-severity ops use 255 sentinel.
        for op in [LogSubOpcode::Structured, LogSubOpcode::Flush,
                   LogSubOpcode::SetLevel, LogSubOpcode::GetLevel] {
            assert_eq!(op.severity(), 255,
                "{:?}: non-severity op must use 255 sentinel", op);
        }
    }

    #[test]
    fn log_meta_is_log_level_partition() {
        // is_log_level=true ⇔ op emits a log entry (the five
        // named levels + Structured).  Flush/SetLevel/GetLevel
        // are pure control ops.
        let level_emitters = [
            LogSubOpcode::Info,
            LogSubOpcode::Warning,
            LogSubOpcode::Error,
            LogSubOpcode::Debug,
            LogSubOpcode::Trace,
            LogSubOpcode::Structured,
        ];
        let control_ops = [
            LogSubOpcode::Flush,
            LogSubOpcode::SetLevel,
            LogSubOpcode::GetLevel,
        ];
        for op in &level_emitters {
            assert!(op.is_log_level(), "{:?} should be is_log_level", op);
        }
        for op in &control_ops {
            assert!(!op.is_log_level(), "{:?} is a control op", op);
        }
        let mut count = 0;
        for_every_log_sub_opcode(|op| {
            if op.is_log_level() { count += 1; }
        });
        assert_eq!(count, 6, "is_log_level count drift: expected 6");
    }

    #[test]
    fn log_meta_mnemonic_uniqueness_and_prefix() {
        let mut seen: Vec<&'static str> = Vec::with_capacity(9);
        for_every_log_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("LOG_"),
                "{:?}: mnemonic {:?} not in `LOG_*` namespace", op, m);
            assert!(!seen.contains(&m), "duplicate mnemonic {:?}", m);
            seen.push(m);
        });
        assert_eq!(seen.len(), 9);
    }

    // ========================================================================
    // TextSubOpcode meta() drift pins
    // ========================================================================

    fn for_every_text_sub_opcode<F: FnMut(TextSubOpcode)>(mut f: F) {
        for byte in 0u8..=0xFF {
            if let Some(op) = TextSubOpcode::from_byte(byte) {
                assert_eq!(op.to_byte(), byte);
                f(op);
            }
        }
    }

    const TEXT_WIRE_SUB_OPS: [(TextSubOpcode, u8); 24] = [
        (TextSubOpcode::Copy, 0x00),
        (TextSubOpcode::AdoptOwned, 0x01),
        (TextSubOpcode::ReleaseStorage, 0x02),
        (TextSubOpcode::ParseInt, 0x10),
        (TextSubOpcode::ParseFloat, 0x11),
        (TextSubOpcode::IntToText, 0x20),
        (TextSubOpcode::FloatToText, 0x21),
        (TextSubOpcode::UIntToText, 0x22),
        (TextSubOpcode::ByteLen, 0x30),
        (TextSubOpcode::CharLen, 0x31),
        (TextSubOpcode::IsEmpty, 0x32),
        (TextSubOpcode::IsUtf8, 0x33),
        (TextSubOpcode::AsBytes, 0x34),
        (TextSubOpcode::Capacity, 0x35),
        (TextSubOpcode::TryZeroOwned, 0x36),
        (TextSubOpcode::AppendReserved, 0x37),
        (TextSubOpcode::Slice, 0x38),
        (TextSubOpcode::HasPrefix, 0x39),
        (TextSubOpcode::HasSuffix, 0x3A),
        (TextSubOpcode::Trim, 0x3B),
        (TextSubOpcode::Split, 0x3C),
        (TextSubOpcode::FxHash, 0x3D),
        (TextSubOpcode::Eq, 0x3E),
        (TextSubOpcode::Cmp, 0x3F),
    ];

    #[test]
    fn text_meta_wire_codes_and_reserved_bytes_are_pinned() {
        for (op, byte) in TEXT_WIRE_SUB_OPS {
            assert_eq!(op.to_byte(), byte, "wire identity changed for {op:?}");
        }
        for byte in 0u8..=0xFF {
            let expected = TEXT_WIRE_SUB_OPS.iter()
                .find_map(|(op, assigned)| (*assigned == byte).then_some(*op));
            assert_eq!(TextSubOpcode::from_byte(byte), expected,
                "assigned/reserved Text sub-opcode changed at {byte:#04x}");
        }
    }

    #[test]
    fn text_meta_category_follows_operation_contract() {
        for_every_text_sub_opcode(|op| {
            let expected = match op {
                TextSubOpcode::Copy
                | TextSubOpcode::AdoptOwned
                | TextSubOpcode::Slice
                | TextSubOpcode::Trim => TextCategory::Construction,
                TextSubOpcode::ParseInt | TextSubOpcode::ParseFloat => TextCategory::ParseFromText,
                TextSubOpcode::IntToText | TextSubOpcode::FloatToText | TextSubOpcode::UIntToText => TextCategory::ConvertToText,
                // Releasing storage returns Unit and leaves an empty live
                // descriptor; its wire slot does not make it a constructor.
                TextSubOpcode::ReleaseStorage | TextSubOpcode::ByteLen | TextSubOpcode::CharLen
                | TextSubOpcode::IsEmpty | TextSubOpcode::IsUtf8 | TextSubOpcode::AsBytes
                | TextSubOpcode::Capacity | TextSubOpcode::TryZeroOwned
                | TextSubOpcode::AppendReserved
                | TextSubOpcode::HasPrefix | TextSubOpcode::HasSuffix
                | TextSubOpcode::Split | TextSubOpcode::FxHash
                | TextSubOpcode::Eq | TextSubOpcode::Cmp => TextCategory::Manipulation,
            };
            assert_eq!(op.meta().category, expected);
            assert_eq!(op.category(), expected.as_str());
        });
    }

    #[test]
    fn text_meta_returns_text_xor_is_parse() {
        // returns_text and is_parse_operation are disjoint —
        // parsing produces a non-text result; producing text
        // doesn't parse.
        for_every_text_sub_opcode(|op| {
            assert!(!(op.returns_text() && op.is_parse_operation()),
                "{:?}: tagged both returns_text and is_parse_operation", op);
        });
    }

    #[test]
    fn text_meta_returns_text_iff_construction_or_convert_band() {
        // returns_text ⇔ Construction band ∪ ConvertToText band.
        for_every_text_sub_opcode(|op| {
            let in_band = matches!(op.meta().category,
                TextCategory::Construction | TextCategory::ConvertToText);
            assert_eq!(op.returns_text(), in_band,
                "{:?}: returns_text={} but text-producing-band={}",
                op, op.returns_text(), in_band);
        });
    }

    #[test]
    fn text_meta_is_parse_iff_parse_band() {
        for_every_text_sub_opcode(|op| {
            let in_band = op.meta().category == TextCategory::ParseFromText;
            assert_eq!(op.is_parse_operation(), in_band);
        });
    }

    #[test]
    fn text_meta_mnemonic_uniqueness_and_prefix() {
        let mut seen = verum_common::List::with_capacity(TEXT_WIRE_SUB_OPS.len());
        for_every_text_sub_opcode(|op| {
            let m = op.mnemonic();
            assert!(m.starts_with("TEXT_"),
                "{:?}: mnemonic {:?} not in `TEXT_*` namespace", op, m);
            assert!(!seen.contains(&m), "duplicate mnemonic {:?}", m);
            seen.push(m);
        });
        assert_eq!(seen.len(), TEXT_WIRE_SUB_OPS.len());
    }
}
