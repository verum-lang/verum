//! # Industrial-Grade Intrinsic Registry
//!
//! This module defines the complete intrinsic registry for Verum, mapping intrinsic
//! names to their optimal implementation strategies across the entire execution stack:
//!
//! - **VBC Interpreter**: Direct dispatch to specialized handlers (~5-20 cycles)
//! - **JIT Compilation**: Inline VBC sequences for hotspot compilation
//! - **MLIR Lowering**: Zero-overhead LLVM IR generation
//! - **AOT Compilation**: Native instruction mapping
//!
//! ## Design Principles
//!
//! 1. **Complete Coverage**: All ~150+ intrinsics from core/sys/intrinsics.vr
//! 2. **Optimal Dispatch**: Category-based lookup with O(1) hash access
//! 3. **Zero Overhead**: Direct VBC opcode mapping where possible
//! 4. **LLVM Transparency**: All operations visible to LLVM optimization passes
//!
//! ## Intrinsic Categories
//!
//! | Category | Count | Primary Opcode Range | Example |
//! |----------|-------|---------------------|---------|
//! | Arithmetic | 20+ | 0x10-0x2F | add_i64, mul_overflow |
//! | Atomic | 25+ | 0x48-0x4B | atomic_load_u64, atomic_cas |
//! | Memory | 10+ | 0x46-0x47, 0x72-0x73 | memcpy, ptr_read |
//! | System | 15+ | 0x45, 0x4E-0x4F | syscall0-6, tls_get |
//! | Math | 20+ | 0x29, 0x2B-0x2C | sqrt_f64, sin_f64 |
//! | Bit | 10+ | 0x20-0x27 | clz, ctz, popcnt |
//! | Control | 5+ | 0xC3-0xC4 | panic, unreachable |
//! | CBGR | 10+ | 0x70-0x77 | cbgr_validate |
//! | Futex | 5+ | Library | futex_wait, futex_wake |

use std::collections::HashMap;
use std::sync::LazyLock;

use crate::instruction::{
    ArithSubOpcode, GpuSubOpcode, MathSubOpcode, MlSubOpcode, Opcode, TensorExtSubOpcode,
    TensorGeometryField, TensorSubOpcode,
};

/// Global intrinsic registry singleton.
///
/// Thread-safe lazy initialization ensures the registry is built exactly once.
pub static INTRINSIC_REGISTRY: LazyLock<IntrinsicRegistry> = LazyLock::new(IntrinsicRegistry::new);

const CBGR_ALLOC: &str = "cbgr_alloc";
const CBGR_ALLOC_ZEROED: &str = "cbgr_alloc_zeroed";
const CBGR_REALLOC: &str = "cbgr_realloc";

/// Inline instructions which still need a declaration to construct Result.Err.
/// User-pointer operations in the same opcode family do not return Result.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum AllocationIntrinsic {
    /// Allocate writable storage.
    Alloc,
    /// Allocate zero-initialized storage.
    AllocZeroed,
    /// Resize an owned allocation.
    Realloc,
}

impl AllocationIntrinsic {
    /// Decode only the operations which return a nominal allocation error.
    pub fn from_cbgr(sub_op: u8) -> Option<Self> {
        use crate::instruction::CbgrSubOpcode as C;
        match C::from_byte(sub_op)? {
            C::Alloc => Some(Self::Alloc),
            C::AllocZeroed => Some(Self::AllocZeroed),
            C::ReallocInternal => Some(Self::Realloc),
            _ => None,
        }
    }

    /// Resolve an explicit intrinsic marker. Function spellings are not keys.
    pub fn from_marker(marker: &str) -> Option<Self> {
        match marker {
            CBGR_ALLOC => Some(Self::Alloc),
            CBGR_ALLOC_ZEROED => Some(Self::AllocZeroed),
            CBGR_REALLOC => Some(Self::Realloc),
            _ => None,
        }
    }

    /// The same key used to select the inline lowering.
    pub const fn marker(self) -> &'static str {
        match self {
            Self::Alloc => CBGR_ALLOC,
            Self::AllocZeroed => CBGR_ALLOC_ZEROED,
            Self::Realloc => CBGR_REALLOC,
        }
    }
}

/// Dynamic collection members that append an entire argument without observing or
/// mutating its contents. Both execution tiers dispatch the same member.
pub fn appends_owned_element(
    owner: verum_common::well_known_types::WellKnownType,
    member: &str,
    explicit_arity: usize,
) -> bool {
    owner == verum_common::well_known_types::WellKnownType::List
        && member == "push"
        && explicit_arity == 1
}

/// Indexed members of the runtime List. Inserting transfers the incoming
/// element. Removing transfers an element already present in the allocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IndexedListOperation {
    /// Transfer the incoming element into the backing allocation.
    Insert,
    /// Return the element previously stored at the index.
    Remove,
}

impl IndexedListOperation {
    /// Select the indexed operation for this canonical owner, member and argument count.
    pub fn select(
        owner: verum_common::well_known_types::WellKnownType,
        member: &str,
        arity: usize,
    ) -> Option<Self> {
        use verum_common::well_known_types::WellKnownType;
        match (owner, member, arity) {
            (WellKnownType::List, "insert", 2) => Some(Self::Insert),
            (WellKnownType::List, "remove", 1) => Some(Self::Remove),
            _ => None,
        }
    }

    /// Only the unconstrained inherent implementation of the canonical List
    /// owns these two runtime methods. A specialized implementation keeps its
    /// selected body even when its method name and argument types coincide.
    pub fn declaration(
        module: &str,
        declaration: &verum_ast::decl::ImplDecl,
        method: &verum_ast::FunctionDecl,
    ) -> Option<Self> {
        use verum_ast::{
            FunctionParamKind, GenericArg, TypeKind, decl::ImplKind, ty::GenericParamKind,
        };
        use verum_common::well_known_types::WellKnownType;
        let (receiver, operands) = method.params.split_first()?;
        let operation = Self::select(WellKnownType::List, method.name.as_str(), operands.len())?;
        let ImplKind::Inherent(target) = &declaration.kind else {
            return None;
        };
        let [parameter] = declaration.generics.as_slice() else {
            return None;
        };
        let GenericParamKind::Type {
            name,
            bounds,
            default: None,
        } = &parameter.kind
        else {
            return None;
        };
        let TypeKind::Generic { base, args } = &target.kind else {
            return None;
        };
        let TypeKind::Path(owner) = &base.kind else {
            return None;
        };
        let [GenericArg::Type(argument)] = args.as_slice() else {
            return None;
        };
        let is_element = |ty: &verum_ast::Type| {
            matches!(&ty.kind, TypeKind::Path(path)
            if path.as_ident().is_some_and(|id| id.name == name.name))
        };
        if WellKnownType::from_declaration(owner.as_ident()?.as_str(), module)
            != Some(WellKnownType::List)
            || declaration.is_unsafe
            || declaration.specialize_attr.is_some()
            || declaration.generic_where_clause.is_some()
            || declaration.meta_where_clause.is_some()
            || parameter.is_implicit
            || !bounds.is_empty()
            || !is_element(argument)
            || !matches!(receiver.kind, FunctionParamKind::SelfRefMut)
            || method.params.iter().any(|p| !p.attributes.is_empty())
            || method.is_async
            || method.is_generator
            || method.is_meta
            || method.is_unsafe
            || method.is_variadic
            || !method.attributes.is_empty()
            || method.std_attr.is_some()
            || method.throws_clause.is_some()
            || method.extern_abi.is_some()
            || method.generic_where_clause.is_some()
            || method.meta_where_clause.is_some()
            || !method.requires.is_empty()
            || !method.ensures.is_empty()
            || !method.contexts.is_empty()
            || !method.generics.is_empty()
            || !matches!(&operands[0].kind, FunctionParamKind::Regular { ty, default_value: None, .. } if matches!(ty.kind, TypeKind::Int))
        {
            return None;
        }
        match operation {
            Self::Insert
                if matches!(&operands[1].kind, FunctionParamKind::Regular { ty, default_value: None, .. } if is_element(ty))
                    && method
                        .return_type
                        .as_ref()
                        .is_none_or(|ty| matches!(ty.kind, TypeKind::Unit)) =>
            {
                Some(operation)
            }
            Self::Remove if method.return_type.as_ref().is_some_and(is_element) => Some(operation),
            _ => None,
        }
    }
}

/// Inspect the environment of a live synchronous function without invoking it.
pub const CALLABLE_ENVIRONMENT_QUERY: &str = "callable_is_environment_free";

/// The function's argument and result types are opaque to the environment check.
pub fn accepts_callable_environment_query(declaration: &crate::module::FunctionDescriptor) -> bool {
    use crate::types::{CbgrTier, Mutability, TypeId, TypeRef};
    let Some([Some(TypeRef::Reference { inner, tier: CbgrTier::Tier0, mutability: Mutability::Immutable })]) =
        declaration.semantic_parameter_types() else { return false };
    let logical = TypeRef::Concrete(TypeId::BOOL);
    declaration.contexts.is_empty() && declaration.return_type == logical
        && declaration.semantic_return.as_ref() == Some(&logical)
        && matches!(&**inner, TypeRef::Function { is_async: false, contexts, .. } if contexts.is_empty())
        && declaration.params[0].type_ref == **inner
}

const fn signal_watch(name: &'static str, op: crate::signal_watch::SignalWatchOp) -> Intrinsic {
    Intrinsic {
        // Installing/restoring a disposition and draining its counter change
        // process state; these are permission-bearing system operations.
        name, category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::Unsafe, IntrinsicHint::RequiresPermission],
        param_count: 1, return_count: 1, strategy: CodegenStrategy::LinuxSignal(op),
        mlir_op: None, doc: "Observe Linux process signal deliveries under an exclusive disposition ticket",
    }
}

/// Blocking worker operations use declaration-owned calls. Both execution tiers
/// validate the semantic callback ABI before treating a register as a callable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PoolOperation {
    /// Create a local worker pool.
    Create,
    /// Schedule work on the specified pool.
    Submit,
    /// Schedule work on the global pool.
    GlobalSubmit,
    /// Schedule work that owns its completion on the specified pool.
    Dispatch,
    /// Schedule work that owns its completion on the global pool.
    GlobalDispatch,
    /// Run an async entry on a dedicated worker that owns its suspended frame.
    GlobalDispatchAsync,
    /// Give an outstanding cooperative worker one scheduler turn.
    PollWorkers,
    /// Collect one result.
    Await,
    /// Shut down a local pool.
    Destroy,
}

impl PoolOperation {
    /// Largest positive count whose native u64 worker-handle array fits the
    /// signed machine-word allocation size.
    pub const MAX_WORKERS: i64 = i64::MAX / std::mem::size_of::<u64>() as i64;

    /// A callback's visible signature alone grants no ownership of captured state.
    pub const CAPTURE_REFUSAL: &'static str = "blocking pool callback captures have no transferable owner";

    /// Operations with runtime bodies emitted by the target.
    pub const ALL: [Self; 9] = [
        Self::Create, Self::Submit, Self::GlobalSubmit, Self::Dispatch, Self::GlobalDispatch,
        Self::GlobalDispatchAsync, Self::PollWorkers, Self::Await, Self::Destroy,
    ];

    /// Canonical identity recorded in a source or archive declaration.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Create => "pool_create",
            Self::Submit => "pool_submit",
            Self::GlobalSubmit => "pool_global_submit",
            Self::Dispatch => "pool_dispatch",
            Self::GlobalDispatch => "pool_global_dispatch",
            Self::GlobalDispatchAsync => "pool_global_dispatch_async",
            Self::PollWorkers => "pool_poll_workers",
            Self::Await => "pool_await",
            Self::Destroy => "pool_destroy",
        }
    }

    /// Number of VBC arguments supplied to this operation.
    pub const fn parameter_count(self) -> u8 {
        match self {
            Self::Submit | Self::Dispatch => 3,
            Self::GlobalSubmit | Self::GlobalDispatch | Self::GlobalDispatchAsync => 2,
            Self::PollWorkers => 0,
            _ => 1,
        }
    }

    /// The callback itself publishes completion; the pool keeps no result.
    pub const fn is_dispatch(self) -> bool {
        matches!(self, Self::Dispatch | Self::GlobalDispatch | Self::GlobalDispatchAsync)
    }

    /// A global submission omits the local pool operand.
    pub const fn is_global_submission(self) -> bool {
        matches!(self, Self::GlobalSubmit | Self::GlobalDispatch | Self::GlobalDispatchAsync)
    }

    const fn entry(self) -> Intrinsic {
        Intrinsic {
            name: self.name(),
            category: IntrinsicCategory::Async,
            hints: &[IntrinsicHint::SideEffect],
            param_count: self.parameter_count(),
            return_count: if self.is_dispatch() || matches!(self, Self::Destroy | Self::PollWorkers) { 0 } else { 1 },
            strategy: CodegenStrategy::BlockingPool(self),
            mlir_op: None,
            doc: "Operate on a blocking worker pool or its completion handle",
        }
    }

    /// A word used to pass a callback still carries a function signature.
    pub fn accepts_declaration(self, declaration: &crate::module::FunctionDescriptor) -> bool {
        use crate::types::{TypeRef, TypeId};
        let int = TypeRef::Concrete(TypeId::INT);
        let unit = TypeRef::Concrete(TypeId::UNIT);
        let callback_result = if self.is_dispatch() { &unit } else { &int };
        let param = |index: usize| declaration.params.get(index).map(|p| &p.type_ref);
        let callback = |ty: Option<&TypeRef>| matches!(ty,
            Some(TypeRef::Function { is_async, params, return_type, contexts })
            if *is_async == (self == Self::GlobalDispatchAsync)
                && matches!(params.as_slice(), [arg] if arg == &int) && return_type.as_ref() == callback_result && contexts.is_empty());
        let returns = if self.is_dispatch() || matches!(self, Self::Destroy | Self::PollWorkers) { &unit } else { &int };
        !declaration.is_generic && declaration.contexts.is_empty()
            && &declaration.return_type == returns
            && declaration.params.len() == usize::from(self.parameter_count())
            && match self {
                Self::PollWorkers => true,
                Self::Create | Self::Await | Self::Destroy => param(0) == Some(&int),
                Self::Submit | Self::Dispatch => param(0) == Some(&int) && callback(param(1)) && param(2) == Some(&int),
                Self::GlobalSubmit | Self::GlobalDispatch | Self::GlobalDispatchAsync => callback(param(0)) && param(1) == Some(&int),
            }
    }
}

/// Intrinsic category for dispatch optimization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntrinsicCategory {
    /// Integer arithmetic: add_i64, sub_i64, etc.
    Arithmetic,
    /// Floating-point math: sqrt_f64, sin_f64, etc.
    Math,
    /// Atomic operations: atomic_load, atomic_cas, etc.
    Atomic,
    /// Memory operations: memcpy, memset, ptr_read, etc.
    Memory,
    /// System calls: syscall0-6
    Syscall,
    /// Thread-local storage: tls_get, tls_set
    Tls,
    /// Bit manipulation: clz, ctz, popcnt, bswap
    BitManip,
    /// Overflow-checked arithmetic: add_overflow, etc.
    Overflow,
    /// Wrapping arithmetic: wrapping_add, etc.
    Wrapping,
    /// Saturating arithmetic: saturating_add, etc.
    Saturating,
    /// Control flow: panic, unreachable, abort
    Control,
    /// CBGR memory safety: cbgr_validate, etc.
    Cbgr,
    /// Futex synchronization: futex_wait, futex_wake
    Futex,
    /// Spinlock primitives: spinlock_lock, etc.
    Spinlock,
    /// Platform detection: is_debug, target_os, etc.
    Platform,
    /// Execution tier: is_interpreted, get_tier
    Tier,
    /// Time operations: monotonic_nanos, realtime_secs
    Time,
    /// Async/executor operations
    Async,
    /// Context system operations
    Context,
    /// Type conversion: int_to_float, float_to_int
    Conversion,
    /// Comparison operations: eq_i64, eq_f64, etc.
    Comparison,
    /// Byte conversion: *_to_le_bytes, *_from_le_bytes
    ByteConversion,
    /// Character operations: char_is_*, char_to_*
    Char,
    /// 32-bit floating point operations
    Float32,
    /// SIMD vector operations: vec_add, vec_mul, vec_fma, etc.
    Simd,
    /// Tensor operations: ssm_scan, matrix_exp, fft, etc.
    Tensor,
    /// Automatic differentiation: grad, vjp, jvp, etc.
    Autodiff,
    /// GPU compute operations: launch, memory, streams, events, graphs.
    Gpu,
    /// Distributed computing: process groups, collective ops, RDMA.
    Distributed,
    /// Logging and diagnostics: log_info, log_warning, etc.
    Logging,
    /// Regular expressions and text processing.
    Regex,
    /// Embedded scripting engine: compile + run Verum scripts at runtime
    /// (`core.script`). Backed by the VBC interpreter via `script_runtime`.
    Scripting,
}

/// Hints for intrinsic optimization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntrinsicHint {
    /// No side effects - can be eliminated if unused.
    Pure,
    /// Can be evaluated at compile time with constant arguments.
    ConstEval,
    /// Should be inlined at call site.
    Inline,
    /// Rarely executed path - don't optimize for speed.
    Cold,
    /// Hot path - optimize aggressively.
    Hot,
    /// Has memory effects (read/write).
    MemoryEffect,
    /// Has I/O effects.
    IoEffect,
    /// Thread synchronization barrier.
    SyncBarrier,
    /// May trap/panic on invalid input.
    MayTrap,
    /// Requires unsafe context.
    Unsafe,
    /// Generic over type parameter.
    Generic,
    /// Returns multiple values (tuple).
    MultiReturn,
    /// The observed atomic word is signed. Its width comes from the operation.
    /// For compare-exchange this applies to the first element of the result.
    SignedAtomicResult,
    /// Allocates memory.
    Alloc,
    /// Has side effects (writes, I/O, etc.).
    SideEffect,
    /// Crosses the trust boundary — reaches OS resources (file
    /// descriptors, sockets, processes, environment, raw syscalls,
    /// FFI extern calls). Codegen consults this hint to insert a
    /// `__permission_check(scope, target) -> Result<(), PermissionDenied>`
    /// gate before the intrinsic body so deny-listed contexts
    /// (sandboxed scripts, capability-attenuated subroutines) get
    /// a typed refusal instead of silent execution.
    ///
    /// Coverage rule (enforced by
    /// `tests::test_syscall_intrinsics_require_permission`): every
    /// `IntrinsicCategory::Syscall` entry MUST carry this hint —
    /// raw syscalls are the unconditional trust boundary regardless
    /// of platform abstraction layer above them. Other I/O-shaped
    /// intrinsics (Time, Platform read-only, Logging) are excluded
    /// because they expose no caller-controlled resource targets.
    RequiresPermission,
}

/// Code generation strategy for an intrinsic.
#[derive(Debug, Clone)]
#[allow(missing_docs)]
pub enum CodegenStrategy {
    /// Operand declarations own the signedness and width of both inputs.
    BoundedInteger(crate::instruction::BoundedIntegerOp),
    /// RFC 7748 over the little-endian UInt32 words of the scalar and u-coordinate.
    X25519ScalarMult,
    /// Permission-checked Linux signal operation with a fixed (Int) -> Int ABI.
    LinuxSignal(crate::signal_watch::SignalWatchOp),
    /// A system operation with a destination followed by its source registers.
    SystemRegisters(crate::instruction::SysSubOpcode),
    /// Read both x86_64 timestamp outputs from one instruction.
    Rdtscp,
    /// Maps directly to a single VBC opcode.
    DirectOpcode(Opcode),

    /// Maps to a VBC opcode with additional mode byte.
    OpcodeWithMode(Opcode, u8),

    /// Maps to a VBC opcode with size specification.
    OpcodeWithSize(Opcode, u8),

    /// Inline sequence of VBC instructions.
    InlineSequence(InlineSequenceId),

    /// Inline sequence with a byte-width parameter (e.g., byte conversions: 1,2,4,8).
    InlineSequenceWithWidth(InlineSequenceId, u8),

    /// Compile-time constant.
    CompileTimeConstant,
    /// A target-independent, signed language Int.
    IntegerConstant(i64),
    /// Declaration-owned layout query, retaining its exact type operand.
    TypeLayout(crate::instruction::LayoutProperty),
    /// Complete declaration-owned identity, with collision refusal.
    TypeIdentity,
    /// Allocate a shallow handle before atomically retaining its explicit counter.
    RetainCopy,
    /// Reinterpret a numeric value under both declaration-owned scalar witnesses.
    ScalarBitcast,
    /// Typed decimal exponential. Precision follows the declared operand.
    Exp10,
    /// Typed remainder and signed low quotient bits, producing a tuple.
    RemQuo,
    /// Broadcast into a fixed array using its declared lane element and extent.
    FixedArraySplat,
    /// Allocate or materialize zeroed or uninitialized storage for the declared type.
    InitMemory { zeroed: bool },
    /// Inspect an exact declaration after generic substitution.
    TypeInspect(crate::instruction::TypeInspection),
    /// Type-witness query against explicit backend target capabilities.
    TargetHasAtomic,
    /// Text query against the configured backend CPU feature catalog.
    TargetHasFeature,

    /// Runtime operation reached through its declared callable and ABI.
    /// Preserve the selected FunctionId; neither host constant folding nor an
    /// invented inline instruction supplies an implementation of this contract.
    RuntimeCall,
    /// Ask about the actual environment of the supplied callable.
    CallableEnvironmentQuery,
    /// A declaration-owned blocking worker operation.
    BlockingPool(PoolOperation),

    /// Maps to ArithExtended opcode (0xBD) with a sub-opcode.
    /// Used for checked, overflowing, and polymorphic arithmetic operations.
    ArithExtendedOpcode(ArithSubOpcode),

    /// Maps to MathExtended opcode (0x29) with a sub-opcode.
    /// Used for transcendental and special math functions.
    ///
    /// Zero-cost dispatch: ~2ns interpreter, 0ns AOT (direct LLVM intrinsic).
    ///
    /// # Sub-opcode Ranges
    /// - 0x00-0x0F: Trigonometric F64 (sin, cos, tan, asin, acos, atan, atan2)
    /// - 0x10-0x17: Trigonometric F32
    /// - 0x18-0x1F: Hyperbolic F64 (sinh, cosh, tanh, asinh, acosh, atanh)
    /// - 0x20-0x27: Hyperbolic F32
    /// - 0x28-0x2F: Exponential/Log F64 (exp, exp2, expm1, log, log2, log10, log1p, pow)
    /// - 0x30-0x37: Exponential/Log F32
    /// - 0x38-0x3F: Root/Power F64 (sqrt, cbrt, hypot)
    /// - 0x40-0x47: Root/Power F32
    /// - 0x48-0x4F: Rounding F64 (floor, ceil, round, trunc)
    /// - 0x50-0x57: Rounding F32
    /// - 0x58-0x5F: Special F64 (abs, copysign, fma, fmod, remainder, fdim, minnum, maxnum)
    /// - 0x60-0x67: Special F32
    /// - 0x68-0x6F: Classification F64 (is_nan, is_inf, is_finite)
    /// - 0x70-0x77: Classification F32
    MathExtendedOpcode(MathSubOpcode),

    /// Type-aware wrapping arithmetic with explicit bit width.
    /// Format: (sub_op, width, signed)
    /// Used for wrapping operations that need type-specific truncation.
    WrappingOpcode(ArithSubOpcode, u8, bool),

    /// Type-aware saturating arithmetic with explicit bit width.
    /// Format: (sub_op, width, signed)
    /// Used for saturating operations that need type-specific bounds.
    SaturatingOpcode(ArithSubOpcode, u8, bool),

    /// Maps to TensorExtended opcode (0xFF) with a sub-opcode.
    /// Used for advanced tensor operations like matrix decompositions.
    TensorExtendedOpcode(TensorSubOpcode),

    /// Maps to TensorExtended opcode (0xFF) with a sub-opcode and mode byte.
    /// Used for operations with variants like random (uniform/normal/randint).
    TensorExtendedOpcodeWithMode(TensorSubOpcode, u8),

    /// Maps to GpuExtended opcode (0xF8) with a sub-opcode.
    /// Used for GPU operations: kernel launch, memory, streams, events, graphs.
    GpuExtendedOpcode(GpuSubOpcode),

    /// Maps to TensorExtExtended opcode (0xFC 0x00) with an ext sub-opcode.
    /// Used for extended tensor operations: RmsNorm, FlashAttention, Fft, Scatter.
    TensorExtExtendedOpcode(TensorExtSubOpcode),

    /// Maps to MlExtended opcode (0xFD) with a sub-opcode.
    /// Used for LLM-serving operations: samplers, repetition penalty, KV cache.
    ///
    /// The 0xFD carrier already had a dispatch handler, a decode arm and wire
    /// pins, and the codegen already emitted it for the gradient sub-ops — but
    /// only from the `verum_*` extern-name path, never from an intrinsic.  So
    /// `@vbc(SAMPLE_TOP_K, …)` had nothing to resolve to, and `lookup_intrinsic`
    /// answers a miss with a silent `LoadNil`.  This variant is what lets the
    /// registry name a 0xFD sub-op, putting `sample_top_k` on the same surface
    /// its sibling `sample_top_p` already uses.
    ///
    /// No new `Instruction` variant is involved: 0xFD travels as
    /// `Instruction::Raw` carrying the standard envelope
    /// `[sub_op][varint operand_len][operands]` (T0419), which the existing
    /// decoder round-trips.
    MlExtendedOpcode(MlSubOpcode),

    /// Maps to the generic Extended opcode (0x1F) with a sub-opcode.
    /// Used for first-class control-flow extensions whose handler lives
    /// in the dispatcher's general-purpose extension table — e.g.,
    /// process termination (sub-op 0x10). Wire format:
    /// `[0x1F][sub_op:u8][operands…]`. The codegen lowers this by
    /// emitting an `Instruction::Extended { sub_op, operands }` whose
    /// `operands` carry exactly the encoded argument registers.
    ExtendedSubOp(crate::instruction::ExtendedSubOpcode),
}

/// Public error identity of a raw `@intrinsic("catch_unwind", f)` call.
/// Declared intrinsic functions carry their own Result error TypeRef instead.
pub use verum_common::well_known_types::CATCH_UNWIND_ERROR_TYPE;

/// Public records that a lexical recovery can request from an issued panic.
pub fn is_public_panic_record(qualified: &str) -> bool {
    matches!(qualified, CATCH_UNWIND_ERROR_TYPE | "core.base.panic.PanicInfo")
}

/// Identifier for pre-defined inline instruction sequences.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InlineSequenceId {
    /// memcpy: optimized copy loop
    Memcpy,
    /// memmove: direction-aware copy
    Memmove,
    /// memset: optimized set loop
    Memset,
    /// secure_zero: volatile memset(0) that survives optimisation —
    /// the cryptographic-zeroise primitive used to wipe key material
    /// before storage leaves scope. See
    /// `tls-quic-security-audit spec` §2 Action #2.
    SecureZero,
    /// memcmp: compare with early exit
    Memcmp,
    /// Volatile pointer read (T0188) — crate::instruction::MemSubOpcode::PtrReadVolatile.
    PtrReadVolatile,
    /// Plain raw-pointer read — the NON-volatile twin (T0108): a
    /// dedicated sub-op carries the raw-address semantic in the
    /// INSTRUCTION, where generic Deref cannot (an int-tagged cell
    /// address is indistinguishable from an int VALUE at runtime).
    PtrReadRaw,
    /// Volatile pointer write (T0188) — crate::instruction::MemSubOpcode::PtrWriteVolatile.
    PtrWriteVolatile,
    /// Copy scalar elements through volatile accesses in overlap-safe order.
    VolatileCopy,
    /// Repeat a scalar value in volatile native storage.
    VolatileSet,
    /// Plain raw-pointer write — non-volatile twin of the above.
    PtrWriteRaw,
    /// Generic RMW. The mutable reference declaration supplies the cell format.
    DeclaredAtomicRmw(crate::instruction::AtomicRmwOp),
    /// fetch_add: CAS loop for atomic add
    AtomicFetchAdd,
    /// fetch_sub: CAS loop for atomic sub
    AtomicFetchSub,
    /// fetch_and: CAS loop for atomic and
    AtomicFetchAnd,
    /// fetch_or: CAS loop for atomic or
    AtomicFetchOr,
    /// fetch_xor: CAS loop for atomic xor
    AtomicFetchXor,
    /// spinlock_lock: CAS + spin_hint loop
    SpinlockLock,
    /// futex_wait: syscall wrapper
    FutexWait,
    /// futex_wake: syscall wrapper
    FutexWake,
    /// checked_add: add + overflow check
    CheckedAdd,
    /// checked_sub: sub + overflow check
    CheckedSub,
    /// checked_mul: mul + overflow check
    CheckedMul,
    /// checked_div: div + zero/overflow check
    CheckedDiv,
    /// overflowing_add: add with overflow flag
    OverflowingAdd,
    /// overflowing_sub: sub with overflow flag
    OverflowingSub,
    /// overflowing_mul: mul with overflow flag
    OverflowingMul,
    /// clz: count leading zeros
    Clz,
    /// ctz: count trailing zeros
    Ctz,
    /// popcnt: population count
    Popcnt,
    /// clz_u32: count leading zeros at 32-bit width — `clz64(x) - 32`.
    /// The 32-bit value is zero-extended in the i64 register, so the top
    /// 32 leading zeros are an artefact of the carrier width; subtracting
    /// 32 recovers the true 32-bit leading-zero count (and `clz64(0)=64`
    /// → `32`, the correct width-32 result for zero).
    ClzU32,
    /// ctz_u32: count trailing zeros at 32-bit width — `ctz64(x | (1<<32))`.
    /// Setting the guard bit at position 32 caps the count at 32 for the
    /// all-zero low word (`ctz64(0)=64` would be wrong) while leaving any
    /// genuine low-32 trailing-zero run (≤31) unchanged.
    CtzU32,
    /// ilog2: integer log base 2 (63 - clz)
    Ilog2,
    /// bswap: byte swap
    Bswap,
    /// byte_swap_bits: reverse the bit order WITHIN each byte, leaving byte
    /// positions unchanged.  Identity: `byte_swap_bits = bswap ∘ bitreverse`
    /// (a full bit-reverse is a byte-order reverse composed with a
    /// per-byte bit-reverse; `bswap` is its own inverse, so applying it to
    /// `bitreverse(x)` cancels the byte-order flip and leaves the per-byte
    /// bit-reverse).
    ByteSwapBits,
    /// null_ptr: load the null pointer (integer 0).  The previous
    /// `DirectOpcode(LoadI)` strategy had no immediate to load, so it fell
    /// through to `LoadNil`.
    NullPtr,
    /// ptr_is_null observes the address via MemSubOpcode::PtrIsNull.
    PtrIsNull,
    /// ptr_is_aligned_to: `(ptr & (align - 1)) == 0`.  Width-free — the
    /// generic callers supply T.alignment through the layout witness.
    PtrIsAlignedTo,
    /// rotate_left: bit rotation
    RotateLeft,
    /// rotate_right: bit rotation
    RotateRight,
    /// fshl: funnel shift left — 3-operand bit-concatenation shift.
    /// Conceptually `((hi:lo) << n)[127..64]`.  When `hi == lo` reduces
    /// to `rotate_left`.  Load-bearing primitive for crypto/hashing
    /// routines (SHA-512, BLAKE3).  Emitted via the dedicated
    /// `FunnelShiftLeft` ArithSubOpcode (0x57).
    Fshl,
    /// fshr: funnel shift right — symmetric counterpart.
    /// `((hi:lo) >> n)[63..0]`.  When `hi == lo` reduces to
    /// `rotate_right`.  Emitted via `FunnelShiftRight` (0x58).
    Fshr,
    /// sin_f64: polynomial approximation
    SinF64,
    /// cos_f64: polynomial approximation
    CosF64,
    /// tan_f64: sin/cos ratio
    TanF64,
    /// asin_f64: arc sine
    AsinF64,
    /// acos_f64: arc cosine
    AcosF64,
    /// atan_f64: arc tangent
    AtanF64,
    /// atan2_f64: two-argument arc tangent
    Atan2F64,
    /// exp_f64: natural exponential
    ExpF64,
    /// log_f64: natural logarithm
    LogF64,
    /// log10_f64: base-10 logarithm
    Log10F64,
    /// monotonic_nanos: platform time
    MonotonicNanos,
    /// realtime_secs: wall clock time (seconds)
    RealtimeSecs,
    /// realtime_nanos: wall clock time (nanoseconds)
    RealtimeNanos,
    /// Consume a value without executing its destructor.
    Forget,
    /// drop_in_place: run destructor via pointer
    DropInPlace,
    /// make_slice: construct fat pointer from ptr + len
    MakeSlice {
        /// Whether the resulting slice permits writes to its elements.
        mutable: bool
    },
    /// slice_len: extract length from fat pointer
    SliceLen,
    /// slice_as_ptr: extract pointer from fat pointer
    SliceAsPtr,
    /// slice_get: bounds-checked element access
    SliceGet,
    /// slice_get_unchecked: unchecked element access
    SliceGetUnchecked,
    /// slice_subslice: create subslice view
    SliceSubslice,
    /// slice_split_at: split slice into two parts
    SliceSplitAt,
    /// Copy the value of a borrowed Text using its declared storage contract.
    TextCopy,
    /// Transfer an owned CBGR byte buffer into a Text descriptor.
    TextAdoptOwned,
    /// Release Text contents through its actual storage receipt.
    TextReleaseStorage,
    /// Volatile-zero the initialized bytes when the Text owns them.
    TextTryZeroOwned,
    /// Copy a borrowed Text into pre-reserved exclusive storage.
    TextAppendReserved,
    /// Slice a borrowed Text by checked UTF-8 byte bounds [start, end) (T6602).
    TextSliceChecked,
    /// Check whether a borrowed Text starts with a borrowed prefix (T6602).
    TextHasPrefix,
    /// Check whether a borrowed Text ends with a borrowed suffix (T6602).
    TextHasSuffix,
    /// Trim whitespace from a borrowed Text (mode: 0=both, 1=start, 2=end) (T6602).
    TextTrimChecked,
    /// Split a borrowed Text by a borrowed delimiter into an owned `List<Text>` (T6610).
    TextSplitChecked,
    /// Compute canonical FxHash (seed 0) over a borrowed Text's bytes without intermediate slice (T6610).
    TextFxHash,
    /// Byte-exact equality between two borrowed Text values without intermediate byte slices (T6610).
    TextEqChecked,
    /// Lexicographic unsigned byte comparison between two borrowed Text values (-1/0/1) (T6610).
    TextCmpChecked,
    /// Search a checked byte subrange for a needle byte (T6609).
    BytesFindByte,
    /// Lexicographically compare two checked unsigned byte subranges (T6609).
    BytesCmp,
    /// utf8_decode_char: decode UTF-8 character
    Utf8DecodeChar,
    /// text_parse_int: parse integer from text
    TextParseInt,
    /// text_parse_float: parse float from text
    TextParseFloat,
    /// int_to_text: convert integer to text
    IntToText,
    /// float_to_text: convert float to text
    FloatToText,
    /// text_byte_len: get byte length of Text
    TextByteLen,
    /// Read the byte capacity from the selected Text storage.
    TextCapacity,
    /// text_as_bytes: borrow Text as byte slice (FatRef), handling all
    /// three Text representations — small-string (inline NaN-boxed),
    /// builder-layout `{ptr, len, cap}` heap object, and heap-string
    /// `[ObjectHeader][len:u64][bytes...]`. Routes through the runtime
    /// AsBytes handler (text_extended.rs:196) which is the single
    /// source of truth for the byte-view materialisation across all
    /// Text representations.
    TextAsBytes,
    /// cbrt_f64: cube root
    CbrtF64,
    /// expm1_f64: e^x - 1
    Expm1F64,
    /// exp2_f64: 2^x
    Exp2F64,
    /// log1p_f64: ln(1 + x)
    Log1pF64,
    /// log2_f64: base-2 logarithm
    Log2F64,
    /// powi_f64: power with integer exponent
    PowiF64,
    /// trunc_f64: truncate towards zero
    TruncF64,
    /// minnum_f64: NaN-propagating minimum
    MinnumF64,
    /// maxnum_f64: NaN-propagating maximum
    MaxnumF64,
    /// fma_f64: fused multiply-add
    FmaF64,
    /// copysign_f64: copy sign
    CopysignF64,
    /// hypot_f64: hypotenuse
    HypotF64,
    /// sinh_f64: hyperbolic sine
    SinhF64,
    /// cosh_f64: hyperbolic cosine
    CoshF64,
    /// tanh_f64: hyperbolic tangent
    TanhF64,
    /// asinh_f64: inverse hyperbolic sine
    AsinhF64,
    /// acosh_f64: inverse hyperbolic cosine
    AcoshF64,
    /// atanh_f64: inverse hyperbolic tangent
    AtanhF64,
    /// bitreverse: reverse bits
    Bitreverse,
    /// int_to_float: integer to float conversion
    IntToFloat,
    /// float_to_int: float to integer conversion
    FloatToInt,
    /// to_le_bytes: convert to little-endian bytes
    ToLeBytes,
    /// from_le_bytes: convert from little-endian bytes
    FromLeBytes,
    /// to_be_bytes: convert to big-endian bytes
    ToBeBytes,
    /// from_be_bytes: convert from big-endian bytes
    FromBeBytes,
    /// char_is_alphabetic: Unicode alphabetic check
    CharIsAlphabetic,
    /// char_is_numeric: Unicode numeric check
    CharIsNumeric,
    /// char_is_whitespace: Unicode whitespace check
    CharIsWhitespace,
    /// char_is_control: Unicode control character check
    CharIsControl,
    /// char_is_uppercase: Unicode uppercase check
    CharIsUppercase,
    /// char_is_lowercase: Unicode lowercase check
    CharIsLowercase,
    /// char_to_uppercase: Unicode uppercase conversion
    CharToUppercase,
    /// char_to_lowercase: Unicode lowercase conversion
    CharToLowercase,
    /// char_encode_utf8: encode character as UTF-8
    CharEncodeUtf8,
    /// char_escape_debug: escape character for debug output
    CharEscapeDebug,
    /// sqrt_f32: 32-bit square root
    SqrtF32,
    /// floor_f32: 32-bit floor
    FloorF32,
    /// ceil_f32: 32-bit ceiling
    CeilF32,
    /// round_f32: 32-bit round
    RoundF32,
    /// trunc_f32: 32-bit truncate
    TruncF32,
    /// abs_f32: 32-bit absolute value
    AbsF32,
    /// sin_f32: 32-bit sine
    SinF32,
    /// cos_f32: 32-bit cosine
    CosF32,
    /// tan_f32: 32-bit tangent
    TanF32,
    /// asin_f32: 32-bit arc sine
    AsinF32,
    /// acos_f32: 32-bit arc cosine
    AcosF32,
    /// atan_f32: 32-bit arc tangent
    AtanF32,
    /// atan2_f32: 32-bit two-argument arc tangent
    Atan2F32,
    /// sinh_f32: 32-bit hyperbolic sine
    SinhF32,
    /// cosh_f32: 32-bit hyperbolic cosine
    CoshF32,
    /// tanh_f32: 32-bit hyperbolic tangent
    TanhF32,
    /// asinh_f32: 32-bit inverse hyperbolic sine
    AsinhF32,
    /// acosh_f32: 32-bit inverse hyperbolic cosine
    AcoshF32,
    /// atanh_f32: 32-bit inverse hyperbolic tangent
    AtanhF32,
    /// exp_f32: 32-bit natural exponential
    ExpF32,
    /// exp2_f32: 32-bit base-2 exponential
    Exp2F32,
    /// expm1_f32: 32-bit e^x - 1
    Expm1F32,
    /// log_f32: 32-bit natural logarithm
    LogF32,
    /// log2_f32: 32-bit base-2 logarithm
    Log2F32,
    /// log10_f32: 32-bit base-10 logarithm
    Log10F32,
    /// log1p_f32: 32-bit ln(1 + x)
    Log1pF32,
    /// cbrt_f32: 32-bit cube root
    CbrtF32,
    /// hypot_f32: 32-bit hypotenuse
    HypotF32,
    /// fma_f32: 32-bit fused multiply-add
    FmaF32,
    /// copysign_f32: 32-bit copy sign
    CopysignF32,
    /// powi_f32: 32-bit power with integer exponent
    PowiF32,
    /// minnum_f32: 32-bit NaN-propagating minimum
    MinnumF32,
    /// maxnum_f32: 32-bit NaN-propagating maximum
    MaxnumF32,
    /// saturating_add: add with saturation
    SaturatingAdd,
    /// saturating_sub: subtract with saturation
    SaturatingSub,
    /// sext: sign-extend integer
    Sext,
    /// zext: zero-extend integer
    Zext,
    /// fpext: extend float precision
    Fpext,
    /// fptrunc: truncate float precision
    Fptrunc,
    /// int_trunc: truncate integer width
    IntTrunc,
    /// bitcast: reinterpret bits without conversion
    Bitcast,
    /// f32_to_bits: reinterpret f32 as u32
    F32ToBits,
    /// f32_from_bits: reinterpret u32 as f32
    F32FromBits,
    /// f64_to_bits: reinterpret f64 as u64
    F64ToBits,
    /// f64_from_bits: reinterpret u64 as f64
    F64FromBits,
    /// is_nan: check if float is NaN
    IsNan,
    /// is_inf: check if float is infinite
    IsInf,
    /// is_finite: check if float is finite
    IsFinite,
    /// pow_f64: power function
    PowF64,
    /// abs_f64: absolute value
    AbsF64,
    /// floor_f64: floor function
    FloorF64,
    /// ceil_f64: ceiling function
    CeilF64,
    /// round_f64: round to nearest
    RoundF64,
    /// sqrt_f64: square root
    SqrtF64,
    /// random_u64: cryptographically secure random u64
    RandomU64,
    /// random_float: random float in [0, 1)
    RandomFloat,
    /// char_general_category: Unicode general category
    CharGeneralCategory,
    /// global_allocator: get global allocator instance
    GlobalAllocator,
    /// atomic_exchange: atomic exchange operation
    AtomicExchange,
    /// load_unit: load unit value ()
    LoadUnit,
    /// volatile_load: volatile memory read (prevents optimization)
    VolatileLoad,
    /// volatile_store: volatile memory write (prevents optimization)
    VolatileStore,
    /// volatile_load_acquire: volatile read with acquire semantics
    VolatileLoadAcquire,
    /// volatile_store_release: volatile write with release semantics
    VolatileStoreRelease,
    /// compiler_fence: compiler memory barrier
    CompilerFence,
    /// hardware_fence: CPU memory barrier
    HardwareFence,

    // =========================================================================
    // SIMD Vector Operations
    // =========================================================================
    /// simd_splat: broadcast scalar to all lanes
    SimdSplat,
    /// simd_extract: extract scalar from lane
    SimdExtract,
    /// simd_insert: insert scalar into lane
    SimdInsert,
    /// simd_add: element-wise addition
    SimdAdd,
    /// simd_sub: element-wise subtraction
    SimdSub,
    /// simd_mul: element-wise multiplication
    SimdMul,
    /// simd_div: element-wise division
    SimdDiv,
    /// simd_neg: element-wise negation
    SimdNeg,
    /// simd_abs: element-wise absolute value
    SimdAbs,
    /// simd_sqrt: element-wise square root
    SimdSqrt,
    /// simd_fma: fused multiply-add (a * b + c)
    SimdFma,
    /// simd_min: element-wise minimum
    SimdMin,
    /// simd_max: element-wise maximum
    SimdMax,
    /// simd_reduce_add: horizontal sum reduction
    SimdReduceAdd,
    /// simd_reduce_mul: horizontal product reduction
    SimdReduceMul,
    /// simd_reduce_min: horizontal minimum reduction
    SimdReduceMin,
    /// simd_reduce_max: horizontal maximum reduction
    SimdReduceMax,
    /// simd_reduce_and: horizontal bitwise-AND reduction
    SimdReduceAnd,
    /// simd_reduce_or: horizontal bitwise-OR reduction
    SimdReduceOr,
    /// simd_reduce_xor: horizontal bitwise-XOR reduction
    SimdReduceXor,
    /// simd_cmp_eq: element-wise equality comparison -> mask
    SimdCmpEq,
    /// simd_cmp_ne: element-wise not-equal comparison -> mask
    SimdCmpNe,
    /// simd_cmp_lt: element-wise less-than comparison -> mask
    SimdCmpLt,
    /// simd_cmp_le: element-wise less-or-equal comparison -> mask
    SimdCmpLe,
    /// simd_cmp_gt: element-wise greater-than comparison -> mask
    SimdCmpGt,
    /// simd_cmp_ge: element-wise greater-or-equal comparison -> mask
    SimdCmpGe,
    /// simd_select: conditional select using mask
    SimdSelect,
    /// simd_load_aligned: load from aligned memory
    SimdLoadAligned,
    /// simd_load_unaligned: load from unaligned memory
    SimdLoadUnaligned,
    /// simd_store_aligned: store to aligned memory
    SimdStoreAligned,
    /// simd_store_unaligned: store to unaligned memory
    SimdStoreUnaligned,
    /// simd_masked_load: load with mask (inactive lanes become zero)
    SimdMaskedLoad,
    /// simd_masked_store: store with mask (inactive lanes skipped)
    SimdMaskedStore,
    /// simd_shuffle: permute elements using constant indices
    SimdShuffle,
    /// simd_gather: indexed load from memory
    SimdGather,
    /// simd_scatter: indexed store to memory
    SimdScatter,
    /// simd_mask_all: create all-true mask
    SimdMaskAll,
    /// simd_mask_none: create all-false mask
    SimdMaskNone,
    /// simd_mask_count: count active mask lanes
    SimdMaskCount,
    /// simd_mask_any: check if any mask lane is active
    SimdMaskAny,
    /// simd_bitwise_and: element-wise bitwise AND
    SimdBitwiseAnd,
    /// simd_bitwise_or: element-wise bitwise OR
    SimdBitwiseOr,
    /// simd_bitwise_xor: element-wise bitwise XOR
    SimdBitwiseXor,
    /// simd_bitwise_not: element-wise bitwise NOT
    SimdBitwiseNot,
    /// simd_shift_left: element-wise left shift
    SimdShiftLeft,
    /// simd_shift_right: element-wise right shift (arithmetic for signed)
    SimdShiftRight,
    /// simd_cast: element-wise type conversion
    SimdCast,

    // =========================================================================
    // Tensor Operations (for SSM, FFT, Linear Algebra)
    // =========================================================================
    /// ssm_scan: parallel associative scan for SSM
    SsmScan,
    /// matrix_exp: matrix exponential (Padé approximation)
    MatrixExp,
    /// matrix_inverse: matrix inverse
    MatrixInverse,
    /// complex_pow: complex number power
    ComplexPow,
    /// complex_mul: complex number multiplication
    ComplexMul,
    /// rfft: real FFT
    Rfft,
    /// irfft: inverse real FFT
    Irfft,
    /// uniform: uniform random tensor
    Uniform,
    /// is_training: check if in training mode
    IsTraining,
    /// bincount: histogram binning
    Bincount,
    /// gather_nd: n-dimensional gather
    GatherNd,
    /// arange_usize: integer range tensor
    ArangeUsize,
    /// repeat: repeat tensor along dimension
    TensorRepeat,
    /// tensor_tanh: element-wise hyperbolic tangent on tensor
    TensorTanh,
    /// tensor_from_array: create tensor from array
    TensorFromArray,
    /// random_float_01: random float in [0, 1)
    RandomFloat01,

    // =========================================================================
    // Additional Tensor Operations (for core/math)
    // =========================================================================
    /// tensor_unsqueeze: add singleton dimension
    TensorUnsqueeze,
    /// tensor_masked_select: select elements where mask is true
    TensorMaskedSelect,
    /// tensor_leaky_relu: leaky ReLU activation
    TensorLeakyRelu,
    /// tensor_diag: extract diagonal or create diagonal matrix
    TensorDiag,
    /// tensor_triu: upper triangular part
    TensorTriu,
    /// tensor_tril: lower triangular part
    TensorTril,
    /// tensor_nonzero: indices of nonzero elements
    TensorNonzero,
    /// tensor_one_hot: create one-hot encoding
    TensorOneHot,
    /// tensor_split: split tensor into chunks
    TensorSplit,
    /// tensor_split_at: split tensor at indices
    TensorSplitAt,
    /// tensor_get_scalar: get scalar value at indices
    TensorGetScalar,
    /// tensor_set_scalar: set scalar value at indices
    TensorSetScalar,
    /// tensor_contiguous: make tensor contiguous in memory
    TensorContiguous,
    /// tensor_contiguous_view: get contiguous view of tensor
    TensorContiguousView,
    /// tensor_to_device: move tensor to device
    TensorToDevice,
    /// mem_new_id: allocate new memory ID
    MemNewId,
    /// mem_alloc_tensor: allocate tensor memory storage
    MemAllocTensor,

    // =========================================================================
    // Automatic Differentiation Operations
    // =========================================================================
    /// grad_begin: enter gradient computation scope (reverse mode)
    GradBegin,
    /// grad_end: exit gradient computation scope, return pullback
    GradEnd,
    /// grad_zero_tangent: create zero tangent for a type
    GradZeroTangent,
    /// grad_stop: stop gradient propagation (detach)
    GradStop,
    /// grad_custom: register custom VJP rule
    GradCustom,
    /// grad_checkpoint: checkpoint for recomputation
    GradCheckpoint,
    /// grad_accumulate: accumulate gradients
    GradAccumulate,
    /// grad_recompute: recompute from checkpoint
    GradRecompute,
    /// grad_zero: zero out gradient tensor
    GradZero,

    // =========================================================================
    // CBGR Operations
    // =========================================================================
    /// cbgr_new_generation: create a new CBGR generation
    CbgrNewGeneration,
    /// cbgr_invalidate: invalidate a CBGR generation
    CbgrInvalidate,
    /// cbgr_get_generation: get generation of a reference
    CbgrGetGeneration,
    /// cbgr_advance_generation: advance generation of a reference
    CbgrAdvanceGeneration,
    /// cbgr_get_epoch_caps: get epoch capabilities of a reference
    CbgrGetEpochCaps,
    /// cbgr_bypass_begin: begin CBGR bypass region (unsafe)
    CbgrBypassBegin,
    /// cbgr_bypass_end: end CBGR bypass region (unsafe)
    CbgrBypassEnd,
    /// cbgr_get_stats: get CBGR statistics
    CbgrGetStats,
    /// cbgr_alloc: allocate memory with CBGR tracking
    CbgrAlloc,
    /// cbgr_alloc_zeroed: allocate zeroed memory with CBGR tracking
    CbgrAllocZeroed,
    /// cbgr_dealloc: deallocate CBGR-tracked memory
    CbgrDealloc,
    /// cbgr_realloc: reallocate CBGR-tracked memory
    CbgrRealloc,
    /// cbgr_allocate (public bridge): header-model allocation → user ptr
    CbgrAllocateUser,
    /// cbgr_deallocate (public bridge): free a user-ptr allocation
    CbgrDeallocUser,
    /// cbgr_realloc_user (public bridge): header-model realloc → user ptr
    CbgrReallocUser,
    /// cbgr_validate: non-trapping reference validation → Bool
    CbgrValidateBool,
    /// cbgr_current_epoch: read the live CBGR epoch → UInt64
    CbgrCurrentEpoch,
    /// cbgr_advance_epoch: bump the live CBGR epoch (no operands, no result)
    CbgrAdvanceEpoch,
    // -- T0846 five-surface completion: the public cbgr.vr bridge names
    // below all emit `Instruction::CbgrExtended` DIRECTLY (dst-first when
    // the .vr signature returns a value, then args) — no name-dispatched
    // library-call hop.  The CAPS-named legacy ids above (CbgrNewGeneration
    // / CbgrInvalidate / …) keep their register-model semantics; these are
    // the USER-POINTER model of core/intrinsics/runtime/cbgr.vr.
    /// cbgr_validate_ref(user_ptr, gen|epoch<<32) → 1/0 — CbgrSubOpcode::ValidateRef
    CbgrValidateRefUser,
    /// cbgr_invalidate(user_ptr) — CbgrSubOpcode::Invalidate (ptr-model arm)
    CbgrInvalidateUser,
    /// cbgr_epoch_begin() → new epoch — CbgrSubOpcode::EpochBegin
    CbgrEpochBegin,
    /// cbgr_new_generation() → new generation id — CbgrSubOpcode::NewGeneration
    CbgrNewGenerationValue,
    /// cbgr_revoke(user_ptr) — CbgrSubOpcode::Revoke (invalidate + free)
    CbgrRevokeUser,
    /// cbgr_register_root(user_ptr) — CbgrSubOpcode::RegisterRoot
    CbgrRegisterRootUser,
    /// cbgr_check(thin_ref_ptr) → 1/0 — CbgrSubOpcode::IsValid
    CbgrCheckThin,
    /// cbgr_check_fat(fat_ref_ptr) → 1/0 — CbgrSubOpcode::CheckFat
    CbgrCheckFat,
    /// cbgr_check_write(thin_ref_ptr) → 1/0 — CbgrSubOpcode::CheckWrite
    CbgrCheckWrite,
    /// cbgr_ref_count(user_ptr) → rc@24 — CbgrSubOpcode::RefCount
    CbgrRefCount,
    /// cbgr_ref_release(user_ptr) → new count — CbgrSubOpcode::RefRelease
    CbgrRefRelease,
    /// memcmp_bytes: compare memory regions byte-by-byte
    MemcmpBytes,
    /// get_header_from_ptr: get CBGR allocation header from pointer
    GetHeaderFromPtr,

    // =========================================================================
    // Logging and I/O Operations
    // =========================================================================
    /// log_info: print info-level message to stdout
    LogInfo,
    /// log_warning: print warning-level message to stderr
    LogWarning,
    /// log_error: print error-level message to stderr
    LogError,
    /// log_debug: print debug-level message to stdout
    LogDebug,

    // =========================================================================
    // Regex Operations
    // =========================================================================
    /// regex_find_all: find all matches of pattern in text
    RegexFindAll,
    /// regex_replace_all: replace all matches of pattern in text
    RegexReplaceAll,
    /// regex_is_match: check if pattern matches text
    RegexIsMatch,
    /// regex_split: split text by pattern
    RegexSplit,
    /// regex_find: first match only
    RegexFind,
    /// regex_replace: first replace only
    RegexReplace,
    /// regex_captures: ordered capture groups of first match
    RegexCaptures,

    // =========================================================================
    // Permission Gating (#12 / P3.2)
    // =========================================================================
    /// permission_check_wire: route a (scope_tag, target_id) pair
    /// through the runtime PermissionRouter. Returns 0 for Allow
    /// and 1 for Deny. The wire-level form lets stdlib code
    /// (`core/security/permission.vr`) bridge typed Verum scopes
    /// to the Rust-side router without a per-scope intrinsic
    /// explosion.
    PermissionCheckWire,

    /// permission_stats_read: read a single
    /// PermissionRouterStats field by selector index (#101).
    PermissionStatsRead,

    /// permission_stats_clear: zero all PermissionRouter
    /// stats counters; cache itself is preserved (#101).
    PermissionStatsClear,

    // =========================================================================
    // Type Introspection Operations
    // =========================================================================
    /// pow_f32: 32-bit power function
    PowF32,
    /// char_is_alphanumeric: Unicode alphanumeric check
    CharIsAlphanumeric,
    /// rdtsc: read CPU timestamp counter
    Rdtsc,
    /// catch_unwind: catch panics and convert to Result
    CatchUnwind,
    /// Raise a recoverable panic carrying all four source operands.
    PanicAt,
    /// ptr_to_ref: convert raw pointer to reference
    PtrToRef,
    /// exclusive_mut_ref: promote an interior-mutability reference (e.g. MutexGuard)
    /// to an exclusive mutable reference carrying READ|WRITE|EXCLUSIVE capabilities.
    ExclusiveMutRef,

    // =========================================================================
    // Time Operations (Duration, Instant, system time, sleep)
    // =========================================================================
    /// duration_from_nanos: create Duration from nanoseconds (identity)
    DurationFromNanos,
    /// duration_from_micros: create Duration from microseconds
    DurationFromMicros,
    /// duration_from_millis: create Duration from milliseconds
    DurationFromMillis,
    /// duration_from_secs: create Duration from seconds
    DurationFromSecs,
    /// duration_as_nanos: get Duration as nanoseconds (identity)
    DurationAsNanos,
    /// duration_as_micros: get Duration as microseconds
    DurationAsMicros,
    /// duration_as_millis: get Duration as milliseconds
    DurationAsMillis,
    /// duration_as_secs: get Duration as seconds
    DurationAsSecs,
    /// duration_is_zero: check if Duration is zero
    DurationIsZero,
    /// duration_add: add two Durations
    DurationAdd,
    /// duration_saturating_add: add Durations with ceiling at MAX
    DurationSaturatingAdd,
    /// duration_saturating_sub: subtract Durations with floor at zero
    DurationSaturatingSub,
    /// duration_subsec_nanos: get sub-second nanosecond component
    DurationSubsecNanos,
    /// instant_now: get current monotonic instant
    InstantNow,
    /// instant_elapsed: get elapsed time since instant
    InstantElapsed,
    /// instant_duration_since: get duration between two instants
    InstantDurationSince,
    /// time_monotonic_micros: monotonic time in microseconds
    TimeMonotonicMicros,
    /// time_monotonic_millis: monotonic time in milliseconds
    TimeMonotonicMillis,
    /// time_unix_timestamp: Unix timestamp in seconds
    TimeUnixTimestamp,
    /// time_sleep_ms: sleep for milliseconds
    TimeSleepMs,
    /// time_sleep_us: sleep for microseconds
    TimeSleepUs,
    /// time_sleep_duration: sleep for a Duration
    TimeSleepDuration,
    // =========================================================================
    // System Call Intrinsics (darwin/libsystem safe wrappers)
    // =========================================================================
    /// sys_getpid: get process ID
    SysGetpid,
    /// sys_gettid: get thread ID
    SysGettid,
    /// ENV-IMPL-TRIO-1 (#55): environment-variable kernel-boundary trio.
    /// `@intrinsic("get_env_impl")` & co. had NO registry entries — the
    /// codegen lowered every call to LoadNil (the C3 silent-nil class):
    /// set_var was a no-op, var() always Err, base/env 94/97 red.
    /// System sub-ops 0x88/0x89/0x8A; each tier answers itself
    /// (interp → std::env, AOT → libSystem setenv/getenv/unsetenv).
    EnvGetSeq,
    /// `set_env_impl` — set an environment variable (System sub-op 0x89).
    EnvSetSeq,
    /// `unset_env_impl` — remove an environment variable (System sub-op 0x8A).
    EnvUnsetSeq,
    /// get_tier: execution-tier query — MUST stay a per-tier runtime
    /// answer (TIER-DETECT-AOT-1), never a compile-time constant.
    ExecutionTier,
    /// is_interpreted: interpreter-tier predicate (same per-tier rule).
    IsInterpretedSeq,
    /// Owned source locations for the calling stack.
    BacktraceFrames,
    /// sys_mmap: memory map (safe wrapper)
    SysMmap,
    /// sys_munmap: memory unmap (safe wrapper)
    SysMunmap,
    /// sys_madvise: memory advise (safe wrapper)
    SysMadvise,
    /// sys_getentropy: get cryptographic random bytes (safe wrapper)
    SysGetentropy,
    /// mach_vm_allocate: Mach VM allocate (safe wrapper)
    MachVmAllocate,
    /// mach_vm_deallocate: Mach VM deallocate (safe wrapper)
    MachVmDeallocate,
    /// mach_vm_protect: Mach VM protect (safe wrapper)
    MachVmProtect,
    /// mach_sem_create: Mach semaphore create (safe wrapper)
    MachSemCreate,
    /// mach_sem_destroy: Mach semaphore destroy (safe wrapper)
    MachSemDestroy,
    /// mach_sem_signal: Mach semaphore signal (safe wrapper)
    MachSemSignal,
    /// mach_sem_wait: Mach semaphore wait (safe wrapper)
    MachSemWait,
    /// mach_error_string: Mach error string lookup
    MachErrorString,
    /// mach_sleep_until: Mach sleep until deadline (safe wrapper)
    MachSleepUntil,

    // =========================================================================
    // Heap Memory Allocation Intrinsics
    // =========================================================================
    /// Initialize or transfer a language value in storage belonging to Heap.
    HeapSlotInit,
    /// Move the stored value out of its Heap allocation, leaving the slot vacant.
    HeapSlotTake,
    /// Run the destructor selected by the original allocating declaration.
    HeapSlotDrop,
    /// Release a verified empty callback environment and vacate its owning slot.
    HeapSlotTryReleaseCallable,
    /// Reborrow the allocated payload with the requested access.
    HeapSlotBorrow {
        /// Whether the borrow grants mutable access to the payload.
        mutable: bool
    },
    /// Initialize Shared counters and issue an owned payload type.
    SharedSlotInit,
    /// Transfer the uniquely claimed Shared value to the caller.
    SharedSlotTake,
    /// Destroy a Shared payload using the concrete type issued at initialization.
    SharedSlotDrop,
    /// Query the physical element width of an existing List carrier.
    ListStorageStride,
    /// Allocate an empty List with the source owner's physical element encoding.
    ListStorageEmptyLike,
    /// Read an initialized element using its owner's physical encoding.
    ListStorageRead,
    /// Write an element using its owner's physical encoding.
    ListStorageWrite,
    /// Initialize one vacant raw bucket in the declared Map allocation.
    MapStorageInit,
    /// Move an occupied bucket out of the declared Map allocation and reset its control fields.
    MapStorageTake,
    /// Reset only the scalar control fields (hash, psl) of a non-occupied Map bucket.
    MapStorageClearControl,
    /// Checked hash-table probe returning next candidate probe distance or -1 (T6610).
    MapStorageProbeHash,
    /// Checked hash-table probe with built-in key equality returning bucket index, -1, or -(probed + 2) (T6999).
    MapStorageProbeKey,
    /// Checked read of a trivial value word from an occupied canonical Map bucket (T6999).
    MapStorageReadValue,
    /// Replace only the value field of an occupied Map bucket in place and return the prior value (T6610).
    MapStorageReplaceValue,
    /// Move element ranges within one owner, preserving overlapping regions.
    ListStorageMove,
    /// Contiguous capacity- and width-checked transfer between two Lists (T6610).
    ListStorageTransfer,
    /// Resize an owner while preserving initialized length and allocation provenance.
    ListStorageResize,
    /// Transfer a whole language value out of a ring slot.
    DequeStorageTake,
    /// Move an owned value into a vacant ring slot.
    DequeStorageWrite,
    /// Resize and linearize an owned ring without changing its logical elements.
    DequeStorageResize,
    /// Borrow a live physical slot for reading.
    DequeStorageRef,
    /// Borrow a live physical slot for writing.
    DequeStorageRefMut,
    /// Borrow a physically contiguous run of live ring slots.
    DequeStorageSlice,
    /// Mutably borrow a physically contiguous run of live ring slots.
    DequeStorageSliceMut,
    /// alloc: allocate heap memory
    Alloc,
    /// alloc_zeroed: allocate zeroed heap memory
    AllocZeroed,
    /// dealloc: deallocate heap memory
    Dealloc,
    /// realloc: reallocate heap memory
    Realloc,
    /// swap: swap two values in place
    Swap,
    /// replace: replace value and return old
    Replace,
    /// ptr_offset: element-scaled pointer arithmetic (ptr + count * 8)
    PtrOffset,
    /// ptr_sub: subtract unsigned element count from a pointer
    PtrSubSeq,
    /// load_byte / store_byte / load_i32 / store_i32 / load_i64 / store_i64
    /// — raw Int-address leaves (MemExtended 0x20-0x25, both tiers)
    RawLoadU8,
    /// `store_byte` — store one byte at a raw Int address.
    RawStoreU8,
    /// `load_i32` — load a 32-bit integer from a raw Int address.
    RawLoadI32,
    /// `store_i32` — store a 32-bit integer at a raw Int address.
    RawStoreI32,
    /// `load_i64` — load a 64-bit integer from a raw Int address.
    RawLoadI64,
    /// `store_i64` — store a 64-bit integer at a raw Int address.
    RawStoreI64,
    /// sleep_ns (TimeSleepNanos 0x73) / sleep_ms (TimeSleepMillis 0x76) /
    /// realtime_nanos (TimeRealtimeNanos 0x71)
    SleepNanosSeq,
    /// Sleep for the signed nanosecond count and return the OS facade's Int status.
    SleepNanosStatus,
    /// `sleep_ms` — sleep for whole milliseconds (TimeSleepMillis 0x76).
    SleepMillisSeq,
    /// `realtime_nanos` — wall-clock time in nanoseconds (TimeRealtimeNanos 0x71).
    RealtimeNanosSeq,
    /// spinlock trio (FfiExtended 0xB3-0xB5)
    SpinTryLockSeq,
    /// `spin_unlock` — release a spinlock.
    SpinUnlockSeq,
    /// `spin_is_locked` — test whether a spinlock is currently held.
    SpinIsLockedSeq,
    /// flat TLS slot quartet (FfiExtended 0x59-0x5C)
    TlsGetSeq,
    /// `tls_set` — write a thread-local slot.
    TlsSetSeq,
    /// `tls_has` — test whether a thread-local slot is occupied.
    TlsHasSeq,
    /// `tls_clear` — clear a thread-local slot.
    TlsClearSeq,
    /// Cross-thread fence with an ordering operand.
    FenceSeq,
    /// Compiler fence with an ordering operand.
    CompilerFenceSeq,
    /// spin_hint / spin_loop_hint — CPU pause hint; Tier-0 no-op.
    SpinHintSeq,
    /// waitgroup family (FfiExtended 0xB6-0xBB)
    WgNewSeq,
    /// `waitgroup_add` — increment a wait-group counter.
    WgAddSeq,
    /// `waitgroup_done` — decrement a wait-group counter.
    WgDoneSeq,
    /// `waitgroup_wait` — block until a wait-group reaches zero.
    WgWaitSeq,
    /// `waitgroup_try_wait` — non-blocking wait-group poll.
    WgTryWaitSeq,
    /// `waitgroup_destroy` — release wait-group resources.
    WgDestroySeq,
    /// tls_get_base (FfiExtended 0x5D)
    TlsGetBaseSeq,
    /// futex_wake_one / futex_wake_all — 1-arg wrappers over FutexWake
    /// that INJECT the count (1 / i32::MAX).  Without the injected count the
    /// FfiExtended FutexWake decoder reads a third operand that the emitter
    /// never wrote → bytecode desync → SIGILL/SIGSEGV at runtime.
    FutexWakeOneSeq,
    /// `futex_wake_all` — wake every waiter (injects count = i32::MAX).
    FutexWakeAllSeq,
}

impl InlineSequenceId {
    /// Shared by expression lowering, call expansion and indirect dispatch.
    pub(crate) fn byte_span_opcode(self) -> Option<crate::instruction::SystemSubOpcode> {
        use crate::instruction::SystemSubOpcode as Op;
        match self {
            Self::Memcpy => Some(Op::CMemcpy),
            Self::Memmove => Some(Op::CMemmove),
            Self::Memset => Some(Op::CMemset),
            _ => None,
        }
    }

    /// The declared intrinsic selects the VBC operation. No function name
    /// or suffix is a witness for a raw memory access.
    pub(crate) fn raw_word_opcode(self) -> Option<crate::instruction::MemSubOpcode> {
        use crate::instruction::MemSubOpcode as Op;
        Some(match self {
            Self::RawLoadU8 => Op::RawLoadU8,
            Self::RawStoreU8 => Op::RawStoreU8,
            Self::RawLoadI32 => Op::RawLoadI32,
            Self::RawStoreI32 => Op::RawStoreI32,
            Self::RawLoadI64 => Op::RawLoadI64,
            Self::RawStoreI64 => Op::RawStoreI64,
            _ => return None,
        })
    }
}

/// Complete intrinsic definition.
#[derive(Debug, Clone)]
pub struct Intrinsic {
    /// Intrinsic name (e.g., "atomic_load_u64").
    pub name: &'static str,

    /// Category for dispatch optimization.
    pub category: IntrinsicCategory,

    /// Optimization hints.
    pub hints: &'static [IntrinsicHint],

    /// Number of input parameters.
    pub param_count: u8,

    /// Number of output values (0 = void, 1 = single, 2+ = tuple).
    pub return_count: u8,

    /// Code generation strategy.
    pub strategy: CodegenStrategy,

    /// MLIR operation name for lowering.
    pub mlir_op: Option<&'static str>,

    /// Documentation comment.
    pub doc: &'static str,
}

/// Runtime hygiene identities used by source-less macro spans.
const fn runtime_hygiene(name: &'static str, mark: i64, doc: &'static str) -> Intrinsic {
    Intrinsic {
        name,
        category: IntrinsicCategory::Context,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::IntegerConstant(mark),
        mlir_op: Some("arith.constant"),
        doc,
    }
}

/// Conservative callable bound established by the selected VBC lowering.
/// Optimizer hints do not establish a callable contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntrinsicCallBound {
    /// No runtime computational properties.
    Pure,
    /// Constructs fresh data; may allocate and fail, without user callbacks.
    ValueConstruction,
    /// Executes on the calling stack; may still allocate, mutate, fail or diverge.
    Synchronous,
    /// The lowering has not established a narrower bound.
    Unknown,
}

/// The source checker and archive replay must agree on the exact operand
/// layout. Both tiers copy integer lanes, retain/repack a storage view, or
/// read a validated descriptor on the calling stack. These operations can
/// fail and observe shared state. Neither tier invokes a device provider.
fn synchronous_storage_inputs(op: TensorSubOpcode, mode: Option<u8>) -> Option<u8> {
    match (op, mode) {
        (TensorSubOpcode::TensorFromSliceUsize, None) => Some(1),
        (TensorSubOpcode::ReshapeFromArgs, None) => Some(2),
        (TensorSubOpcode::StorageGeometry, Some(field)) => {
            Some(1 + u8::from(TensorGeometryField::from_byte(field)?.needs_axis()))
        }
        _ => None,
    }
}

/// Check a decoded tensor operation before granting local non-suspension.
/// This covers only the instruction, never retirement of live storage.
pub fn synchronous_tensor_storage(sub_op: u8, operands: &[u8], register_count: u16) -> bool {
    use crate::encoding::{decode_reg, reg_size};
    use crate::instruction::Reg;

    let Some(op) = TensorSubOpcode::from_byte(sub_op) else { return false; };
    let in_frame = |reg: Reg| reg.0 <= Reg::MAX && reg.0 < register_count;
    if op == TensorSubOpcode::StorageGeometry {
        let Ok((dst, field, src, axis)) = crate::bytecode::decode_tensor_geometry_operands(operands)
        else { return false; };
        return synchronous_storage_inputs(op, Some(field as u8)) == Some(1 + u8::from(axis.is_some()))
            && in_frame(dst) && in_frame(src) && axis.is_none_or(in_frame)
            && operands.len() == reg_size(dst) + 1 + reg_size(src) + axis.map_or(0, reg_size);
    }
    let Some(inputs) = synchronous_storage_inputs(op, None) else { return false; };
    let mut cursor = 0;
    for _ in 0..=inputs {
        let start = cursor;
        let Ok(reg) = decode_reg(operands, &mut cursor) else { return false; };
        if !in_frame(reg) || cursor - start != reg_size(reg) {
            return false;
        }
    }
    cursor == operands.len()
}

/// Operations that cannot introduce a new element loan. Moving a range
/// may change the element in a particular slot within the same owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageLayoutOp {
    /// Query the byte distance between consecutive physical list elements.
    Stride,
    /// Change backing capacity while preserving the initialized elements.
    Resize,
    /// Move a range within one owner, including overlapping ranges.
    MoveWithin,
    /// Contiguous transfer between two compatible Lists (T6610).
    TransferBetween,
}

/// Exact argument and result types of system operations callable through VBC declarations.
#[derive(Copy, Clone)]
pub enum OpcodeType {
    /// Fixed-size array of exactly 32 bytes.
    ByteArray32,
    /// Timestamp counter and auxiliary value returned as `(UInt64, UInt32)`.
    RdtscpPair,
    /// One snapshot of the three reference tiers.
    ReferenceCounts,
    /// Concrete scalar matching this exact type ID.
    Scalar(crate::types::TypeId),
    /// Mutable Tier 0 reference to a `Text` value.
    MutableText,
    /// Shared Tier 0 reference to a Text value.
    BorrowedText,
    /// Read-only Tier 0 reference to a byte slice.
    ByteSlice,
    /// By-value `List<Byte>` operand or result.
    ByteList,
    /// By-value `List<Text>` operand or result.
    TextList,
    /// By-value list of 64-bit floating-point elements.
    FloatList,
    /// Read-only Tier 0 reference to a `List<Float>`.
    BorrowedFloatList,
    /// Read-only Tier 2 reference to a single byte.
    RawBytePointer,
    /// A raw address of any element type with the specified access.
    PrefetchPointer {
        /// Require a mutable raw pointer when true and a read-only one otherwise.
        mutable: bool
    },
}

pub(crate) enum SignaturePart {
    Arity,
    // Only source diagnostics need an argument position to select a span.
    #[cfg(feature = "codegen")]
    Parameter(usize),
    #[cfg(not(feature = "codegen"))]
    Parameter,
    Result,
}

impl OpcodeType {
    fn accepts(
        self,
        result: Option<&crate::types::TypeRef>,
        carrier: impl Fn(crate::types::TypeId) -> Option<verum_common::well_known_types::WellKnownType>,
    ) -> bool {
        use crate::types::{CbgrTier, Mutability, TypeId, TypeRef};
        match (self, result) {
            (Self::RdtscpPair, Some(actual)) => *actual == crate::target::rdtscp_result(),
            (Self::ReferenceCounts, Some(actual)) => *actual == crate::instruction::reference_counts_type(),
            (Self::ByteArray32, Some(TypeRef::Array { element, length: 32 })) =>
                **element == TypeRef::Concrete(TypeId::BYTE),
            (Self::Scalar(TypeId::TEXT), Some(TypeRef::Concrete(id))) =>
                *id == TypeId::TEXT || carrier(*id) == Some(verum_common::well_known_types::WellKnownType::Text),
            (Self::Scalar(id), Some(TypeRef::Concrete(actual))) => *actual == id,
            (Self::MutableText, Some(TypeRef::Reference {
                inner, mutability: Mutability::Mutable, tier: CbgrTier::Tier0,
            })) | (Self::BorrowedText, Some(TypeRef::Reference {
                inner, mutability: Mutability::Immutable, tier: CbgrTier::Tier0,
            })) => Self::Scalar(TypeId::TEXT).accepts(Some(inner), carrier),
            (Self::ByteList, Some(TypeRef::Instantiated { base, args })) =>
                (*base == TypeId::LIST || carrier(*base) == Some(verum_common::well_known_types::WellKnownType::List))
                    && args.as_slice() == [TypeRef::Concrete(TypeId::BYTE)],
            (Self::TextList, Some(TypeRef::Instantiated { base, args })) =>
                (*base == TypeId::LIST || carrier(*base) == Some(verum_common::well_known_types::WellKnownType::List))
                    && args.len() == 1
                    && Self::Scalar(TypeId::TEXT).accepts(Some(&args[0]), carrier),
            (Self::FloatList, Some(TypeRef::Instantiated { base, args })) =>
                (*base == TypeId::LIST || carrier(*base) == Some(verum_common::well_known_types::WellKnownType::List))
                    && args.as_slice() == [TypeRef::Concrete(TypeId::F64)],
            (Self::BorrowedFloatList, Some(TypeRef::Reference {
                inner, mutability: Mutability::Immutable, tier: CbgrTier::Tier0,
            })) => Self::FloatList.accepts(Some(inner), carrier),
            (Self::PrefetchPointer { mutable }, Some(TypeRef::Reference {
                tier: CbgrTier::Tier2, mutability, ..
            })) => *mutability == if mutable { Mutability::Mutable } else { Mutability::Immutable },
            (Self::RawBytePointer, Some(TypeRef::Reference {
                inner, mutability: Mutability::Immutable, tier: CbgrTier::Tier2,
            })) => **inner == TypeRef::Concrete(TypeId::BYTE),
            (Self::ByteSlice, Some(TypeRef::Reference {
                inner, mutability: Mutability::Immutable, tier: CbgrTier::Tier0,
            })) => matches!(inner.as_ref(), TypeRef::Slice(element) if **element == TypeRef::Concrete(TypeId::BYTE)),
            _ => false,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::RdtscpPair => "(UInt64, UInt32)",
            Self::ReferenceCounts => "(UInt64, UInt64, UInt64)",
            Self::ByteArray32 => "[Byte; 32]",
            Self::Scalar(id) => id.well_known_name().expect("fixed scalar has a source name"),
            Self::MutableText => "&mut Text",
            Self::BorrowedText => "&Text",
            Self::ByteSlice => "&[Byte]",
            Self::ByteList => "List<Byte>",
            Self::TextList => "List<Text>",
            Self::FloatList => "List<Float>",
            Self::BorrowedFloatList => "&List<Float>",
            Self::RawBytePointer => "&unsafe Byte",
            Self::PrefetchPointer { mutable: false } => "*const T",
            Self::PrefetchPointer { mutable: true } => "*mut T",
        }
    }
}

impl Intrinsic {
    /// Bodyless storage procedures that infer Unit when the result is
    /// omitted. Zero result registers alone also cover diverging operations.
    pub fn implicit_storage_unit(&self) -> bool {
        matches!(self.strategy,
            CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 1 | 2 | 4 | 8)
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::CbgrDeallocUser | InlineSequenceId::CbgrInvalidateUser
                | InlineSequenceId::TextAppendReserved
            ))
    }

    /// The selector takes the syscall number followed by zero to six Int
    /// words. The raw result, including a negative errno, is another Int.
    /// Keep this separate from opcode_signature: a first-class syscall
    /// declaration still goes through the permission-bearing dispatch path.
    pub fn raw_syscall_signature(&self) -> Option<(&'static [OpcodeType], OpcodeType)> {
        let CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, mode @ 0..=6) = self.strategy
            else { return None; };
        if self.param_count != mode + 1 || self.return_count != 1 {
            return None;
        }
        const WORD: OpcodeType = OpcodeType::Scalar(crate::types::TypeId::INT);
        const WORDS: [OpcodeType; 7] = [WORD; 7];
        Some((&WORDS[..usize::from(self.param_count)], WORD))
    }

    /// Fixed source ABI for operations that can also be invoked as values.
    pub fn opcode_signature(&self) -> Option<(&'static [OpcodeType], OpcodeType)> {
        use crate::instruction::SysSubOpcode;
        use crate::types::TypeId;
        use OpcodeType::{ByteList, ByteSlice, RawBytePointer, Scalar};
        const INT: OpcodeType = Scalar(TypeId::INT);
        const UNIT: OpcodeType = Scalar(TypeId::UNIT);
        use crate::instruction::ExtendedSubOpcode as Ext;
        match self.strategy {
            CodegenStrategy::DirectOpcode(Opcode::Nop) if matches!(self.category, IntrinsicCategory::Control) =>
                Some((&[], UNIT)),
            CodegenStrategy::InlineSequence(
                InlineSequenceId::RawLoadU8 | InlineSequenceId::RawLoadI32 | InlineSequenceId::RawLoadI64,
            ) => Some((&[INT], INT)),
            CodegenStrategy::InlineSequence(
                InlineSequenceId::RawStoreU8 | InlineSequenceId::RawStoreI32 | InlineSequenceId::RawStoreI64,
            ) => Some((&[INT, INT], INT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::F32ToBits) =>
                Some((&[Scalar(TypeId::F32)], Scalar(TypeId::U32))),
            CodegenStrategy::InlineSequence(InlineSequenceId::F32FromBits) =>
                Some((&[Scalar(TypeId::U32)], Scalar(TypeId::F32))),
            CodegenStrategy::InlineSequence(InlineSequenceId::F64ToBits) =>
                Some((&[Scalar(TypeId::F64)], Scalar(TypeId::U64))),
            CodegenStrategy::InlineSequence(InlineSequenceId::F64FromBits) =>
                Some((&[Scalar(TypeId::U64)], Scalar(TypeId::F64))),
            CodegenStrategy::ExtendedSubOp(Ext::Trap) => Some((&[], Scalar(TypeId::NEVER))),
            CodegenStrategy::ExtendedSubOp(Ext::DebugTrap) => Some((&[], UNIT)),
            CodegenStrategy::ExtendedSubOp(Ext::Assume) => Some((&[Scalar(TypeId::BOOL)], UNIT)),
            CodegenStrategy::ExtendedSubOp(Ext::PrefetchRead) =>
                Some((&[OpcodeType::PrefetchPointer { mutable: false }, Scalar(TypeId::U32)], UNIT)),
            CodegenStrategy::ExtendedSubOp(Ext::PrefetchWrite) =>
                Some((&[OpcodeType::PrefetchPointer { mutable: true }, Scalar(TypeId::U32)], UNIT)),
            CodegenStrategy::X25519ScalarMult =>
                Some((&[Scalar(TypeId::U32); crate::encoding::X25519_INPUT_WORDS], OpcodeType::ByteArray32)),
            CodegenStrategy::MlExtendedOpcode(MlSubOpcode::HessianBegin) => Some((&[OpcodeType::BorrowedFloatList], INT)),
            CodegenStrategy::MlExtendedOpcode(MlSubOpcode::HessianProduct) => Some((&[INT, Scalar(TypeId::F64), OpcodeType::BorrowedFloatList], OpcodeType::FloatList)),
            CodegenStrategy::MlExtendedOpcode(MlSubOpcode::HessianFinish) => Some((&[INT, Scalar(TypeId::F64)], OpcodeType::FloatList)),
            CodegenStrategy::MlExtendedOpcode(MlSubOpcode::GradScopePush) => Some((&[Scalar(TypeId::BOOL)], INT)),
            CodegenStrategy::MlExtendedOpcode(MlSubOpcode::GradScopeInference) => Some((&[], INT)),
            CodegenStrategy::MlExtendedOpcode(MlSubOpcode::GradScopePop) => Some((&[INT], Scalar(TypeId::UNIT))),
            CodegenStrategy::IntegerConstant(_) => Some((&[], INT)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::DebugDisassemble) =>
                Some((&[Scalar(TypeId::U32)], Scalar(TypeId::TEXT))),
            CodegenStrategy::SystemRegisters(SysSubOpcode::DebugInstructionCount) => Some((&[], Scalar(TypeId::U64))),
            CodegenStrategy::SystemRegisters(SysSubOpcode::DebugResetInstructionCount) => Some((&[], UNIT)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::ContextSlotGet | SysSubOpcode::ContextSlotClear
                | SysSubOpcode::ContextSlotPresent) =>
                Some((&[INT], INT)),
            CodegenStrategy::SystemRegisters(
                SysSubOpcode::ContextSlotSet | SysSubOpcode::ContextSlotBind
                | SysSubOpcode::IoWaitReadable | SysSubOpcode::IoWaitWritable,
            ) => Some((&[INT, INT], INT)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::ContextSlotGetPointer) => Some((&[INT], RawBytePointer)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::ContextSlotSetPointer) => Some((&[INT, RawBytePointer], INT)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::ContextFramePush | SysSubOpcode::ContextFramePop
                | SysSubOpcode::ArgumentCount) => Some((&[], INT)),
            CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::FxHashBytes) => Some((&[INT, ByteSlice], INT)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::ArgumentBytes) => Some((&[INT], ByteSlice)),
            CodegenStrategy::SystemRegisters(SysSubOpcode::EnvironmentBytes) => Some((&[], ByteList)),
            CodegenStrategy::Rdtscp => Some((&[], OpcodeType::RdtscpPair)),
            CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetStats) =>
                Some((&[], OpcodeType::ReferenceCounts)),
            CodegenStrategy::LinuxSignal(_) => Some((&[INT], INT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::CharGeneralCategory) => Some((&[Scalar(TypeId::CHAR)], INT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextTryZeroOwned) =>
                Some((&[OpcodeType::MutableText], Scalar(TypeId::BOOL))),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextAppendReserved) =>
                Some((&[OpcodeType::MutableText, OpcodeType::BorrowedText], UNIT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextSliceChecked) =>
                Some((&[OpcodeType::BorrowedText, INT, INT], Scalar(TypeId::TEXT))),
            CodegenStrategy::InlineSequence(
                InlineSequenceId::TextHasPrefix | InlineSequenceId::TextHasSuffix,
            ) => Some((
                &[OpcodeType::BorrowedText, OpcodeType::BorrowedText],
                Scalar(TypeId::BOOL),
            )),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextTrimChecked) =>
                Some((&[OpcodeType::BorrowedText, INT], Scalar(TypeId::TEXT))),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextSplitChecked) =>
                Some((&[OpcodeType::BorrowedText, OpcodeType::BorrowedText], OpcodeType::TextList)),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextFxHash) =>
                Some((&[OpcodeType::BorrowedText], INT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextEqChecked) =>
                Some((&[OpcodeType::BorrowedText, OpcodeType::BorrowedText], Scalar(TypeId::BOOL))),
            CodegenStrategy::InlineSequence(InlineSequenceId::TextCmpChecked) =>
                Some((&[OpcodeType::BorrowedText, OpcodeType::BorrowedText], INT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::BytesFindByte) =>
                Some((&[ByteSlice, INT, INT, Scalar(TypeId::BYTE)], INT)),
            CodegenStrategy::InlineSequence(InlineSequenceId::BytesCmp) =>
                Some((&[ByteSlice, INT, INT, ByteSlice, INT, INT], INT)),
            _ => None,
        }
    }

    /// Check each declared parameter and the result against the selected operation.
    pub fn opcode_signature_error<'a>(
        &self,
        parameters: impl Iterator<Item = Option<&'a crate::types::TypeRef>>,
        result: Option<&crate::types::TypeRef>,
        carrier: impl Fn(crate::types::TypeId) -> Option<verum_common::well_known_types::WellKnownType>,
    ) -> Option<verum_common::Text> {
        self.opcode_signature_mismatch(parameters, result, carrier).map(|(_, message)| message)
    }

    pub(crate) fn opcode_signature_mismatch<'a>(
        &self,
        mut parameters: impl Iterator<Item = Option<&'a crate::types::TypeRef>>,
        result: Option<&crate::types::TypeRef>,
        carrier: impl Fn(crate::types::TypeId) -> Option<verum_common::well_known_types::WellKnownType>,
    ) -> Option<(SignaturePart, verum_common::Text)> {
        let (arguments, ret) = self.raw_syscall_signature().or_else(|| self.opcode_signature())?;
        #[cfg(feature = "codegen")]
        let parameter = SignaturePart::Parameter;
        #[cfg(not(feature = "codegen"))]
        let parameter = |_| SignaturePart::Parameter;
        let mut mismatch = None;
        for (index, expected) in arguments.iter().enumerate() {
            match parameters.next() {
                Some(actual) if expected.accepts(actual, &carrier) => {}
                Some(_) => { mismatch = Some(parameter(index)); break; }
                None => { mismatch = Some(SignaturePart::Arity); break; }
            }
        }
        let part = mismatch.or_else(|| {
            if parameters.next().is_some() { Some(SignaturePart::Arity) }
            else if ret.accepts(result, carrier) { None }
            else { Some(SignaturePart::Result) }
        })?;
        let args = arguments.iter().map(|ty| ty.name()).collect::<verum_common::List<_>>().join(", ");
        Some((part, format!("{} requires ({args}) -> {}", self.name, ret.name()).into()))
    }

    /// Validate the complete callable ABI on the wire.
    pub fn opcode_declaration_error(
        &self, module: &crate::module::VbcModule, declaration: &crate::module::FunctionDescriptor,
    ) -> Option<verum_common::Text> {
        if matches!(self.strategy, CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::DebugDisassemble))
            && module.header.version_minor < crate::format::DISASSEMBLY_VERSION
        {
            return Some("DEBUG_DISASSEMBLE requires VBC 2.153".into());
        }
        if matches!(self.strategy, CodegenStrategy::Rdtscp)
            && module.header.version_minor < crate::format::RDTSCP_VERSION
        {
            return Some("RDTSCP requires VBC 2.141".into());
        }
        if matches!(self.strategy, CodegenStrategy::InlineSequence(InlineSequenceId::TextTryZeroOwned))
            && module.header.version_minor < crate::format::TEXT_ERASURE_VERSION
        {
            return Some("owned Text erasure requires VBC minor 85 or newer".into());
        }
        if matches!(self.strategy, CodegenStrategy::InlineSequence(InlineSequenceId::TextAppendReserved))
            && module.header.version_minor < crate::format::TEXT_APPEND_RESERVED_VERSION
        {
            return Some("reserved Text append requires VBC 2.159".into());
        }
        if matches!(
            self.strategy,
            CodegenStrategy::InlineSequence(
                InlineSequenceId::BytesFindByte | InlineSequenceId::BytesCmp
            )
        ) && module.header.version_minor < crate::format::BYTES_SPAN_OPS_VERSION
        {
            return Some("checked byte-span search/compare requires VBC 2.160".into());
        }
        if matches!(
            self.strategy,
            CodegenStrategy::InlineSequence(
                InlineSequenceId::TextSliceChecked
                    | InlineSequenceId::TextHasPrefix
                    | InlineSequenceId::TextHasSuffix
                    | InlineSequenceId::TextTrimChecked
            )
        ) && module.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION
        {
            return Some("checked Text slice/affix/trim requires VBC 2.163".into());
        }
        if matches!(
            self.strategy,
            CodegenStrategy::InlineSequence(
                InlineSequenceId::TextSplitChecked | InlineSequenceId::TextFxHash
            )
        ) && module.header.version_minor < crate::format::TEXT_SPLIT_HASH_OPS_VERSION
        {
            return Some("checked Text split/fxhash requires VBC 2.164".into());
        }
        if matches!(
            self.strategy,
            CodegenStrategy::InlineSequence(
                InlineSequenceId::TextEqChecked | InlineSequenceId::TextCmpChecked
            )
        ) && module.header.version_minor < crate::format::TEXT_EQ_CMP_OPS_VERSION
        {
            return Some("checked Text eq/cmp requires VBC 2.165".into());
        }
        let abi = || declaration.params.iter().map(|p| Some(&p.type_ref));
        let result = Some(&declaration.return_type);
        let carrier = |id| module.declared_runtime_carrier(id);
        self.opcode_signature_error(abi(), result, carrier).or_else(|| {
            let result = declaration.semantic_return.as_ref().or(result);
            if let Some(parameters) = declaration.semantic_parameter_types() {
                self.opcode_signature_error(parameters.iter().map(Option::as_ref), result, carrier)
            } else {
                self.opcode_signature_error(abi(), result, carrier)
            }
        })
    }

    /// Access required at a byte address in the integer-address form of
    /// a bulk memory operation. Lengths and the fill byte remain values.
    pub fn byte_address_operand(&self, index: usize) -> Option<crate::types::Mutability> {
        use crate::types::Mutability;
        use InlineSequenceId::{Memcmp, Memcpy, Memmove, Memset};
        let CodegenStrategy::InlineSequence(operation) = self.strategy else { return None; };
        match (operation, index) {
            (Memcpy | Memmove | Memset, 0) => Some(Mutability::Mutable),
            (Memcpy | Memmove, 1) | (Memcmp, 0 | 1) => Some(Mutability::Immutable),
            _ => None,
        }
    }

    /// Writes the second operand through the writable pointer in the first.
    pub fn is_raw_pointer_store(&self) -> bool {
        matches!(self.strategy,
            CodegenStrategy::InlineSequence(InlineSequenceId::PtrWriteRaw | InlineSequenceId::PtrWriteVolatile)
            | CodegenStrategy::DirectOpcode(Opcode::DerefMut))
    }

    /// The kernel consumes this source sum's discriminant or a numeric ABI code.
    #[cfg(feature = "codegen")]
    pub(crate) fn enum_code_operand(&self, index: usize) -> Option<&'static str> {
        match (&self.strategy, index) {
            (CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BinopFromArgs), 2) => Some("core.math.tensor.BinaryOp"),
            (CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::UnopFromArgs), 1) => Some("core.math.tensor.UnaryOp"),
            (CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Cmp), 2) => Some("core.math.tensor.CompareOp"),
            (CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::ReduceFromArgs, _), 1) => {
                Some("core.math.tensor.ReduceOp")
            }
            _ => None,
        }
    }

    /// Source operand installed as a complete owned value by a memory operation.
    /// A raw store or exchange takes the destination followed by its new value.
    #[cfg(feature = "codegen")]
    pub(crate) fn stored_value_operand(&self) -> Option<usize> {
        match self.strategy {
            CodegenStrategy::InlineSequence(InlineSequenceId::Forget) => Some(0),
            CodegenStrategy::InlineSequence(
                InlineSequenceId::Replace
                | InlineSequenceId::HeapSlotInit | InlineSequenceId::SharedSlotInit,
            ) => Some(1),
            CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageReplaceValue) => Some(2),
            _ if self.is_raw_pointer_store() => Some(1),
            _ if self.owned_slot_write_carrier().is_some() => Some(2),
            _ => None,
        }
    }

    /// A whole value moves into a slot of this exact declaring owner. The
    /// owner, physical index and value are the three source operands in order.
    pub fn owned_slot_write_carrier(&self) -> Option<verum_common::well_known_types::WellKnownType> {
        use verum_common::well_known_types::WellKnownType;
        match self.strategy {
            CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageWrite) => Some(WellKnownType::List),
            CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageInit) => Some(WellKnownType::Map),
            CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageWrite) => Some(WellKnownType::Deque),
            _ => None,
        }
    }

    /// Identify a List or Deque layout operation from its lowering strategy.
    /// Returns `None` for other operations, including individual slot reads and writes.
    pub fn storage_layout_operation(&self) -> Option<(verum_common::well_known_types::WellKnownType, StorageLayoutOp)> {
        use verum_common::well_known_types::WellKnownType;
        match self.strategy {
            CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageStride) => Some((WellKnownType::List, StorageLayoutOp::Stride)),
            CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageResize) => Some((WellKnownType::List, StorageLayoutOp::Resize)),
            CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageMove) => Some((WellKnownType::List, StorageLayoutOp::MoveWithin)),
            CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageTransfer) => Some((WellKnownType::List, StorageLayoutOp::TransferBetween)),
            CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageResize) => Some((WellKnownType::Deque, StorageLayoutOp::Resize)),
            _ => None,
        }
    }

    /// The result carries the value's stored loans. A take also vacates the
    /// physical slot and therefore requires exclusive access to the owner.
    pub fn owned_slot_read_carrier(
        &self,
    ) -> Option<(verum_common::well_known_types::WellKnownType, bool)> {
        use verum_common::well_known_types::WellKnownType;
        match self.strategy {
            CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageRead) => {
                Some((WellKnownType::List, false))
            }
            CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageTake) => {
                Some((WellKnownType::Deque, true))
            }
            CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageTake) => {
                Some((WellKnownType::Map, true))
            }
            _ => None,
        }
    }

    /// The operation, not its surface spelling or `Pure` hint, owns this bound.
    pub fn call_bound(&self) -> IntrinsicCallBound {
        // A kernel trap returns directly on the calling thread's stack.
        if self.raw_syscall_signature().is_some() {
            return IntrinsicCallBound::Synchronous;
        }
        match self.strategy {
            // Both tiers consume a borrowed byte view on the current stack.
            // Invalid views can fail, but no arm invokes a callback or awaits.
            CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::FxHashBytes)
                if self.param_count == 2 && self.return_count == 1 =>
            {
                IntrinsicCallBound::Synchronous
            }
            CodegenStrategy::TensorExtendedOpcode(op)
                if self.return_count == 1 && synchronous_storage_inputs(op, None) == Some(self.param_count) =>
            {
                IntrinsicCallBound::Synchronous
            }
            CodegenStrategy::TensorExtendedOpcodeWithMode(op, mode)
                if self.return_count == 1 && synchronous_storage_inputs(op, Some(mode)) == Some(self.param_count) =>
            {
                IntrinsicCallBound::Synchronous
            }
            CodegenStrategy::CompileTimeConstant | CodegenStrategy::IntegerConstant(_)
            | CodegenStrategy::TargetHasAtomic | CodegenStrategy::TargetHasFeature
            | CodegenStrategy::TypeLayout(_) | CodegenStrategy::TypeIdentity
            | CodegenStrategy::Exp10
            | CodegenStrategy::TypeInspect(_)
            | CodegenStrategy::MathExtendedOpcode(
                MathSubOpcode::SqrtF64 | MathSubOpcode::SinF64 | MathSubOpcode::CosF64 | MathSubOpcode::TanF64,
            )
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::NullPtr
                | InlineSequenceId::BytesFindByte
                | InlineSequenceId::BytesCmp
                | InlineSequenceId::TextHasPrefix
                | InlineSequenceId::TextHasSuffix
                | InlineSequenceId::TextFxHash
                | InlineSequenceId::TextEqChecked
                | InlineSequenceId::TextCmpChecked,
            ) => IntrinsicCallBound::Pure,
            // Both tiers compute the result from scalar operands and construct
            // a fresh Maybe value. Overflow is represented in that value; the
            // allocation can fail, but no callback or external state is read.
            CodegenStrategy::ArithExtendedOpcode(
                ArithSubOpcode::CheckedAddI | ArithSubOpcode::CheckedSubI
                | ArithSubOpcode::CheckedMulI | ArithSubOpcode::CheckedDivI
                | ArithSubOpcode::CheckedAddU | ArithSubOpcode::CheckedSubU
                | ArithSubOpcode::CheckedMulU,
            )
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::CheckedAdd | InlineSequenceId::CheckedSub
                | InlineSequenceId::CheckedMul | InlineSequenceId::CheckedDiv,
            )
            // These word operations cannot enter a user method. Wide values
            // may need a fresh scalar box in the interpreter.
            | CodegenStrategy::X25519ScalarMult
            | CodegenStrategy::ScalarBitcast
            | CodegenStrategy::BoundedInteger(_)
            | CodegenStrategy::RemQuo
            | CodegenStrategy::InitMemory { .. }
            | CodegenStrategy::DirectOpcode(Opcode::Shl | Opcode::Shr | Opcode::Ushr)
            | CodegenStrategy::InlineSequence(InlineSequenceId::RotateLeft)
            // Reading the stored length never visits the buffer. A full-width
            // Int result may require boxing in the interpreter.
            | CodegenStrategy::InlineSequence(InlineSequenceId::TextByteLen | InlineSequenceId::TextCapacity | InlineSequenceId::TextCopy)
            // Both tiers read the argument and allocate a fresh byte view; the
            // interpreter also copies inline Text bytes into fresh storage.
            // Neither lowering mutates the input or calls user code.
            | CodegenStrategy::InlineSequence(InlineSequenceId::TextAsBytes)
            // SliceLen reads the existing FatRef/byte-view metadata in both
            // tiers; materializing a full-width integer may allocate.
            | CodegenStrategy::InlineSequence(InlineSequenceId::SliceLen) => IntrinsicCallBound::ValueConstruction,
            // These lowerings cannot invoke a user callable or suspend a task.
            // This establishes only absence of suspension, not a complete
            // computational footprint or a proof of purity.
            CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad | Opcode::AtomicStore | Opcode::AtomicCas, width)
            | CodegenStrategy::InlineSequenceWithWidth(
                InlineSequenceId::AtomicFetchAdd | InlineSequenceId::AtomicFetchSub
                | InlineSequenceId::AtomicFetchAnd | InlineSequenceId::AtomicFetchOr
                | InlineSequenceId::AtomicFetchXor | InlineSequenceId::AtomicExchange, width,
            ) if supports_atomic_storage(u32::from(width) * 8) => IntrinsicCallBound::Synchronous,
            CodegenStrategy::InlineSequence(InlineSequenceId::DeclaredAtomicRmw(_))
            | CodegenStrategy::RetainCopy
            // Submission queues an independent worker on both tiers. Its
            // callback can suspend later without suspending the submitter.
            | CodegenStrategy::BlockingPool(PoolOperation::GlobalDispatchAsync)
            // The input is a shared borrow. Inspecting its live closure
            // neither invokes it nor takes ownership of its captures.
            | CodegenStrategy::CallableEnvironmentQuery
            // The slot operation verifies a live closure with zero captures
            // before running its owner transition. No user destructor can run.
            | CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotTryReleaseCallable)
            // These operations transfer a slot, form a borrow, or release its
            // backing storage. None runs the stored value's destructor.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::HeapSlotInit | InlineSequenceId::HeapSlotTake
                | InlineSequenceId::SharedSlotInit | InlineSequenceId::SharedSlotTake
                | InlineSequenceId::HeapSlotBorrow { .. } | InlineSequenceId::Forget
                | InlineSequenceId::PtrReadRaw | InlineSequenceId::PtrReadVolatile
                | InlineSequenceId::PtrWriteRaw | InlineSequenceId::PtrWriteVolatile
                | InlineSequenceId::VolatileCopy | InlineSequenceId::VolatileSet
                | InlineSequenceId::CbgrAllocateUser | InlineSequenceId::CbgrDeallocUser
                | InlineSequenceId::CbgrInvalidateUser
                | InlineSequenceId::Alloc | InlineSequenceId::AllocZeroed | InlineSequenceId::Dealloc
                // The old and incoming owners exchange places without invoking
                // either owner's Clone or Drop implementation.
                | InlineSequenceId::Replace,
            )
            // These operate on a Text byte buffer directly on both tiers.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::TextAdoptOwned | InlineSequenceId::TextReleaseStorage
                | InlineSequenceId::TextTryZeroOwned | InlineSequenceId::TextAppendReserved
                | InlineSequenceId::TextSliceChecked | InlineSequenceId::TextTrimChecked
                | InlineSequenceId::TextSplitChecked,
            )
            // CBGR issues raw storage and constructs the allocation result on
            // the calling stack. Neither tier runs a user allocation callback.
            | CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAlloc | InlineSequenceId::CbgrAllocZeroed)
            // These operations compute or compare addresses without accessing the pointee.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::PtrOffset | InlineSequenceId::PtrSubSeq | InlineSequenceId::PtrIsNull,
            )
            // Constructs a slice descriptor or reads its base pointer on the
            // calling stack. This bound establishes only absence of suspension.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::MakeSlice { .. } | InlineSequenceId::SliceAsPtr,
            )
            // These operations inspect or transfer List storage directly. Resizing
            // copies the initialized bytes, and a slot write leaves cleanup to the caller.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::ListStorageStride | InlineSequenceId::ListStorageRead
                | InlineSequenceId::ListStorageWrite | InlineSequenceId::ListStorageMove
                | InlineSequenceId::ListStorageTransfer | InlineSequenceId::ListStorageResize
                | InlineSequenceId::DequeStorageResize | InlineSequenceId::DequeStorageTake
                | InlineSequenceId::DequeStorageWrite | InlineSequenceId::MapStorageInit
                | InlineSequenceId::MapStorageTake | InlineSequenceId::MapStorageClearControl
                | InlineSequenceId::MapStorageProbeHash
                | InlineSequenceId::MapStorageProbeKey
                | InlineSequenceId::MapStorageReadValue
                | InlineSequenceId::MapStorageReplaceValue,
            )
            // Clone setup copies the source encoding and allocates an empty buffer.
            | CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageEmptyLike)
            // Byte transfers finish or report a fault in this instruction.
            // They mutate storage but cannot suspend or invoke a callback.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::Memcpy
                | InlineSequenceId::Memmove
                | InlineSequenceId::Memset,
            )
            // Raw scalar accesses return directly after one integer load or
            // store. Memory contents and access faults remain observable.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::RawLoadU8 | InlineSequenceId::RawLoadI32 | InlineSequenceId::RawLoadI64
                | InlineSequenceId::RawStoreU8 | InlineSequenceId::RawStoreI32 | InlineSequenceId::RawStoreI64,
            )
            // Reads process state and constructs the result on the calling stack.
            | CodegenStrategy::InlineSequence(InlineSequenceId::EnvGetSeq)
            | CodegenStrategy::SystemRegisters(
                crate::instruction::SysSubOpcode::EnvironmentBytes
                | crate::instruction::SysSubOpcode::DebugInstructionCount
                | crate::instruction::SysSubOpcode::DebugDisassemble
                | crate::instruction::SysSubOpcode::DebugResetInstructionCount
                | crate::instruction::SysSubOpcode::ContextSlotGet
                | crate::instruction::SysSubOpcode::ContextSlotSet
                | crate::instruction::SysSubOpcode::ContextSlotBind
                | crate::instruction::SysSubOpcode::ContextSlotPresent
                // The VM checks the pointer carrier and accesses the current
                // frame. Native lowering shares the numeric slot operations.
                // Neither accesses the pointee or invokes user code.
                | crate::instruction::SysSubOpcode::ContextSlotGetPointer
                | crate::instruction::SysSubOpcode::ContextSlotSetPointer
                | crate::instruction::SysSubOpcode::ContextSlotClear
                | crate::instruction::SysSubOpcode::ContextFramePush
                | crate::instruction::SysSubOpcode::ContextFramePop,
            )
            // A futex blocks or wakes OS threads and returns on the caller's stack.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::FutexWait | InlineSequenceId::FutexWake
                | InlineSequenceId::FutexWakeOneSeq | InlineSequenceId::FutexWakeAllSeq,
            )
            // These inspect or update the lock word on the current thread.
            // Acquisition may spin but never yields to a Verum task.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::SpinTryLockSeq | InlineSequenceId::SpinlockLock
                | InlineSequenceId::SpinUnlockSeq | InlineSequenceId::SpinIsLockedSeq,
            )
            // OS clock reads, thread sleeps, and CPU spin hints complete synchronously on the caller's stack.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::MonotonicNanos | InlineSequenceId::RealtimeSecs
                | InlineSequenceId::RealtimeNanos | InlineSequenceId::RealtimeNanosSeq
                | InlineSequenceId::TimeMonotonicMicros | InlineSequenceId::TimeMonotonicMillis
                | InlineSequenceId::TimeUnixTimestamp | InlineSequenceId::SleepNanosSeq
                | InlineSequenceId::SleepNanosStatus | InlineSequenceId::SleepMillisSeq | InlineSequenceId::TimeSleepMs
                | InlineSequenceId::TimeSleepUs | InlineSequenceId::TimeSleepDuration
                | InlineSequenceId::SpinHintSeq,
            )
            | CodegenStrategy::InlineSequence(InlineSequenceId::FenceSeq | InlineSequenceId::CompilerFenceSeq)
            | CodegenStrategy::InlineSequence(InlineSequenceId::PanicAt)
            // Both tiers read OS entropy on the calling thread. The draw
            // observes external state and can block or fail.
            | CodegenStrategy::InlineSequence(InlineSequenceId::RandomU64)
            // These observations neither suspend nor invoke a callback.
            // They still read state, so they cannot be treated as pure.
            | CodegenStrategy::InlineSequence(
                InlineSequenceId::SysGetpid | InlineSequenceId::SysGettid | InlineSequenceId::CbgrGetStats,
            )
            // Tape recording and reverse replay run to completion on the
            // caller's stack. They may allocate, change tape state or fail.
            | CodegenStrategy::DirectOpcode(Opcode::GradBegin | Opcode::GradEnd)
            | CodegenStrategy::MlExtendedOpcode(MlSubOpcode::JvpSeed | MlSubOpcode::JvpFinish
                | MlSubOpcode::GradScopePush | MlSubOpcode::GradScopeInference | MlSubOpcode::GradScopePop
                | MlSubOpcode::HessianBegin | MlSubOpcode::HessianFinish | MlSubOpcode::HessianProduct)
            | CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ModuleBackward)
            | CodegenStrategy::InlineSequence(InlineSequenceId::ExclusiveMutRef)
            | CodegenStrategy::Rdtscp
            | CodegenStrategy::DirectOpcode(Opcode::Panic | Opcode::AtomicFence) => IntrinsicCallBound::Synchronous,
            _ => IntrinsicCallBound::Unknown,
        }
    }

    /// Number of operands whose checked integer types select a narrower bound.
    pub fn integer_dispatch_arity(&self) -> Option<usize> {
        match self.strategy {
            CodegenStrategy::DirectOpcode(Opcode::MulI) => Some(2),
            CodegenStrategy::InlineSequenceWithWidth(
                InlineSequenceId::ToBeBytes | InlineSequenceId::ToLeBytes, 2 | 4 | 8,
            ) => Some(1),
            _ => None,
        }
    }

    /// MulI uses scalar multiplication for integer operands. Fixed-width
    /// endian encoding shifts one integer into a freshly allocated byte array.
    pub fn call_bound_for_operands(&self, operands: &[crate::types::TypeId]) -> IntrinsicCallBound {
        if self.integer_dispatch_arity() == Some(operands.len())
            && operands.iter().all(|operand| operand.is_integer())
        {
            return IntrinsicCallBound::ValueConstruction;
        }
        self.call_bound()
    }

    /// Returns the primary VBC opcode if this intrinsic maps directly.
    pub fn primary_opcode(&self) -> Option<Opcode> {
        match &self.strategy {
            CodegenStrategy::DirectOpcode(op) => Some(*op),
            CodegenStrategy::OpcodeWithMode(op, _) => Some(*op),
            CodegenStrategy::OpcodeWithSize(op, _) => Some(*op),
            _ => None,
        }
    }

    pub(crate) fn signed_observed_bits(&self) -> Option<u8> {
        if !self.hints.contains(&IntrinsicHint::SignedAtomicResult) { return None; }
        match self.strategy {
            CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad | Opcode::AtomicCas, size)
            | CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, size)
                if matches!(size, 1 | 2 | 4) => Some(size * 8),
            _ => None,
        }
    }

    /// Returns true if this intrinsic is pure (no side effects).
    pub fn is_pure(&self) -> bool {
        self.hints.contains(&IntrinsicHint::Pure)
    }

    /// Returns true if this intrinsic can be evaluated at compile time.
    pub fn is_const_eval(&self) -> bool {
        self.hints.contains(&IntrinsicHint::ConstEval)
    }

    /// Returns true if this intrinsic should be inlined.
    pub fn should_inline(&self) -> bool {
        self.hints.contains(&IntrinsicHint::Inline)
    }
}

/// Result type for intrinsic operations.
pub type IntrinsicResult<T> = Result<T, IntrinsicError>;

/// Error type for intrinsic operations.
#[derive(Debug, Clone)]
#[allow(missing_docs)]
pub enum IntrinsicError {
    /// Intrinsic not found.
    NotFound(String),
    /// Invalid argument count.
    InvalidArgCount { expected: u8, got: u8 },
    /// Invalid argument type.
    InvalidArgType { arg: usize, expected: &'static str },
    /// Platform not supported.
    PlatformNotSupported(&'static str),
    /// Compile-time evaluation failed.
    ConstEvalFailed(String),
}

/// The intrinsic registry containing all intrinsic definitions.
pub struct IntrinsicRegistry {
    /// Name -> Intrinsic lookup.
    by_name: HashMap<&'static str, &'static Intrinsic>,
    /// Category -> Intrinsics lookup.
    by_category: HashMap<IntrinsicCategory, Vec<&'static str>>,
}

impl IntrinsicRegistry {
    /// Creates a new intrinsic registry with all intrinsics registered.
    pub fn new() -> Self {
        let mut by_name = HashMap::new();
        let mut by_category: HashMap<IntrinsicCategory, Vec<&'static str>> = HashMap::new();

        // Register all intrinsics
        for intrinsic in ALL_INTRINSICS.iter() {
            by_name.insert(intrinsic.name, intrinsic);
            by_category
                .entry(intrinsic.category)
                .or_default()
                .push(intrinsic.name);
        }

        Self {
            by_name,
            by_category,
        }
    }

    /// Looks up an intrinsic by name.
    #[inline]
    pub fn lookup(&self, name: &str) -> Option<&'static Intrinsic> {
        self.by_name.get(name).copied()
    }

    /// Checks if a name is a registered intrinsic.
    #[inline]
    pub fn contains(&self, name: &str) -> bool {
        self.by_name.contains_key(name)
    }

    /// Returns all intrinsics in a category.
    pub fn by_category(&self, category: IntrinsicCategory) -> &[&'static str] {
        self.by_category
            .get(&category)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    /// Returns the total number of registered intrinsics.
    pub fn count(&self) -> usize {
        self.by_name.len()
    }

    /// Returns an iterator over all intrinsic names.
    pub fn names(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.by_name.keys().copied()
    }

    /// Looks up a generic intrinsic by base name and type suffix.
    ///
    /// This method supports the generic intrinsic declarations in core/sys/intrinsics.vr.
    /// When calling a generic intrinsic like `add<T>(a, b)`, the compiler monomorphizes
    /// and calls this method with the base name ("add") and type suffix ("i64" for Int).
    ///
    /// # Arguments
    /// * `base_name` - The generic intrinsic name (e.g., "add", "checked_add")
    /// * `type_suffix` - The type suffix (e.g., "i64", "u64", "f64", "i32", "u32")
    ///
    /// # Returns
    /// The specific intrinsic if found, or None.
    ///
    /// # Examples
    /// ```
    /// use verum_vbc::intrinsics::registry::IntrinsicRegistry;
    /// let reg = IntrinsicRegistry::new();
    /// // add<Int>(a, b) -> lookup_generic("add", "i64")
    /// let intrinsic = reg.lookup_generic("add", "i64");
    /// ```
    #[inline]
    pub fn lookup_generic(&self, base_name: &str, type_suffix: &str) -> Option<&'static Intrinsic> {
        // First, try exact match (for non-generic intrinsics like "memcpy")
        if let Some(intrinsic) = self.lookup(base_name) {
            return Some(intrinsic);
        }

        // Try with type suffix: base_name + "_" + type_suffix
        let full_name = format!("{}_{}", base_name, type_suffix);
        self.by_name.get(full_name.as_str()).copied()
    }

    /// Resolves a generic intrinsic name to its type-specific name.
    ///
    /// This method returns the full intrinsic name that should be used in codegen.
    ///
    /// # Arguments
    /// * `base_name` - The generic intrinsic name (e.g., "add")
    /// * `type_suffix` - The type suffix (e.g., "i64" for Int)
    ///
    /// # Returns
    /// The resolved intrinsic name, or None if not found.
    pub fn resolve_generic_name(&self, base_name: &str, type_suffix: &str) -> Option<&'static str> {
        // First check if base_name itself is registered
        if let Some((&name, _)) = self.by_name.get_key_value(base_name) {
            return Some(name);
        }

        // Try type-specific name
        let full_name = format!("{}_{}", base_name, type_suffix);
        self.by_name
            .keys()
            .find(|&name| *name == full_name.as_str())
            .copied()
    }
}

impl Default for IntrinsicRegistry {
    fn default() -> Self {
        Self::new()
    }
}

// =============================================================================
// Static Intrinsic Definitions
// =============================================================================
// All intrinsics are defined as static constants for zero-cost lookup.

/// Complete list of all intrinsics.
/// Sub-op bytes of every `TensorExtended` intrinsic reachable from
/// this registry (plain and WithMode strategies). The bytecode
/// decoder consults this set to round-trip those instructions as the
/// length-prefixed CARRIER — deriving it here kills the
/// hand-maintained gate-table drift that corrupted archive
/// round-trips whenever a strategy was re-pointed (T0193/T0219:
/// BroadcastToShape was missing from the hand table, so the archive
/// decode mis-split its operands and ate a byte of the following
/// instruction — mounted tensor_broadcast returned nil while a
/// locally-compiled wrapper worked).
pub fn tensor_carrier_sub_ops() -> &'static std::collections::HashSet<u8> {
    use std::sync::OnceLock;
    static SET: OnceLock<std::collections::HashSet<u8>> = OnceLock::new();
    SET.get_or_init(|| {
        let mut set = std::collections::HashSet::new();
        for intrinsic in ALL_INTRINSICS {
            match intrinsic.strategy {
                CodegenStrategy::TensorExtendedOpcode(op) => {
                    set.insert(op as u8);
                }
                CodegenStrategy::TensorExtendedOpcodeWithMode(op, _) => {
                    set.insert(op as u8);
                }
                _ => {}
            }
        }
        set
    })
}

/// Widths with registered VBC atomic storage operations.
pub fn supports_atomic_storage(bits: u32) -> bool {
    static WIDTHS: LazyLock<verum_common::Set<u32>> = LazyLock::new(|| ALL_INTRINSICS.iter().filter_map(|intrinsic| {
        match intrinsic.strategy {
            CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, bytes) => Some(u32::from(bytes) * 8),
            _ => None,
        }
    }).collect());
    WIDTHS.contains(&bits)
}

const fn declared_rmw(name: &'static str, op: crate::instruction::AtomicRmwOp, mlir: &'static str) -> Intrinsic {
    Intrinsic {
        name,
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DeclaredAtomicRmw(op)),
        mlir_op: Some(mlir),
        doc: "Atomic update of a declared scalar at its storage width, returning its previous value",
    }
}

static ALL_INTRINSICS: &[Intrinsic] = &[
    declared_rmw("atomicrmw_xchg", crate::instruction::AtomicRmwOp::Xchg, "llvm.atomicrmw xchg"),
    declared_rmw("atomicrmw_add", crate::instruction::AtomicRmwOp::Add, "llvm.atomicrmw add"),
    declared_rmw("atomicrmw_sub", crate::instruction::AtomicRmwOp::Sub, "llvm.atomicrmw sub"),
    declared_rmw("atomicrmw_and", crate::instruction::AtomicRmwOp::And, "llvm.atomicrmw and"),
    declared_rmw("atomicrmw_or", crate::instruction::AtomicRmwOp::Or, "llvm.atomicrmw or"),
    declared_rmw("atomicrmw_xor", crate::instruction::AtomicRmwOp::Xor, "llvm.atomicrmw xor"),
    declared_rmw("atomicrmw_max", crate::instruction::AtomicRmwOp::Max, "llvm.atomicrmw max"),
    declared_rmw("atomicrmw_min", crate::instruction::AtomicRmwOp::Min, "llvm.atomicrmw min"),
    declared_rmw("atomicrmw_umax", crate::instruction::AtomicRmwOp::UMax, "llvm.atomicrmw umax"),
    declared_rmw("atomicrmw_umin", crate::instruction::AtomicRmwOp::UMin, "llvm.atomicrmw umin"),
    declared_rmw("atomicrmw_nand", crate::instruction::AtomicRmwOp::Nand, "llvm.atomicrmw nand"),
    // =========================================================================
    // Memory Intrinsics
    // =========================================================================
    Intrinsic {
        name: "memcpy",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 3, // dst, src, len
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Memcpy),
        mlir_op: Some("llvm.intr.memcpy"),
        doc: "Copy non-overlapping memory regions",
    },
    Intrinsic {
        name: "memmove",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 3, // dst, src, len
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Memmove),
        mlir_op: Some("llvm.intr.memmove"),
        doc: "Copy potentially overlapping memory regions",
    },
    Intrinsic {
        name: "memset",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 3, // dst, val, len
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Memset),
        mlir_op: Some("llvm.intr.memset"),
        doc: "Fill memory with a byte value",
    },
    Intrinsic {
        name: "secure_zero",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 2, // dst, len
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SecureZero),
        // MLIR side currently reuses the memset op — when MLIR codegen
        // grows a volatile-memset surface (`llvm.intr.memset` carries
        // an `is_volatile` attribute on the LLVM dialect side, but
        // the upper MLIR types we emit don't expose it yet) we'll
        // route through that path. For now, the AOT (LLVM) path is
        // the security-critical one — GPU codegen never sees secret
        // bytes.
        mlir_op: Some("llvm.intr.memset"),
        doc: "Volatile memset(0) — survives -O3 DCE.  Use for wiping secret material before scope exit.",
    },
    Intrinsic {
        name: "memcmp",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Pure],
        param_count: 3, // lhs, rhs, len
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Memcmp),
        mlir_op: Some("llvm.intr.memcmp"),
        doc: "Compare memory regions",
    },
    Intrinsic {
        name: "ptr_read",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        // T0108: plain Deref cannot serve a RAW address — at Tier-0 an
        // int-tagged cell address is indistinguishable from an int value,
        // so handle_deref answered identity/bridge instead of reading
        // memory (measured: ptr_read over a StaticMutAddrSized cell
        // returned the TLS box object). The dedicated DerefRaw sub-op
        // carries the semantic in the instruction — same shape as the
        // volatile twins.
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrReadRaw),
        mlir_op: Some("llvm.load"),
        doc: "Read value from pointer",
    },
    Intrinsic {
        name: "ptr_read_unaligned",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrReadRaw),
        mlir_op: Some("llvm.load"),
        doc: "Read from a raw address with byte alignment",
    },
    Intrinsic {
        name: "ptr_read_volatile",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        // Dedicated sub-op (T0188): aliasing to plain ptr_read would
        // type-check but emit a NON-volatile LLVM load the optimizer may
        // elide/reorder — the lying-alias the task forbids. The AOT arm
        // sets the volatile flag; Tier-0 is the DerefRaw twin (the
        // interpreter executes every op, so the contract holds there by
        // construction — documented at the sub-op).
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrReadVolatile),
        mlir_op: Some("llvm.load"),
        doc: "Volatile read from pointer (never elided/reordered at AOT)",
    },
    Intrinsic {
        name: "ptr_write_volatile",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrWriteVolatile),
        mlir_op: Some("llvm.store"),
        doc: "Volatile write through pointer (never elided/reordered at AOT)",
    },
    Intrinsic {
        name: "intrinsic_ptr_read",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Deref),
        mlir_op: Some("llvm.load"),
        doc: "Read value from pointer (alias for ptr_read)",
    },
    Intrinsic {
        name: "ptr_write",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, value
        return_count: 0,
        // T0108: non-volatile raw write — see ptr_read above.
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrWriteRaw),
        mlir_op: Some("llvm.store"),
        doc: "Write value to pointer",
    },
    Intrinsic {
        name: "ptr_write_unaligned",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrWriteRaw),
        mlir_op: Some("llvm.store"),
        doc: "Transfer a value to a raw address with byte alignment",
    },
    Intrinsic {
        name: "intrinsic_ptr_write",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, value
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::DerefMut),
        mlir_op: Some("llvm.store"),
        doc: "Write value to pointer (alias for ptr_write)",
    },
    // === Volatile Memory Operations (MMIO support) ===
    Intrinsic {
        name: "volatile_copy",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileCopy),
        mlir_op: None,
        doc: "Copy overlapping native scalars with one volatile read and write per element",
    },
    Intrinsic {
        name: "volatile_set",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileSet),
        mlir_op: None,
        doc: "Fill native scalar storage with one volatile write per element",
    },
    Intrinsic {
        name: "volatile_load",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileLoad),
        mlir_op: Some("llvm.load volatile"),
        doc: "Volatile memory read - prevents compiler optimization/reordering",
    },
    Intrinsic {
        name: "intrinsic_volatile_load",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileLoad),
        mlir_op: Some("llvm.load volatile"),
        doc: "Volatile memory read (alias for volatile_load)",
    },
    Intrinsic {
        name: "volatile_store",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileStore),
        mlir_op: Some("llvm.store volatile"),
        doc: "Volatile memory write - prevents compiler optimization/reordering",
    },
    Intrinsic {
        name: "intrinsic_volatile_store",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileStore),
        mlir_op: Some("llvm.store volatile"),
        doc: "Volatile memory write (alias for volatile_store)",
    },
    Intrinsic {
        name: "volatile_load_acquire",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileLoadAcquire),
        mlir_op: Some("llvm.load acquire volatile"),
        doc: "Volatile memory read with acquire semantics",
    },
    Intrinsic {
        name: "volatile_store_release",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::VolatileStoreRelease),
        mlir_op: Some("llvm.store release volatile"),
        doc: "Volatile memory write with release semantics",
    },
    Intrinsic {
        name: "hardware_fence",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 1, // ordering
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HardwareFence),
        mlir_op: Some("llvm.fence"),
        doc: "Hardware memory barrier - prevents CPU reordering",
    },
    Intrinsic {
        name: "ptr_offset",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, count
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrOffset),
        mlir_op: Some("llvm.getelementptr"),
        doc: "Offset pointer by element count",
    },
    Intrinsic {
        name: "intrinsic_ptr_offset",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, count
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrOffset),
        mlir_op: Some("llvm.getelementptr"),
        doc: "Offset pointer by element count (alias for ptr_offset)",
    },
    Intrinsic {
        name: "ptr_offset_mut",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, count
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrOffset),
        mlir_op: Some("llvm.getelementptr"),
        doc: "Offset mutable pointer by element count",
    },
    // `ptr_add` / `ptr_sub` (the UNSIGNED-count spellings of ptr_offset,
    // declared in `core/intrinsics/memory.vr` Section 3) had NO entries —
    // every call fell into the declaration body's unresolved-@intrinsic
    // fallback and produced nil, which downstream atomic/deref consumers
    // saw as a null pointer (probe: `ptr_add(p, 1)` → nil → AtomicStore
    // NullPointer; atomic_load's lenient null path returned 0, making the
    // failure look like a wrong VALUE instead of a wrong POINTER).
    Intrinsic {
        name: "ptr_add",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, count
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrOffset),
        mlir_op: Some("llvm.getelementptr"),
        doc: "Add unsigned element count to pointer (ptr_offset spelling)",
    },
    Intrinsic {
        name: "ptr_sub",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, count
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrSubSeq),
        mlir_op: Some("llvm.getelementptr"),
        doc: "Subtract unsigned element count from pointer",
    },
    // Raw byte/word leaves (mem_raw.vr) — table-authoritative on BOTH
    // tiers.  Pre-entry these were interp-only name-dispatch: AOT lowered
    // the bodyless declaration stubs, so loads read 0 and stores no-op'd.
    Intrinsic {
        name: "load_byte",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RawLoadU8),
        mlir_op: None,
        doc: "Load one byte from a raw Int address",
    },
    Intrinsic {
        name: "store_byte",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RawStoreU8),
        mlir_op: None,
        doc: "Store one byte to a raw Int address",
    },
    Intrinsic {
        name: "load_i32",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RawLoadI32),
        mlir_op: None,
        doc: "Load an i32 (sign-extended) from a raw Int address",
    },
    Intrinsic {
        name: "store_i32",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RawStoreI32),
        mlir_op: None,
        doc: "Store the low 32 bits to a raw Int address",
    },
    Intrinsic {
        name: "load_i64",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RawLoadI64),
        mlir_op: None,
        doc: "Load an i64 from a raw Int address",
    },
    Intrinsic {
        name: "store_i64",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RawStoreI64),
        mlir_op: None,
        doc: "Store an i64 to a raw Int address",
    },
    // =========================================================================
    // Memory Lifecycle Intrinsics
    // =========================================================================
    Intrinsic {
        name: "retain_copy", category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic],
        param_count: 2, return_count: 1, strategy: CodegenStrategy::RetainCopy, mlir_op: None,
        doc: "Copy a shallow handle and atomically retain its explicit nonzero UInt32 counter. Unsafe: handle and counter must belong to the same live allocation and release contract.",
    },
    Intrinsic {
        name: "drop_in_place",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
        ],
        param_count: 1, // ptr
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DropInPlace),
        mlir_op: Some("verum.drop"),
        doc: "Run destructor for value at pointer",
    },
    Intrinsic {
        name: "intrinsic_drop_in_place",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
        ],
        param_count: 1, // ptr
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DropInPlace),
        mlir_op: Some("verum.drop"),
        doc: "Run destructor for value at pointer (alias for drop_in_place)",
    },
    Intrinsic {
        name: "forget",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Forget),
        mlir_op: None,
        doc: "Prevent value from being dropped",
    },
    Intrinsic {
        name: "intrinsic_forget",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Forget),
        mlir_op: None,
        doc: "Prevent value from being dropped (alias for forget)",
    },
    Intrinsic {
        name: "ptr_is_null",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrIsNull), // ptr == 0
        mlir_op: Some("llvm.icmp eq"),
        doc: "Check if pointer is null",
    },
    Intrinsic {
        name: "ptr_is_aligned_to",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, align
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrIsAlignedTo),
        mlir_op: None,
        doc: "Check if pointer is aligned to the given power-of-two alignment",
    },
    Intrinsic {
        name: "intrinsic_ptr_is_null",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 1, // ptr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrIsNull), // ptr == 0
        mlir_op: Some("llvm.icmp eq"),
        doc: "Check if pointer is null (alias for ptr_is_null)",
    },
    Intrinsic {
        name: "null_ptr",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::NullPtr), // load 0
        mlir_op: Some("llvm.mlir.null"),
        doc: "Get null pointer",
    },
    Intrinsic {
        name: "intrinsic_null_ptr",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::NullPtr), // load 0
        mlir_op: Some("llvm.mlir.null"),
        doc: "Get null pointer (alias for null_ptr)",
    },
    Intrinsic {
        name: "null_ptr_mut",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::NullPtr), // load 0
        mlir_op: Some("llvm.mlir.null"),
        doc: "Get null mutable pointer",
    },
    // =========================================================================
    // Slice Creation Intrinsics
    // =========================================================================
    Intrinsic {
        name: "slice_from_raw_parts",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2,  // ptr, len
        return_count: 1, // fat pointer (ptr, len)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MakeSlice { mutable: false }),
        mlir_op: Some("verum.slice.from_raw"),
        doc: "Create slice from raw parts",
    },
    Intrinsic {
        name: "slice_from_raw_parts_mut",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2, // ptr, len
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MakeSlice { mutable: true }),
        mlir_op: Some("verum.slice.from_raw_mut"),
        doc: "Create mutable slice from raw parts",
    },
    Intrinsic {
        name: "slice_len",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // slice
        return_count: 1, // len
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceLen),
        mlir_op: Some("verum.slice.len"),
        doc: "Get slice length from fat pointer",
    },
    Intrinsic {
        name: "slice_as_ptr",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // slice
        return_count: 1, // ptr
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceAsPtr),
        mlir_op: Some("verum.slice.as_ptr"),
        doc: "Get raw pointer from slice fat pointer",
    },
    Intrinsic {
        name: "slice_as_mut_ptr",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // slice
        return_count: 1, // ptr
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceAsPtr),
        mlir_op: Some("verum.slice.as_mut_ptr"),
        doc: "Get mutable raw pointer from slice fat pointer",
    },
    Intrinsic {
        name: "slice_get_unchecked",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,  // slice, idx
        return_count: 1, // &T
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceGetUnchecked),
        mlir_op: Some("verum.slice.get_unchecked"),
        doc: "Get element at index without bounds check",
    },
    Intrinsic {
        name: "slice_get_unchecked_mut",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,  // slice, idx
        return_count: 1, // &mut T
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceGetUnchecked),
        mlir_op: Some("verum.slice.get_unchecked_mut"),
        doc: "Get mutable element at index without bounds check",
    },
    Intrinsic {
        name: "slice_subslice",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,  // slice, start, end
        return_count: 1, // &[T]
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceSubslice),
        mlir_op: Some("verum.slice.subslice"),
        doc: "Create subslice from start to end",
    },
    Intrinsic {
        name: "slice_subslice_mut",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,  // slice, start, end
        return_count: 1, // &mut [T]
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceSubslice),
        mlir_op: Some("verum.slice.subslice_mut"),
        doc: "Create mutable subslice from start to end",
    },
    Intrinsic {
        name: "slice_split_at",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,  // slice, mid
        return_count: 2, // (&[T], &[T])
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceSplitAt),
        mlir_op: Some("verum.slice.split_at"),
        doc: "Split slice into two parts at index",
    },
    Intrinsic {
        name: "slice_split_at_mut",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,  // slice, mid
        return_count: 2, // (&mut [T], &mut [T])
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SliceSplitAt),
        mlir_op: Some("verum.slice.split_at_mut"),
        doc: "Split mutable slice into two parts at index",
    },
    // =========================================================================
    // Text Intrinsics
    // =========================================================================
    Intrinsic {
        name: "text_adopt_owned",
        category: IntrinsicCategory::Memory,
        hints: &[],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextAdoptOwned),
        mlir_op: Some("verum.text.adopt_owned"),
        doc: "Transfer an owned CBGR byte allocation into Text",
    },
    Intrinsic {
        name: "text_release_storage",
        category: IntrinsicCategory::Memory,
        hints: &[],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextReleaseStorage),
        mlir_op: Some("verum.text.release_storage"),
        doc: "Release Text contents, retaining its empty descriptor",
    },
    Intrinsic {
        name: "text_try_zero_owned",
        category: IntrinsicCategory::Memory,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextTryZeroOwned),
        mlir_op: Some("verum.text.try_zero_owned"),
        doc: "Volatile-zero the initialized bytes of owned Text, returning false for borrowed storage",
    },
    Intrinsic {
        name: "text_append_reserved",
        category: IntrinsicCategory::Memory,
        hints: &[],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextAppendReserved),
        mlir_op: Some("verum.text.append_reserved"),
        doc: "Append a borrowed Text to disjoint, exclusively owned reserved storage",
    },
    Intrinsic {
        name: "text_slice_checked",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextSliceChecked),
        mlir_op: Some("verum.text.slice_checked"),
        doc: "Slice a borrowed Text by checked UTF-8 byte bounds [start, end), returning an independent owned Text",
    },
    Intrinsic {
        name: "text_has_prefix",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextHasPrefix),
        mlir_op: Some("verum.text.has_prefix"),
        doc: "Check whether a borrowed Text starts with a borrowed prefix without intermediate byte-slice allocation",
    },
    Intrinsic {
        name: "text_has_suffix",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextHasSuffix),
        mlir_op: Some("verum.text.has_suffix"),
        doc: "Check whether a borrowed Text ends with a borrowed suffix without intermediate byte-slice allocation",
    },
    Intrinsic {
        name: "text_trim_checked",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextTrimChecked),
        mlir_op: Some("verum.text.trim_checked"),
        doc: "Trim whitespace from a borrowed Text (mode: 0=both, 1=start, 2=end), returning an independent owned Text",
    },
    Intrinsic {
        name: "text_split_checked",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextSplitChecked),
        mlir_op: Some("verum.text.split_checked"),
        doc: "Split a borrowed Text by a borrowed delimiter into an owned List<Text> without intermediate byte views",
    },
    Intrinsic {
        name: "text_fxhash",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextFxHash),
        mlir_op: Some("verum.text.fxhash"),
        doc: "Compute canonical FxHash (seed 0) over a borrowed Text without intermediate byte-slice or hasher allocation",
    },
    Intrinsic {
        name: "text_eq_checked",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextEqChecked),
        mlir_op: Some("verum.text.eq_checked"),
        doc: "Byte-exact equality between two borrowed Text values without intermediate byte-slice views",
    },
    Intrinsic {
        name: "text_cmp_checked",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextCmpChecked),
        mlir_op: Some("verum.text.cmp_checked"),
        doc: "Lexicographic unsigned byte comparison (-1, 0, or 1) between two borrowed Text values without intermediate byte-slice views",
    },
    Intrinsic {
        name: "bytes_find_byte",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 4,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::BytesFindByte),
        mlir_op: Some("verum.bytes.find_byte"),
        doc: "Search a checked byte subrange [start .. start + len] for needle, returning absolute index or -1",
    },
    Intrinsic {
        name: "bytes_cmp",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 6,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::BytesCmp),
        mlir_op: Some("verum.bytes.cmp"),
        doc: "Lexicographically compare two checked unsigned byte subranges, returning -1, 0, or 1",
    },
    Intrinsic {
        name: "text_copy",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Inline],
        param_count: 1,  // &Text
        return_count: 1, // Text
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextCopy),
        mlir_op: Some("verum.text.copy"),
        doc: "Copy a borrowed Text into an independent owned value",
    },
    Intrinsic {
        name: "text_parse_int",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // &Text
        return_count: 1, // Maybe<Int>
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextParseInt),
        mlir_op: Some("verum.text.parse_int"),
        doc: "Parse integer from text",
    },
    Intrinsic {
        name: "text_parse_float",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // &Text
        return_count: 1, // Maybe<Float>
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextParseFloat),
        mlir_op: Some("verum.text.parse_float"),
        doc: "Parse float from text",
    },
    Intrinsic {
        name: "int_to_text",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // Int
        return_count: 1, // Text
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::IntToText),
        mlir_op: Some("verum.text.from_int"),
        doc: "Convert integer to text",
    },
    Intrinsic {
        name: "float_to_text",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // Float
        return_count: 1, // Text
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FloatToText),
        mlir_op: Some("verum.text.from_float"),
        doc: "Convert float to text",
    },
    Intrinsic {
        name: "text_capacity",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextCapacity),
        mlir_op: Some("verum.text.capacity"),
        doc: "Read the byte capacity of a Text value",
    },
    Intrinsic {
        name: "text_byte_len",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,  // &Text
        return_count: 1, // Int
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextByteLen),
        mlir_op: Some("verum.text.byte_len"),
        doc: "Get byte length of Text",
    },
    Intrinsic {
        name: "text_as_bytes",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,  // &Text
        return_count: 1, // &[Byte]
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TextAsBytes),
        mlir_op: Some("verum.text.as_bytes"),
        doc: "Borrow Text as byte slice (handles all 3 representations: small-string, builder, heap-string)",
    },
    // =========================================================================
    // UTF-8 Intrinsics
    // =========================================================================
    Intrinsic {
        name: "utf8_decode_char",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,  // bytes, idx
        return_count: 1, // Char
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Utf8DecodeChar),
        mlir_op: Some("verum.utf8.decode_char"),
        doc: "Decode UTF-8 character from bytes",
    },
    Intrinsic {
        name: "utf8_decode_char_len",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 2,  // bytes, idx
        return_count: 2, // (Char, Int)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Utf8DecodeChar),
        mlir_op: Some("verum.utf8.decode_char_len"),
        doc: "Decode UTF-8 character and return length",
    },
    // =========================================================================
    // Uninitialized Memory Intrinsics
    // =========================================================================
    Intrinsic {
        name: "uninit",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InitMemory { zeroed: false },
        mlir_op: Some("llvm.alloca"),
        doc: "Create uninitialized memory",
    },
    Intrinsic {
        name: "zeroed",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InitMemory { zeroed: true },
        mlir_op: Some("llvm.alloca"),
        doc: "Create zeroed memory",
    },
    // =========================================================================
    // Heap Memory Allocation Intrinsics
    // =========================================================================
    Intrinsic {
        name: "heap_slot_init",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotInit),
        mlir_op: None,
        doc: "Move a language value into its vacant Heap allocation",
    },
    Intrinsic {
        name: "heap_slot_take",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotTake),
        mlir_op: None,
        doc: "Move the stored language value out of its Heap allocation",
    },
    Intrinsic {
        name: "heap_slot_drop",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotDrop),
        mlir_op: None,
        doc: "Destroy an initialized Heap value using its allocating declaration",
    },
    Intrinsic {
        name: "shared_slot_init",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SharedSlotInit),
        mlir_op: None,
        doc: "Initialize the counters and move a value into a fresh Shared allocation",
    },
    Intrinsic {
        name: "shared_slot_take",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SharedSlotTake),
        mlir_op: None,
        doc: "Take the uniquely claimed value from a Shared allocation",
    },
    Intrinsic {
        name: "shared_slot_drop",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SharedSlotDrop),
        mlir_op: None,
        doc: "Destroy the last strong Shared payload using its allocating declaration",
    },
    Intrinsic {
        name: "heap_slot_try_release_callable",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotTryReleaseCallable),
        mlir_op: None,
        doc: "Vacate an owned Heap function slot if it has no captures, preserving the stored function on refusal",
    },
    Intrinsic {
        name: "heap_slot_ref",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotBorrow { mutable: false }),
        mlir_op: None,
        doc: "Borrow the declared payload from its live Heap allocation",
    },
    Intrinsic {
        name: "heap_slot_mut",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotBorrow { mutable: true }),
        mlir_op: None,
        doc: "Mutably borrow the declared payload from its live Heap allocation",
    },
    Intrinsic {
        name: "list_storage_empty_like",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::MayTrap, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageEmptyLike),
        mlir_op: None,
        doc: "Allocate an empty List with the validated source's encoding and room for its initialized elements",
    },
    Intrinsic {
        name: "list_storage_stride",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageStride),
        mlir_op: None,
        doc: "Physical element width carried by a canonical List object",
    },
    Intrinsic {
        name: "deque_storage_ref",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageRef),
        mlir_op: None,
        doc: "Borrow an initialized ring slot for reading",
    },
    Intrinsic {
        name: "deque_storage_ref_mut",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageRefMut),
        mlir_op: None,
        doc: "Borrow an initialized ring slot for writing",
    },
    Intrinsic {
        name: "deque_storage_slice",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageSlice),
        mlir_op: None,
        doc: "Borrow a contiguous initialized run of ring slots for reading",
    },
    Intrinsic {
        name: "deque_storage_slice_mut",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageSliceMut),
        mlir_op: None,
        doc: "Borrow a contiguous initialized run of ring slots for writing",
    },
    Intrinsic {
        name: "deque_storage_take",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageTake),
        mlir_op: None,
        doc: "Move an initialized value out of a Deque slot",
    },
    Intrinsic {
        name: "deque_storage_write",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageWrite),
        mlir_op: None,
        doc: "Move an owned value into a vacant Deque slot",
    },
    Intrinsic {
        name: "deque_storage_resize",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect, IntrinsicHint::Generic, IntrinsicHint::Alloc],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DequeStorageResize),
        mlir_op: None,
        doc: "Transfer both live spans in logical order into the resized ring; failure preserves the original storage",
    },
    Intrinsic {
        name: "allocation_size_limit",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::IntegerConstant(verum_common::layout::MAX_ALLOCATION_SIZE as i64),
        mlir_op: Some("arith.constant"),
        doc: "Maximum byte count accepted by a single CBGR allocation",
    },
    Intrinsic {
        name: "list_storage_read",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageRead),
        mlir_op: None,
        doc: "Capacity-checked read using the exact List storage encoding",
    },
    Intrinsic {
        name: "list_storage_write",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageWrite),
        mlir_op: None,
        doc: "Capacity-checked write using the exact List storage encoding",
    },
    Intrinsic {
        name: "map_storage_init",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageInit),
        mlir_op: None,
        doc: "Initialize a vacant bucket of the exclusive Map with its full declared slot value",
    },
    Intrinsic {
        name: "map_storage_take",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageTake),
        mlir_op: None,
        doc: "Move an occupied bucket out of the exclusive Map and update its scalar control fields",
    },
    Intrinsic {
        name: "map_storage_clear_control",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageClearControl),
        mlir_op: None,
        doc: "Update only the scalar control fields (hash, psl) of a vacant Map bucket",
    },
    Intrinsic {
        name: "map_storage_probe_hash",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageProbeHash),
        mlir_op: None,
        doc: "Checked linear-probe hash scan over canonical Map storage returning next candidate probe distance or -1",
    },
    Intrinsic {
        name: "map_storage_probe_key",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 4,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageProbeKey),
        mlir_op: None,
        doc: "Checked linear-probe scan with built-in key equality returning bucket index >= 0, -1 on miss, or -(probed + 2) for user Eq",
    },
    Intrinsic {
        name: "map_storage_read_value",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageReadValue),
        mlir_op: None,
        doc: "Read a trivial bitwise-copyable value word directly from an occupied canonical Map bucket",
    },
    Intrinsic {
        name: "map_storage_replace_value",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MapStorageReplaceValue),
        mlir_op: None,
        doc: "Replace only the value field of an occupied canonical Map bucket in place and return the prior value",
    },
    Intrinsic {
        name: "list_storage_move",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 4,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageMove),
        mlir_op: None,
        doc: "Capacity-checked move using the exact List storage encoding",
    },
    Intrinsic {
        name: "list_storage_transfer",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Inline,
        ],
        param_count: 5,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageTransfer),
        mlir_op: None,
        doc: "Capacity- and stride-checked contiguous range transfer between two Lists",
    },
    Intrinsic {
        name: "list_storage_resize",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Generic,
            IntrinsicHint::Alloc,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ListStorageResize),
        mlir_op: None,
        doc: "Resize canonical owned storage; false leaves the owner unchanged",
    },
    Intrinsic {
        name: "alloc",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Alloc,
        ],
        param_count: 2,  // size, align
        return_count: 1, // ptr
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Alloc),
        mlir_op: Some("llvm.call @malloc"),
        doc: "Allocate heap memory",
    },
    Intrinsic {
        name: "alloc_zeroed",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Alloc,
        ],
        param_count: 2,  // size, align
        return_count: 1, // ptr
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::AllocZeroed),
        mlir_op: Some("llvm.call @calloc"),
        doc: "Allocate zeroed heap memory",
    },
    Intrinsic {
        name: "dealloc",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 3, // ptr, size, align
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Dealloc),
        mlir_op: Some("llvm.call @free"),
        doc: "Deallocate heap memory",
    },
    Intrinsic {
        name: "realloc",
        category: IntrinsicCategory::Memory,
        hints: &[
            IntrinsicHint::Unsafe,
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Alloc,
        ],
        param_count: 4,  // ptr, old_size, new_size, align
        return_count: 1, // ptr
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Realloc),
        mlir_op: Some("llvm.call @realloc"),
        doc: "Reallocate heap memory",
    },
    Intrinsic {
        name: "swap",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Generic],
        param_count: 2, // a, b
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Swap),
        mlir_op: Some("verum.swap"),
        doc: "Swap two values in place",
    },
    Intrinsic {
        name: "replace",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Generic],
        param_count: 2,  // dest, src
        return_count: 1, // old value
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Replace),
        mlir_op: Some("verum.replace"),
        doc: "Replace value and return old",
    },
    // =========================================================================
    // Atomic/Sync Intrinsics
    // =========================================================================
    Intrinsic {
        name: "spin_hint",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::Inline],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SpinHintSeq),
        mlir_op: Some("llvm.intr.x86.sse2.pause"),
        doc: "CPU spin hint for busy-waiting",
    },
    Intrinsic {
        name: "memory_fence",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 1, // ordering
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FenceSeq),
        mlir_op: Some("verum.atomic.fence"),
        doc: "Memory fence with specified ordering",
    },
    Intrinsic {
        name: "compiler_fence",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CompilerFenceSeq),
        mlir_op: Some("verum.atomic.fence"),
        doc: "Compiler fence (prevents reordering)",
    },
    // Atomic load intrinsics
    Intrinsic {
        name: "atomic_load_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 2, // ptr, ordering
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 1),
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load of u8",
    },
    Intrinsic {
        name: "atomic_load_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 2),
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load of u16",
    },
    Intrinsic {
        name: "atomic_load_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 4),
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load of u32",
    },
    Intrinsic {
        name: "atomic_load_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 8),
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load of u64",
    },
    Intrinsic {
        name: "atomic_load_int",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 8), // Int is 64-bit
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load of Int (alias for atomic_load_i64)",
    },
    Intrinsic {
        name: "atomic_load_ptr",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 8), // pointer size
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load of pointer",
    },
    // Atomic store intrinsics
    Intrinsic {
        name: "atomic_store_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3, // ptr, value, ordering
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 1),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store of u8",
    },
    Intrinsic {
        name: "atomic_store_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 2),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store of u16",
    },
    Intrinsic {
        name: "atomic_store_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 4),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store of u32",
    },
    Intrinsic {
        name: "atomic_store_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 8),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store of u64",
    },
    Intrinsic {
        name: "atomic_store_int",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 8), // Int is 64-bit
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store of Int (alias for atomic_store_i64)",
    },
    Intrinsic {
        name: "atomic_store_ptr",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 8),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store of pointer",
    },
    // Atomic CAS intrinsics
    Intrinsic {
        name: "atomic_cas_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,  // ptr, expected, desired, success_order, failure_order
        return_count: 2, // (old_value, success)
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 4),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for u32",
    },
    Intrinsic {
        name: "atomic_cas_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 8),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for u64",
    },
    Intrinsic {
        name: "atomic_cas_ptr",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::Generic,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 8),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for pointer",
    },
    // Atomic fetch operations (CAS loops)
    Intrinsic {
        name: "atomic_fetch_add_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3, // ptr, value, ordering
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAdd, 4),
        mlir_op: Some("llvm.atomicrmw add"),
        doc: "Atomic fetch-and-add for u32",
    },
    Intrinsic {
        name: "atomic_fetch_add_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAdd, 8),
        mlir_op: Some("llvm.atomicrmw add"),
        doc: "Atomic fetch-and-add for u64",
    },
    Intrinsic {
        name: "atomic_fetch_sub_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchSub, 4),
        mlir_op: Some("llvm.atomicrmw sub"),
        doc: "Atomic fetch-and-sub for u32",
    },
    Intrinsic {
        name: "atomic_fetch_sub_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchSub, 8),
        mlir_op: Some("llvm.atomicrmw sub"),
        doc: "Atomic fetch-and-sub for u64",
    },
    Intrinsic {
        name: "atomic_fetch_and_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAnd, 8),
        mlir_op: Some("llvm.atomicrmw and"),
        doc: "Atomic fetch-and-and for u64",
    },
    Intrinsic {
        name: "atomic_fetch_and_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAnd, 4),
        mlir_op: Some("llvm.atomicrmw and"),
        doc: "Atomic fetch-and-and for u32",
    },
    Intrinsic {
        name: "atomic_fetch_and_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAnd, 2),
        mlir_op: Some("llvm.atomicrmw and"),
        doc: "Atomic fetch-and-and for u16",
    },
    Intrinsic {
        name: "atomic_fetch_or_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchOr, 8),
        mlir_op: Some("llvm.atomicrmw or"),
        doc: "Atomic fetch-and-or for u64",
    },
    Intrinsic {
        name: "atomic_fetch_xor_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchXor, 8),
        mlir_op: Some("llvm.atomicrmw xor"),
        doc: "Atomic fetch-and-xor for u64",
    },
    // Additional atomic intrinsics for signed types and aliases
    Intrinsic {
        name: "atomic_load_i32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline, IntrinsicHint::SignedAtomicResult],
        param_count: 2, // ptr, ordering
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 4),
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load for signed i32",
    },
    Intrinsic {
        name: "atomic_store_i32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3, // ptr, value, ordering
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 4),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store for signed i32",
    },
    Intrinsic {
        name: "atomic_cas_i32",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::SignedAtomicResult,
        ],
        param_count: 5, // ptr, expected, desired, success_ordering, failure_ordering
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 4),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for signed i32",
    },
    Intrinsic {
        name: "atomic_compare_exchange_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 8),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-exchange for u64 (alias for atomic_cas_u64)",
    },
    Intrinsic {
        name: "atomic_compare_exchange_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 4),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-exchange for u32",
    },
    Intrinsic {
        name: "atomic_compare_exchange_i32",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::SignedAtomicResult,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 4),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-exchange for signed i32",
    },
    Intrinsic {
        name: "atomic_cmpxchg_ptr",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::Generic,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 8),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-exchange for pointer (alias for atomic_cas_ptr)",
    },
    Intrinsic {
        name: "atomic_cmpxchg_int",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,  // ptr, expected, desired, success_ordering, failure_ordering
        return_count: 2, // (old_value, success)
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 8), // Int is 64-bit
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-exchange for Int (alias for atomic_cas_i64)",
    },
    Intrinsic {
        name: "atomic_fetch_add_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3, // ptr, value, ordering
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAdd, 2),
        mlir_op: Some("llvm.atomicrmw add"),
        doc: "Atomic fetch-and-add for u16",
    },
    Intrinsic {
        name: "atomic_fetch_add_int",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3, // ptr, value, ordering
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAdd, 8),
        mlir_op: Some("llvm.atomicrmw add"),
        doc: "Atomic fetch-and-add for Int (i64)",
    },
    Intrinsic {
        name: "atomic_exchange_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3, // ptr, value, ordering
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, 4),
        mlir_op: Some("llvm.atomicrmw xchg"),
        doc: "Atomic exchange for u32",
    },
    Intrinsic {
        name: "atomic_exchange_u64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, 8),
        mlir_op: Some("llvm.atomicrmw xchg"),
        doc: "Atomic exchange for u64",
    },
    Intrinsic {
        name: "atomic_exchange_i32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline, IntrinsicHint::SignedAtomicResult],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, 4),
        mlir_op: Some("llvm.atomicrmw xchg"),
        doc: "Atomic exchange for signed i32",
    },
    // -----------------------------------------------------------------------
    // 64-bit signed atomics (#100, task #24)
    //

    // Closes the asymmetry where signed 64-bit code had to
    // round through `_u64` with `as UInt64` cast — the
    // bit-pattern survived but the static type information
    // was lost at every atomic operation. Same opcodes as
    // the unsigned variants (LLVM atomicrmw/load/store
    // doesn't care about signedness for add/sub/xchg/cas;
    // only max/min differ between signed and unsigned).
    // -----------------------------------------------------------------------
    Intrinsic {
        name: "atomic_load_i64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicLoad, 8),
        mlir_op: Some("llvm.load atomic"),
        doc: "Atomic load for signed i64",
    },
    Intrinsic {
        name: "atomic_store_i64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 8),
        mlir_op: Some("llvm.store atomic"),
        doc: "Atomic store for signed i64",
    },
    Intrinsic {
        name: "atomic_cas_i64",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 8),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for signed i64",
    },
    Intrinsic {
        name: "atomic_fetch_add_i64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAdd, 8),
        mlir_op: Some("llvm.atomicrmw add"),
        doc: "Atomic fetch-and-add for signed i64",
    },
    Intrinsic {
        name: "atomic_fetch_sub_i64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchSub, 8),
        mlir_op: Some("llvm.atomicrmw sub"),
        doc: "Atomic fetch-and-sub for signed i64",
    },
    Intrinsic {
        name: "atomic_exchange_i64",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, 8),
        mlir_op: Some("llvm.atomicrmw xchg"),
        doc: "Atomic exchange for signed i64",
    },
    // -----------------------------------------------------------------------
    // u8 atomic counters (#100, task #24)
    //

    // Enables race-hardening of single-byte counters such as
    // the CBGR slot-generation rotation in heap.vr's
    // free_block_xthread (currently uses non-atomic
    // load+store because no UInt8 atomic fetch_add was
    // available).
    // -----------------------------------------------------------------------
    Intrinsic {
        name: "atomic_fetch_add_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAdd, 1),
        mlir_op: Some("llvm.atomicrmw add"),
        doc: "Atomic fetch-and-add for u8",
    },
    Intrinsic {
        name: "atomic_fetch_sub_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchSub, 1),
        mlir_op: Some("llvm.atomicrmw sub"),
        doc: "Atomic fetch-and-sub for u8",
    },
    // -----------------------------------------------------------------------
    // u8 RMW closure (#100, task #34) — bitwise + xchg + cas.
    //

    // Closes the gap that core/sync/atomic.vr's AtomicU8
    // currently papers over with a u32-aligned CAS loop +
    // byte-masking emulation. That emulation is structurally
    // unsound in mixed-field layouts where the load_u32 reads
    // 3 neighbour-field bytes (concurrent neighbour writes
    // cause infinite retry + torn neighbour reads). Same
    // pattern as task #24's fetch_add_u8/sub_u8 closure.
    // -----------------------------------------------------------------------
    Intrinsic {
        name: "atomic_fetch_and_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchAnd, 1),
        mlir_op: Some("llvm.atomicrmw and"),
        doc: "Atomic fetch-and-and for u8",
    },
    Intrinsic {
        name: "atomic_fetch_or_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchOr, 1),
        mlir_op: Some("llvm.atomicrmw or"),
        doc: "Atomic fetch-and-or for u8",
    },
    Intrinsic {
        name: "atomic_fetch_xor_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchXor, 1),
        mlir_op: Some("llvm.atomicrmw xor"),
        doc: "Atomic fetch-and-xor for u8",
    },
    Intrinsic {
        name: "atomic_exchange_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, 1),
        mlir_op: Some("llvm.atomicrmw xchg"),
        doc: "Atomic exchange for u8",
    },
    Intrinsic {
        name: "atomic_cas_u8",
        category: IntrinsicCategory::Atomic,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 1),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for u8",
    },
    Intrinsic {
        name: "atomic_exchange_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicExchange, 2),
        mlir_op: Some("llvm.atomicrmw xchg"),
        doc: "Atomic exchange for u16",
    },
    Intrinsic {
        name: "atomic_fetch_or_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchOr, 2),
        mlir_op: Some("llvm.atomicrmw or"),
        doc: "Atomic fetch-and-or for u16",
    },
    Intrinsic {
        name: "atomic_cas_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline, IntrinsicHint::MultiReturn],
        param_count: 5,
        return_count: 2,
        strategy: CodegenStrategy::OpcodeWithSize(Opcode::AtomicCas, 2),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Atomic compare-and-swap for u16",
    },
    // -----------------------------------------------------------------------
    // Symmetric coverage closure: fetch_sub_u16, fetch_or_u32,
    // fetch_xor_u32 (each was missing the symmetric variant
    // even though the unsigned-add / u64 counterparts existed).
    // -----------------------------------------------------------------------
    Intrinsic {
        name: "atomic_fetch_sub_u16",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchSub, 2),
        mlir_op: Some("llvm.atomicrmw sub"),
        doc: "Atomic fetch-and-sub for u16",
    },
    Intrinsic {
        name: "atomic_fetch_or_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchOr, 4),
        mlir_op: Some("llvm.atomicrmw or"),
        doc: "Atomic fetch-and-or for u32",
    },
    Intrinsic {
        name: "atomic_fetch_xor_u32",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::AtomicFetchXor, 4),
        mlir_op: Some("llvm.atomicrmw xor"),
        doc: "Atomic fetch-and-xor for u32",
    },
    Intrinsic {
        name: "atomic_fence",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 1, // ordering
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FenceSeq),
        mlir_op: Some("verum.atomic.fence"),
        doc: "Atomic memory fence",
    },
    // =========================================================================
    // System Call Intrinsics
    // =========================================================================
    Intrinsic {
        name: "syscall0",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 1, // num
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 0),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 0 arguments",
    },
    Intrinsic {
        name: "syscall1",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 2, // num, a1
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 1),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 1 argument",
    },
    Intrinsic {
        name: "syscall2",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 2),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 2 arguments",
    },
    Intrinsic {
        name: "syscall3",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 4,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 3),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 3 arguments",
    },
    Intrinsic {
        name: "syscall4",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 5,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 4),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 4 arguments",
    },
    Intrinsic {
        name: "syscall5",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 6,
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 5),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 5 arguments",
    },
    Intrinsic {
        name: "syscall6",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 7, // num, a1-a6
        return_count: 1,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 6),
        mlir_op: Some("verum.sys.syscall"),
        doc: "Raw syscall with 6 arguments",
    },
    // =========================================================================
    // Descriptor readiness
    // =========================================================================
    Intrinsic {
        name: "io_wait_readable",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::IoWaitReadable),
        mlir_op: None,
        doc: "Wait for descriptor readability, returning 1 for ready, 0 for timeout or -1 for error",
    },
    Intrinsic {
        name: "io_wait_writable",
        category: IntrinsicCategory::Syscall,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::RequiresPermission],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::IoWaitWritable),
        mlir_op: None,
        doc: "Wait for descriptor writability, returning 1 for ready, 0 for timeout or -1 for error",
    },
    // =========================================================================
    // TLS Intrinsics
    // =========================================================================
    Intrinsic {
        name: "ctx_slot_get",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotGet),
        mlir_op: None,
        doc: "Read the visible context slot or zero",
    },
    Intrinsic {
        name: "ctx_slot_set",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotSet),
        mlir_op: None,
        doc: "Set a numeric context slot",
    },
    Intrinsic {
        name: "ctx_slot_present",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotPresent),
        mlir_op: None,
        doc: "Return one for a visible context binding, including a bound zero, and zero otherwise",
    },
    Intrinsic {
        name: "ctx_slot_bind",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotBind),
        mlir_op: None,
        doc: "Install an integer context value, returning zero on success and one for an invalid slot",
    },
    Intrinsic {
        name: "ctx_slot_get_pointer",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotGetPointer),
        mlir_op: None,
        doc: "Read the visible context pointer with its original access rights",
    },
    Intrinsic {
        name: "ctx_slot_set_pointer",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotSetPointer),
        mlir_op: None,
        doc: "Bind a raw pointer for the lifetime of the current context frame",
    },
    Intrinsic {
        name: "ctx_slot_clear",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextSlotClear),
        mlir_op: None,
        doc: "Clear a numeric context slot",
    },
    Intrinsic {
        name: "context_frame_push",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextFramePush),
        mlir_op: None,
        doc: "Fork the active context unless the frame limit is reached",
    },
    Intrinsic {
        name: "context_frame_pop",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ContextFramePop),
        mlir_op: None,
        doc: "Restore the enclosing context frame",
    },
    Intrinsic {
        name: "tls_get_base",
        category: IntrinsicCategory::Tls,
        hints: &[IntrinsicHint::Inline],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TlsGetBaseSeq), // slot 0 = base
        mlir_op: Some("llvm.read_register"),
        doc: "Get TLS base pointer",
    },
    Intrinsic {
        name: "tls_slot_get",
        category: IntrinsicCategory::Tls,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::Hot],
        param_count: 1, // slot
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TlsGetSeq),
        mlir_op: Some("llvm.load"),
        doc: "Get value from TLS slot (~2ns)",
    },
    Intrinsic {
        name: "tls_slot_set",
        category: IntrinsicCategory::Tls,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::Hot],
        param_count: 2, // slot, value
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TlsSetSeq),
        mlir_op: Some("llvm.store"),
        doc: "Set value in TLS slot",
    },
    Intrinsic {
        name: "tls_slot_clear",
        category: IntrinsicCategory::Tls,
        hints: &[IntrinsicHint::Inline],
        param_count: 1, // slot
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TlsClearSeq), // with null value
        mlir_op: Some("llvm.store"),
        doc: "Clear TLS slot (set to null)",
    },
    Intrinsic {
        name: "tls_slot_has",
        category: IntrinsicCategory::Tls,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::Hot],
        param_count: 1, // slot
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TlsHasSeq), // + null check
        mlir_op: Some("llvm.load"),
        doc: "Check if TLS slot is set",
    },
    Intrinsic {
        name: "tls_frame_push",
        category: IntrinsicCategory::Tls,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::PushContext),
        mlir_op: Some("verum.context.push"),
        doc: "Push TLS context frame",
    },
    Intrinsic {
        name: "tls_frame_pop",
        category: IntrinsicCategory::Tls,
        hints: &[],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::PopContext),
        mlir_op: Some("verum.context.pop"),
        doc: "Pop TLS context frame",
    },
    // =========================================================================
    // Bit Manipulation Intrinsics
    // =========================================================================
    Intrinsic {
        name: "clz",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Clz),
        mlir_op: Some("llvm.intr.ctlz"),
        doc: "Count leading zeros",
    },
    Intrinsic {
        name: "ctz",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Ctz),
        mlir_op: Some("llvm.intr.cttz"),
        doc: "Count trailing zeros",
    },
    Intrinsic {
        name: "ilog2",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Ilog2),
        mlir_op: None,
        doc: "Integer log base 2 (floor)",
    },
    Intrinsic {
        name: "popcnt",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Popcnt),
        mlir_op: Some("llvm.intr.ctpop"),
        doc: "Population count (count set bits)",
    },
    Intrinsic {
        name: "bswap",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bswap),
        mlir_op: Some("llvm.intr.bswap"),
        doc: "Byte swap (reverse byte order)",
    },
    Intrinsic {
        name: "bitreverse",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bitreverse),
        mlir_op: Some("llvm.intr.bitreverse"),
        doc: "Reverse bits",
    },
    Intrinsic {
        name: "byte_swap_bits",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ByteSwapBits),
        mlir_op: None,
        doc: "Reverse the bit order within each byte (byte positions unchanged)",
    },
    Intrinsic {
        name: "rotate_left",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2, // val, amount
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RotateLeft),
        mlir_op: Some("llvm.intr.fshl"),
        doc: "Rotate bits left",
    },
    Intrinsic {
        name: "rotate_right",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RotateRight),
        mlir_op: Some("llvm.intr.fshr"),
        doc: "Rotate bits right",
    },
    // Funnel shift left — 3-operand `(hi, lo, amount)`.  Distinct from
    // rotate_left because it takes TWO 64-bit source halves; the public
    // surface is `core/intrinsics/bitwise.vr::fshl<T>(a, b, c)`.  Maps
    // to LLVM's `llvm.fshl.i64` and the Tier-0 `FunnelShiftLeft` (0x57)
    // ArithSubOpcode dispatch.  Both width-generic `fshl` and
    // width-suffixed `fshl_u64` route to the same opcode.
    Intrinsic {
        name: "fshl",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Fshl),
        mlir_op: Some("llvm.intr.fshl"),
        doc: "Funnel shift left (3-operand)",
    },
    Intrinsic {
        name: "fshl_u64",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Fshl),
        mlir_op: Some("llvm.intr.fshl"),
        doc: "Funnel shift left (u64)",
    },
    Intrinsic {
        name: "fshr",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Fshr),
        mlir_op: Some("llvm.intr.fshr"),
        doc: "Funnel shift right (3-operand)",
    },
    Intrinsic {
        name: "fshr_u64",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Fshr),
        mlir_op: Some("llvm.intr.fshr"),
        doc: "Funnel shift right (u64)",
    },
    Intrinsic {
        name: "rotl",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2, // val, amount
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RotateLeft),
        mlir_op: Some("llvm.intr.fshl"),
        doc: "Rotate bits left (alias for rotate_left)",
    },
    Intrinsic {
        name: "rotr",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RotateRight),
        mlir_op: Some("llvm.intr.fshr"),
        doc: "Rotate bits right (alias for rotate_right)",
    },
    // Type-suffixed bit manipulation intrinsics (for direct string-based intrinsic calls)
    Intrinsic {
        name: "clz_u64",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Clz),
        mlir_op: Some("llvm.intr.ctlz"),
        doc: "Count leading zeros (u64)",
    },
    Intrinsic {
        name: "clz_u32",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ClzU32),
        mlir_op: Some("llvm.intr.ctlz"),
        doc: "Count leading zeros (u32, width-correct)",
    },
    Intrinsic {
        name: "ctz_u64",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Ctz),
        mlir_op: Some("llvm.intr.cttz"),
        doc: "Count trailing zeros (u64)",
    },
    Intrinsic {
        name: "ctz_u32",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CtzU32),
        mlir_op: Some("llvm.intr.cttz"),
        doc: "Count trailing zeros (u32, width-correct)",
    },
    Intrinsic {
        name: "popcnt_u64",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Popcnt),
        mlir_op: Some("llvm.intr.ctpop"),
        doc: "Population count (u64)",
    },
    Intrinsic {
        name: "popcnt_u32",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Popcnt),
        mlir_op: Some("llvm.intr.ctpop"),
        doc: "Population count (u32)",
    },
    Intrinsic {
        name: "bswap_u64",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bswap),
        mlir_op: Some("llvm.intr.bswap"),
        doc: "Byte swap (u64)",
    },
    Intrinsic {
        name: "bswap_u32",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bswap),
        mlir_op: Some("llvm.intr.bswap"),
        doc: "Byte swap (u32)",
    },
    Intrinsic {
        name: "bswap_u16",
        category: IntrinsicCategory::BitManip,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bswap),
        mlir_op: Some("llvm.intr.bswap"),
        doc: "Byte swap (u16)",
    },
    // =========================================================================
    // Overflow-Checked Arithmetic
    // =========================================================================
    Intrinsic {
        name: "add_overflow",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2, // (result, overflowed)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::OverflowingAdd),
        mlir_op: Some("llvm.intr.sadd.with.overflow"),
        doc: "Add with overflow check, returns (result, overflow_flag)",
    },
    Intrinsic {
        name: "sub_overflow",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::OverflowingSub),
        mlir_op: Some("llvm.intr.ssub.with.overflow"),
        doc: "Subtract with overflow check, returns (result, overflow_flag)",
    },
    Intrinsic {
        name: "mul_overflow",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::OverflowingMul),
        mlir_op: Some("llvm.intr.smul.with.overflow"),
        doc: "Multiply with overflow check, returns (result, overflow_flag)",
    },
    // --- `overflowing_*` aliases ---------------------------------------------
    // `core/intrinsics/arithmetic.vr` documents `overflowing_add` et al. as
    // returning the same `(result, overflow_flag)` tuple as `add_overflow`.
    // They previously had no registry entry, so `lookup_intrinsic` returned
    // None and `compile_intrinsic_call` emitted `LoadNil` (→ `nil` result).
    // Wire them to the identical InlineSequence strategy. (ARITH-MISSING-
    // INTRINSICS-1 §3.1)
    Intrinsic {
        name: "overflowing_add",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::OverflowingAdd),
        mlir_op: Some("llvm.intr.sadd.with.overflow"),
        doc: "Add returning (result, overflow_flag) — alias for add_overflow",
    },
    Intrinsic {
        name: "overflowing_sub",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::OverflowingSub),
        mlir_op: Some("llvm.intr.ssub.with.overflow"),
        doc: "Subtract returning (result, overflow_flag) — alias for sub_overflow",
    },
    Intrinsic {
        name: "overflowing_mul",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::OverflowingMul),
        mlir_op: Some("llvm.intr.smul.with.overflow"),
        doc: "Multiply returning (result, overflow_flag) — alias for mul_overflow",
    },
    // =========================================================================
    // Saturating Arithmetic
    // =========================================================================
    Intrinsic {
        name: "saturating_add",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::BoundedInteger(crate::instruction::BoundedIntegerOp::SaturatingAdd),
        mlir_op: Some("llvm.intr.sadd.sat"),
        doc: "Saturating add",
    },
    Intrinsic {
        name: "saturating_sub",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::BoundedInteger(crate::instruction::BoundedIntegerOp::SaturatingSub),
        mlir_op: Some("llvm.intr.ssub.sat"),
        doc: "Saturating subtract",
    },
    Intrinsic {
        name: "saturating_mul",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::BoundedInteger(crate::instruction::BoundedIntegerOp::SaturatingMul),
        mlir_op: None, // No direct LLVM intrinsic for saturating mul
        doc: "Saturating multiply",
    },
    // -------------------------------------------------------------------------
    // Saturating signed unary (#100, task #25)
    //

    // Closes the gap where core/intrinsics/arithmetic.vr declared
    // `saturating_neg<T>` / `saturating_abs<T>` (lines 257/260)
    // but the compiler had no lowering — calls would panic at
    // codegen. Both saturate `T::MIN` to `T::MAX`; the only
    // value where standard negate / abs would overflow.
    // -------------------------------------------------------------------------
    Intrinsic {
        name: "saturating_neg",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::SaturatingNeg),
        mlir_op: None, // No direct LLVM intrinsic; lowered as ssub_sat(0, x)
        doc: "Saturating signed negation (T::MIN → T::MAX)",
    },
    Intrinsic {
        name: "saturating_abs",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::SaturatingAbs),
        mlir_op: Some("llvm.intr.abs"), // with poison-on-overflow=false
        doc: "Saturating signed absolute value (|T::MIN| → T::MAX)",
    },
    // -------------------------------------------------------------------------
    // Checked unary signed (#100, task #25)
    //

    // checked_neg was declared at arithmetic.vr:127 but had no
    // compiler-side entry; checked_abs was missing entirely.
    // Both return Maybe<T>: Some(value) for the typical case,
    // None for the unique-overflow case (T::MIN for signed).
    // -------------------------------------------------------------------------
    Intrinsic {
        name: "checked_neg",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1, // returns Maybe<T> (single allocated value)
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::CheckedNeg),
        mlir_op: None,
        doc: "Checked signed negation, None on T::MIN",
    },
    Intrinsic {
        name: "checked_abs",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::CheckedAbs),
        mlir_op: None,
        doc: "Checked signed absolute value, None on T::MIN",
    },
    // =========================================================================
    // Wrapping Arithmetic
    // =========================================================================
    Intrinsic {
        name: "wrapping_add",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::AddI),
        mlir_op: Some("arith.addi"),
        doc: "Wrapping addition",
    },
    Intrinsic {
        name: "wrapping_sub",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::SubI),
        mlir_op: Some("arith.subi"),
        doc: "Wrapping subtraction",
    },
    Intrinsic {
        name: "wrapping_mul",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::MulI),
        mlir_op: Some("arith.muli"),
        doc: "Wrapping multiplication",
    },
    Intrinsic {
        name: "wrapping_neg",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::ConstEval,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NegI),
        mlir_op: Some("arith.negsi"),
        doc: "Wrapping negation",
    },
    Intrinsic {
        name: "wrapping_shl",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shl),
        mlir_op: Some("arith.shli"),
        doc: "Wrapping shift left",
    },
    Intrinsic {
        name: "wrapping_shr",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shr),
        mlir_op: Some("arith.shrsi"),
        doc: "Wrapping shift right",
    },
    Intrinsic {
        name: "fxhash_bytes",
        category: IntrinsicCategory::Wrapping,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::FxHashBytes),
        mlir_op: None,
        doc: "Fold bytes in slice order into the supplied 64-bit FxHash state",
    },
    // --- wrapping div / rem / abs (ARITH-MISSING-INTRINSICS-1 §3.2) ----------
    // Width-aware ArithExtended ops: panic on `b == 0`, but `T::MIN / -1`
    // wraps to `T::MIN` and `T::MIN % -1` wraps to `0` (modular, no trap).
    Intrinsic {
        name: "wrapping_div",
        category: IntrinsicCategory::Wrapping,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline, IntrinsicHint::Generic],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::WrappingDiv),
        mlir_op: None,
        doc: "Wrapping division (T::MIN / -1 wraps to T::MIN)",
    },
    Intrinsic {
        name: "wrapping_rem",
        category: IntrinsicCategory::Wrapping,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline, IntrinsicHint::Generic],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::WrappingRem),
        mlir_op: None,
        doc: "Wrapping remainder (T::MIN % -1 wraps to 0)",
    },
    Intrinsic {
        name: "wrapping_abs",
        category: IntrinsicCategory::Wrapping,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline, IntrinsicHint::Generic],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::WrappingAbs),
        mlir_op: None,
        doc: "Wrapping absolute value (T::MIN wraps to T::MIN)",
    },
    // =========================================================================
    // Type-Specific Wrapping Arithmetic
    // =========================================================================
    // UInt8 wrapping
    Intrinsic {
        name: "wrapping_add_u8",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingAdd, 8, false),
        mlir_op: Some("arith.addi"),
        doc: "Wrapping addition for UInt8",
    },
    Intrinsic {
        name: "wrapping_sub_u8",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingSub, 8, false),
        mlir_op: Some("arith.subi"),
        doc: "Wrapping subtraction for UInt8",
    },
    Intrinsic {
        name: "wrapping_mul_u8",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingMul, 8, false),
        mlir_op: Some("arith.muli"),
        doc: "Wrapping multiplication for UInt8",
    },
    // Int8 wrapping
    Intrinsic {
        name: "wrapping_add_i8",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingAdd, 8, true),
        mlir_op: Some("arith.addi"),
        doc: "Wrapping addition for Int8",
    },
    Intrinsic {
        name: "wrapping_sub_i8",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingSub, 8, true),
        mlir_op: Some("arith.subi"),
        doc: "Wrapping subtraction for Int8",
    },
    Intrinsic {
        name: "wrapping_neg_i8",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingNeg, 8, true),
        mlir_op: Some("arith.negsi"),
        doc: "Wrapping negation for Int8",
    },
    // UInt16 wrapping
    Intrinsic {
        name: "wrapping_add_u16",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingAdd, 16, false),
        mlir_op: Some("arith.addi"),
        doc: "Wrapping addition for UInt16",
    },
    Intrinsic {
        name: "wrapping_sub_u16",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingSub, 16, false),
        mlir_op: Some("arith.subi"),
        doc: "Wrapping subtraction for UInt16",
    },
    // UInt32 wrapping
    Intrinsic {
        name: "wrapping_add_u32",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingAdd, 32, false),
        mlir_op: Some("arith.addi"),
        doc: "Wrapping addition for UInt32",
    },
    Intrinsic {
        name: "wrapping_sub_u32",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingSub, 32, false),
        mlir_op: Some("arith.subi"),
        doc: "Wrapping subtraction for UInt32",
    },
    Intrinsic {
        name: "wrapping_shl_u32",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingShl, 32, false),
        mlir_op: Some("arith.shli"),
        doc: "Wrapping shift left for UInt32",
    },
    Intrinsic {
        name: "wrapping_shr_u32",
        category: IntrinsicCategory::Wrapping,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::WrappingOpcode(ArithSubOpcode::WrappingShr, 32, false),
        mlir_op: Some("arith.shrui"),
        doc: "Wrapping shift right for UInt32",
    },
    // Type-Specific Saturating Arithmetic
    // UInt8 saturating
    Intrinsic {
        name: "saturating_add_u8",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 8, false),
        mlir_op: None,
        doc: "Saturating addition for UInt8",
    },
    Intrinsic {
        name: "saturating_sub_u8",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingSub, 8, false),
        mlir_op: None,
        doc: "Saturating subtraction for UInt8",
    },
    Intrinsic {
        name: "saturating_mul_u8",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingMul, 8, false),
        mlir_op: None,
        doc: "Saturating multiplication for UInt8",
    },
    // Int8 saturating
    Intrinsic {
        name: "saturating_add_i8",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 8, true),
        mlir_op: None,
        doc: "Saturating addition for Int8",
    },
    Intrinsic {
        name: "saturating_sub_i8",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingSub, 8, true),
        mlir_op: None,
        doc: "Saturating subtraction for Int8",
    },
    Intrinsic {
        name: "saturating_mul_i8",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingMul, 8, true),
        mlir_op: None,
        doc: "Saturating multiplication for Int8",
    },
    // UInt16 saturating
    Intrinsic {
        name: "saturating_add_u16",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 16, false),
        mlir_op: None,
        doc: "Saturating addition for UInt16",
    },
    Intrinsic {
        name: "saturating_sub_u16",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingSub, 16, false),
        mlir_op: None,
        doc: "Saturating subtraction for UInt16",
    },
    Intrinsic {
        name: "saturating_mul_u16",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingMul, 16, false),
        mlir_op: None,
        doc: "Saturating multiplication for UInt16",
    },
    // Int16 saturating
    Intrinsic {
        name: "saturating_add_i16",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 16, true),
        mlir_op: None,
        doc: "Saturating addition for Int16",
    },
    Intrinsic {
        name: "saturating_sub_i16",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingSub, 16, true),
        mlir_op: None,
        doc: "Saturating subtraction for Int16",
    },
    Intrinsic {
        name: "saturating_mul_i16",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingMul, 16, true),
        mlir_op: None,
        doc: "Saturating multiplication for Int16",
    },
    // UInt32 saturating
    Intrinsic {
        name: "saturating_add_u32",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 32, false),
        mlir_op: None,
        doc: "Saturating addition for UInt32",
    },
    Intrinsic {
        name: "saturating_sub_u32",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingSub, 32, false),
        mlir_op: None,
        doc: "Saturating subtraction for UInt32",
    },
    Intrinsic {
        name: "saturating_mul_u32",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingMul, 32, false),
        mlir_op: None,
        doc: "Saturating multiplication for UInt32",
    },
    // Int32 saturating
    Intrinsic {
        name: "saturating_add_i32",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 32, true),
        mlir_op: None,
        doc: "Saturating addition for Int32",
    },
    Intrinsic {
        name: "saturating_sub_i32",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingSub, 32, true),
        mlir_op: None,
        doc: "Saturating subtraction for Int32",
    },
    Intrinsic {
        name: "saturating_mul_i32",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingMul, 32, true),
        mlir_op: None,
        doc: "Saturating multiplication for Int32",
    },
    // UInt64 and Int64 saturating (64-bit)
    Intrinsic {
        name: "saturating_add_u64",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 64, false),
        mlir_op: None,
        doc: "Saturating addition for UInt64",
    },
    Intrinsic {
        name: "saturating_add_i64",
        category: IntrinsicCategory::Saturating,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::ConstEval,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::SaturatingOpcode(ArithSubOpcode::SaturatingAdd, 64, true),
        mlir_op: None,
        doc: "Saturating addition for Int64",
    },
    // =========================================================================
    // Float Math Intrinsics
    // =========================================================================
    // NOTE: sqrt_f64, sin_f64, cos_f64, tan_f64, asin_f64, acos_f64, atan_f64, atan2_f64,
    // exp_f64, log_f64, log10_f64 are defined with ConstEval hints in Float Math Intrinsics section
    Intrinsic {
        name: "pow_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2, // base, exp
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::PowF64),
        mlir_op: Some("math.powf"),
        doc: "Power",
    },
    Intrinsic {
        name: "floor_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FloorF64),
        mlir_op: Some("math.floor"),
        doc: "Floor (round down) - returns Float",
    },
    Intrinsic {
        name: "ceil_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CeilF64),
        mlir_op: Some("math.ceil"),
        doc: "Ceiling (round up) - returns Float",
    },
    Intrinsic {
        name: "round_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::RoundF64),
        mlir_op: Some("math.round"),
        doc: "Round to nearest",
    },
    Intrinsic {
        // Round to nearest integer, ties to even. Backs roundeven / rint /
        // nearbyint (all ties-to-even in the default rounding mode).
        name: "roundeven_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::RoundEvenF64),
        mlir_op: Some("math.roundeven"),
        doc: "Round to nearest integer, ties to even",
    },
    Intrinsic {
        name: "abs_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::AbsF),
        mlir_op: Some("math.absf"),
        doc: "Absolute value",
    },
    // =========================================================================
    // Control Flow Intrinsics
    // =========================================================================
    Intrinsic {
        name: "panic",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::MayTrap],
        param_count: 1,  // message
        return_count: 0, // ! (never returns)
        strategy: CodegenStrategy::DirectOpcode(Opcode::Panic),
        mlir_op: Some("verum.trap"),
        doc: "Trigger panic with message",
    },
    Intrinsic {
        name: "panic_impl",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::MayTrap],
        param_count: 4,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PanicAt),
        mlir_op: Some("verum.panic_at"),
        doc: "Raise a panic with its message, source file, line and column",
    },
    Intrinsic {
        name: "trap",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::MayTrap],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(crate::instruction::ExtendedSubOpcode::Trap),
        mlir_op: Some("llvm.trap"),
        doc: "Stop execution immediately without unwinding",
    },
    Intrinsic {
        name: "debugtrap",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::MayTrap],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(crate::instruction::ExtendedSubOpcode::DebugTrap),
        mlir_op: Some("llvm.debugtrap"),
        doc: "Break into a debugger",
    },
    Intrinsic {
        name: "assume",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(crate::instruction::ExtendedSubOpcode::Assume),
        mlir_op: Some("llvm.assume"),
        doc: "Require a true condition at this point",
    },
    Intrinsic {
        name: "prefetch_read",
        category: IntrinsicCategory::Control,
        hints: &[],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(crate::instruction::ExtendedSubOpcode::PrefetchRead),
        mlir_op: Some("llvm.prefetch"),
        doc: "Hint a future data read",
    },
    Intrinsic {
        name: "prefetch_write",
        category: IntrinsicCategory::Control,
        hints: &[],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(crate::instruction::ExtendedSubOpcode::PrefetchWrite),
        mlir_op: Some("llvm.prefetch"),
        doc: "Hint a future data write",
    },
    Intrinsic {
        name: "nop",
        category: IntrinsicCategory::Control,
        hints: &[],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Nop),
        mlir_op: None,
        doc: "No operation",
    },
    Intrinsic {
        name: "unreachable",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Unreachable),
        mlir_op: Some("llvm.unreachable"),
        doc: "Mark code as unreachable",
    },
    Intrinsic {
        name: "unreachable_unchecked",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::Unsafe],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Unreachable),
        mlir_op: Some("llvm.unreachable"),
        doc: "Unreachable (UB if reached)",
    },
    Intrinsic {
        name: "abort",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::MayTrap],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Unreachable),
        mlir_op: Some("llvm.trap"),
        doc: "Abort immediately",
    },
    // First-class process termination — the divergent control-flow
    // primitive symmetric with `panic` and `unreachable`. Reached via
    // the `@intrinsic("verum.process.exit")` declaration on
    // `core.base.panic::exit_process`. Lowers to `Opcode::Extended`
    // sub-op `ProcessExit` (0x10) under both Tier 0 (interpreter calls
    // `std::process::exit`) and Tier 1 (LLVM emits a real C-level
    // `_exit` with `noreturn`).
    Intrinsic {
        name: "verum.process.exit",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold, IntrinsicHint::MayTrap],
        param_count: 1,  // exit code
        return_count: 0, // ! (never returns)
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ProcessExit,
        ),
        mlir_op: Some("verum.process.exit"),
        doc: "Terminate the process with the given exit code",
    },
    Intrinsic {
        name: "verum.io.write_stderr",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::IoEffect],
        param_count: 1,  // s: &Text
        return_count: 0, // Unit
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::WriteStderr,
        ),
        mlir_op: Some("verum.io.write_stderr"),
        doc: "Write a Text string to stderr",
    },
    // ========================================================================
    // Embedded scripting engine (`core.script`) — Extended sub-ops 0x20-0x2F.
    // All dispatch to `interpreter::dispatch_table::handlers::script_runtime`,
    // which drives an in-process `ScriptEngine` (a thin wrapper over the VBC
    // interpreter). Interpreter-tier only for now: the AOT/MLIR lowering of
    // `ExtendedSubOp` returns None, so a stripped AOT binary degrades to
    // "source compilation unavailable" rather than mis-lowering.
    // ========================================================================
    Intrinsic {
        name: "script_engine_new",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // RawScriptEngine handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineNew,
        ),
        mlir_op: None,
        doc: "Create a new embedded script engine",
    },
    Intrinsic {
        name: "script_engine_free",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // engine handle
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineFree,
        ),
        mlir_op: None,
        doc: "Destroy an embedded script engine",
    },
    Intrinsic {
        name: "script_engine_eval",
        category: IntrinsicCategory::Scripting,
        hints: &[
            IntrinsicHint::Alloc,
            IntrinsicHint::SideEffect,
            IntrinsicHint::IoEffect,
            IntrinsicHint::MayTrap,
        ],
        param_count: 2, // engine, source: Text
        return_count: 1, // RawScriptOutcome handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineEval,
        ),
        mlir_op: None,
        doc: "Compile and run a Verum source string on an engine",
    },
    Intrinsic {
        name: "script_engine_call",
        category: IntrinsicCategory::Scripting,
        hints: &[
            IntrinsicHint::Alloc,
            IntrinsicHint::SideEffect,
            IntrinsicHint::IoEffect,
            IntrinsicHint::MayTrap,
        ],
        param_count: 3, // engine, source: Text, fn_name: Text
        return_count: 1, // RawScriptOutcome handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineCall,
        ),
        mlir_op: None,
        doc: "Compile source and run a named entry (not main) on an engine",
    },
    Intrinsic {
        name: "script_engine_call_args",
        category: IntrinsicCategory::Scripting,
        hints: &[
            IntrinsicHint::Alloc,
            IntrinsicHint::SideEffect,
            IntrinsicHint::IoEffect,
            IntrinsicHint::MayTrap,
        ],
        param_count: 4, // engine, source, fn_name, args: List
        return_count: 1, // RawScriptOutcome handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineCallArgs,
        ),
        mlir_op: None,
        doc: "Compile source and run a named entry with positional list args",
    },
    Intrinsic {
        name: "script_engine_link2",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect, IntrinsicHint::MayTrap],
        param_count: 3, // engine, source_a, source_b
        return_count: 1, // RawScriptSession handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineLink2,
        ),
        mlir_op: None,
        doc: "Merge two scripts into a persistent session (zero-copy interop)",
    },
    Intrinsic {
        name: "script_engine_link",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect, IntrinsicHint::MayTrap],
        param_count: 2, // engine, sources: List<Text>
        return_count: 1, // RawScriptSession handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineLink,
        ),
        mlir_op: None,
        doc: "Merge N scripts (a source list) into a persistent session",
    },
    Intrinsic {
        name: "script_engine_stdout",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1, // engine
        return_count: 1, // Text
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineStdout,
        ),
        mlir_op: None,
        doc: "Host: stdout captured during the engine's most recent run",
    },
    Intrinsic {
        name: "script_engine_last_error",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1, // engine
        return_count: 1, // Text
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineLastError,
        ),
        mlir_op: None,
        doc: "Host: message of the engine's most recent link/link2 failure",
    },
    Intrinsic {
        name: "script_engine_last_error_kind",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,  // engine
        return_count: 1, // Int
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineLastErrorKind,
        ),
        mlir_op: None,
        doc: "Host: numeric kind of the engine's most recent failure",
    },
    Intrinsic {
        name: "script_session_call",
        category: IntrinsicCategory::Scripting,
        hints: &[
            IntrinsicHint::Alloc,
            IntrinsicHint::SideEffect,
            IntrinsicHint::IoEffect,
            IntrinsicHint::MayTrap,
        ],
        param_count: 2, // session, fn_name
        return_count: 1, // RawScriptOutcome handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSessionCall,
        ),
        mlir_op: None,
        doc: "Run a named function on a persistent session (shared heap)",
    },
    Intrinsic {
        name: "script_session_free",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // session
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSessionFree,
        ),
        mlir_op: None,
        doc: "Free a persistent session handle",
    },
    Intrinsic {
        name: "script_outcome_is_ok",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // outcome handle
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeIsOk,
        ),
        mlir_op: None,
        doc: "Whether a script outcome succeeded",
    },
    Intrinsic {
        name: "script_outcome_kind",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeKind,
        ),
        mlir_op: None,
        doc: "Dynamic-kind tag of a script outcome's value",
    },
    Intrinsic {
        name: "script_outcome_as_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeAsInt,
        ),
        mlir_op: None,
        doc: "A script outcome's value as Int",
    },
    Intrinsic {
        name: "script_outcome_as_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeAsFloat,
        ),
        mlir_op: None,
        doc: "A script outcome's value as Float",
    },
    Intrinsic {
        name: "script_outcome_as_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeAsBool,
        ),
        mlir_op: None,
        doc: "A script outcome's value as Bool",
    },
    Intrinsic {
        name: "script_outcome_free",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeFree,
        ),
        mlir_op: None,
        doc: "Destroy a script outcome",
    },
    Intrinsic {
        name: "script_outcome_as_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1, // host Text
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeAsText,
        ),
        mlir_op: None,
        doc: "A script outcome's value as Text",
    },
    Intrinsic {
        name: "script_outcome_error",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1, // host Text
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeError,
        ),
        mlir_op: None,
        doc: "A script outcome's error message as Text",
    },
    Intrinsic {
        name: "script_outcome_stdout",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1, // host Text
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeStdout,
        ),
        mlir_op: None,
        doc: "A script outcome's captured stdout as Text",
    },
    Intrinsic {
        name: "script_engine_new_sandboxed",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 3, // memory_limit, instruction_limit, time_limit_ms
        return_count: 1, // RawScriptEngine handle
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineNewSandboxed,
        ),
        mlir_op: None,
        doc: "Create a sandboxed script engine with resource limits",
    },
    Intrinsic {
        name: "script_engine_set_global_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // engine, name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineSetGlobalInt,
        ),
        mlir_op: None,
        doc: "Host: set an Int global on a script engine",
    },
    Intrinsic {
        name: "script_engine_set_global_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // engine, name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineSetGlobalText,
        ),
        mlir_op: None,
        doc: "Host: set a Text global on a script engine",
    },
    Intrinsic {
        name: "script_engine_set_global_value",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // engine, name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineSetGlobalValue,
        ),
        mlir_op: None,
        doc: "Host: set any value (List/Map/nested/scalar) as a script global",
    },
    Intrinsic {
        name: "script_global_kind",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalKind,
        ),
        mlir_op: None,
        doc: "Script: dynamic-kind tag of a host global",
    },
    Intrinsic {
        name: "script_global_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalInt,
        ),
        mlir_op: None,
        doc: "Script: read a host global as Int",
    },
    Intrinsic {
        name: "script_global_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalText,
        ),
        mlir_op: None,
        doc: "Script: read a host global as Text",
    },
    Intrinsic {
        name: "script_engine_register",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // engine, name, fn
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineRegister,
        ),
        mlir_op: None,
        doc: "Host: register a fn(Int)->Int callback on a script engine",
    },
    Intrinsic {
        name: "script_host_call_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // name, arg
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptHostCallInt,
        ),
        mlir_op: None,
        doc: "Script: call a host-registered Int->Int function by name",
    },
    Intrinsic {
        name: "script_world_new",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // RawScriptWorld
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptWorldNew,
        ),
        mlir_op: None,
        doc: "Create a persistent shared world for zero-copy script interop",
    },
    Intrinsic {
        name: "script_world_eval",
        category: IntrinsicCategory::Scripting,
        hints: &[
            IntrinsicHint::Alloc,
            IntrinsicHint::SideEffect,
            IntrinsicHint::IoEffect,
            IntrinsicHint::MayTrap,
        ],
        param_count: 2, // world, source
        return_count: 1, // RawScriptOutcome
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptWorldEval,
        ),
        mlir_op: None,
        doc: "Run a script on a world's persistent interpreter (shared heap)",
    },
    Intrinsic {
        name: "script_world_free",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptWorldFree,
        ),
        mlir_op: None,
        doc: "Destroy a shared world",
    },
    Intrinsic {
        name: "script_set_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSetInt,
        ),
        mlir_op: None,
        doc: "Script: write an Int into the shared-global table",
    },
    Intrinsic {
        name: "script_global_list",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalList,
        ),
        mlir_op: None,
        doc: "Host: read a host global as a List (reconstructed on the script heap)",
    },
    Intrinsic {
        name: "script_global_map",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalMap,
        ),
        mlir_op: None,
        doc: "Host: read a host global as a Map (reconstructed on the script heap)",
    },
    Intrinsic {
        name: "script_set_list",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSetList,
        ),
        mlir_op: None,
        doc: "Script: share a List into the world/host table",
    },
    Intrinsic {
        name: "script_set_map",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSetMap,
        ),
        mlir_op: None,
        doc: "Script: share a Map into the world/host table",
    },
    Intrinsic {
        name: "script_set_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSetText,
        ),
        mlir_op: None,
        doc: "Script: write a Text into the shared-global table",
    },
    Intrinsic {
        name: "script_engine_set_global_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // engine, name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineSetGlobalBool,
        ),
        mlir_op: None,
        doc: "Host: set a Bool global on a script engine",
    },
    Intrinsic {
        name: "script_engine_set_global_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // engine, name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptEngineSetGlobalFloat,
        ),
        mlir_op: None,
        doc: "Host: set a Float global on a script engine",
    },
    Intrinsic {
        name: "script_global_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalBool,
        ),
        mlir_op: None,
        doc: "Script: read a host global as Bool",
    },
    Intrinsic {
        name: "script_global_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptGlobalFloat,
        ),
        mlir_op: None,
        doc: "Script: read a host global as Float",
    },
    Intrinsic {
        name: "script_set_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSetBool,
        ),
        mlir_op: None,
        doc: "Script: write a Bool into the shared-global table",
    },
    Intrinsic {
        name: "script_set_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // name, value
        return_count: 0,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptSetFloat,
        ),
        mlir_op: None,
        doc: "Script: write a Float into the shared-global table",
    },
    Intrinsic {
        name: "script_outcome_list_len",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // outcome
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListLen,
        ),
        mlir_op: None,
        doc: "Host: element count of a List outcome value",
    },
    Intrinsic {
        name: "script_outcome_list_elem_kind",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListElemKind,
        ),
        mlir_op: None,
        doc: "Host: kind tag of List element i",
    },
    Intrinsic {
        name: "script_outcome_list_elem_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListElemInt,
        ),
        mlir_op: None,
        doc: "Host: List element i as Int",
    },
    Intrinsic {
        name: "script_outcome_list_elem_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListElemFloat,
        ),
        mlir_op: None,
        doc: "Host: List element i as Float",
    },
    Intrinsic {
        name: "script_outcome_list_elem_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListElemBool,
        ),
        mlir_op: None,
        doc: "Host: List element i as Bool",
    },
    Intrinsic {
        name: "script_outcome_list_elem_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListElemText,
        ),
        mlir_op: None,
        doc: "Host: List element i as Text",
    },
    Intrinsic {
        name: "script_outcome_map_len",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // outcome
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapLen,
        ),
        mlir_op: None,
        doc: "Host: entry count of a Map outcome value",
    },
    Intrinsic {
        name: "script_outcome_map_key_kind",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapKeyKind,
        ),
        mlir_op: None,
        doc: "Host: kind tag of Map entry i's key",
    },
    Intrinsic {
        name: "script_outcome_map_key_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapKeyInt,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's key as Int",
    },
    Intrinsic {
        name: "script_outcome_map_key_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapKeyFloat,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's key as Float",
    },
    Intrinsic {
        name: "script_outcome_map_key_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapKeyBool,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's key as Bool",
    },
    Intrinsic {
        name: "script_outcome_map_key_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapKeyText,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's key as Text",
    },
    Intrinsic {
        name: "script_outcome_map_value_kind",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapValueKind,
        ),
        mlir_op: None,
        doc: "Host: kind tag of Map entry i's value",
    },
    Intrinsic {
        name: "script_outcome_map_value_int",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapValueInt,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's value as Int",
    },
    Intrinsic {
        name: "script_outcome_map_value_float",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapValueFloat,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's value as Float",
    },
    Intrinsic {
        name: "script_outcome_map_value_bool",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapValueBool,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's value as Bool",
    },
    Intrinsic {
        name: "script_outcome_map_value_text",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapValueText,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's value as Text",
    },
    Intrinsic {
        name: "script_outcome_list_elem_sub",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // outcome, idx
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeListElemSub,
        ),
        mlir_op: None,
        doc: "Host: List element i as a sub-outcome handle (nested marshaling)",
    },
    Intrinsic {
        name: "script_outcome_map_key_sub",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapKeySub,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's key as a sub-outcome handle (nested marshaling)",
    },
    Intrinsic {
        name: "script_outcome_map_value_sub",
        category: IntrinsicCategory::Scripting,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ExtendedSubOp(
            crate::instruction::ExtendedSubOpcode::ScriptOutcomeMapValueSub,
        ),
        mlir_op: None,
        doc: "Host: Map entry i's value as a sub-outcome handle (nested marshaling)",
    },
    Intrinsic {
        name: "debug_assert",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Cold],
        param_count: 2, // condition, message
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Assert),
        mlir_op: Some("verum.debug_assert"),
        doc: "Debug assertion (release: no-op)",
    },
    // =========================================================================
    // CBGR Intrinsics
    // =========================================================================
    Intrinsic {
        name: "cbgr_validate",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Generic],
        param_count: 1,  // reference
        return_count: 1, // bool
        // NOT DirectOpcode(ChkRef): ChkRef validates-or-PANICS and writes
        // no result, so `let ok = cbgr_validate(&x)` read an unset register
        // (nil → false for every live reference).  CbgrValidateBool runs
        // the same validation non-trapping and writes the Bool verdict.
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrValidateBool),
        mlir_op: Some("verum.cbgr.validate"),
        doc: "Validate CBGR reference (non-trapping; returns Bool)",
    },
    Intrinsic {
        name: "cbgr_current_epoch",
        category: IntrinsicCategory::Cbgr,
        hints: &[],
        param_count: 0,
        return_count: 1,
        // Was `DirectOpcode(Opcode::TlsGet)` with the comment "reads global
        // epoch".  It never did: the TlsGet emission arm is guarded on
        // `!args.is_empty()` and this intrinsic takes NO arguments, so the
        // match fell through to the default `_ => LoadNil` and every call
        // returned nil.  Nil is pointer-tagged, so `epoch >= 0` — an
        // unsigned compare — reached `CmpExtended` with a tagged pointer
        // and tripped `as_i64`'s debug assertion ("Expected int, got
        // Some(0)"), taking the whole batch down with it.  AOT was never
        // affected: it lowers 0x24 to a real epoch read.
        //
        // `CbgrSubOpcode::CurrentEpoch` (0x24) already existed with a live
        // Tier-0 handler reading the issuing heap's epoch and a live AOT
        // lowering; only the binding was missing.
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrCurrentEpoch),
        mlir_op: Some("verum.cbgr.epoch"),
        doc: "Get current CBGR epoch",
    },
    Intrinsic {
        name: "cbgr_advance_epoch",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 0,
        return_count: 0,
        // Same defect as `cbgr_current_epoch` above, one opcode over: bound to
        // `DirectOpcode(Opcode::Nop)`, for which `emit_intrinsic_direct_opcode`
        // has NO arm at all, so it fell to the default `_ => LoadNil` and the
        // epoch was never advanced.  Probed before the fix: the epoch read 1
        // both before and after a `cbgr_advance_epoch()` call.
        //
        // `CbgrSubOpcode::AdvanceEpoch` (0x23) already carried the real
        // operation on BOTH tiers — Tier-0 advances the issuing heap's epoch, and
        // the AOT arm lowers it — so this is a binding correction, not a new
        // capability.  The sub-op takes no operands and yields no value.
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAdvanceEpoch),
        mlir_op: Some("verum.cbgr.advance_epoch"),
        doc: "Advance CBGR epoch",
    },
    Intrinsic {
        name: "cbgr_get_generation",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 1,                                         // ptr
        return_count: 1,                                        // generation
        // Was DirectOpcode(Deref) — which dereferences the USER pointer
        // and returns the first word of user DATA, not the generation
        // (T0846 layer 2). The dedicated sequence reads the canonical
        // gen@8 slot of the header at ptr-32.
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetGeneration),
        mlir_op: Some("verum.cbgr.generation"),
        doc: "Get generation counter for allocation",
    },
    // =========================================================================
    // Futex Intrinsics
    // =========================================================================
    Intrinsic {
        name: "waitgroup_new",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::WgNewSeq),
        mlir_op: None,
        doc: "WaitGroup new (handle-based)",
    },
    Intrinsic {
        name: "waitgroup_add",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::WgAddSeq),
        mlir_op: None,
        doc: "WaitGroup add (handle-based)",
    },
    Intrinsic {
        name: "waitgroup_done",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::WgDoneSeq),
        mlir_op: None,
        doc: "WaitGroup done (handle-based)",
    },
    Intrinsic {
        name: "waitgroup_wait",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::WgWaitSeq),
        mlir_op: None,
        doc: "WaitGroup wait (handle-based)",
    },
    Intrinsic {
        name: "waitgroup_try_wait",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::WgTryWaitSeq),
        mlir_op: None,
        doc: "WaitGroup try_wait (handle-based)",
    },
    Intrinsic {
        name: "waitgroup_destroy",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::WgDestroySeq),
        mlir_op: None,
        doc: "WaitGroup destroy (handle-based)",
    },
    Intrinsic {
        name: "futex_wait",
        category: IntrinsicCategory::Futex,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 3,  // addr, expected, timeout_ns
        return_count: 1, // result
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FutexWait),
        mlir_op: Some("verum.futex.wait"),
        doc: "Wait on memory address",
    },
    Intrinsic {
        name: "futex_wake",
        category: IntrinsicCategory::Futex,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 2,  // addr, count
        return_count: 1, // woken count
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FutexWake),
        mlir_op: Some("verum.futex.wake"),
        doc: "Wake threads waiting on address",
    },
    Intrinsic {
        name: "futex_wake_one",
        category: IntrinsicCategory::Futex,
        hints: &[IntrinsicHint::SyncBarrier, IntrinsicHint::Inline],
        param_count: 1, // addr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FutexWakeOneSeq),
        mlir_op: Some("verum.futex.wake"),
        doc: "Wake one thread",
    },
    Intrinsic {
        name: "futex_wake_all",
        category: IntrinsicCategory::Futex,
        hints: &[IntrinsicHint::SyncBarrier],
        param_count: 1, // addr
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::FutexWakeAllSeq),
        mlir_op: Some("verum.futex.wake"),
        doc: "Wake all threads",
    },
    // =========================================================================
    // Spinlock Intrinsics
    // =========================================================================
    Intrinsic {
        name: "spinlock_try_lock",
        category: IntrinsicCategory::Spinlock,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::MemoryEffect],
        param_count: 1,                                                  // lock
        return_count: 1,                                                 // bool
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SpinTryLockSeq),
        mlir_op: Some("llvm.cmpxchg"),
        doc: "Try to acquire spinlock",
    },
    Intrinsic {
        name: "spinlock_lock",
        category: IntrinsicCategory::Spinlock,
        hints: &[IntrinsicHint::MemoryEffect, IntrinsicHint::SyncBarrier],
        param_count: 1, // lock
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SpinlockLock),
        mlir_op: Some("verum.spinlock.lock"),
        doc: "Acquire spinlock (spinning)",
    },
    Intrinsic {
        name: "spinlock_unlock",
        category: IntrinsicCategory::Spinlock,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::MemoryEffect],
        param_count: 1, // lock
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SpinUnlockSeq),
        mlir_op: Some("llvm.store atomic"),
        doc: "Release spinlock",
    },
    Intrinsic {
        name: "spinlock_is_locked",
        category: IntrinsicCategory::Spinlock,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::MemoryEffect],
        param_count: 1,  // lock
        return_count: 1, // bool
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SpinIsLockedSeq),
        mlir_op: Some("llvm.load atomic"),
        doc: "Check if spinlock is held",
    },
    // =========================================================================
    // Platform Detection Intrinsics
    // =========================================================================
    Intrinsic {
        name: "target_has_atomic", category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure], param_count: 1, return_count: 1,
        strategy: CodegenStrategy::TargetHasAtomic, mlir_op: None,
        doc: "Query declared scalar atomic storage for the configured target",
    },
    Intrinsic {
        name: "target_has_feature", category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure], param_count: 1, return_count: 1,
        strategy: CodegenStrategy::TargetHasFeature, mlir_op: None,
        doc: "Query enabled CPU features of the configured target",
    },
    Intrinsic {
        name: "is_debug",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("llvm.mlir.constant"),
        doc: "Check if debug mode",
    },
    Intrinsic {
        name: "target_os",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("llvm.mlir.constant"),
        doc: "Get target OS (0-4)",
    },
    Intrinsic {
        name: "target_arch",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("llvm.mlir.constant"),
        doc: "Get target architecture (0-4)",
    },
    Intrinsic {
        // Complement of `is_debug`. Without an entry it resolved to nil
        // (PLATFORM-META-NIL — same class as CONTROL-EXPECT-NIL).
        name: "is_release",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("llvm.mlir.constant"),
        doc: "Check if release mode",
    },
    Intrinsic {
        name: "target_pointer_width",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("llvm.mlir.constant"),
        doc: "Target pointer width in bits (e.g. 64)",
    },
    Intrinsic {
        name: "target_is_little_endian",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("llvm.mlir.constant"),
        doc: "Whether the target is little-endian",
    },
    Intrinsic {
        name: "num_cpus",
        category: IntrinsicCategory::Platform,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::RuntimeCall,
        mlir_op: None,
        doc: "Get number of CPU cores",
    },
    Intrinsic {
        name: CALLABLE_ENVIRONMENT_QUERY,
        category: IntrinsicCategory::Control,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::CallableEnvironmentQuery,
        mlir_op: None,
        doc: "Whether a synchronous function carries no captured environment",
    },
    PoolOperation::Create.entry(),
    PoolOperation::Submit.entry(),
    PoolOperation::GlobalSubmit.entry(),
    PoolOperation::Dispatch.entry(),
    PoolOperation::GlobalDispatch.entry(),
    PoolOperation::GlobalDispatchAsync.entry(),
    PoolOperation::PollWorkers.entry(),
    PoolOperation::Await.entry(),
    PoolOperation::Destroy.entry(),
    // =========================================================================
    // Execution Tier Intrinsics
    // =========================================================================
    Intrinsic {
        name: "tier_promote",
        category: IntrinsicCategory::Tier,
        hints: &[],
        param_count: 1, // func_id
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Nop), // No-op in interpreter
        mlir_op: None,
        doc: "Request JIT compilation",
    },
    runtime_hygiene("meta_call_site_hygiene", 0, "Runtime hygiene of a macro invocation site"),
    runtime_hygiene("meta_definition_site_hygiene", 1, "Runtime hygiene of a macro definition site"),
    runtime_hygiene("meta_mixed_site_hygiene", 2, "Runtime hygiene of a mixed macro site"),
    Intrinsic {
        name: "DEBUG_DISASSEMBLE",
        category: IntrinsicCategory::Tier,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::DebugDisassemble),
        mlir_op: None,
        doc: "Return the linked VBC function body listing for a checked module slot",
    },
    Intrinsic {
        name: "DEBUG_INSTRUCTION_COUNT",
        category: IntrinsicCategory::Tier,
        hints: &[IntrinsicHint::MemoryEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::DebugInstructionCount),
        mlir_op: None,
        doc: "Read the current VBC instruction count since the last reset, including this read",
    },
    Intrinsic {
        name: "DEBUG_RESET_INSTRUCTION_COUNT",
        category: IntrinsicCategory::Tier,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::DebugResetInstructionCount),
        mlir_op: None,
        doc: "Reset the observation origin without replenishing the instruction budget",
    },
    Intrinsic {
        name: "backtrace_frames",
        category: IntrinsicCategory::Tier,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::BacktraceFrames),
        mlir_op: None,
        doc: "Capture the available calling frames in innermost-first order",
    },
    Intrinsic {
        // TIER-DETECT-AOT-1: was CompileTimeConstant ("false in AOT,
        // true in interpreter") — impossible to deliver from ONE
        // shared VBC stream; both tiers saw the interp fold (true)
        // and every `if !is_interpreted()` AOT gate ran the interp
        // branch. Now a System sub-op each tier answers itself.
        name: "is_interpreted",
        category: IntrinsicCategory::Tier,
        hints: &[IntrinsicHint::Pure],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::IsInterpretedSeq),
        mlir_op: None,
        doc: "Check if running in interpreter (per-tier runtime answer)",
    },
    Intrinsic {
        name: "get_tier",
        category: IntrinsicCategory::Tier,
        hints: &[IntrinsicHint::Pure],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ExecutionTier),
        mlir_op: None,
        doc: "Get current execution tier (0 = interpreter, 1 = AOT)",
    },
    // =========================================================================
    // Environment-variable intrinsics (ENV-IMPL-TRIO-1, #55)
    // =========================================================================
    Intrinsic {
        name: "process_arg_count",
        category: IntrinsicCategory::Platform,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ArgumentCount),
        mlir_op: None,
        doc: "Length of the program argument vector",
    },
    Intrinsic {
        name: "process_arg_bytes",
        category: IntrinsicCategory::Platform,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::ArgumentBytes),
        mlir_op: None,
        doc: "Immutable program argument bytes at an in-range index",
    },
    Intrinsic {
        name: "process_environment_bytes",
        category: IntrinsicCategory::Platform,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::SystemRegisters(crate::instruction::SysSubOpcode::EnvironmentBytes),
        mlir_op: None,
        doc: "Owned snapshot of the current process environment as NUL-terminated entries",
    },
    Intrinsic {
        name: "get_env_impl",
        category: IntrinsicCategory::Tier,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::EnvGetSeq),
        mlir_op: None,
        doc: "Read an environment variable (name: &[Byte]) -> Maybe<Text>",
    },
    Intrinsic {
        name: "set_env_impl",
        category: IntrinsicCategory::Tier,
        hints: &[],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::EnvSetSeq),
        mlir_op: None,
        doc: "Set an environment variable (name, value: &[Byte]) -> Result<(), Text>",
    },
    Intrinsic {
        name: "unset_env_impl",
        category: IntrinsicCategory::Tier,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::EnvUnsetSeq),
        mlir_op: None,
        doc: "Remove an environment variable (name: &[Byte]) -> Result<(), Text>",
    },
    // =========================================================================
    // Time Intrinsics
    // =========================================================================
    // Kernel-boundary time keys that had NO entries (TIME-UNWIRED-1):
    // sleeps returned instantly via the declaration stubs and
    // realtime_nanos read nil.  Routed to the existing 0x71/0x73 handlers
    // plus the new 0x76 millisecond form.
    Intrinsic {
        name: "time_sleep_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SleepNanosStatus),
        mlir_op: None,
        doc: "Sleep for a positive nanosecond count and return zero",
    },
    Intrinsic {
        name: "sleep_ns",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SleepNanosSeq),
        mlir_op: None,
        doc: "Sleep for N nanoseconds",
    },
    Intrinsic {
        name: "sleep_ms",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SleepMillisSeq),
        mlir_op: None,
        doc: "Sleep for N milliseconds",
    },
    Intrinsic {
        name: "realtime_nanos",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RealtimeNanosSeq),
        mlir_op: None,
        doc: "Wall-clock nanoseconds since the Unix epoch",
    },
    Intrinsic {
        name: "monotonic_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MonotonicNanos),
        mlir_op: Some("verum.time.monotonic"),
        doc: "Get monotonic time in nanoseconds",
    },
    Intrinsic {
        name: "realtime_secs",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RealtimeSecs),
        mlir_op: Some("verum.time.realtime"),
        doc: "Get wall-clock time as Unix timestamp",
    },
    // Duration intrinsics (pure arithmetic on UInt64 nanoseconds)
    Intrinsic {
        name: "time_duration_from_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationFromNanos),
        mlir_op: None,
        doc: "Create Duration from nanoseconds (identity)",
    },
    Intrinsic {
        name: "time_duration_from_micros",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationFromMicros),
        mlir_op: None,
        doc: "Create Duration from microseconds",
    },
    Intrinsic {
        name: "time_duration_from_millis",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationFromMillis),
        mlir_op: None,
        doc: "Create Duration from milliseconds",
    },
    Intrinsic {
        name: "time_duration_from_secs",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationFromSecs),
        mlir_op: None,
        doc: "Create Duration from seconds",
    },
    Intrinsic {
        name: "time_duration_as_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationAsNanos),
        mlir_op: None,
        doc: "Get Duration as nanoseconds (identity)",
    },
    Intrinsic {
        name: "time_duration_as_micros",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationAsMicros),
        mlir_op: None,
        doc: "Get Duration as microseconds",
    },
    Intrinsic {
        name: "time_duration_as_millis",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationAsMillis),
        mlir_op: None,
        doc: "Get Duration as milliseconds",
    },
    Intrinsic {
        name: "time_duration_as_secs",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationAsSecs),
        mlir_op: None,
        doc: "Get Duration as seconds",
    },
    Intrinsic {
        name: "time_duration_is_zero",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationIsZero),
        mlir_op: None,
        doc: "Check if Duration is zero",
    },
    Intrinsic {
        name: "time_duration_add",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationAdd),
        mlir_op: None,
        doc: "Add two Durations",
    },
    Intrinsic {
        name: "time_duration_saturating_add",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationSaturatingAdd),
        mlir_op: None,
        doc: "Add Durations (ceiling at MAX)",
    },
    Intrinsic {
        name: "time_duration_saturating_sub",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationSaturatingSub),
        mlir_op: None,
        doc: "Subtract Durations (floor at 0)",
    },
    Intrinsic {
        name: "time_duration_subsec_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::DurationSubsecNanos),
        mlir_op: None,
        doc: "Get sub-second nanosecond component",
    },
    // Instant intrinsics (system calls)
    Intrinsic {
        name: "time_instant_now",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::InstantNow),
        mlir_op: None,
        doc: "Get current monotonic instant",
    },
    Intrinsic {
        name: "time_instant_elapsed",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::InstantElapsed),
        mlir_op: None,
        doc: "Get elapsed time since instant",
    },
    Intrinsic {
        name: "time_instant_duration_since",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::InstantDurationSince),
        mlir_op: None,
        doc: "Get Duration between two instants",
    },
    // System time intrinsics
    Intrinsic {
        name: "time_monotonic_micros",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TimeMonotonicMicros),
        mlir_op: None,
        doc: "Get monotonic time in microseconds",
    },
    Intrinsic {
        name: "time_monotonic_millis",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TimeMonotonicMillis),
        mlir_op: None,
        doc: "Get monotonic time in milliseconds",
    },
    Intrinsic {
        name: "time_monotonic_raw_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MonotonicNanos),
        mlir_op: None,
        doc: "Get raw monotonic time in nanoseconds",
    },
    Intrinsic {
        name: "time_realtime_nanos",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RealtimeNanos),
        mlir_op: None,
        doc: "Get realtime in nanoseconds",
    },
    Intrinsic {
        name: "time_unix_timestamp",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TimeUnixTimestamp),
        mlir_op: None,
        doc: "Get Unix timestamp in seconds",
    },
    // Sleep intrinsics
    Intrinsic {
        name: "time_sleep_ms",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TimeSleepMs),
        mlir_op: None,
        doc: "Sleep for milliseconds",
    },
    Intrinsic {
        name: "time_sleep_us",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TimeSleepUs),
        mlir_op: None,
        doc: "Sleep for microseconds",
    },
    Intrinsic {
        name: "time_sleep_duration",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TimeSleepDuration),
        mlir_op: None,
        doc: "Sleep for a Duration",
    },
    // =========================================================================
    // Key agreement and random number generation
    // =========================================================================
    Intrinsic {
        name: "verum.x25519.scalar_mult",
        category: IntrinsicCategory::Arithmetic,
        hints: &[IntrinsicHint::Pure],
        param_count: 16,
        return_count: 1,
        strategy: CodegenStrategy::X25519ScalarMult,
        mlir_op: None,
        doc: "RFC 7748 X25519 on little-endian 32-byte inputs",
    },
    Intrinsic {
        name: "random_u64",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RandomU64),
        mlir_op: None,
        doc: "Generate cryptographically secure random u64",
    },
    Intrinsic {
        name: "random_float",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RandomFloat),
        mlir_op: None,
        doc: "Generate random float in [0, 1)",
    },
    // =========================================================================
    // Async/Executor Intrinsics (Library-level)
    // =========================================================================
    Intrinsic {
        name: "spawn_with_env",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::Generic],
        param_count: 2,  // future, task_id
        return_count: 1, // JoinHandle
        strategy: CodegenStrategy::DirectOpcode(Opcode::Spawn),
        mlir_op: Some("verum.async.spawn"),
        doc: "Spawn async task with environment",
    },
    Intrinsic {
        name: "spawn_supervised",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::Generic],
        param_count: 4, // supervisor, future, spec, env
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Spawn),
        mlir_op: Some("verum.async.spawn_supervised"),
        doc: "Spawn supervised task",
    },
    Intrinsic {
        name: "executor_spawn",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::Generic],
        param_count: 2, // executor, task
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Spawn),
        mlir_op: Some("verum.async.spawn"),
        doc: "Spawn task on executor",
    },
    Intrinsic {
        name: "executor_block_on",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::Generic],
        param_count: 2, // executor, future
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Await),
        mlir_op: Some("verum.async.block_on"),
        doc: "Block on future until completion",
    },
    Intrinsic {
        name: "single_thread_block_on",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::Generic],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Await),
        mlir_op: Some("verum.async.block_on"),
        doc: "Block on future (single-threaded)",
    },
    // ASYNC-SLEEP-INTERP-1: these previously mapped to
    // DirectOpcode(IoSubmit) — a const-0 STUB on Tier-0 (silent no-op:
    // async_sleep_ms returned instantly, every lower-bound contract
    // broke). Under the eager-async execution model both tiers get the
    // honest blocking semantics via the canonical sleep sub-ops
    // (FfiExtended 0x76/0x73 — the same ONE authority Time.sleep uses,
    // proven on both tiers). When a real suspending executor lands,
    // these two entries are the single point to retarget.
    Intrinsic {
        name: "async_sleep_ms",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1, // ms
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SleepMillisSeq),
        mlir_op: Some("verum.async.sleep"),
        doc: "Async sleep (milliseconds) — eager blocking until a suspending executor lands",
    },
    Intrinsic {
        name: "async_sleep_ns",
        category: IntrinsicCategory::Async,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1, // ns
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SleepNanosSeq),
        mlir_op: Some("verum.async.sleep"),
        doc: "Async sleep (nanoseconds) — eager blocking until a suspending executor lands",
    },
    // =========================================================================
    // Context/Supervisor Intrinsics (Library-level)
    // =========================================================================
    Intrinsic {
        name: "supervisor_log_escalation",
        category: IntrinsicCategory::Context,
        hints: &[IntrinsicHint::Generic],
        param_count: 1, // reason
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::DebugPrint),
        mlir_op: Some("verum.supervisor.log"),
        doc: "Log supervisor escalation",
    },
    Intrinsic {
        name: "supervisor_set_parent",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 2, // child, parent
        return_count: 0,
        // Tier 0 interpreter: supervisor hierarchy is no-op
        strategy: CodegenStrategy::DirectOpcode(Opcode::Nop),
        mlir_op: Some("verum.supervisor.set_parent"),
        doc: "Set parent supervisor link",
    },
    // =========================================================================
    // Registry Intrinsics (Library-level)
    // =========================================================================
    Intrinsic {
        name: "global_allocator",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::TlsGet), // or static
        mlir_op: Some("verum.registry.allocator"),
        doc: "Get global allocator",
    },
    Intrinsic {
        name: "global_allocator_intrinsic",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::TlsGet),
        mlir_op: Some("verum.registry.allocator"),
        doc: "Get global allocator (alias for global_allocator)",
    },
    Intrinsic {
        name: "default_executor",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::TlsGet),
        mlir_op: Some("verum.registry.executor"),
        doc: "Get default executor",
    },
    Intrinsic {
        name: "default_executor_intrinsic",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::TlsGet),
        mlir_op: Some("verum.registry.executor"),
        doc: "Get default executor (alias for default_executor)",
    },
    Intrinsic {
        name: "default_io_driver",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::TlsGet),
        mlir_op: Some("verum.registry.io_driver"),
        doc: "Get default I/O driver",
    },
    Intrinsic {
        name: "default_io_driver_intrinsic",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::TlsGet),
        mlir_op: Some("verum.registry.io_driver"),
        doc: "Get default I/O driver (alias for default_io_driver)",
    },
    Intrinsic {
        name: "middleware_chain_empty",
        category: IntrinsicCategory::Context,
        hints: &[],
        param_count: 0,
        return_count: 1,
        // Tier 0 interpreter: return unit/empty tuple as empty chain
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::LoadUnit),
        mlir_op: Some("verum.middleware.empty"),
        doc: "Create empty middleware chain",
    },
    // =========================================================================
    // Basic Arithmetic Intrinsics (Int - i64)
    // =========================================================================
    // Generic arithmetic intrinsics - use polymorphic opcodes for type-dispatched operations
    Intrinsic {
        name: "add",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyAdd),
        mlir_op: Some("arith.addi"), // MLIR uses separate ops, but VBC interpreter dispatches at runtime
        doc: "Generic addition - dispatches to int or float based on operand type",
    },
    Intrinsic {
        name: "sub",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolySub),
        mlir_op: Some("arith.subi"),
        doc: "Generic subtraction - dispatches to int or float based on operand type",
    },
    Intrinsic {
        name: "mul",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyMul),
        mlir_op: Some("arith.muli"),
        doc: "Generic multiplication - dispatches to int or float based on operand type",
    },
    Intrinsic {
        name: "div",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyDiv),
        mlir_op: Some("arith.divsi"),
        doc: "Generic division - dispatches to int or float based on operand type",
    },
    Intrinsic {
        name: "rem",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyRem),
        mlir_op: Some("arith.remsi"),
        doc: "Generic remainder - dispatches to int or float based on operand type",
    },
    Intrinsic {
        name: "neg",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyNeg),
        mlir_op: Some("arith.negi"),
        doc: "Generic negation - dispatches to int or float based on operand type",
    },
    Intrinsic {
        name: "abs_signed",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyAbs),
        mlir_op: Some("math.absf"),
        doc: "Generic absolute value for signed types - returns |x|",
    },
    Intrinsic {
        name: "signum",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolySignum),
        mlir_op: Some("math.copysign"),
        doc: "Generic signum - returns -1, 0, or 1 based on sign",
    },
    Intrinsic {
        name: "min",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyMin),
        mlir_op: Some("arith.minsi"),
        doc: "Generic minimum - returns smaller of two values",
    },
    Intrinsic {
        name: "max",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyMax),
        mlir_op: Some("arith.maxsi"),
        doc: "Generic maximum - returns larger of two values",
    },
    Intrinsic {
        name: "clamp",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyClamp),
        mlir_op: None,
        doc: "Generic clamp - returns value clamped to [min, max] range",
    },
    // Generic bitwise intrinsics
    Intrinsic {
        name: "bitand",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Band),
        mlir_op: Some("arith.andi"),
        doc: "Generic bitwise AND",
    },
    Intrinsic {
        name: "bitor",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Bor),
        mlir_op: Some("arith.ori"),
        doc: "Generic bitwise OR",
    },
    Intrinsic {
        name: "bitxor",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Bxor),
        mlir_op: Some("arith.xori"),
        doc: "Generic bitwise XOR",
    },
    Intrinsic {
        name: "bitnot",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Bnot),
        mlir_op: Some("arith.noti"),
        doc: "Generic bitwise NOT",
    },
    Intrinsic {
        name: "shl",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shl),
        mlir_op: Some("arith.shli"),
        doc: "Generic shift left",
    },
    Intrinsic {
        name: "shr",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shr),
        mlir_op: Some("arith.shrsi"),
        doc: "Generic arithmetic shift right",
    },
    // LLVM-canonical bitwise names.
    //
    // The `core/intrinsics/bitwise.vr` BODIES are the authoritative dispatch
    // surface (see docs/architecture/intrinsic-dispatch-contract.md) and they
    // spell the logical operators with their LLVM/MLIR canonical names —
    // `@intrinsic("and"/"or"/"xor"/"not"/"lshr"/"ashr", …)`.  The semantic
    // wrapper names above (`bitand` …) only ever resolved via the bare-name
    // call-site intercept, so a wrapper without an intercept arm (e.g.
    // `bitnot` → body `@intrinsic("not")`) fell through to `LoadNil`.  These
    // entries make the body path resolve independently of the intercept and
    // add the previously-missing logical (`lshr` → `Ushr`) and arithmetic
    // (`ashr` → `Shr`) right shifts.  Cross-tier: interp handlers
    // `handle_band/bor/bxor/bnot/ushr/shr` + LLVM `BitwiseOp::*` already exist.
    Intrinsic {
        name: "and",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Band),
        mlir_op: Some("arith.andi"),
        doc: "Bitwise AND (LLVM-canonical name for `bitand`)",
    },
    Intrinsic {
        name: "or",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Bor),
        mlir_op: Some("arith.ori"),
        doc: "Bitwise OR (LLVM-canonical name for `bitor`)",
    },
    Intrinsic {
        name: "xor",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Bxor),
        mlir_op: Some("arith.xori"),
        doc: "Bitwise XOR (LLVM-canonical name for `bitxor`)",
    },
    Intrinsic {
        name: "not",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Bnot),
        mlir_op: Some("arith.noti"),
        doc: "Bitwise NOT (LLVM-canonical name for `bitnot`)",
    },
    Intrinsic {
        name: "lshr",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Ushr),
        mlir_op: Some("arith.shrui"),
        doc: "Logical (zero-filling) shift right",
    },
    Intrinsic {
        name: "ashr",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shr),
        mlir_op: Some("arith.shrsi"),
        doc: "Arithmetic (sign-extending) shift right",
    },
    // Type-specific arithmetic intrinsics
    Intrinsic {
        name: "add_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::AddI),
        mlir_op: Some("arith.addi"),
        doc: "Add two i64 values",
    },
    Intrinsic {
        name: "sub_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::SubI),
        mlir_op: Some("arith.subi"),
        doc: "Subtract two i64 values",
    },
    Intrinsic {
        name: "mul_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::MulI),
        mlir_op: Some("arith.muli"),
        doc: "Multiply two i64 values",
    },
    Intrinsic {
        name: "div_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::MayTrap,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::DivI),
        mlir_op: Some("arith.divsi"),
        doc: "Divide two i64 values (signed)",
    },
    Intrinsic {
        name: "rem_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::MayTrap,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::ModI),
        mlir_op: Some("arith.remsi"),
        doc: "Remainder of i64 division (signed)",
    },
    Intrinsic {
        name: "neg_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NegI),
        mlir_op: Some("arith.negi"),
        doc: "Negate an i64 value",
    },
    // Bitwise operations (Int - i64)
    Intrinsic {
        name: "and_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::And),
        mlir_op: Some("arith.andi"),
        doc: "Bitwise AND of two i64 values",
    },
    Intrinsic {
        name: "or_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Or),
        mlir_op: Some("arith.ori"),
        doc: "Bitwise OR of two i64 values",
    },
    Intrinsic {
        name: "xor_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Xor),
        mlir_op: Some("arith.xori"),
        doc: "Bitwise XOR of two i64 values",
    },
    Intrinsic {
        name: "not_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Not),
        mlir_op: Some("arith.xori"), // NOT is XOR with -1
        doc: "Bitwise NOT of an i64 value",
    },
    Intrinsic {
        name: "shl_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shl),
        mlir_op: Some("arith.shli"),
        doc: "Shift left i64 value",
    },
    Intrinsic {
        name: "shr_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::Shr),
        mlir_op: Some("arith.shrsi"),
        doc: "Arithmetic shift right i64 value",
    },
    // =========================================================================
    // Float Arithmetic Intrinsics (Float - f64)
    // =========================================================================
    Intrinsic {
        name: "add_f64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::AddF),
        mlir_op: Some("arith.addf"),
        doc: "Add two f64 values",
    },
    Intrinsic {
        name: "sub_f64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::SubF),
        mlir_op: Some("arith.subf"),
        doc: "Subtract two f64 values",
    },
    Intrinsic {
        name: "mul_f64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::MulF),
        mlir_op: Some("arith.mulf"),
        doc: "Multiply two f64 values",
    },
    Intrinsic {
        name: "div_f64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::DivF),
        mlir_op: Some("arith.divf"),
        doc: "Divide two f64 values",
    },
    Intrinsic {
        name: "rem_f64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::ModF),
        mlir_op: Some("arith.remf"),
        doc: "Remainder of f64 division",
    },
    Intrinsic {
        name: "neg_f64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NegF),
        mlir_op: Some("arith.negf"),
        doc: "Negate an f64 value",
    },
    // =========================================================================
    // Comparison Intrinsics
    // =========================================================================
    // Generic comparison intrinsics
    Intrinsic {
        name: "eq",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::EqI),
        mlir_op: Some("arith.cmpi eq"),
        doc: "Generic equality comparison",
    },
    Intrinsic {
        name: "ne",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NeI),
        mlir_op: Some("arith.cmpi ne"),
        doc: "Generic inequality comparison",
    },
    Intrinsic {
        name: "lt",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LtI),
        mlir_op: Some("arith.cmpi slt"),
        doc: "Generic less-than comparison",
    },
    Intrinsic {
        name: "le",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LeI),
        mlir_op: Some("arith.cmpi sle"),
        doc: "Generic less-than-or-equal comparison",
    },
    Intrinsic {
        name: "gt",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GtI),
        mlir_op: Some("arith.cmpi sgt"),
        doc: "Generic greater-than comparison",
    },
    Intrinsic {
        name: "ge",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GeI),
        mlir_op: Some("arith.cmpi sge"),
        doc: "Generic greater-than-or-equal comparison",
    },
    // Type-specific comparison intrinsics
    Intrinsic {
        name: "eq_i64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::EqI),
        mlir_op: Some("arith.cmpi eq"),
        doc: "Compare two i64 for equality",
    },
    Intrinsic {
        name: "ne_i64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NeI),
        mlir_op: Some("arith.cmpi ne"),
        doc: "Compare two i64 for inequality",
    },
    Intrinsic {
        name: "lt_i64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LtI),
        mlir_op: Some("arith.cmpi slt"),
        doc: "Compare two i64: less than (signed)",
    },
    Intrinsic {
        name: "le_i64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LeI),
        mlir_op: Some("arith.cmpi sle"),
        doc: "Compare two i64: less than or equal (signed)",
    },
    Intrinsic {
        name: "gt_i64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GtI),
        mlir_op: Some("arith.cmpi sgt"),
        doc: "Compare two i64: greater than (signed)",
    },
    Intrinsic {
        name: "ge_i64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GeI),
        mlir_op: Some("arith.cmpi sge"),
        doc: "Compare two i64: greater than or equal (signed)",
    },
    Intrinsic {
        name: "eq_f64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::EqF),
        mlir_op: Some("arith.cmpf oeq"),
        doc: "Compare two f64 for equality",
    },
    Intrinsic {
        name: "ne_f64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NeF),
        mlir_op: Some("arith.cmpf one"),
        doc: "Compare two f64 for inequality",
    },
    Intrinsic {
        name: "lt_f64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LtF),
        mlir_op: Some("arith.cmpf olt"),
        doc: "Compare two f64: less than",
    },
    Intrinsic {
        name: "le_f64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LeF),
        mlir_op: Some("arith.cmpf ole"),
        doc: "Compare two f64: less than or equal",
    },
    Intrinsic {
        name: "gt_f64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GtF),
        mlir_op: Some("arith.cmpf ogt"),
        doc: "Compare two f64: greater than",
    },
    Intrinsic {
        name: "ge_f64",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GeF),
        mlir_op: Some("arith.cmpf oge"),
        doc: "Compare two f64: greater than or equal",
    },
    Intrinsic {
        name: "eq_bool",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::EqI),
        mlir_op: Some("arith.cmpi eq"),
        doc: "Compare two bools for equality",
    },
    Intrinsic {
        name: "eq_u8",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::EqI),
        mlir_op: Some("arith.cmpi eq"),
        doc: "Compare two bytes (u8) for equality",
    },
    // =========================================================================
    // Type Conversion Intrinsics
    // =========================================================================
    Intrinsic {
        name: "int_to_float",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::CvtIF),
        mlir_op: Some("arith.sitofp"),
        doc: "Convert signed int to float",
    },
    Intrinsic {
        name: "float_to_int",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::CvtFI),
        mlir_op: Some("arith.fptosi"),
        doc: "Convert float to signed int",
    },
    Intrinsic {
        name: "i64_to_i32",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::IntTrunc),
        mlir_op: Some("arith.trunci"),
        doc: "Truncate i64 to i32",
    },
    Intrinsic {
        name: "i32_to_i64",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Sext),
        mlir_op: Some("arith.extsi"),
        doc: "Sign-extend i32 to i64",
    },
    Intrinsic {
        name: "u32_to_u64",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Zext),
        mlir_op: Some("arith.extui"),
        doc: "Zero-extend u32 to u64",
    },
    Intrinsic {
        // Branch-hint identity. `likely`/`unlikely`/`expect` all lower to
        // `@intrinsic("expect", value, expected)` and must return `value`
        // UNCHANGED (the `expected` arg is an optimiser hint only). Without a
        // registry entry the name resolved to None → LoadNil → every
        // likely/unlikely/expect returned `nil` (CONTROL-EXPECT-NIL). Reuse
        // the identity-Mov-of-arg0 inline sequence (same as Bitcast/Sext):
        // it emits `Mov dst, args[0]`, ignoring the extra hint operand.
        name: "expect",
        category: IntrinsicCategory::Control,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bitcast),
        mlir_op: Some("llvm.expect"),
        doc: "Branch hint: returns the first argument unchanged (second is the expected-value hint)",
    },
    Intrinsic {
        name: "f32_to_f64",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Fpext),
        mlir_op: Some("arith.extf"),
        doc: "Extend f32 to f64",
    },
    Intrinsic {
        name: "f64_to_f32",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Fptrunc),
        mlir_op: Some("arith.truncf"),
        doc: "Truncate f64 to f32",
    },
    // =========================================================================
    // Checked Arithmetic Intrinsics (Int types)
    // =========================================================================
    // Generic checked_add - the compiler will monomorphize to specific types
    Intrinsic {
        name: "checked_add",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 2, // (result, overflowed)
        strategy: CodegenStrategy::BoundedInteger(crate::instruction::BoundedIntegerOp::CheckedAdd),
        mlir_op: Some("arith.addui_extended"),
        doc: "Generic checked addition with overflow detection",
    },
    // Generic checked_sub - the compiler will monomorphize to specific types
    Intrinsic {
        name: "checked_sub",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 2, // (result, overflowed)
        strategy: CodegenStrategy::BoundedInteger(crate::instruction::BoundedIntegerOp::CheckedSub),
        mlir_op: Some("arith.subui_extended"),
        doc: "Generic checked subtraction with overflow detection",
    },
    // Generic checked_mul - the compiler will monomorphize to specific types
    Intrinsic {
        name: "checked_mul",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 2, // (result, overflowed)
        strategy: CodegenStrategy::BoundedInteger(crate::instruction::BoundedIntegerOp::CheckedMul),
        mlir_op: Some("arith.mului_extended"),
        doc: "Generic checked multiplication with overflow detection",
    },
    // Generic checked_div - the compiler will monomorphize to specific types
    Intrinsic {
        name: "checked_div",
        category: IntrinsicCategory::Overflow,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 2, // (result, is_zero_or_overflow)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CheckedDiv),
        mlir_op: None, // No direct LLVM intrinsic for checked division
        doc: "Generic checked division with zero/overflow detection",
    },
    Intrinsic {
        name: "checked_add_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2, // (result, overflow_flag)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CheckedAdd),
        mlir_op: Some("llvm.intr.sadd.with.overflow"),
        doc: "Checked addition returning (result, overflow)",
    },
    Intrinsic {
        name: "checked_sub_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CheckedSub),
        mlir_op: Some("llvm.intr.ssub.with.overflow"),
        doc: "Checked subtraction returning (result, overflow)",
    },
    Intrinsic {
        name: "checked_mul_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CheckedMul),
        mlir_op: Some("llvm.intr.smul.with.overflow"),
        doc: "Checked multiplication returning (result, overflow)",
    },
    Intrinsic {
        name: "checked_div_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CheckedDiv),
        mlir_op: None, // No direct LLVM intrinsic
        doc: "Checked division returning (result, error)",
    },
    // Checked for unsigned types (u64)
    Intrinsic {
        name: "checked_add_u64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::CheckedAddU),
        mlir_op: Some("llvm.intr.uadd.with.overflow"),
        doc: "Checked unsigned addition returning (result, overflow)",
    },
    Intrinsic {
        name: "checked_sub_u64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::CheckedSubU),
        mlir_op: Some("llvm.intr.usub.with.overflow"),
        doc: "Checked unsigned subtraction returning (result, overflow)",
    },
    Intrinsic {
        name: "checked_mul_u64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::MultiReturn,
        ],
        param_count: 2,
        return_count: 2,
        strategy: CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::CheckedMulU),
        mlir_op: Some("llvm.intr.umul.with.overflow"),
        doc: "Checked unsigned multiplication returning (result, overflow)",
    },
    // =========================================================================
    // Wrapping Arithmetic Intrinsics
    // =========================================================================
    Intrinsic {
        name: "wrapping_add_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::AddI),
        mlir_op: Some("arith.addi"),
        doc: "Wrapping addition (modular)",
    },
    Intrinsic {
        name: "wrapping_sub_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::SubI),
        mlir_op: Some("arith.subi"),
        doc: "Wrapping subtraction (modular)",
    },
    Intrinsic {
        name: "wrapping_mul_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::MulI),
        mlir_op: Some("arith.muli"),
        doc: "Wrapping multiplication (modular)",
    },
    // =========================================================================
    // Saturating Arithmetic Intrinsics (subtraction only - add defined in Saturating category)
    // =========================================================================
    Intrinsic {
        name: "saturating_sub_i64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SaturatingSub),
        mlir_op: Some("llvm.intr.ssub.sat"),
        doc: "Saturating signed subtraction",
    },
    Intrinsic {
        name: "saturating_sub_u64",
        category: IntrinsicCategory::Arithmetic,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SaturatingSub),
        mlir_op: Some("llvm.intr.usub.sat"),
        doc: "Saturating unsigned subtraction",
    },
    // =========================================================================
    // Bit Manipulation Intrinsics (signed variants)
    // =========================================================================
    Intrinsic {
        name: "clz_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Clz),
        mlir_op: Some("llvm.intr.ctlz"),
        doc: "Count leading zeros in i64",
    },
    Intrinsic {
        name: "ctz_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Ctz),
        mlir_op: Some("llvm.intr.cttz"),
        doc: "Count trailing zeros in i64",
    },
    Intrinsic {
        name: "popcount_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Popcnt),
        mlir_op: Some("llvm.intr.ctpop"),
        doc: "Count set bits (population count) in i64",
    },
    Intrinsic {
        name: "bswap_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bswap),
        mlir_op: Some("llvm.intr.bswap"),
        doc: "Byte swap i64",
    },
    Intrinsic {
        name: "bitreverse_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Bitreverse),
        mlir_op: Some("llvm.intr.bitreverse"),
        doc: "Reverse bits in i64",
    },
    Intrinsic {
        name: "rotl_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RotateLeft),
        mlir_op: Some("llvm.intr.fshl"),
        doc: "Rotate left i64",
    },
    Intrinsic {
        name: "rotr_i64",
        category: IntrinsicCategory::BitManip,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RotateRight),
        mlir_op: Some("llvm.intr.fshr"),
        doc: "Rotate right i64",
    },
    // =========================================================================
    // Float Math Intrinsics (f64)
    // =========================================================================
    // =========================================================================
    // Float Math Intrinsics (f64) - Using MathExtended opcode for zero-cost dispatch
    // MathExtended (0x29) + MathSubOpcode provides ~2ns dispatch via computed goto
    // =========================================================================
    Intrinsic {
        name: "sqrt_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::SqrtF64),
        mlir_op: Some("math.sqrt"),
        doc: "Square root of f64",
    },
    Intrinsic {
        name: "trunc_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::TruncF64),
        mlir_op: Some("math.trunc"),
        doc: "Truncate f64 towards zero",
    },
    // Trigonometric functions
    Intrinsic {
        name: "sin_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::SinF64),
        mlir_op: Some("math.sin"),
        doc: "Sine of f64 (radians)",
    },
    Intrinsic {
        name: "cos_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CosF64),
        mlir_op: Some("math.cos"),
        doc: "Cosine of f64 (radians)",
    },
    Intrinsic {
        name: "tan_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::TanF64),
        mlir_op: Some("math.tan"),
        doc: "Tangent of f64 (radians)",
    },
    Intrinsic {
        name: "asin_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AsinF64),
        mlir_op: Some("math.asin"),
        doc: "Arcsine of f64",
    },
    Intrinsic {
        name: "acos_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AcosF64),
        mlir_op: Some("math.acos"),
        doc: "Arccosine of f64",
    },
    Intrinsic {
        name: "atan_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AtanF64),
        mlir_op: Some("math.atan"),
        doc: "Arctangent of f64",
    },
    Intrinsic {
        name: "atan2_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Atan2F64),
        mlir_op: Some("math.atan2"),
        doc: "Two-argument arctangent of f64",
    },
    // Hyperbolic functions
    Intrinsic {
        name: "sinh_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::SinhF64),
        mlir_op: Some("math.sinh"),
        doc: "Hyperbolic sine of f64",
    },
    Intrinsic {
        name: "cosh_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CoshF64),
        mlir_op: Some("math.cosh"),
        doc: "Hyperbolic cosine of f64",
    },
    Intrinsic {
        name: "tanh_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::TanhF64),
        mlir_op: Some("math.tanh"),
        doc: "Hyperbolic tangent of f64",
    },
    Intrinsic {
        name: "asinh_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AsinhF64),
        mlir_op: Some("math.asinh"),
        doc: "Inverse hyperbolic sine of f64",
    },
    Intrinsic {
        name: "acosh_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AcoshF64),
        mlir_op: Some("math.acosh"),
        doc: "Inverse hyperbolic cosine of f64",
    },
    Intrinsic {
        name: "atanh_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AtanhF64),
        mlir_op: Some("math.atanh"),
        doc: "Inverse hyperbolic tangent of f64",
    },
    // Exponential and logarithmic functions
    Intrinsic {
        name: "exp_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::ExpF64),
        mlir_op: Some("math.exp"),
        doc: "Exponential e^x of f64",
    },
    Intrinsic {
        name: "exp2_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Exp2F64),
        mlir_op: Some("math.exp2"),
        doc: "Base-2 exponential 2^x of f64",
    },
    Intrinsic {
        name: "expm1_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Expm1F64),
        mlir_op: Some("math.expm1"),
        doc: "Exponential e^x - 1 of f64 (accurate for small x)",
    },
    Intrinsic {
        name: "log_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::LogF64),
        mlir_op: Some("math.log"),
        doc: "Natural logarithm of f64",
    },
    Intrinsic {
        name: "log2_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Log2F64),
        mlir_op: Some("math.log2"),
        doc: "Base-2 logarithm of f64",
    },
    Intrinsic {
        name: "log10_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Log10F64),
        mlir_op: Some("math.log10"),
        doc: "Base-10 logarithm of f64",
    },
    Intrinsic {
        name: "log1p_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Log1pF64),
        mlir_op: Some("math.log1p"),
        doc: "Natural log of (1 + x) for f64 (accurate for small x)",
    },
    // Power and special functions
    Intrinsic {
        name: "powi_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::PowiF64),
        mlir_op: Some("llvm.intr.powi"),
        doc: "Power x^n where n is integer",
    },
    Intrinsic {
        name: "cbrt_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CbrtF64),
        mlir_op: Some("math.cbrt"),
        doc: "Cube root of f64",
    },
    Intrinsic {
        name: "hypot_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::HypotF64),
        mlir_op: Some("math.hypot"),
        doc: "Hypotenuse sqrt(x² + y²) of f64",
    },
    Intrinsic {
        name: "fma_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FmaF64),
        mlir_op: Some("math.fma"),
        doc: "Fused multiply-add (a * b + c) of f64",
    },
    Intrinsic {
        name: "copysign_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CopysignF64),
        mlir_op: Some("math.copysign"),
        doc: "Copy sign from y to x for f64",
    },
    Intrinsic {
        name: "min_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::MinnumF64),
        mlir_op: Some("arith.minnumf"),
        doc: "Minimum of two f64 (NaN-propagating)",
    },
    Intrinsic {
        name: "minnum_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::MinnumF64),
        mlir_op: Some("arith.minnumf"),
        doc: "Alias for min_f64 - NaN-propagating minimum",
    },
    Intrinsic {
        name: "max_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::MaxnumF64),
        mlir_op: Some("arith.maxnumf"),
        doc: "Maximum of two f64 (NaN-propagating)",
    },
    Intrinsic {
        name: "maxnum_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::MaxnumF64),
        mlir_op: Some("arith.maxnumf"),
        doc: "Alias for max_f64 - NaN-propagating maximum",
    },
    // F64 additional functions
    Intrinsic {
        name: "fmod_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FmodF64),
        mlir_op: Some("llvm.fmod.f64"),
        doc: "Floating-point remainder (IEEE 754)",
    },
    Intrinsic {
        name: "remainder_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::RemainderF64),
        mlir_op: Some("llvm.remainder.f64"),
        doc: "IEEE 754 remainder operation",
    },
    Intrinsic {
        name: "fdim_f64",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FdimF64),
        mlir_op: Some("llvm.fdim.f64"),
        doc: "Positive difference: max(x-y, 0)",
    },
    Intrinsic {
        name: "exp10",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Generic, IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::Exp10,
        mlir_op: None,
        doc: "Base-ten exponential in the declared binary32 or binary64 precision",
    },
    Intrinsic {
        name: "remquo",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Generic, IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::RemQuo,
        mlir_op: None,
        doc: "Nearest-even remainder and signed low seven quotient bits, zero quotient on domain errors",
    },
    // Both public operations require the same checked VBC representation.
    // A spelling must never authorize an identity move between arbitrary types.
    Intrinsic {
        name: "transmute",
        category: IntrinsicCategory::Conversion,
        hints: &[IntrinsicHint::Generic, IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ScalarBitcast,
        mlir_op: None,
        doc: "Transfer the bits of equal-width numeric scalars using both type witnesses",
    },
    Intrinsic {
        name: "bitcast",
        category: IntrinsicCategory::Conversion,
        hints: &[IntrinsicHint::Generic, IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::ScalarBitcast,
        mlir_op: None,
        doc: "Reinterpret equal-width scalar payloads under their source and destination declarations",
    },
    Intrinsic {
        name: "f64_to_bits",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::F64ToBits),
        mlir_op: Some("arith.bitcast"),
        doc: "Reinterpret f64 bits as u64",
    },
    Intrinsic {
        name: "f64_from_bits",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::F64FromBits),
        mlir_op: Some("arith.bitcast"),
        doc: "Reinterpret u64 bits as f64",
    },
    // Float special values
    Intrinsic {
        name: "f64_infinity",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("arith.constant"),
        doc: "Positive infinity for f64",
    },
    Intrinsic {
        name: "f64_neg_infinity",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("arith.constant"),
        doc: "Negative infinity for f64",
    },
    Intrinsic {
        name: "f64_nan",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("arith.constant"),
        doc: "NaN (Not a Number) for f64",
    },
    Intrinsic {
        name: "is_nan_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::IsNan),
        mlir_op: Some("arith.cmpf uno"),
        doc: "Check if f64 is NaN",
    },
    Intrinsic {
        // FLOAT-CLASSIFY-1 — three predicates that were nil. Emit the
        // dedicated MathExtended classification opcodes (interp handlers +
        // AOT special-case lowering in verum_codegen).
        name: "is_subnormal_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::IsSubnormalF64),
        mlir_op: None,
        doc: "Check if f64 is subnormal",
    },
    Intrinsic {
        name: "is_sign_negative_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::IsSignNegativeF64),
        mlir_op: None,
        doc: "Check if f64 sign bit is set",
    },
    Intrinsic {
        name: "is_sign_positive_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::IsSignPositiveF64),
        mlir_op: None,
        doc: "Check if f64 sign bit is clear",
    },
    Intrinsic {
        name: "is_infinite_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::IsInf),
        mlir_op: Some("arith.cmpf ord"),
        doc: "Check if f64 is infinite",
    },
    Intrinsic {
        name: "is_finite_f64",
        category: IntrinsicCategory::Math,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::IsFinite),
        mlir_op: None,
        doc: "Check if f64 is finite (not NaN or infinity)",
    },
    // =========================================================================
    // Byte Conversion Intrinsics
    // =========================================================================
    // Generic byte conversion intrinsics (default to 8 bytes = 64-bit)
    Intrinsic {
        name: "to_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 8),
        mlir_op: None,
        doc: "Convert value to little-endian bytes (generic)",
    },
    Intrinsic {
        name: "from_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 8),
        mlir_op: None,
        doc: "Convert little-endian bytes to value (generic)",
    },
    Intrinsic {
        name: "to_be_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToBeBytes, 8),
        mlir_op: None,
        doc: "Convert value to big-endian bytes (generic)",
    },
    Intrinsic {
        name: "from_be_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromBeBytes, 8),
        mlir_op: None,
        doc: "Convert big-endian bytes to value (generic)",
    },
    // Generic byte conversion (native endian = little-endian on x86_64/aarch64)
    Intrinsic {
        name: "int_to_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 8),
        mlir_op: None,
        doc: "Convert Int to native-endian bytes (alias for int_to_le_bytes)",
    },
    // Type-specific byte conversion intrinsics (8 bytes = 64-bit Int)
    Intrinsic {
        name: "int_to_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 8),
        mlir_op: None,
        doc: "Convert Int to little-endian bytes",
    },
    Intrinsic {
        name: "int_from_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 8),
        mlir_op: None,
        doc: "Convert little-endian bytes to Int",
    },
    Intrinsic {
        name: "int_to_be_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToBeBytes, 8),
        mlir_op: None,
        doc: "Convert Int to big-endian bytes",
    },
    Intrinsic {
        name: "int_from_be_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromBeBytes, 8),
        mlir_op: None,
        doc: "Convert big-endian bytes to Int",
    },
    Intrinsic {
        name: "u64_to_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 8),
        mlir_op: None,
        doc: "Convert u64 to little-endian bytes",
    },
    Intrinsic {
        name: "u64_from_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 8),
        mlir_op: None,
        doc: "Convert little-endian bytes to u64",
    },
    Intrinsic {
        name: "i32_to_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 4),
        mlir_op: None,
        doc: "Convert i32 to little-endian bytes",
    },
    Intrinsic {
        name: "i32_from_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 4),
        mlir_op: None,
        doc: "Convert little-endian bytes to i32",
    },
    Intrinsic {
        name: "u32_to_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 4),
        mlir_op: None,
        doc: "Convert u32 to little-endian bytes",
    },
    Intrinsic {
        name: "u32_from_le_bytes",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 4),
        mlir_op: None,
        doc: "Convert little-endian bytes to u32",
    },
    // Width-specific byte conversion intrinsics (named by width suffix)
    Intrinsic {
        name: "to_le_bytes_2",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 2),
        mlir_op: None,
        doc: "Convert value to 2 little-endian bytes",
    },
    Intrinsic {
        name: "to_le_bytes_4",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 4),
        mlir_op: None,
        doc: "Convert value to 4 little-endian bytes",
    },
    Intrinsic {
        name: "to_le_bytes_8",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToLeBytes, 8),
        mlir_op: None,
        doc: "Convert value to 8 little-endian bytes",
    },
    Intrinsic {
        name: "to_be_bytes_2",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToBeBytes, 2),
        mlir_op: None,
        doc: "Convert value to 2 big-endian bytes",
    },
    Intrinsic {
        name: "to_be_bytes_4",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToBeBytes, 4),
        mlir_op: None,
        doc: "Convert value to 4 big-endian bytes",
    },
    Intrinsic {
        name: "to_be_bytes_8",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToBeBytes, 8),
        mlir_op: None,
        doc: "Convert value to 8 big-endian bytes",
    },
    Intrinsic {
        name: "from_le_bytes_2",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 2),
        mlir_op: None,
        doc: "Convert 2 little-endian bytes to value",
    },
    Intrinsic {
        name: "from_le_bytes_4",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 4),
        mlir_op: None,
        doc: "Convert 4 little-endian bytes to value",
    },
    Intrinsic {
        name: "from_le_bytes_8",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromLeBytes, 8),
        mlir_op: None,
        doc: "Convert 8 little-endian bytes to value",
    },
    Intrinsic {
        name: "from_be_bytes_2",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromBeBytes, 2),
        mlir_op: None,
        doc: "Convert 2 big-endian bytes to value",
    },
    Intrinsic {
        name: "from_be_bytes_4",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromBeBytes, 4),
        mlir_op: None,
        doc: "Convert 4 big-endian bytes to value",
    },
    Intrinsic {
        name: "from_be_bytes_8",
        category: IntrinsicCategory::ByteConversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::FromBeBytes, 8),
        mlir_op: None,
        doc: "Convert 8 big-endian bytes to value",
    },
    // =========================================================================
    // Char Intrinsics
    // =========================================================================
    Intrinsic {
        name: "char_is_alphabetic",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsAlphabetic),
        mlir_op: None,
        doc: "Check if char is alphabetic",
    },
    Intrinsic {
        name: "char_is_numeric",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsNumeric),
        mlir_op: None,
        doc: "Check if char is numeric (digit)",
    },
    Intrinsic {
        name: "char_is_whitespace",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsWhitespace),
        mlir_op: None,
        doc: "Check if char is whitespace",
    },
    Intrinsic {
        name: "char_is_control",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsControl),
        mlir_op: None,
        doc: "Check if char is control character",
    },
    Intrinsic {
        name: "char_is_uppercase",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsUppercase),
        mlir_op: None,
        doc: "Check if char is uppercase",
    },
    Intrinsic {
        name: "char_is_lowercase",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsLowercase),
        mlir_op: None,
        doc: "Check if char is lowercase",
    },
    Intrinsic {
        name: "char_to_uppercase",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharToUppercase),
        mlir_op: None,
        doc: "Convert char to uppercase",
    },
    Intrinsic {
        name: "char_to_lowercase",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharToLowercase),
        mlir_op: None,
        doc: "Convert char to lowercase",
    },
    Intrinsic {
        name: "char_encode_utf8",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,  // char, buffer
        return_count: 1, // bytes written
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharEncodeUtf8),
        mlir_op: None,
        doc: "Encode char as UTF-8 bytes",
    },
    Intrinsic {
        name: "char_escape_debug",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharEscapeDebug),
        mlir_op: None,
        doc: "Escape char for debug output",
    },
    Intrinsic {
        name: "char_general_category",
        category: IntrinsicCategory::Char,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,  // char
        return_count: 1, // Unicode general-category code (Int)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharGeneralCategory),
        mlir_op: None,
        doc: "Get the Unicode general-category code of a character",
    },
    // =========================================================================
    // Float32 Intrinsics
    // =========================================================================
    Intrinsic {
        name: "add_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::AddF),
        mlir_op: Some("arith.addf"),
        doc: "Add two f32 values",
    },
    Intrinsic {
        name: "sub_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::SubF),
        mlir_op: Some("arith.subf"),
        doc: "Subtract two f32 values",
    },
    Intrinsic {
        name: "mul_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::MulF),
        mlir_op: Some("arith.mulf"),
        doc: "Multiply two f32 values",
    },
    Intrinsic {
        name: "div_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::DivF),
        mlir_op: Some("arith.divf"),
        doc: "Divide two f32 values",
    },
    Intrinsic {
        name: "neg_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::NegF),
        mlir_op: Some("arith.negf"),
        doc: "Negate an f32 value",
    },
    Intrinsic {
        name: "sqrt_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::SqrtF32),
        mlir_op: Some("math.sqrt"),
        doc: "Square root of f32",
    },
    Intrinsic {
        name: "abs_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AbsF32),
        mlir_op: Some("math.absf"),
        doc: "Absolute value of f32",
    },
    Intrinsic {
        name: "floor_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FloorF32),
        mlir_op: Some("math.floor"),
        doc: "Floor of f32",
    },
    Intrinsic {
        name: "ceil_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CeilF32),
        mlir_op: Some("math.ceil"),
        doc: "Ceiling of f32",
    },
    Intrinsic {
        name: "round_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::RoundF32),
        mlir_op: Some("math.round"),
        doc: "Round f32 to nearest integer",
    },
    Intrinsic {
        name: "trunc_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::TruncF32),
        mlir_op: Some("math.trunc"),
        doc: "Truncate f32 towards zero",
    },
    // ==========================================================================
    // F32 Trigonometric Functions
    // Uses LLVM intrinsics (llvm.sin.f32, etc.) - no libc dependency
    // ==========================================================================
    Intrinsic {
        name: "sin_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::SinF32),
        mlir_op: Some("llvm.sin.f32"),
        doc: "Sine of f32 (radians)",
    },
    Intrinsic {
        name: "cos_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CosF32),
        mlir_op: Some("llvm.cos.f32"),
        doc: "Cosine of f32 (radians)",
    },
    Intrinsic {
        name: "tan_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::TanF32),
        mlir_op: Some("llvm.tan.f32"),
        doc: "Tangent of f32 (radians)",
    },
    Intrinsic {
        name: "asin_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AsinF32),
        mlir_op: Some("llvm.asin.f32"),
        doc: "Arcsine of f32",
    },
    Intrinsic {
        name: "acos_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AcosF32),
        mlir_op: Some("llvm.acos.f32"),
        doc: "Arccosine of f32",
    },
    Intrinsic {
        name: "atan_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AtanF32),
        mlir_op: Some("llvm.atan.f32"),
        doc: "Arctangent of f32",
    },
    Intrinsic {
        name: "atan2_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Atan2F32),
        mlir_op: Some("llvm.atan2.f32"),
        doc: "Two-argument arctangent of f32",
    },
    // ==========================================================================
    // F32 Hyperbolic Functions
    // ==========================================================================
    Intrinsic {
        name: "sinh_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::SinhF32),
        mlir_op: Some("llvm.sinh.f32"),
        doc: "Hyperbolic sine of f32",
    },
    Intrinsic {
        name: "cosh_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CoshF32),
        mlir_op: Some("llvm.cosh.f32"),
        doc: "Hyperbolic cosine of f32",
    },
    Intrinsic {
        name: "tanh_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::TanhF32),
        mlir_op: Some("llvm.tanh.f32"),
        doc: "Hyperbolic tangent of f32",
    },
    Intrinsic {
        name: "asinh_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AsinhF32),
        mlir_op: Some("llvm.asinh.f32"),
        doc: "Inverse hyperbolic sine of f32",
    },
    Intrinsic {
        name: "acosh_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AcoshF32),
        mlir_op: Some("llvm.acosh.f32"),
        doc: "Inverse hyperbolic cosine of f32",
    },
    Intrinsic {
        name: "atanh_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::AtanhF32),
        mlir_op: Some("llvm.atanh.f32"),
        doc: "Inverse hyperbolic tangent of f32",
    },
    // ==========================================================================
    // F32 Exponential and Logarithmic Functions
    // ==========================================================================
    Intrinsic {
        name: "exp_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::ExpF32),
        mlir_op: Some("llvm.exp.f32"),
        doc: "Exponential e^x of f32",
    },
    Intrinsic {
        name: "exp2_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Exp2F32),
        mlir_op: Some("llvm.exp2.f32"),
        doc: "Base-2 exponential 2^x of f32",
    },
    Intrinsic {
        name: "expm1_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Expm1F32),
        mlir_op: Some("llvm.expm1.f32"),
        doc: "Exponential e^x - 1 of f32 (accurate for small x)",
    },
    Intrinsic {
        name: "log_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::LogF32),
        mlir_op: Some("llvm.log.f32"),
        doc: "Natural logarithm of f32",
    },
    Intrinsic {
        name: "log2_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Log2F32),
        mlir_op: Some("llvm.log2.f32"),
        doc: "Base-2 logarithm of f32",
    },
    Intrinsic {
        name: "log10_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Log10F32),
        mlir_op: Some("llvm.log10.f32"),
        doc: "Base-10 logarithm of f32",
    },
    Intrinsic {
        name: "log1p_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::Log1pF32),
        mlir_op: Some("llvm.log1p.f32"),
        doc: "ln(1 + x) of f32 (accurate for small x)",
    },
    // ==========================================================================
    // F32 Power and Special Functions
    // ==========================================================================
    Intrinsic {
        name: "cbrt_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CbrtF32),
        mlir_op: Some("llvm.cbrt.f32"),
        doc: "Cube root of f32",
    },
    Intrinsic {
        name: "hypot_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::HypotF32),
        mlir_op: Some("llvm.hypot.f32"),
        doc: "Hypotenuse sqrt(x^2 + y^2) of f32",
    },
    Intrinsic {
        name: "fma_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FmaF32),
        mlir_op: Some("llvm.fma.f32"),
        doc: "Fused multiply-add (a * b + c) of f32",
    },
    Intrinsic {
        name: "copysign_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::CopysignF32),
        mlir_op: Some("llvm.copysign.f32"),
        doc: "Copy sign from y to x for f32",
    },
    Intrinsic {
        name: "powi_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::PowiF32),
        mlir_op: Some("llvm.powi.f32.i32"),
        doc: "Power x^n with integer exponent for f32",
    },
    Intrinsic {
        name: "minnum_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::MinnumF32),
        mlir_op: Some("llvm.minnum.f32"),
        doc: "NaN-propagating minimum of two f32",
    },
    Intrinsic {
        name: "maxnum_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::MaxnumF32),
        mlir_op: Some("llvm.maxnum.f32"),
        doc: "NaN-propagating maximum of two f32",
    },
    // F32 additional functions
    Intrinsic {
        name: "fmod_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FmodF32),
        mlir_op: Some("llvm.fmod.f32"),
        doc: "Floating-point remainder (IEEE 754) for f32",
    },
    Intrinsic {
        name: "remainder_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::RemainderF32),
        mlir_op: Some("llvm.remainder.f32"),
        doc: "IEEE 754 remainder operation for f32",
    },
    Intrinsic {
        name: "fdim_f32",
        category: IntrinsicCategory::Float32,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::ConstEval],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MathExtendedOpcode(MathSubOpcode::FdimF32),
        mlir_op: Some("llvm.fdim.f32"),
        doc: "Positive difference: max(x-y, 0) for f32",
    },
    Intrinsic {
        name: "f32_to_bits",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::F32ToBits),
        mlir_op: Some("arith.bitcast"),
        doc: "Reinterpret f32 bits as u32",
    },
    Intrinsic {
        name: "f32_from_bits",
        category: IntrinsicCategory::Conversion,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::F32FromBits),
        mlir_op: Some("arith.bitcast"),
        doc: "Reinterpret u32 bits as f32",
    },
    Intrinsic {
        name: "f32_infinity",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("arith.constant"),
        doc: "Positive infinity for f32",
    },
    Intrinsic {
        name: "f32_neg_infinity",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("arith.constant"),
        doc: "Negative infinity for f32",
    },
    Intrinsic {
        name: "f32_nan",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::CompileTimeConstant,
        mlir_op: Some("arith.constant"),
        doc: "NaN (Not a Number) for f32",
    },
    Intrinsic {
        name: "is_nan_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        // Width 4 selects the F32 sub-op — see `is_infinite_f32` for why the
        // width has to be carried here. NaN-ness alone survives narrowing
        // either way, but routing it through the same mechanism keeps the
        // three float-classification intrinsics honest about their operand.
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::IsNan, 4),
        mlir_op: Some("arith.cmpf uno"),
        doc: "Check if f32 is NaN",
    },
    Intrinsic {
        name: "is_infinite_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        // Width-carrying, unlike the f64 twin: `InlineSequence` hands the
        // emitter `ptr_elem_stride`, which is 8 for every non-pointer
        // intrinsic, so an f32 entry registered that way is indistinguishable
        // from its f64 twin and silently lowers to the F64 sub-op. Width 4 is
        // the marker (a stride is only ever 8, or 1 for byte buffers).
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::IsInf, 4),
        mlir_op: Some("arith.cmpf ord"),
        doc: "Check if f32 is infinite",
    },
    Intrinsic {
        // The f32 twin of `is_finite_f64`. Absent until T0422: the
        // IsFiniteF32 sub-op and its interpreter arm existed with no registry
        // entry able to reach them, so the arm was unreachable by
        // construction.
        name: "is_finite_f32",
        category: IntrinsicCategory::Float32,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::IsFinite, 4),
        mlir_op: None,
        doc: "Check if f32 is finite (not NaN or infinity)",
    },
    Intrinsic {
        name: "eq_f32",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::EqF),
        mlir_op: Some("arith.cmpf oeq"),
        doc: "Compare two f32 for equality",
    },
    Intrinsic {
        name: "lt_f32",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LtF),
        mlir_op: Some("arith.cmpf olt"),
        doc: "Compare two f32: less than",
    },
    Intrinsic {
        name: "le_f32",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::LeF),
        mlir_op: Some("arith.cmpf ole"),
        doc: "Compare two f32: less than or equal",
    },
    Intrinsic {
        name: "gt_f32",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GtF),
        mlir_op: Some("arith.cmpf ogt"),
        doc: "Compare two f32: greater than",
    },
    Intrinsic {
        name: "ge_f32",
        category: IntrinsicCategory::Comparison,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Inline,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GeF),
        mlir_op: Some("arith.cmpf oge"),
        doc: "Compare two f32: greater than or equal",
    },
    // =========================================================================
    // SIMD Vector Intrinsics
    // =========================================================================
    // --- Vector Creation ---
    Intrinsic {
        name: "simd_splat_lanes",
        category: IntrinsicCategory::Simd,
        hints: &[IntrinsicHint::Inline, IntrinsicHint::Generic],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::FixedArraySplat,
        mlir_op: None,
        doc: "Broadcast one value into the declared fixed array of SIMD lanes",
    },
    Intrinsic {
        name: "simd_splat",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // scalar value
        return_count: 1, // vector with all lanes = value
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdSplat),
        mlir_op: Some("vector.splat"),
        doc: "Broadcast scalar to all vector lanes",
    },
    Intrinsic {
        name: "simd_extract",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,  // vector, lane index
        return_count: 1, // scalar value
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdExtract),
        mlir_op: Some("vector.extractelement"),
        doc: "Extract scalar from vector lane",
    },
    Intrinsic {
        name: "simd_insert",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3,  // vector, lane index, value
        return_count: 1, // new vector
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdInsert),
        mlir_op: Some("vector.insertelement"),
        doc: "Insert scalar into vector lane",
    },
    // --- Arithmetic Operations ---
    Intrinsic {
        name: "simd_add",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdAdd),
        mlir_op: Some("arith.addf"),
        doc: "Element-wise vector addition",
    },
    Intrinsic {
        name: "simd_sub",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdSub),
        mlir_op: Some("arith.subf"),
        doc: "Element-wise vector subtraction",
    },
    Intrinsic {
        name: "simd_mul",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMul),
        mlir_op: Some("arith.mulf"),
        doc: "Element-wise vector multiplication",
    },
    Intrinsic {
        name: "simd_div",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdDiv),
        mlir_op: Some("arith.divf"),
        doc: "Element-wise vector division",
    },
    Intrinsic {
        name: "simd_neg",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdNeg),
        mlir_op: Some("arith.negf"),
        doc: "Element-wise vector negation",
    },
    Intrinsic {
        name: "simd_abs",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdAbs),
        mlir_op: Some("math.absf"),
        doc: "Element-wise vector absolute value",
    },
    Intrinsic {
        name: "simd_sqrt",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdSqrt),
        mlir_op: Some("math.sqrt"),
        doc: "Element-wise vector square root",
    },
    Intrinsic {
        name: "simd_fma",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3, // a, b, c -> a * b + c
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdFma),
        mlir_op: Some("math.fma"),
        doc: "Fused multiply-add: a * b + c (single rounding)",
    },
    Intrinsic {
        name: "simd_min",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMin),
        mlir_op: Some("arith.minnumf"),
        doc: "Element-wise vector minimum",
    },
    Intrinsic {
        name: "simd_max",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMax),
        mlir_op: Some("arith.maxnumf"),
        doc: "Element-wise vector maximum",
    },
    // --- Reductions ---
    Intrinsic {
        name: "simd_reduce_add",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1, // scalar
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceAdd),
        mlir_op: Some("vector.reduction <add>"),
        doc: "Horizontal sum of all vector lanes",
    },
    Intrinsic {
        name: "simd_reduce_mul",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceMul),
        mlir_op: Some("vector.reduction <mul>"),
        doc: "Horizontal product of all vector lanes",
    },
    Intrinsic {
        name: "simd_reduce_min",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceMin),
        mlir_op: Some("vector.reduction <minnumf>"),
        doc: "Horizontal minimum of all vector lanes",
    },
    Intrinsic {
        name: "simd_reduce_max",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceMax),
        mlir_op: Some("vector.reduction <maxnumf>"),
        doc: "Horizontal maximum of all vector lanes",
    },
    // SIMD-REDUCE-BITWISE-REGISTRY-1: the bitwise reductions were declared
    // in core/intrinsics/simd.vr and implemented by BOTH interpreters
    // (handlers/simd_extended.rs) since day 1, but had no registry rows —
    // every call lowered to LoadNil. Registered 2026-07-16 alongside the
    // AOT ReduceAnd/Or/Xor arms (T0116 family; pinned by
    // core-tests/intrinsics/simd/regression_test.vr).
    Intrinsic {
        name: "simd_reduce_and",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceAnd),
        mlir_op: Some("vector.reduction <and>"),
        doc: "Horizontal bitwise AND of all vector lanes",
    },
    Intrinsic {
        name: "simd_reduce_or",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceOr),
        mlir_op: Some("vector.reduction <or>"),
        doc: "Horizontal bitwise OR of all vector lanes",
    },
    Intrinsic {
        name: "simd_reduce_xor",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdReduceXor),
        mlir_op: Some("vector.reduction <xor>"),
        doc: "Horizontal bitwise XOR of all vector lanes",
    },
    // --- Comparisons (return masks) ---
    Intrinsic {
        name: "simd_cmp_eq",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1, // mask
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCmpEq),
        mlir_op: Some("arith.cmpf oeq"),
        doc: "Element-wise equality comparison, returns mask",
    },
    Intrinsic {
        name: "simd_cmp_ne",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCmpNe),
        mlir_op: Some("arith.cmpf one"),
        doc: "Element-wise not-equal comparison, returns mask",
    },
    Intrinsic {
        name: "simd_cmp_lt",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCmpLt),
        mlir_op: Some("arith.cmpf olt"),
        doc: "Element-wise less-than comparison, returns mask",
    },
    Intrinsic {
        name: "simd_cmp_le",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCmpLe),
        mlir_op: Some("arith.cmpf ole"),
        doc: "Element-wise less-or-equal comparison, returns mask",
    },
    Intrinsic {
        name: "simd_cmp_gt",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCmpGt),
        mlir_op: Some("arith.cmpf ogt"),
        doc: "Element-wise greater-than comparison, returns mask",
    },
    Intrinsic {
        name: "simd_cmp_ge",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCmpGe),
        mlir_op: Some("arith.cmpf oge"),
        doc: "Element-wise greater-or-equal comparison, returns mask",
    },
    Intrinsic {
        name: "simd_select",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3, // mask, if_true, if_false
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdSelect),
        mlir_op: Some("arith.select"),
        doc: "Conditional select: mask ? if_true : if_false",
    },
    // --- Memory Operations ---
    Intrinsic {
        name: "simd_load_aligned",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // ptr
        return_count: 1, // vector
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdLoadAligned),
        mlir_op: Some("vector.load"),
        doc: "Load vector from aligned memory",
    },
    Intrinsic {
        name: "simd_load_unaligned",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdLoadUnaligned),
        mlir_op: Some("vector.load unaligned"),
        doc: "Load vector from unaligned memory",
    },
    Intrinsic {
        name: "simd_store_aligned",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2, // ptr, vector
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdStoreAligned),
        mlir_op: Some("vector.store"),
        doc: "Store vector to aligned memory",
    },
    Intrinsic {
        name: "simd_store_unaligned",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdStoreUnaligned),
        mlir_op: Some("vector.store unaligned"),
        doc: "Store vector to unaligned memory",
    },
    Intrinsic {
        name: "simd_masked_load",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,  // ptr, mask
        return_count: 1, // vector (inactive lanes become zero)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMaskedLoad),
        mlir_op: Some("vector.maskedload"),
        doc: "Load vector with mask (inactive lanes become zero)",
    },
    Intrinsic {
        name: "simd_masked_store",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3, // ptr, mask, vector
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMaskedStore),
        mlir_op: Some("vector.maskedstore"),
        doc: "Store vector with mask (inactive lanes skipped)",
    },
    // --- Shuffles and Permutes ---
    Intrinsic {
        name: "simd_shuffle",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3, // vec1, vec2, indices (compile-time constant)
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdShuffle),
        mlir_op: Some("vector.shuffle"),
        doc: "Shuffle elements from two vectors using constant indices",
    },
    Intrinsic {
        name: "simd_gather",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2, // base_ptr, index_vector
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdGather),
        mlir_op: Some("vector.gather"),
        doc: "Gather: indexed load from memory",
    },
    Intrinsic {
        name: "simd_scatter",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::MemoryEffect,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 3, // base_ptr, index_vector, value_vector
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdScatter),
        mlir_op: Some("vector.scatter"),
        doc: "Scatter: indexed store to memory",
    },
    // --- Mask Operations ---
    Intrinsic {
        name: "simd_mask_all",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 0,
        return_count: 1, // all-true mask
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMaskAll),
        mlir_op: Some("vector.constant_mask"),
        doc: "Create all-true mask (all lanes active)",
    },
    Intrinsic {
        name: "simd_mask_none",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 0,
        return_count: 1, // all-false mask
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMaskNone),
        mlir_op: Some("vector.constant_mask"),
        doc: "Create all-false mask (no lanes active)",
    },
    Intrinsic {
        name: "simd_mask_count",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // mask
        return_count: 1, // count of active lanes
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMaskCount),
        mlir_op: Some("llvm.intr.ctpop"),
        doc: "Count number of active lanes in mask",
    },
    Intrinsic {
        name: "simd_mask_any",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1, // bool
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdMaskAny),
        mlir_op: Some("vector.reduction <or>"),
        doc: "Check if any mask lane is active",
    },
    // --- Bitwise Operations ---
    Intrinsic {
        name: "simd_bitwise_and",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdBitwiseAnd),
        mlir_op: Some("arith.andi"),
        doc: "Element-wise bitwise AND",
    },
    Intrinsic {
        name: "simd_bitwise_or",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdBitwiseOr),
        mlir_op: Some("arith.ori"),
        doc: "Element-wise bitwise OR",
    },
    Intrinsic {
        name: "simd_bitwise_xor",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdBitwiseXor),
        mlir_op: Some("arith.xori"),
        doc: "Element-wise bitwise XOR",
    },
    Intrinsic {
        name: "simd_bitwise_not",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdBitwiseNot),
        mlir_op: None, // XOR with all-ones
        doc: "Element-wise bitwise NOT",
    },
    Intrinsic {
        name: "simd_shift_left",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2, // vector, shift_amount
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdShiftLeft),
        mlir_op: Some("arith.shli"),
        doc: "Element-wise left shift",
    },
    Intrinsic {
        name: "simd_shift_right",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdShiftRight),
        mlir_op: Some("arith.shrsi"), // arithmetic shift for signed
        doc: "Element-wise right shift (arithmetic for signed)",
    },
    Intrinsic {
        name: "simd_cast",
        category: IntrinsicCategory::Simd,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::Inline,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // source vector
        return_count: 1, // target vector (different element type)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SimdCast),
        mlir_op: Some("arith.sitofp"), // or other casts based on types
        doc: "Element-wise type conversion",
    },
    // =========================================================================
    // Basic Tensor Operations (Direct Opcodes)
    // =========================================================================
    // Tensor Creation
    Intrinsic {
        name: "TENSOR_NEW",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // shape, dtype
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::NewFromArgs),
        mlir_op: Some("verum.tensor_new"),
        doc: "Create uninitialized tensor with shape and dtype",
    },
    Intrinsic {
        name: "TENSOR_FILL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3, // shape, value, dtype
        return_count: 1,
        // Phase 4 of sub-opcode refactor (2026-05-02): canonical
        // bytecode home is `Instruction::TensorExtended` with
        // `TensorSubOpcode::FillFromArgs` (0x0E).  The legacy
        // `Opcode::TensorFull` (0xFE top-level) remains alive in
        // the compatibility decoder + AOT lowering arm but no
        // active codegen path references it.  Mirrors the parallel
        // migration of TENSOR_FROM_SLICE / TENSOR_FROM_DATA.
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::FillFromArgs),
        mlir_op: Some("verum.tensor_fill"),
        doc: "Create tensor filled with a scalar value",
    },
    Intrinsic {
        name: "TENSOR_FROM_SLICE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3, // data, shape, dtype
        return_count: 1,
        // Phase 4 of sub-opcode refactor (2026-05-02): canonical
        // bytecode home is `Instruction::TensorExtended` with
        // `TensorSubOpcode::FromSliceArgs` (0x0F).  The legacy
        // `Opcode::TensorFromSlice` (0xFF top-level) is kept alive
        // by the compatibility decoder but no longer referenced
        // from active codegen paths.  This change removes the last
        // registry-side reference and unblocks future reclamation
        // of the 0xFF Opcode byte for a new dedicated gateway.
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::FromSliceArgs),
        mlir_op: Some("verum.tensor_from_slice"),
        doc: "Create tensor from slice data",
    },
    Intrinsic {
        name: "TENSOR_FROM_DATA",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3, // data, shape, device
        return_count: 1,
        // Same Phase 4 migration as TENSOR_FROM_SLICE above — the
        // semantic is identical at the bytecode layer; the registry
        // distinguishes by name + mlir_op for backend dispatch.
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::FromSliceArgs),
        mlir_op: Some("verum.tensor_from_data"),
        doc: "Create tensor from data array",
    },
    Intrinsic {
        name: "TENSOR_ARANGE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 4, // start, end, step, device
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Arange),
        mlir_op: Some("verum.tensor_arange"),
        doc: "Create tensor with evenly spaced values",
    },
    Intrinsic {
        name: "TENSOR_LINSPACE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 4, // start, end, num, device
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Linspace),
        mlir_op: Some("verum.tensor_linspace"),
        doc: "Create tensor with linearly spaced values",
    },
    Intrinsic {
        name: "TENSOR_RAND",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // shape (List register)
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Rand, 0),
        mlir_op: Some("verum.tensor_rand"),
        doc: "Create tensor with uniform random values in [0, 1)",
    },
    Intrinsic {
        name: "TENSOR_RANDN",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3, // shape, key, device
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Rand, 1),
        mlir_op: Some("verum.tensor_randn"),
        doc: "Create tensor with standard normal random values",
    },
    Intrinsic {
        name: "TENSOR_RANDINT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 5, // shape, low, high, key, device
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Rand, 2),
        mlir_op: Some("verum.tensor_randint"),
        doc: "Create tensor with random integers in [low, high)",
    },
    Intrinsic {
        name: "TENSOR_CLONE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Clone),
        mlir_op: Some("verum.tensor_clone"),
        doc: "Create a copy of a tensor",
    },
    Intrinsic {
        name: "TENSOR_EYE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // n, device
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Identity),
        mlir_op: Some("verum.tensor_eye"),
        doc: "Create identity matrix",
    },
    // Tensor Shape Operations
    Intrinsic {
        name: "TENSOR_RESHAPE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, new_shape
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ReshapeFromArgs),
        mlir_op: Some("verum.tensor_reshape"),
        doc: "Reshape tensor to new shape",
    },
    Intrinsic {
        name: "TENSOR_TRANSPOSE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TransposeFromArgs),
        mlir_op: Some("verum.tensor_transpose"),
        doc: "Transpose tensor (swap last two dimensions)",
    },
    Intrinsic {
        name: "TENSOR_PERMUTE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, dims
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Permute),
        mlir_op: Some("verum.tensor_permute"),
        doc: "Permute tensor dimensions",
    },
    Intrinsic {
        name: "TENSOR_SLICE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, ranges
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SliceFromArgs),
        mlir_op: Some("verum.tensor_slice"),
        doc: "Slice tensor along dimensions",
    },
    Intrinsic {
        name: "TENSOR_INDEX",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, indices
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Index, 0),
        mlir_op: Some("verum.tensor_index"),
        doc: "Index into tensor",
    },
    Intrinsic {
        name: "TENSOR_INDEX_SELECT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, axis, indices
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Index, 1),
        mlir_op: Some("verum.tensor_index_select"),
        doc: "Select indices along axis",
    },
    Intrinsic {
        name: "TENSOR_GATHER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, axis, indices
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Gather),
        mlir_op: Some("verum.tensor_gather"),
        doc: "Gather elements along axis",
    },
    Intrinsic {
        name: "TENSOR_CONCAT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tensors, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Concat),
        mlir_op: Some("verum.tensor_concat"),
        doc: "Concatenate tensors along axis",
    },
    Intrinsic {
        name: "TENSOR_CAT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tensors, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Concat),
        mlir_op: Some("verum.tensor_cat"),
        doc: "Concatenate tensors along axis (alias)",
    },
    Intrinsic {
        name: "TENSOR_STACK",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tensors, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Stack),
        mlir_op: Some("verum.tensor_stack"),
        doc: "Stack tensors along new axis",
    },
    Intrinsic {
        name: "TENSOR_BROADCAST",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, shape
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BroadcastToShape),
        mlir_op: Some("verum.tensor_broadcast"),
        doc: "Broadcast tensor to shape",
    },
    Intrinsic {
        name: "TENSOR_EXPAND",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, new_shape
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BroadcastToShape),
        mlir_op: Some("verum.tensor_expand"),
        doc: "Expand tensor to new shape",
    },
    Intrinsic {
        name: "TENSOR_SQUEEZE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Squeeze),
        mlir_op: Some("verum.tensor_squeeze"),
        doc: "Remove singleton dimension",
    },
    Intrinsic {
        name: "TENSOR_UNSQUEEZE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, axis
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorUnsqueeze),
        mlir_op: Some("verum.tensor_unsqueeze"),
        doc: "Add singleton dimension",
    },
    // Tensor Element-wise Operations
    Intrinsic {
        name: "TENSOR_BINOP",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // a, b, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BinopFromArgs),
        mlir_op: Some("verum.tensor_binop"),
        doc: "Element-wise binary operation",
    },
    Intrinsic {
        name: "TENSOR_UNOP",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::UnopFromArgs),
        mlir_op: Some("verum.tensor_unop"),
        doc: "Element-wise unary operation",
    },
    Intrinsic {
        name: "TENSOR_CMP",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // a, b, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Cmp),
        mlir_op: Some("verum.tensor_cmp"),
        doc: "Element-wise comparison",
    },
    Intrinsic {
        name: "TENSOR_WHERE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // condition, x, y
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Where),
        mlir_op: Some("verum.tensor_where"),
        doc: "Element-wise conditional selection",
    },
    Intrinsic {
        name: "TENSOR_CLAMP",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, min, max
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Clamp),
        mlir_op: Some("verum.tensor_clamp"),
        doc: "Clamp tensor values to range",
    },
    Intrinsic {
        name: "TENSOR_CAST",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, dtype
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Cast),
        mlir_op: Some("verum.tensor_cast"),
        doc: "Cast tensor to different dtype",
    },
    Intrinsic {
        name: "TENSOR_MASKED_FILL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, mask, value
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::MaskedFill),
        mlir_op: Some("verum.tensor_masked_fill"),
        doc: "Fill tensor where mask is true",
    },
    Intrinsic {
        name: "TENSOR_MASKED_SELECT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tensor, mask
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorMaskedSelect),
        mlir_op: Some("verum.tensor_masked_select"),
        doc: "Select elements where mask is true",
    },
    Intrinsic {
        name: "TENSOR_LERP",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // start, end, weight
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Lerp),
        mlir_op: Some("verum.tensor_lerp"),
        doc: "Linear interpolation",
    },
    Intrinsic {
        name: "TENSOR_LEAKY_RELU",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, alpha
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorLeakyRelu),
        mlir_op: Some("verum.tensor_leaky_relu"),
        doc: "Leaky ReLU activation",
    },
    // Tensor Linear Algebra
    Intrinsic {
        name: "TENSOR_MATMUL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::MatmulFromArgs),
        mlir_op: Some("verum.tensor_matmul"),
        doc: "Matrix multiplication",
    },
    Intrinsic {
        name: "TENSOR_MM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::MatmulFromArgs),
        mlir_op: Some("verum.tensor_mm"),
        doc: "Matrix multiplication (alias)",
    },
    Intrinsic {
        name: "TENSOR_MV",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // matrix, vector
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::MatmulFromArgs),
        mlir_op: Some("verum.tensor_mv"),
        doc: "Matrix-vector multiplication",
    },
    Intrinsic {
        name: "TENSOR_BMM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BatchMatmul),
        mlir_op: Some("verum.tensor_bmm"),
        doc: "Batched matrix multiplication",
    },
    Intrinsic {
        name: "TENSOR_DOT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Dot),
        mlir_op: Some("verum.tensor_dot"),
        doc: "Dot product",
    },
    Intrinsic {
        name: "TENSOR_OUTER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Outer),
        mlir_op: Some("verum.tensor_outer"),
        doc: "Outer product",
    },
    Intrinsic {
        name: "TENSOR_EINSUM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // equation, tensors
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Einsum),
        mlir_op: Some("verum.tensor_einsum"),
        doc: "Einstein summation",
    },
    Intrinsic {
        name: "TENSOR_CONV",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // input, weight, params
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Conv, 0),
        mlir_op: Some("verum.tensor_conv"),
        doc: "Convolution operation",
    },
    Intrinsic {
        name: "TENSOR_CONV2D",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 5, // input, weight, stride, padding, dilation
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Conv, 1),
        mlir_op: Some("verum.tensor_conv2d"),
        doc: "2D convolution operation with explicit stride, padding, and dilation",
    },
    // Tensor Decompositions
    Intrinsic {
        name: "TENSOR_SVD",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 1,  // tensor
        return_count: 3, // u, s, vh
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SVD),
        mlir_op: Some("verum.tensor_svd"),
        doc: "Singular value decomposition",
    },
    Intrinsic {
        name: "TENSOR_QR",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 1,  // tensor
        return_count: 2, // q, r
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::QR),
        mlir_op: Some("verum.tensor_qr"),
        doc: "QR decomposition",
    },
    Intrinsic {
        name: "TENSOR_LU",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 1,  // tensor
        return_count: 3, // p, l, u
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::LU),
        mlir_op: Some("verum.tensor_lu"),
        doc: "LU decomposition with pivoting",
    },
    Intrinsic {
        name: "TENSOR_CHOLESKY",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Cholesky),
        mlir_op: Some("verum.tensor_cholesky"),
        doc: "Cholesky decomposition",
    },
    Intrinsic {
        name: "TENSOR_EIG",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 1,  // tensor
        return_count: 2, // eigenvalues, eigenvectors
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Eig),
        mlir_op: Some("verum.tensor_eig"),
        doc: "Eigenvalue decomposition",
    },
    Intrinsic {
        name: "TENSOR_EIGH",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 1,  // tensor
        return_count: 2, // eigenvalues, eigenvectors
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::EigSymmetric),
        mlir_op: Some("verum.tensor_eigh"),
        doc: "Symmetric eigenvalue decomposition",
    },
    // Tensor Solvers
    Intrinsic {
        name: "TENSOR_SOLVE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Solve),
        mlir_op: Some("verum.tensor_solve"),
        doc: "Solve linear system Ax = B",
    },
    Intrinsic {
        name: "TENSOR_TRI_SOLVE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TriSolve),
        mlir_op: Some("verum.tensor_tri_solve"),
        doc: "Triangular solve",
    },
    Intrinsic {
        name: "TENSOR_INVERSE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Inverse),
        mlir_op: Some("verum.tensor_inverse"),
        doc: "Matrix inverse",
    },
    Intrinsic {
        name: "TENSOR_DET",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Det),
        mlir_op: Some("verum.tensor_det"),
        doc: "Matrix determinant",
    },
    Intrinsic {
        name: "TENSOR_TRACE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Trace),
        mlir_op: Some("verum.tensor_trace"),
        doc: "Matrix trace",
    },
    Intrinsic {
        name: "TENSOR_DIAG",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, offset
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorDiag),
        mlir_op: Some("verum.tensor_diag"),
        doc: "Extract diagonal or create diagonal matrix",
    },
    Intrinsic {
        name: "TENSOR_TRIU",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, diagonal
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorTriu),
        mlir_op: Some("verum.tensor_triu"),
        doc: "Upper triangular part",
    },
    Intrinsic {
        name: "TENSOR_TRIL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, diagonal
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorTril),
        mlir_op: Some("verum.tensor_tril"),
        doc: "Lower triangular part",
    },
    // Tensor Reductions
    Intrinsic {
        name: "TENSOR_REDUCE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, op, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::ReduceFromArgs, 0),
        mlir_op: Some("verum.tensor_reduce"),
        doc: "Reduce tensor along axis",
    },
    Intrinsic {
        name: "TENSOR_REDUCE_ALL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::ReduceFromArgs, 1),
        mlir_op: Some("verum.tensor_reduce_all"),
        doc: "Reduce all elements to rank-zero tensor storage. Read the value with TENSOR_GET_SCALAR at index 0.",
    },
    Intrinsic {
        name: "TENSOR_REDUCE_KEEPDIM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, op, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::ReduceFromArgs, 2),
        mlir_op: Some("verum.tensor_reduce_keepdim"),
        doc: "Reduce tensor keeping dimension",
    },
    Intrinsic {
        name: "TENSOR_ARGMAX",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Argmax),
        mlir_op: Some("verum.tensor_argmax"),
        doc: "Index of maximum value",
    },
    Intrinsic {
        name: "TENSOR_ARGMIN",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Argmin),
        mlir_op: Some("verum.tensor_argmin"),
        doc: "Index of minimum value",
    },
    Intrinsic {
        name: "TENSOR_TOPK",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 3,  // tensor, k, axis
        return_count: 2, // values, indices
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Topk),
        mlir_op: Some("verum.tensor_topk"),
        doc: "Top k values and indices",
    },
    Intrinsic {
        name: "TENSOR_CUMULATIVE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, op, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Cumulative),
        mlir_op: Some("verum.tensor_cumulative"),
        doc: "Cumulative operation along axis",
    },
    // Tensor Normalization
    Intrinsic {
        name: "TENSOR_SOFTMAX",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Softmax, 0),
        mlir_op: Some("verum.tensor_softmax"),
        doc: "Softmax activation",
    },
    Intrinsic {
        name: "TENSOR_LOG_SOFTMAX",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, axis
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Softmax, 1),
        mlir_op: Some("verum.tensor_log_softmax"),
        doc: "Log-softmax activation",
    },
    Intrinsic {
        name: "TENSOR_LAYER_NORM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 4, // tensor, normalized_shape, weight, bias
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::LayerNorm),
        mlir_op: Some("verum.tensor_layer_norm"),
        doc: "Layer normalization",
    },
    Intrinsic {
        name: "TENSOR_BATCH_NORM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 5, // tensor, mean, var, weight, bias
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BatchNorm),
        mlir_op: Some("verum.tensor_batch_norm"),
        doc: "Batch normalization",
    },
    Intrinsic {
        name: "TENSOR_RMS_NORM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, weight
        return_count: 1,
        strategy: CodegenStrategy::TensorExtExtendedOpcode(TensorExtSubOpcode::RmsNorm),
        mlir_op: Some("verum.tensor_rms_norm"),
        doc: "RMS normalization",
    },
    // Tensor Advanced Operations
    Intrinsic {
        name: "TENSOR_SCATTER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 4, // tensor, axis, indices, src
        return_count: 0,
        strategy: CodegenStrategy::TensorExtExtendedOpcode(TensorExtSubOpcode::Scatter),
        mlir_op: Some("verum.tensor_scatter"),
        doc: "Scatter values into tensor",
    },
    Intrinsic {
        name: "TENSOR_NONZERO",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorNonzero),
        mlir_op: Some("verum.tensor_nonzero"),
        doc: "Indices of nonzero elements",
    },
    Intrinsic {
        name: "TENSOR_ONE_HOT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3, // indices, num_classes, dtype
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorOneHot),
        mlir_op: Some("verum.tensor_one_hot"),
        doc: "Create one-hot encoding",
    },
    Intrinsic {
        name: "TENSOR_SPLIT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3,  // tensor, chunks, axis
        return_count: 1, // list of tensors
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorSplit),
        mlir_op: Some("verum.tensor_split"),
        doc: "Split tensor into chunks",
    },
    Intrinsic {
        name: "TENSOR_SPLIT_AT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3,  // tensor, indices, axis
        return_count: 1, // list of tensors
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorSplitAt),
        mlir_op: Some("verum.tensor_split_at"),
        doc: "Split tensor at indices",
    },
    Intrinsic {
        name: "TENSOR_REPEAT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tensor, repeats
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Repeat),
        mlir_op: Some("verum.tensor_repeat"),
        doc: "Repeat tensor along dimensions",
    },
    Intrinsic {
        name: "TENSOR_COMPLEX128_FROM_COMPONENTS",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Complex128FromComponents),
        mlir_op: None,
        doc: "Copy trailing pairs of Float real and imaginary components into complex tensor elements.",
    },
    Intrinsic {
        name: "TENSOR_COMPLEX128_COMPONENTS",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Complex128Components),
        mlir_op: None,
        doc: "Copy complex tensor elements into a trailing Float axis in real, imaginary order.",
    },
    // Tensor Element Access
    Intrinsic {
        name: "TENSOR_STORAGE_RANK",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::Rank as u8),
        mlir_op: Some("verum.tensor_storage_rank"),
        doc: "Read the number of tensor axes",
    },
    Intrinsic {
        name: "TENSOR_STORAGE_DTYPE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::Dtype as u8),
        mlir_op: Some("verum.tensor_storage_dtype"),
        doc: "Read the physical tensor element dtype",
    },
    Intrinsic {
        name: "TENSOR_STORAGE_EXTENT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::Extent as u8),
        mlir_op: Some("verum.tensor_storage_extent"),
        doc: "Read one tensor axis length",
    },
    Intrinsic {
        name: "TENSOR_STORAGE_STRIDE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::Stride as u8),
        mlir_op: Some("verum.tensor_storage_stride"),
        doc: "Read one signed tensor axis stride in elements",
    },
    Intrinsic {
        name: "TENSOR_STORAGE_GENERATION",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::Generation as u8),
        mlir_op: Some("verum.tensor_storage_generation"),
        doc: "Read the generation of an issued tensor result, preserved by value copies",
    },
    Intrinsic {
        name: "TENSOR_STORAGE_BYTES",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::StorageBytes as u8),
        mlir_op: Some("verum.tensor_storage_bytes"),
        doc: "Read allocated tensor payload bytes including storage shared by views",
    },
    Intrinsic {
        name: "TENSOR_STORAGE_OWNERS",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::StorageOwners as u8),
        mlir_op: Some("verum.tensor_storage_owners"),
        doc: "Observe the tensor payload owner count, zero when there is no payload",
    },
    Intrinsic {
        name: "TENSOR_DATA_PTR_CONST",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::DataAddress as u8),
        mlir_op: None,
        doc: "Borrow the first CPU element address, zero for an empty tensor",
    },
    Intrinsic {
        name: "TENSOR_DATA_PTR",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::MemoryEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, TensorGeometryField::DataAddressMut as u8),
        mlir_op: None,
        doc: "Borrow the first CPU element address for exclusive access, zero for an empty tensor",
    },
    Intrinsic {
        name: "TENSOR_INDEX_VALUE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::IndexValue),
        mlir_op: Some("verum.tensor_index_value"),
        doc: "Read a nonnegative 64-bit index from a rank-one integer tensor",
    },
    Intrinsic {
        name: "TENSOR_GET_SCALAR",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, index
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::GetElementFromArgs),
        mlir_op: Some("verum.tensor_get_scalar"),
        doc: "Get scalar value at flat index",
    },
    Intrinsic {
        name: "TENSOR_SET_SCALAR",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // tensor, index, value
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SetElementFromArgs),
        mlir_op: Some("verum.tensor_set_scalar"),
        doc: "Set scalar value at flat index (returns new tensor)",
    },
    // Tensor Device Operations
    Intrinsic {
        name: "TENSOR_CONTIGUOUS",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorContiguous),
        mlir_op: Some("verum.tensor_contiguous"),
        doc: "Make tensor contiguous in memory",
    },
    Intrinsic {
        name: "TENSOR_CONTIGUOUS_VIEW",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // tensor
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorContiguousView),
        mlir_op: Some("verum.tensor_contiguous_view"),
        doc: "Get contiguous view of tensor",
    },
    Intrinsic {
        name: "TENSOR_TO_DEVICE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tensor, device
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::TensorToDevice),
        mlir_op: Some("verum.tensor_to_device"),
        doc: "Move tensor to device",
    },
    Intrinsic {
        name: "TENSOR_FFT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // tensor, n
        return_count: 1,
        strategy: CodegenStrategy::TensorExtExtendedOpcode(TensorExtSubOpcode::Fft),
        mlir_op: Some("verum.tensor_fft"),
        doc: "Fast Fourier Transform",
    },
    Intrinsic {
        name: "TENSOR_FLASH_ATTENTION",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // q, k, v
        return_count: 1,
        strategy: CodegenStrategy::TensorExtExtendedOpcode(TensorExtSubOpcode::FlashAttention),
        mlir_op: Some("verum.tensor_flash_attention"),
        doc: "Flash attention",
    },
    // Memory Operations for Tensors
    Intrinsic {
        name: "MEM_NEW_ID",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MemNewId),
        mlir_op: Some("verum.mem_new_id"),
        doc: "Allocate new memory ID for tensor storage",
    },
    Intrinsic {
        name: "MEM_ALLOC_TENSOR",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // size, device
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MemAllocTensor),
        mlir_op: Some("verum.mem_alloc_tensor"),
        doc: "Allocate tensor memory storage",
    },
    // =========================================================================
    // Tensor Operations (SSM, FFT, Linear Algebra)
    // =========================================================================
    Intrinsic {
        name: "SSM_SCAN",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 4, // op, init, elements, dim
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SsmScan),
        mlir_op: Some("verum.ssm_scan"),
        doc: "Parallel associative scan for State Space Models (Blelloch algorithm)",
    },
    Intrinsic {
        name: "MATRIX_EXP",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // A
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Expm),
        mlir_op: Some("verum.matrix_exp"),
        doc: "Matrix exponential using Padé approximation",
    },
    Intrinsic {
        name: "MATRIX_INVERSE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // A
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Inverse),
        mlir_op: Some("verum.matrix_inverse"),
        doc: "Matrix inverse using LU decomposition",
    },
    Intrinsic {
        name: "COMPLEX_POW",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // base, exp
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ComplexPow),
        mlir_op: Some("verum.complex_pow"),
        doc: "Complex number power operation",
    },
    Intrinsic {
        name: "COMPLEX_MUL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // a, b
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ComplexMul),
        mlir_op: Some("verum.complex_mul"),
        doc: "Complex number multiplication",
    },
    Intrinsic {
        name: "RFFT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // x, n
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Rfft),
        mlir_op: Some("verum.rfft"),
        doc: "Real-to-complex FFT",
    },
    Intrinsic {
        name: "IRFFT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // x, n
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Irfft),
        mlir_op: Some("verum.irfft"),
        doc: "Complex-to-real inverse FFT",
    },
    Intrinsic {
        name: "UNIFORM",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 3, // shape, low, high
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Uniform),
        mlir_op: Some("verum.uniform"),
        doc: "Uniform random tensor in [low, high)",
    },
    Intrinsic {
        name: "IS_TRAINING",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::IsTraining),
        mlir_op: Some("verum.is_training"),
        doc: "Check if in training mode",
    },
    Intrinsic {
        name: "BINCOUNT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // indices, num_bins
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Bincount),
        mlir_op: Some("verum.bincount"),
        doc: "Histogram binning for expert load statistics",
    },
    Intrinsic {
        name: "GATHER_ND",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // x, indices
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::GatherNd),
        mlir_op: Some("verum.gather_nd"),
        doc: "N-dimensional gather operation",
    },
    Intrinsic {
        name: "ARANGE_USIZE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // start, end, step
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ArangeUsize),
        mlir_op: Some("verum.arange_usize"),
        doc: "Integer range tensor",
    },
    Intrinsic {
        name: "REPEAT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // x, times
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Repeat),
        mlir_op: Some("verum.repeat"),
        doc: "Repeat tensor along new dimension",
    },
    Intrinsic {
        name: "TANH",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // x
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Tanh),
        mlir_op: Some("verum.tanh"),
        doc: "Element-wise hyperbolic tangent on tensor",
    },
    Intrinsic {
        name: "TENSOR_FROM_ARRAY",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // values
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::FromArray),
        mlir_op: Some("verum.tensor_from_array"),
        doc: "Create tensor from array",
    },
    Intrinsic {
        name: "RANDOM_FLOAT_01",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::RandomFloat01),
        mlir_op: Some("verum.random_float"),
        doc: "Random float in [0, 1)",
    },
    // =========================================================================
    // Tokenizer Operations
    // =========================================================================
    Intrinsic {
        name: "TOKENIZER_LOAD_BPE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // vocab_path, merges_path
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerLoadBpe),
        mlir_op: Some("verum.tokenizer_load_bpe"),
        doc: "Load BPE tokenizer from vocabulary and merges files",
    },
    Intrinsic {
        name: "TOKENIZER_LOAD_PRETRAINED",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // model_name
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerLoadPretrained),
        mlir_op: Some("verum.tokenizer_load_pretrained"),
        doc: "Load pretrained tokenizer by model name (e.g., 'gpt2', 'llama')",
    },
    Intrinsic {
        name: "TOKENIZER_ENCODE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tokenizer, text
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerEncode),
        mlir_op: Some("verum.tokenizer_encode"),
        doc: "Encode text to tokens using BPE tokenizer",
    },
    Intrinsic {
        name: "TOKENIZER_DECODE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tokenizer, tokens
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerDecode),
        mlir_op: Some("verum.tokenizer_decode"),
        doc: "Decode tokens to text using BPE tokenizer",
    },
    Intrinsic {
        name: "TOKENIZER_LOAD_SPM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // model_path
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerLoadSpm),
        mlir_op: Some("verum.tokenizer_load_spm"),
        doc: "Load SentencePiece tokenizer from model file",
    },
    Intrinsic {
        name: "TOKENIZER_SPM_ENCODE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tokenizer, text
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerSpmEncode),
        mlir_op: Some("verum.tokenizer_spm_encode"),
        doc: "Encode text to tokens using SentencePiece",
    },
    Intrinsic {
        name: "TOKENIZER_SPM_DECODE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2, // tokenizer, tokens
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TokenizerSpmDecode),
        mlir_op: Some("verum.tokenizer_spm_decode"),
        doc: "Decode tokens to text using SentencePiece",
    },
    // =========================================================================
    // Sampling Operations
    // =========================================================================
    Intrinsic {
        name: "SAMPLE_TOP_P",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 2, // logits, p
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SampleTopP),
        mlir_op: Some("verum.sample_top_p"),
        doc: "Top-p (nucleus) sampling from logits",
    },
    Intrinsic {
        name: "SAMPLE_TEMPERATURE",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 2, // logits, temperature
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SampleTemperature),
        mlir_op: Some("verum.sample_temperature"),
        doc: "Temperature-scaled sampling from logits",
    },
    // The three below ride the MlExtended (0xFD) carrier rather than the
    // tensor tree, because that is where their sub-opcodes and handlers
    // already live.  `mlir_op` is None for all three and that is not an
    // omission: sampling is host-side control logic over a logit row — sort,
    // cumulative mass, an RNG draw — with no linalg image, so naming an MLIR
    // op would put a lie in the module.
    Intrinsic {
        name: "SAMPLE_TOP_K",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 2, // logits, k
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::SampleTopK),
        mlir_op: None,
        doc: "Top-k sampling: draw from the k most likely tokens",
    },
    Intrinsic {
        name: "SAMPLE_TOP_K_TOP_P",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 3, // logits, k, p
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::SampleTopKTopP),
        mlir_op: None,
        doc: "Top-k then nucleus-p sampling: draw within the top k",
    },
    Intrinsic {
        name: "REPETITION_PENALTY",
        category: IntrinsicCategory::Tensor,
        hints: &[],
        param_count: 3, // logits, past_tokens, penalty
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::RepetitionPenalty),
        mlir_op: None,
        doc: "Penalise the logits of already-generated tokens",
    },
    Intrinsic {
        name: "TENSOR_PAGED_ATTENTION",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 4, // q, kv_cache, block_table, context_len
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::PagedAttention),
        mlir_op: Some("verum.paged_attention"),
        doc: "Paged attention for efficient KV cache",
    },
    // =========================================================================
    // Inference Utility Operations
    // =========================================================================
    Intrinsic {
        name: "PARSE_TOOL_CALL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // action
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ParseToolCall),
        mlir_op: Some("verum.parse_tool_call"),
        doc: "Parse tool call from action string",
    },
    Intrinsic {
        name: "FORMAT_VALUE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // value
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::FormatValue),
        mlir_op: Some("verum.format_value"),
        doc: "Format value for display",
    },
    Intrinsic {
        name: "TENSOR_FROM_SLICE_USIZE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // values
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TensorFromSliceUsize),
        mlir_op: Some("verum.tensor_from_slice_usize"),
        doc: "Create tensor from USize slice",
    },
    Intrinsic {
        name: "QUANTIZED_MATMUL",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 4, // input, weight, scale, zero_point
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::QuantizedMatmul),
        mlir_op: Some("verum.quantized_matmul"),
        doc: "Quantized matrix multiplication (int8 with scale/zero-point)",
    },
    Intrinsic {
        name: "TENSOR_NORM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // x
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Norm),
        mlir_op: Some("verum.tensor_norm"),
        doc: "Compute tensor norm (L2 by default)",
    },
    Intrinsic {
        name: "GENERATE_REQUEST_ID",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::GenerateRequestId),
        mlir_op: Some("verum.generate_request_id"),
        doc: "Generate unique request ID",
    },
    Intrinsic {
        name: "JSON_SCHEMA_TO_JSON",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // schema
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::JsonSchemaToJson),
        mlir_op: Some("verum.json_schema_to_json"),
        doc: "Convert JSON schema to JSON representation",
    },
    Intrinsic {
        name: "FUNCTION_SCHEMA_TO_JSON",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 1, // schema
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::FunctionSchemaToJson),
        mlir_op: Some("verum.function_schema_to_json"),
        doc: "Convert function schema to JSON representation",
    },
    Intrinsic {
        name: "PARSE_FUNCTION_CALLS",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1, // response
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ParseFunctionCalls),
        mlir_op: Some("verum.parse_function_calls"),
        doc: "Parse function calls from model response",
    },
    // =========================================================================
    // Distributed/Collective Operations
    // =========================================================================
    Intrinsic {
        name: "COLLECTIVE_ALL_REDUCE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 3, // tensor, group, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::AllReduce),
        mlir_op: Some("verum.collective_all_reduce"),
        doc: "All-reduce: reduce tensor across all ranks and distribute result",
    },
    Intrinsic {
        name: "COLLECTIVE_ALL_GATHER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2, // tensor, group
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::AllGather),
        mlir_op: Some("verum.collective_all_gather"),
        doc: "All-gather: gather tensors from all ranks to all ranks",
    },
    Intrinsic {
        name: "COLLECTIVE_BROADCAST",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 3, // tensor, src, group
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Broadcast),
        mlir_op: Some("verum.collective_broadcast"),
        doc: "Broadcast: send tensor from src rank to all ranks",
    },
    Intrinsic {
        name: "COLLECTIVE_REDUCE_SCATTER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 3, // tensor, group, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ReduceScatter),
        mlir_op: Some("verum.collective_reduce_scatter"),
        doc: "Reduce-scatter: reduce then scatter result",
    },
    Intrinsic {
        name: "COLLECTIVE_BARRIER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // group
        return_count: 0,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Barrier),
        mlir_op: Some("verum.collective_barrier"),
        doc: "Barrier: synchronize all ranks",
    },
    Intrinsic {
        name: "PMAP_PSUM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2, // tensor, axis_name
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::PmapPsum),
        mlir_op: Some("verum.pmap_psum"),
        doc: "Pmap parallel sum collective",
    },
    Intrinsic {
        name: "PMAP_PMEAN",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2, // tensor, axis_name
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::PmapPmean),
        mlir_op: Some("verum.pmap_pmean"),
        doc: "Pmap parallel mean collective",
    },
    Intrinsic {
        name: "PMAP_PMAX",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2, // tensor, axis_name
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::PmapPmax),
        mlir_op: Some("verum.pmap_pmax"),
        doc: "Pmap parallel max collective",
    },
    Intrinsic {
        name: "PMAP_ALL_GATHER",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2, // tensor, axis_name
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::PmapAllGather),
        mlir_op: Some("verum.pmap_all_gather"),
        doc: "Pmap all-gather collective",
    },
    Intrinsic {
        name: "VMAP_TRANSFORM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3, // func, in_axes, out_axes
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::VmapTransform),
        mlir_op: Some("verum.vmap_transform"),
        doc: "Vmap transformation for automatic vectorization",
    },
    Intrinsic {
        name: "PMAP_TRANSFORM",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 4, // func, axis_name, in_axes, out_axes
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::PmapTransform),
        mlir_op: Some("verum.pmap_transform"),
        doc: "Pmap transformation for parallel execution across devices",
    },
    // =========================================================================
    // Automatic Differentiation Intrinsics
    // =========================================================================
    Intrinsic {
        name: "GRAD_BEGIN",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // value to differentiate with respect to
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GradBegin),
        mlir_op: Some("verum.grad_begin"),
        doc: "Enter gradient scope, recording its argument as the wrt leaf",
    },
    Intrinsic {
        name: "GRAD_END",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,  // the scope's primal result
        return_count: 1, // handle to the retained tape, for GRAD_BACKWARD
        strategy: CodegenStrategy::DirectOpcode(Opcode::GradEnd),
        mlir_op: Some("verum.grad_end"),
        doc: "Stop recording and return a handle to the retained tape",
    },
    Intrinsic {
        name: "JVP_BEGIN",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::JvpSeed),
        mlir_op: None,
        doc: "Open a forward-mode scope with its primal input and tangent seed",
    },
    Intrinsic {
        name: "JVP_END",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::JvpFinish),
        mlir_op: None,
        doc: "Evaluate the tangent of the supplied primal output and close its forward scope",
    },
    Intrinsic {
        name: "GRAD_ZERO_TANGENT",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // zero tangent
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::GradZeroTangent),
        mlir_op: Some("verum.grad_zero_tangent"),
        doc: "Create zero tangent vector for current type",
    },
    Intrinsic {
        name: "GRAD_STOP",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // value to detach
        return_count: 1, // detached value
        strategy: CodegenStrategy::DirectOpcode(Opcode::GradStop),
        mlir_op: Some("verum.grad_stop"),
        doc: "Stop gradient propagation (detach from computation graph)",
    },
    Intrinsic {
        name: "GRAD_CUSTOM",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,  // primal function, vjp function
        return_count: 1, // wrapped function
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::GradCustom),
        mlir_op: Some("verum.grad_custom"),
        doc: "Register custom VJP rule for a function",
    },
    Intrinsic {
        name: "GRAD_CHECKPOINT",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Alloc],
        param_count: 2, // checkpoint_id, tensors list
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GradCheckpoint),
        mlir_op: Some("verum.grad_checkpoint"),
        doc: "Checkpoint tensors for gradient recomputation",
    },
    Intrinsic {
        name: "GRAD_ACCUMULATE",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // destination, source gradient
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GradAccumulate),
        mlir_op: Some("verum.grad_accumulate"),
        doc: "Accumulate gradient into destination",
    },
    Intrinsic {
        name: "GRAD_RECOMPUTE",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Alloc],
        param_count: 1,  // checkpoint_id
        return_count: 1, // recomputed tensors
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::GradRecompute),
        mlir_op: Some("verum.grad_recompute"),
        doc: "Recompute tensors from checkpoint",
    },
    Intrinsic {
        name: "GRAD_ZERO",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // gradient tensor
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::GradZero),
        mlir_op: Some("verum.grad_zero"),
        doc: "Zero out gradient tensor",
    },
    // =========================================================================
    // Additional Autodiff Operations
    // =========================================================================
    Intrinsic {
        name: "GRAD_BACKWARD",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,  // tape handle from GRAD_END, output cotangent seed
        return_count: 1, // gradient with respect to the scope's wrt leaf
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ModuleBackward),
        mlir_op: Some("verum.grad_backward"),
        doc: "Apply a pullback: run the backward sweep over a recorded tape",
    },
    Intrinsic {
        name: "GRAD_SYNC",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::DirectOpcode(Opcode::GradEnd),
        mlir_op: Some("verum.grad_sync"),
        doc: "Synchronize gradient computation",
    },
    Intrinsic {
        name: "HESSIAN_BEGIN",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::HessianBegin),
        mlir_op: Some("verum.hessian_begin"),
        doc: "Record scalar operations on the coordinates of a borrowed Float list",
    },
    Intrinsic {
        name: "HESSIAN_PRODUCT",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::HessianProduct),
        mlir_op: Some("verum.hessian_product"),
        doc: "Close the selected tape and apply its Hessian to a Float direction",
    },
    Intrinsic {
        name: "HESSIAN_FINISH",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::HessianFinish),
        mlir_op: Some("verum.hessian_finish"),
        doc: "Close the selected second-order tape and return its row-major Hessian",
    },
    Intrinsic {
        name: "GRAD_SCOPE_PUSH",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // recording_enabled
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::GradScopePush),
        mlir_op: Some("verum.grad_scope_push"),
        doc: "Push gradient recording scope",
    },
    Intrinsic {
        name: "GRAD_SCOPE_PUSH_INFERENCE",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::GradScopeInference),
        mlir_op: Some("verum.grad_scope_push_inference"),
        doc: "Push inference-only scope (no gradient recording)",
    },
    Intrinsic {
        name: "GRAD_SCOPE_POP",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // restore_state
        return_count: 0,
        strategy: CodegenStrategy::MlExtendedOpcode(MlSubOpcode::GradScopePop),
        mlir_op: Some("verum.grad_scope_pop"),
        doc: "Pop gradient recording scope",
    },
    // Keyed VJP/JVP lookups have no VBC operation. Never route them
    // through GRAD_CUSTOM, which mutates the registry and takes two inputs.
    // =========================================================================
    // Distributed Operations (Process Groups)
    // =========================================================================
    Intrinsic {
        name: "DIST_WORLD_GROUP",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Pure],
        param_count: 0,
        return_count: 1, // world group handle
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::DistWorldGroup),
        mlir_op: Some("verum.dist_world_group"),
        doc: "Get the world process group (all ranks)",
    },
    Intrinsic {
        name: "DIST_NEW_GROUP",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,  // ranks list
        return_count: 1, // group handle
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::DistNewGroup),
        mlir_op: Some("verum.dist_new_group"),
        doc: "Create a new process group from ranks",
    },
    Intrinsic {
        name: "DIST_GET_RANK",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // group
        return_count: 1, // rank
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::DistGetRank),
        mlir_op: Some("verum.dist_get_rank"),
        doc: "Get current rank in a process group",
    },
    // =========================================================================
    // Point-to-Point Communication
    // =========================================================================
    Intrinsic {
        name: "P2P_SEND",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // tensor, dst_rank
        return_count: 0,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::P2PSend),
        mlir_op: Some("verum.p2p_send"),
        doc: "Send tensor to destination rank",
    },
    Intrinsic {
        name: "P2P_RECV",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1,  // src_rank
        return_count: 1, // received tensor
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::P2PRecv),
        mlir_op: Some("verum.p2p_recv"),
        doc: "Receive tensor from source rank",
    },
    // =========================================================================
    // Additional Collective Operations
    // =========================================================================
    Intrinsic {
        name: "COLLECTIVE_GATHER",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 3,  // tensor, dst_rank, group
        return_count: 1, // gathered tensor (only at dst)
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::CollectiveGather),
        mlir_op: Some("verum.collective_gather"),
        doc: "Gather tensors to one rank",
    },
    Intrinsic {
        name: "COLLECTIVE_SCATTER",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2,  // tensor, group
        return_count: 1, // scattered chunk
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::CollectiveScatter),
        mlir_op: Some("verum.collective_scatter"),
        doc: "Scatter tensor chunks to all ranks",
    },
    // =========================================================================
    // Gradient/Parameter Operations
    // =========================================================================
    Intrinsic {
        name: "BUCKET_GRADIENTS",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // params, bucket_size
        return_count: 1, // bucketed gradients
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BucketGradients),
        mlir_op: Some("verum.bucket_gradients"),
        doc: "Bucket gradients for efficient communication",
    },
    Intrinsic {
        name: "GET_GRAD",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // parameter
        return_count: 1, // gradient
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::GetGrad),
        mlir_op: Some("verum.get_grad"),
        doc: "Get gradient of a parameter",
    },
    Intrinsic {
        name: "SET_GRAD",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // parameter, gradient
        return_count: 0,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::SetGrad),
        mlir_op: Some("verum.set_grad"),
        doc: "Set gradient on a parameter",
    },
    Intrinsic {
        name: "MODULE_BACKWARD",
        category: IntrinsicCategory::Autodiff,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Alloc],
        param_count: 2,  // module, grad_output
        return_count: 1, // grad_input
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ModuleBackward),
        mlir_op: Some("verum.module_backward"),
        doc: "Execute backward pass on a module",
    },
    // =========================================================================
    // Actor/Mesh Operations
    // =========================================================================
    Intrinsic {
        name: "MESH_SELECT",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,  // mesh, selector
        return_count: 1, // selected submesh
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::MeshSelect),
        mlir_op: Some("verum.mesh_select"),
        doc: "Select actors from a mesh",
    },
    Intrinsic {
        name: "ACTOR_NEW_ID",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // actor id
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ActorNewId),
        mlir_op: Some("verum.actor_new_id"),
        doc: "Generate a new actor ID",
    },
    // =========================================================================
    // RDMA Operations
    // =========================================================================
    Intrinsic {
        name: "RDMA_CREATE_REF",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // tensor, actor_id
        return_count: 1, // rdma ref
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::RdmaCreateRef),
        mlir_op: Some("verum.rdma_create_ref"),
        doc: "Create RDMA reference to tensor",
    },
    Intrinsic {
        name: "RDMA_FETCH",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 1,  // rdma ref
        return_count: 1, // tensor
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::RdmaFetch),
        mlir_op: Some("verum.rdma_fetch"),
        doc: "Fetch tensor via RDMA",
    },
    Intrinsic {
        name: "RDMA_WRITE",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // rdma ref, data
        return_count: 0,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::RdmaWrite),
        mlir_op: Some("verum.rdma_write"),
        doc: "Write tensor via RDMA",
    },
    Intrinsic {
        name: "RDMA_CHECK_VALID",
        category: IntrinsicCategory::Distributed,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // rdma ref
        return_count: 1, // bool
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::RdmaCheckValid),
        mlir_op: Some("verum.rdma_check_valid"),
        doc: "Check if RDMA reference is valid",
    },
    // =========================================================================
    // Additional Tensor Operations
    // =========================================================================
    Intrinsic {
        name: "TENSOR_BROADCAST_TO",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 2, // x, target_shape
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::BroadcastToShape),
        mlir_op: Some("verum.tensor_broadcast_to"),
        doc: "Broadcast tensor to target shape",
    },
    Intrinsic {
        name: "TENSOR_COMPARE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // a, b, op
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::Cmp),
        mlir_op: Some("verum.tensor_compare"),
        doc: "Element-wise comparison operation",
    },
    Intrinsic {
        name: "TENSOR_CONV2D_BACKWARD_INPUT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // grad_output, weight
        return_count: 1, // grad_input
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Conv, 1),
        mlir_op: Some("verum.tensor_conv2d_backward_input"),
        doc: "Backward pass for Conv2D w.r.t. input",
    },
    Intrinsic {
        name: "TENSOR_CONV2D_BACKWARD_WEIGHT",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // grad_output, input
        return_count: 1, // grad_weight
        strategy: CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::Conv, 1),
        mlir_op: Some("verum.tensor_conv2d_backward_weight"),
        doc: "Backward pass for Conv2D w.r.t. weight",
    },
    Intrinsic {
        name: "FLATTEN",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, start_dim, end_dim
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::ReshapeFromArgs),
        mlir_op: Some("verum.flatten"),
        doc: "Flatten tensor dimensions",
    },
    Intrinsic {
        name: "TRANSPOSE",
        category: IntrinsicCategory::Tensor,
        hints: &[IntrinsicHint::Pure],
        param_count: 3, // tensor, dim0, dim1
        return_count: 1,
        strategy: CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TransposeFromArgs),
        mlir_op: Some("verum.transpose"),
        doc: "Transpose tensor dimensions",
    },
    // =========================================================================
    // CBGR Operations
    // =========================================================================
    Intrinsic {
        name: "CBGR_NEW_GENERATION",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // generation id
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrNewGeneration),
        mlir_op: Some("verum.cbgr_new_generation"),
        doc: "Create a new CBGR generation",
    },
    Intrinsic {
        name: "CBGR_INVALIDATE",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // generation
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrInvalidate),
        mlir_op: Some("verum.cbgr_invalidate"),
        doc: "Invalidate a CBGR generation",
    },
    Intrinsic {
        name: "CBGR_GET_GENERATION",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // reference
        return_count: 1, // generation id
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetGeneration),
        mlir_op: Some("verum.cbgr_get_generation"),
        doc: "Get generation of a CBGR reference",
    },
    Intrinsic {
        name: "CBGR_ADVANCE_GENERATION",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // reference
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAdvanceGeneration),
        mlir_op: Some("verum.cbgr_advance_generation"),
        doc: "Advance generation of a CBGR reference",
    },
    Intrinsic {
        name: "CBGR_GET_EPOCH_CAPS",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // reference
        return_count: 1, // epoch capabilities
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetEpochCaps),
        mlir_op: Some("verum.cbgr_get_epoch_caps"),
        doc: "Read a preserved reference snapshot: epoch in high 16 bits, capabilities in low 16 bits; refuse carriers without a snapshot",
    },
    Intrinsic {
        name: "CBGR_BYPASS_BEGIN",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Unsafe],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrBypassBegin),
        mlir_op: Some("verum.cbgr_bypass_begin"),
        doc: "Begin CBGR bypass region (unsafe)",
    },
    Intrinsic {
        name: "CBGR_BYPASS_END",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Unsafe],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrBypassEnd),
        mlir_op: Some("verum.cbgr_bypass_end"),
        doc: "End CBGR bypass region (unsafe)",
    },
    Intrinsic {
        name: "CBGR_GET_STATS",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetStats),
        mlir_op: Some("verum.cbgr_get_stats"),
        doc: "Snapshot managed, checked and unsafe reference instruction counts as a tuple of three U64 values",
    },
    Intrinsic {
        name: CBGR_ALLOC,
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2,  // size, align
        return_count: 1, // Result<(ptr, generation, epoch)>
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAlloc),
        mlir_op: Some("verum.cbgr_alloc"),
        doc: "Allocate memory with CBGR tracking",
    },
    Intrinsic {
        name: CBGR_ALLOC_ZEROED,
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2,  // size, align
        return_count: 1, // Result<(ptr, generation, epoch)>
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAllocZeroed),
        mlir_op: Some("verum.cbgr_alloc_zeroed"),
        doc: "Allocate zeroed memory with CBGR tracking",
    },
    Intrinsic {
        name: "cbgr_dealloc",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // ptr, size, align
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrDealloc),
        mlir_op: Some("verum.cbgr_dealloc"),
        doc: "Internal 3-arg dealloc arm (ptr, size, align). The .vr cbgr_dealloc is 1-arg and routes through the cbgr_deallocate bridge instead (T0463) - do NOT put @intrinsic(cbgr_dealloc) on it; the arity mismatch under-reads the operand stream",
    },
    Intrinsic {
        name: CBGR_REALLOC,
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 4,  // ptr, old_size, new_size, align
        return_count: 1, // Result<(ptr, generation, epoch)>
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrRealloc),
        mlir_op: Some("verum.cbgr_realloc"),
        doc: "Reallocate CBGR-tracked memory (allocator-internal 4-arg form)",
    },
    // =========================================================================
    // Public CBGR bridge (core/intrinsics/runtime/cbgr.vr, #67 Phase 3
    // Tier A).  Pre-fix these names had NO entries: the bridge existed only
    // as link-surface declarations, calls compiled to nothing useful, and
    // the bridge's realloc key collided with the internal 4-arg entry
    // above.  The bridge is the USER-POINTER API — AOT lowers to the
    // `verum_cbgr_*` runtime functions; the interpreter mirrors the same
    // 32-byte AllocationHeader model.
    // =========================================================================
    Intrinsic {
        name: "cbgr_allocate",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2,  // size, align
        return_count: 1, // user ptr (Int) or 0
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAllocateUser),
        mlir_op: Some("verum.cbgr_allocate"),
        doc: "Allocate CBGR-tracked memory; returns user pointer (0 on failure)",
    },
    Intrinsic {
        name: "cbgr_deallocate",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // user ptr
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrDeallocUser),
        mlir_op: Some("verum.cbgr_deallocate"),
        doc: "Free a cbgr_allocate allocation; no-op on 0",
    },
    Intrinsic {
        name: "cbgr_realloc_user",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Alloc, IntrinsicHint::SideEffect],
        param_count: 2,  // user ptr, new_size
        return_count: 1, // new user ptr (Int) or 0
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrReallocUser),
        mlir_op: Some("verum.cbgr_realloc_user"),
        doc: "Reallocate a cbgr_allocate allocation preserving min(old, new) bytes",
    },
    // -- T0846 five-surface completion.  Pre-fix, the eleven names below
    // had NO registry entry at all: their cbgr.vr declarations compiled to
    // empty forward-decl bodies, so every call silently returned Unit on
    // Tier-0 and a patched-in zero on Tier-1 ("bodyless-decl safety net").
    // The executable gate is vcs/specs/L1-core/mem/cbgr_full_surface.vr.
    Intrinsic {
        name: "cbgr_validate_ref",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 2,  // user_ptr, expected gen|epoch<<32
        return_count: 1, // 1 live / 0 dangling
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrValidateRefUser),
        mlir_op: Some("verum.cbgr_validate_ref"),
        doc: "Validate user_ptr generation+epoch against a packed expected pair",
    },
    Intrinsic {
        name: "cbgr_invalidate",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Unsafe],
        param_count: 1, // user_ptr
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrInvalidateUser),
        mlir_op: Some("verum.cbgr_invalidate_user"),
        doc: "Bump the allocation generation of user_ptr, revoking outstanding refs",
    },
    Intrinsic {
        name: "cbgr_epoch_begin",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // the new epoch
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrEpochBegin),
        mlir_op: Some("verum.cbgr_epoch_begin"),
        doc: "Advance the global epoch and return the new value",
    },
    Intrinsic {
        name: "cbgr_new_generation",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // the new generation id
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrNewGenerationValue),
        mlir_op: Some("verum.cbgr_new_generation_value"),
        doc: "Advance the global generation counter and return the new id",
    },
    Intrinsic {
        name: "cbgr_revoke",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Unsafe],
        param_count: 1, // user_ptr
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrRevokeUser),
        mlir_op: Some("verum.cbgr_revoke"),
        doc: "Invalidate + deallocate user_ptr in one step",
    },
    Intrinsic {
        name: "cbgr_register_root",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Unsafe],
        param_count: 1, // user_ptr
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrRegisterRootUser),
        mlir_op: Some("verum.cbgr_register_root"),
        doc: "Register user_ptr as a long-lived root (accounting no-op until a reclaimer exists)",
    },
    Intrinsic {
        name: "cbgr_check",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 1,  // thin_ref_ptr
        return_count: 1, // 1 valid / 0 invalid
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrCheckThin),
        mlir_op: Some("verum.cbgr_check"),
        doc: "Validate a thin reference (generation + FREED flag)",
    },
    Intrinsic {
        name: "cbgr_check_fat",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 1,  // fat_ref_ptr
        return_count: 1, // 1 valid / 0 invalid
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrCheckFat),
        mlir_op: Some("verum.cbgr_check_fat"),
        doc: "Validate a fat reference including slice metadata",
    },
    Intrinsic {
        name: "cbgr_check_write",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 1,  // thin_ref_ptr
        return_count: 1, // 1 writable / 0 not
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrCheckWrite),
        mlir_op: Some("verum.cbgr_check_write"),
        doc: "Validate a reference's write capability",
    },
    Intrinsic {
        name: "cbgr_ref_count",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Unsafe],
        param_count: 1,  // user_ptr
        return_count: 1, // current refcount
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrRefCount),
        mlir_op: Some("verum.cbgr_ref_count"),
        doc: "Read the canonical rc@24 refcount of a user_ptr allocation",
    },
    Intrinsic {
        name: "cbgr_ref_release",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::Unsafe],
        param_count: 1,  // user_ptr
        return_count: 1, // new refcount (0 = freed)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CbgrRefRelease),
        mlir_op: Some("verum.cbgr_ref_release"),
        doc: "Decrement rc@24 and return the new count; frees the allocation at 0",
    },
    Intrinsic {
        name: "memcmp_bytes",
        category: IntrinsicCategory::Memory,
        hints: &[IntrinsicHint::Pure],
        param_count: 3,  // lhs, rhs, len
        return_count: 1, // Int comparison result
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MemcmpBytes),
        mlir_op: Some("llvm.intr.memcmp"),
        doc: "Compare memory regions byte-by-byte",
    },
    Intrinsic {
        name: "get_header_from_ptr",
        category: IntrinsicCategory::Cbgr,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Unsafe],
        param_count: 1,  // ptr
        return_count: 1, // header
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::GetHeaderFromPtr),
        mlir_op: Some("verum.cbgr_get_header"),
        doc: "Get CBGR allocation header from pointer",
    },
    // =========================================================================
    // GPU Operations - Device Management
    // =========================================================================
    //
    // WIRE-SHAPE INVARIANT (T0177 / GPU-OPERAND-SHAPE-1): every GPU_* intrinsic
    // is emitted as the `GpuExtended` carrier `[dst][args...]` (length-prefixed,
    // register-only). The leading `dst` register is present iff `return_count
    // > 0` (see `emit_intrinsic_gpu_extended`). `core/intrinsics/gpu.vr` is the
    // SIGNATURE AUTHORITY: every fn there returns `-> Int` (a status code or
    // handle), so every GPU_* entry below carries `return_count: 1`. The sole
    // exception is `GPU_MEM_INFO`, a documented multi-return (free, total)
    // probe. A `return_count: 0` here would drop `dst` on the wire and desync
    // the interpreter's sequential operand reads (garbage register index →
    // out-of-bounds → SIGSEGV) while making the call evaluate to unit instead
    // of the declared Int.
    Intrinsic {
        name: "GPU_GET_DEVICE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Pure],
        param_count: 0,
        return_count: 1, // device id
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GetDevice),
        mlir_op: Some("verum.gpu_get_device"),
        doc: "Get current GPU device ID",
    },
    Intrinsic {
        name: "GPU_SET_DEVICE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // device id
        return_count: 1, // status Int (see WIRE-SHAPE INVARIANT above)
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::SetDevice),
        mlir_op: Some("verum.gpu_set_device"),
        doc: "Set current GPU device",
    },
    Intrinsic {
        name: "GPU_DEVICE_RESET",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::DeviceReset),
        mlir_op: Some("verum.gpu_device_reset"),
        doc: "Reset GPU device",
    },
    Intrinsic {
        name: "GPU_MEM_INFO",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::MultiReturn],
        param_count: 0,
        return_count: 2, // (free, total)
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GetMemoryInfo),
        mlir_op: Some("verum.gpu_mem_info"),
        doc: "Get GPU memory info (free, total)",
    },
    Intrinsic {
        name: "GPU_CAN_PEER",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // peer device
        return_count: 1, // bool
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::CanAccessPeer),
        mlir_op: Some("verum.gpu_can_peer"),
        doc: "Check if can access peer device",
    },
    Intrinsic {
        name: "GPU_ENABLE_PEER",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // peer device
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EnablePeerAccess),
        mlir_op: Some("verum.gpu_enable_peer"),
        doc: "Enable peer device access",
    },
    Intrinsic {
        name: "GPU_DISABLE_PEER",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // peer device
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::DisablePeerAccess),
        mlir_op: Some("verum.gpu_disable_peer"),
        doc: "Disable peer device access",
    },
    // =========================================================================
    // GPU Operations - Memory
    // =========================================================================
    Intrinsic {
        name: "GPU_MALLOC",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // size, memory_space
        return_count: 1, // ptr
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::Alloc),
        mlir_op: Some("verum.gpu_malloc"),
        doc: "Allocate GPU device memory",
    },
    Intrinsic {
        name: "GPU_MALLOC_MANAGED",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,  // size
        return_count: 1, // ptr
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::MallocManaged),
        mlir_op: Some("verum.gpu_malloc_managed"),
        doc: "Allocate unified/managed memory",
    },
    Intrinsic {
        name: "GPU_FREE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // ptr
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::Free),
        mlir_op: Some("verum.gpu_free"),
        doc: "Free GPU memory",
    },
    Intrinsic {
        name: "GPU_PIN_MEMORY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // ptr, size
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::PinMemory),
        mlir_op: Some("verum.gpu_pin_memory"),
        doc: "Pin host memory for faster transfers",
    },
    Intrinsic {
        name: "GPU_UNPIN_MEMORY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // ptr
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::UnpinMemory),
        mlir_op: Some("verum.gpu_unpin_memory"),
        doc: "Unpin host memory",
    },
    Intrinsic {
        name: "GPU_PREFETCH",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // ptr, size, device
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::Prefetch),
        mlir_op: Some("verum.gpu_prefetch"),
        doc: "Prefetch memory to device",
    },
    // =========================================================================
    // GPU Operations - Memory Transfer
    // =========================================================================
    Intrinsic {
        name: "GPU_MEMCPY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // dst, src, size
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::Memcpy),
        mlir_op: Some("verum.gpu_memcpy"),
        doc: "Synchronous GPU memory copy",
    },
    Intrinsic {
        name: "GPU_MEMCPY_ASYNC",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 4, // dst, src, size, stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::MemcpyAsync),
        mlir_op: Some("verum.gpu_memcpy_async"),
        doc: "Asynchronous GPU memory copy",
    },
    Intrinsic {
        name: "GPU_MEMCPY_H2D",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // dst, src, size
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::MemcpyH2D),
        mlir_op: Some("verum.gpu_memcpy_h2d"),
        doc: "Copy host to device",
    },
    Intrinsic {
        name: "GPU_MEMCPY_D2H",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // dst, src, size
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::MemcpyD2H),
        mlir_op: Some("verum.gpu_memcpy_d2h"),
        doc: "Copy device to host",
    },
    Intrinsic {
        name: "GPU_MEMCPY_D2D",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // dst, src, size
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::MemcpyD2D),
        mlir_op: Some("verum.gpu_memcpy_d2d"),
        doc: "Copy device to device",
    },
    Intrinsic {
        name: "GPU_MEMSET",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 3, // ptr, value, size
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::Memset),
        mlir_op: Some("verum.gpu_memset"),
        doc: "Set GPU memory",
    },
    Intrinsic {
        name: "GPU_MEMSET_ASYNC",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 4, // ptr, value, size, stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::MemsetAsync),
        mlir_op: Some("verum.gpu_memset_async"),
        doc: "Async set GPU memory",
    },
    // =========================================================================
    // GPU Operations - Streams
    // =========================================================================
    Intrinsic {
        name: "GPU_STREAM_CREATE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // stream handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::StreamCreate),
        mlir_op: Some("verum.gpu_stream_create"),
        doc: "Create GPU stream",
    },
    Intrinsic {
        name: "GPU_STREAM_CREATE_PRIO",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,  // priority
        return_count: 1, // stream handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::StreamCreateWithPriority),
        mlir_op: Some("verum.gpu_stream_create_prio"),
        doc: "Create GPU stream with priority",
    },
    Intrinsic {
        name: "GPU_STREAM_DESTROY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::StreamDestroy),
        mlir_op: Some("verum.gpu_stream_destroy"),
        doc: "Destroy GPU stream",
    },
    Intrinsic {
        name: "GPU_STREAM_QUERY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // stream
        return_count: 1, // bool (is_complete)
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::StreamQuery),
        mlir_op: Some("verum.gpu_stream_query"),
        doc: "Query stream completion status",
    },
    Intrinsic {
        name: "GPU_STREAM_WAIT_EVENT",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // stream, event
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::StreamWaitEvent),
        mlir_op: Some("verum.gpu_stream_wait_event"),
        doc: "Make stream wait for event",
    },
    // =========================================================================
    // GPU Operations - Synchronization
    // =========================================================================
    Intrinsic {
        name: "GPU_SYNC",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::SyncStream),
        mlir_op: Some("verum.gpu_sync"),
        doc: "Synchronize GPU stream",
    },
    Intrinsic {
        name: "GPU_SYNC_ALL",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::SyncDevice),
        mlir_op: Some("verum.gpu_sync_all"),
        doc: "Synchronize all GPU streams",
    },
    // =========================================================================
    // GPU Operations - Events
    // =========================================================================
    Intrinsic {
        name: "GPU_EVENT_CREATE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // event handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventCreate),
        mlir_op: Some("verum.gpu_event_create"),
        doc: "Create GPU event",
    },
    Intrinsic {
        name: "GPU_EVENT_CREATE_F",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,  // flags
        return_count: 1, // event handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventCreateWithFlags),
        mlir_op: Some("verum.gpu_event_create_with_flags"),
        doc: "Create GPU event with flags",
    },
    Intrinsic {
        name: "GPU_EVENT_DESTROY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // event
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventDestroy),
        mlir_op: Some("verum.gpu_event_destroy"),
        doc: "Destroy GPU event",
    },
    Intrinsic {
        name: "GPU_EVENT_RECORD",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // event, stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventRecord),
        mlir_op: Some("verum.gpu_event_record"),
        doc: "Record event on stream",
    },
    Intrinsic {
        name: "GPU_EVENT_SYNC",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // event
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventSynchronize),
        mlir_op: Some("verum.gpu_event_sync"),
        doc: "Wait for event to complete",
    },
    Intrinsic {
        name: "GPU_EVENT_QUERY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // event
        return_count: 1, // bool
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventQuery),
        mlir_op: Some("verum.gpu_event_query"),
        doc: "Query event completion status",
    },
    Intrinsic {
        name: "GPU_EVENT_ELAPSED",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,  // start_event, end_event
        return_count: 1, // elapsed_ms
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EventElapsed),
        mlir_op: Some("verum.gpu_event_elapsed"),
        doc: "Get elapsed time between events",
    },
    // =========================================================================
    // GPU Operations - Graphs
    // =========================================================================
    Intrinsic {
        name: "GPU_GRAPH_CREATE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // graph handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphCreate),
        mlir_op: Some("verum.gpu_graph_create"),
        doc: "Create GPU graph",
    },
    Intrinsic {
        name: "GPU_GRAPH_BEGIN",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphBeginCapture),
        mlir_op: Some("verum.gpu_graph_begin"),
        doc: "Begin graph capture on stream",
    },
    Intrinsic {
        name: "GPU_GRAPH_END",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1,  // stream
        return_count: 1, // graph handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphEndCapture),
        mlir_op: Some("verum.gpu_graph_end"),
        doc: "End graph capture",
    },
    Intrinsic {
        name: "GPU_GRAPH_INST",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 1,  // graph
        return_count: 1, // exec handle
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphInstantiate),
        mlir_op: Some("verum.gpu_graph_instantiate"),
        doc: "Instantiate graph for execution",
    },
    Intrinsic {
        name: "GPU_GRAPH_LAUNCH",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // exec, stream
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphLaunch),
        mlir_op: Some("verum.gpu_graph_launch"),
        doc: "Launch graph on stream",
    },
    Intrinsic {
        name: "GPU_GRAPH_DESTROY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // graph
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphDestroy),
        mlir_op: Some("verum.gpu_graph_destroy"),
        doc: "Destroy GPU graph",
    },
    Intrinsic {
        name: "GPU_GRAPH_EXEC_DESTROY",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // exec
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphExecDestroy),
        mlir_op: Some("verum.gpu_graph_exec_destroy"),
        doc: "Destroy graph executable",
    },
    Intrinsic {
        name: "GPU_GRAPH_EXEC_UPDATE",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 2, // exec, graph
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::GraphExecUpdate),
        mlir_op: Some("verum.gpu_graph_exec_update"),
        doc: "Update graph executable",
    },
    // =========================================================================
    // GPU Operations - Kernel Launch
    // =========================================================================
    Intrinsic {
        name: "GPU_LAUNCH",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 6, // kernel_id, grid, block, shared_mem, stream, args
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::Launch),
        mlir_op: Some("verum.gpu_launch"),
        doc: "Launch GPU kernel",
    },
    Intrinsic {
        name: "GPU_LAUNCH_COOP",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 6, // kernel_id, grid, block, shared_mem, stream, args
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::LaunchCooperative),
        mlir_op: Some("verum.gpu_launch_coop"),
        doc: "Launch cooperative GPU kernel",
    },
    // =========================================================================
    // GPU Operations - Profiling
    // =========================================================================
    Intrinsic {
        name: "GPU_MARKER_PUSH",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 1, // name
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::ProfileMarkerPush),
        mlir_op: Some("verum.gpu_marker_push"),
        doc: "Push profiling marker",
    },
    Intrinsic {
        name: "GPU_MARKER_POP",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // status Int
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::ProfileMarkerPop),
        mlir_op: Some("verum.gpu_marker_pop"),
        doc: "Pop profiling marker",
    },
    // =========================================================================
    // GPU Operations - Device Enumeration
    // =========================================================================
    Intrinsic {
        name: "GPU_ENUMERATE_CUDA",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // list of devices
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EnumerateCuda),
        mlir_op: Some("verum.gpu_enumerate_cuda"),
        doc: "Enumerate available CUDA devices",
    },
    Intrinsic {
        name: "GPU_ENUMERATE_METAL",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // list of devices
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EnumerateMetal),
        mlir_op: Some("verum.gpu_enumerate_metal"),
        doc: "Enumerate available Metal devices",
    },
    Intrinsic {
        name: "GPU_ENUMERATE_ROCM",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // list of devices
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EnumerateRocm),
        mlir_op: Some("verum.gpu_enumerate_rocm"),
        doc: "Enumerate available ROCm devices",
    },
    Intrinsic {
        name: "GPU_ENUMERATE_VULKAN",
        category: IntrinsicCategory::Gpu,
        hints: &[IntrinsicHint::Alloc],
        param_count: 0,
        return_count: 1, // list of devices
        strategy: CodegenStrategy::GpuExtendedOpcode(GpuSubOpcode::EnumerateVulkan),
        mlir_op: Some("verum.gpu_enumerate_vulkan"),
        doc: "Enumerate available Vulkan devices",
    },
    // =========================================================================
    // Logging Operations
    // =========================================================================
    Intrinsic {
        name: "LOG_INFO",
        category: IntrinsicCategory::Logging,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::IoEffect],
        param_count: 1, // message
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::LogInfo),
        mlir_op: Some("verum.log_info"),
        doc: "Log info message",
    },
    Intrinsic {
        name: "LOG_WARNING",
        category: IntrinsicCategory::Logging,
        hints: &[IntrinsicHint::SideEffect, IntrinsicHint::IoEffect],
        param_count: 1, // message
        return_count: 0,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::LogWarning),
        mlir_op: Some("verum.log_warning"),
        doc: "Log warning message",
    },
    // =========================================================================
    // Regex Operations — backed by `regex` 1.x in the runtime kernel
    // (verum_vbc/src/interpreter/kernel/mod.rs::dispatch_regex_*). Names are
    // lowercase to match the canonical `@intrinsic("…")` attribute convention
    // used everywhere else in the registry; the previous uppercase spelling
    // for FIND_ALL/REPLACE_ALL was a typo that prevented Verum-side
    // `core/text/regex.vr` from resolving them.
    // =========================================================================
    Intrinsic {
        name: "regex_find_all",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // pattern, text
        return_count: 1, // matches list
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexFindAll),
        mlir_op: Some("verum.regex_find_all"),
        doc: "Find all regex matches in text",
    },
    Intrinsic {
        name: "regex_replace_all",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3,  // pattern, text, replacement
        return_count: 1, // result text
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexReplaceAll),
        mlir_op: Some("verum.regex_replace_all"),
        doc: "Replace all regex matches in text",
    },
    Intrinsic {
        name: "regex_is_match",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Pure],
        param_count: 2,  // pattern, text
        return_count: 1, // bool
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexIsMatch),
        mlir_op: Some("verum.regex_is_match"),
        doc: "Test whether a regex pattern matches anywhere in text",
    },
    Intrinsic {
        name: "regex_split",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // pattern, text
        return_count: 1, // parts list
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexSplit),
        mlir_op: Some("verum.regex_split"),
        doc: "Split text by a regex pattern",
    },
    Intrinsic {
        name: "regex_find",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // pattern, text
        return_count: 1, // Maybe<Text>
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexFind),
        mlir_op: Some("verum.regex_find"),
        doc: "Find the first regex match in text",
    },
    Intrinsic {
        name: "regex_replace",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Alloc],
        param_count: 3,  // pattern, text, replacement
        return_count: 1, // result text (one replacement)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexReplace),
        mlir_op: Some("verum.regex_replace"),
        doc: "Replace the first regex match in text",
    },
    Intrinsic {
        name: "regex_captures",
        category: IntrinsicCategory::Regex,
        hints: &[IntrinsicHint::Alloc],
        param_count: 2,  // pattern, text
        return_count: 1, // Maybe<List<Text>> — group 0 + capture groups
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RegexCaptures),
        mlir_op: Some("verum.regex_captures"),
        doc: "Run a capturing regex; return ordered group captures of the first match",
    },
    // =========================================================================
    // Permission Gating (#12 / P3.2)
    // =========================================================================
    Intrinsic {
        // Wire-level bridge to `InterpreterState::permission_router`.
        // Stdlib `core.security.permission.check_permission` routes
        // through here; `0` = Allow, `1` = Deny. NOT itself
        // `RequiresPermission` — gating the gating intrinsic
        // would create infinite recursion in the dispatch path.
        name: "permission_check_wire",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Hot],
        param_count: 2,  // scope_tag (UInt32), target_id (UInt64)
        return_count: 1, // decision tag (UInt32)
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PermissionCheckWire),
        mlir_op: Some("verum.permission_check_wire"),
        doc: "Route a (scope, target) pair through the PermissionRouter",
    },
    // #101 — observability: read one PermissionRouterStats
    // field by selector. NOT permission-gated (read-only
    // observability surface; gating would produce a
    // chicken-and-egg with the gate's own diagnostics).
    Intrinsic {
        name: "permission_stats_read",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure],
        param_count: 1,  // selector (UInt32)
        return_count: 1, // u64 stat value
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PermissionStatsRead),
        mlir_op: Some("verum.permission_stats_read"),
        doc: "Read a single PermissionRouterStats field (#101)",
    },
    // #101 — observability: zero all stats counters.
    // Cache itself is preserved.
    Intrinsic {
        name: "permission_stats_clear",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // Unit
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PermissionStatsClear),
        mlir_op: Some("verum.permission_stats_clear"),
        doc: "Reset PermissionRouterStats counters (#101)",
    },
    // =========================================================================
    // Time Operations
    // =========================================================================
    Intrinsic {
        name: "TIME_NOW_UNIX",
        category: IntrinsicCategory::Time,
        hints: &[IntrinsicHint::SideEffect],
        param_count: 0,
        return_count: 1, // unix timestamp
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::RealtimeSecs),
        mlir_op: Some("verum.time_now_unix"),
        doc: "Get current Unix timestamp",
    },
    // =========================================================================
    // Type Introspection Operations
    // =========================================================================
    Intrinsic {
        name: "SIZE_OF",
        category: IntrinsicCategory::Platform,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
        ],
        param_count: 1, // declaration-owned type operand
        return_count: 1, // size in bytes
        strategy: CodegenStrategy::TypeLayout(crate::instruction::LayoutProperty::Size),
        mlir_op: Some("verum.size_of"),
        doc: "Get size of type in bytes (compile-time evaluated)",
    },
    Intrinsic {
        name: "ALIGN_OF",
        category: IntrinsicCategory::Platform,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
        ],
        param_count: 1, // declaration-owned type operand
        return_count: 1, // alignment in bytes
        strategy: CodegenStrategy::TypeLayout(crate::instruction::LayoutProperty::Alignment),
        mlir_op: Some("verum.align_of"),
        doc: "Get alignment of type in bytes (compile-time evaluated)",
    },
    Intrinsic {
        name: "STRIDE_OF", category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Generic], param_count: 1, return_count: 1,
        strategy: CodegenStrategy::TypeLayout(crate::instruction::LayoutProperty::Stride),
        mlir_op: None, doc: "Declared aligned element stride",
    },
    Intrinsic {
        name: "BITS_OF", category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Generic], param_count: 1, return_count: 1,
        strategy: CodegenStrategy::TypeLayout(crate::instruction::LayoutProperty::Bits),
        mlir_op: None, doc: "Declared storage size in bits",
    },
    Intrinsic {
        name: "TYPE_ID",
        category: IntrinsicCategory::Platform,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
        ],
        param_count: 1, // declaration-owned type operand
        return_count: 1, // checked program-local type id
        strategy: CodegenStrategy::TypeIdentity,
        mlir_op: None,
        doc: "Checked identity of a complete type within one linked program",
    },
    Intrinsic {
        name: "TYPE_NAME",
        category: IntrinsicCategory::Platform,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // declaration-owned type operand
        return_count: 1, // type name string
        strategy: CodegenStrategy::TypeInspect(crate::instruction::TypeInspection::Name),
        mlir_op: None,
        doc: "Diagnostic name of the complete declared type",
    },
    Intrinsic {
        name: "NEEDS_DROP",
        category: IntrinsicCategory::Platform,
        hints: &[
            IntrinsicHint::Pure,
            IntrinsicHint::ConstEval,
            IntrinsicHint::Generic,
        ],
        param_count: 1,  // declaration-owned type operand
        return_count: 1, // bool
        strategy: CodegenStrategy::TypeInspect(crate::instruction::TypeInspection::NeedsDrop),
        mlir_op: None,
        doc: "Whether the selected declaration-owned destruction plan performs cleanup",
    },
    // =========================================================================
    // Additional intrinsics for user-facing stdlib functions
    // =========================================================================
    Intrinsic {
        name: "pow_f32",
        category: IntrinsicCategory::Math,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PowF32),
        mlir_op: Some("llvm.intr.pow.f32"),
        doc: "Float32 power function",
    },
    Intrinsic {
        name: "char_is_alphanumeric",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CharIsAlphanumeric),
        mlir_op: None,
        doc: "Check if character is alphanumeric",
    },
    Intrinsic {
        name: "rdtscp",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Inline],
        param_count: 0,
        return_count: 2,
        strategy: CodegenStrategy::Rdtscp,
        mlir_op: None,
        doc: "Read the x86_64 TSC and IA32_TSC_AUX in one supported RDTSCP",
    },
    Intrinsic {
        name: "rdtsc",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Inline],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::Rdtsc),
        mlir_op: Some("llvm.intr.readcyclecounter"),
        doc: "Read CPU timestamp counter",
    },
    Intrinsic {
        name: "catch_unwind",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::MemoryEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::CatchUnwind),
        mlir_op: None,
        doc: "Execute closure and catch panics, returning Result",
    },
    Intrinsic {
        name: "ptr_to_ref",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrToRef),
        mlir_op: None,
        doc: "Convert raw pointer to reference",
    },
    Intrinsic {
        name: "ptr_to_mut_ref",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Pure, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        // MEM-BULK-ADDR-DUAL-1 third leg: the mutable twin was
        // UNREGISTERED (LoadNil) — every `memset(ptr_to_mut_ref(...))`
        // chain received a nil destination.  Same Tier-0 identity as
        // ptr_to_ref (the pointer IS the ref).
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::PtrToRef),
        mlir_op: None,
        doc: "Convert raw pointer to mutable reference",
    },
    Intrinsic {
        name: "exclusive_mut_ref",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::Unsafe, IntrinsicHint::Inline],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::ExclusiveMutRef),
        mlir_op: None,
        doc: "Promote a live interior-mutability reference (e.g. MutexGuard) to an exclusive &mut T",
    },
    Intrinsic {
        name: "spin_loop_hint",
        category: IntrinsicCategory::Atomic,
        hints: &[IntrinsicHint::Inline],
        param_count: 0,
        return_count: 0,
        strategy: CodegenStrategy::OpcodeWithMode(Opcode::AtomicFence, 0xFF),
        mlir_op: Some("llvm.intr.x86.sse2.pause"),
        doc: "CPU spin hint for busy-waiting (alias for spin_hint)",
    },
    // =========================================================================
    // System Call Intrinsics (darwin/libsystem safe wrappers)
    // =========================================================================
    signal_watch("linux_signal_install", crate::signal_watch::SignalWatchOp::Install),
    signal_watch("linux_signal_take", crate::signal_watch::SignalWatchOp::Take),
    signal_watch("linux_signal_restore", crate::signal_watch::SignalWatchOp::Restore),
    signal_watch("linux_signal_reset", crate::signal_watch::SignalWatchOp::Reset),
    signal_watch("linux_signal_ignore", crate::signal_watch::SignalWatchOp::Ignore),
    Intrinsic {
        name: "sys_getpid",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SysGetpid),
        mlir_op: Some("verum.sys.getpid"),
        doc: "Get process ID (always succeeds)",
    },
    Intrinsic {
        name: "sys_gettid",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 0,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SysGettid),
        mlir_op: Some("verum.sys.gettid"),
        doc: "Get thread ID",
    },
    Intrinsic {
        name: "sys_mmap",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::MemoryEffect],
        param_count: 6,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SysMmap),
        mlir_op: Some("verum.sys.mmap"),
        doc: "Memory map (safe wrapper returning Result)",
    },
    Intrinsic {
        name: "sys_munmap",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::MemoryEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SysMunmap),
        mlir_op: Some("verum.sys.munmap"),
        doc: "Memory unmap (safe wrapper returning Result)",
    },
    Intrinsic {
        name: "sys_madvise",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::MemoryEffect],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SysMadvise),
        mlir_op: Some("verum.sys.madvise"),
        doc: "Memory advise (safe wrapper returning Result)",
    },
    Intrinsic {
        name: "sys_getentropy",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::SysGetentropy),
        mlir_op: Some("verum.sys.getentropy"),
        doc: "Get cryptographic random bytes (safe wrapper returning Result)",
    },
    // =========================================================================
    // Mach Kernel Operations (macOS)
    // =========================================================================
    Intrinsic {
        name: "mach_vm_allocate",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::MemoryEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachVmAllocate),
        mlir_op: Some("verum.mach.vm_allocate"),
        doc: "Mach VM allocate (safe wrapper returning Result<VmAddress, KernReturn>)",
    },
    Intrinsic {
        name: "mach_vm_deallocate",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::MemoryEffect],
        param_count: 2,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachVmDeallocate),
        mlir_op: Some("verum.mach.vm_deallocate"),
        doc: "Mach VM deallocate (safe wrapper returning Result<(), KernReturn>)",
    },
    Intrinsic {
        name: "mach_vm_protect",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect, IntrinsicHint::MemoryEffect],
        param_count: 3,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachVmProtect),
        mlir_op: Some("verum.mach.vm_protect"),
        doc: "Mach VM protect (safe wrapper returning Result<(), KernReturn>)",
    },
    Intrinsic {
        name: "mach_sem_create",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachSemCreate),
        mlir_op: Some("verum.mach.sem_create"),
        doc: "Mach semaphore create (safe wrapper returning Result<SemaphoreT, KernReturn>)",
    },
    Intrinsic {
        name: "mach_sem_destroy",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachSemDestroy),
        mlir_op: Some("verum.mach.sem_destroy"),
        doc: "Mach semaphore destroy (safe wrapper returning Result<(), KernReturn>)",
    },
    Intrinsic {
        name: "mach_sem_signal",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachSemSignal),
        mlir_op: Some("verum.mach.sem_signal"),
        doc: "Mach semaphore signal (safe wrapper returning Result<(), KernReturn>)",
    },
    Intrinsic {
        name: "mach_sem_wait",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachSemWait),
        mlir_op: Some("verum.mach.sem_wait"),
        doc: "Mach semaphore wait (safe wrapper returning Result<(), KernReturn>)",
    },
    Intrinsic {
        name: "mach_error_string",
        category: IntrinsicCategory::Platform,
        hints: &[],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachErrorString),
        mlir_op: Some("verum.mach.error_string"),
        doc: "Mach error string lookup (returns Text)",
    },
    Intrinsic {
        name: "mach_sleep_until",
        category: IntrinsicCategory::Platform,
        hints: &[IntrinsicHint::IoEffect],
        param_count: 1,
        return_count: 1,
        strategy: CodegenStrategy::InlineSequence(InlineSequenceId::MachSleepUntil),
        mlir_op: Some("verum.mach.sleep_until"),
        doc: "Mach sleep until deadline (safe wrapper returning Result<(), KernReturn>)",
    },
];

#[cfg(test)]
mod tests {
    use super::*;

    /// **T0220 binding pins.**  Both of these intrinsics take ZERO arguments
    /// and were bound to a `DirectOpcode` whose emission arm they could never
    /// reach: `cbgr_current_epoch` to `Opcode::TlsGet`, whose arm is guarded
    /// `if !args.is_empty()`, and `cbgr_advance_epoch` to `Opcode::Nop`, which
    /// has no arm at all.  Both therefore fell through
    /// `emit_intrinsic_direct_opcode` to its default `_ => LoadNil`, so
    /// `cbgr_current_epoch()` returned nil and `cbgr_advance_epoch()` did
    /// nothing — probed, the epoch read 1 both before and after a call.
    ///
    /// The dedicated sub-opcodes (`CurrentEpoch` 0x24, `AdvanceEpoch` 0x23)
    /// already carried the real behaviour on BOTH tiers; only the binding was
    /// missing.  This pins the BINDING rather than the handlers: the handlers
    /// were always correct, so a handler-level test passes with or without the
    /// fix and proves nothing.
    ///
    /// A zero-argument intrinsic must never be bound to `DirectOpcode` — there
    /// is no arm in that emitter it can satisfy.
    #[test]
    fn zero_arg_cbgr_epoch_intrinsics_are_not_bound_to_a_direct_opcode() {
        for name in ["cbgr_current_epoch", "cbgr_advance_epoch"] {
            let intrinsic = INTRINSIC_REGISTRY
                .lookup(name)
                .unwrap_or_else(|| panic!("{name} missing from the registry"));
            assert_eq!(intrinsic.param_count, 0, "{name} takes no arguments");
            assert!(
                !matches!(intrinsic.strategy, CodegenStrategy::DirectOpcode(_)),
                "{name} is bound to {:?} — a zero-argument intrinsic cannot \
                 satisfy any arm of emit_intrinsic_direct_opcode, so it will \
                 silently lower to LoadNil",
                intrinsic.strategy,
            );
        }
    }

    #[test]
    fn test_registry_initialization() {
        let registry = IntrinsicRegistry::new();
        assert!(registry.count() > 100, "Should have 100+ intrinsics");
    }

    #[test]
    fn test_intrinsic_lookup() {
        let info = INTRINSIC_REGISTRY.lookup("atomic_load_u64");
        assert!(info.is_some());
        let intrinsic = info.unwrap();
        assert_eq!(intrinsic.category, IntrinsicCategory::Atomic);
        assert_eq!(intrinsic.param_count, 2);
        assert_eq!(intrinsic.return_count, 1);
    }

    #[test]
    fn test_direct_opcode_intrinsics() {
        let info = INTRINSIC_REGISTRY.lookup("wrapping_add").unwrap();
        assert!(matches!(
            info.strategy,
            CodegenStrategy::DirectOpcode(Opcode::AddI)
        ));
    }

    #[test]
    fn test_syscall_intrinsics() {
        for i in 0..=6 {
            let name = format!("syscall{}", i);
            let info = INTRINSIC_REGISTRY.lookup(&name);
            assert!(info.is_some(), "Missing syscall{}", i);
            assert_eq!(info.unwrap().param_count, (i + 1) as u8);
        }
    }

    #[test]
    fn test_atomic_intrinsic_hints() {
        let info = INTRINSIC_REGISTRY.lookup("atomic_cas_u64").unwrap();
        assert!(info.hints.contains(&IntrinsicHint::MemoryEffect));
        assert!(info.hints.contains(&IntrinsicHint::MultiReturn));
    }

    #[test]
    fn test_pure_intrinsics() {
        let info = INTRINSIC_REGISTRY.lookup("wrapping_add").unwrap();
        assert!(info.is_pure());
        assert!(info.is_const_eval());
    }

    #[test]
    fn test_category_lookup() {
        let atomics = INTRINSIC_REGISTRY.by_category(IntrinsicCategory::Atomic);
        assert!(atomics.len() > 15, "Should have 15+ atomic intrinsics");
        assert!(atomics.contains(&"atomic_load_u64"));
    }

    #[test]
    fn test_unknown_intrinsic() {
        assert!(INTRINSIC_REGISTRY.lookup("nonexistent").is_none());
    }

    /// Pin the regex intrinsic naming. Earlier two of the four entries used
    /// uppercase ("REGEX_FIND_ALL") which broke `core/text/regex.vr` because
    /// `lookup` is case-sensitive and every other entry uses lowercase. Two
    /// more (is_match, split) had no entry at all even though the dispatcher
    /// existed in the interpreter kernel. This regression test fails loudly
    /// if any of the four lowercase names disappears or returns the wrong
    /// strategy.
    #[test]
    fn test_regex_intrinsics_registered_lowercase() {
        for (name, expected_params, expected_returns) in [
            ("regex_is_match", 2u8, 1u8),
            ("regex_find_all", 2, 1),
            ("regex_replace_all", 3, 1),
            ("regex_split", 2, 1),
            // #25 close-out: single-match / capture variants.
            ("regex_find", 2, 1),
            ("regex_replace", 3, 1),
            ("regex_captures", 2, 1),
        ] {
            let intr = INTRINSIC_REGISTRY
                .lookup(name)
                .unwrap_or_else(|| panic!("regex intrinsic `{name}` must be registered"));
            assert_eq!(intr.category, IntrinsicCategory::Regex, "{name} category");
            assert_eq!(intr.param_count, expected_params, "{name} param_count");
            assert_eq!(intr.return_count, expected_returns, "{name} return_count");
            assert!(
                matches!(intr.strategy, CodegenStrategy::InlineSequence(_)),
                "{name} strategy should be InlineSequence"
            );
        }
        // Guard against re-introduction of the uppercase typo.
        assert!(INTRINSIC_REGISTRY.lookup("REGEX_FIND_ALL").is_none());
        assert!(INTRINSIC_REGISTRY.lookup("REGEX_REPLACE_ALL").is_none());
        assert!(INTRINSIC_REGISTRY.lookup("REGEX_FIND").is_none());
        assert!(INTRINSIC_REGISTRY.lookup("REGEX_REPLACE").is_none());
        assert!(INTRINSIC_REGISTRY.lookup("REGEX_CAPTURES").is_none());
    }

    /// #12 / P3.2 — every `Syscall`-category intrinsic MUST carry
    /// `RequiresPermission`. Raw syscalls are the unconditional
    /// trust boundary: codegen will insert a
    /// `__permission_check(scope, target) -> Result<(),
    /// PermissionDenied>` gate before the intrinsic body so
    /// sandboxed contexts see a typed refusal instead of silent
    /// resource access. This pin test fails loudly if a future
    /// syscall-class intrinsic is added without the hint, locking
    /// the gating policy at the registry level.
    #[test]
    fn test_syscall_intrinsics_require_permission() {
        let mut tagged: Vec<&'static str> = Vec::new();
        let mut untagged: Vec<&'static str> = Vec::new();
        for name in INTRINSIC_REGISTRY.names() {
            let intr = INTRINSIC_REGISTRY.lookup(name).unwrap();
            if !matches!(intr.category, IntrinsicCategory::Syscall) {
                continue;
            }
            if intr.hints.contains(&IntrinsicHint::RequiresPermission) {
                tagged.push(name);
            } else {
                untagged.push(name);
            }
        }
        assert!(
            untagged.is_empty(),
            "every Syscall-category intrinsic must carry IntrinsicHint::RequiresPermission. \
             missing: {:?}",
            untagged
        );
        assert!(
            tagged.len() >= 7,
            "expected at least 7 syscall-class intrinsics tagged \
             (syscall0..=syscall6); got {}: {:?}",
            tagged.len(),
            tagged
        );
    }

    /// Sanity check: observational categories that happen to carry
    /// `IoEffect` (Time, Platform, Logging) MUST NOT carry
    /// `RequiresPermission`. Gating those would force every
    /// `print()` and every `monotonic_nanos()` through the
    /// permission router, breaking the latency budget on hot paths
    /// without securing anything (these intrinsics expose no
    /// caller-controlled resource targets).
    #[test]
    fn test_observational_intrinsics_skip_permission() {
        for name in INTRINSIC_REGISTRY.names() {
            let intr = INTRINSIC_REGISTRY.lookup(name).unwrap();
            let observational = matches!(
                intr.category,
                IntrinsicCategory::Time | IntrinsicCategory::Platform | IntrinsicCategory::Logging
            );
            if !observational {
                continue;
            }
            assert!(
                !intr.hints.contains(&IntrinsicHint::RequiresPermission),
                "observational intrinsic `{}` (category {:?}) must not carry \
                 RequiresPermission — it has no caller-controlled resource target",
                name,
                intr.category
            );
        }
    }
}
