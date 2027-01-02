//! Interpreter state management.
//!
//! The [`InterpreterState`] holds all runtime state for VBC execution:
//! - Registers
//! - Call stack
//! - Heap
//! - Module references
//! - Profiling data
//!
//! # V-LLSI Architecture
//!
//! The interpreter uses built-in opcodes and the stdlib for:
//! - CBGR operations (via verum_common types)
//! - Memory allocation (via V-LLSI syscall intrinsics)
//! - Stdlib functions (collections, I/O, crypto)
//!
//! This ensures consistent behavior between interpreter and JIT/AOT execution.
//! The V-LLSI bootstrap kernel provides initial allocator, syscall wrappers, and TLS
//! initialization before the full Verum runtime loads. This ensures consistent behavior
//! between interpreter (Tier 0) and JIT/AOT (Tier 1-3) execution.

mod ambient_roots;
mod bridge_extents;
pub use bridge_extents::BridgeExtents;
#[cfg(feature = "heap_census")]
mod cbgr_user_census;

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::module::{FunctionId, VbcModule};
use crate::value::Value;

use super::heap::Heap;
use super::error::{InterpreterError, InterpreterResult};
use super::registers::RegisterFile;
use super::stack::CallStack;

// Thread-local pointer to the current interpreter state.
// This is used for FFI callback re-entry: when C code calls back into Verum,
// the callback handler needs access to the interpreter state to execute
// Verum functions.
//

// SAFETY: This is inherently unsafe as it bypasses Rust's borrow checker.
// The pointer is only valid while the interpreter is executing an FFI call
// that might invoke callbacks. The caller must ensure:
// 1. The pointer is set before any callback-invoking FFI calls
// 2. The pointer is cleared after the FFI call completes
// 3. The interpreter state remains valid for the duration
thread_local! {
    static CURRENT_INTERPRETER: RefCell<Option<*mut InterpreterState>> = const { RefCell::new(None) };
}
use super::autodiff::GradientTape;
use super::gpu_simulator;

#[cfg(feature = "ffi")]
use crate::ffi::FfiRuntime;

// ============================================================================
// Well-Known Context Type IDs
// ============================================================================
//

// These are reserved context type IDs for the Verum runtime. User-defined
// context types should use IDs >= 0x1000.
//

// Reserved context type IDs for the scientific computing stack.
// User-defined context types should use IDs >= 0x1000.

/// Context type ID for PrecisionMode.
pub const CTX_TYPE_PRECISION_MODE: u32 = 0x0001;

/// Context type ID for ComputeDevice.
pub const CTX_TYPE_COMPUTE_DEVICE: u32 = 0x0002;

/// Context type ID for GradientTape.
pub const CTX_TYPE_GRADIENT_TAPE: u32 = 0x0003;

/// Context type ID for ParallelConfig.
pub const CTX_TYPE_PARALLEL_CONFIG: u32 = 0x0004;

/// Context type ID for MemoryPool.
pub const CTX_TYPE_MEMORY_POOL: u32 = 0x0005;

/// Context type ID for RandomSource.
/// Used for random tensor generation (rand, randn, randint).
pub const CTX_TYPE_RANDOM_SOURCE: u32 = 0x0006;

/// Context type ID for TrainingMode.
/// Used to distinguish training vs inference for dropout, batch norm, etc.
pub const CTX_TYPE_TRAINING_MODE: u32 = 0x0007;

/// First user-defined context type ID.
pub const CTX_TYPE_USER_START: u32 = 0x1000;

// ============================================================================
// PrecisionMode Context
// ============================================================================
//

// The PrecisionMode context controls floating-point arithmetic behavior:
// - Precision level (F16, F32, F64)
// - Rounding mode (IEEE 754 modes)
// - Denormal handling
//

// PrecisionMode: controls float precision and rounding for mathematical kernels.

/// IEEE 754 rounding modes for floating-point operations.
///
/// These map directly to hardware FPU rounding modes and are consistent
/// with the verum_smt::FloatRoundingMode enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum RoundingMode {
    /// Round to nearest, ties to even (IEEE 754 default).
    /// This is the most common mode and provides the best average accuracy.
    #[default]
    NearestTiesToEven = 0,

    /// Round to nearest, ties away from zero.
    /// Used in some financial calculations.
    NearestTiesToAway = 1,

    /// Round toward positive infinity (ceiling).
    TowardPositive = 2,

    /// Round toward negative infinity (floor).
    TowardNegative = 3,

    /// Round toward zero (truncation).
    TowardZero = 4,
}

impl RoundingMode {
    /// Convert from u8 to RoundingMode.
    pub fn from_u8(value: u8) -> Self {
        match value {
            0 => RoundingMode::NearestTiesToEven,
            1 => RoundingMode::NearestTiesToAway,
            2 => RoundingMode::TowardPositive,
            3 => RoundingMode::TowardNegative,
            4 => RoundingMode::TowardZero,
            _ => RoundingMode::NearestTiesToEven,
        }
    }
}

/// Floating-point precision levels.
///
/// Controls the precision used for tensor operations when the context
/// is active. Operations may promote to higher precision internally
/// and round to the target precision on output.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[repr(u8)]
pub enum FloatPrecision {
    /// Half precision (16-bit, IEEE 754 binary16).
    /// Exponent: 5 bits, Significand: 11 bits (10 stored).
    Half = 0,

    /// Brain float (16-bit, same exponent range as F32).
    /// Exponent: 8 bits, Significand: 8 bits (7 stored).
    BFloat16 = 1,

    /// Single precision (32-bit, IEEE 754 binary32).
    /// Exponent: 8 bits, Significand: 24 bits (23 stored).
    Single = 2,

    /// Double precision (64-bit, IEEE 754 binary64).
    /// Exponent: 11 bits, Significand: 53 bits (52 stored).
    #[default]
    Double = 3,
}

impl FloatPrecision {
    /// Convert from u8 to FloatPrecision.
    pub fn from_u8(value: u8) -> Self {
        match value {
            0 => FloatPrecision::Half,
            1 => FloatPrecision::BFloat16,
            2 => FloatPrecision::Single,
            3 => FloatPrecision::Double,
            _ => FloatPrecision::Double,
        }
    }

    /// Returns the number of bits for this precision.
    pub fn bits(&self) -> u8 {
        match self {
            FloatPrecision::Half | FloatPrecision::BFloat16 => 16,
            FloatPrecision::Single => 32,
            FloatPrecision::Double => 64,
        }
    }
}

/// PrecisionMode context for controlling floating-point behavior.
///
/// This context can be provided to tensor operations to control
/// precision, rounding, and denormal handling.
///
/// # Example Usage (in Verum)
///
/// ```verum
/// provide PrecisionMode {
///  precision: Single,
///  rounding_mode: NearestTiesToEven,
///  allow_denormals: true,
/// } {
///  // All tensor operations in this scope use F32 precision
///  let result = matrix_multiply(a, b);
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PrecisionMode {
    /// The target precision for floating-point operations.
    pub precision: FloatPrecision,

    /// The rounding mode for operations that require rounding.
    pub rounding_mode: RoundingMode,

    /// Whether denormal (subnormal) numbers are allowed.
    /// When false, denormals are flushed to zero for performance.
    pub allow_denormals: bool,
}

impl Default for PrecisionMode {
    fn default() -> Self {
        Self {
            precision: FloatPrecision::Double,
            rounding_mode: RoundingMode::NearestTiesToEven,
            allow_denormals: true,
        }
    }
}

impl PrecisionMode {
    /// Creates a new PrecisionMode with the specified precision.
    pub fn new(precision: FloatPrecision) -> Self {
        Self {
            precision,
            ..Default::default()
        }
    }

    /// Creates a PrecisionMode for fast F32 computation (flush denormals).
    pub fn fast_f32() -> Self {
        Self {
            precision: FloatPrecision::Single,
            rounding_mode: RoundingMode::NearestTiesToEven,
            allow_denormals: false,
        }
    }

    /// Creates a PrecisionMode for precise F64 computation.
    pub fn precise_f64() -> Self {
        Self {
            precision: FloatPrecision::Double,
            rounding_mode: RoundingMode::NearestTiesToEven,
            allow_denormals: true,
        }
    }

    /// Creates a PrecisionMode for mixed-precision training (F16 compute, F32 accumulate).
    pub fn mixed_precision() -> Self {
        Self {
            precision: FloatPrecision::Half,
            rounding_mode: RoundingMode::NearestTiesToEven,
            allow_denormals: false,
        }
    }

    /// Packs the PrecisionMode into a 64-bit value for NaN-boxing.
    ///
    /// Layout:
    /// - Bits 0-7: precision (u8)
    /// - Bits 8-15: rounding_mode (u8)
    /// - Bit 16: allow_denormals (bool)
    pub fn pack(&self) -> u64 {
        let precision = self.precision as u64;
        let rounding = (self.rounding_mode as u64) << 8;
        let denormals = if self.allow_denormals { 1u64 << 16 } else { 0 };
        precision | rounding | denormals
    }

    /// Unpacks a PrecisionMode from a 64-bit value.
    pub fn unpack(value: u64) -> Self {
        let precision = FloatPrecision::from_u8((value & 0xFF) as u8);
        let rounding_mode = RoundingMode::from_u8(((value >> 8) & 0xFF) as u8);
        let allow_denormals = (value >> 16) & 1 == 1;
        Self {
            precision,
            rounding_mode,
            allow_denormals,
        }
    }
}

// ============================================================================
// GPU Execution Context
// ============================================================================

/// GPU execution context for tracking device and buffer state.
///
/// In the interpreter, GPU operations are executed as CPU fallbacks.
/// This context tracks the simulated GPU state so that device management,
/// stream creation/destruction, and buffer allocation are consistent.
pub struct GpuContext {
    /// Current active device ID (0 = CPU fallback).
    pub device_id: u32,
    /// Active stream handles (stream_id -> is_active).
    pub streams: HashMap<u32, bool>,
    /// Next stream handle counter.
    pub next_stream_id: u32,
    /// Allocated GPU buffer addresses, tracked for proper deallocation.
    /// Maps pointer address to the allocation size.
    pub allocated_buffers: HashMap<usize, usize>,
    /// Event records: event_id -> timestamp (for real elapsed time measurement).
    pub events: HashMap<u32, std::time::Instant>,
    /// Next event handle counter.
    pub next_event_id: u32,
    /// Graph operation log for replay support.
    /// Each entry is (stream_id, operation_description).
    pub graph_ops: Vec<(u32, String)>,
    /// Whether graph capture is active.
    pub graph_capturing: bool,
}

impl GpuContext {
    /// Creates a new GPU context with CPU as the default device.
    pub fn new() -> Self {
        Self {
            device_id: 0,
            streams: HashMap::new(),
            next_stream_id: 1,
            allocated_buffers: HashMap::new(),
            events: HashMap::new(),
            next_event_id: 1,
            graph_ops: Vec::new(),
            graph_capturing: false,
        }
    }
}

impl GpuContext {
    /// Resets the GPU context, clearing all accumulated state.
    ///
    /// Call this between test executions to prevent unbounded growth of
    /// streams, buffers, events, and graph operation logs.
    pub fn reset(&mut self) {
        self.device_id = 0;
        self.streams.clear();
        self.next_stream_id = 1;
        self.allocated_buffers.clear();
        self.events.clear();
        self.next_event_id = 1;
        self.graph_ops.clear();
        self.graph_capturing = false;
    }
}

impl Default for GpuContext {
    fn default() -> Self {
        Self::new()
    }
}

/// Main interpreter state.
///
/// This structure holds all runtime state for executing VBC bytecode.
/// It is designed for single-threaded execution but can be cloned
/// for multi-threaded scenarios.
/// The host-function bridge a running script uses to call back into its host.
///
/// Host functions execute **re-entrantly on the host interpreter's state**
/// (via `call_closure_sync`), so they see the host's module, heap and globals.
/// The host is paused inside the `script_engine_eval` intrinsic for the whole
/// nested run, so its state stays valid throughout.
pub struct HostCallContext {
    /// Address of the host interpreter's `InterpreterState` (`0` = no host
    /// re-entry available).  Stored as `usize` rather than `*mut` so
    /// `InterpreterState`'s thread-safety profile is unchanged; cast back at
    /// the call site under the validity invariant above.
    pub(crate) host_state_addr: usize,
    /// Complete callables retained by the engine, with their host authority.
    pub(crate) host_fns: HashMap<String, super::script_engine::HostCallable>,
}

/// Cached bytecode slice for the active function frame.
///
/// Self-validating: a hit requires `module_ptr == Arc::as_ptr(&state.module)`,
/// `func_id == frame.function`, and `!ptr.is_null()`. Because `pinned_module`
/// retains a strong `Arc<VbcModule>` reference whenever `ptr` is non-null, a
/// pointer-identity match guarantees `strong_count >= 2` for that exact
/// `VbcModule` allocation, so `module.bytecode` cannot be moved, reallocated,
/// or dropped while cached. Any module swap, call, return, tail call, unwind,
/// generator switch, or task switch automatically misses and refreshes.
pub(super) struct ActiveBytecodeCache {
    pinned_module: Option<Arc<VbcModule>>,
    pinned_linked: Option<Arc<[u8]>>,
    module_ptr: *const VbcModule,
    links_epoch: u64,
    func_id: crate::module::FunctionId,
    ptr: *const u8,
    len: usize,
}

// SAFETY: `module_ptr` and `ptr` point into the immutable `VbcModule` owned by
// `pinned_module` (`Arc<VbcModule>`, which is `Send + Sync`). Moving the cache
// across threads preserves ownership of `pinned_module` and validity of `ptr`.
unsafe impl Send for ActiveBytecodeCache {}

impl Default for ActiveBytecodeCache {
    fn default() -> Self {
        Self {
            pinned_module: None,
            pinned_linked: None,
            module_ptr: std::ptr::null(),
            links_epoch: u64::MAX,
            func_id: crate::module::FunctionId(u32::MAX),
            ptr: std::ptr::null(),
            len: 0,
        }
    }
}

impl std::fmt::Debug for ActiveBytecodeCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ActiveBytecodeCache")
            .field("valid", &(!self.ptr.is_null()))
            .field("func_id", &self.func_id)
            .field("len", &self.len)
            .finish()
    }
}

impl ActiveBytecodeCache {
    #[inline]
    pub(super) fn invalidate(&mut self) {
        self.pinned_module = None;
        self.pinned_linked = None;
        self.module_ptr = std::ptr::null();
        self.links_epoch = u64::MAX;
        self.func_id = crate::module::FunctionId(u32::MAX);
        self.ptr = std::ptr::null();
        self.len = 0;
    }

    /// Populate the cache from an already-pinned `Arc<VbcModule>` and resolved slice.
    #[inline]
    pub(super) fn set_from_pinned(
        &mut self,
        module: &Arc<VbcModule>,
        links_epoch: u64,
        func_id: crate::module::FunctionId,
        slice: &[u8],
    ) {
        let mod_ptr = Arc::as_ptr(module);
        if self.module_ptr != mod_ptr {
            self.pinned_module = Some(Arc::clone(module));
            self.module_ptr = mod_ptr;
        }
        self.pinned_linked = None;
        self.links_epoch = links_epoch;
        self.func_id = func_id;
        self.ptr = slice.as_ptr();
        self.len = slice.len();
    }

    /// Populate the cache from a verified immutable archive body slice (T6605).
    #[inline]
    pub(super) fn set_from_linked(
        &mut self,
        module: &Arc<VbcModule>,
        linked: &Arc<[u8]>,
        links_epoch: u64,
        func_id: crate::module::FunctionId,
    ) {
        let mod_ptr = Arc::as_ptr(module);
        if self.module_ptr != mod_ptr {
            self.pinned_module = Some(Arc::clone(module));
            self.module_ptr = mod_ptr;
        }
        self.pinned_linked = Some(Arc::clone(linked));
        self.links_epoch = links_epoch;
        self.func_id = func_id;
        self.ptr = linked.as_ptr();
        self.len = linked.len();
    }
}

/// A source allocation retains its owning family even after the payload
/// moves out. A surviving Weak can still refer to the Shared counters.
pub(super) enum SourceHeapSlot {
    Heap(Option<crate::types::TypeRef>),
    Shared(Option<crate::types::TypeRef>),
}

/// EqG selects the first exact owner in table order, including when
/// equivalent names came through different interned string IDs. The
/// general resolver's suffix search and body ranking do not apply here.
#[derive(Default)]
pub(super) struct EqualityTargets {
    module: std::sync::Weak<VbcModule>,
    methods: verum_common::Map<verum_common::Text, FunctionId>,
}

impl EqualityTargets {
    pub(super) fn lookup(
        &mut self,
        module: &Arc<VbcModule>,
        owner: crate::types::StringId,
    ) -> Option<FunctionId> {
        let name = module.get_string(owner)?;
        // A Weak keeps the allocation identity unique across replacement
        // and copy-on-write without retaining the old module's contents.
        if self.module.as_ptr() != Arc::as_ptr(module) {
            let mut methods = verum_common::Map::new();
            for desc in &module.functions {
                if let Some(prefix) = module
                    .get_string(desc.name)
                    .and_then(|s| s.strip_suffix(".eq"))
                {
                    methods.entry(verum_common::Text::from(prefix)).or_insert(desc.id);
                }
            }
            self.methods = methods;
            self.module = Arc::downgrade(module);
        }
        self.methods.get_borrowed(name).copied()
    }
}

/// Mutable execution state of one interpreter instance: registers, frames, heap, contexts and the CBGR bookkeeping shared by every dispatch handler.
pub struct InterpreterState {
    linux_signal_watches: super::linux_signal::OwnedWatches,
    pub(super) blocking_pools: super::task_pool::TaskPools,
    /// Current module being executed.
    pub module: Arc<VbcModule>,

    /// Verified immutable stdlib archive body references resolved by identity (T6605).
    pub(super) linked_bodies: Option<Arc<crate::archive::ResolvedBodyLinks>>,
    /// Monotone generation bumped whenever `linked_bodies` is attached, cleared,
    /// or evicted by `replace_image`. Prevents ABA collisions across two link
    /// sets on the same `Arc<VbcModule>` and forces derived dispatch caches to reset.
    pub(super) linked_bodies_epoch: u64,

    /// Cached bytecode slice for the active function frame (Track D4).
    pub(super) bc_cache: ActiveBytecodeCache,

    /// Cold side-slot for the 1-byte `DispatchStatus` return channel (T6604).
    pub(super) dispatch_return: super::dispatch_table::return_channel::DispatchReturnSlot,

    /// Cache created only on opt-in at image admission. Later revocation
    /// retains observations but denies all native execution and compilation.
    pub(crate) baseline_jit: Option<Box<crate::jit::JitCache>>,

    /// Declaration-only parameter layouts for the active linked image.
    pub(super) conventions: super::dispatch_table::conventions::Conventions,
    /// Declaration-only cleanup plans. Carries no allocation authority.
    pub(super) drop_plans: Option<Box<super::dispatch_table::handlers::flat_drop::Plans>>,
    /// Cached verification of canonical `core.collections.map.Map` + `Slot`
    /// 4-word record layouts for the active linked image.
    pub(super) canonical_map_layout: Option<(crate::types::TypeId, bool)>,
    /// Cached immutable method classification for synchronous stdlib fast-paths
    /// (`List.join`, `Map.{get,insert}`, `Maybe.{unwrap_or,unwrap}`), keyed by
    /// `FunctionId` and cleared on every image rebind.
    pub(super) direct_method_cache:
        super::AddrTable<FunctionId, super::dispatch_table::handlers::map_probe::DirectMethodKind>,
    /// Bounded monomorphic typed closure plans. No value or heap authority.
    pub(super) typed_call: Option<Box<super::dispatch_table::handlers::typed_calls::Plan>>,
    /// Single-use ownership evidence for locally consumed scalar sums.
    pub(super) transient: super::transient::Sites,
    /// Direct calls and intercept classifications belong to one linked image.
    pub(super) direct_calls: super::dispatch_table::handlers::direct_calls::Sites,

    /// Weak identity also detects copy-on-write and prevents address reuse.
    /// The primary image is always searched before named imports.
    cache_image: std::sync::Weak<VbcModule>,
    imports: indexmap::IndexMap<verum_common::Text, Arc<VbcModule>>,

    /// The operands of the most recent generic equality (`EqG`), kept so
    /// a failing `Assert` can SAY WHAT DIFFERED.
    ///
    /// `assert_eq` lowers to `EqG` + `Assert` and `assert_ne` to
    /// `EqG` + `Not` + `Assert`, with the message interned at compile
    /// time — so the default text was `assertion failed: left != right`
    /// and nothing else, for every one of them. Thirty-seven of the
    /// suite's 168 failures reported exactly that and no values, which
    /// is a failure you cannot begin to diagnose without re-running it
    /// by hand.
    ///
    /// Holds `(register written, left, right, pc just after the
    /// instruction)`. `Not` forwards it — with its own end-pc — so the
    /// `assert_ne` shape is covered by the same memo.
    ///
    /// The read side demands BOTH that the register is the one the
    /// assertion tests AND that the memo's end-pc is where the `Assert`
    /// instruction begins. Register alone is not enough: temporaries are
    /// recycled, so a later bare `assert(cond)` can land on the same
    /// register number and would otherwise be handed a stale pair of
    /// values — evidence that looks authoritative and is not. Adjacency
    /// is exact and costs one `u32` compare.
    pub last_generic_eq: Option<(crate::instruction::Reg, Value, Value, u32)>,
    pub(super) equality_targets: EqualityTargets,

    /// Host-provided global values, keyed by name — the data-exchange channel
    /// for the embedded scripting engine (`core.script`).  The engine seeds
    /// these from the host before a script runs and reads back any the script
    /// wrote afterwards; scripts access them via the `script_global_*`
    /// intrinsics.  Empty for ordinary (non-scripted) execution.
    pub host_globals: HashMap<String, Value>,

    /// Host-function bridge for a running script (`core.script`): lets the
    /// script call back into functions the host registered on the engine.
    /// `Some` only while a script runs that was launched with a host context;
    /// `None` for ordinary execution.
    pub host_call_ctx: Option<HostCallContext>,
    /// Stable across moves, invalidated when this state's heap is reset or dropped.
    pub(crate) host_callable_lifetime: Arc<()>,
    /// Opaque script engine owners. IDs never repeat across interpreter lifetimes.
    pub(crate) script_engines:
        HashMap<u64, Arc<std::sync::Mutex<super::script_engine::ScriptEngine>>>,

    /// Owned snapshots of the values a script wrote via `script_set_*`,
    /// captured AT WRITE TIME (while the heap value is valid). A `ScriptWorld`
    /// reads these back after the eval to persist them across script runs —
    /// reading them from the raw `host_globals` table afterwards would be too
    /// late (a heap `Text` does not survive the eval's frame teardown).
    pub shared_writes: HashMap<String, crate::interpreter::script_engine::ScriptValueOwned>,

    /// Register file.
    pub registers: RegisterFile,

    /// Call stack.
    pub call_stack: CallStack,

    /// Generic-witness sidecar (#44-B): type args staged by
    /// `Extended/SetCallWitness` for the immediately-following `CallM`.
    /// `handle_call_method` takes this at entry and attaches it to the
    /// callee frame it pushes; builtin-intercept outcomes drop it.
    pub pending_call_witness: Option<super::WitnessTable>,

    /// Deref-hop receiver substitute (T1183).
    ///
    /// The `Deref` last resort in `handle_call_method` unwraps ONE
    /// wrapper layer and re-runs the same instruction against the
    /// inner value. It used to publish that inner value by WRITING it
    /// into the receiver's register — which is the register of the
    /// VARIABLE, so the substitution outlived the call and the
    /// variable stopped being a wrapper:
    ///
    /// ```text
    /// let s: Shared<dyn Src> = Shared.new(Git { url: "a" });
    /// s.strong_count()   // 1
    /// s.describe()       // "git", via the deref hop
    /// s.strong_count()   // PANIC: no `strong_count` on `Git`
    /// ```
    ///
    /// This carries the substitute beside the register instead. The
    /// re-run takes it at entry and clears it, so exactly one read
    /// sees the unwrapped value and the register is never touched.
    pub pending_deref_receiver: Option<Value>,

    /// Heap allocator.
    pub heap: Heap,

    /// Execution statistics.
    pub stats: ExecutionStats,

    /// Opt-in, execution-owned CBGR dispatch observations. Never copied into
    /// another interpreter or retained across reset.
    pub(super) cbgr_diagnostics: Option<super::diagnostics::CbgrCapture>,
    pub(super) method_profile: Option<Box<super::method_profile::MethodProfile>>,

    /// Configuration options.
    pub config: InterpreterConfig,

    /// Context stack for scoped context values.
    pub context_stack: ContextStack,

    /// A weak owner prevents address reuse and invalidates the projection
    /// on module replacement, including Arc::make_mut.
    ctx_dense_slot_map: Option<(std::sync::Weak<VbcModule>, HashMap<u32, u32>)>,

    /// V-LLSI defer stack — pairs of (cleanup_fn_id, arg) registered
    /// via `core.sys.context_ops.defer_register`. The interpreter
    /// maintains stack depth + push/pop semantics so user-code
    /// patterns that key off `defer_depth()` work end-to-end; actual
    /// callback invocation under `defer_execute` / `defer_run_to` is
    /// deferred to the AOT path (the interpreter can't synthesise an
    /// indirect dispatch for an arbitrary `fn(Int) -> Int` pointer
    /// without going through the Tier-1 call-frame machinery).
    pub defer_stack: Vec<(i64, i64)>,

    /// V-LLSI file-descriptor table — backs `__file_open_raw` /
    /// `__file_read_raw` / `__file_write_raw` / `__file_close_raw` /
    /// `__file_size_raw` / `__file_seek_raw` under Tier-0, AND (T0111)
    /// the child pipe fds that `__process_spawn_raw` captures.  Tier-1
    /// AOT uses real OS-level fds via libSystem / direct syscall.
    /// The interpreter assigns synthetic fd ids starting at 100 (to
    /// avoid colliding with the host POSIX 0/1/2 sentinels) and stores
    /// the backing `std::fs::File` here keyed by the synthetic id.
    /// Reads/closes resolve through the `host_fd_*` bridge in
    /// `dispatch_table/handlers/process_runtime.rs` (open_files-first,
    /// raw-host-fd fallback).
    pub open_files: std::collections::HashMap<i64, std::fs::File>,

    /// Next synthetic fd id to hand out from `__file_open_raw` /
    /// `__process_spawn_raw` pipe registration.
    /// Monotonically increases; never reused even after `__file_close_raw`
    /// to avoid use-after-close hazards in the same interpreter session.
    pub next_fd: i64,

    /// Async task queue for spawned tasks.
    pub tasks: TaskQueue,
    pub(super) task_continuations:
        verum_common::Map<TaskId, super::dispatch_table::task_turn::TaskContinuation>,
    pub(super) executing_task: Option<TaskId>,
    pub(super) task_may_suspend: bool,
    pub(super) turn_yielded: bool,
    pub(super) waiting_for: Option<TaskId>,
    pub(super) dispatch_deadline: Option<std::time::Instant>,

    /// Generator registry for fn* functions.
    ///
    /// Generator registry: stores Generator structs indexed by GeneratorId. Each generator
    /// holds saved_pc, saved_registers, saved_contexts, yielded_value, and status.
    pub generators: GeneratorRegistry,

    /// Currently executing generator (if in generator context).
    ///
    /// When a generator is being executed (resumed), this holds its ID.
    /// Used by Yield instruction to know which generator to suspend.
    pub current_generator: Option<GeneratorId>,

    /// Current log level filter (0=Error, 1=Warning, 2=Info, 3=Debug, 4=Trace).
    /// Default is 2 (Info). Set via LogExtended::SetLevel.
    pub log_level: i64,

    /// Nursery registry for structured concurrency.
    ///
    /// Structured concurrency: nursery blocks spawn tasks and await_all joins them.
    /// Supports timeout, max_tasks, on_error (cancel_all/wait_all/fail_fast) options.
    pub nurseries: NurseryRegistry,

    /// Gradient tape for autodiff operations.
    pub grad_tape: GradientTape,

    /// Whether a gradient scope is currently recording.
    ///
    /// This is the single gate for forward tape recording. Every arithmetic
    /// handler tests it and, while false (the overwhelmingly common case),
    /// does no autodiff work at all — see `interpreter::autodiff_record`.
    pub grad_recording: bool,
    pub(crate) grad_guards: super::autodiff_record::RecordingGuards,
    pub(crate) grad_guard_sequence: u32,

    /// Invocation that owns the active scalar recording.
    pub(crate) scalar_recording: Option<super::autodiff_record::ScalarRecording>,
    pub(crate) hessian_input: Option<super::autodiff_record::HessianInput>,
    pub(crate) hessian_dependencies: verum_common::Set<super::autodiff::TensorId>,

    /// Maps a physical register slot to the tape node the
    /// slot currently holds, stamped with the value bits recorded at the time.
    ///
    /// The stamp is what makes the mapping safe against register reuse: a slot
    /// whose bits no longer match was overwritten by some untracked
    /// instruction, so the entry is treated as absent rather than trusted.
    /// Only populated while `grad_recording` is set.
    pub grad_reg_nodes: std::collections::HashMap<u32, (super::autodiff::TensorId, u64)>,

    /// Binding of a value being returned, held across the frame pop so it can
    /// be re-attached in the caller's frame.
    pub grad_pending_return: Option<(super::autodiff::TensorId, u64)>,

    /// Name of the first operation without a VJP rule that ran inside the
    /// active gradient scope, if any. Such an operation breaks the chain, so
    /// the pullback reports it instead of returning a silently wrong zero.
    pub grad_unsupported: Option<&'static str>,

    /// GPU execution context for device/stream/buffer tracking.
    pub gpu_context: GpuContext,

    /// GPU thread context for CPU-fallback kernel execution.
    /// Set before each kernel thread execution; queried by thread intrinsic opcodes.
    pub gpu_thread_ctx: Option<gpu_simulator::GpuThreadContext>,

    /// Per-block shared memory for the currently executing GPU block.
    /// Shared across all threads within a block during kernel execution.
    pub gpu_shared_memory: Option<gpu_simulator::SharedMemoryBlock>,

    /// Shared memory allocation offset (bump allocator within the block).
    pub gpu_shared_mem_offset: usize,

    /// Method dispatch inline cache: (method_name_id, receiver_type_id) -> FunctionId.
    /// Caches the last resolved function for each (method, receiver type) pair.
    /// Keying by method_id alone is unsound: two types implementing the same
    /// protocol method (e.g., `MockDatabase.name` and `InMemoryDatabase.name`
    /// both satisfying `Named`) would collide, and the first-caller's resolution
    /// would silently apply to every subsequent receiver of either type.
    /// type_id == 0 is the sentinel for non-pointer / headerless receivers
    /// (primitives, nil); those retain the old by-method-name behavior since
    /// they have no concrete receiver type anyway.
    pub method_cache: HashMap<(u32, u32), crate::FunctionId>,
    pub(super) bound_cache: super::bound_cache::BoundCache,

    /// Operator-method dispatch memo for the generic-arithmetic object
    /// arm: receiver type, operand type and operator name identify the resolved
    /// bodied function, or `None` when the type has no such method
    /// (negative results are cached too, so non-dispatchable heap
    /// operands don't rescan the function table on every element op).
    /// Invalidated with method_cache on reset, replacement and import changes.
    pub operator_method_cache:
        HashMap<(u32, Option<crate::types::TypeId>, &'static str), Option<crate::FunctionId>>,

    /// **Type-name → TypeId index** built once per loaded module so the
    /// 163 `wrap_in_variant` / `alloc_record_n_fields` callsites in
    /// `handlers/heap_helpers.rs` resolve in O(1) instead of doing a
    /// linear scan of `module.types` (which can run hundreds of types
    /// for stdlib-heavy programs) on every IO operation.  Filters out
    /// `TypeKind::Protocol` entries so the index value is the
    /// implementing record/sum-type, not the protocol declaration —
    /// matches the pre-cache linear-scan semantics of
    /// `lookup_type_id_by_name`.
    ///
    /// First declaration wins in load order. Replacement retains the
    /// original position and removes names that no longer exist.
    pub type_name_index: HashMap<String, crate::types::TypeId>,

    /// **Protocol-name set** — the dual of `type_name_index` for
    /// `TypeKind::Protocol` entries.  Lets the CallM dispatcher decide
    /// "is this qualified token's qualifier a protocol?"
    /// (PROTOCOL-QUALIFIED-IS-DYN-1) in O(1) instead of scanning
    /// `module.types` on every dotted method token.  Same lifecycle as
    /// `type_name_index`, including the replacement of a named import.
    pub protocol_name_index: std::collections::HashSet<String>,

    /// Immutable Text, byte slices and boxed 64-bit integers, indexed by the constant pool.
    /// Each interpreter owns its own allocations for the lifetime of the module.
    pub literal_cache: Vec<Option<Value>>,

    // Reverse receipts for heap Text only. A MODULE_LITERAL bit or a pointer in
    // the public cache alone is insufficient evidence of a live module owner.
    text_literals: verum_common::Map<usize, (crate::module::ConstId, u32, u16)>,

    // Pure word results can share an immutable scalar carrier. No guest
    // address, intermediate hasher state or witness is a cache key.
    pub(super) word_results: super::AddrTable<i64, Value>,

    /// Captured stdout output (for test execution).
    pub stdout_buffer: String,

    /// Captured stderr output (for test execution).
    pub stderr_buffer: String,

    /// Whether to capture output instead of writing to real stdout/stderr.
    pub capture_output: bool,

    /// Exception handler stack for try-catch blocks.
    ///
    /// Each entry contains the handler PC and the call stack depth
    /// when the try block was entered.
    pub exception_handlers: ExceptionHandlerStack,

    /// Pending handoff to the active exception handler.
    pub current_exception: Option<PendingException>,

    /// Argument stack for variadic function calls (Push/Pop).
    pub arg_stack: Vec<Value>,

    /// Currently awaited task ID (for async task completion tracking).
    ///
    /// When Await is called on a Pending task, the task is executed synchronously.
    /// This field tracks which task is being awaited so that when the task function
    /// returns, we can mark the task as Completed with the return value.
    pub awaiting_task: Option<TaskId>,

    /// Whether the verum_runtime context system has been initialized.
    ///
    /// The runtime context system (verum_runtime::context::ffi) provides cross-boundary
    /// context propagation for async tasks and FFI calls. It must be initialized once
    /// per thread before use.
    ///
    /// Context system (Level 2 dynamic DI): provide/using keywords with ~5-30ns
    /// lookup via task-local storage. Must be initialized once per thread before
    /// use. The context environment (theta) is stored in task-local storage and
    /// inherited on spawn. Context methods can be sync or async.

    /// Thread-local storage slots for V-LLSI TLS operations.
    ///
    /// Provides per-interpreter TLS storage that can be accessed via
    /// TlsGet/TlsSet opcodes. Slots are indexed by integer keys.
    ///
    /// Thread-local storage for VBC interpreter. Provides per-interpreter TLS
    /// accessed via TlsGet/TlsSet opcodes, indexed by integer keys. Used by
    /// the context system and other thread-local state.
    pub(super) tls_slots: HashMap<usize, verum_common::Heap<Cell<Value>>>,
    pub(super) static_scalars: super::static_scalars::StaticScalars,
    /// Persistent guest values owned by this running program and its scheduled tasks.
    pub(super) program_slots: verum_common::Map<u16, verum_common::Heap<Cell<Value>>>,
    /// Constructors that completed in this interpreter's current program instance.
    pub(super) initialized_statics: verum_common::Set<FunctionId>,

    /// Process-wide backing cells for `static mut X: T = init;` declarations.
    /// Task #26 [E2] enabler — gives `&STATIC_MUT as *mut T` a stable byte-
    /// addressable storage with a real address.
    ///
    /// Indexed by the same `slot` id as `tls_slots` (the TLS-slot mechanism
    /// reuses its id-allocation here). `Box<UnsafeCell<u64>>` is used because
    /// (a) Box's heap allocation gives a stable address for the cell's
    /// lifetime — HashMap rehashes don't move the Box's contents, and (b)
    /// `UnsafeCell<u64>` is exactly 8 bytes aligned-to-8, which is enough for
    /// every primitive `static mut` (UInt8/16/32/64/Bool/Int/Float) and the
    /// alignment guarantees correct atomic op semantics across byte/word
    /// access patterns. Statics whose declared type is wider than 8 bytes
    /// (arrays / records — e.g. `static mut SIGNAL_HANDLERS: [Int; 64]`)
    /// continue to use TLS storage; the codegen helper
    /// `try_compile_static_mut_addr` only fires for scalar `&STATIC as *T`
    /// patterns.
    ///
    /// Allocated lazily by `handle_static_mut_addr` on first read, defaults
    /// to zero — matching the canonical init for every audit-ring / allocator
    /// flag/counter static (CAP_AUDIT_ENABLED = 0, CAP_AUDIT_NEXT_SEQ = 0,
    /// PAGE_MANAGER_LOCK = 0). Non-zero initializers for scalars need a
    /// codegen extension (emit `StaticMutAddr` + `DerefMutRaw` in the
    /// `__tls_init_<X>` ctor) — not required for the audit-ring closure.
    pub static_mut_cells: HashMap<u16, Box<std::cell::UnsafeCell<u64>>>,

    /// WIDE static-mut cells (T0133): stable 8-aligned storage for
    /// `static mut` declarations wider than 8 bytes (`[Int; 64]`,
    /// `[Byte; N]`). `Box<[UnsafeCell<u64>]>` gives one stable base
    /// address per slot for the interpreter's lifetime; length =
    /// ceil(byte_size / 8) words, zero-initialised — same contract as
    /// the scalar cells above, at width. Keyed by the SAME slot ids.
    pub static_mut_wide_cells: HashMap<u16, Box<[std::cell::UnsafeCell<u64>]>>,

    /// CBGR bypass depth counter for performance-critical sections.
    ///
    /// When non-zero, CBGR validation is temporarily disabled.
    /// Incremented by BypassBegin, decremented by BypassEnd.
    pub cbgr_bypass_depth: u32,

    /// Exact-arity route in this image (see handlers/call_route.rs).
    /// Only immutable descriptor decisions are cached. Runtime probes may
    /// decline for one value and succeed for the next.
    pub intercept_verdicts: Vec<u8>,

    /// Last identity issued by the shared bridge allocation/generation issuer.
    /// Its native counterpart is `verum_ir_generation_counter`. The counter
    /// never wraps; allocation and explicit reservation refuse on exhaustion.
    /// This is independent of the epoch and survives interpreter reset.
    pub cbgr_generation_counter: u64,

    /// Tracks base addresses of raw CBGR allocations (AllocationHeader starts).
    ///
    /// When `Heap.new(value)` allocates a CBGR object, the raw allocation base
    /// (where the AllocationHeader starts) is stored here. This allows `GetField`
    /// to detect CBGR header pointers and use raw u32 field access instead of
    /// the normal ObjectHeader + Value-sized field layout.
    pub cbgr_allocations: super::heap::AddrSet,
    /// Element witness captured by an owning VBC cell constructor. Raw
    /// transfer preserves it until the allocation is retired.
    pub(super) heap_cell_elements: verum_common::Map<usize, crate::types::TypeRef>,
    /// Issued payload declarations keyed by the exact live CBGR allocation base.
    pub(super) source_heap_slots: verum_common::Map<usize, SourceHeapSlot>,

    /// Interval index over the live **bridge allocations** — the packed byte
    /// blocks `cbgr_allocate` / `cbgr_alloc_zeroed` hand to Verum code
    /// (`user_ptr → payload length`).
    ///
    /// Scope note: `os_alloc` buffers are NOT in this index.  On macOS
    /// `os_alloc` reaches a real `mmap` through libSystem rather than the
    /// name-keyed intercept in `ffi_extended.rs`, so there is no interpreter
    /// site that sees both the address and the length — indexing them needs
    /// the FFI return path, which is a separate piece of work.  `ptr_write`
    /// through an `os_alloc` buffer is therefore still the Tier-0 no-op
    /// described in T0108; it is recorded, not silently covered.
    ///
    /// `cbgr_allocations` cannot answer "which allocation contains this
    /// interior address?": it is a hash set (no ordered lookup) and it
    /// deliberately mixes two key kinds — the T0451 header-model entries
    /// key on the HEADER address, while the `mmap` intercept and the
    /// `VERUM_CBGR_LEGACY_ALLOC` kill-switch register headerless DATA
    /// addresses.  A nearest-below scan over that set would read a
    /// "size" field out of user data for the headerless entries, so the
    /// extents are indexed explicitly instead of re-derived.
    ///
    /// Written at every place a bridge block comes into existence, alongside
    /// the `cbgr_allocations` entry for the same block, so the two indexes
    /// cannot drift.  Consumed by `handle_deref` / `handle_deref_mut` to tell
    /// an Int-tagged **bridge address** (raw packed bytes) from an Int-tagged
    /// plain integer — the two worlds a single `*const T` fronts (T0108).
    pub cbgr_bridge_extents: BridgeExtents,
    #[cfg(feature = "heap_census")]
    pub(super) cbgr_user_traffic: cbgr_user_census::Ledger,

    /// Flat user-visible TLS slots backing the `tls_slot_get/set/has/clear`
    /// stdlib quartet (FfiExtended 0x59-0x5C).  DELIBERATELY separate from
    /// the context system's internal TLS table — the runtime populates that
    /// one (a probe found slot 245 already holding a context object), so
    /// sharing it made user slots collide with `provide` machinery.  The
    /// AOT twin is the `__verum_tls_slots` thread_local global — same
    /// isolation.
    pub user_tls_slots: std::collections::HashMap<u16, Value>,

    /// Tracks the source pointer of the most recent CBGR data deref.
    /// When Deref reads a Value from a CBGR data pointer, this records
    /// (destination_reg, data_ptr_addr) so that a subsequent RefCreate
    /// can create a reference back to the original memory location
    /// instead of a register-based reference. Cleared after each use.
    pub cbgr_deref_source: Option<(u16, usize)>,

    /// Tracks data pointer addresses of mutable pointer-based references.
    /// When RefMut creates a pointer-based reference (via deref_source or
    /// CBGR allocation passthrough), the data address is stored here so
    /// that epoch_caps/can_write can detect mutability on pointer refs.
    pub cbgr_mutable_ptrs: super::heap::AddrSet,

    /// Tracks the creation epoch for pointer-based CBGR references.
    /// When RefCreate/RefMut creates a pointer-based reference from &*heap_value,
    /// the current epoch is recorded so that .epoch() returns the reference
    /// creation time, not the allocation time.
    pub cbgr_ref_creation_epoch: super::heap::AddrTable<usize, u64>,

    /// CBGR validation counter for statistics.
    ///
    /// Counts the number of reference validations performed.
    pub cbgr_validation_count: u64,

    /// FFI runtime for libffi-based external function calls.
    ///
    /// This is the new FFI system that uses libffi for dynamic dispatch.
    /// It provides cross-platform support for calling native C functions
    /// from VBC bytecode at Tier 0 (interpreter).
    ///
    /// Lazily initialized on first FFI call to avoid overhead when FFI
    /// is not used.
    #[cfg(feature = "ffi")]
    pub ffi_runtime: Option<FfiRuntime>,

    /// Temporary FFI array buffers for marshalling Verum arrays to C-typed contiguous memory.
    /// Cleared after each FFI call completes.
    #[cfg(feature = "ffi")]
    pub ffi_array_buffers: Vec<FfiArrayBuffer>,

    /// Pending drops for struct fields.
    ///
    /// When dropping a struct without its own Drop impl, its fields are added here
    /// to be dropped one at a time (since each drop may invoke a user-defined function).
    pub pending_drops: Vec<Value>,

    /// Global instruction counter shared across all dispatch loop invocations.
    ///
    /// Unlike the previous per-loop `loop_count`, this counter is incremented by
    /// every dispatch loop (including nested ones from closures, iterators, generators,
    /// etc.) and checked against `config.max_instructions`. This prevents infinite
    /// loops that span nested dispatch calls from bypassing the instruction limit.
    pub global_instruction_count: u64,

    /// Snapshot of the dispatch counter at the last guest observation reset.
    /// Shared across nested calls. Never consulted by budget or cancellation checks.
    pub(super) instruction_count_origin: u64,

    /// VBC-COOP-SCHED-1 — current depth of nested cooperative
    /// task pumping.  Incremented when a reactor-blocking
    /// intrinsic (`tcp_recv_timeout` etc.) decides to pump a
    /// pending ready task instead of OS-thread-blocking; decremented
    /// when the pumped task returns.  Bounded by
    /// `MAX_COOP_PUMP_DEPTH` (16) — beyond that, cooperative pumping
    /// degrades to plain blocking to prevent stack overflow under
    /// pathological many-task pressure.  Zero by default — single-
    /// task scripts are unaffected.
    pub coop_pump_depth: u32,

    /// Task #18 — escape-cell storage for refs that flow out of a
    /// function via `Ret`.
    ///
    /// `do_return` runs before the callee's frame is popped.  When the
    /// returned `Value` is a CBGR register-slot ref (`is_cbgr_ref`) and
    /// the encoded absolute slot index falls inside the callee's frame
    /// (`abs_index >= reg_base && abs_index < registers.top`), the
    /// referenced value is materialised into a fresh `Box<UnsafeCell<Value>>`
    /// cell stored here.  The returned `Value` is then rewritten to a
    /// `ThinRef` pointing at that cell's interior.  This survives
    /// `pop_frame`'s blanket slot-generation bump (the encoded ref no
    /// longer references a register slot) AND survives the next
    /// `push_frame`'s slot reinitialisation (the cell lives on the heap,
    /// independent of the register file).
    ///
    /// `Box<UnsafeCell<Value>>` gives a stable address that `Vec` growth
    /// does not invalidate (the Box owns the cell on the heap; only the
    /// pointer-sized handle moves on push).  String literals — the
    /// canonical `&"hello"` case for task #18 — fall through this same
    /// path: the LoadStr-loaded `Value` (SmallStr NaN-box or
    /// interned-blob pointer) is copied into the cell verbatim, and the
    /// caller's `*t` deref reads the byte-identical value through the
    /// ThinRef machinery without consulting the (now-stale) register
    /// slot generation.
    ///
    /// Cells remain allocated across reset. A returned ThinRef can outlive
    /// its guest frame in a host Value. Freeing its cell would leave a
    /// dangling address in the thread's shared reference table. Reclaiming
    /// this storage requires revoking those individual handles first.
    pub escape_cells: Vec<Box<std::cell::UnsafeCell<Value>>>,

    /// Permission router for intrinsic gating (#12 / P3.2).
    ///
    /// Every `Syscall`-category intrinsic — and any other
    /// intrinsic tagged with `IntrinsicHint::RequiresPermission`
    /// — routes through here before dispatching the underlying
    /// handler. The default-constructed router is allow-all,
    /// preserving prior interpreter behaviour for unmigrated
    /// embedders; production hosts wire a policy via
    /// `set_permission_policy` to gate gated operations.
    ///
    /// Boxed so the router's per-call allocations (the backing
    /// HashMap) don't bloat the InterpreterState by-value
    /// footprint and so embedders that don't need gating pay no
    /// heap cost beyond the Box itself.
    pub permission_router: Box<crate::interpreter::permission::PermissionRouter>,
}

/// Tracks a marshalled FFI array buffer for writeback after C calls.
#[cfg(feature = "ffi")]
#[derive(Debug)]
pub struct FfiArrayBuffer {
    /// Pointer to the heap-allocated C buffer (e.g., Vec<i32> as raw pointer)
    pub buffer: *mut u8,
    /// Layout used for deallocation
    pub layout: std::alloc::Layout,
    /// Pointer to the Verum array's heap object
    pub array_obj_ptr: *mut u8,
    /// Number of elements
    pub count: usize,
    /// Element type tag (0x03=i32, 0x04=i64, etc.)
    pub element_type: u8,
    /// Whether to write back after FFI call
    pub is_mutable: bool,
}

#[cfg(feature = "ffi")]
impl Drop for FfiArrayBuffer {
    fn drop(&mut self) {
        if !self.buffer.is_null() && self.layout.size() > 0 {
            unsafe {
                std::alloc::dealloc(self.buffer, self.layout);
            }
        }
    }
}

// ============================================================================
// Exception Handling
// ============================================================================

/// The v64 Throw operand carries a raw value. The runtime panic producer
/// owns its private message carrier until GetException transfers the record.
#[derive(Debug)]
pub enum PendingException {
    /// A bytecode Throw supplied this value without a destruction declaration.
    Thrown(Value),
    /// A runtime panic is waiting for its selected handler.
    RuntimePanic(PendingPanic),
}

impl PendingException {
    /// Visit the root `Value` carried by this pending exception (T6606).
    pub(in crate::interpreter) fn visit_roots(&self, mut f: impl FnMut(Value)) {
        match self {
            Self::Thrown(v) => f(*v),
            Self::RuntimePanic(owner) => f(owner.ticket),
        }
    }
}

/// Only the runtime panic producer can publish this handle.
#[derive(Debug)]
pub struct PendingPanic {
    /// A cleanup handler can rethrow the exact error, including its diagnostic site.
    pub(super) cause: super::error::InterpreterError,
    pub(super) ticket: Value,
    pub(super) handler_depth: usize,
}

/// An exception handler entry for try-catch blocks.
#[derive(Debug, Clone)]
pub struct ExceptionHandler {
    /// Last policy token issued before entering the protected region.
    pub grad_guard_watermark: u32,
    pub(crate) hessian_watermark: Option<u32>,
    /// Program counter to jump to when an exception is caught.
    pub handler_pc: usize,
    /// Call stack depth when the try block was entered.
    /// Used to unwind the stack when an exception is thrown.
    pub stack_depth: usize,
    /// Register base at the time of TryBegin.
    pub reg_base: usize,
    /// Function ID where this handler was set up.
    pub func_id: FunctionId,
}

/// Stack of exception handlers for nested try-catch blocks.
#[derive(Debug, Clone, Default)]
pub struct ExceptionHandlerStack {
    /// Active exception handlers (innermost at the end).
    handlers: Vec<ExceptionHandler>,
}

impl ExceptionHandlerStack {
    /// Creates a new empty exception handler stack.
    pub fn new() -> Self {
        Self {
            handlers: Vec::new(),
        }
    }

    /// Pushes a new exception handler onto the stack.
    pub fn push(&mut self, handler: ExceptionHandler) {
        self.handlers.push(handler);
    }

    /// Pops the innermost exception handler.
    pub fn pop(&mut self) -> Option<ExceptionHandler> {
        self.handlers.pop()
    }

    /// Returns the innermost exception handler without removing it.
    pub fn peek(&self) -> Option<&ExceptionHandler> {
        self.handlers.last()
    }

    /// A stored destination alone is insufficient. Require every entry
    /// to belong to a live frame at or below the caller. The isolated
    /// producer cannot have installed any handlers. Older recursive
    /// invocations still block retirement at a matching destination.
    pub(super) fn excludes_target(&self, stack: &CallStack, caller_depth: usize, pc: u16) -> bool {
        let Some(caller) = caller_depth.checked_sub(1).and_then(|i| stack.at(i)) else {
            return false;
        };
        let mut previous = 0;
        self.handlers.len() <= 16 && self.handlers.iter().all(|h| {
            let depth = h.stack_depth;
            if depth == 0 || depth < previous || depth > caller_depth {
                return false;
            }
            previous = depth;
            stack.at(depth - 1).is_some_and(|frame| {
                h.func_id == frame.function
                    && h.reg_base == frame.reg_base as usize
                    && (h.func_id != caller.function || h.handler_pc != usize::from(pc))
            })
        })
    }

    /// Returns true if there are no active exception handlers.
    pub fn is_empty(&self) -> bool {
        self.handlers.is_empty()
    }

    /// Returns the number of active exception handlers.
    pub fn len(&self) -> usize {
        self.handlers.len()
    }

    /// Clears all exception handlers.
    pub fn clear(&mut self) {
        self.handlers.clear();
    }

    /// Truncates the handler stack to `len`.
    pub(crate) fn truncate(&mut self, len: usize) {
        self.handlers.truncate(len);
    }

    /// Splits off handlers at and above index `at` into a separate stack.
    pub(crate) fn split_off(&mut self, at: usize) -> Self {
        Self {
            handlers: self.handlers.split_off(at),
        }
    }

    /// Removes all handlers at or above the given stack depth.
    /// Used when unwinding the stack.
    pub fn unwind_to_depth(&mut self, depth: usize) {
        self.handlers.retain(|h| h.stack_depth < depth);
    }
}

// ============================================================================
// Context System
// ============================================================================

#[derive(Debug, Clone)]
enum ContextEntryKind {
    Lexical,
    Explicit,
    Frame { _token: Arc<u8> },
}

/// A scoped value, an explicitly managed slot, or the boundary of a fork.
#[derive(Debug, Clone)]
pub struct ContextEntry {
    pub ctx_type: u32,
    pub value: Value,
    pub stack_depth: usize,
    kind: ContextEntryKind,
    present: bool,
    methods: Option<Arc<ContextMethodTable>>,
}

#[derive(Debug)]
pub(crate) struct ContextMethodTable {
    pub receiver: crate::types::TypeRef,
    pub targets: verum_common::List<crate::module::FunctionId>,
}

impl ContextEntry {
    fn is_frame(&self) -> bool { matches!(self.kind, ContextEntryKind::Frame { .. }) }
}

/// Binding order and frame boundaries travel together across suspension.
#[derive(Debug, Clone, Default)]
pub struct ContextStack {
    entries: verum_common::List<ContextEntry>,
}

impl ContextStack {
    /// Create a stack with no bindings or fork boundaries.
    pub fn new() -> Self { Self::default() }

    /// Bind a value at the given call depth, shadowing any older binding of this type.
    pub fn provide(&mut self, ctx_type: u32, value: Value, stack_depth: usize) {
        self.provide_lexical(ctx_type, value, stack_depth, None);
    }

    pub(crate) fn provide_lexical(&mut self, ctx_type: u32, value: Value, stack_depth: usize, methods: Option<ContextMethodTable>) {
        self.entries.push(ContextEntry {
            ctx_type, value, stack_depth, kind: ContextEntryKind::Lexical, present: true,
            methods: methods.map(Arc::new),
        });
    }

    pub(crate) fn provide_explicit(&mut self, ctx_type: u32, value: Value, stack_depth: usize) {
        self.entries.push(ContextEntry {
            ctx_type, value, stack_depth, kind: ContextEntryKind::Explicit, present: true,
            methods: None,
        });
    }

    fn frame_start(&self) -> usize {
        self.entries.iter().rposition(ContextEntry::is_frame).map_or(0, |index| index + 1)
    }

    /// Look up the newest binding of this type. A cleared slot masks earlier values.
    pub fn get(&self, ctx_type: u32) -> Option<Value> {
        self.entry(ctx_type).map(|entry| entry.value)
    }

    /// Visit every present context binding value (T6606).
    pub(in crate::interpreter) fn visit_present_values(&self, mut f: impl FnMut(Value)) {
        for entry in &self.entries {
            if !entry.is_frame() && entry.present {
                f(entry.value);
            }
        }
    }

    fn entry(&self, ctx_type: u32) -> Option<&ContextEntry> {
        self.entries.iter().rev().find(|entry| !entry.is_frame() && entry.ctx_type == ctx_type)
            .filter(|entry| entry.present)
    }

    pub(crate) fn context_methods(&self, ctx_type: u32, receiver: Value) -> Option<&ContextMethodTable> {
        let entry = self.entry(ctx_type)?;
        (entry.value.to_bits() == receiver.to_bits()).then(|| entry.methods.as_deref()).flatten()
    }

    pub(crate) fn set_slot(&mut self, ctx_type: u32, value: Value, depth: usize) {
        let start = self.frame_start();
        if let Some(entry) = self.entries.as_mut_slice()[start..].iter_mut().rev()
            .find(|entry| entry.ctx_type == ctx_type)
            .filter(|entry| entry.stack_depth == depth)
        {
            entry.value = value;
            entry.present = true;
            entry.methods = None;
        } else {
            self.provide_explicit(ctx_type, value, depth);
        }
    }

    pub(crate) fn clear_slot(&mut self, ctx_type: u32) {
        let start = self.frame_start();
        let mut visited = 0;
        self.entries.retain_mut(|entry| {
            let current = visited >= start;
            visited += 1;
            if !current || entry.ctx_type != ctx_type { return true; }
            // Retain the delimiter of a cleared lexical binding for CtxEnd.
            entry.present = false;
            entry.methods = None;
            !matches!(entry.kind, ContextEntryKind::Explicit)
        });
        if start > 0 {
            // A cleared lexical node can end before this frame. Keep its
            // parent masked independently until the matching frame pop.
            self.entries.push(ContextEntry {
                ctx_type, value: Value::nil(), stack_depth: 0,
                kind: ContextEntryKind::Explicit, present: false,
                methods: None,
            });
        }
    }

    pub(crate) fn push_context_frame(&mut self) -> Option<usize> {
        if self.entries.iter().filter(|entry| entry.is_frame()).count() >= crate::module::CTX_FRAME_LIMIT {
            return None;
        }
        let token = Arc::new(0u8);
        let address = Arc::as_ptr(&token) as usize;
        self.entries.push(ContextEntry {
            ctx_type: 0, value: Value::nil(), stack_depth: 0,
            kind: ContextEntryKind::Frame { _token: token }, present: false,
            methods: None,
        });
        Some(address)
    }

    pub(crate) fn pop_context_frame(&mut self) -> bool {
        if let Some(index) = self.entries.iter().rposition(ContextEntry::is_frame) {
            self.entries.truncate(index);
            true
        } else {
            false
        }
    }

    /// Remove entries at or above the call depth being unwound.
    pub fn end_scope(&mut self, stack_depth: usize) {
        self.entries.retain(|entry| entry.stack_depth < stack_depth);
    }

    /// An explicit slot or a fork boundary cannot close a lexical provide.
    pub fn pop_one(&mut self) {
        self.end_lexical(None);
    }

    pub(crate) fn end_lexical_by_type(&mut self, slot: u32) { self.end_lexical(Some(slot)); }

    fn end_lexical(&mut self, slot: Option<u32>) {
        let start = self.frame_start();
        if let Some(index) = self.entries.as_slice()[start..].iter().rposition(|entry|
            matches!(entry.kind, ContextEntryKind::Lexical) && slot.is_none_or(|slot| slot == entry.ctx_type))
        {
            self.entries.remove(start + index);
        }
    }

    /// Return the call depth of the visible binding, or `None` if absent or masked.
    pub fn top_depth_by_type(&self, ctx_type: u32) -> Option<usize> {
        self.entries.iter().rev()
            .find(|entry| !entry.is_frame() && entry.ctx_type == ctx_type)
            .filter(|entry| entry.present)
            .map(|entry| entry.stack_depth)
    }

    /// Remove the newest entry of this type in the current context frame.
    /// Return false if no such entry exists on this side of the fork boundary.
    pub fn end_by_type(&mut self, ctx_type: u32) -> bool {
        let start = self.frame_start();
        if let Some(index) = self.entries.as_slice()[start..].iter().rposition(|entry| entry.ctx_type == ctx_type) {
            self.entries.remove(start + index);
            true
        } else {
            false
        }
    }

    /// Discard all bindings, masks and frame boundaries.
    pub fn clear(&mut self) { self.entries.clear(); }

    /// Count present entries, including shadowed bindings but excluding cleared slots and frames.
    pub fn len(&self) -> usize { self.entries.iter().filter(|entry| entry.present).count() }

    /// Return true when no entry holds a value, even if frame boundaries remain.
    pub fn is_empty(&self) -> bool { !self.entries.iter().any(|entry| entry.present) }

    /// Snapshot bindings, masks and frame boundaries in stack order for suspension.
    pub fn clone_entries(&self) -> Vec<ContextEntry> { self.entries.clone().into() }

    /// Replace the current stack with a snapshot, preserving its shadowing order.
    pub fn restore_entries(&mut self, entries: Vec<ContextEntry>) { self.entries = entries.into(); }

    // =========================================================================
    // PrecisionMode Context Helpers
    // =========================================================================
    //

    // Math context system: precision mode, GPU acceleration, random sources, training mode

    /// Provides a PrecisionMode context.
    ///
    /// The precision mode will be active until the scope ends.
    pub fn provide_precision_mode(&mut self, mode: PrecisionMode, stack_depth: usize) {
        let packed = mode.pack();
        self.provide(
            CTX_TYPE_PRECISION_MODE,
            Value::from_i64(packed as i64),
            stack_depth,
        );
    }

    /// Gets the current PrecisionMode context, or returns the default.
    ///
    /// If no PrecisionMode has been provided, returns the default mode
    /// (Double precision, NearestTiesToEven, allow denormals).
    pub fn get_precision_mode(&self) -> PrecisionMode {
        self.get(CTX_TYPE_PRECISION_MODE)
            .map(|v| {
                if v.is_int() {
                    PrecisionMode::unpack(v.as_i64() as u64)
                } else {
                    PrecisionMode::default()
                }
            })
            .unwrap_or_default()
    }

    /// Returns true if a PrecisionMode context is active.
    pub fn has_precision_mode(&self) -> bool {
        self.get(CTX_TYPE_PRECISION_MODE).is_some()
    }

    // ========================================================================
    // ComputeDevice Context Helpers
    // ========================================================================
    //

    // The ComputeDevice context controls device placement for tensor operations.
    // This enables the `provide ComputeDevice = GPUDevice(0) { ... }` pattern
    // from core/math/gpu.vr.
    //

    // Math context system: precision mode, GPU acceleration, random sources, training mode

    /// Provides a ComputeDevice context.
    ///
    /// The device will be active until the scope ends. Tensor operations
    /// within this scope will use this device for allocation and computation.
    ///
    /// # Arguments
    /// * `device_id` - The device ID (0 = CPU, 0x1000+ = GPU devices)
    /// * `stack_depth` - Current call stack depth for scope tracking
    ///
    /// # Example
    /// ```ignore
    /// // Corresponds to:
    /// // provide ComputeDevice = GPUDevice(0) { ... }
    /// context_stack.provide_compute_device(0x1000, 1); // GPU 0
    /// ```
    pub fn provide_compute_device(&mut self, device_id: u16, stack_depth: usize) {
        self.provide(
            CTX_TYPE_COMPUTE_DEVICE,
            Value::from_i64(device_id as i64),
            stack_depth,
        );
    }

    /// Gets the current ComputeDevice context, or returns CPU (0) as default.
    ///
    /// Returns the device ID where tensor operations should be performed.
    /// If no ComputeDevice has been provided, returns 0 (CPU).
    ///
    /// # Returns
    /// Device ID: 0 = CPU, 0x1000 = GPU0, 0x1001 = GPU1, etc.
    pub fn get_compute_device(&self) -> u16 {
        self.get(CTX_TYPE_COMPUTE_DEVICE)
            .map(|v| {
                if v.is_int() {
                    v.as_i64() as u16
                } else {
                    0 // Default to CPU
                }
            })
            .unwrap_or(0) // Default to CPU
    }

    /// Returns true if a ComputeDevice context is active.
    pub fn has_compute_device(&self) -> bool {
        self.get(CTX_TYPE_COMPUTE_DEVICE).is_some()
    }

    /// Returns true if the current compute device is a GPU.
    ///
    /// GPU device IDs have the high nibble set (0x1000+).
    pub fn is_gpu_device(&self) -> bool {
        let device = self.get_compute_device();
        (device & 0xF000) == 0x1000
    }

    // ========================================================================
    // RandomSource Context Helpers
    // ========================================================================
    //

    // The RandomSource context provides seeded random number generation.
    // This enables reproducible random tensor generation for ML training.
    //

    // The context stores a 64-bit seed value. Functions like rand() and randn()
    // use RandomSource.key() to get deterministic random values.
    //

    // Math context system: precision mode, GPU acceleration, random sources, training mode

    /// Provides a RandomSource context with the given seed.
    ///
    /// All random tensor operations within this scope will use this seed
    /// for reproducible random number generation.
    ///
    /// # Arguments
    /// * `seed` - 64-bit seed value for the PRNG
    /// * `stack_depth` - Current call stack depth for scope tracking
    ///
    /// # Example
    /// ```ignore
    /// // Corresponds to:
    /// // provide RandomSource = RandomKey.new(42) { ... }
    /// context_stack.provide_random_source(42, 1);
    /// ```
    pub fn provide_random_source(&mut self, seed: u64, stack_depth: usize) {
        self.provide(
            CTX_TYPE_RANDOM_SOURCE,
            Value::from_i64(seed as i64),
            stack_depth,
        );
    }

    /// Gets the current RandomSource seed, or returns a default seed.
    ///
    /// If no RandomSource has been provided, returns a fixed default seed (0)
    /// for deterministic behavior in tests and development.
    ///
    /// # Returns
    /// The 64-bit seed value for PRNG initialization.
    pub fn get_random_seed(&self) -> u64 {
        self.get(CTX_TYPE_RANDOM_SOURCE)
            .map(|v| {
                if v.is_int() {
                    v.as_i64() as u64
                } else {
                    0 // Default seed
                }
            })
            .unwrap_or(0) // Default seed for determinism
    }

    /// Returns true if a RandomSource context is active.
    pub fn has_random_source(&self) -> bool {
        self.get(CTX_TYPE_RANDOM_SOURCE).is_some()
    }

    /// Generates a random key for the current context.
    ///
    /// Uses SplitMix64 to derive a 128-bit key from the seed.
    /// This matches the RandomKey structure in core/math/random.vr.
    ///
    /// # Returns
    /// A tuple (high, low) representing the 128-bit random key.
    pub fn get_random_key(&self) -> (u64, u64) {
        let seed = self.get_random_seed();
        let z1 = splitmix64(seed);
        let z2 = splitmix64(z1);
        (z1, z2)
    }

    // ========================================================================
    // TrainingMode Context Helpers
    // ========================================================================
    //

    // The TrainingMode context controls whether operations like dropout,
    // batch normalization, and stochastic depth are in training or inference mode.
    // This enables the `provide TrainingMode = true { ... }` pattern.
    //

    // Math context system: precision mode, GPU acceleration, random sources, training mode

    /// Provides a TrainingMode context.
    ///
    /// The training mode will be active until the scope ends. Operations
    /// like dropout, batch norm, and other training-specific behaviors
    /// check this context to determine their behavior.
    ///
    /// # Arguments
    /// * `is_training` - true for training mode, false for inference
    /// * `stack_depth` - Current call stack depth for scope tracking
    ///
    /// # Example
    /// ```ignore
    /// // Corresponds to:
    /// // provide TrainingMode = true { ... }
    /// context_stack.provide_training_mode(true, 1);
    /// ```
    pub fn provide_training_mode(&mut self, is_training: bool, stack_depth: usize) {
        self.provide(
            CTX_TYPE_TRAINING_MODE,
            Value::from_bool(is_training),
            stack_depth,
        );
    }

    /// Gets the current TrainingMode context, or returns false (inference) as default.
    ///
    /// Returns true if in training mode, false if in inference mode.
    /// If no TrainingMode has been provided, defaults to false (inference).
    ///
    /// # Returns
    /// true = training mode, false = inference mode
    pub fn get_training_mode(&self) -> bool {
        self.get(CTX_TYPE_TRAINING_MODE)
            .map(|v| {
                if v.is_bool() {
                    v.as_bool()
                } else if v.is_int() {
                    v.as_i64() != 0
                } else {
                    false // Default to inference
                }
            })
            .unwrap_or(false) // Default to inference
    }

    /// Returns true if a TrainingMode context is active.
    pub fn has_training_mode(&self) -> bool {
        self.get(CTX_TYPE_TRAINING_MODE).is_some()
    }
}

fn extend_protocol_name_index(
    index: &mut std::collections::HashSet<String>,
    module: &Arc<VbcModule>,
) {
    for ty in &module.types {
        if !matches!(ty.kind, crate::types::TypeKind::Protocol) {
            continue;
        }
        if let Some(name) = module.strings.get(ty.name) {
            index.insert(name.to_string());
        }
    }
}

/// Merge declarations in table order. Later modules cannot hide earlier names.
fn extend_type_name_index(
    index: &mut HashMap<String, crate::types::TypeId>,
    module: &Arc<VbcModule>,
) {
    for ty in &module.types {
        if matches!(ty.kind, crate::types::TypeKind::Protocol) {
            continue;
        }
        let Some(name) = module.strings.get(ty.name) else {
            continue;
        };
        // First-write-wins: don't clobber an entry an earlier-loaded
        // module installed for the same simple name.
        index.entry(name.to_string()).or_insert(ty.id);
        if let Ok(origin) = crate::module::declaration_origin(
            &module.name, ty.origin_module, |id| module.get_string(id),
        ) {
            let qualified = crate::module::qualify_module_name(origin, name);
            index.entry(qualified).or_insert(ty.id);
        }
    }
}

/// SplitMix64 hash function for PRNG seeding.
///
/// High-quality mixing function used to initialize other PRNGs.
/// Matches the implementation in core/math/random.vr.
#[inline]
fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

// ============================================================================
// Async Task System
// ============================================================================

/// Status of an async task.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskStatus {
    /// Task is pending execution.
    Pending,
    /// Task is currently running.
    Running,
    /// Task is suspended (awaiting something).
    Suspended,
    /// Task completed successfully.
    Completed,
    /// Task failed with an error.
    Failed,
}

/// The spawning frame proves the parameter handoff and closes the target's type arguments.
#[derive(Debug, Clone, Default)]
pub(crate) struct SpawnCall {
    pub parameters_checked: bool,
    pub witnesses: Box<[crate::types::TypeRef]>,
}

/// An async task.
#[derive(Debug, Clone)]
pub struct Task {
    /// Unique task ID.
    pub id: TaskId,
    /// Function to execute.
    pub func_id: FunctionId,
    /// Task status.
    pub status: TaskStatus,
    /// Saved registers (for suspended tasks).
    pub saved_registers: Vec<Value>,
    /// Saved program counter.
    pub saved_pc: u32,
    /// Task result (if completed).
    pub result: Option<Value>,
    /// Original execution failure for observers that arrive after a scheduler turn.
    pub(super) error: Option<Box<InterpreterError>>,
    /// The source value of an uncaught Throw, available to the nursery's recover block.
    pub(super) thrown_value: Option<Value>,
    /// Lexical scope that owns this submission, retained across scheduler turns.
    pub(super) nursery: Option<u64>,
    pub(super) nursery_deadline_state: NurseryDeadlineState,
    pub(crate) call: SpawnCall,
    /// Deferred argument values (for cooperative scheduling).
    /// Stored at spawn time, consumed when the task is actually executed.
    pub arg_values: Vec<Value>,
    /// Closure value (for tasks spawned from closures).
    /// If Some, the task executes a closure instead of a named function.
    pub closure_val: Option<Value>,
    /// Snapshot of parent's context stack at spawn time.
    /// Restored into the child's context stack before execution.
    pub saved_contexts: Vec<ContextEntry>,
}

impl Task {
    /// Poll the recorded outcome without consuming it.
    pub fn outcome(&self) -> InterpreterResult<Option<Value>> {
        match &self.error {
            Some(error) => Err((**error).clone()),
            None if self.status == TaskStatus::Failed => {
                Err(InterpreterError::TaskFailed { task_id: self.id })
            }
            None => Ok(self.result),
        }
    }
}

/// Unique task identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TaskId(pub u64);

/// Queue of async tasks with work-stealing-ready semantics.
///
/// Ready tasks live in a `VecDeque` with explicit ownership of both
/// ends so the scheduler can operate in two distinct modes:
///
///  * **Local execution (LIFO, back).** The current worker
///  [`next_ready`][Self::next_ready] pops the most recently
///  spawned task. This matches the recursive-nested-task access
///  pattern — a newly spawned continuation is the hottest cache
///  line and the most likely to hold references to registers that
///  were live at the spawn point.
///
///  * **Stealing (FIFO, front).** A foreign worker
///  [`steal_ready`][Self::steal_ready] pops the oldest ready task.
///  Taking from the far end minimises contention with the owning
///  worker's LIFO accesses and tends to transfer larger
///  subcomputations (older tasks tend to be the root of wider
///  task trees), amortising the steal cost.
///
/// The current VBC interpreter is single-threaded, so only the LIFO
/// path is exercised in production. The FIFO stealing API is a
/// forward-compatibility surface: when a multi-threaded scheduler
/// lands (one `TaskQueue` per worker + cross-worker stealing), the
/// existing interpreter code keeps working and new worker threads
/// plug into `steal_ready` without touching the local path.
#[derive(Debug, Clone, Default)]
pub struct TaskQueue {
    pub(super) diagnostics: Option<super::task_diagnostics::TaskCapture>,
    /// All tasks by ID.
    tasks: HashMap<TaskId, Task>,
    /// Tasks parked at Await/Join, released when the observed task finishes.
    waiters: verum_common::Map<TaskId, verum_common::List<TaskId>>,
    /// Next task ID to assign.
    next_id: u64,
    /// Ready tasks (pending) — back = own end, front = steal end.
    ready: std::collections::VecDeque<TaskId>,
}

impl TaskQueue {
    /// Creates a new empty task queue.
    pub fn new() -> Self {
        Self {
            tasks: HashMap::new(),
            diagnostics: None,
            waiters: Default::default(),
            next_id: 0,
            ready: std::collections::VecDeque::new(),
        }
    }

    /// Spawns a new task, returning its ID.
    pub fn spawn(&mut self, func_id: FunctionId) -> TaskId {
        let id = TaskId(self.next_id);
        self.next_id += 1;

        let task = Task {
            id,
            func_id,
            status: TaskStatus::Pending,
            saved_registers: Vec::new(),
            saved_pc: 0,
            result: None,
            error: None,
            thrown_value: None,
            nursery: None,
            nursery_deadline_state: NurseryDeadlineState::Running,
            call: SpawnCall::default(),
            arg_values: Vec::new(),
            closure_val: None,
            saved_contexts: Vec::new(),
        };

        self.tasks.insert(id, task);
        self.ready.push_back(id);
        self.observe_spawn(id, Some(func_id));
        id
    }

    /// Spawns a deferred task with arguments, returning its ID.
    /// The task is NOT executed — it will be run when awaited or by the scheduler.
    /// Inherits parent's context stack snapshot for context propagation.
    pub fn spawn_deferred(&mut self, func_id: FunctionId, args: Vec<Value>) -> TaskId {
        self.spawn_deferred_with_contexts(func_id, args, Vec::new())
    }

    /// Spawns a deferred task with arguments and inherited contexts.
    pub fn spawn_deferred_with_contexts(
        &mut self,
        func_id: FunctionId,
        args: Vec<Value>,
        contexts: Vec<ContextEntry>,
    ) -> TaskId {
        self.spawn_function(func_id, args, contexts, SpawnCall::default())
    }

    pub(crate) fn spawn_function(
        &mut self, func_id: FunctionId, args: Vec<Value>, contexts: Vec<ContextEntry>, call: SpawnCall,
    ) -> TaskId {
        let id = TaskId(self.next_id);
        self.next_id += 1;

        let task = Task {
            id,
            func_id,
            status: TaskStatus::Pending,
            saved_registers: Vec::new(),
            saved_pc: 0,
            result: None,
            error: None,
            thrown_value: None,
            nursery: None,
            nursery_deadline_state: NurseryDeadlineState::Running,
            call,
            arg_values: args,
            closure_val: None,
            saved_contexts: contexts,
        };

        self.tasks.insert(id, task);
        self.ready.push_back(id);
        self.observe_spawn(id, Some(func_id));
        id
    }

    /// Spawns a deferred closure task, returning its ID.
    /// The closure is NOT executed — it will be run when awaited or by the scheduler.
    pub fn spawn_closure_deferred(&mut self, closure_val: Value) -> TaskId {
        self.spawn_closure_deferred_with_contexts(closure_val, Vec::new())
    }

    /// Spawns a deferred closure task with inherited contexts.
    pub fn spawn_closure_deferred_with_contexts(
        &mut self,
        closure_val: Value,
        contexts: Vec<ContextEntry>,
    ) -> TaskId {
        let id = TaskId(self.next_id);
        self.next_id += 1;

        let task = Task {
            id,
            func_id: FunctionId(0),
            status: TaskStatus::Pending,
            saved_registers: Vec::new(),
            saved_pc: 0,
            result: None,
            error: None,
            thrown_value: None,
            nursery: None,
            nursery_deadline_state: NurseryDeadlineState::Running,
            call: SpawnCall::default(),
            arg_values: Vec::new(),
            closure_val: Some(closure_val),
            saved_contexts: contexts,
        };

        self.tasks.insert(id, task);
        self.ready.push_back(id);
        self.observe_spawn(id, None);
        id
    }

    /// Gets a task by ID.
    pub fn get(&self, id: TaskId) -> Option<&Task> {
        self.tasks.get(&id)
    }

    /// Iterate all tracked tasks for exact VM root enumeration (T6606).
    pub(in crate::interpreter) fn iter_tasks(&self) -> impl Iterator<Item = &Task> {
        self.tasks.values()
    }

    /// Gets a mutable task by ID.
    pub fn get_mut(&mut self, id: TaskId) -> Option<&mut Task> {
        self.tasks.get_mut(&id)
    }

    /// A fire-and-forget pool callback has no guest-visible task handle.
    pub(super) fn retire_pool_job(&mut self, id: TaskId) {
        self.tasks.remove(&id);
        self.wake_observers(id);
    }

    /// Marks a task as completed with a result.
    pub fn complete(&mut self, id: TaskId, result: Value) {
        if let Some(task) = self.tasks.get_mut(&id) {
            task.status = TaskStatus::Completed;
            task.result = Some(result);
            task.error = None;
        }
        self.wake_observers(id);
    }

    /// Marks a task as failed.
    pub fn fail(&mut self, id: TaskId) {
        self.fail_with(id, InterpreterError::TaskFailed { task_id: id });
    }

    pub(crate) fn fail_with(&mut self, id: TaskId, error: InterpreterError) {
        if let Some(task) = self.tasks.get_mut(&id) {
            task.status = TaskStatus::Failed;
            task.result = None;
            task.error = Some(Box::new(error));
        }
        self.wake_observers(id);
    }

    pub(super) fn requeue(&mut self, id: TaskId, waiting_for: Option<TaskId>) {
        let task = self.tasks.get_mut(&id).expect("suspended task was running");
        debug_assert_eq!(task.status, TaskStatus::Running);
        task.status = TaskStatus::Suspended;
        if let Some(target) = waiting_for {
            self.waiters.entry(target).or_default().push(id);
        } else {
            self.ready.push_back(id);
        }
    }

    fn wake_observers(&mut self, id: TaskId) {
        if let Some(waiting) = self.waiters.remove(&id) { self.ready.extend(waiting); }
    }

    /// Returns the next ready task for the owning worker (LIFO).
    ///
    /// Pops from the back of the deque — the most recently spawned
    /// task. Cache-hot, recursive-spawn-friendly, matches the
    /// synchronous call pattern that most async programs resemble.
    /// Skips tasks whose status has drifted away from `Pending` since
    /// they were enqueued (e.g. cancellation between spawn and pop).
    pub fn next_ready(&mut self) -> Option<TaskId> {
        while let Some(id) = self.ready.pop_back() {
            if let Some(task) = self.tasks.get(&id)
                && matches!(task.status, TaskStatus::Pending | TaskStatus::Suspended)
            {
                return Some(id);
            }
        }
        None
    }

    /// Steals the oldest ready task (FIFO) on behalf of a foreign worker.
    ///
    /// Pops from the front of the deque. Targeted by the work-stealing
    /// scheduler when a remote worker's local deque runs dry and it
    /// needs to acquire work from a victim queue without colliding with
    /// the victim's own LIFO accesses. Skips non-Pending tasks for the
    /// same reason as [`next_ready`].
    ///
    /// Currently unused in production — the VBC interpreter executes
    /// on a single OS thread — but the contract is stable so a future
    /// multi-threaded scheduler can plug in without reshaping the
    /// TaskQueue surface.
    pub fn steal_ready(&mut self) -> Option<TaskId> {
        while let Some(id) = self.ready.pop_front() {
            if let Some(task) = self.tasks.get(&id)
                && matches!(task.status, TaskStatus::Pending | TaskStatus::Suspended)
            {
                return Some(id);
            }
        }
        None
    }

    /// Number of ready (enqueued, possibly not yet started) tasks.
    ///
    /// Used by the scheduler and by steal-victim selection heuristics
    /// to pick queues that are most likely to yield a steal.
    #[inline]
    pub fn ready_len(&self) -> usize {
        self.ready.len()
    }

    /// Takes the execution info from a pending task, marking it as Running.
    /// Returns the target, arguments, closure and inherited contexts recorded at spawn time.
    #[allow(clippy::type_complexity)]
    pub fn take_task_exec_info(
        &mut self,
        id: TaskId,
    ) -> Option<(FunctionId, Vec<Value>, Option<Value>, Vec<ContextEntry>)> {
        if let Some(task) = self.tasks.get_mut(&id)
            && task.status == TaskStatus::Pending
        {
            task.status = TaskStatus::Running;
            let func_id = task.func_id;
            let args = std::mem::take(&mut task.arg_values);
            let closure = task.closure_val.take();
            let contexts = std::mem::take(&mut task.saved_contexts);
            return Some((func_id, args, closure, contexts));
        }
        None
    }

    /// Returns true if any tasks are still pending.
    pub fn has_pending(&self) -> bool {
        self.tasks.values().any(|t| matches!(t.status, TaskStatus::Pending | TaskStatus::Suspended))
    }

    /// Clears all tasks.
    pub fn clear(&mut self) {
        self.tasks.clear();
        self.diagnostics = None;
        self.ready.clear();
        self.waiters.clear();
        self.next_id = 0;
    }

    /// Returns the number of tasks.
    pub fn len(&self) -> usize {
        self.tasks.len()
    }

    /// Returns true if there are no tasks.
    pub fn is_empty(&self) -> bool {
        self.tasks.is_empty()
    }
}

// ============================================================================
// Generator System
// ============================================================================
//

// Generator System: fn* (sync) and async fn* (async) generator functions.
// Generators suspend execution via `yield` and resume later, implementing
// the Iterator protocol (sync) or AsyncIterator protocol (async).
// fn* returns Iterator<Item = T>, async fn* returns AsyncIterator<Item = T>.
// yield is only valid inside fn* or async fn* bodies.
//

// Performance targets:
// - Resume overhead: ~5-10ns per yield
// - State machine size: 24 bytes + captured locals
// - No heap allocation for simple generators

/// Status of a generator.
///
/// Generators transition through these states:
/// Created → (resume) → Yielded ↔ (resume/yield) → Completed
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GeneratorStatus {
    /// Generator created but not yet started.
    Created,
    /// Generator is currently executing (between resume and yield/return).
    Running,
    /// Generator suspended after yielding a value.
    Yielded,
    /// Generator completed (returned or exhausted).
    Completed,
}

/// A generator instance.
///
/// Generators are created from `fn*` functions and produce values lazily
/// via the Iterator protocol.
///
/// Size: 24 bytes + saved_registers + saved_contexts
#[derive(Debug, Clone)]
pub struct Generator {
    /// Unique generator ID.
    pub id: GeneratorId,
    /// Function that created this generator.
    pub func_id: FunctionId,
    /// Current status.
    pub status: GeneratorStatus,
    /// Saved program counter (resume point after yield).
    pub saved_pc: u32,
    /// Saved register base.
    pub saved_reg_base: u32,
    /// Saved register values (locals that must survive across yields).
    pub saved_registers: Vec<Value>,
    /// Number of registers in this generator's frame.
    pub reg_count: u16,
    /// Last yielded value (if status == Yielded).
    pub yielded_value: Option<Value>,
    /// Final return value (if status == Completed).
    pub return_value: Option<Value>,
    /// Saved context entries (for context propagation across yields).
    pub saved_contexts: Vec<ContextEntry>,
}

impl Generator {
    /// Creates a new generator for a function.
    pub fn new(id: GeneratorId, func_id: FunctionId, reg_count: u16) -> Self {
        Self {
            id,
            func_id,
            status: GeneratorStatus::Created,
            saved_pc: 0,
            saved_reg_base: 0,
            saved_registers: Vec::with_capacity(reg_count as usize),
            reg_count,
            yielded_value: None,
            return_value: None,
            saved_contexts: Vec::new(),
        }
    }

    /// Returns true if the generator can be resumed.
    #[inline]
    pub fn can_resume(&self) -> bool {
        matches!(
            self.status,
            GeneratorStatus::Created | GeneratorStatus::Yielded
        )
    }

    /// Returns true if the generator is exhausted.
    #[inline]
    pub fn is_completed(&self) -> bool {
        self.status == GeneratorStatus::Completed
    }

    /// Takes the yielded value, returning None if not yielded.
    pub fn take_yielded(&mut self) -> Option<Value> {
        if self.status == GeneratorStatus::Yielded {
            self.yielded_value.take()
        } else {
            None
        }
    }
}

/// Unique generator identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GeneratorId(pub u64);

/// Registry of active generators.
///
/// Manages generator lifecycle and provides O(1) lookup by ID.
#[derive(Debug, Clone, Default)]
pub struct GeneratorRegistry {
    /// All generators by ID.
    generators: HashMap<GeneratorId, Generator>,
    /// Next generator ID to assign.
    next_id: u64,
}

impl GeneratorRegistry {
    /// Creates a new empty generator registry.
    pub fn new() -> Self {
        Self {
            generators: HashMap::new(),
            next_id: 0,
        }
    }

    /// Creates a new generator, returning its ID.
    ///
    /// The generator starts in Created status and must be resumed to begin execution.
    pub fn create(&mut self, func_id: FunctionId, reg_count: u16) -> GeneratorId {
        self.create_with_args(func_id, reg_count, Vec::new())
    }

    /// Creates a new generator with initial argument values, returning its ID.
    ///
    /// The generator starts in Created status and must be resumed to begin execution.
    /// The initial arguments are stored in saved_registers and will be restored to the
    /// generator's frame when first resumed via GenNext.
    pub fn create_with_args(
        &mut self,
        func_id: FunctionId,
        reg_count: u16,
        initial_args: Vec<Value>,
    ) -> GeneratorId {
        let id = GeneratorId(self.next_id);
        self.next_id += 1;

        let mut generator = Generator::new(id, func_id, reg_count);
        generator.saved_registers = initial_args;
        self.generators.insert(id, generator);
        id
    }

    /// Gets a generator by ID.
    pub fn get(&self, id: GeneratorId) -> Option<&Generator> {
        self.generators.get(&id)
    }

    /// Gets a mutable generator by ID.
    pub fn get_mut(&mut self, id: GeneratorId) -> Option<&mut Generator> {
        self.generators.get_mut(&id)
    }

    /// Marks a generator as yielded with a value.
    pub fn yield_value(&mut self, id: GeneratorId, value: Value) {
        if let Some(g) = self.generators.get_mut(&id) {
            g.status = GeneratorStatus::Yielded;
            g.yielded_value = Some(value);
        }
    }

    /// Marks a generator as completed with an optional return value.
    pub fn complete(&mut self, id: GeneratorId, value: Option<Value>) {
        if let Some(g) = self.generators.get_mut(&id) {
            g.status = GeneratorStatus::Completed;
            g.return_value = value;
        }
    }

    /// Removes a completed generator, freeing its resources.
    pub fn remove(&mut self, id: GeneratorId) -> Option<Generator> {
        self.generators.remove(&id)
    }

    /// Clears all generators.
    pub fn clear(&mut self) {
        self.generators.clear();
        self.next_id = 0;
    }

    /// Returns the number of active generators.
    pub fn len(&self) -> usize {
        self.generators.len()
    }

    /// Returns true if there are no active generators.
    pub fn is_empty(&self) -> bool {
        self.generators.is_empty()
    }

    /// Iterate all active generators for exact VM root enumeration (T6606).
    pub(in crate::interpreter) fn iter_generators(&self) -> impl Iterator<Item = &Generator> {
        self.generators.values()
    }

    /// Returns statistics about generators.
    pub fn stats(&self) -> GeneratorStats {
        let mut stats = GeneratorStats::default();
        for g in self.generators.values() {
            match g.status {
                GeneratorStatus::Created => stats.created += 1,
                GeneratorStatus::Running => stats.running += 1,
                GeneratorStatus::Yielded => stats.yielded += 1,
                GeneratorStatus::Completed => stats.completed += 1,
            }
        }
        stats.total = self.generators.len() as u64;
        stats
    }
}

/// Generator execution statistics.
#[derive(Debug, Clone, Default)]
pub struct GeneratorStats {
    /// Total generators created.
    pub total: u64,
    /// Generators in Created status.
    pub created: u64,
    /// Generators currently running.
    pub running: u64,
    /// Generators suspended (yielded).
    pub yielded: u64,
    /// Generators completed.
    pub completed: u64,
}

// ============================================================================
// Structured Concurrency - Nursery System
// ============================================================================
//

// Structured concurrency: nursery-based task groups with automatic join/cancel on scope exit
//

// Nurseries provide structured concurrency by tracking spawned tasks and
// ensuring all tasks complete before the nursery scope exits. This is
// the VBC interpreter's synchronous simulation of async structured concurrency.
//

// The actual async implementation is in verum_runtime/src/nursery.rs (tokio-based).

/// Status of a nursery.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NurseryStatus {
    /// Nursery is active and accepting spawns.
    Active,
    /// Nursery is awaiting task completion.
    Awaiting,
    /// Nursery is cancelled.
    Cancelled,
    /// Nursery completed (all tasks done).
    Completed,
}

/// A yielded child rechecks time before executing its next instruction.
/// A caught interruption is delivered only once to the same task.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum NurseryDeadlineState {
    Running,
    Yielded,
    Delivered,
}

/// Error handling behavior for nursery.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NurseryErrorBehavior {
    /// Cancel all tasks on first error.
    CancelAll,
    /// Wait for all tasks even if some fail.
    WaitAll,
    /// Fail immediately on first error.
    FailFast,
}

impl From<u64> for NurseryErrorBehavior {
    fn from(value: u64) -> Self {
        match value {
            0 => NurseryErrorBehavior::CancelAll,
            1 => NurseryErrorBehavior::WaitAll,
            2 => NurseryErrorBehavior::FailFast,
            _ => NurseryErrorBehavior::CancelAll,
        }
    }
}

/// A task spawned within a nursery.
#[derive(Debug, Clone)]
pub struct NurseryTask {
    /// Task ID within this nursery.
    pub task_id: u64,
    /// Function to execute.
    pub func_id: FunctionId,
    /// Task status.
    pub status: TaskStatus,
    /// Task result (if completed).
    pub result: Option<Value>,
    /// Error value (if failed).
    pub error: Option<Value>,
    /// Deferred closure value (for cooperative scheduling).
    pub closure_val: Option<Value>,
    /// A task already submitted to the scheduler keeps its original arguments and witnesses.
    pub(crate) scheduled: Option<TaskId>,
}

/// A nursery instance.
///
/// Tracks spawned tasks for structured concurrency.
#[derive(Debug, Clone)]
pub struct Nursery {
    /// Unique nursery ID.
    pub id: u64,
    /// Current status.
    pub status: NurseryStatus,
    /// Tasks spawned in this nursery.
    pub tasks: Vec<NurseryTask>,
    /// First child whose scheduler outcome has not yet been collected.
    pub(super) next_to_join: usize,
    /// Next task ID to assign.
    pub next_task_id: u64,
    /// Configured timeout in milliseconds.
    pub timeout_ms: u64,
    /// Effective monotonic deadline and the nursery that established it.
    pub(super) deadline: Option<(std::time::Instant, u64)>,
    /// Pending and completed direct children when the deadline was first observed.
    pub(super) timeout_counts: Option<(usize, usize)>,
    /// Maximum concurrent tasks (0 = unlimited).
    pub max_tasks: u64,
    /// Error handling behavior.
    pub error_behavior: NurseryErrorBehavior,
    /// Accumulated error (if any task failed).
    pub accumulated_error: Option<Value>,
}

impl Nursery {
    /// Creates a new nursery.
    pub fn new(id: u64) -> Self {
        Self {
            id,
            status: NurseryStatus::Active,
            tasks: Vec::new(),
            next_to_join: 0,
            next_task_id: 0,
            timeout_ms: 0,
            deadline: None,
            timeout_counts: None,
            max_tasks: 0,
            error_behavior: NurseryErrorBehavior::CancelAll,
            accumulated_error: None,
        }
    }

    /// Spawns a task in this nursery.
    pub fn spawn(&mut self, func_id: FunctionId) -> u64 {
        let task_id = self.next_task_id;
        self.next_task_id += 1;

        self.tasks.push(NurseryTask {
            task_id,
            func_id,
            status: TaskStatus::Pending,
            result: None,
            error: None,
            closure_val: None,
            scheduled: None,
        });

        task_id
    }

    /// Spawns a deferred closure task in this nursery.
    pub fn spawn_closure(&mut self, closure_val: Value) -> u64 {
        let task_id = self.next_task_id;
        self.next_task_id += 1;

        self.tasks.push(NurseryTask {
            task_id,
            func_id: FunctionId(0),
            status: TaskStatus::Pending,
            result: None,
            error: None,
            closure_val: Some(closure_val),
            scheduled: None,
        });

        task_id
    }

    pub(crate) fn attach_task(&mut self, task: TaskId, function: FunctionId) -> u64 {
        let index = self.spawn(function);
        self.tasks[index as usize].scheduled = Some(task);
        index
    }

    /// Returns true if all tasks are completed.
    pub fn all_completed(&self) -> bool {
        self.tasks
            .iter()
            .all(|t| matches!(t.status, TaskStatus::Completed | TaskStatus::Failed))
    }

    /// Returns true if any task failed.
    pub fn has_error(&self) -> bool {
        self.tasks.iter().any(|t| t.status == TaskStatus::Failed)
    }
}

/// Registry of active nurseries.
///
/// Manages nursery lifecycle and provides O(1) lookup by ID.
#[derive(Debug, Clone, Default)]
pub struct NurseryRegistry {
    /// All nurseries by ID.
    nurseries: HashMap<u64, Nursery>,
    /// Next nursery ID to assign.
    next_id: u64,
    /// Stack of entered nursery scopes (for structured concurrency).
    scope_stack: Vec<u64>,
}

impl NurseryRegistry {
    /// Creates a new empty nursery registry.
    pub fn new() -> Self {
        Self {
            nurseries: HashMap::new(),
            next_id: 0,
            scope_stack: Vec::new(),
        }
    }

    /// Creates a new nursery, returning its ID.
    pub fn create(&mut self) -> u64 {
        let id = self.next_id;
        self.next_id += 1;

        let nursery = Nursery::new(id);
        self.nurseries.insert(id, nursery);
        id
    }

    /// Iterate all tracked nurseries for exact VM root enumeration (T6606).
    pub(in crate::interpreter) fn iter_nurseries(&self) -> impl Iterator<Item = &Nursery> {
        self.nurseries.values()
    }

    /// Spawns a task in a nursery.
    pub fn spawn_task(&mut self, nursery_id: u64, func_id: FunctionId) -> u64 {
        if let Some(nursery) = self.nurseries.get_mut(&nursery_id) {
            nursery.spawn(func_id)
        } else {
            0 // Invalid nursery - return 0
        }
    }

    /// Awaits all tasks in a nursery (synchronous simulation).
    ///
    /// In the interpreter, this executes all tasks sequentially.
    /// Returns true if all tasks completed successfully.
    pub fn await_all(&mut self, nursery_id: u64) -> bool {
        if let Some(nursery) = self.nurseries.get_mut(&nursery_id) {
            nursery.status = NurseryStatus::Awaiting;

            // In interpreter mode, we mark all pending tasks as completed
            // (actual execution would happen via the dispatch loop)
            for task in &mut nursery.tasks {
                if task.status == TaskStatus::Pending {
                    task.status = TaskStatus::Completed;
                    task.result = Some(Value::unit());
                }
            }

            nursery.status = NurseryStatus::Completed;
            !nursery.has_error()
        } else {
            false
        }
    }

    /// Cancels all tasks in a nursery.
    pub fn cancel(&mut self, nursery_id: u64) {
        if let Some(nursery) = self.nurseries.get_mut(&nursery_id) {
            nursery.status = NurseryStatus::Cancelled;
            // In interpreter mode, mark all pending tasks as cancelled
            for task in &mut nursery.tasks {
                if task.status == TaskStatus::Pending || task.status == TaskStatus::Running {
                    task.status = TaskStatus::Failed;
                }
            }
        }
    }

    /// Configures a nursery option.
    ///
    /// config_type:
    /// - 0: timeout (ms)
    /// - 1: max_tasks
    /// - 2: error_behavior (0=CancelAll, 1=WaitAll, 2=FailFast)
    /// - 3: enter scope (push nursery onto scope stack)
    /// - 4: exit scope (pop nursery from scope stack)
    pub fn configure(&mut self, nursery_id: u64, config_type: u8, _value: u64) {
        match config_type {
            0..=2 => {
                // Original config types - need to pass value
                if let Some(nursery) = self.nurseries.get_mut(&nursery_id) {
                    match config_type {
                        0 => nursery.timeout_ms = _value,
                        1 => nursery.max_tasks = _value,
                        2 => nursery.error_behavior = NurseryErrorBehavior::from(_value),
                        _ => {}
                    }
                }
            }
            3 => {
                // Enter scope - push nursery ID onto scope stack
                self.enter_scope(nursery_id);
            }
            4 => {
                // Exit scope - pop nursery ID from scope stack
                self.exit_scope(nursery_id);
            }
            _ => {} // Ignore unknown config types
        }
    }

    /// Enters a nursery scope (pushes onto scope stack).
    ///
    /// This is used for structured concurrency to track the current
    /// active nursery scope for context propagation.
    pub fn enter_scope(&mut self, nursery_id: u64) {
        // Mark nursery as active
        if let Some(nursery) = self.nurseries.get_mut(&nursery_id) {
            nursery.status = NurseryStatus::Active;
        }
        // Push onto scope stack
        self.scope_stack.push(nursery_id);
    }

    /// Exits a nursery scope (pops from scope stack).
    ///
    /// Validates that the exiting nursery matches the top of the stack.
    pub fn exit_scope(&mut self, nursery_id: u64) {
        // Pop from scope stack - validate it matches
        if let Some(top_id) = self.scope_stack.pop()
            && top_id != nursery_id
        {
            // Mismatched exit - push back and log error (or could panic)
            self.scope_stack.push(top_id);
        }
    }

    /// Gets the current nursery scope (top of stack).
    pub fn current_scope(&self) -> Option<u64> {
        self.scope_stack.last().copied()
    }

    /// Gets the accumulated error from a nursery.
    pub fn get_error(&self, nursery_id: u64) -> Option<Value> {
        self.nurseries
            .get(&nursery_id)
            .and_then(|n| n.accumulated_error)
    }

    /// Gets a nursery by ID.
    pub fn get(&self, id: u64) -> Option<&Nursery> {
        self.nurseries.get(&id)
    }

    /// Gets a mutable nursery by ID.
    pub fn get_mut(&mut self, id: u64) -> Option<&mut Nursery> {
        self.nurseries.get_mut(&id)
    }

    /// Clears all nurseries.
    pub fn clear(&mut self) {
        self.nurseries.clear();
        self.next_id = 0;
    }
}

/// Interpreter configuration.
#[derive(Debug, Clone)]
pub struct InterpreterConfig {
    /// The program's argv, including argv[0]. An embedded VM starts without arguments.
    pub program_arguments: std::sync::Arc<[verum_common::Text]>,
    /// Explicit compilation/execution target. Missing facts refuse queries;
    /// the interpreter never substitutes its build host for an unknown target.
    pub target_capabilities: Option<Arc<crate::target::TargetCapabilities>>,
    /// Maximum call stack depth.
    pub max_stack_depth: usize,

    /// Initial heap growth threshold in bytes. Allocations can raise this watermark.
    pub max_heap_size: usize,

    /// Per-operation work and copied-payload budget, independent of heap growth.
    pub typed_copy_limits: crate::copy_plan::CopyLimits,

    /// Enable execution tracing.
    pub trace_enabled: bool,

    /// Execution timeout (milliseconds, 0 = no timeout).
    pub timeout_ms: u64,

    /// Enable instruction counting.
    pub count_instructions: bool,

    /// Enable CBGR validation (runtime safety checks).
    pub cbgr_enabled: bool,

    /// Maximum instructions before aborting (0 = no limit).
    pub max_instructions: u64,

    /// External cancellation flag for cooperative abort.
    /// When set to `true`, the dispatch loop returns InstructionLimitExceeded.
    /// Checked every 1024 instructions (~10μs at 100M ops/sec).
    pub cancel_flag: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,

    // ========================================================================
    // Runtime language-feature config (from [runtime] in verum.toml)
    // ========================================================================
    /// Async scheduling mode: "work_stealing" (default), "single_threaded",
    /// "multi_threaded". Controls the task queue dispatch strategy.
    pub async_scheduler: String,

    /// Number of async worker threads (0 = auto = logical CPU count).
    pub async_worker_threads: u32,

    /// Whether futures/cooperative polling is enabled.
    pub futures_enabled: bool,

    /// Whether nursery / structured concurrency is enabled.
    pub nurseries_enabled: bool,

    /// Stack size for spawned tasks (0 = OS default).
    pub task_stack_size: u64,

    /// Heap growth policy: "adaptive" (default), "aggressive", "conservative".
    pub heap_policy: String,

    /// Opt-in baseline JIT execution policy (T6607). Defaults to
    /// [`crate::jit::JitPolicy::Disabled`] unless `VERUM_BASELINE_JIT=1`.
    pub jit_policy: crate::jit::JitPolicy,
}

impl Default for InterpreterConfig {
    fn default() -> Self {
        Self {
            program_arguments: std::sync::Arc::from([]),
            target_capabilities: None,
            // Production-sized call stack. Each frame is ~64 bytes (regs +
            // bookkeeping), so 16384 frames ≈ 1 MB on the interpreter's
            // heap-allocated CallStack — well below the OS thread stack
            // (8 MB on macOS) and small enough that infinite-recursion
            // attacks are still caught quickly. Bumped from 1024 because
            // legitimate VBC programs that build CBGR reference chains
            // through stdlib helpers (each ref op going through 5–8
            // helper calls) routinely exceeded the old limit on tests
            // like `cbgr_comprehensive` and `tier_fallback` that
            // exercise dozens of nested ref/deref/check operations in a
            // single execution.
            max_stack_depth: 16 * 1024,
            max_heap_size: 64 * 1024 * 1024, // 64 MB
            typed_copy_limits: crate::copy_plan::DEFAULT_COPY_LIMITS,
            trace_enabled: false,
            timeout_ms: 30_000, // 30 second timeout to prevent infinite loops
            count_instructions: false,
            cbgr_enabled: true,
            max_instructions: 100_000_000,
            cancel_flag: None,
            async_scheduler: "work_stealing".to_string(),
            async_worker_threads: 0,
            futures_enabled: true,
            nurseries_enabled: true,
            task_stack_size: 0,
            heap_policy: "adaptive".to_string(),
            jit_policy: if super::env_flags::get(super::env_flags::Flag::BaselineJit) == Some("1") {
                crate::jit::JitPolicy::AllowNative
            } else {
                crate::jit::JitPolicy::Disabled
            },
        }
    }
}

/// Execution statistics.
#[derive(Debug, Clone, Default)]
pub struct ExecutionStats {
    /// Total instructions executed.
    pub instructions: u64,

    /// Function calls.
    pub calls: u64,

    /// Returns.
    pub returns: u64,

    /// Jumps taken.
    pub jumps: u64,

    /// Heap allocations.
    pub allocations: u64,

    /// Maximum stack depth reached.
    pub max_stack_depth: usize,

    /// Execution time (nanoseconds).
    pub execution_time_ns: u64,

    /// CBGR tier statistics.
    pub cbgr_stats: CbgrStats,
}

/// CBGR (Capability-Based Generational References) statistics.
///
/// GetStats observes executed reference instructions on this interpreter
/// since its last reset. Each counter advances modulo 2^64 independently
/// of optional profiling. A reborrow can reuse a reference and still count.
#[derive(Debug, Clone)]
pub struct CbgrStats {
    /// Tier 0 instructions (Ref, RefMut, RefLocal and RefObj).
    pub tier0_refs: u64,

    /// Tier 1 instructions (immutable and mutable RefChecked).
    pub tier1_refs: u64,

    /// Tier 2 instructions (immutable and mutable RefUnsafe).
    pub tier2_refs: u64,

    /// Total CBGR validation checks performed.
    pub cbgr_checks: u64,

    /// CBGR violations detected (before error).
    pub cbgr_violations: u64,

    /// Tier 0 dereferences (with validation).
    pub tier0_derefs: u64,

    /// Tier 1 dereferences (direct access).
    pub tier1_derefs: u64,

    /// Tier 2 dereferences (unchecked access).
    pub tier2_derefs: u64,

    // ========== Adaptive Validation Fields ==========




}

impl Default for CbgrStats {
    fn default() -> Self {
        Self {
            tier0_refs: 0,
            tier1_refs: 0,
            tier2_refs: 0,
            cbgr_checks: 0,
            cbgr_violations: 0,
            tier0_derefs: 0,
            tier1_derefs: 0,
            tier2_derefs: 0, // Disabled by default for safety
        }
    }
}

impl CbgrStats {
    fn reference_total(&self) -> u128 {
        u128::from(self.tier0_refs) + u128::from(self.tier1_refs) + u128::from(self.tier2_refs)
    }

    /// Returns the promotion rate (Tier 1 refs / total refs).
    pub fn promotion_rate(&self) -> f64 {
        let total = self.reference_total();
        if total == 0 {
            0.0
        } else {
            self.tier1_refs as f64 / total as f64
        }
    }

    /// Returns the tier distribution as percentages.
    pub fn tier_distribution(&self) -> (f64, f64, f64) {
        let total = self.reference_total();
        if total == 0 {
            (0.0, 0.0, 0.0)
        } else {
            let t = total as f64;
            (
                self.tier0_refs as f64 / t * 100.0,
                self.tier1_refs as f64 / t * 100.0,
                self.tier2_refs as f64 / t * 100.0,
            )
        }
    }

    // ========== Adaptive Validation Methods ==========

    // ADAPTIVE CBGR VALIDATION REMOVED (T1073).
    //
    // Seven methods lived here — enable_adaptive / disable_adaptive /
    // should_validate / record_clean_validation / record_violation /
    // violation_rate / adaptive_overhead_reduction — and the whole
    // subsystem was closed over itself: measured, every name had
    // exactly ONE mention in the workspace, its own definition, and
    // no test referenced any of them.
    //
    // So the counters `should_validate` reads were permanently zero,
    // `adaptive_enabled` could never leave its `false` default, and
    // nothing was ever skipped. Not a soundness defect — the code
    // read as a live overhead-reduction feature and did nothing.
    //
    // Deleted rather than wired: its input was never populated, which
    // is the difference between "not finished" and "superseded". The
    // hot path validates unconditionally and always has.
}

/// Operands suspended with a caller while the host invokes independent VBC.
/// Both belong to the next CallM in that caller. An interrupted callee may
/// leave either one staged even if it never reached the next instruction.
#[derive(Default)]
pub(super) struct SuspendedCall {
    witness: verum_common::Maybe<super::WitnessTable>,
    receiver: verum_common::Maybe<Value>,
}

impl SuspendedCall {
    pub(super) fn take(state: &mut InterpreterState) -> Self {
        Self {
            witness: state.pending_call_witness.take(),
            receiver: state.pending_deref_receiver.take(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.witness.is_none() && self.receiver.is_none()
    }

    pub(super) fn restore(self, state: &mut InterpreterState) {
        state.pending_call_witness = self.witness;
        state.pending_deref_receiver = self.receiver;
    }
}

impl InterpreterState {
    const DEFAULT_LOG_LEVEL: i64 = 2; // Info

    /// Creates a new interpreter state for the given module.
    pub fn new(module: Arc<VbcModule>) -> Self {
        Self::with_config(module, InterpreterConfig::default())
    }

    pub(super) fn install_context_slots(&mut self, slots: HashMap<u32, u32>) {
        self.ctx_dense_slot_map = Some((Arc::downgrade(&self.module), slots));
    }

    /// Raw modules project on demand. Validated execution images supply the
    /// same lexical-first projection collected during the instruction walk.
    pub fn ctx_dense_slot(&mut self, ctx_type: u32) -> InterpreterResult<u32> {
        if !self.ctx_dense_slot_map.as_ref().is_some_and(|(owner, _)| {
            owner.as_ptr() == Arc::as_ptr(&self.module)
        }) {
            self.install_context_slots(self.module.ctx_dense_slot_map());
        }
        let (_, slots) = self.ctx_dense_slot_map.as_mut().expect("installed context slots");
        if let Some(slot) = slots.get(&ctx_type) {
            return Ok(*slot);
        }
        // Match LLVM even for a synthetic operand absent from the image.
        // Falling back to the raw string id can alias a reserved slot.
        let next = crate::module::CTX_DYNAMIC_SLOT_BASE + slots.len() as u32;
        if next >= crate::module::CTX_SLOT_COUNT {
            return Err(InterpreterError::InvalidOperand {
                message: format!("context slot capacity exceeded for context {ctx_type}").into(),
            });
        }
        slots.insert(ctx_type, next);
        Ok(next)
    }

    /// Creates a new interpreter state with custom configuration.
    pub fn with_config(module: Arc<VbcModule>, config: InterpreterConfig) -> Self {
        module.prepare_type_lookups();

        // Surface inert runtime config fields. The five fields
        // listed below land on InterpreterConfig from the
        // [runtime] section of `verum.toml` and feed a future
        // async-runtime / heap-policy / trace plumbing layer that
        // doesn't exist yet — the single-threaded VBC interpreter
        // currently dispatches everything via the same TaskQueue
        // regardless of `async_scheduler`, ignores
        // `async_worker_threads` (no multi-worker scheduler),
        // `task_stack_size` (no per-task OS-stack allocation),
        // `heap_policy` (Heap::with_threshold takes a single
        // capacity), and `trace_enabled` (no instrumentation
        // hook). Closes the inert-defense pattern by routing the
        // requested values through tracing so embedders see the
        // discrepancy in logs rather than silently believing
        // their `[runtime] async_scheduler = "multi_threaded"`
        // setting was honoured.
        if config.async_scheduler != "work_stealing"
            || config.async_worker_threads != 0
            || config.task_stack_size != 0
            || config.heap_policy != "adaptive"
            || config.trace_enabled
        {
            tracing::debug!(
                "InterpreterConfig runtime surface: async_scheduler={:?}, \
                 async_worker_threads={}, task_stack_size={}, heap_policy={:?}, \
                 trace_enabled={} (these fields land on the config but the \
                 current single-threaded VBC interpreter does not yet \
                 differentiate behaviour based on them — they're forward-\
                 looking infra hooks)",
                config.async_scheduler,
                config.async_worker_threads,
                config.task_stack_size,
                config.heap_policy,
                config.trace_enabled,
            );
        }

        let static_scalars = super::static_scalars::StaticScalars::from_module(&module);
        let mut type_name_index = HashMap::new();
        let mut protocol_name_index = HashSet::new();
        extend_type_name_index(&mut type_name_index, &module);
        extend_protocol_name_index(&mut protocol_name_index, &module);
        Self {
            cache_image: Arc::downgrade(&module),
            module,
            linked_bodies: None,
            linked_bodies_epoch: 0,
            bc_cache: ActiveBytecodeCache::default(),
            dispatch_return: Default::default(),
            baseline_jit: None,
            conventions: Default::default(),
            drop_plans: None,
            canonical_map_layout: None,
            direct_method_cache: super::AddrTable::new(),
            typed_call: None,
            direct_calls: Default::default(),
            transient: Default::default(),
            imports: Default::default(),
            host_globals: HashMap::new(),
            host_call_ctx: None,
            host_callable_lifetime: Arc::new(()),
            script_engines: HashMap::new(),
            shared_writes: HashMap::new(),
            registers: RegisterFile::new(),
            call_stack: CallStack::with_max_depth(config.max_stack_depth),
            pending_call_witness: None,
            pending_deref_receiver: None,
            heap: Heap::with_threshold(config.max_heap_size),
            stats: ExecutionStats::default(),
            cbgr_diagnostics: None,
            method_profile: None,
            config,
            context_stack: ContextStack::new(),
            ctx_dense_slot_map: None,
            last_generic_eq: None,
            equality_targets: EqualityTargets::default(),
            defer_stack: Vec::new(),
            open_files: std::collections::HashMap::new(),
            next_fd: 100,
            tasks: TaskQueue::new(),
            task_continuations: Default::default(),
            executing_task: None,
            task_may_suspend: false,
            turn_yielded: false,
            waiting_for: None,
            dispatch_deadline: None,
            generators: GeneratorRegistry::new(),
            current_generator: None,
            log_level: Self::DEFAULT_LOG_LEVEL,
            nurseries: NurseryRegistry::new(),
            grad_tape: GradientTape::new(),
            grad_recording: false,
            grad_guards: Default::default(),
            grad_guard_sequence: 0,
            scalar_recording: None,
            hessian_input: None,
            hessian_dependencies: verum_common::Set::new(),
            grad_reg_nodes: std::collections::HashMap::new(),
            grad_pending_return: None,
            grad_unsupported: None,
            gpu_context: GpuContext::new(),
            gpu_thread_ctx: None,
            gpu_shared_memory: None,
            gpu_shared_mem_offset: 0,
            method_cache: HashMap::new(),
            bound_cache: Default::default(),
            operator_method_cache: HashMap::new(),
            type_name_index,
            protocol_name_index,
            literal_cache: Vec::new(),
            text_literals: verum_common::Map::new(),
            word_results: super::AddrTable::new(),
            stdout_buffer: String::new(),
            exception_handlers: ExceptionHandlerStack::new(),
            current_exception: None,
            stderr_buffer: String::new(),
            capture_output: false,
            arg_stack: Vec::new(),
            awaiting_task: None,
            tls_slots: HashMap::new(),
            static_scalars,
            program_slots: Default::default(),
            initialized_statics: Default::default(),
            static_mut_cells: HashMap::new(),
            static_mut_wide_cells: HashMap::new(),
            cbgr_bypass_depth: 0,
            intercept_verdicts: Vec::new(),
            cbgr_generation_counter: u64::from(verum_common::cbgr::GEN_INITIAL),
            cbgr_allocations: super::heap::AddrSet::new(),
            heap_cell_elements: Default::default(),
            source_heap_slots: Default::default(),
            cbgr_bridge_extents: BridgeExtents::default(),
            #[cfg(feature = "heap_census")]
            cbgr_user_traffic: Default::default(),
            user_tls_slots: std::collections::HashMap::new(),
            cbgr_deref_source: None,
            cbgr_mutable_ptrs: super::heap::AddrSet::new(),
            cbgr_ref_creation_epoch: super::heap::AddrTable::new(),
            cbgr_validation_count: 0,
            #[cfg(feature = "ffi")]
            ffi_runtime: None,
            #[cfg(feature = "ffi")]
            ffi_array_buffers: Vec::new(),
            pending_drops: Vec::new(),
            escape_cells: Vec::new(),
            global_instruction_count: 0,
            instruction_count_origin: 0,
            coop_pump_depth: 0,
            linux_signal_watches: Default::default(),
            blocking_pools: Default::default(),
            permission_router: Box::new(
                crate::interpreter::permission::PermissionRouter::allow_all(),
            ),
        }
    }

    /// Route a permission check through the interpreter's
    /// router (#12 / P3.2). Hot-path inline so the common
    /// allow-all / one-entry-cache-hit case lowers to a couple
    /// of compares + a return.
    ///
    /// Codegen for tagged intrinsics emits a call equivalent to
    /// this on entry to the handler; a `Deny` return short-
    /// circuits the syscall into a `PermissionDenied` error
    /// without invoking the underlying operation.
    #[inline]
    pub fn check_permission(
        &mut self,
        scope: crate::interpreter::permission::PermissionScope,
        target_id: crate::interpreter::permission::PermissionTargetId,
    ) -> crate::interpreter::permission::PermissionDecision {
        self.permission_router.check(scope, target_id)
    }

    /// Route a structured string-target permission check (path prefix, host:port,
    /// program name, environment variable key) through the warm-path router cache.
    #[inline]
    pub fn check_permission_target(
        &mut self,
        scope: crate::interpreter::permission::PermissionScope,
        target: &str,
    ) -> crate::interpreter::permission::PermissionDecision {
        self.permission_router.check_target(scope, target)
    }

    /// Install a structured string-target permission policy on the running
    /// interpreter.
    pub fn set_permission_target_policy<F>(&mut self, policy: F)
    where
        F: Fn(
                crate::interpreter::permission::PermissionScope,
                &str,
            ) -> crate::interpreter::permission::PermissionDecision
            + Send
            + Sync
            + 'static,
    {
        self.permission_router.set_target_policy(policy);
    }

    /// Install a host-supplied permission policy on the running
    /// interpreter. Subsequent permission checks consult the
    /// policy on cache miss; cached entries from the prior
    /// policy survive — call `clear_permission_cache` to drop
    /// them.
    pub fn set_permission_policy<F>(&mut self, policy: F)
    where
        F: Fn(
                crate::interpreter::permission::PermissionScope,
                crate::interpreter::permission::PermissionTargetId,
            ) -> crate::interpreter::permission::PermissionDecision
            + Send
            + Sync
            + 'static,
    {
        self.permission_router.set_policy(policy);
    }

    /// Drop every cached permission decision. Used when a host
    /// rotates capabilities or when test code wants a clean
    /// router state between scenarios.
    pub fn clear_permission_cache(&mut self) {
        self.permission_router.clear_cache();
    }

    fn clear_literal_cache(&mut self) {
        self.literal_cache.clear();
        self.text_literals.clear();
    }

    pub(super) fn register_text_literal(
        &mut self,
        id: crate::module::ConstId,
        object: &super::heap::Object,
    ) {
        self.text_literals.insert(
            object.as_ptr().addr(),
            (id, object.generation(), object.epoch()),
        );
    }

    /// Only called after the reader has established exact heap membership.
    pub(super) fn text_literal_source(&self, object: &super::heap::Object) -> verum_common::Maybe<&[u8]> {
        let ptr = object.as_ptr();
        let &(id, generation, epoch) = self.text_literals.get(&ptr.addr())?;
        if self.cache_image.as_ptr() != Arc::as_ptr(&self.module)
            || generation != object.generation()
            || epoch != object.epoch()
        {
            return None;
        }
        let value = self.literal_cache.get(id.0 as usize).copied().flatten()?;
        if !value.is_regular_ptr() || value.as_ptr::<super::heap::ObjectHeader>() != ptr {
            return None;
        }
        let crate::module::Constant::String(string) = self.module.get_constant(id)? else {
            return None;
        };
        self.module.get_string(*string).map(str::as_bytes)
    }

    /// Module-local IDs have no meaning across a host image change. Compare
    /// allocation identity once at entry, outside instruction dispatch. Do not
    /// reset the heap here: host arguments may already refer to live values.
    #[inline]
    pub(super) fn bind_image(&mut self) {
        if self.cache_image.as_ptr() != Arc::as_ptr(&self.module) {
            self.replace_image();
        }
    }

    #[cold]
    fn replace_image(&mut self) {
        self.invalidate_image();
        self.reset_execution_bindings();
        // A direct host rebind retains the heap. Retire only the raw grants
        // whose declaring scalar cells are about to be replaced.
        self.static_scalars.revoke_projections(&mut self.heap);
        self.install_image_statics();
    }

    #[cold]
    fn invalidate_image(&mut self) {
        self.module.prepare_type_lookups();
        self.rebuild_names();
        self.linked_bodies = None;
        self.linked_bodies_epoch = self.linked_bodies_epoch.wrapping_add(1);
        self.baseline_jit = None;
        self.transient = Default::default();
        self.equality_targets = EqualityTargets::default();
        self.ctx_dense_slot_map = None;
        #[cfg(feature = "heap_census")]
        self.heap.census_image_replaced();
    }

    /// Shared by image replacement and same-image reset. Retain no values
    /// or callable handles from the preceding execution in these caches.
    fn reset_execution_bindings(&mut self) {
        self.bc_cache.invalidate();
        self.conventions = Default::default();
        self.drop_plans = None;
        self.canonical_map_layout = None;
        self.direct_method_cache.clear();
        self.typed_call = None;
        self.clear_resolution();
        self.clear_literal_cache();
        self.host_callable_lifetime = Arc::new(());
    }

    // All old scalar grants must be revoked before releasing the cells.
    fn install_image_statics(&mut self) {
        self.static_scalars = super::static_scalars::StaticScalars::from_module(&self.module);
        self.initialized_statics.clear();
        if self.cache_image.as_ptr() != Arc::as_ptr(&self.module) {
            self.cache_image = Arc::downgrade(&self.module);
        }
    }

    fn clear_resolution(&mut self) {
        self.method_cache.clear();
        self.operator_method_cache.clear();
        self.intercept_verdicts.clear();
        self.bound_cache = Default::default();
        self.direct_calls = Default::default();
    }

    fn rebuild_names(&mut self) {
        self.type_name_index.clear();
        self.protocol_name_index.clear();
        for module in std::iter::once(&self.module).chain(self.imports.values()) {
            extend_type_name_index(&mut self.type_name_index, module);
            extend_protocol_name_index(&mut self.protocol_name_index, module);
        }
    }

    /// Load or replace an additional module in its original search position.
    pub fn load_module(&mut self, module: Arc<VbcModule>) {
        self.bind_image();
        module.prepare_type_lookups();
        if let Some(slot) = self.imports.get_mut(module.name.as_str()) {
            if Arc::ptr_eq(slot, &module) {
                return;
            }
            *slot = module;
            self.rebuild_names();
        } else {
            extend_type_name_index(&mut self.type_name_index, &module);
            extend_protocol_name_index(&mut self.protocol_name_index, &module);
            self.imports.insert(module.name.as_str().into(), module);
        }
        self.clear_resolution();
    }

    /// Gets a loaded module by name, with the primary image taking precedence.
    pub fn get_module(&self, name: &str) -> Option<&Arc<VbcModule>> {
        if self.module.name == name { Some(&self.module) } else { self.imports.get(name) }
    }

    /// Reads a Verum `Text` value into an owned `String`, or `None` if it isn't
    /// text. Handles the inline small-string form, the BYTE_SLICE byte view,
    /// and the canonical heap Text record (`TypeId::TEXT`, payload
    /// `{ptr, len, cap}` — see `Heap::alloc_text`). This is the canonical
    /// reader the scripting engine uses to capture a script's `Text` while it
    /// is still valid.
    pub fn read_text(&self, value: Value) -> Option<String> {
        use crate::interpreter::heap::ObjectHeader;
        use crate::types::TypeId;
        if value.is_small_string() {
            return Some(value.as_small_string().as_str().to_string());
        }
        // BYTE_SLICE (528) byte view — `Text.as_bytes()` produces a
        // representation-tagged `[ObjectHeader][ptr][len]` object
        // (ARCH-P5, see `heap::value_as_byte_slice`).  Reading it as
        // text mirrors the retired FatRef-as-Text arm's semantics with
        // a carried type fact instead of the `len <= 1_000_000`
        // heuristic.  No Text VALUE is FatRef-encoded anymore —
        // `Text.from_utf8_unchecked` and the struct-literal builders
        // all produce Text-shaped heap records.
        if let Some((p, len)) = crate::interpreter::heap::value_as_byte_slice(&value) {
            // SAFETY: the BYTE_SLICE producer contract guarantees `len`
            // readable bytes at `p` (never-null).
            let bytes = unsafe { std::slice::from_raw_parts(p as *const u8, len as usize) };
            return Some(String::from_utf8_lossy(bytes).into_owned());
        }
        if value.is_nil() || !value.is_ptr() || value.is_boxed_int() {
            return None;
        }
        let ptr = value.as_ptr::<u8>();
        if ptr.is_null() || !(ptr as usize).is_multiple_of(std::mem::align_of::<ObjectHeader>()) {
            return None;
        }
        // SAFETY: a non-null, aligned pointer-tagged Value points at an ObjectHeader.
        let header = unsafe { &*(ptr as *const ObjectHeader) };
        // TypeId::TEXT (4): the ONE heap Text layout — the `{ptr,len,cap}`
        // record every producer emits (ARCH-P5 final leg; the legacy
        // `TypeId(0x0001)` `[len:u64][bytes]` arm is retired).  The size
        // guard rejects malformed TEXT stamps whose payload cannot hold
        // the three record slots.
        if header.type_id != TypeId::TEXT
            || (header.size as usize) < crate::interpreter::heap::TEXT_RECORD_SIZE
        {
            return None;
        }
        // SAFETY: TEXT header validated; producers guarantee the record
        // payload contract (`heap::text_record_payload`).
        unsafe {
            let (bp, len) = crate::interpreter::heap::text_record_payload(ptr)?;
            if bp.is_null() || len == 0 {
                return Some(String::new());
            }
            let bytes = std::slice::from_raw_parts(bp, len);
            Some(String::from_utf8_lossy(bytes).into_owned())
        }
    }

    /// Read a Verum `List` value into its element `Value`s, or `None` if `val`
    /// is not a list.
    ///
    /// This mirrors the authoritative read in `handle_array_len` /
    /// `handle_get_element` (memory_collections.rs): it first normalizes the
    /// value through the three reference shapes Verum may hand back — an encoded
    /// CBGR register-ref, a `ThinRef`, and a tracked mutable pointer — then reads
    /// a `TypeId::LIST` object. A list's header is three `Value` slots
    /// `[len, cap, backing]`; the backing buffer is itself a heap object, so its
    /// elements are `Value`s starting at `backing + OBJECT_HEADER_SIZE`. Used by
    /// the scripting engine to marshal a script's `List` result structurally.
    /// Normalize a value through the reference shapes Verum hands back — an
    /// encoded CBGR register-ref, a `ThinRef`, and a tracked mutable pointer —
    /// to the underlying heap object (mirrors the `handle_array_len` preamble).
    /// Shared by the structural collection readers below.
    fn normalize_collection_value(&self, mut val: Value) -> Option<Value> {
        // CBGR register-ref (T0367 / CBGR-REGREF-TAG-1): resolve through the SOLE
        // cbgr_helpers authority. The pre-T0367 inlined negative-int decoder that
        // lived here — with its own `abs_index <= 1<<24` range guess — is deleted:
        // it shared the very `is_cbgr_ref` false-positive that let a legal user
        // Int decode to a garbage register index (redundancy-directive fix).
        use crate::interpreter::dispatch_table::handlers::cbgr_helpers::{
            decode_cbgr_ref, is_cbgr_ref,
        };
        if is_cbgr_ref(&val) {
            let (abs_index, _gen) = decode_cbgr_ref(val);
            val = self.registers.get_absolute(abs_index);
        }
        if val.is_thin_ref() {
            let tr = self.heap.thin_ref(val).ok()?;
            if tr.ptr.is_null() {
                return None;
            }
            // SAFETY: a ThinRef addresses a `Value` in memory.
            val = unsafe { *(tr.ptr as *const Value) };
        }
        if val.is_ptr() && !val.is_nil() {
            let addr = val.as_ptr::<u8>() as usize;
            if self.cbgr_mutable_ptrs.contains(&addr) {
                // SAFETY: addresses tracked in `cbgr_mutable_ptrs` point at a `Value`.
                val = unsafe { *(addr as *const Value) };
            }
        }
        Some(val)
    }

    /// Elements of `val` when it is a list value, else `None`.
    pub fn list_elements(&self, val: Value) -> Option<Vec<Value>> {
        use crate::interpreter::heap::OBJECT_HEADER_SIZE;
        let val = self.normalize_collection_value(val)?;
        if val.is_nil() || !val.is_ptr() {
            return None;
        }
        let ptr = val.as_ptr::<u8>();
        if ptr.is_null() {
            return None;
        }
        // SAFETY: a non-null pointer-tagged Value addresses an ObjectHeader.
        let header = unsafe { &*(ptr as *const crate::interpreter::heap::ObjectHeader) };
        if header.type_id != crate::types::TypeId::LIST {
            return None;
        }
        // SAFETY: a LIST header is `[len, cap, backing]` as 3 Value slots; the
        // backing is a heap object whose Value elements follow its own header.
        unsafe {
            let data_ptr = ptr.add(OBJECT_HEADER_SIZE) as *const Value;
            let len = (*data_ptr).as_i64();
            if !(0..=(1i64 << 30)).contains(&len) {
                return None;
            }
            let len = len as usize;
            let backing = (*data_ptr.add(2)).as_ptr::<u8>();
            if backing.is_null() {
                return if len == 0 { Some(Vec::new()) } else { None };
            }
            // The header `len` is not trusted past the backing's real
            // allocation: the backing's `ObjectHeader.size` is the payload byte
            // count (`element_count * size_of::<Value>()`; see alloc_array), so
            // clamp `len` to it. A len/backing mismatch (a corrupt or crafted
            // LIST object) would otherwise read out of bounds.
            let backing_elems = {
                let bh = &*(backing as *const crate::interpreter::heap::ObjectHeader);
                bh.size as usize / std::mem::size_of::<Value>()
            };
            if len > backing_elems {
                return None;
            }
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                let elem = *(backing.add(OBJECT_HEADER_SIZE + i * 8) as *const Value);
                out.push(elem);
            }
            Some(out)
        }
    }

    /// Read a Verum `Map` value into its `(key, value)` pairs, or `None` if it
    /// isn't a map.
    ///
    /// Mirrors the `Map.insert` / `Map.get` interpreter intercepts: a `TypeId::MAP`
    /// header is `[count, cap, entries]` (3 Value slots); the entries backing is a
    /// heap object of `cap` `(key, value)` pairs (`entries[i*2]` / `[i*2+1]`),
    /// an empty slot having a Unit key. A fresh `cap==0` map (whose `entries`
    /// slot is not yet a pointer) reads as empty. Used by the scripting engine to
    /// marshal a script's `Map` result structurally.
    pub fn map_entries(&self, val: Value) -> Option<Vec<(Value, Value)>> {
        use crate::interpreter::heap::OBJECT_HEADER_SIZE;
        let val = self.normalize_collection_value(val)?;
        if val.is_nil() || !val.is_ptr() {
            return None;
        }
        let ptr = val.as_ptr::<u8>();
        if ptr.is_null() {
            return None;
        }
        // SAFETY: a non-null pointer-tagged Value addresses an ObjectHeader.
        let header = unsafe { &*(ptr as *const crate::interpreter::heap::ObjectHeader) };
        if header.type_id != crate::types::TypeId::MAP {
            return None;
        }
        // SAFETY: a MAP header is `[count, cap, entries]` as 3 Value slots; the
        // entries backing is a heap object of `cap` (key, value) Value pairs.
        unsafe {
            let data_ptr = ptr.add(OBJECT_HEADER_SIZE) as *const Value;
            let capacity = (*data_ptr.add(1)).as_i64();
            // cap<=0 (or implausible): a fresh map whose `entries` slot is not a
            // valid pointer — read it as empty rather than dereferencing garbage.
            if !(1..=(1i64 << 30)).contains(&capacity) {
                return Some(Vec::new());
            }
            let entries_ptr = (*data_ptr.add(2)).as_ptr::<u8>();
            if entries_ptr.is_null() {
                return Some(Vec::new());
            }
            // Clamp `capacity` to the entries backing's real allocation (it holds
            // `cap * 2` Values): the header `cap` is untrusted, so never iterate
            // past the backing's own `ObjectHeader.size` (payload byte count).
            let max_pairs = {
                let eh = &*(entries_ptr as *const crate::interpreter::heap::ObjectHeader);
                (eh.size as usize / std::mem::size_of::<Value>()) / 2
            };
            let cap = (capacity as usize).min(max_pairs);
            let entries_data = entries_ptr.add(OBJECT_HEADER_SIZE) as *const Value;
            let mut out = Vec::new();
            for i in 0..cap {
                let key = *entries_data.add(i * 2);
                if key.is_vacant_hash_key() {
                    continue; // empty slot
                }
                let value = *entries_data.add(i * 2 + 1);
                out.push((key, value));
            }
            Some(out)
        }
    }

    /// Read a stamped RECORD object into `(field_name, Value)` pairs in
    /// declared field order, or `None` if `val` is not one.
    ///
    /// Mirrors `list_elements` / `map_entries`: normalize through the
    /// reference shapes, then require an `ObjectHeader` whose `type_id`
    /// resolves in the module's type table to a `TypeKind::Record` with
    /// named fields matching the payload slot count. Sum-type variants,
    /// builtin containers, and anything unresolvable read as `None` —
    /// callers fall back rather than mis-structure. Used by the meta
    /// engine (ARCH-P4) to marshal record results structurally.
    pub fn record_named_fields(&self, val: Value) -> Option<Vec<(String, Value)>> {
        use crate::interpreter::heap::OBJECT_HEADER_SIZE;
        let val = self.normalize_collection_value(val)?;
        if val.is_nil() || !val.is_ptr() || val.is_boxed_int() {
            return None;
        }
        let ptr = val.as_ptr::<u8>();
        if ptr.is_null()
            || !(ptr as usize)
                .is_multiple_of(std::mem::align_of::<crate::interpreter::heap::ObjectHeader>())
        {
            return None;
        }
        // SAFETY: a non-null, aligned pointer-tagged Value addresses an ObjectHeader.
        let header = unsafe { &*(ptr as *const crate::interpreter::heap::ObjectHeader) };
        let td = self.module.get_type(header.type_id)?;
        if td.kind != crate::types::TypeKind::Record || td.fields.is_empty() {
            return None;
        }
        let slot_count = header.size as usize / std::mem::size_of::<Value>();
        if td.fields.len() != slot_count || slot_count > 4096 {
            return None;
        }
        // SAFETY: header validated as a Record payload of `slot_count` Values.
        unsafe {
            let data = ptr.add(OBJECT_HEADER_SIZE) as *const Value;
            let mut out = Vec::with_capacity(slot_count);
            for (i, fd) in td.fields.iter().enumerate() {
                let name = self.module.get_string(fd.name)?.to_string();
                out.push((name, *data.add(i)));
            }
            Some(out)
        }
    }

    /// Gets a function descriptor by ID from the current module.
    pub fn get_function(&self, id: FunctionId) -> Option<&crate::module::FunctionDescriptor> {
        self.module.get_function(id)
    }

    /// Resolve a call-site type in the current caller's generic scope.
    /// The descriptor owns parameter IDs; frame vectors carry only arguments.
    /// Shared substitution also carries arguments nested inside other types.
    pub(crate) fn resolve_generic_witness(&self, ty: &crate::types::TypeRef) -> InterpreterResult<crate::types::TypeRef> {
        use crate::types::TypeRef;
        // A scalar leaf cannot contain a binder, payload or projection.
        // ConstSequence and even closed array shapes still need validation.
        match ty {
            TypeRef::Concrete(id) => return Ok(TypeRef::Concrete(*id)),
            TypeRef::ConstValue(value) => return Ok(TypeRef::ConstValue(*value)),
            _ => {}
        }
        let require_runtime_witness = |ty: &crate::types::TypeRef| {
            if ty.contains_record_field_projection() {
                Err(InterpreterError::InvalidBytecode {
                    pc: self.pc() as usize,
                    message: "Record-field telescope requires its receiver witness before runtime use".into(),
                })
            } else {
                Ok(())
            }
        };
        require_runtime_witness(ty)?;
        let frame = if let Some(args) = self.call_stack.current_generic_witnesses()
            && ty.is_generic()
            && let Some(function) = self.call_stack.current().and_then(|frame| self.get_function(frame.function))
        {
            Some((function, args))
        } else { None };
        let invalid = |error: crate::VbcError| InterpreterError::InvalidBytecode {
            pc: self.pc() as usize, message: error.to_string(),
        };
        let mut resolved = crate::mono::TypeSubstitution::apply_in_frame(ty, frame)
            .map_err(|error| invalid(error.into()))?;
        if matches!(resolved, TypeRef::Concrete(_) | TypeRef::ConstValue(_) | TypeRef::Generic(_)) {
            return Ok(resolved);
        }
        crate::associated_types::normalize_projections(self.module.as_ref(), &mut resolved)
            .map_err(invalid)?;
        require_runtime_witness(&resolved)?;
        Ok(resolved)
    }

    /// Install only an environment's own concrete witnesses, in the target
    /// descriptor's exact binder order. Invocation never borrows caller evidence.
    pub(crate) fn closure_generic_witnesses(&self, closure: Value, function: crate::module::FunctionId)
        -> InterpreterResult<Box<[crate::types::TypeRef]>>
    {
        self.closure_invocation_witnesses(closure, function, &[])
    }

    pub(crate) fn closure_invocation_witnesses(&self, closure: Value, function: crate::module::FunctionId,
        invocation: &[crate::TypeRef]) -> InterpreterResult<Box<[crate::TypeRef]>>
    {
        let args = if closure.is_func_ref() { Box::default() } else {
            // SAFETY: callable dispatch has established a live closure pointer.
            unsafe { super::heap::closure_lexical_types(closure.as_ptr::<u8>())? }
        };
        let descriptor = self.get_function(function)
            .ok_or(InterpreterError::FunctionNotFound(function))?;
        if invocation.len() != usize::from(descriptor.invocation_type_params)
            || args.len().checked_add(invocation.len()) != Some(descriptor.type_params.len())
            || !args.iter().chain(invocation).all(crate::mono::is_concrete_type) {
            return Err(InterpreterError::Panic { message: format!(
                "closure lexical witness mismatch: expected {} concrete arguments, found {}",
                descriptor.type_params.len(), args.len()) });
        }
        if invocation.is_empty() { return Ok(args); }
        Ok(args.iter().chain(invocation).cloned().collect())
    }

    /// Reserve an allocation incarnation from the existing CBGR issuer.
    /// Header generations are u32; zero and the permanent sentinel are never
    /// issued, and exhaustion does not wrap or mutate the counter.
    pub(crate) fn try_next_cbgr_generation(&mut self) -> Option<u32> {
        let next = self.cbgr_generation_counter.checked_add(1)?;
        if next > u64::from(verum_common::cbgr::GEN_MAX) {
            return None;
        }
        self.cbgr_generation_counter = next;
        Some(next as u32)
    }

    /// Gets a constant from the current module.
    pub fn get_constant(&self, id: crate::module::ConstId) -> Option<&crate::module::Constant> {
        self.module.get_constant(id)
    }

    /// Gets the current register base.
    #[inline]
    pub fn reg_base(&self) -> u32 {
        self.call_stack.reg_base()
    }

    /// Both the declared frame and the live register file must contain
    /// all operands. An empty range has no meaningful start register.
    #[inline]
    pub(super) fn contains_arguments(&self, base: u32, start: u16, count: u8) -> bool {
        if count == 0 {
            return true;
        }
        let end = usize::from(start) + usize::from(count);
        self.call_stack.current().is_some_and(|frame| {
            frame.reg_base == base
                && end <= usize::from(frame.reg_count)
                && end <= self.registers.top().saturating_sub(base as usize)
        })
    }

    /// Gets a register value.
    #[inline]
    pub fn get_reg(&self, reg: crate::instruction::Reg) -> Value {
        self.registers.get(self.reg_base(), reg)
    }

    /// Sets a register value.
    #[inline]
    pub fn set_reg(&mut self, reg: crate::instruction::Reg, value: Value) {
        self.registers.set(self.reg_base(), reg, value);
    }

    /// Publish a computed word. Every operator still evaluates both its
    /// operands and its result, including user-defined hashing and equality.
    /// Fails closed with `OutOfMemory` without mutating the destination
    /// register or caches if `BOXED_INTS` is exhausted (T6749).
    #[inline]
    pub(super) fn set_word(
        &mut self,
        reg: crate::instruction::Reg,
        word: i64,
    ) -> super::error::InterpreterResult<()> {
        let value = self.word_value(word)?;
        self.set_reg(reg, value);
        Ok(())
    }

    /// Use the same representation for a returned word and a register write.
    /// This does not retain the operands or skip evaluation of the operation.
    #[inline]
    pub(super) fn word_value(&mut self, word: i64) -> super::error::InterpreterResult<Value> {
        use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT};
        if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&word) {
            Ok(Value::from_i64(word))
        } else {
            self.wide_word(word)
        }
    }

    /// Memoize the representation, never the operation. Table indices
    /// are thread-local, so even a hit must resolve to the exact word.
    /// Never overwrite an issued slot. Escaped values may outlive this VM.
    #[inline(never)]
    fn wide_word(&mut self, word: i64) -> super::error::InterpreterResult<Value> {
        const LIMIT: usize = 1024;
        let previous = self.word_results.get(&word).copied();
        if let Some(value) = previous
            && value.try_as_u64_bits() == Some(word as u64)
        {
            return Ok(value);
        }
        let value = Value::try_from_i64(word)?;
        if previous.is_some() || self.word_results.len() < LIMIT {
            self.word_results.insert(word, value);
        }
        Ok(value)
    }

    /// Gets the current program counter.
    #[inline]
    pub fn pc(&self) -> u32 {
        self.call_stack.pc()
    }

    /// Sets the program counter.
    #[inline]
    pub fn set_pc(&mut self, pc: u32) {
        self.call_stack.set_pc(pc);
    }

    /// Advances the program counter.
    #[inline]
    pub fn advance_pc(&mut self, delta: u32) {
        self.call_stack.advance_pc(delta);
    }

    /// Attach verified immutable archive body links so external stub functions
    /// (`bytecode_length == 0`) execute directly from shared archive bytecode
    /// without copying stdlib bodies into `self.module.bytecode` (T6605).
    ///
    /// Invalidates all derived bytecode, resolution, and transient execution
    /// caches so plans from a previous link set or unlinked image can never
    /// serve the newly attached bodies.
    pub fn attach_linked_bodies(&mut self, links: Arc<crate::archive::ResolvedBodyLinks>) {
        self.bind_image();
        self.linked_bodies = Some(links);
        self.linked_bodies_epoch = self.linked_bodies_epoch.wrapping_add(1);
        self.bc_cache.invalidate();
        self.clear_resolution();
        self.transient = Default::default();
        self.typed_call = None;
    }

    /// Detach any attached archive body links and invalidate all derived caches.
    pub fn clear_linked_bodies(&mut self) {
        self.linked_bodies = None;
        self.linked_bodies_epoch = self.linked_bodies_epoch.wrapping_add(1);
        self.bc_cache.invalidate();
        self.clear_resolution();
        self.transient = Default::default();
        self.typed_call = None;
    }

    /// Inspect currently attached archive body links, if any.
    pub fn linked_bodies(&self) -> Option<&crate::archive::ResolvedBodyLinks> {
        self.linked_bodies.as_deref()
    }

    /// Gets the bytecode for the current function.
    #[inline]
    pub fn current_bytecode(&self) -> Option<&[u8]> {
        let frame = self.call_stack.current()?;
        if !self.bc_cache.ptr.is_null()
            && self.bc_cache.module_ptr == Arc::as_ptr(&self.module)
            && self.bc_cache.links_epoch == self.linked_bodies_epoch
            && self.bc_cache.func_id == frame.function
        {
            // SAFETY: `bc_cache.pinned_module` (and `pinned_linked` for linked
            // archive bodies) hold strong Arc references so `(ptr, len)` stays
            // valid for `&self`.
            return Some(unsafe {
                std::slice::from_raw_parts(self.bc_cache.ptr, self.bc_cache.len)
            });
        }
        let func = self.module.get_function(frame.function)?;
        if func.bytecode_length == 0
            && let Some(resolved) = self
                .linked_bodies
                .as_ref()
                .and_then(|l| l.get(frame.function))
            && func.register_count == resolved.register_count
            && func.params.len() == usize::from(resolved.param_count)
        {
            return Some(resolved.bytecode.as_ref());
        }
        let start = func.bytecode_offset as usize;
        let end = start.checked_add(func.bytecode_length as usize)?;
        self.module.bytecode.get(start..end)
    }

    /// Refresh `bc_cache` for `func_id` against the current `self.module`.
    #[cold]
    #[inline(never)]
    fn refresh_bc_cache(&mut self, func_id: crate::module::FunctionId) -> bool {
        if let Some(func) = self.module.get_function(func_id)
            && func.bytecode_length == 0
            && let Some(resolved) = self
                .linked_bodies
                .as_ref()
                .and_then(|l| l.get(func_id))
                .cloned()
            && func.register_count == resolved.register_count
            && func.params.len() == usize::from(resolved.param_count)
        {
            let module = Arc::clone(&self.module);
            self.bc_cache
                .set_from_linked(&module, &resolved.bytecode, self.linked_bodies_epoch, func_id);
            return true;
        }
        let slice_bounds = self.module.get_function(func_id).and_then(|func| {
            let start = func.bytecode_offset as usize;
            let end = start.checked_add(func.bytecode_length as usize)?;
            let slice = self.module.bytecode.get(start..end)?;
            Some((slice.as_ptr(), slice.len()))
        });
        match slice_bounds {
            Some((ptr, len)) => {
                let mod_ptr = Arc::as_ptr(&self.module);
                if self.bc_cache.module_ptr != mod_ptr {
                    self.bc_cache.pinned_module = Some(Arc::clone(&self.module));
                    self.bc_cache.module_ptr = mod_ptr;
                }
                self.bc_cache.pinned_linked = None;
                self.bc_cache.func_id = func_id;
                self.bc_cache.ptr = ptr;
                self.bc_cache.len = len;
                true
            }
            None => {
                self.bc_cache.invalidate();
                false
            }
        }
    }

    /// Returns the cached bytecode slice for `func_id`, refreshing on miss.
    #[inline(always)]
    pub(super) fn cached_function_bytecode(
        &mut self,
        func_id: crate::module::FunctionId,
    ) -> Option<&[u8]> {
        let mod_ptr = Arc::as_ptr(&self.module);
        if self.bc_cache.ptr.is_null()
            || self.bc_cache.module_ptr != mod_ptr
            || self.bc_cache.func_id != func_id
        {
            if !self.refresh_bc_cache(func_id) {
                return None;
            }
        }
        // SAFETY: `bc_cache.pinned_module` holds a strong reference to the
        // exact `VbcModule` at `mod_ptr` (`strong_count >= 2`), and `(ptr, len)`
        // came from a bounds-checked subslice of `module.bytecode`.
        Some(unsafe { std::slice::from_raw_parts(self.bc_cache.ptr, self.bc_cache.len) })
    }

    /// Bytes addressable by the current instruction, including its length envelope.
    #[inline]
    pub(super) fn operand_bytecode(&self) -> Option<&[u8]> {
        let bytes = self.current_bytecode()?;
        let limit = self.call_stack.current()?.operand_end as usize;
        Some(&bytes[..limit.min(bytes.len())])
    }

    /// Gets a byte from bytecode at the given offset.
    #[inline]
    pub fn read_byte(&self, offset: u32) -> Option<u8> {
        self.operand_bytecode()?.get(offset as usize).copied()
    }

    /// Abandon one execution, including interrupted cleanup, before reusing
    /// this interpreter. No guest destructor or deferred callback is run.
    /// A host must copy results out before reset. Values tied to the old heap
    /// and guest handles must never be passed into the next execution.
    ///
    /// Ordinary function calls within the same execution retain globals,
    /// guest TLS and files. An explicit reset discards them. Configuration,
    /// permission policy, generation and descriptor issuers persist. Raw
    /// address registration alone does not transfer allocator ownership.
    pub fn reset(&mut self) {
        self.dispatch_return.clear();
        self.transient.host = Default::default();
        // A host may assign module before reset. Invalidate the old link
        // set before publishing the new identity with its static storage.
        if self.cache_image.as_ptr() != Arc::as_ptr(&self.module) {
            self.invalidate_image();
        } else {
            self.transient.leave(false);
        }
        self.reset_execution_bindings();
        // An interrupted prefix or Deref retry belongs to the old frame.
        self.pending_call_witness = None;
        self.pending_deref_receiver = None;
        self.last_generic_eq = None;
        self.cbgr_diagnostics = None;
        self.method_profile = None;
        self.host_call_ctx = None;
        self.host_globals.clear();
        self.shared_writes.clear();
        self.script_engines.clear();
        // A unit DropRef resumes the field queue. A reset during unwind
        // must never dispatch it against the replacement heap or module.
        self.pending_drops.clear();
        self.defer_stack.clear();
        self.coop_pump_depth = 0;
        self.user_tls_slots.clear();
        self.log_level = Self::DEFAULT_LOG_LEVEL;
        self.cbgr_ref_creation_epoch.clear();
        self.cbgr_validation_count = 0;
        // Drop only the owned files in the VM table. Never call the raw
        // descriptor fallback, and do not rewind next_fd.
        self.open_files.clear();
        #[cfg(feature = "ffi")]
        self.ffi_array_buffers.clear();
        self.registers.clear();
        self.call_stack.clear();
        // A host copy of a returned reference can still name the cell.
        // Invalidate its payload before destroying the objects it may
        // address, without revoking references issued by another VM.
        // Any cell can have been written through a direct alias.
        for cell in &mut self.escape_cells {
            *cell.get_mut() = Value::nil();
        }
        self.word_results.clear();
        unsafe { self.heap.clear() };
        self.context_stack.clear();
        self.tasks.clear();
        self.task_continuations.clear();
        self.executing_task = None;
        self.task_may_suspend = false;
        self.turn_yielded = false;
        self.waiting_for = None;
        self.dispatch_deadline = None;
        self.generators.clear();
        self.current_generator = None;
        self.grad_tape.reset();
        self.grad_guards.unwind(0);
        self.grad_recording = false;
        self.scalar_recording = None;
        self.hessian_input = None;
        self.hessian_dependencies.clear();
        self.grad_reg_nodes.clear();
        self.grad_unsupported = None;
        self.grad_pending_return = None;
        self.gpu_context.reset();
        self.gpu_thread_ctx = None;
        self.gpu_shared_memory = None;
        self.gpu_shared_mem_offset = 0;
        self.stdout_buffer.clear();
        self.stderr_buffer.clear();
        self.exception_handlers.clear();
        self.current_exception = None;
        self.arg_stack.clear();
        self.awaiting_task = None;
        self.nurseries.clear();
        self.tls_slots.clear();
        self.program_slots.clear();
        // Drop process-wide static-mut cells alongside TLS — they share
        // the same slot-id namespace and per-interpreter lifetime
        // (Task #26 [E2]).  Freeing them on reset keeps test isolation
        // honest: every test starts with cell-default zero instead of
        // whatever the previous test left behind.
        self.static_mut_cells.clear();
        self.static_mut_wide_cells.clear();
        // Both escaped cells and heap projection tickets have been cleared.
        self.install_image_statics();
        self.linux_signal_watches = Default::default();
        self.blocking_pools.clear();
        self.cbgr_bypass_depth = 0;
        self.cbgr_allocations.clear();
        self.heap_cell_elements.clear();
        self.source_heap_slots.clear();
        self.cbgr_bridge_extents.clear();
        #[cfg(feature = "heap_census")]
        self.cbgr_user_traffic.reset();
        self.cbgr_deref_source = None;
        self.cbgr_mutable_ptrs.clear();
        self.stats = ExecutionStats::default();
        self.global_instruction_count = 0;
        self.instruction_count_origin = 0;
        // Permission cache is per-execution: a fresh interpreter
        // pass shouldn't inherit stale Allow/Deny decisions from
        // a previous run. The configured policy callback is
        // preserved.
        self.permission_router.clear_cache();
    }

    /// Gate and perform a native signal operation for this guest.
    pub(crate) fn execute_signal_watch(&mut self, op: crate::signal_watch::SignalWatchOp, value: Value) -> super::InterpreterResult<Value> {
        let operand = value.try_as_i64().ok_or_else(|| super::InterpreterError::InvalidBytecode {
            pc: self.pc() as usize, message: "Linux signal operand must be Int".into(),
        })?;
        super::permission::assert_permission(self, super::permission::PermissionScope::Process, op.permission_target(operand))?;
        self.linux_signal_watches.execute(op, operand).map(Value::from_i64)
    }

    /// Records an instruction execution (for profiling).
    #[inline]
    pub fn record_instruction(&mut self) {
        if self.config.count_instructions {
            self.stats.instructions += 1;
        }
    }

    /// Records a function call.
    #[inline]
    pub fn record_call(&mut self) {
        if self.config.count_instructions {
            self.stats.calls += 1;
            self.stats.max_stack_depth = self.stats.max_stack_depth.max(self.call_stack.depth());
        }
    }

    /// Records a return.
    #[inline]
    pub fn record_return(&mut self) {
        if self.config.count_instructions {
            self.stats.returns += 1;
        }
    }

    /// Records a jump.
    #[inline]
    pub fn record_jump(&mut self) {
        if self.config.count_instructions {
            self.stats.jumps += 1;
        }
    }

    /// Allocate a runtime tuple with its fields in declaration order.
    pub(super) fn alloc_tuple(&mut self, fields: &[Value]) -> InterpreterResult<Value> {
        let data_size = std::mem::size_of_val(fields).max(std::mem::size_of::<Value>());
        let obj = self
            .heap
            .alloc(crate::types::TypeId::TUPLE, data_size)?;
        self.record_allocation();
        let data_ptr = obj.data_ptr() as *mut Value;
        for (i, v) in fields.iter().enumerate() {
            unsafe { *data_ptr.add(i) = *v; }
        }
        Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
    }

    /// Records an allocation.
    #[inline]
    pub fn record_allocation(&mut self) {
        if self.config.count_instructions {
            self.stats.allocations += 1;
        }
    }

    // ==================== V-LLSI TLS Operations ====================
    //

    // Thread-local storage operations for V-LLSI bootstrap kernel.
    // These provide per-interpreter TLS slots accessed via TlsGet/TlsSet opcodes.
    //

    // V-LLSI TLS: per-interpreter thread-local storage slots accessed via TlsGet/TlsSet opcodes

    /// Gets a value from a TLS slot.
    ///
    /// Returns `None` if the slot has not been set.
    #[inline]
    pub fn tls_get(&self, slot: usize) -> Option<Value> {
        if let Some(entry) = self.static_scalars.get(slot, true) {
            return entry.published.then(|| entry.cell.read());
        }
        self.tls_slots.get(&slot).map(|value| value.get())
    }

    /// Sets a value in a TLS slot.
    #[inline]
    pub fn tls_set(&mut self, slot: usize, value: Value) -> InterpreterResult<()> {
        self.write_static_slot(slot, value, true)
    }

    pub(crate) fn read_program_slot(&self, slot: u16) -> InterpreterResult<Value> {
        let value = match self.static_scalars.get(usize::from(slot), false) {
            Some(entry) => entry.published.then(|| entry.cell.read()),
            None => self.program_slots.get(&slot).map(|value| value.get()),
        };
        value.ok_or_else(|| {
            InterpreterError::InvalidOperand { message: format!("program static slot {slot} is uninitialized") }
        })
    }

    pub(crate) fn write_program_slot(&mut self, slot: u16, value: Value) -> InterpreterResult<()> {
        self.write_static_slot(usize::from(slot), value, false)
    }

    fn write_static_slot(&mut self, slot: usize, value: Value, thread_local: bool) -> InterpreterResult<()> {
        if let Some(entry) = self.static_scalars.get_mut(slot, thread_local) {
            if !entry.cell.write(value) {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("value differs from the declared scalar type of static slot {slot}"),
                });
            }
            entry.published = true;
        } else if thread_local {
            self.tls_slots.entry(slot).or_insert_with(|| verum_common::Heap::new(Cell::new(value))).set(value);
        } else {
            let slot = u16::try_from(slot).expect("program slot is encoded as u16");
            self.program_slots.entry(slot).or_insert_with(|| verum_common::Heap::new(Cell::new(value))).set(value);
        }
        Ok(())
    }

    pub(crate) fn borrow_static_slot(&mut self, slot: u16, mutable: bool, thread_local: bool) -> InterpreterResult<Value> {
        let caps = if mutable { crate::value::Capabilities::MUT_EXCLUSIVE } else { crate::value::Capabilities::READ_ONLY };
        if let Some(entry) = self.static_scalars.get(usize::from(slot), thread_local) {
            if !entry.published { return Err(InterpreterError::InvalidOperand { message: format!("static slot {slot} is uninitialized") }); }
            return self.heap.borrow_static_scalar(&entry.cell, caps);
        }
        let value = if thread_local { self.tls_slots.get(&usize::from(slot)) } else { self.program_slots.get(&slot) };
        let value = value.ok_or_else(|| {
            InterpreterError::InvalidOperand { message: format!("static slot {slot} is uninitialized") }
        })?;
        // The box stays in its declaring slot across updates and table growth.
        // Reset clears the projection table before dropping the boxes.
        self.heap.borrow_static_value(value, caps)
    }

    /// Returns the stable byte address of the process-wide cell backing
    /// `static mut` slot `slot`. Declared scalar slots use their native
    /// storage. Other slots acquire a zeroed, boxed word on first use.
    /// Both addresses are stable across table growth.
    ///
    /// # Safety
    /// Only access the cell at its declared layout while the same image and
    /// execution remain live. A reset, image change or destruction of the
    /// state can release the cell. Raw addresses carry no projection ticket.
    #[inline]
    pub fn static_mut_cell_addr(&mut self, slot: u16) -> *mut u8 {
        if let Some(address) = self.static_scalars.address(slot) { return address; }
        let cell = self
            .static_mut_cells
            .entry(slot)
            .or_insert_with(|| Box::new(std::cell::UnsafeCell::new(0u64)));
        cell.get() as *mut u8
    }

    /// Wide twin of [`static_mut_cell_addr`] (T0133): lazily allocates a
    /// zero-initialised cell of `ceil(size_bytes/8)` words and returns
    /// its stable base address. A slot always resolves through ONE map —
    /// the emitter picks the op by declared width, so scalar and wide
    /// ids never alias.
    pub fn static_mut_cell_addr_sized(&mut self, slot: u16, size_bytes: usize) -> *mut u8 {
        let words = size_bytes.div_ceil(8).max(1);
        let cell = self
            .static_mut_wide_cells
            .entry(slot)
            .or_insert_with(|| {
                (0..words)
                    .map(|_| std::cell::UnsafeCell::new(0u64))
                    .collect::<Vec<_>>()
                    .into_boxed_slice()
            });
        cell[0].get() as *mut u8
    }

    // ==================== FFI Runtime (libffi-based) ====================
    //

    // These methods provide access to the new FFI runtime that uses libffi
    // for dynamic dispatch. This enables FFI calls at Tier 0 (interpreter).
    //

    // FFI runtime: libffi-based dynamic dispatch for Tier 0 (interpreter) foreign function calls

    /// Gets or creates the FFI runtime for libffi-based calls.
    ///
    /// The FFI runtime is lazily initialized on first use to avoid overhead
    /// when FFI is not used. Once created, it caches library handles and
    /// resolved symbols for optimal performance.
    ///
    /// # Returns
    /// A mutable reference to the FFI runtime, or an error if initialization fails.
    #[cfg(feature = "ffi")]
    pub fn get_or_create_ffi_runtime(
        &mut self,
    ) -> super::error::InterpreterResult<&mut FfiRuntime> {
        if self.ffi_runtime.is_none() {
            // Create and initialize FFI runtime
            let mut runtime = FfiRuntime::new().map_err(|e| {
                super::error::InterpreterError::FfiRuntimeError(format!(
                    "Failed to initialize FFI runtime: {}",
                    e
                ))
            })?;

            // Load libraries required by the current module
            runtime.load_module_libraries(&self.module).map_err(|e| {
                super::error::InterpreterError::FfiRuntimeError(format!(
                    "Failed to load module libraries: {}",
                    e
                ))
            })?;

            self.ffi_runtime = Some(runtime);
        }

        // ffi_runtime was just initialized above, but use ok_or for defensive safety
        self.ffi_runtime.as_mut().ok_or_else(|| {
            super::error::InterpreterError::FfiRuntimeError(
                "FFI runtime initialization failed unexpectedly".into(),
            )
        })
    }

    /// Returns a reference to the current module.
    ///
    /// Used by FFI operations that need to access module metadata.
    #[inline]
    pub fn module(&self) -> &VbcModule {
        &self.module
    }

    /// Return any admitted native cache, including prior observations
    /// retained while permission is disabled.
    #[inline]
    pub fn baseline_jit(&self) -> Option<&crate::jit::JitCache> {
        self.baseline_jit.as_deref()
    }

    /// An admitted image may be reused with narrower permission. Enabling
    /// an unadmitted image cannot manufacture a verified function prefix.
    #[inline]
    pub(crate) fn active_baseline_jit(&self) -> Option<&crate::jit::JitCache> {
        let cache = self.baseline_jit.as_deref()?;
        // Capturing CBGR requires every call to pass through dispatch,
        // including callees eligible for a direct, frame-free return.
        (self.config.jit_policy == crate::jit::JitPolicy::AllowNative
            && self.cbgr_diagnostics.is_none())
            .then_some(cache)
    }

    #[inline]
    pub(crate) fn has_active_local_borrows(&self) -> bool {
        self.transient.has_active_local_borrows(self.call_stack.depth())
    }

    /// Enforce the current policy where the executor actually borrows the
    /// cache. Individual dispatchers may have cached an earlier decision.
    #[inline]
    pub(crate) fn take_active_baseline_jit(&mut self) -> Option<Box<crate::jit::JitCache>> {
        self.active_baseline_jit()?;
        self.baseline_jit.take()
    }

    /// Cheap O(1) check before entering mid-function baseline JIT loop OSR.
    #[inline]
    pub(in crate::interpreter) fn baseline_jit_may_osr(
        &self,
        func_id: FunctionId,
        pc: u32,
    ) -> bool {
        self.active_baseline_jit()
            .is_some_and(|cache| cache.may_have_osr_at(&self.module, func_id, pc))
    }

    /// Returns a snapshot of current execution state for debugging.
    pub fn debug_snapshot(&self) -> DebugSnapshot {
        DebugSnapshot {
            function: self.call_stack.current().map(|f| f.function),
            pc: self.pc(),
            stack_depth: self.call_stack.depth(),
            registers_used: self.registers.top(),
            heap_allocated: self.heap.allocated(),
            stats: self.stats.clone(),
        }
    }

    // ==================== Output Capture ====================

    /// Enables output capture mode (for test execution).
    ///
    /// When enabled, `print` and `debug_print` output is captured to internal
    /// buffers instead of being written to stdout/stderr.
    pub fn enable_output_capture(&mut self) {
        self.capture_output = true;
        self.stdout_buffer.clear();
        self.stderr_buffer.clear();
    }

    /// Disables output capture mode.
    pub fn disable_output_capture(&mut self) {
        self.capture_output = false;
    }

    /// Writes to stdout (or buffer if capture is enabled).
    pub fn write_stdout(&mut self, s: &str) {
        if self.capture_output {
            self.stdout_buffer.push_str(s);
        } else {
            print!("{}", s);
        }
    }

    /// Writes a line to stdout (or buffer if capture is enabled).
    pub fn writeln_stdout(&mut self, s: &str) {
        if self.capture_output {
            self.stdout_buffer.push_str(s);
            self.stdout_buffer.push('\n');
        } else {
            println!("{}", s);
        }
    }

    /// Writes to stderr (or buffer if capture is enabled).
    pub fn write_stderr(&mut self, s: &str) {
        if self.capture_output {
            self.stderr_buffer.push_str(s);
        } else {
            eprint!("{}", s);
        }
    }

    /// Writes a line to stderr (or buffer if capture is enabled).
    pub fn writeln_stderr(&mut self, s: &str) {
        if self.capture_output {
            self.stderr_buffer.push_str(s);
            self.stderr_buffer.push('\n');
        } else {
            eprintln!("{}", s);
        }
    }

    /// Returns captured stdout output.
    pub fn get_stdout(&self) -> &str {
        &self.stdout_buffer
    }

    /// Returns captured stderr output.
    pub fn get_stderr(&self) -> &str {
        &self.stderr_buffer
    }

    /// Clears captured output buffers.
    pub fn clear_output_buffers(&mut self) {
        self.stdout_buffer.clear();
        self.stderr_buffer.clear();
    }

    /// Takes captured stdout, clearing the buffer.
    pub fn take_stdout(&mut self) -> String {
        std::mem::take(&mut self.stdout_buffer)
    }

    /// Takes captured stderr, clearing the buffer.
    pub fn take_stderr(&mut self) -> String {
        std::mem::take(&mut self.stderr_buffer)
    }

    // ==================== FFI Callback Support ====================
    //

    // These methods support re-entrant execution when C code calls back
    // into Verum functions through FFI trampolines.
    //

    // Architecture:
    // 1. Before making FFI calls that might invoke callbacks, set up the
    //  callback handler using `setup_callback_handler()`
    // 2. When C code calls back through a trampoline, the handler invokes
    //  `invoke_callback_function()` which re-enters the interpreter
    // 3. After FFI call completes, clean up with `teardown_callback_handler()`

    /// Sets up the callback handler for the current thread.
    ///
    /// This must be called before making FFI calls that might invoke callbacks.
    /// The handler will be able to invoke Verum functions re-entrantly.
    ///
    /// # Safety
    ///
    /// The caller must ensure:
    /// 1. `teardown_callback_handler()` is called after the FFI call completes
    /// 2. The interpreter state remains valid for the duration of the FFI call
    #[cfg(feature = "ffi")]
    pub fn setup_callback_handler(&mut self) {
        // Set the thread-local pointer to this interpreter state
        CURRENT_INTERPRETER.with(|cell| {
            let ptr = self as *mut InterpreterState;
            *cell.borrow_mut() = Some(ptr);
        });

        // Set the callback handler that will invoke Verum functions
        crate::ffi::FfiRuntime::set_callback_handler(Box::new(invoke_callback_function));
    }

    /// Tears down the callback handler after an FFI call.
    ///
    /// This must be called after every FFI call that used `setup_callback_handler()`.
    #[cfg(feature = "ffi")]
    pub fn teardown_callback_handler(&mut self) {
        // Clear the callback handler
        crate::ffi::FfiRuntime::clear_callback_handler();

        // Clear the thread-local pointer
        CURRENT_INTERPRETER.with(|cell| {
            *cell.borrow_mut() = None;
        });
    }
}

/// Callback handler function invoked by FFI trampolines.
///
/// This function is called when C code invokes a callback trampoline.
/// It retrieves the interpreter state from the thread-local and re-enters
/// the interpreter to execute the specified Verum function.
///
/// # Arguments
///
/// * `function_id` - The VBC function ID to invoke
/// * `args` - Arguments marshalled from C types to Verum Values
///
/// # Returns
///
/// The result value, or `None` if the function returns unit or an error occurred.
#[cfg(feature = "ffi")]
fn invoke_callback_function(
    function_id: u32,
    args: &[crate::value::Value],
) -> Option<crate::value::Value> {
    use crate::instruction::Reg;
    use crate::module::FunctionId;

    CURRENT_INTERPRETER.with(|cell| {
        let ptr = *cell.borrow();
        let state = match ptr {
            Some(p) => unsafe { &mut *p },
            None => {
                eprintln!("FFI callback error: no interpreter state available");
                return None;
            }
        };

        // Get the function descriptor
        let func = match state.module.get_function(FunctionId(function_id)) {
            Some(f) => f,
            None => {
                eprintln!("FFI callback error: function {} not found", function_id);
                return None;
            }
        };

        let reg_count = func.register_count;

        // Record the stack depth BEFORE pushing the callback frame.
        // This is the "entry depth" - when the callback returns and
        // the depth falls back to this level, dispatch_loop should return.
        let entry_depth = state.call_stack.depth();

        // CRITICAL: Save the current PC before the callback executes.
        // When the callback returns, handle_return_with_depth will set PC to return_pc.
        // We need to restore the original PC after the callback completes to avoid
        // corrupting the main dispatch loop's PC.
        let saved_pc = state.pc();

        // Push a new frame for the callback function.
        // Note: return_pc is set to saved_pc + 1 (a dummy value) to avoid the return
        // handler setting PC to 0, but we'll restore the real PC anyway.
        let frame_result = state.call_stack.push_frame(
            FunctionId(function_id),
            reg_count,
            saved_pc, // Use saved PC to prevent corruption (will be restored anyway)
            Reg(0),
        );

        if let Err(e) = frame_result {
            eprintln!("FFI callback error: failed to push frame: {:?}", e);
            return None;
        }

        // Allocate registers for this frame
        state.registers.push_frame(reg_count);

        // Copy arguments to registers
        let base = state.reg_base();
        for (i, arg) in args.iter().enumerate() {
            state.registers.set(base, Reg(i as u16), *arg);
        }

        // Execute the function using dispatch_loop_with_entry_depth.
        // This is re-entrant: we're calling dispatch_loop from within
        // a dispatch_loop that's currently blocked on an FFI call.
        // The entry_depth parameter ensures we return when the callback
        // completes, rather than continuing with the caller's frame.
        let result =
            match super::dispatch_table::dispatch_loop_table_with_entry_depth(state, entry_depth) {
                Ok(value) => {
                    // Check if the result is unit
                    if value.is_unit() { None } else { Some(value) }
                }
                Err(e) => {
                    eprintln!("FFI callback error: execution failed: {:?}", e);
                    None
                }
            };

        // CRITICAL: Restore the PC to what it was before the callback.
        // The callback's return handler may have modified the PC, but the
        // main dispatch loop needs to continue from where the FFI call was made.
        state.set_pc(saved_pc);

        result
    })
}

/// Debug snapshot of interpreter state.
#[derive(Debug, Clone)]
pub struct DebugSnapshot {
    /// Current function (if any).
    pub function: Option<FunctionId>,
    /// Program counter.
    pub pc: u32,
    /// Call stack depth.
    pub stack_depth: usize,
    /// Registers used.
    pub registers_used: usize,
    /// Heap bytes allocated.
    pub heap_allocated: usize,
    /// Execution statistics.
    pub stats: ExecutionStats,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record_witness_module(instruction: crate::instruction::Instruction) -> VbcModule {
        use crate::bytecode::encode_instruction;
        use crate::instruction::{Instruction, Reg};
        use crate::module::FunctionDescriptor;
        let mut module = VbcModule::new("record-runtime-witness".into());
        for (id, body) in [
            vec![instruction, Instruction::Ret { value: Reg(0) }],
            vec![Instruction::LoadUnit { dst: Reg(0) }, Instruction::Ret { value: Reg(0) }],
        ].into_iter().enumerate() {
            let name = module.intern_string(&format!("witness_{id}"));
            let mut function = FunctionDescriptor::new(name);
            function.id = FunctionId(id as u32);
            function.register_count = 1;
            function.bytecode_offset = module.bytecode.len() as u32;
            for instruction in body { encode_instruction(&instruction, &mut module.bytecode); }
            function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
            module.functions.push(function);
        }
        module
    }

    #[test]
    fn record_projection_is_rejected_by_actual_callg_and_loadt() {
        use crate::instruction::{Instruction, Reg, RegRange};
        use crate::interpreter::Interpreter;
        use crate::types::{TypeId, TypeRef};
        let projection = TypeRef::RecordFieldProjection { owner: TypeId(2048), ordinal: 0 };
        for ty in [projection.clone(), TypeRef::Instantiated { base: TypeId::LIST, args: vec![projection] }, TypeRef::Concrete(TypeId::INT)] {
            for instruction in [
                Instruction::LoadT { dst: Reg(0), type_ref: ty.clone() },
                Instruction::CallG { dst: Reg(0), func_id: 1, type_args: vec![ty.clone()], args: RegRange { start: Reg(0), count: 0 } },
            ] {
                // The non-validating constructor exercises runtime refusal,
                // including CallG whose callee never consumes its witness.
                let mut interpreter = Interpreter::new(Arc::new(record_witness_module(instruction)));
                let result = interpreter.execute_function(FunctionId(0));
                if ty.contains_record_field_projection() {
                    assert!(matches!(result, Err(InterpreterError::InvalidBytecode { message, .. }) if message.contains("receiver witness")));
                } else {
                    assert!(result.is_ok(), "concrete witness must remain executable: {result:?}");
                }
            }
        }
    }

    #[test]
    fn record_projection_is_rejected_after_generic_substitution() {
        use crate::instruction::{Instruction, Reg};
        use crate::types::{TypeId, TypeParamId, TypeRef};
        let module = record_witness_module(Instruction::LoadUnit { dst: Reg(0) });
        let mut state = InterpreterState::new(Arc::new(module));
        state.call_stack.push_frame(FunctionId(0), 1, 0, Reg(0)).unwrap();
        state.call_stack.set_generic_witnesses(vec![TypeRef::RecordFieldProjection { owner: TypeId(2048), ordinal: 0 }].into_boxed_slice());
        assert!(matches!(state.resolve_generic_witness(&TypeRef::Generic(TypeParamId(0))), Err(InterpreterError::InvalidBytecode { message, .. }) if message.contains("receiver witness")));
        state.call_stack.set_generic_witnesses(vec![TypeRef::Concrete(TypeId::INT)].into_boxed_slice());
        assert_eq!(state.resolve_generic_witness(&TypeRef::Generic(TypeParamId(0))).unwrap(), TypeRef::Concrete(TypeId::INT));
    }

    fn test_module() -> Arc<VbcModule> {
        Arc::new(VbcModule::new("test".to_string()))
    }

    #[test]
    fn test_state_creation() {
        let module = test_module();
        let state = InterpreterState::new(module);

        assert_eq!(state.module.name, "test");
        assert!(state.call_stack.is_empty());
        assert_eq!(state.registers.top(), 0);
    }

    #[test]
    fn test_config() {
        let module = test_module();
        let config = InterpreterConfig {
            max_stack_depth: 100,
            trace_enabled: true,
            ..Default::default()
        };

        let state = InterpreterState::with_config(module, config.clone());
        assert_eq!(state.config.max_stack_depth, 100);
        assert!(state.config.trace_enabled);
    }

    #[test]
    fn test_load_module() {
        let module1 = test_module();
        let module2 = Arc::new(VbcModule::new("other".to_string()));

        let mut state = InterpreterState::new(module1);
        state.load_module(module2);

        assert!(state.get_module("test").is_some());
        assert!(state.get_module("other").is_some());
        assert!(state.get_module("unknown").is_none());
    }

    #[test]
    fn test_reset() {
        let module = test_module();
        let mut state = InterpreterState::new(module);

        // Push some state
        state
            .call_stack
            .push_frame(FunctionId(0), 16, 0, crate::instruction::Reg(0))
            .unwrap();
        state.registers.push_frame(16);
        state.stats.instructions = 1000;

        // Reset
        state.reset();

        assert!(state.call_stack.is_empty());
        assert_eq!(state.registers.top(), 0);
        assert_eq!(state.stats.instructions, 0);
    }

    // =====================================================================
    // #12 / P3.2 — InterpreterState permission router integration.
    // =====================================================================

    #[test]
    fn test_default_permission_router_is_allow_all() {
        let mut state = InterpreterState::new(test_module());
        // Without an installed policy the router permits every check.
        assert!(!state.permission_router.has_policy());
        assert_eq!(
            state.check_permission(crate::interpreter::permission::PermissionScope::Syscall, 42,),
            crate::interpreter::permission::PermissionDecision::Allow,
        );
    }

    #[test]
    fn test_set_permission_policy_gates_subsequent_checks() {
        use crate::interpreter::permission::{PermissionDecision, PermissionScope};
        let mut state = InterpreterState::new(test_module());
        state.set_permission_policy(|scope, target| match (scope, target) {
            (PermissionScope::Syscall, n) if n >= 100 => PermissionDecision::Deny,
            _ => PermissionDecision::Allow,
        });
        assert_eq!(
            state.check_permission(PermissionScope::Syscall, 42),
            PermissionDecision::Allow
        );
        assert_eq!(
            state.check_permission(PermissionScope::Syscall, 200),
            PermissionDecision::Deny
        );
        // Cached deny short-circuits — policy not reinvoked for repeats.
        for _ in 0..50 {
            assert_eq!(
                state.check_permission(PermissionScope::Syscall, 200),
                PermissionDecision::Deny
            );
        }
        assert_eq!(state.permission_router.stats.policy_invocations, 2);
        assert_eq!(state.permission_router.stats.denials, 51);
    }

    #[test]
    fn test_reset_clears_permission_cache_but_keeps_policy() {
        use crate::interpreter::permission::{PermissionDecision, PermissionScope};
        let mut state = InterpreterState::new(test_module());
        let invocations = std::sync::Arc::new(std::sync::Mutex::new(0u64));
        let inv2 = invocations.clone();
        state.set_permission_policy(move |_, _| {
            *inv2.lock().unwrap() += 1;
            PermissionDecision::Allow
        });
        state.check_permission(PermissionScope::Network, 1);
        state.check_permission(PermissionScope::Network, 1);
        assert_eq!(*invocations.lock().unwrap(), 1);

        state.reset();

        // Policy survives reset; cache is wiped, so a repeat
        // request consults the policy again.
        assert!(state.permission_router.has_policy());
        state.check_permission(PermissionScope::Network, 1);
        assert_eq!(
            *invocations.lock().unwrap(),
            2,
            "reset must invalidate the permission cache"
        );
    }

    #[test]
    fn test_clear_permission_cache_method() {
        use crate::interpreter::permission::{PermissionDecision, PermissionScope};
        let mut state = InterpreterState::new(test_module());
        let invocations = std::sync::Arc::new(std::sync::Mutex::new(0u64));
        let inv2 = invocations.clone();
        state.set_permission_policy(move |_, _| {
            *inv2.lock().unwrap() += 1;
            PermissionDecision::Allow
        });
        state.check_permission(PermissionScope::Memory, 7);
        state.clear_permission_cache();
        state.check_permission(PermissionScope::Memory, 7);
        assert_eq!(*invocations.lock().unwrap(), 2);
    }

    #[test]
    fn test_profiling() {
        let module = test_module();
        let config = InterpreterConfig {
            count_instructions: true,
            ..Default::default()
        };

        let mut state = InterpreterState::with_config(module, config);

        state.record_instruction();
        state.record_instruction();
        state.record_call();
        state.record_return();
        state.record_jump();
        state.record_allocation();

        assert_eq!(state.stats.instructions, 2);
        assert_eq!(state.stats.calls, 1);
        assert_eq!(state.stats.returns, 1);
        assert_eq!(state.stats.jumps, 1);
        assert_eq!(state.stats.allocations, 1);
    }

    #[test]
    fn test_debug_snapshot() {
        let module = test_module();
        let mut state = InterpreterState::new(module);

        state
            .call_stack
            .push_frame(FunctionId(5), 16, 0, crate::instruction::Reg(0))
            .unwrap();

        let snapshot = state.debug_snapshot();
        assert_eq!(snapshot.function, Some(FunctionId(5)));
        assert_eq!(snapshot.stack_depth, 1);
    }

    #[test]
    fn test_pc_operations() {
        let module = test_module();
        let mut state = InterpreterState::new(module);

        state
            .call_stack
            .push_frame(FunctionId(0), 16, 0, crate::instruction::Reg(0))
            .unwrap();

        assert_eq!(state.pc(), 0);

        state.set_pc(100);
        assert_eq!(state.pc(), 100);

        state.advance_pc(10);
        assert_eq!(state.pc(), 110);
    }

    // =========================================================================
    // PrecisionMode Tests
    // =========================================================================

    #[test]
    fn test_precision_mode_default() {
        let mode = PrecisionMode::default();
        assert_eq!(mode.precision, FloatPrecision::Double);
        assert_eq!(mode.rounding_mode, RoundingMode::NearestTiesToEven);
        assert!(mode.allow_denormals);
    }

    #[test]
    fn test_precision_mode_pack_unpack() {
        let mode = PrecisionMode {
            precision: FloatPrecision::Single,
            rounding_mode: RoundingMode::TowardZero,
            allow_denormals: false,
        };

        let packed = mode.pack();
        let unpacked = PrecisionMode::unpack(packed);

        assert_eq!(unpacked.precision, FloatPrecision::Single);
        assert_eq!(unpacked.rounding_mode, RoundingMode::TowardZero);
        assert!(!unpacked.allow_denormals);
    }

    #[test]
    fn test_precision_mode_presets() {
        let fast = PrecisionMode::fast_f32();
        assert_eq!(fast.precision, FloatPrecision::Single);
        assert!(!fast.allow_denormals);

        let precise = PrecisionMode::precise_f64();
        assert_eq!(precise.precision, FloatPrecision::Double);
        assert!(precise.allow_denormals);

        let mixed = PrecisionMode::mixed_precision();
        assert_eq!(mixed.precision, FloatPrecision::Half);
        assert!(!mixed.allow_denormals);
    }

    #[test]
    fn test_rounding_mode_from_u8() {
        assert_eq!(RoundingMode::from_u8(0), RoundingMode::NearestTiesToEven);
        assert_eq!(RoundingMode::from_u8(1), RoundingMode::NearestTiesToAway);
        assert_eq!(RoundingMode::from_u8(2), RoundingMode::TowardPositive);
        assert_eq!(RoundingMode::from_u8(3), RoundingMode::TowardNegative);
        assert_eq!(RoundingMode::from_u8(4), RoundingMode::TowardZero);
        assert_eq!(RoundingMode::from_u8(255), RoundingMode::NearestTiesToEven);
    }

    #[test]
    fn test_float_precision_bits() {
        assert_eq!(FloatPrecision::Half.bits(), 16);
        assert_eq!(FloatPrecision::BFloat16.bits(), 16);
        assert_eq!(FloatPrecision::Single.bits(), 32);
        assert_eq!(FloatPrecision::Double.bits(), 64);
    }

    #[test]
    fn test_context_stack_precision_mode() {
        let mut stack = ContextStack::new();

        // Default mode when none provided
        let default_mode = stack.get_precision_mode();
        assert_eq!(default_mode.precision, FloatPrecision::Double);

        // Provide a custom mode
        let custom_mode = PrecisionMode {
            precision: FloatPrecision::Single,
            rounding_mode: RoundingMode::TowardNegative,
            allow_denormals: false,
        };
        stack.provide_precision_mode(custom_mode, 1);

        // Retrieve the custom mode
        let retrieved = stack.get_precision_mode();
        assert_eq!(retrieved.precision, FloatPrecision::Single);
        assert_eq!(retrieved.rounding_mode, RoundingMode::TowardNegative);
        assert!(!retrieved.allow_denormals);
        assert!(stack.has_precision_mode());

        // End scope - should fall back to default
        stack.end_scope(1);
        let after_scope = stack.get_precision_mode();
        assert_eq!(after_scope.precision, FloatPrecision::Double);
        assert!(!stack.has_precision_mode());
    }

    #[test]
    fn test_nested_precision_modes() {
        let mut stack = ContextStack::new();

        // Outer scope: F32
        let outer_mode = PrecisionMode::new(FloatPrecision::Single);
        stack.provide_precision_mode(outer_mode, 1);

        // Inner scope: F16
        let inner_mode = PrecisionMode::new(FloatPrecision::Half);
        stack.provide_precision_mode(inner_mode, 2);

        // Should get inner mode
        let current = stack.get_precision_mode();
        assert_eq!(current.precision, FloatPrecision::Half);

        // End inner scope
        stack.end_scope(2);

        // Should fall back to outer mode
        let after_inner = stack.get_precision_mode();
        assert_eq!(after_inner.precision, FloatPrecision::Single);

        // End outer scope
        stack.end_scope(1);

        // Should fall back to default
        let after_outer = stack.get_precision_mode();
        assert_eq!(after_outer.precision, FloatPrecision::Double);
    }

    // ========================================================================
    // ComputeDevice Context Tests
    // ========================================================================

    #[test]
    fn test_compute_device_context_default() {
        let stack = ContextStack::new();

        // Default should be CPU (0)
        assert_eq!(stack.get_compute_device(), 0);
        assert!(!stack.has_compute_device());
        assert!(!stack.is_gpu_device());
    }

    #[test]
    fn test_compute_device_context_cpu() {
        let mut stack = ContextStack::new();

        // Provide CPU device explicitly
        stack.provide_compute_device(0x0000, 1);

        assert_eq!(stack.get_compute_device(), 0);
        assert!(stack.has_compute_device());
        assert!(!stack.is_gpu_device());

        // End scope
        stack.end_scope(1);
        assert!(!stack.has_compute_device());
    }

    #[test]
    fn test_compute_device_context_gpu() {
        let mut stack = ContextStack::new();

        // Provide GPU device 0
        stack.provide_compute_device(0x1000, 1);

        assert_eq!(stack.get_compute_device(), 0x1000);
        assert!(stack.has_compute_device());
        assert!(stack.is_gpu_device());

        // End scope
        stack.end_scope(1);
        assert!(!stack.has_compute_device());
        assert!(!stack.is_gpu_device());
    }

    #[test]
    fn test_compute_device_context_gpu_index() {
        let mut stack = ContextStack::new();

        // Provide GPU device 2 (0x1002)
        stack.provide_compute_device(0x1002, 1);

        assert_eq!(stack.get_compute_device(), 0x1002);
        assert!(stack.is_gpu_device());

        // Extract device index (low 12 bits)
        let device_index = stack.get_compute_device() & 0x0FFF;
        assert_eq!(device_index, 2);
    }

    #[test]
    fn test_compute_device_context_nested() {
        let mut stack = ContextStack::new();

        // Outer scope: CPU
        stack.provide_compute_device(0x0000, 1);
        assert!(!stack.is_gpu_device());

        // Inner scope: GPU 0
        stack.provide_compute_device(0x1000, 2);
        assert!(stack.is_gpu_device());
        assert_eq!(stack.get_compute_device(), 0x1000);

        // End inner scope - should fall back to CPU
        stack.end_scope(2);
        assert!(!stack.is_gpu_device());
        assert_eq!(stack.get_compute_device(), 0);

        // End outer scope
        stack.end_scope(1);
        assert!(!stack.has_compute_device());
    }

    // ========================================================================
    // RandomSource Context Tests
    // ========================================================================

    #[test]
    fn test_random_source_context_default() {
        let stack = ContextStack::new();

        // Default seed should be 0
        assert_eq!(stack.get_random_seed(), 0);
        assert!(!stack.has_random_source());
    }

    #[test]
    fn test_random_source_context_seeded() {
        let mut stack = ContextStack::new();

        // Provide a specific seed
        stack.provide_random_source(42, 1);

        assert_eq!(stack.get_random_seed(), 42);
        assert!(stack.has_random_source());

        // End scope
        stack.end_scope(1);
        assert!(!stack.has_random_source());
        assert_eq!(stack.get_random_seed(), 0); // Default
    }

    #[test]
    fn test_random_source_context_key_generation() {
        let mut stack = ContextStack::new();

        // Provide a seed and get the key
        stack.provide_random_source(12345, 1);

        let (high, low) = stack.get_random_key();

        // Key should be deterministic for the same seed
        assert_ne!(high, 0);
        assert_ne!(low, 0);

        // Generate again with same seed - should be identical
        let (high2, low2) = stack.get_random_key();
        assert_eq!(high, high2);
        assert_eq!(low, low2);
    }

    #[test]
    fn test_random_source_context_different_seeds() {
        let mut stack = ContextStack::new();

        // Seed 1
        stack.provide_random_source(100, 1);
        let (high1, low1) = stack.get_random_key();

        // End scope and use different seed
        stack.end_scope(1);
        stack.provide_random_source(200, 1);
        let (high2, low2) = stack.get_random_key();

        // Different seeds should produce different keys
        assert!(high1 != high2 || low1 != low2);
    }

    #[test]
    fn test_random_source_context_nested() {
        let mut stack = ContextStack::new();

        // Outer scope with seed 42
        stack.provide_random_source(42, 1);
        assert_eq!(stack.get_random_seed(), 42);

        // Inner scope with seed 100
        stack.provide_random_source(100, 2);
        assert_eq!(stack.get_random_seed(), 100);

        // End inner scope - should fall back to 42
        stack.end_scope(2);
        assert_eq!(stack.get_random_seed(), 42);

        // End outer scope
        stack.end_scope(1);
        assert_eq!(stack.get_random_seed(), 0); // Default
    }

    #[test]
    fn test_splitmix64_consistency() {
        // Test that splitmix64 produces expected values
        // These are verified against the reference implementation
        let seed = 0u64;
        let result1 = splitmix64(seed);
        let result2 = splitmix64(result1);

        // Results should be non-zero and different
        assert_ne!(result1, 0);
        assert_ne!(result2, 0);
        assert_ne!(result1, result2);

        // Same input should produce same output (deterministic)
        assert_eq!(splitmix64(seed), result1);
    }

    // ========================================================================
    // Work-stealing TaskQueue (T1-I)
    // ========================================================================

    #[test]
    fn test_task_queue_local_is_lifo() {
        // Local worker pops the most recently spawned task first.
        // Rationale: recursive spawn patterns keep the cache hot.
        let mut q = TaskQueue::new();
        let a = q.spawn(FunctionId(1));
        let b = q.spawn(FunctionId(2));
        let c = q.spawn(FunctionId(3));
        assert_eq!(q.ready_len(), 3);
        assert_eq!(q.next_ready(), Some(c));
        assert_eq!(q.next_ready(), Some(b));
        assert_eq!(q.next_ready(), Some(a));
        assert_eq!(q.next_ready(), None);
    }

    #[test]
    fn test_task_queue_steal_is_fifo() {
        // A foreign worker stealing takes the OLDEST task first so it
        // doesn't contend with the owner's LIFO pops.
        let mut q = TaskQueue::new();
        let a = q.spawn(FunctionId(1));
        let b = q.spawn(FunctionId(2));
        let c = q.spawn(FunctionId(3));
        assert_eq!(q.steal_ready(), Some(a));
        assert_eq!(q.steal_ready(), Some(b));
        assert_eq!(q.steal_ready(), Some(c));
        assert_eq!(q.steal_ready(), None);
    }

    #[test]
    fn test_task_queue_mixed_local_and_steal() {
        // Local pops from back, remote steals from front — they do not
        // collide on the same task even when the deque holds several.
        let mut q = TaskQueue::new();
        let a = q.spawn(FunctionId(1));
        let b = q.spawn(FunctionId(2));
        let c = q.spawn(FunctionId(3));
        let d = q.spawn(FunctionId(4));

        // Owner takes the newest (d), thief takes the oldest (a).
        assert_eq!(q.next_ready(), Some(d));
        assert_eq!(q.steal_ready(), Some(a));
        // Owner takes c, thief takes b — zero overlap.
        assert_eq!(q.next_ready(), Some(c));
        assert_eq!(q.steal_ready(), Some(b));
        assert!(q.next_ready().is_none());
        assert!(q.steal_ready().is_none());
    }

    #[test]
    fn test_task_queue_skips_cancelled_on_both_ends() {
        // Tasks whose status drifted away from Pending between enqueue
        // and pop/steal must be skipped so a cancelled task never runs.
        let mut q = TaskQueue::new();
        let a = q.spawn(FunctionId(1));
        let b = q.spawn(FunctionId(2));
        let c = q.spawn(FunctionId(3));
        q.fail(b); // middle task failed
        assert_eq!(q.next_ready(), Some(c)); // back, still pending
        assert_eq!(q.next_ready(), Some(a)); // skips b, yields a
        assert_eq!(q.next_ready(), None);
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/image.rs"]
mod image_tests;

#[cfg(test)]
#[path = "../../tests/interpreter/transient_handlers.rs"]
mod transient_handlers;

#[cfg(test)]
#[path = "../../tests/interpreter/word_results.rs"]
mod word_results;

#[cfg(test)]
#[path = "../../tests/interpreter/repeated_divi.rs"]
mod repeated_divi;
