//! Industrial-grade JIT Engine for MLIR-based code execution.
//!
//! Provides comprehensive JIT compilation and execution with:
//!
//! - Type-safe function calling via generic traits
//! - Packed calling convention support (MLIR standard)
//! - External symbol registration with symbol resolver integration
//! - Compilation caching and statistics
//! - Callback mechanism for JIT → Rust interop
//! - Multi-threaded support
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────────────────────────────────────────────────────────────────┐
//! │ JIT Execution Pipeline │
//! └─────────────────────────────────────────────────────────────────────────────┘
//!
//!  MLIR Module (lowered to LLVM dialect)
//!  │
//!  ▼
//! ┌─────────────────┐
//! │ JitCompiler │ Optimization + Code generation
//! │ │ (melior ExecutionEngine)
//! └────────┬────────┘
//!  │
//!  ▼
//! ┌─────────────────┐ ┌─────────────────┐ ┌─────────────────┐
//! │ Symbol Linker │───▶│ JIT Cache │───▶│ Code Memory │
//! │ (SymbolResolver)│ │ (compiled fn) │ │ (executable) │
//! └─────────────────┘ └─────────────────┘ └─────────────────┘
//!  │
//!  ▼
//!  ┌─────────────────┐
//!  │ TypedCaller │ Type-safe invocation
//!  │ (JitCallable) │
//!  └─────────────────┘
//! ```
//!
//! # Example
//!
//! ```rust,ignore
//! use crate::mlir::jit::{JitEngine, JitConfig};
//!
//! // Create JIT with optimization level 2
//! let config = JitConfig::new().optimization_level(2);
//! let engine = JitEngine::compile(&module, config)?;
//!
//! // Type-safe function call
//! let result: i64 = engine.call("add", (1i64, 2i64))?;
//! assert_eq!(result, 3);
//!
//! // The C wrapper consumes addressable input slots, then the result.
//! let (mut a, mut b, mut result) = (1i64, 2i64, 0i64);
//! let mut slots = [
//!     std::ptr::from_mut(&mut a).cast(),
//!     std::ptr::from_mut(&mut b).cast(),
//!     std::ptr::from_mut(&mut result).cast(),
//! ];
//! unsafe { engine.invoke_packed("add", &mut slots)?; }
//! ```

use crate::mlir::error::{MlirError, Result};
use crate::mlir::jit::symbol_resolver::SymbolResolver;
use dashmap::DashMap;
use serde::{Deserialize, Serialize};
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use verum_common::{List, Map, Text};
use verum_mlir::ir::Module;
use verum_mlir::{
    ExecutionEngine, PackedSignature, PackedType, ir::operation::OperationLike, packed_signatures,
};

/// Process-wide reference instant for `object_dump_dir` filename
/// timestamps. We use a relative-to-process-start nanosecond
/// counter rather than wall-clock so dumps are reproducible
/// within a single run and don't depend on system time skew.
static JIT_DUMP_EPOCH: std::sync::OnceLock<instant::Instant> = std::sync::OnceLock::new();

fn jit_dump_epoch() -> &'static instant::Instant {
    JIT_DUMP_EPOCH.get_or_init(instant::Instant::now)
}

// ============================================================================
// JIT Configuration
// ============================================================================

/// Configuration for JIT compilation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JitConfig {
    /// Optimization level (0-3).
    pub optimization_level: usize,

    /// Enable object file caching.
    pub enable_object_cache: bool,

    /// Shared library paths for symbol resolution.
    pub shared_library_paths: Vec<String>,

    /// Enable verbose output.
    pub verbose: bool,

    /// Enable debug info.
    pub enable_debug_info: bool,

    /// Maximum number of cached compilations.
    pub max_cache_size: usize,

    /// Enable multi-threading in LLVM.
    pub enable_multithreading: bool,

    /// Object dump directory (for debugging).
    pub object_dump_dir: Option<String>,
}

impl JitConfig {
    /// Create new default configuration.
    pub fn new() -> Self {
        Self {
            optimization_level: 2,
            enable_object_cache: true,
            shared_library_paths: Vec::new(),
            verbose: false,
            enable_debug_info: false,
            max_cache_size: 1024,
            enable_multithreading: true,
            object_dump_dir: None,
        }
    }

    /// Builder: set optimization level.
    pub fn optimization_level(mut self, level: usize) -> Self {
        self.optimization_level = level;
        self
    }

    /// Builder: enable object caching.
    pub fn enable_object_cache(mut self, enable: bool) -> Self {
        self.enable_object_cache = enable;
        self
    }

    /// Builder: add shared library path.
    pub fn add_shared_library(mut self, path: impl Into<String>) -> Self {
        self.shared_library_paths.push(path.into());
        self
    }

    /// Builder: set verbose mode.
    pub fn verbose(mut self, verbose: bool) -> Self {
        self.verbose = verbose;
        self
    }

    /// Builder: enable debug info.
    pub fn enable_debug_info(mut self, enable: bool) -> Self {
        self.enable_debug_info = enable;
        self
    }

    /// Builder: set max cache size.
    pub fn max_cache_size(mut self, size: usize) -> Self {
        self.max_cache_size = size;
        self
    }

    /// Builder: set object dump directory.
    pub fn object_dump_dir(mut self, dir: impl Into<String>) -> Self {
        self.object_dump_dir = Some(dir.into());
        self
    }

    /// Create a development configuration (debug, verbose).
    pub fn development() -> Self {
        Self::new()
            .optimization_level(0)
            .verbose(true)
            .enable_debug_info(true)
    }

    /// Create a production configuration (optimized, no debug).
    pub fn production() -> Self {
        Self::new()
            .optimization_level(3)
            .verbose(false)
            .enable_debug_info(false)
    }

    // Legacy builder methods for backwards compatibility
    /// Set optimization level (legacy).
    pub fn with_optimization_level(self, level: usize) -> Self {
        self.optimization_level(level)
    }

    /// Add shared library (legacy).
    pub fn with_shared_library(mut self, path: impl Into<String>) -> Self {
        self.shared_library_paths.push(path.into());
        self
    }

    /// Enable object cache (legacy).
    pub fn with_object_cache(self, enable: bool) -> Self {
        self.enable_object_cache(enable)
    }

    /// Set verbose mode (legacy).
    pub fn with_verbose(self, verbose: bool) -> Self {
        self.verbose(verbose)
    }
}

impl Default for JitConfig {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// JIT Statistics
// ============================================================================

/// Comprehensive JIT statistics.
#[derive(Debug, Default)]
pub struct JitStats {
    /// Number of successful compilations.
    pub compilations: AtomicU64,

    /// Number of function calls.
    pub invocations: AtomicU64,

    /// Number of cache hits.
    pub cache_hits: AtomicU64,

    /// Number of cache misses.
    pub cache_misses: AtomicU64,

    /// Number of symbol resolutions.
    pub symbol_resolutions: AtomicU64,

    /// Number of callback invocations.
    pub callback_invocations: AtomicU64,

    /// Total compilation time (microseconds).
    pub total_compilation_time_us: AtomicU64,

    /// Total invocation time (microseconds).
    pub total_invocation_time_us: AtomicU64,

    /// Number of errors.
    pub errors: AtomicU64,

    // Legacy fields for backwards compatibility
    /// Number of functions compiled (legacy).
    pub functions_compiled: AtomicU64,

    /// Number of function calls (legacy).
    pub function_calls: AtomicU64,
}

impl JitStats {
    /// Create new statistics.
    pub fn new() -> Self {
        Self::default()
    }

    /// Get average compilation time in microseconds.
    pub fn avg_compilation_time_us(&self) -> f64 {
        let compilations = self.compilations.load(Ordering::Relaxed);
        if compilations == 0 {
            0.0
        } else {
            self.total_compilation_time_us.load(Ordering::Relaxed) as f64 / compilations as f64
        }
    }

    /// Get average invocation time in microseconds.
    pub fn avg_invocation_time_us(&self) -> f64 {
        let invocations = self.invocations.load(Ordering::Relaxed);
        if invocations == 0 {
            0.0
        } else {
            self.total_invocation_time_us.load(Ordering::Relaxed) as f64 / invocations as f64
        }
    }

    /// Get cache hit rate.
    pub fn cache_hit_rate(&self) -> f64 {
        let total =
            self.cache_hits.load(Ordering::Relaxed) + self.cache_misses.load(Ordering::Relaxed);
        if total == 0 {
            0.0
        } else {
            self.cache_hits.load(Ordering::Relaxed) as f64 / total as f64
        }
    }

    /// Generate summary report.
    pub fn summary(&self) -> JitStatsSummary {
        JitStatsSummary {
            compilations: self.compilations.load(Ordering::Relaxed),
            invocations: self.invocations.load(Ordering::Relaxed),
            cache_hit_rate: self.cache_hit_rate(),
            avg_compilation_time_us: self.avg_compilation_time_us(),
            avg_invocation_time_us: self.avg_invocation_time_us(),
            errors: self.errors.load(Ordering::Relaxed),
        }
    }
}

/// Summary of JIT statistics.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JitStatsSummary {
    pub compilations: u64,
    pub invocations: u64,
    pub cache_hit_rate: f64,
    pub avg_compilation_time_us: f64,
    pub avg_invocation_time_us: f64,
    pub errors: u64,
}

// ============================================================================
// Type-Safe Calling Traits
// ============================================================================

/// A single input slot in an LLVM packed wrapper.
///
/// # Safety
///
/// The pointer must refer to a live value of the declared type, aligned for
/// native access until the end of the call.
pub unsafe trait JitArg: Sized {
    const ABI: PackedType;

    fn as_ptr(&self) -> *const () {
        std::ptr::from_ref(self).cast()
    }
}

/// Storage into which a packed wrapper writes its single result.
///
/// # Safety
///
/// Storage must have the declared ABI and all output bit patterns must be
/// valid. Void has no output slot.
pub unsafe trait JitReturn: Sized {
    type Storage: Default;
    const ABI: Option<PackedType>;
    fn finish(value: Self::Storage) -> Self;
}

// SAFETY: a void function neither receives nor writes an output pointer.
unsafe impl JitReturn for () {
    type Storage = ();
    const ABI: Option<PackedType> = None;
    fn finish(_: ()) {}
}

macro_rules! scalar_slots {
    ($($ty:ty => $shape:expr),+ $(,)?) => {$(
        // SAFETY: these Rust scalar types have the exact listed native widths.
        unsafe impl JitArg for $ty {
            const ABI: PackedType = $shape;
        }

        // SAFETY: every bit pattern of each listed scalar type is valid.
        unsafe impl JitReturn for $ty {
            type Storage = Self;
            const ABI: Option<PackedType> = Some($shape);
            fn finish(value: Self) -> Self { value }
        }
    )+};
}

scalar_slots!(
    i8 => PackedType::Integer(8), u8 => PackedType::Integer(8),
    i16 => PackedType::Integer(16), u16 => PackedType::Integer(16),
    i32 => PackedType::Integer(32), u32 => PackedType::Integer(32),
    i64 => PackedType::Integer(64), u64 => PackedType::Integer(64),
    isize => PackedType::Integer(isize::BITS), usize => PackedType::Integer(usize::BITS),
    f32 => PackedType::F32, f64 => PackedType::F64,
);

// SAFETY: bool inputs are canonical zero or one. For the output, read the
// low bit of a byte so we never expose an invalid Rust bool.
unsafe impl JitArg for bool {
    const ABI: PackedType = PackedType::Integer(1);
}

// SAFETY: LLVM stores an i1 in a byte. Every bit pattern of u8 is valid.
unsafe impl JitReturn for bool {
    type Storage = u8;
    const ABI: Option<PackedType> = Some(PackedType::Integer(1));
    fn finish(value: u8) -> Self {
        value & 1 != 0
    }
}

macro_rules! pointer_slots {
    ($ptr:ty) => {
        // SAFETY: the input slot points to the pointer value itself.
        unsafe impl<T> JitArg for $ptr {
            const ABI: PackedType = PackedType::Pointer;
        }
        // SAFETY: storage is a single thin host pointer.
        unsafe impl<T> JitReturn for $ptr {
            type Storage = Self;
            const ABI: Option<PackedType> = Some(PackedType::Pointer);
            fn finish(value: Self) -> Self {
                value
            }
        }
    };
}

pointer_slots!(*const T);
pointer_slots!(*mut T);

/// Tuple of fixed, native input slots.
///
/// # Safety
///
/// The order and types of `pack` must agree with `TYPES`. Each input slot
/// must remain readable for the full lifetime of the borrowed tuple.
pub unsafe trait JitArgs {
    const TYPES: &'static [PackedType];
    fn pack(&self) -> List<*mut ()>;
    fn len(&self) -> usize {
        Self::TYPES.len()
    }
    fn is_empty(&self) -> bool {
        Self::TYPES.is_empty()
    }
}

// SAFETY: the empty tuple contributes no input slots.
unsafe impl JitArgs for () {
    const TYPES: &'static [PackedType] = &[];
    fn pack(&self) -> List<*mut ()> {
        List::new()
    }
}

macro_rules! impl_jit_args_tuple {
    ($(($($T:ident),+)),*) => {
        $(
            // SAFETY: the same tuple expansion supplies the ABI and the
            // borrowed pointers in source order.
            unsafe impl<$($T: JitArg),+> JitArgs for ($($T,)+) {
                const TYPES: &'static [PackedType] = &[$($T::ABI),+];
                #[allow(non_snake_case)]
                fn pack(&self) -> List<*mut ()> {
                    let ($($T,)+) = self;
                    let mut packed = List::with_capacity(Self::TYPES.len() + 1);
                    $(packed.push(JitArg::as_ptr($T).cast_mut());)+
                    packed
                }
            }
        )*
    };
}

impl_jit_args_tuple!(
    (A),
    (A, B),
    (A, B, C),
    (A, B, C, D),
    (A, B, C, D, E),
    (A, B, C, D, E, F),
    (A, B, C, D, E, F, G),
    (A, B, C, D, E, F, G, H)
);

// ============================================================================
// Callback System
// ============================================================================

/// Type for callback functions that can be called from JIT code.
pub type JitCallback = Box<dyn Fn(&[*mut ()]) -> *mut () + Send + Sync>;

/// Callback registry for JIT → Rust interop.
pub struct CallbackRegistry {
    callbacks: DashMap<Text, JitCallback>,
    stats: Arc<JitStats>,
}

impl CallbackRegistry {
    /// Create new callback registry.
    pub fn new(stats: Arc<JitStats>) -> Self {
        Self {
            callbacks: DashMap::new(),
            stats,
        }
    }

    /// Register a callback.
    pub fn register<F>(&self, name: impl Into<Text>, callback: F)
    where
        F: Fn(&[*mut ()]) -> *mut () + Send + Sync + 'static,
    {
        self.callbacks.insert(name.into(), Box::new(callback));
    }

    /// Invoke a callback.
    pub fn invoke(&self, name: &str, args: &[*mut ()]) -> Result<*mut ()> {
        self.stats
            .callback_invocations
            .fetch_add(1, Ordering::Relaxed);

        self.callbacks
            .get(&Text::from(name))
            .map(|cb| cb(args))
            .ok_or_else(|| MlirError::JitCallbackError {
                message: Text::from(format!("Callback not found: {}", name)),
            })
    }

    /// Check if callback exists.
    pub fn contains(&self, name: &str) -> bool {
        self.callbacks.contains_key(&Text::from(name))
    }

    /// Get all registered callback names.
    pub fn names(&self) -> Vec<Text> {
        self.callbacks.iter().map(|e| e.key().clone()).collect()
    }
}

// ============================================================================
// Compiled Function Handle
// ============================================================================

/// Handle to a compiled JIT function.
pub struct CompiledFunction {
    /// Function name.
    pub name: Text,

    /// Function address.
    pub address: *mut (),

    /// ABI of the C interface when the module exports one.
    pub signature: Option<PackedSignature>,

    /// Compilation timestamp.
    pub compiled_at: instant::Instant,

    /// Number of invocations.
    pub invocations: AtomicU64,
}

// ============================================================================
// JIT Engine
// ============================================================================

/// JIT engine for a trusted, lowered MLIR module.
///
/// Provides:
/// - Type-safe function calling
/// - External symbol resolution
/// - Callback mechanism
/// - Compilation caching
/// - Comprehensive statistics
pub struct JitEngine {
    /// MLIR execution engine.
    engine: ExecutionEngine,

    /// Lowered C signatures, captured once before the MLIR module is released.
    signatures: Map<Text, PackedSignature>,

    /// Configuration.
    config: JitConfig,

    /// Symbol resolver for external symbols.
    symbol_resolver: Arc<SymbolResolver>,

    /// Callback registry.
    callbacks: CallbackRegistry,

    /// Compiled function cache.
    function_cache: DashMap<Text, Arc<CompiledFunction>>,

    /// Statistics.
    stats: Arc<JitStats>,

    /// Registered external symbols.
    registered_symbols: DashMap<Text, *mut ()>,
}

// The MLIR object cache mutates during materialization. Do not promise
// cross-thread safety for native handles through unsafe Send/Sync impls.
impl JitEngine {
    /// Create a new JIT engine from an MLIR module (legacy constructor).
    pub fn new(module: &Module<'_>, config: JitConfig) -> Result<Self> {
        Self::compile(module, config)
    }

    /// Compile a module and create a JIT engine.
    pub fn compile(module: &Module<'_>, config: JitConfig) -> Result<Self> {
        let start = instant::Instant::now();

        // Honour `JitConfig.object_dump_dir`: when configured,
        // dump the MLIR module IR to disk before lowering.
        // Useful for debugging the optimizer / lowering pipeline
        // — the dumped text reflects exactly what's about to feed
        // the LLVM ExecutionEngine. Failure to create the file or
        // write to it is logged and ignored: we don't fail the
        // compile because debug-output went sideways. Without
        // this gate the field was inert.
        if let Some(dump_dir) = config.object_dump_dir.as_deref() {
            let dump_path = std::path::Path::new(dump_dir);
            if let Err(e) = std::fs::create_dir_all(dump_path) {
                tracing::warn!(
                    "JitConfig.object_dump_dir = {:?}: failed to create directory: {}",
                    dump_dir,
                    e
                );
            } else {
                let ts_ns = instant::Instant::now()
                    .duration_since(*jit_dump_epoch())
                    .as_nanos();
                let file_name = format!("verum_jit_module_{}.mlir", ts_ns);
                let target = dump_path.join(file_name);
                let ir_text = format!("{}", module.as_operation());
                if let Err(e) = std::fs::write(&target, ir_text.as_bytes()) {
                    tracing::warn!(
                        "JitConfig.object_dump_dir = {:?}: failed to write {}: {}",
                        dump_dir,
                        target.display(),
                        e
                    );
                } else if config.verbose {
                    tracing::info!("JIT module dumped to {}", target.display());
                }
            }
        }

        // Prepare shared library paths
        let lib_paths: Vec<&str> = config
            .shared_library_paths
            .iter()
            .map(|s| s.as_str())
            .collect();

        if config.enable_debug_info || !config.enable_multithreading {
            tracing::warn!(
                "MLIR ExecutionEngine does not expose debug-info generation or thread-count controls. Existing debug metadata is passed through."
            );
        }

        if !module.as_operation().verify() {
            return Err(MlirError::verification(
                "MLIR verification failed before JIT compilation",
            ));
        }
        let signatures = packed_signatures(module)
            .map_err(|e| Self::invocation_error("JIT interface discovery", e.to_string()))?
            .into_iter()
            .map(|(name, signature)| (Text::from(name), signature))
            .collect();
        let engine = ExecutionEngine::new(
            module,
            config.optimization_level,
            &lib_paths,
            config.enable_object_cache,
            false,
        )
        .map_err(|e| Self::invocation_error("JIT compilation", e.to_string()))?;

        let stats = Arc::new(JitStats::new());
        let symbol_resolver = Arc::new(SymbolResolver::new().with_verbose(config.verbose));

        let jit_engine = Self {
            engine,
            signatures,
            config,
            symbol_resolver,
            callbacks: CallbackRegistry::new(stats.clone()),
            function_cache: DashMap::new(),
            stats: stats.clone(),
            registered_symbols: DashMap::new(),
        };

        // Record compilation time
        let elapsed = start.elapsed();
        stats
            .total_compilation_time_us
            .fetch_add(elapsed.as_micros() as u64, Ordering::Relaxed);
        stats.compilations.fetch_add(1, Ordering::Relaxed);

        if jit_engine.config.verbose {
            tracing::info!("JIT engine created in {:?}", elapsed);
        }

        Ok(jit_engine)
    }

    /// Get the symbol resolver.
    pub fn symbol_resolver(&self) -> &SymbolResolver {
        &self.symbol_resolver
    }

    /// Get the callback registry.
    pub fn callbacks(&self) -> &CallbackRegistry {
        &self.callbacks
    }

    /// Get statistics.
    pub fn stats(&self) -> &JitStats {
        &self.stats
    }

    /// Register one external symbol. Repeating the same registration is idempotent.
    ///
    /// # Safety
    ///
    /// The pointer must have the declared native ABI and remain callable
    /// throughout the lifetime of the compiled code.
    pub unsafe fn register_symbol(&self, name: &str, ptr: *mut ()) -> Result<()> {
        if name.is_empty() || name.contains('\0') || ptr.is_null() {
            return Err(self.call_error(name, "invalid JIT symbol name or address"));
        }
        if let Some(old) = self.registered_symbols.get(name) {
            return if *old == ptr {
                Ok(())
            } else {
                Err(self.call_error(name, "different address already registered"))
            };
        }
        // SAFETY: the caller guarantees address validity and ABI.
        unsafe { self.engine.register_symbol(name, ptr) };
        self.registered_symbols.insert(Text::from(name), ptr);
        self.stats
            .symbol_resolutions
            .fetch_add(1, Ordering::Relaxed);
        Ok(())
    }

    /// Register all symbols from the active resolver.
    pub fn register_stdlib(&self) -> Result<()> {
        self.register_symbols_from_resolver().map(|_| ())
    }

    pub fn register_symbols_from_resolver(&self) -> Result<usize> {
        let symbols = self.symbol_resolver.stdlib_symbols();
        let count = symbols.len();
        for (name, ptr) in symbols {
            // SAFETY: the resolver owns the loaded libraries for this engine.
            unsafe {
                self.register_symbol(name.as_str(), ptr)?;
            }
        }
        Ok(count)
    }

    /// Load and register verum_std symbols.
    pub fn load_verum_std(&self) -> Result<usize> {
        self.symbol_resolver.load_verum_std()?;
        let _count = self.symbol_resolver.preload_stdlib_symbols()?;
        self.register_symbols_from_resolver()
    }

    /// Look up a symbol address.
    pub fn lookup(&self, name: &str) -> Option<*mut ()> {
        let ptr = self.engine.lookup(name);
        if ptr.is_null() {
            // Try registered symbols
            self.registered_symbols.get(&Text::from(name)).map(|r| *r)
        } else {
            Some(ptr)
        }
    }

    /// Only local, defined, non-variadic LLVM functions with a packed
    /// interface qualify. Raw process symbols have no such authority.
    pub fn has_packed_interface(&self, name: &str) -> bool {
        self.signatures.get_borrowed(name).is_some()
    }

    /// Call an exported C interface with a checked scalar tuple.
    ///
    /// As with any native code, callers must use a trusted module.
    pub fn call<Args: JitArgs, Ret: JitReturn>(&self, name: &str, args: Args) -> Result<Ret> {
        self.invoke_checked(name, args.pack(), Args::TYPES.iter().copied())
    }

    pub fn call_void_safe<Args: JitArgs>(&self, name: &str, args: Args) -> Result<()> {
        self.call(name, args)
    }

    fn invoke_checked<Ret: JitReturn>(
        &self,
        name: &str,
        mut slots: List<*mut ()>,
        kinds: impl Iterator<Item = PackedType> + Clone,
    ) -> Result<Ret> {
        let expected = self.signature(name)?;
        if expected.result != Ret::ABI
            || expected.parameters.len() != slots.len()
            || !expected.parameters.iter().copied().eq(kinds.clone())
        {
            return Err(self.call_error(
                name,
                format!(
                    "packed signature mismatch. Expected {:?} -> {:?}, received {:?} -> {:?}",
                    expected.parameters,
                    expected.result,
                    kinds.collect::<List<_>>(),
                    Ret::ABI,
                ),
            ));
        }
        let mut result = Ret::Storage::default();
        // MLIR's packed wrapper loads arguments at [0, n). A non-void
        // result is stored at n. Void wrappers never inspect slot n.
        if Ret::ABI.is_some() {
            slots.push(std::ptr::from_mut(&mut result).cast());
        }
        // SAFETY: the declarations match the lowered fixed C interface.
        // The input borrow and separate result storage span this call.
        unsafe { self.invoke_packed(name, slots.as_mut_slice())? };
        Ok(Ret::finish(result))
    }

    fn signature(&self, name: &str) -> Result<&PackedSignature> {
        self.signatures.get_borrowed(name).ok_or_else(|| self.call_error(
            name, "missing fixed LLVM C interface. Lower with llvm.emit_c_interface before JIT compilation",
        ))
    }

    fn call_error(&self, name: &str, message: impl Into<Text>) -> MlirError {
        self.stats.errors.fetch_add(1, Ordering::Relaxed);
        Self::invocation_error(name, message)
    }

    fn invocation_error(name: &str, message: impl Into<Text>) -> MlirError {
        MlirError::JitInvocationError {
            function: name.into(),
            message: message.into(),
        }
    }

    /// Invoke a lowered non-variadic C interface directly.
    ///
    /// # Safety
    ///
    /// Each pointer must have the exact layout expected by the function.
    /// A non-void result occupies the final writable slot.
    pub unsafe fn invoke_packed(&self, name: &str, args: &mut [*mut ()]) -> Result<()> {
        let signature = self.signature(name)?;
        let count = signature.parameters.len() + usize::from(signature.result.is_some());
        if args.len() != count || args.iter().any(|slot| slot.is_null()) {
            return Err(self.call_error(
                name,
                format!("expected {count} non-null packed slots, got {}", args.len(),),
            ));
        }
        let start = instant::Instant::now();
        // SAFETY: the caller guarantees each slot's layout and lifetime.
        unsafe { self.engine.invoke_packed(name, args) }
            .map_err(|error| self.call_error(name, error.to_string()))?;
        self.stats.invocations.fetch_add(1, Ordering::Relaxed);
        self.stats.function_calls.fetch_add(1, Ordering::Relaxed);
        self.stats
            .total_invocation_time_us
            .fetch_add(start.elapsed().as_micros() as u64, Ordering::Relaxed);
        Ok(())
    }

    fn call_slice<T: JitArg + JitReturn>(&self, name: &str, args: &[T]) -> Result<T> {
        let mut slots = List::with_capacity(args.len() + 1);
        for value in args {
            slots.push(JitArg::as_ptr(value).cast_mut());
        }
        self.invoke_checked(
            name,
            slots,
            std::iter::repeat_n(<T as JitArg>::ABI, args.len()),
        )
    }

    pub fn call_i64(&self, name: &str, args: &[i64]) -> Result<i64> {
        self.call_slice(name, args)
    }

    pub fn call_i32(&self, name: &str, args: &[i32]) -> Result<i32> {
        self.call_slice(name, args)
    }

    pub fn call_f64(&self, name: &str, args: &[f64]) -> Result<f64> {
        self.call_slice(name, args)
    }

    /// Call a function with no arguments and no result.
    ///
    /// # Safety
    ///
    /// The native function must be safe to execute.
    pub unsafe fn call_void(&self, name: &str) -> Result<()> {
        self.call_void_safe(name, ())
    }

    /// Supply pointer values. The packed ABI receives their slot addresses.
    ///
    /// # Safety
    ///
    /// All pointers must satisfy the native function's access requirements.
    pub unsafe fn call_ptr(&self, name: &str, args: &[*mut ()]) -> Result<*mut ()> {
        self.call_slice(name, args)
    }

    /// Materialize the cache into a private path, parse it, then publish it.
    pub fn dump_to_object_file(&self, path: impl AsRef<Path>) -> Result<()> {
        let path = path.as_ref();
        let error = |reason: &str| {
            Self::invocation_error(
                "object dump",
                format!("cannot dump MLIR object to {}: {reason}", path.display()),
            )
        };
        if !self.config.enable_object_cache {
            return Err(error("object cache is disabled"));
        }
        if !self.signatures.iter().any(|(name, _)| {
            !self
                .engine
                .lookup_packed(&format!("_mlir_ciface_{name}"))
                .is_null()
        }) {
            return Err(error("no compiled C interface"));
        }
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let directory = tempfile::tempdir_in(parent)?;
        let object = directory.path().join("module.o");
        let output = object
            .to_str()
            .ok_or_else(|| error("directory is not valid UTF-8"))?;
        // SAFETY: an enabled cache has been populated by lookup_packed and
        // the private file does not yet exist. The C API cannot report errors.
        unsafe { self.engine.dump_to_object_file_unchecked(output) };
        {
            // Release the file mapping before rename, including on Windows.
            let buffer = verum_llvm::memory_buffer::MemoryBuffer::create_from_file(&object)
                .map_err(|reason| error(&format!("cannot read object: {reason}")))?;
            if buffer.get_size() == 0 {
                return Err(error("empty object"));
            }
            let parsed = buffer
                .create_object_file()
                .map_err(|reason| error(&format!("invalid LLVM object: {reason}")))?;
            let has_code = parsed
                .has_native_text()
                .map_err(|reason| error(&format!("invalid native object: {reason}")))?;
            if !has_code {
                return Err(error("expected a relocatable object with nonempty code"));
            }
        }
        if path.symlink_metadata().is_ok_and(|m| !m.is_file()) {
            return Err(error("output is not a regular file"));
        }
        std::fs::rename(object, path)?;
        Ok(())
    }

    /// Return the known C interfaces and explicitly registered symbols.
    pub fn functions(&self) -> Vec<Text> {
        let mut names: Vec<_> = self
            .signatures
            .iter()
            .map(|(name, _)| name.clone())
            .chain(
                self.registered_symbols
                    .iter()
                    .map(|entry| entry.key().clone()),
            )
            .collect();
        names.sort_unstable();
        names.dedup();
        names
    }

    /// Check if a function is available.
    pub fn has_function(&self, name: &str) -> bool {
        self.lookup(name).is_some()
    }

    /// Get compiled function info.
    pub fn get_function(&self, name: &str) -> Option<Arc<CompiledFunction>> {
        // Check cache first
        if let Some(func) = self.function_cache.get(&Text::from(name)) {
            self.stats.cache_hits.fetch_add(1, Ordering::Relaxed);
            return Some(func.clone());
        }

        self.stats.cache_misses.fetch_add(1, Ordering::Relaxed);

        // Try to find the function
        if let Some(addr) = self.lookup(name) {
            let func = Arc::new(CompiledFunction {
                name: Text::from(name),
                address: addr,
                signature: self.signatures.get_borrowed(name).cloned(),
                compiled_at: instant::Instant::now(),
                invocations: AtomicU64::new(0),
            });

            // Honour `JitConfig.max_cache_size`: when the cache
            // would exceed the configured cap, evict the oldest
            // entry by `compiled_at` to make room. The bound is a
            // soft cap (DashMap's per-shard locking means the
            // size check + insert is not strictly atomic), but
            // long-running sessions stay well below the
            // documented ceiling instead of growing unboundedly.
            // Without this gate the field was inert.
            if self.function_cache.len() >= self.config.max_cache_size
                && self.config.max_cache_size > 0
            {
                if let Some(oldest_key) = self
                    .function_cache
                    .iter()
                    .min_by_key(|entry| entry.value().compiled_at)
                    .map(|entry| entry.key().clone())
                {
                    self.function_cache.remove(&oldest_key);
                }
            }
            self.function_cache.insert(Text::from(name), func.clone());
            Some(func)
        } else {
            None
        }
    }

    /// Clear function cache.
    pub fn clear_cache(&self) {
        self.function_cache.clear();
    }

    /// Get configuration.
    pub fn config(&self) -> &JitConfig {
        &self.config
    }
}

// ============================================================================
// JIT Compiler (High-Level Interface)
// ============================================================================

/// High-level JIT compiler interface.
///
/// Provides a builder pattern for configuring and creating JIT engines.
pub struct JitCompiler {
    config: JitConfig,
    symbol_resolver: Option<Arc<SymbolResolver>>,
    preload_stdlib: bool,
}

impl JitCompiler {
    /// Create new JIT compiler.
    pub fn new() -> Self {
        Self {
            config: JitConfig::new(),
            symbol_resolver: None,
            preload_stdlib: true,
        }
    }

    /// Set configuration.
    pub fn config(mut self, config: JitConfig) -> Self {
        self.config = config;
        self
    }

    /// Set optimization level.
    pub fn optimization_level(mut self, level: usize) -> Self {
        self.config.optimization_level = level;
        self
    }

    /// Enable verbose output.
    pub fn verbose(mut self, verbose: bool) -> Self {
        self.config.verbose = verbose;
        self
    }

    /// Set custom symbol resolver.
    pub fn symbol_resolver(mut self, resolver: Arc<SymbolResolver>) -> Self {
        self.symbol_resolver = Some(resolver);
        self
    }

    /// Enable/disable stdlib preloading.
    pub fn preload_stdlib(mut self, preload: bool) -> Self {
        self.preload_stdlib = preload;
        self
    }

    /// Add shared library path.
    pub fn add_shared_library(mut self, path: impl Into<String>) -> Self {
        self.config.shared_library_paths.push(path.into());
        self
    }

    /// Compile a module.
    pub fn compile(self, module: &Module<'_>) -> Result<JitEngine> {
        let mut engine = JitEngine::compile(module, self.config)?;

        // If custom resolver provided, use it
        if let Some(resolver) = self.symbol_resolver {
            engine.symbol_resolver = resolver;
        }

        // Preload stdlib if requested
        if self.preload_stdlib {
            // Try to load but don't fail if not found
            let _ = engine.load_verum_std();
        }

        Ok(engine)
    }
}

impl Default for JitCompiler {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_jit_config_default() {
        let config = JitConfig::new();
        assert_eq!(config.optimization_level, 2);
        assert!(config.enable_object_cache);
        assert!(!config.verbose);
    }

    #[test]
    fn test_jit_config_builder() {
        let config = JitConfig::new()
            .optimization_level(3)
            .verbose(true)
            .add_shared_library("test.so");

        assert_eq!(config.optimization_level, 3);
        assert!(config.verbose);
        assert_eq!(config.shared_library_paths.len(), 1);
    }

    #[test]
    fn test_jit_config_legacy_builder() {
        let config = JitConfig::new()
            .with_optimization_level(3)
            .with_object_cache(false)
            .with_verbose(true);

        assert_eq!(config.optimization_level, 3);
        assert!(!config.enable_object_cache);
        assert!(config.verbose);
    }

    #[test]
    fn test_jit_config_presets() {
        let dev = JitConfig::development();
        assert_eq!(dev.optimization_level, 0);
        assert!(dev.verbose);

        let prod = JitConfig::production();
        assert_eq!(prod.optimization_level, 3);
        assert!(!prod.verbose);
    }

    #[test]
    fn test_jit_stats() {
        let stats = JitStats::new();
        stats.compilations.fetch_add(5, Ordering::Relaxed);
        stats
            .total_compilation_time_us
            .fetch_add(1000, Ordering::Relaxed);

        assert_eq!(stats.avg_compilation_time_us(), 200.0);
    }

    #[test]
    fn test_jit_args_tuple() {
        let args = (1i64, 2i64);
        let packed = args.pack();
        assert_eq!(packed.len(), 2);
        assert_eq!(args.len(), 2);
    }

    #[test]
    fn test_jit_args_empty() {
        let args = ();
        let packed = args.pack();
        assert_eq!(packed.len(), 0);
        assert!(args.is_empty());
    }

    #[test]
    fn test_callback_registry() {
        let stats = Arc::new(JitStats::new());
        let registry = CallbackRegistry::new(stats.clone());

        registry.register("test", |_args| std::ptr::null_mut());

        assert!(registry.contains("test"));
        assert!(!registry.contains("nonexistent"));

        let names = registry.names();
        assert_eq!(names.len(), 1);
    }

    #[test]
    fn test_jit_compiler_builder() {
        let compiler = JitCompiler::new()
            .optimization_level(2)
            .verbose(true)
            .preload_stdlib(false);

        assert_eq!(compiler.config.optimization_level, 2);
        assert!(compiler.config.verbose);
        assert!(!compiler.preload_stdlib);
    }
}
