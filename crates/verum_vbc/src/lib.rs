//! # Verum Bytecode (VBC)
//!
//! VBC is the unified intermediate representation for the Verum compiler. It serves three purposes:
//!
//! 1. **Interpreter execution** (Tier 0) - direct interpretation with inline caching
//! 2. **JIT compilation** (Tier 1-2) - lowering to MLIR for runtime compilation
//! 3. **AOT compilation** (Tier 3) - lowering to MLIR → LLVM → native code
//!
//! ## Design Principles
//!
//! - **Register-based**: 2x fewer instructions than stack-based (Lua, Dalvik)
//! - **Typed operands**: Direct dispatch without boxing for primitives
//! - **Reified generics**: Type parameters preserved for specialization
//! - **Lazy specialization**: Only hot paths get specialized
//! - **Compact encoding**: Variable-length instructions, deduplication
//! - **CBGR-aware**: Memory safety operations as first-class instructions
//!
//! ## Module Structure
//!
//! - [`format`]: VBC binary format definitions (header, sections)
//! - [`types`]: Type system (TypeId, TypeRef, TypeDescriptor)
//! - [`instruction`]: Instruction set (256 opcodes)
//! - [`module`]: VbcModule and VbcFunction structures
//! - [`value`]: NaN-boxed runtime values
//! - [`serialize`]: Binary serialization
//! - [`deserialize`]: Binary deserialization
//! - [`validate`]: Module validation
//!
//! ## Performance Targets
//!
//! | Metric | Target |
//! |--------|--------|
//! | Serialize 10K functions | < 100ms |
//! | Deserialize 10K functions | < 50ms |
//! | Round-trip correctness | 100% |

#![warn(missing_docs)]
#![warn(clippy::all)]
#![allow(clippy::result_large_err)]
#![allow(clippy::large_enum_variant)]
// Test fixtures / round-trip serializer tests use arbitrary floats
// like 3.14159, 2.71828 as LoadF payloads and assert exact
// round-trip. They are NOT meant to be the geometric π / e
// constants; replacing them with `std::f64::consts::PI` would
// change the bytes written to disk and break the round-trip test.
#![allow(clippy::approx_constant)]
// Struct-update syntax `X { field: v, ..Default::default() }` reads
// worse than `let mut x = X::default(); x.field = v;` in builder-
// style test code where `default()` has observable side effects.
#![allow(clippy::field_reassign_with_default)]
// Long architectural rustdoc blocks (opcode tables, codegen lowering
// tables) span dozens of bullets; clippy 1.80+ flags continuation
// indentation that has no rendering difference at the resolutions
// our docs are consumed at.
#![allow(clippy::doc_lazy_continuation)]
#![allow(clippy::doc_overindented_list_items)]

pub mod allocation_result;
pub mod archive;
pub mod associated_types;
pub mod array_storage;
pub mod bytecode_remap;
pub mod cache_prune;
pub mod cfg_key;
pub mod callable_identity;
pub mod linker;
pub mod dtype;
pub mod entropy;
pub mod error;
pub mod format;
pub mod instruction;
pub mod iteration_step;
mod record_call;
pub mod module;
mod receiver_methods;
pub mod type_layout;
pub mod type_identity;
pub mod type_information;
pub mod target;
pub mod target_layout;
pub mod const_sequence;
pub mod drop_plan;
pub mod copy_plan;
pub mod closure_inputs;
pub mod retain_copy;
pub mod retain_forward;
pub mod shared_payload;
pub mod types;
pub mod typed_facts;
mod dynamic_protocol;
mod resource_discipline;
pub mod value;
pub mod value_use;
pub mod parameter_convention;

pub mod bytecode;
pub mod compression;
pub mod deserialize;
/// Canonical stub-id sentinel ranges for stdlib pre-registration stages.
pub mod stub_ranges;
pub mod prim_mangle;
pub mod atomic_rmw;
pub mod encoding;
pub mod reachability;
pub mod serialize;
pub mod signal_watch;
pub mod unicode_category;
mod source_signature_codec;
mod declaration_bindings_codec;
pub mod source_declaration_integrity;
mod context_methods;
pub mod validate;

/// VBC module disassembler for human-readable bytecode dumps.
pub mod disassemble;

pub mod interpreter;
pub mod jit;

/// VBC monomorphization for generic function specialization.
///
/// Transforms generic VBC bytecode into specialized bytecode by:
/// - Substituting type parameters with concrete types
/// - Rewriting CALL_G to CALL with specialized function IDs
/// - Specializing generic arithmetic/comparison to typed variants
pub mod mono;

/// CBGR codegen abstractions (dereference strategies, capability checks).
pub mod cbgr;

/// VBC-level CBGR escape analysis for reference tier promotion.
///
/// Analyzes Ref/RefMut instructions to determine which can be promoted from
/// Tier 0 (runtime-checked, ~15ns) to Tier 1 (compiler-proven safe, 0ns).
/// Runs between VBC codegen and LLVM lowering.
pub mod cbgr_analysis;

/// Tensor metadata for GPU and distributed computation.
///
/// Provides compile-time metadata for tensor operations as defined
/// in the tensor-GPU architecture specification:
/// - Shape verification with symbolic dimensions
/// - Device placement hints
/// - Distribution topology for distributed training
/// - MLIR lowering hints for optimization
/// - Autodiff graph for gradient computation
pub mod metadata;

/// Industrial-grade FFI runtime for VBC interpreter.
///
/// Provides zero-to-minimal overhead FFI support for all tiers:
/// - Tier 0 (Interpreter): ~150ns using libffi dynamic dispatch
/// - Tier 1-2 (JIT): ~15ns with symbol caching
/// - Tier 3 (AOT): ~5ns via direct calls
pub mod ffi;

/// Industrial-grade intrinsic system for zero-overhead intrinsic compilation.
///
/// Maps intrinsic names to optimal VBC instruction sequences:
/// - Direct opcodes: Zero overhead (add_i64 → AddI)
/// - Inline sequences: Near-zero overhead (checked_add → Add + overflow check)
/// - Library calls: Minimal overhead for complex operations
pub mod intrinsics;

#[cfg(feature = "codegen")]
pub mod codegen;

#[cfg(feature = "codegen")]
pub mod source;

/// TokenStream serialization for VBC heap storage.
///
/// Provides serialization and deserialization of TokenStream for the VBC meta-system.
/// When a meta function generates code via `quote { ... }`, the resulting TokenStream
/// is serialized to binary format and stored on the VBC interpreter's heap.
///
/// The module is enabled with the `codegen` feature since it requires verum_lexer.
#[cfg(feature = "codegen")]
pub mod token_stream;

// Re-exports for convenience
pub use archive::{
    ArchiveBuilder,
    ArchiveFlags,
    ArchiveHeader,
    DEFAULT_COMPRESSION_LEVEL,
    ModuleEntry,
    VbcArchive,
    // Compression support (VBC Optimization Audit Phase 3)
    compress_data,
    decompress_data,
    estimate_stripping_savings,
    read_archive,
    read_archive_from_file,
    // Metadata stripping (VBC Optimization Audit Phase 3)
    strip_module_metadata,
    write_archive,
    write_archive_to_file,
};
pub use error::{VbcError, VbcResult};
pub use format::{MAGIC, VERSION_MAJOR, VERSION_MINOR, VbcFlags, VbcHeader};
pub use instruction::{
    ATTENUATE_READ_ONLY, ATTENUATE_READ_WRITE, ArithCategory, ArithOpMeta, ArithSubOpcode,
    CbgrCategory, CbgrOpMeta, CbgrSubOpcode, CmpSubOpcode, FfiSubOpcode, FloatWidth, GpuCategory,
    GpuOpMeta, GpuSubOpcode, Instruction, MachSubOpcode, MathCategory, MathOpMeta, MathSubOpcode,
    MlCategory, MlOpMeta, MlSubOpcode, Opcode, Reg, RegRange, SimdCategory, SimdOpMeta,
    SimdSubOpcode, SyncSubOpcode, SysSubOpcode, SystemCategory, SystemOpMeta, SystemSubOpcode,
    TensorCategory, TensorOpMeta, TensorSubOpcode, TimeSubOpcode, encode_attenuate_capabilities,
    validate_attenuate_mask,
};
pub use module::{ConstId, FunctionDescriptor, FunctionId, VbcFunction, VbcModule};
pub use types::{
    CbgrTier, FieldDescriptor, Mutability, PropertySet, ProtocolId, StringId, TypeDescriptor,
    TypeId, TypeKind, TypeParamDescriptor, TypeParamId, TypeRef, Variance, VariantDescriptor,
    VariantKind, Visibility,
};
pub use value::{Capabilities, FatRef, ThinRef, Value, reset_global_value_tables};

// Re-export CBGR codegen types
pub use cbgr::{
    CapabilityCheckCodegen, CbgrCodegenStats, CbgrDereferenceStrategy, DereferenceCodegen,
    RequiredCapability,
};

// Re-export FFI types
pub use ffi::{CTypeRuntime, FfiPlatform, FfiPlatformError, LibraryHandle};

// Re-export metadata types for tensor operations
#[cfg(feature = "ffi")]
pub use ffi::{FfiError, FfiRuntime, MarshalError, Marshaller, ResolvedSymbol, create_platform};
pub use metadata::{
    AutodiffGraph, DeviceHints, DevicePreference, DeviceType, DistributionMetadata, MeshTopology,
    MlirHints, ShapeMetadata, ShardingSpec, StaticShape,
};

#[cfg(test)]
mod tests;
