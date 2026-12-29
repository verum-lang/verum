//! Interpreter error types.

use std::fmt;

use verum_common::{Maybe, Text};

use crate::instruction::{Opcode, Reg};
use crate::module::FunctionId;
use crate::types::TypeId;

// Re-export CbgrViolationKind from verum_common (single source of truth)
// CBGR violation kinds: generation mismatch (use-after-free), epoch violation (dangling ref),
// capability violation (read/write/execute permission), and null dereference.
pub use verum_common::CbgrViolationKind;

/// Coordinates supplied by the panic issuer. An empty filename has no location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PanicSite {
    /// Source file reported by the issuer, or an empty string for a panic without a site.
    pub file: verum_common::Text,
    /// Source line recorded when the panic was raised.
    pub line: i64,
    /// Column within that source line as supplied by the issuer.
    pub column: i64,
}

/// A rejected reference may identify a VM register rather than a native
/// address. Keeping the two distinct prevents diagnostic pointer inspection
/// from treating a stale register index as accessible memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CbgrTarget {
    /// Absolute VM register index carried by a rejected register reference.
    Register(u32),
    /// Opaque native address; recording it does not authorize dereferencing it.
    Address(usize),
}

/// Typed facts from a rejected CBGR check, without changing its catchability.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CbgrFailure {
    /// The check that rejected the reference.
    pub kind: CbgrViolationKind,
    /// The reference target as represented by the failing check.
    pub target: CbgrTarget,
    /// Reference generation or epoch, when the check supplied one.
    pub expected: Option<u64>,
    /// Observed generation or epoch, when the check supplied one.
    pub actual: Option<u64>,
}

/// Result type for interpreter operations.
pub type InterpreterResult<T> = Result<T, InterpreterError>;

/// Interpreter runtime errors.
#[derive(Debug, Clone)]
#[allow(missing_docs)]
pub enum InterpreterError {
    /// Invalid opcode encountered.
    InvalidOpcode {
        /// The invalid opcode byte.
        opcode: u8,
        /// Program counter where error occurred.
        pc: usize,
    },

    /// Invalid sub-opcode encountered in extended instruction.
    InvalidSubOpcode {
        /// The parent opcode.
        opcode: u8,
        /// The invalid sub-opcode byte.
        sub_opcode: u8,
    },

    /// Function not found.
    FunctionNotFound(FunctionId),

    /// Invalid register access.
    InvalidRegister {
        /// The register that was accessed.
        reg: Reg,
        /// Size of the current frame.
        frame_size: u16,
    },

    /// Stack overflow.
    StackOverflow {
        /// Current stack depth.
        depth: usize,
        /// Maximum allowed depth.
        max_depth: usize,
    },

    /// Stack underflow (pop on empty stack).
    StackUnderflow,

    /// Cooperative process-termination signal.
    ///
    /// Raised by the `ProcessExit` extended sub-opcode handler so the
    /// outer driver can run post-execution work (cache store, timing
    /// flush, telemetry) before the OS terminates the process.
    /// Carries the requested exit code.
    ///
    /// Strictly a control-flow signal — not an error. The pipeline
    /// translates it into `Session::record_exit_code(code)` and
    /// returns `Ok(())`; the CLI then calls `std::process::exit(code)`
    /// after housekeeping.
    ProcessExit(i32),

    /// Explicit non-unwinding stop requested by a control operation.
    ControlTrap {
        /// Operation that stopped the interpreter.
        operation: &'static str,
        /// Bytecode location at the stop.
        pc: usize,
    },

    /// Type mismatch in operation.
    TypeMismatch {
        /// Expected type name.
        expected: &'static str,
        /// Actual type name.
        got: &'static str,
        /// Operation being performed.
        operation: &'static str,
    },

    /// Division by zero.
    DivisionByZero,

    /// Invalid character conversion (Int to Char with invalid codepoint).
    InvalidCharConversion {
        /// The integer value that couldn't be converted.
        value: i64,
        /// Reason for the failure.
        reason: String,
    },

    /// Integer overflow.
    IntegerOverflow {
        /// Operation that overflowed.
        operation: &'static str,
    },

    /// Null pointer dereference.
    ///
    /// `context` carries optional diagnostic data: which opcode triggered
    /// the deref, which register / field, current PC, and a hint about
    /// the originating operation. Bare `NullPointer` without context is
    /// preserved as a wire-compat default for sites that haven't been
    /// migrated; new sites should construct via
    /// `InterpreterError::null_pointer(...)` so developers get a usable
    /// trace instead of a single line of "Null pointer dereference".
    NullPointer,
    /// Null pointer dereference with diagnostic context.
    NullPointerAt {
        /// One-line description of the operation that hit null
        /// (e.g. "GetVariantData on variant register"
        /// or "field access on Heap<T>").
        op: String,
        /// Source-level hint: function name, method name, or
        /// "<unknown>" if the dispatcher couldn't resolve.
        site: String,
        /// PC at the failing instruction (bytecode offset).
        pc: u32,
    },

    /// Invalid field index.
    InvalidFieldIndex {
        /// Type being accessed.
        type_id: TypeId,
        /// Field index attempted.
        field: u16,
        /// Number of fields in type.
        num_fields: u16,
    },

    /// Array index out of bounds.
    IndexOutOfBounds {
        /// Index attempted.
        index: i64,
        /// Actual array length.
        length: usize,
    },

    /// Invalid constant pool index.
    InvalidConstant(u32),

    /// Invalid type ID.
    InvalidType(TypeId),

    /// Variant-layout disagreement at typed-variant construction
    /// (`MakeVariantTyped`, Extended sub-op `0x01` — #146 Phase 3b).
    ///
    /// Raised when the operand-supplied `(type_id, tag, field_count)`
    /// tuple disagrees with the global type table's view of the
    /// declared variant: the type_id has no registered descriptor,
    /// the tag is not a declared variant of that type, or the
    /// field_count does not match the declared variant's arity.
    ///
    /// Surfaces a codegen drift between `MakeVariantTyped` emission
    /// and the type-descriptor population pass — without this gate
    /// such drift would silently produce a heap object whose field
    /// layout disagrees with what every consumer (pattern matching,
    /// `GetVariantData`, `derive(Eq)`) assumes, only erroring much
    /// later when a misaligned read triggers a type-tag mismatch
    /// (or worse, returns plausible-looking garbage).
    LayoutMismatch {
        /// Type ID supplied in the bytecode operand.
        type_id: TypeId,
        /// Variant tag supplied in the bytecode operand.
        tag: u32,
        /// Field count supplied in the bytecode operand.
        got_field_count: u32,
        /// Field count expected from the declared variant
        /// (or `None` when the type_id / tag itself was unknown).
        expected_field_count: Option<u32>,
        /// Human-readable reason: "unknown type_id", "unknown tag
        /// for type", "field_count mismatch".
        reason: &'static str,
    },

    /// CBGR validation failed (use-after-free, etc.).
    CbgrViolation {
        /// Type of violation.
        kind: CbgrViolationKind,
        /// Pointer address.
        ptr: usize,
    },

    /// Structured CBGR failure retaining the existing language-panic behavior.
    /// Fatal `CbgrViolation` errors remain a separate catchability category.
    CbgrPanic {
        failure: CbgrFailure,
        message: String,
    },

    /// Assertion failed.
    AssertionFailed {
        /// Assertion message, also retained as the caught panic payload.
        message: String,
        /// Function-local program counter after the assertion operands.
        pc: usize,
        /// Exact active function name, when its descriptor has a name.
        function: Maybe<Text>,
    },

    /// Explicit panic.
    LocatedPanic { message: String, site: PanicSite },

    Panic {
        /// Panic message.
        message: String,
    },

    /// Unreachable code executed.
    Unreachable {
        /// Program counter.
        pc: usize,
    },

    /// Out of memory.
    OutOfMemory {
        /// Bytes requested.
        requested: usize,
        /// Bytes available.
        available: usize,
    },

    /// Execution timeout.
    Timeout {
        /// Milliseconds elapsed.
        elapsed_ms: u64,
        /// Timeout limit in milliseconds.
        limit_ms: u64,
    },

    /// Invalid bytecode (corrupt or truncated).
    InvalidBytecode {
        /// Program counter.
        pc: usize,
        /// Error description.
        message: String,
    },

    /// A declared intrinsic has no executable interpreter implementation.
    UnsupportedIntrinsic { declaration: Text, intrinsic: Text },

    /// Runtime operation whose execution contract is unavailable in this VM.
    UnsupportedRuntimeOperation {
        /// Selected foreign or runtime operation identity.
        operation: Text,
        /// Missing execution capability, without a synthetic successful result.
        reason: Text,
    },

    /// Feature not implemented.
    NotImplemented {
        /// Feature name.
        feature: &'static str,
        /// Related opcode if any.
        opcode: Option<Opcode>,
    },

    /// Async task failed.
    TaskFailed {
        /// Task ID.
        task_id: super::state::TaskId,
    },

    /// Invalid task ID.
    InvalidTaskId {
        /// Task ID.
        task_id: super::state::TaskId,
    },

    /// Context not available.
    ContextNotProvided {
        /// Context type ID.
        ctx_type: u32,
    },

    /// Invalid generator ID.
    InvalidGeneratorId {
        /// Generator ID.
        generator_id: super::state::GeneratorId,
    },

    /// Generator is not in a resumable state.
    GeneratorNotResumable {
        /// Generator ID.
        generator_id: super::state::GeneratorId,
        /// Current status description.
        status: &'static str,
    },

    /// FFI call failed.
    ///
    /// This error occurs when a call through the RuntimeFfiGate fails.
    /// The underlying FFI error is converted to this format.
    FfiError {
        /// FFI slot ID that failed.
        slot: u32,
        /// Error message from FFI layer.
        message: String,
    },

    /// Capability check failed.
    ///
    /// This error occurs when RequireCapability opcode fails.
    CapabilityDenied {
        /// Required capability bits.
        required: u64,
        /// Actual capability bits.
        actual: u64,
    },

    /// FFI runtime error (for libffi-based FFI calls).
    ///
    /// This error occurs when the new FFI system (using FfiRuntime with libffi)
    /// encounters an error during symbol resolution or function calls.
    /// Distinct from FfiError which is for the RuntimeFfiGate (slot-based FFI).
    FfiRuntimeError(String),

    /// Invalid operand for instruction.
    ///
    /// This error occurs when an instruction receives an operand that is
    /// invalid for the operation (e.g., invalid size for raw pointer deref).
    InvalidOperand {
        /// Error message.
        message: String,
    },

    /// Execution exceeded instruction limit.
    InstructionLimitExceeded {
        /// Number of instructions executed.
        count: u64,
        /// The configured limit.
        limit: u64,
    },

    /// Module is not interpretable.
    ///
    /// This error occurs when attempting to interpret a VBC module that has
    /// the NOT_INTERPRETABLE flag set. Systems profile modules are NOT
    /// interpretable - VBC serves only as intermediate IR for AOT compilation.
    ///
    /// V-LLSI: Systems/embedded profile modules cannot be interpreted (AOT-only).
    ModuleNotInterpretable {
        /// Module name.
        module_name: String,
        /// Reason for non-interpretability.
        reason: &'static str,
    },

    /// Allocation too large.
    ///
    /// This error occurs when a typed array or buffer allocation exceeds
    /// the maximum allowed size.
    AllocationTooLarge {
        /// Bytes requested.
        requested: usize,
        /// Maximum allowed bytes.
        max_allowed: usize,
    },

    /// Module failed bytecode-level validation.
    ///
    /// Surfaced by `Interpreter::try_new_validated` when the module
    /// failed the per-instruction bytecode validator
    /// (`crates/verum_vbc/src/validate.rs`). The wrapped reason is
    /// rendered from the `VbcError` produced by the validator —
    /// typically `InvalidFunctionId(N)`, `InvalidTypeId(N)`,
    /// `RegisterOutOfBounds { ... }`, `JumpOutOfBounds { ... }`,
    /// `InvalidConstId(N)`, `InvalidStringId(N)`, or
    /// `InvalidInstructionEncoding { reason: ... }` (which carries
    /// arity-mismatch detail).
    ///
    /// Use the validating constructor for any module that did NOT
    /// come from this process's compiler (downloaded modules,
    /// archives shared across processes, files edited by hand).
    /// `Interpreter::try_new` skips this check for trusted-source
    /// loads where the validator's O(N) walk is wasted work.
    ValidationFailed {
        /// Module name (for user-facing diagnostics).
        module_name: String,
        /// Rendered description of the underlying validation failure.
        reason: String,
    },
}

// Note: CbgrViolationKind is re-exported from verum_common above
// Old local definition removed to use single source of truth

impl fmt::Display for InterpreterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidOpcode { opcode, pc } => {
                write!(f, "Invalid opcode {:#04x} at pc {}", opcode, pc)
            }
            Self::InvalidSubOpcode { opcode, sub_opcode } => {
                write!(
                    f,
                    "Invalid sub-opcode {:#04x} for opcode {:#04x}",
                    sub_opcode, opcode
                )
            }
            Self::FunctionNotFound(id) => {
                write!(f, "Function {} not found", id.0)
            }
            Self::InvalidRegister { reg, frame_size } => {
                write!(
                    f,
                    "Invalid register r{} (frame size: {})",
                    reg.0, frame_size
                )
            }
            Self::StackOverflow { depth, max_depth } => {
                write!(
                    f,
                    "Stack overflow: depth {} exceeds maximum {}",
                    depth, max_depth
                )
            }
            Self::StackUnderflow => {
                write!(f, "Stack underflow: cannot pop from empty call stack")
            }
            Self::ControlTrap { operation, pc } => {
                write!(f, "execution stopped by {operation} at bytecode offset {pc}")
            }
            Self::ProcessExit(code) => {
                write!(f, "Process exit requested with code {}", code)
            }
            Self::TypeMismatch {
                expected,
                got,
                operation,
            } => {
                write!(
                    f,
                    "Type mismatch in {}: expected {}, got {}",
                    operation, expected, got
                )
            }
            Self::DivisionByZero => write!(f, "Division by zero"),
            Self::InvalidCharConversion { value, reason } => {
                write!(f, "Invalid character conversion: {} ({})", value, reason)
            }
            Self::IntegerOverflow { operation } => {
                write!(f, "Integer overflow in {}", operation)
            }
            Self::NullPointer => write!(f, "Null pointer dereference"),
            Self::NullPointerAt { op, site, pc } => {
                write!(f, "Null pointer dereference: op={op} at {site} (pc={pc})")
            }
            Self::InvalidFieldIndex {
                type_id,
                field,
                num_fields,
            } => {
                write!(
                    f,
                    "Invalid field index {} for type {} (has {} fields)",
                    field, type_id.0, num_fields
                )
            }
            Self::IndexOutOfBounds { index, length } => {
                write!(
                    f,
                    "Index out of bounds: index {} for list of length {}",
                    index, length
                )
            }
            Self::InvalidConstant(id) => {
                write!(f, "Invalid constant pool index {}", id)
            }
            Self::InvalidType(id) => {
                write!(f, "Invalid type ID {}", id.0)
            }
            Self::CbgrViolation { kind, ptr } => {
                write!(f, "CBGR violation: {:?} at {:#x}", kind, ptr)
            }
            Self::CbgrPanic { message, .. } => write!(f, "Panic: {}", message),
            Self::LayoutMismatch {
                type_id,
                tag,
                got_field_count,
                expected_field_count,
                reason,
            } => match expected_field_count {
                Some(expected) => write!(
                    f,
                    "Variant layout mismatch ({}): type_id={}, tag={}, \
                     got field_count={}, expected {}",
                    reason, type_id.0, tag, got_field_count, expected
                ),
                None => write!(
                    f,
                    "Variant layout mismatch ({}): type_id={}, tag={}, \
                     got field_count={}",
                    reason, type_id.0, tag, got_field_count
                ),
            },
            Self::AssertionFailed {
                message,
                pc,
                function,
            } => {
                write!(f, "Assertion failed at pc {}", pc)?;
                if let Some(function) = function {
                    write!(f, " in {}", function)?;
                }
                write!(f, ": {}", message)
            }
            Self::LocatedPanic { message, site } => {
                write!(f, "Panic: {message} at {}:{}:{}", site.file, site.line, site.column)
            }
            Self::Panic { message } => {
                write!(f, "Panic: {}", message)
            }
            Self::Unreachable { pc } => {
                write!(f, "Unreachable code executed at pc {}", pc)
            }
            Self::OutOfMemory {
                requested,
                available,
            } => {
                write!(
                    f,
                    "Out of memory: requested {} bytes, {} available",
                    requested, available
                )
            }
            Self::Timeout {
                elapsed_ms,
                limit_ms,
            } => {
                write!(
                    f,
                    "Execution timeout: {}ms elapsed (limit: {}ms)",
                    elapsed_ms, limit_ms
                )
            }
            Self::InvalidBytecode { pc, message } => {
                write!(f, "Invalid bytecode at pc {}: {}", pc, message)
            }
            Self::UnsupportedIntrinsic { declaration, intrinsic } => {
                write!(f, "Intrinsic `{intrinsic}` declared by `{declaration}` has no interpreter implementation")
            }
            Self::UnsupportedRuntimeOperation { operation, reason } => {
                write!(
                    f,
                    "Runtime operation '{operation}' is unavailable in this interpreter: {reason}"
                )
            }
            Self::NotImplemented { feature, opcode } => match opcode {
                Some(op) => write!(f, "Not implemented: {} (opcode {:?})", feature, op),
                None => write!(f, "Not implemented: {}", feature),
            },
            Self::TaskFailed { task_id } => {
                write!(f, "Async task {} failed", task_id.0)
            }
            Self::InvalidTaskId { task_id } => {
                write!(f, "Invalid task ID {}", task_id.0)
            }
            Self::ContextNotProvided { ctx_type } => {
                write!(f, "Context type {} not provided", ctx_type)
            }
            Self::InvalidGeneratorId { generator_id } => {
                write!(f, "Invalid generator ID {}", generator_id.0)
            }
            Self::GeneratorNotResumable {
                generator_id,
                status,
            } => {
                write!(
                    f,
                    "Generator {} is not resumable (status: {})",
                    generator_id.0, status
                )
            }
            Self::FfiError { slot, message } => {
                write!(f, "FFI call to slot {:#04x} failed: {}", slot, message)
            }
            Self::CapabilityDenied { required, actual } => {
                write!(
                    f,
                    "Capability denied: required {:#x}, actual {:#x}",
                    required, actual
                )
            }
            Self::FfiRuntimeError(msg) => {
                write!(f, "FFI runtime error: {}", msg)
            }
            Self::InvalidOperand { message } => {
                write!(f, "Invalid operand: {}", message)
            }
            Self::InstructionLimitExceeded { count, limit } => {
                write!(
                    f,
                    "Execution exceeded instruction limit: {} instructions (limit: {})",
                    count, limit
                )
            }
            Self::ModuleNotInterpretable {
                module_name,
                reason,
            } => {
                write!(
                    f,
                    "Module '{}' is not interpretable: {}. VBC is intermediate IR only - AOT compilation required.",
                    module_name, reason
                )
            }
            Self::AllocationTooLarge {
                requested,
                max_allowed,
            } => {
                write!(
                    f,
                    "Allocation too large: requested {} bytes (max allowed: {} bytes)",
                    requested, max_allowed
                )
            }
            Self::ValidationFailed {
                module_name,
                reason,
            } => {
                write!(
                    f,
                    "Module '{}' failed bytecode validation: {}",
                    module_name, reason
                )
            }
        }
    }
}

impl std::error::Error for InterpreterError {}

impl From<crate::value::BoxedIntegerTableOverflow> for InterpreterError {
    fn from(err: crate::value::BoxedIntegerTableOverflow) -> Self {
        Self::OutOfMemory {
            requested: err.requested_bytes(),
            available: 0,
        }
    }
}

impl InterpreterError {
    /// Construct a null-pointer error with diagnostic context. Use this
    /// at any site where a null deref is detected instead of bare
    /// `InterpreterError::NullPointer`. The extra `op` / `site` /
    /// `pc` fields turn the error from a one-line "Null pointer
    /// dereference" into something a developer can map back to the
    /// failing opcode + the function it was running in.
    ///
    /// Example:
    ///  return Err(InterpreterError::null_pointer(
    ///  "GetVariantData",
    ///  state.current_function_name(),
    ///  state.pc(),
    ///  ));
    pub fn null_pointer(op: impl Into<String>, site: impl Into<String>, pc: u32) -> Self {
        Self::NullPointerAt {
            op: op.into(),
            site: site.into(),
            pc,
        }
    }
}

// Note: Display for CbgrViolationKind is implemented in verum_common

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_error_display() {
        let err = InterpreterError::DivisionByZero;
        assert_eq!(err.to_string(), "Division by zero");

        let err = InterpreterError::InvalidOpcode {
            opcode: 0xFF,
            pc: 42,
        };
        assert!(err.to_string().contains("0xff"));
        assert!(err.to_string().contains("42"));
    }

    #[test]
    fn test_cbgr_violation_display() {
        let err = InterpreterError::CbgrViolation {
            kind: CbgrViolationKind::UseAfterFree,
            ptr: 0xDEADBEEF,
        };
        assert!(err.to_string().contains("UseAfterFree"));
    }

    #[test]
    fn test_all_error_variants() {
        // Test that all error variants can be formatted
        let errors: Vec<InterpreterError> = vec![
            InterpreterError::InvalidOpcode { opcode: 0, pc: 0 },
            InterpreterError::FunctionNotFound(FunctionId(0)),
            InterpreterError::InvalidRegister {
                reg: Reg(0),
                frame_size: 10,
            },
            InterpreterError::StackOverflow {
                depth: 100,
                max_depth: 50,
            },
            InterpreterError::StackUnderflow,
            InterpreterError::TypeMismatch {
                expected: "int",
                got: "float",
                operation: "add",
            },
            InterpreterError::DivisionByZero,
            InterpreterError::IntegerOverflow { operation: "mul" },
            InterpreterError::NullPointer,
            InterpreterError::InvalidFieldIndex {
                type_id: TypeId::INT,
                field: 5,
                num_fields: 3,
            },
            InterpreterError::IndexOutOfBounds {
                index: 10,
                length: 5,
            },
            InterpreterError::InvalidConstant(42),
            InterpreterError::InvalidType(TypeId(999)),
            InterpreterError::CbgrViolation {
                kind: CbgrViolationKind::UseAfterFree,
                ptr: 0,
            },
            InterpreterError::AssertionFailed {
                message: "test".to_string(),
                pc: 0,
                function: None,
            },
            InterpreterError::Panic {
                message: "test".to_string(),
            },
            InterpreterError::Unreachable { pc: 0 },
            InterpreterError::OutOfMemory {
                requested: 1000,
                available: 100,
            },
            InterpreterError::Timeout {
                elapsed_ms: 5000,
                limit_ms: 1000,
            },
            InterpreterError::InvalidBytecode {
                pc: 0,
                message: "test".to_string(),
            },
            InterpreterError::NotImplemented {
                feature: "test",
                opcode: None,
            },
            InterpreterError::NotImplemented {
                feature: "test",
                opcode: Some(Opcode::Mov),
            },
            InterpreterError::ModuleNotInterpretable {
                module_name: "test_module".to_string(),
                reason: "Systems profile code is AOT-only",
            },
        ];

        for err in errors {
            let _ = err.to_string();
            let _ = format!("{:?}", err);
        }
    }

    #[test]
    fn test_cbgr_violation_kinds() {
        // Test all CbgrViolationKind variants from verum_common
        let kinds = [
            CbgrViolationKind::UseAfterFree,
            CbgrViolationKind::DoubleFree,
            CbgrViolationKind::GenerationMismatch,
            CbgrViolationKind::EpochExpired,
            CbgrViolationKind::CapabilityDenied,
            CbgrViolationKind::InvalidReference,
            CbgrViolationKind::NullPointer,
            CbgrViolationKind::OutOfBounds,
        ];

        for kind in kinds {
            let _ = kind.to_string();
            let _ = format!("{:?}", kind);
            // Verify conversion to FFI error code works
            let code = kind.ffi_error_code();
            assert!((0x1001..=0x1008).contains(&code));
        }
    }

    #[test]
    fn test_error_is_error_trait() {
        fn assert_error<E: std::error::Error>(_: &E) {}

        let err = InterpreterError::DivisionByZero;
        assert_error(&err);
    }
}
