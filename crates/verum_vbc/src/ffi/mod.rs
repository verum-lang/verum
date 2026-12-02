//! Industrial-grade FFI runtime for VBC interpreter.
//!
//! This module provides FFI support for the 2-tier execution model:
//!
//! | Tier | Approach | First Call | Subsequent | Memory |
//! |------|----------|------------|------------|--------|
//! | Interpreter | Dynamic (libffi) | ~5us | ~150ns | 200B/symbol |
//! | AOT | Static (LLVM) | N/A | ~5ns | minimal |
//!
//! The interpreter uses libffi for dynamic FFI calls because types are only
//! known at runtime from VBC metadata. AOT compilation generates direct
//! `call` instructions with proper C ABI, achieving zero-cost FFI.
//!
//! # Architecture
//!
//! ```text
//! +-------------------+
//! | FfiRuntime | <- Interpreter FFI (this module)
//! +-------------------+
//!  |
//!  +-----+-----+
//!  | |
//! +------+ +--------+
//! |Platform| |Marshal| <- Platform abstraction + Type conversion
//! +------+ +--------+
//!  |
//!  +----+----+----+
//!  | | | |
//! Darwin Linux Win ...
//!
//! For AOT: VBC FfiExtended opcodes → LLVM IR → native call instructions
//! ```
//!
//! # Usage
//!
//! ```ignore
//! use verum_vbc::ffi::{FfiRuntime, FfiPlatform};
//!
//! let mut runtime = FfiRuntime::new()?;
//!
//! // Load a library
//! let libc = runtime.load_library("libc")?;
//!
//! // Resolve a symbol
//! let getpid = runtime.resolve_symbol(libc, "getpid")?;
//!
//! // Call the function
//! let result = runtime.call_c(getpid, &[], CType::I32)?;
//! ```

pub mod platform;

#[cfg(feature = "ffi")]
pub mod marshal;
#[cfg(feature = "ffi")]
pub mod runtime;

#[cfg(feature = "ffi")]
mod aggregate_storage;

/// Encode one initialized scalar using its declared native storage width.
pub(crate) fn write_native_scalar(ty: crate::module::CType, value: crate::value::Value, bytes: &mut [u8]) {
    use crate::module::CType::*;
    // Target widths come from the declared C type. A malformed field size
    // must never authorize a wider write, including inside a packed record.
    fn store<const N: usize>(bytes: &mut [u8], value: [u8; N]) {
        if bytes.len() == N {
            bytes.copy_from_slice(&value);
        }
    }
    match ty {
        Bool => store(bytes, [value.as_integer_compatible() as u8]),
        I8 | U8 => store(bytes, [value.as_i64() as u8]),
        I16 | U16 => store(bytes, (value.as_i64() as u16).to_ne_bytes()),
        I32 | U32 => store(bytes, (value.as_i64() as u32).to_ne_bytes()),
        I64 | U64 => store(bytes, value.as_i64().to_ne_bytes()),
        Size | Ssize => store(bytes, (value.as_i64() as usize).to_ne_bytes()),
        F32 => store(bytes, (value.as_f64() as f32).to_ne_bytes()),
        F64 => store(bytes, value.as_f64().to_ne_bytes()),
        Ptr | CStr | StructPtr | ArrayPtr | FnPtr => {
            let address = if value.is_inline_int() {
                value.as_i64() as usize
            } else {
                value.as_ptr::<u8>() as usize
            };
            store(bytes, address.to_ne_bytes());
        }
        Void | StructValue => {}
    }
}

/// Decode a scalar without assuming that a foreign field is naturally aligned.
pub(crate) fn read_native_scalar(ty: crate::module::CType, bytes: &[u8]) -> Option<crate::value::Value> {
    use crate::value::Value;
    use crate::module::CType::*;
    Some(match ty {
        I8 => Value::from_i64(i8::from_ne_bytes(bytes.try_into().ok()?) as i64),
        U8 => Value::from_i64(u8::from_ne_bytes(bytes.try_into().ok()?) as i64),
        Bool => Value::from_bool(u8::from_ne_bytes(bytes.try_into().ok()?) != 0),
        I16 => Value::from_i64(i16::from_ne_bytes(bytes.try_into().ok()?) as i64),
        U16 => Value::from_i64(u16::from_ne_bytes(bytes.try_into().ok()?) as i64),
        I32 => Value::from_i64(i32::from_ne_bytes(bytes.try_into().ok()?) as i64),
        U32 => Value::from_i64(u32::from_ne_bytes(bytes.try_into().ok()?) as i64),
        I64 | U64 => Value::from_i64(i64::from_ne_bytes(bytes.try_into().ok()?)),
        Size | Ssize => Value::from_i64(isize::from_ne_bytes(bytes.try_into().ok()?) as i64),
        F32 => Value::from_f64(f32::from_ne_bytes(bytes.try_into().ok()?) as f64),
        F64 => Value::from_f64(f64::from_ne_bytes(bytes.try_into().ok()?)),
        Ptr | CStr | StructPtr | ArrayPtr | FnPtr => {
            Value::from_ptr(usize::from_ne_bytes(bytes.try_into().ok()?) as *mut u8)
        }
        Void | StructValue => return None,
    })
}

#[cfg(feature = "ffi")]
pub mod trampolines;

// Re-exports
#[cfg(feature = "ffi")]
pub use marshal::{ArrayBufferInfo, MarshalError, Marshaller};
#[cfg(feature = "ffi")]
pub use platform::create_platform;
pub use platform::{FfiPlatform, FfiPlatformError, LibraryHandle};
#[cfg(feature = "ffi")]
pub use runtime::{FfiError, FfiRuntime, ResolvedSymbol};

/// FFI C type enumeration for marshalling.
///
/// This mirrors the CType in module.rs but is used at runtime.
/// For struct-by-value types, we use StructValue which carries the layout index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CTypeRuntime {
    /// void
    Void,
    /// int8_t / char
    I8,
    /// int16_t / short
    I16,
    /// int32_t / int
    I32,
    /// int64_t / long long
    I64,
    /// uint8_t / unsigned char
    U8,
    /// uint16_t / unsigned short
    U16,
    /// uint32_t / unsigned int
    U32,
    /// uint64_t / unsigned long long
    U64,
    /// float
    F32,
    /// double
    F64,
    /// void* / generic pointer
    Ptr,
    /// const char* / C string
    CStr,
    /// bool (C99 _Bool)
    Bool,
    /// size_t
    Size,
    /// ssize_t / ptrdiff_t
    Ssize,
    /// Pointer to struct (carries layout index into module's ffi_layouts)
    StructPtr(u16),
    /// Pointer to array
    ArrayPtr,
    /// Function pointer
    FnPtr,
    /// Struct passed/returned by value (carries layout index into module's ffi_layouts)
    StructValue(u16),
}

impl CTypeRuntime {
    /// Creates a CTypeRuntime from a CType with an optional layout index.
    ///
    /// For StructValue and StructPtr types, the layout_idx must be provided.
    /// For other types, layout_idx is ignored.
    pub fn from_ctype_with_layout(ct: crate::module::CType, layout_idx: Option<u16>) -> Self {
        match ct {
            crate::module::CType::Void => Self::Void,
            crate::module::CType::I8 => Self::I8,
            crate::module::CType::I16 => Self::I16,
            crate::module::CType::I32 => Self::I32,
            crate::module::CType::I64 => Self::I64,
            crate::module::CType::U8 => Self::U8,
            crate::module::CType::U16 => Self::U16,
            crate::module::CType::U32 => Self::U32,
            crate::module::CType::U64 => Self::U64,
            crate::module::CType::F32 => Self::F32,
            crate::module::CType::F64 => Self::F64,
            crate::module::CType::Ptr => Self::Ptr,
            crate::module::CType::CStr => Self::CStr,
            crate::module::CType::Bool => Self::Bool,
            crate::module::CType::Size => Self::Size,
            crate::module::CType::Ssize => Self::Ssize,
            crate::module::CType::StructPtr => {
                Self::StructPtr(layout_idx.expect("StructPtr requires layout_idx"))
            }
            crate::module::CType::ArrayPtr => Self::ArrayPtr,
            crate::module::CType::FnPtr => Self::FnPtr,
            crate::module::CType::StructValue => {
                Self::StructValue(layout_idx.expect("StructValue requires layout_idx"))
            }
        }
    }
}

/// Error surfaced when a struct-bearing `CType` is converted without a
/// layout index. Returned by the `TryFrom<CType>` impl below; the
/// infallible `From` impl panics with the same message for
/// backwards-compatibility with pre-T1-A callers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CTypeConvertError {
    /// `StructPtr` needs the per-struct layout index to lower to
    /// a `CTypeRuntime::StructPtr(layout_idx)`.
    StructPtrRequiresLayout,
    /// `StructValue` needs the per-struct layout index to lower to
    /// a `CTypeRuntime::StructValue(layout_idx)`.
    StructValueRequiresLayout,
}

impl std::fmt::Display for CTypeConvertError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::StructPtrRequiresLayout => f.write_str(
                "StructPtr requires layout index - use CTypeRuntime::from_ctype_with_layout",
            ),
            Self::StructValueRequiresLayout => f.write_str(
                "StructValue requires layout index - use CTypeRuntime::from_ctype_with_layout",
            ),
        }
    }
}

impl std::error::Error for CTypeConvertError {}

impl CTypeRuntime {
    /// Fallible conversion that returns a typed error for struct
    /// variants instead of panicking. Prefer this over the infallible
    /// [`From`] impl when the caller has an error channel.
    pub fn try_from_ctype(ct: crate::module::CType) -> Result<Self, CTypeConvertError> {
        Ok(match ct {
            crate::module::CType::Void => Self::Void,
            crate::module::CType::I8 => Self::I8,
            crate::module::CType::I16 => Self::I16,
            crate::module::CType::I32 => Self::I32,
            crate::module::CType::I64 => Self::I64,
            crate::module::CType::U8 => Self::U8,
            crate::module::CType::U16 => Self::U16,
            crate::module::CType::U32 => Self::U32,
            crate::module::CType::U64 => Self::U64,
            crate::module::CType::F32 => Self::F32,
            crate::module::CType::F64 => Self::F64,
            crate::module::CType::Ptr => Self::Ptr,
            crate::module::CType::CStr => Self::CStr,
            crate::module::CType::Bool => Self::Bool,
            crate::module::CType::Size => Self::Size,
            crate::module::CType::Ssize => Self::Ssize,
            crate::module::CType::StructPtr => {
                return Err(CTypeConvertError::StructPtrRequiresLayout);
            }
            crate::module::CType::ArrayPtr => Self::ArrayPtr,
            crate::module::CType::FnPtr => Self::FnPtr,
            crate::module::CType::StructValue => {
                return Err(CTypeConvertError::StructValueRequiresLayout);
            }
        })
    }
}

impl From<crate::module::CType> for CTypeRuntime {
    /// Infallible conversion kept for backwards compatibility.
    ///
    /// # Panics
    ///
    /// Panics for `StructPtr` / `StructValue` since both require a
    /// per-struct layout index that this signature cannot carry.
    /// Prefer [`try_from_ctype`][Self::try_from_ctype] when you have
    /// an error channel, or use
    /// [`CTypeRuntime::from_ctype_with_layout`][Self::from_ctype_with_layout]
    /// when you know the layout index at the call site.
    fn from(ct: crate::module::CType) -> Self {
        match Self::try_from_ctype(ct) {
            Ok(rt) => rt,
            Err(e) => panic!("{}", e),
        }
    }
}
