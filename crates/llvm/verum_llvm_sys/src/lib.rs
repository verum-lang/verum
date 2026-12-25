//! verum_llvm_sys - Low-level FFI bindings for LLVM and LLD
//!
//! This crate provides raw FFI bindings to LLVM's C API and LLD linker.
//! Its build script validates the selected static SDK before linking.
//!
//! ## Features
//!
//! - `llvm` (default): Core LLVM bindings
//! - `lld` (default): LLD linker bindings
//! - `static` (default): Static linking
//! - `orc2`: OrcV2 JIT compilation API
//!
//! ## Usage
//!
//! ```rust,no_run
//! use verum_llvm_sys::core::{LLVMContextCreate, LLVMContextDispose};
//! use verum_llvm_sys::target::LLVM_InitializeNativeTarget;
//!
//! unsafe {
//!  // Initialize before starting any LLVM workers. Zero means success.
//!  assert_eq!(LLVM_InitializeNativeTarget(), 0);
//!
//!  // Create context
//!  let ctx = LLVMContextCreate();
//!  // ...
//!  LLVMContextDispose(ctx);
//! }
//! ```
//!
//! ## Building
//!
//! The build validates the installation against the pinned LLVM source.
//! Set `VERUM_LLVM_DIR` to an absolute prefix for an external installation.
//! Otherwise Cargo uses the workspace installation in `llvm/install/`.
//!
//! To build LLVM locally:
//! ```bash
//! cd llvm && ./build.sh
//! ```

#![allow(non_upper_case_globals)]
#![allow(non_camel_case_types)]
#![allow(non_snake_case)]
#![allow(improper_ctypes)]
#![allow(clippy::all)]

/// Exact LLVM ABI verified by the build against llvm-config and LLVM headers.
pub const LLVM_VERSION: &str = env!("CARGO_PKG_VERSION");

pub mod lld;
pub mod llvm;

// Re-export commonly used types at crate root
pub use llvm::*;
