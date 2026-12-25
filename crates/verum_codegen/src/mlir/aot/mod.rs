//! Emit LLVM IR, LLVM bitcode, assembly or a relocatable object from
//! an MLIR module already lowered to translatable dialects.
//!
//! The compiler verifies both representations and uses the same validated
//! target settings as the VBC backend. The caller owns dialect lowering,
//! debug metadata, link-time optimization and final linkage.

mod compiler;
mod emit;

pub use compiler::{AotCompiler, AotConfig, CompilationResult, OutputFormat};
