//! Inspect the output of MLIR's GPU binary pass.
//!
//! A host module, a runtime marker or a list of names cannot substitute
//! for the compiled kernel objects. Host IR, bitcode, assembly and object
//! emission are independent operations provided by the MLIR AOT compiler.

use verum_mlir::ir::{BlockLike, Module, attribute::ArrayAttribute, operation::OperationLike};

use super::error::{MlirError, Result};
use super::vbc_lowering::GpuTarget;

/// Count top-level gpu.binary operations with an object table.
/// This is a structural prerequisite only. It does not select a device
/// object, validate its bytes, or establish that it can be linked.
pub fn gpu_binary_count(module: &Module<'_>, target: GpuTarget) -> Result<usize> {
    let mut current = module.body().first_operation();
    let mut count = 0;
    while let Some(operation) = current {
        if operation.name().as_string_ref().as_str() == Ok("gpu.binary") {
            let objects = operation
                .attribute("objects")
                .and_then(ArrayAttribute::try_from)
                .map_err(|_| {
                    MlirError::aot(format!(
                        "Malformed gpu.binary for {}: expected an objects array",
                        target.as_str()
                    ))
                })?;
            if objects.is_empty() {
                return Err(MlirError::aot(format!(
                    "Empty gpu.binary objects array for {}",
                    target.as_str()
                )));
            }
            count += 1;
        }
        current = operation.next_in_block();
    }
    if count == 0 {
        return Err(MlirError::aot(format!(
            "No gpu.binary was emitted for {}. Check kernel outlining and target compilation",
            target.as_str()
        )));
    }
    Ok(count)
}
