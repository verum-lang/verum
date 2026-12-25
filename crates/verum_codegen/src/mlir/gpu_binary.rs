//! Preserve the identity of each outlined device module through serialization.
//! A successful MLIR verifier run alone cannot tell whether a kernel survived.

use verum_common::{List, Set};
use verum_mlir::ir::{
    Attribute, BlockLike, Module, OperationRef, RegionLike,
    attribute::{
        ArrayAttribute, AttributeLike, GpuObjectAttribute, GpuObjectFormat, StringAttribute,
    },
    operation::OperationLike,
};

use super::error::{MlirError, Result};
use super::vbc_lowering::GpuTarget;

/// Device objects for one binary symbol in the requested target family.
/// Objects and their bytes borrow immutable context storage, not the pass manager.
/// This view does not claim that a driver can load or launch an object.
#[derive(Debug)]
pub struct GpuBinary<'c> {
    pub symbol: &'c str,
    objects: List<GpuObjectAttribute<'c>>,
}

impl<'c> GpuBinary<'c> {
    /// Matching objects in MLIR order. Multiple chips can share a dialect.
    pub fn objects(&self) -> &[GpuObjectAttribute<'c>] {
        self.objects.as_slice()
    }

    /// Pick one final object by complete MLIR attribute identity, including
    /// chip, features and compilation options. Never implicitly take slot 0.
    pub fn device_object(&self, target: Attribute<'c>) -> Result<GpuObjectAttribute<'c>> {
        let mut matches = self.objects.iter().filter(|object| {
            object.target() == target
                && matches!(
                    object.format(),
                    Some(GpuObjectFormat::Binary | GpuObjectFormat::Fatbin)
                )
        });
        let object = matches.next().ok_or_else(|| {
            MlirError::aot(format!(
                "No device image for the selected target in gpu.binary @{}",
                self.symbol
            ))
        })?;
        if matches.next().is_some() {
            return Err(MlirError::aot(format!(
                "Ambiguous device images for the selected target in gpu.binary @{}",
                self.symbol
            )));
        }
        Ok(*object)
    }
}

fn symbol<'c>(operation: OperationRef<'c, '_>, kind: &str) -> Result<&'c str> {
    operation
        .attribute("sym_name")
        .ok()
        .and_then(|attr| StringAttribute::try_from(attr).ok())
        .and_then(|attr| attr.try_value().ok())
        .filter(|name| !name.is_empty() && !name.contains('\0'))
        .ok_or_else(|| {
            MlirError::aot(format!(
                "{kind} requires a nonempty UTF-8 symbol without NUL"
            ))
        })
}

/// Inspect serialized objects without round-tripping a printed representation.
/// Keep intermediate formats observable while reserving device selection for
/// binary and fatbin objects. No symbol may silently disappear on filtering.
pub fn gpu_binaries<'c>(module: &Module<'c>, target: GpuTarget) -> Result<List<GpuBinary<'c>>> {
    let mut current = module.body().first_operation();
    let mut binaries = List::new();
    let mut seen = Set::new();
    while let Some(operation) = current {
        current = operation.next_in_block();
        if operation.name().as_string_ref().as_str() != Ok("gpu.binary") {
            continue;
        }
        let name = symbol(operation, "gpu.binary")?;
        if !seen.insert(name) {
            return Err(MlirError::aot(format!("Duplicate gpu.binary @{name}")));
        }
        let table = operation
            .attribute("objects")
            .and_then(ArrayAttribute::try_from)
            .map_err(|_| {
                MlirError::aot(format!(
                    "Malformed gpu.binary @{name}: expected an objects array"
                ))
            })?;
        if table.is_empty() {
            return Err(MlirError::aot(format!(
                "Empty gpu.binary @{name} object table"
            )));
        }
        let mut objects = List::new();
        for index in 0..table.len() {
            let object = table
                .element(index)
                .and_then(GpuObjectAttribute::try_from)
                .map_err(|_| {
                    MlirError::aot(format!(
                        "Expected #gpu.object at gpu.binary @{name}[{index}]"
                    ))
                })?;
            if object.bytes().is_empty() || object.format().is_none() {
                return Err(MlirError::aot(format!(
                    "Missing payload or unknown format in gpu.binary @{name}[{index}]"
                )));
            }
            if object.target_dialect().namespace() == Ok(target.dialect()) {
                objects.push(object);
            }
        }
        if objects.is_empty() {
            return Err(MlirError::aot(format!(
                "No {} target object in gpu.binary @{name} (expected {})",
                target.as_str(),
                target.dialect()
            )));
        }
        binaries.push(GpuBinary {
            symbol: name,
            objects,
        });
    }
    if binaries.is_empty() {
        return Err(MlirError::aot(format!(
            "No gpu.binary was emitted for {}. Check kernel outlining and target compilation",
            target.as_str()
        )));
    }
    Ok(binaries)
}

/// Record the device symbols before conversion. A preloaded binary must not
/// satisfy the postcondition for a different or discarded source partition.
pub(super) fn outlined_modules<'c>(module: &Module<'c>, target: GpuTarget) -> Result<Set<&'c str>> {
    let mut names = Set::new();
    let mut current = module.body().first_operation();
    while let Some(operation) = current {
        current = operation.next_in_block();
        match operation.name().as_string_ref().as_str() {
            Ok("gpu.binary") => {
                return Err(MlirError::aot(
                    "Pre-existing gpu.binary cannot be attributed to the current GPU compilation",
                ));
            }
            Ok("gpu.module") => {}
            _ => continue,
        }
        let name = symbol(operation, "gpu.module")?;
        if !names.insert(name) {
            return Err(MlirError::aot(format!("Duplicate gpu.module @{name}")));
        }
        let mut child = operation
            .region(0)
            .ok()
            .and_then(|region| region.first_block())
            .and_then(|block| block.first_operation());
        loop {
            let function = child.ok_or_else(|| {
                MlirError::aot(format!(
                    "No defined gpu.func kernel in gpu.module @{name} for {}",
                    target.as_str()
                ))
            })?;
            if function.name().as_string_ref().as_str() == Ok("gpu.func")
                && function
                    .attribute("kernel")
                    .is_ok_and(|attr| attr.is_unit())
                && function
                    .region(0)
                    .ok()
                    .and_then(|region| region.first_block())
                    .is_some()
            {
                break;
            }
            child = function.next_in_block();
        }
    }
    if names.is_empty() {
        return Err(MlirError::aot(format!(
            "No gpu.module after kernel outlining for {}. The input has no offloadable kernel",
            target.as_str()
        )));
    }
    Ok(names)
}

/// Check the typed output before the pipeline reports successful serialization.
/// The host linker is responsible for choosing an exact target and loading it.
pub(super) fn verify_emission<'c>(
    module: &Module<'c>,
    target: GpuTarget,
    mut expected: Set<&'c str>,
) -> Result<usize> {
    let binaries = gpu_binaries(module, target)?;
    for binary in &binaries {
        if !expected.remove(&binary.symbol) {
            return Err(MlirError::aot(format!(
                "Unexpected gpu.binary @{}",
                binary.symbol
            )));
        }
        if !binary.objects().iter().any(|object| {
            matches!(
                object.format(),
                Some(GpuObjectFormat::Binary | GpuObjectFormat::Fatbin)
            )
        }) {
            return Err(MlirError::aot(format!(
                "Only intermediate objects were emitted for gpu.binary @{}",
                binary.symbol
            )));
        }
    }
    if let Some(missing) = expected.iter().min() {
        return Err(MlirError::aot(format!(
            "No gpu.binary for outlined gpu.module @{missing}"
        )));
    }
    Ok(binaries.len())
}
