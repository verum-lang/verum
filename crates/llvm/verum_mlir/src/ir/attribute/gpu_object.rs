use super::{Attribute, AttributeLike};
use crate::{Error, dialect::Dialect};
use verum_mlir_sys::{
    MlirAttribute, mlirAttributeGetDialect, mlirAttributeIsAGPUObjectAttr,
    mlirGPUObjectAttrGetFormat, mlirGPUObjectAttrGetObject, mlirGPUObjectAttrGetTarget,
};

/// LLVM 23 gpu::CompilationTarget as defined by CompilationAttrs.td.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GpuObjectFormat {
    Offload,
    Assembly,
    Binary,
    Fatbin,
}

/// A context-owned `#gpu.object`. The payload can contain arbitrary bytes.
#[derive(Clone, Copy, Hash)]
pub struct GpuObjectAttribute<'c> {
    attribute: Attribute<'c>,
}

impl<'c> TryFrom<Attribute<'c>> for GpuObjectAttribute<'c> {
    type Error = Error;

    fn try_from(attribute: Attribute<'c>) -> Result<Self, Error> {
        // SAFETY: this predicate accepts any valid attribute. Only its positive
        // result permits the object-specific C API casts below.
        if unsafe { mlirAttributeIsAGPUObjectAttr(attribute.to_raw()) } {
            Ok(Self { attribute })
        } else {
            Err(Error::AttributeExpected(
                "gpu.object",
                attribute.to_string(),
            ))
        }
    }
}

impl<'c> GpuObjectAttribute<'c> {
    /// The exact target attribute including the selected chip and features.
    pub fn target(&self) -> Attribute<'c> {
        // SAFETY: the checked object has a mandatory, context-owned target.
        unsafe { Attribute::from_raw(mlirGPUObjectAttrGetTarget(self.to_raw())) }
    }

    /// Resolve via MLIR's dialect registry without printing the object.
    pub fn target_dialect(&self) -> Dialect<'c> {
        // SAFETY: the target and its dialect have the same owning context.
        unsafe { Dialect::from_raw(mlirAttributeGetDialect(self.target().to_raw())) }
    }

    /// Reject unknown raw format codes instead of transmuting them.
    pub fn format(&self) -> Option<GpuObjectFormat> {
        // SAFETY: the attribute is a checked GPU object.
        match unsafe { mlirGPUObjectAttrGetFormat(self.to_raw()) } {
            1 => Some(GpuObjectFormat::Offload),
            2 => Some(GpuObjectFormat::Assembly),
            3 => Some(GpuObjectFormat::Binary),
            4 => Some(GpuObjectFormat::Fatbin),
            _ => None,
        }
    }

    /// Borrow the serialized object including embedded NULs and any final byte.
    pub fn bytes(&self) -> &'c [u8] {
        // SAFETY: MLIR returns a length-delimited view of immutable storage
        // owned by this object's context. Zero-length views may have null data.
        let view = unsafe { mlirGPUObjectAttrGetObject(self.to_raw()) };
        if view.length == 0 {
            return &[];
        }
        // SAFETY: the nonempty StringRef is readable for view.length bytes
        // and remains valid for the lifetime of the MLIR context.
        unsafe { std::slice::from_raw_parts(view.data.cast(), view.length) }
    }
}

attribute_traits_no_try_from!(GpuObjectAttribute);
