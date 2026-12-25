use super::{Attribute, AttributeLike};
use crate::{Context, Error};
use verum_mlir_sys::{
    MlirAttribute, mlirStridedLayoutAttrGet, mlirStridedLayoutAttrGetNumStrides,
    mlirStridedLayoutAttrGetOffset, mlirStridedLayoutAttrGetStride,
};

/// Offset and per-dimension strides for a ranked memory reference.
#[derive(Clone, Copy, Hash)]
pub struct StridedLayoutAttribute<'c> {
    attribute: Attribute<'c>,
}

impl<'c> StridedLayoutAttribute<'c> {
    /// Build a layout in the given context.
    pub fn new(context: &'c Context, offset: i64, strides: &[i64]) -> Self {
        // SAFETY: the input is a contiguous slice of the requested length.
        // MLIR copies it into context-owned storage during this call.
        unsafe {
            Self::from_raw(mlirStridedLayoutAttrGet(
                context.to_raw(),
                offset,
                strides.len() as isize,
                strides.as_ptr(),
            ))
        }
    }

    /// Offset in elements.
    pub fn offset(&self) -> i64 {
        // SAFETY: this is a live strided layout.
        unsafe { mlirStridedLayoutAttrGetOffset(self.to_raw()) }
    }

    /// Number of dimensions.
    pub fn stride_count(&self) -> usize {
        // SAFETY: this is a live strided layout.
        unsafe { mlirStridedLayoutAttrGetNumStrides(self.to_raw()) as usize }
    }

    /// Read a stride without passing an unchecked index across the C ABI.
    pub fn stride(&self, index: usize) -> Result<i64, Error> {
        if index >= self.stride_count() {
            return Err(Error::PositionOutOfBounds {
                name: "stride",
                value: self.to_string(),
                index,
            });
        }
        // SAFETY: index is within the rank.
        Ok(unsafe { mlirStridedLayoutAttrGetStride(self.to_raw(), index as isize) })
    }
}

attribute_traits!(StridedLayoutAttribute, is_strided_layout, "strided layout");
