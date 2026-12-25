//! Values of LLVM's byte type.
use super::{AsValueRef, Value};
use crate::types::ByteType;
use std::ffi::CStr;
use verum_llvm_sys::LLVMValueKind;
use verum_llvm_sys::core::{LLVMConstByteGetZExtValue, LLVMGetValueKind};
use verum_llvm_sys::prelude::LLVMValueRef;

/// An LLVM byte. The available operations follow BasicValue without integer arithmetic.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Hash)]
pub struct ByteValue<'ctx>(Value<'ctx>);

impl<'ctx> ByteValue<'ctx> {
    /// # Safety
    /// The handle must refer to a byte value in a live context.
    pub(crate) unsafe fn new(raw: LLVMValueRef) -> Self {
        // SAFETY: The caller guarantees the dynamic type and lifetime of raw.
        Self(unsafe { Value::new(raw) })
    }

    /// Gets the type of this value.
    pub fn get_type(self) -> ByteType<'ctx> {
        // SAFETY: A byte value always has a byte type.
        unsafe { ByteType::new(self.0.get_type()) }
    }

    /// Reads a word-sized byte literal. Non-literals and wider values yield None.
    pub fn get_zero_extended_constant(self) -> Option<u64> {
        // SAFETY: The value is valid for the context and has a C API value kind.
        let kind = unsafe { LLVMGetValueKind(self.as_value_ref()) };
        if kind != LLVMValueKind::LLVMConstantByteValueKind
            || self.get_type().get_bit_width() > u64::BITS
        {
            return None;
        }
        // SAFETY: The kind and bit width were checked above.
        Some(unsafe { LLVMConstByteGetZExtValue(self.as_value_ref()) })
    }

    /// Returns the value's IR name.
    pub fn get_name(&self) -> &CStr {
        self.0.get_name()
    }

    /// Changes the name for a non-constant value.
    pub fn set_name(&self, name: &str) {
        self.0.set_name(name)
    }
}

// SAFETY: The wrapped value and context are preserved.
unsafe impl AsValueRef for ByteValue<'_> {
    fn as_value_ref(&self) -> LLVMValueRef {
        self.0.value
    }
}
