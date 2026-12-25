//! LLVM bytes carry raw bits without integer arithmetic semantics.
use super::{AsTypeRef, Type};
use crate::support::LLVMString;
use crate::values::{ByteValue, IntValue};
use verum_llvm_sys::core::{LLVMConstByte, LLVMGetByteTypeWidth};
use verum_llvm_sys::prelude::LLVMTypeRef;

/// A byte type with an explicit width in bits. This is distinct from an integer.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct ByteType<'ctx>(Type<'ctx>);

impl<'ctx> ByteType<'ctx> {
    /// The upper bound defined by ByteType::MAX_BYTE_BITS in DerivedTypes.h.
    pub const MAX_BITS: u32 = 1 << 23;

    /// # Safety
    /// The handle must refer to a byte type in a live context.
    pub(crate) unsafe fn new(raw: LLVMTypeRef) -> Self {
        // SAFETY: The caller guarantees the dynamic type and lifetime of raw.
        Self(unsafe { Type::new(raw) })
    }

    /// Returns the number of bits in this byte.
    pub fn get_bit_width(self) -> u32 {
        // SAFETY: Only a byte type can construct this wrapper.
        unsafe { LLVMGetByteTypeWidth(self.as_type_ref()) }
    }

    /// Constructs a byte constant from the low bits of a word, zero-extending
    /// if the destination is wider.
    pub fn const_byte(self, bits: u64) -> ByteValue<'ctx> {
        let width = self.get_bit_width();
        let bits = if width < u64::BITS {
            bits & ((1u64 << width) - 1)
        } else {
            bits
        };
        // SAFETY: The input fits the byte width and LLVM returns a constant byte.
        unsafe { ByteValue::new(LLVMConstByte(self.as_type_ref(), bits)) }
    }

    /// Creates the all-zero constant of this byte type.
    pub fn const_zero(self) -> ByteValue<'ctx> {
        self.const_byte(0)
    }

    /// Returns the target-dependent allocation size as an LLVM constant.
    pub fn size_of(self) -> IntValue<'ctx> {
        self.0.size_of().expect("an LLVM byte is sized")
    }

    /// Formats this type as LLVM IR.
    pub fn print_to_string(self) -> LLVMString {
        self.0.print_to_string()
    }
}

// SAFETY: The wrapped type and context are preserved.
unsafe impl AsTypeRef for ByteType<'_> {
    fn as_type_ref(&self) -> LLVMTypeRef {
        self.0.ty
    }
}
