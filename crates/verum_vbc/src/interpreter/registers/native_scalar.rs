use crate::{module::CType, value::Value};
use std::cell::UnsafeCell;
use verum_common::Heap;

#[derive(Debug)]
#[repr(C, align(8))]
struct AlignedBytes([u8; 8]);

/// Address-taken scalar locals use native bytes for the rest of their lifetime.
/// The allocation stays in place when the register file grows or a task yields.
#[derive(Debug)]
pub(super) struct NativeScalarCell {
    storage: Heap<UnsafeCell<AlignedBytes>>,
    kind: CType,
    width: u8,
}

impl NativeScalarCell {
    pub(super) fn new(kind: CType, width: u8, value: Value) -> Option<Self> {
        let cell = Self { storage: Heap::new(UnsafeCell::new(AlignedBytes([0; 8]))), kind, width };
        cell.write(value).then_some(cell)
    }

    pub(super) fn layout(&self) -> (CType, u8) {
        (self.kind, self.width)
    }

    pub(super) fn address(&self) -> *mut u8 {
        self.storage.get().cast::<u8>()
    }

    pub(super) fn read(&self) -> Value {
        // SAFETY: VM register accesses are serialized with ordinary raw operations.
        let bytes = unsafe { &*self.storage.get() };
        crate::ffi::read_native_scalar(self.kind, &bytes.0[..usize::from(self.width)])
            .expect("an exposed scalar has a validated native layout")
    }

    pub(super) fn write(&self, value: Value) -> bool {
        let compatible = match self.kind {
            CType::Bool => value.is_bool(),
            CType::F32 | CType::F64 => value.is_float(),
            _ => value.is_int() && !value.is_boxed_i128(),
        };
        if compatible {
            // SAFETY: the register file serializes VM and external access to this cell.
            let bytes = unsafe { &mut *self.storage.get() };
            crate::ffi::write_native_scalar(
                self.kind, value, &mut bytes.0[..usize::from(self.width)],
            );
        }
        compatible
    }
}
