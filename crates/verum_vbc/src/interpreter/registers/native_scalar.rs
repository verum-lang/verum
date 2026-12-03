use crate::{module::CType, value::Value};
use std::cell::UnsafeCell;
use verum_common::Heap;

#[derive(Debug)]
#[repr(C, align(8))]
struct AlignedBytes([u8; 8]);

/// A declared native scalar retains its representation when a register or
/// a persistent source cell is borrowed through a managed reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct NativeScalarLayout {
    kind: CType,
    width: u8,
}

impl NativeScalarLayout {
    pub(crate) fn declared(id: crate::TypeId) -> Option<Self> {
        CType::native_scalar(id).map(|(kind, width)| Self { kind, width })
    }

    pub(crate) fn width(self) -> usize {
        usize::from(self.width)
    }

    pub(crate) fn is_integer_of_width(self, width: u8) -> bool {
        self.width == width && matches!(self.kind,
            CType::I8 | CType::U8 | CType::I16 | CType::U16 |
            CType::I32 | CType::U32 | CType::I64 | CType::U64)
    }

    pub(crate) fn contains_integer_word(self) -> bool {
        matches!(self.kind, CType::I32 | CType::U32 | CType::I64 | CType::U64)
    }

    pub(crate) fn accepts(self, value: Value) -> bool {
        match self.kind {
            CType::Bool => value.is_bool(),
            CType::F32 | CType::F64 => value.try_as_f64().is_some(),
            _ => value.is_int() && !value.is_boxed_i128(),
        }
    }

    /// # Safety
    /// The caller owns a readable, live slot of this layout.
    pub(crate) unsafe fn read(self, address: *const u8) -> Value {
        // SAFETY: the owner provided one complete, initialized scalar.
        let bytes = unsafe { std::slice::from_raw_parts(address, self.width()) };
        crate::ffi::read_native_scalar(self.kind, bytes).expect("validated native scalar layout")
    }

    /// # Safety
    /// The caller has write access to one entire live slot of this layout.
    pub(crate) unsafe fn write(self, address: *mut u8, value: Value) -> bool {
        if !self.accepts(value) {
            return false;
        }
        // SAFETY: the owner provided write access to the complete native scalar.
        let bytes = unsafe { std::slice::from_raw_parts_mut(address, self.width()) };
        crate::ffi::write_native_scalar(self.kind, value, bytes);
        true
    }
}

/// A stable native address remains valid when registers or static tables grow.
#[derive(Debug)]
pub(crate) struct NativeScalarCell {
    storage: Heap<UnsafeCell<AlignedBytes>>,
    layout: NativeScalarLayout,
}

impl NativeScalarCell {
    pub(crate) fn zeroed(layout: NativeScalarLayout) -> Self {
        Self {
            storage: Heap::new(UnsafeCell::new(AlignedBytes([0; 8]))),
            layout,
        }
    }

    pub(super) fn new(kind: CType, width: u8, value: Value) -> Option<Self> {
        let cell = Self::zeroed(NativeScalarLayout { kind, width });
        cell.write(value).then_some(cell)
    }

    pub(super) fn layout(&self) -> (CType, u8) {
        (self.layout.kind, self.layout.width)
    }

    pub(crate) fn native_layout(&self) -> NativeScalarLayout {
        self.layout
    }

    pub(crate) fn address(&self) -> *mut u8 {
        self.storage.get().cast::<u8>()
    }

    pub(crate) fn read(&self) -> Value {
        // SAFETY: the cell owns aligned storage for this layout and VM accesses are serialized.
        unsafe { self.layout.read(self.address()) }
    }

    pub(crate) fn write(&self, value: Value) -> bool {
        // SAFETY: the cell owns writable storage and VM accesses are serialized.
        unsafe { self.layout.write(self.address(), value) }
    }
}
