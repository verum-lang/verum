//! LLVM objects keep a non-owning reference to their input buffer.
//!
//! Section headers are copied before advancing the LLVM cursor. Rich native
//! metadata uses bounded slices into the same bytes. LLVMGetSectionName and
//! LLVMGetRelocationTypeName do not guarantee a terminating NUL, and
//! LLVMGetSymbolSize is defined only for common symbols.

use crate::{memory_buffer::MemoryBuffer, support::LLVMString};
use std::{iter::FusedIterator, ptr};
use verum_llvm_sys::object::{
    LLVMBinaryGetType, LLVMBinaryRef, LLVMBinaryType::*, LLVMCreateBinary, LLVMDisposeBinary,
    LLVMDisposeSectionIterator, LLVMGetSectionAddress, LLVMGetSectionSize, LLVMMoveToNextSection,
    LLVMObjectFileCopySectionIterator, LLVMObjectFileIsSectionIteratorAtEnd, LLVMSectionIteratorRef,
};

pub use object::{
    BinaryFormat, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind,
};

#[derive(Debug)]
pub struct ObjectFile {
    binary: LLVMBinaryRef,
    buffer: MemoryBuffer,
}

impl ObjectFile {
    pub(crate) fn parse(buffer: MemoryBuffer) -> Result<Self, LLVMString> {
        let mut message = ptr::null_mut();
        // SAFETY: LLVM borrows the live buffer. Passing a null context disables
        // bitcode parsing. The initialized diagnostic slot is consumed below.
        let binary = unsafe {
            LLVMCreateBinary(buffer.as_mut_ptr(), ptr::null_mut(), &mut message)
        };
        // SAFETY: Object.cpp returns an owned LLVM message on failure.
        unsafe {
            LLVMString::check_status(
                i32::from(binary.is_null()), message, c"LLVM could not read object",
            )?;
        }
        let file = Self { binary, buffer };
        // SAFETY: binary is live. Reject archives, universal containers and
        // other non-object files before LLVM casts a Binary to an ObjectFile.
        match unsafe { LLVMBinaryGetType(file.binary) } {
            LLVMBinaryTypeCOFF | LLVMBinaryTypeELF32L | LLVMBinaryTypeELF32B
            | LLVMBinaryTypeELF64L | LLVMBinaryTypeELF64B
            | LLVMBinaryTypeMachO32L | LLVMBinaryTypeMachO32B
            | LLVMBinaryTypeMachO64L | LLVMBinaryTypeMachO64B | LLVMBinaryTypeWasm => Ok(file),
            _ => Err(LLVMString::create_from_c_str(c"expected an LLVM object file")),
        }
    }

    /// Iterate over headers without decoding names, symbols or relocations.
    pub fn get_sections(&self) -> SectionIterator<'_> {
        // SAFETY: parse verified that this is an object. LLVM returns null
        // for an empty table. The iterator cannot outlive this object.
        let cursor = unsafe { LLVMObjectFileCopySectionIterator(self.binary) };
        SectionIterator { file: self, cursor }
    }

    /// Length-aware ELF, Mach-O and COFF/PE metadata. Views borrow the file,
    /// never the iterator.
    pub fn native_metadata(&self) -> object::read::Result<object::File<'_>> {
        object::File::parse(self.buffer.as_slice())
    }

    /// Check for file-backed executable text before publishing a native JIT object.
    /// Nonempty data, symbol tables and zero-fill sections alone are insufficient.
    pub fn has_native_text(&self) -> object::read::Result<bool> {
        let file = self.native_metadata()?;
        if file.kind() != ObjectKind::Relocatable {
            return Ok(false);
        }
        let mut found = false;
        for section in file.sections().filter(|s| s.kind() == SectionKind::Text) {
            found |= !section.data()?.is_empty();
        }
        Ok(found)
    }
}

impl Drop for ObjectFile {
    fn drop(&mut self) {
        // SAFETY: the unique binary is disposed before Rust drops its buffer.
        unsafe { LLVMDisposeBinary(self.binary) };
    }
}

#[derive(Debug)]
pub struct SectionIterator<'a> {
    file: &'a ObjectFile,
    cursor: LLVMSectionIteratorRef,
}

impl Iterator for SectionIterator<'_> {
    type Item = Section;

    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the owner lives at least as long as this cursor. Read only
        // a non-end cursor and retain no pointers to the iterator's storage.
        unsafe {
            if self.cursor.is_null()
                || LLVMObjectFileIsSectionIteratorAtEnd(self.file.binary, self.cursor) != 0
            {
                return None;
            }
            let section = Section {
                address: LLVMGetSectionAddress(self.cursor),
                size: LLVMGetSectionSize(self.cursor),
            };
            LLVMMoveToNextSection(self.cursor);
            Some(section)
        }
    }
}

impl FusedIterator for SectionIterator<'_> {}

impl Drop for SectionIterator<'_> {
    fn drop(&mut self) {
        if !self.cursor.is_null() {
            // SAFETY: the cursor has a single owner and the file is still live.
            unsafe { LLVMDisposeSectionIterator(self.cursor) }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Section {
    address: u64,
    size: u64,
}

impl Section {
    pub fn size(&self) -> u64 {
        self.size
    }

    pub fn get_address(&self) -> u64 {
        self.address
    }
}
