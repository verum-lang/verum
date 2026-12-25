use verum_llvm_sys::core::{
    LLVMCreateMemoryBufferWithContentsOfFile, LLVMCreateMemoryBufferWithMemoryRangeCopy,
    LLVMCreateMemoryBufferWithSTDIN, LLVMDisposeMemoryBuffer, LLVMGetBufferSize,
    LLVMGetBufferStart,
};
use verum_llvm_sys::prelude::LLVMMemoryBufferRef;

use crate::object_file::ObjectFile;
use crate::support::{LLVMString, to_c_str};

use std::path::Path;
use std::ptr;
use std::slice;

#[derive(Debug)]
pub struct MemoryBuffer {
    pub(crate) memory_buffer: LLVMMemoryBufferRef,
}

impl MemoryBuffer {
    pub unsafe fn new(memory_buffer: LLVMMemoryBufferRef) -> Self {
        assert!(!memory_buffer.is_null());

        MemoryBuffer { memory_buffer }
    }

    pub fn as_mut_ptr(&self) -> LLVMMemoryBufferRef {
        self.memory_buffer
    }

    /// # Safety
    /// Non-null output buffers and diagnostics must be owned LLVM allocations.
    pub(crate) unsafe fn from_output(
        status: libc::c_int,
        message: *mut libc::c_char,
        buffer: LLVMMemoryBufferRef,
        fallback: &std::ffi::CStr,
    ) -> Result<Self, LLVMString> {
        // LLVMTargetMachineEmitToMemoryBuffer produces an owned buffer even
        // when emission fails. Acquire it before propagating the status.
        // SAFETY: the caller transfers a non-null buffer exactly once.
        let output = (!buffer.is_null()).then(|| unsafe { Self::new(buffer) });
        // SAFETY: the caller also transfers any message from this call.
        unsafe { LLVMString::check_status(status, message, fallback) }?;
        output.ok_or_else(|| LLVMString::create_from_c_str(c"LLVM returned no memory buffer"))
    }

    pub fn create_from_file(path: &Path) -> Result<Self, LLVMString> {
        let path = crate::support::llvm_path(path)?;
        let mut buffer = ptr::null_mut();
        let mut message = ptr::null_mut();
        // SAFETY: the path stays live, both output slots are initialized and
        // any returned allocations are uniquely owned by this call.
        unsafe {
            let status =
                LLVMCreateMemoryBufferWithContentsOfFile(path.as_ptr(), &mut buffer, &mut message);
            Self::from_output(status, message, buffer, c"LLVM could not read the file")
        }
    }

    pub fn create_from_stdin() -> Result<Self, LLVMString> {
        let mut buffer = ptr::null_mut();
        let mut message = ptr::null_mut();
        // SAFETY: as above, both output slots receive owned allocations or null.
        unsafe {
            let status = LLVMCreateMemoryBufferWithSTDIN(&mut buffer, &mut message);
            Self::from_output(
                status,
                message,
                buffer,
                c"LLVM could not read standard input",
            )
        }
    }

    /// Make an owned buffer. The source may be dropped immediately after the call.
    pub fn create_from_memory_range_copy(input: &[u8], name: &str) -> Self {
        let name_c_string = to_c_str(name);

        // SAFETY: LLVM copies the slice and buffer name before returning.
        let memory_buffer = unsafe {
            LLVMCreateMemoryBufferWithMemoryRangeCopy(
                input.as_ptr() as *const ::libc::c_char,
                input.len(),
                name_c_string.as_ptr(),
            )
        };

        unsafe { MemoryBuffer::new(memory_buffer) }
    }

    /// Gets a byte slice of this `MemoryBuffer`.
    pub fn as_slice(&self) -> &[u8] {
        unsafe {
            let start = LLVMGetBufferStart(self.memory_buffer);

            slice::from_raw_parts(start as *const _, self.get_size())
        }
    }

    /// Gets the byte size of this `MemoryBuffer`.
    pub fn get_size(&self) -> usize {
        unsafe { LLVMGetBufferSize(self.memory_buffer) }
    }

    /// Parse an object and keep its backing allocation alive for LLVM.
    pub fn create_object_file(self) -> Result<ObjectFile, LLVMString> {
        ObjectFile::parse(self)
    }
}

impl Drop for MemoryBuffer {
    fn drop(&mut self) {
        unsafe {
            LLVMDisposeMemoryBuffer(self.memory_buffer);
        }
    }
}
