//! Failed C API calls must remain failures even without a diagnostic string.

use super::LLVMString;
use crate::memory_buffer::MemoryBuffer;
use std::ptr;
use verum_llvm_sys::core::LLVMCreateMessage;

#[test]
fn status_is_authoritative_even_with_no_diagnostic() {
    for code in [-1, 1, 2] {
        // SAFETY: null means no diagnostic was supplied.
        let err =
            unsafe { LLVMString::check_status(code, ptr::null_mut(), c"missing") }.unwrap_err();
        assert_eq!(&*err, c"missing");

        // SAFETY: each diagnostic is newly allocated, then transferred exactly once.
        let empty = unsafe { LLVMCreateMessage(c"".as_ptr()) };
        // SAFETY: ownership of the fresh message passes to check_status.
        let err = unsafe { LLVMString::check_status(code, empty, c"empty") }.unwrap_err();
        assert_eq!(&*err, c"empty");
    }
    for code in [0, 1] {
        // SAFETY: the C string is static. check_status takes sole ownership of its copy.
        let result = unsafe {
            let message = LLVMCreateMessage(c"original".as_ptr());
            LLVMString::check_status(code, message, c"fallback")
        };
        if code == 0 {
            result.unwrap();
        } else {
            assert_eq!(&*result.unwrap_err(), c"original");
        }
    }
}

#[test]
fn buffer_status_and_output_must_both_succeed() {
    // SAFETY: neither null pointer carries ownership.
    let absent =
        unsafe { MemoryBuffer::from_output(0, ptr::null_mut(), ptr::null_mut(), c"failed") };
    assert!(absent.is_err());
    for status in [0, 1] {
        let buffer = MemoryBuffer::create_from_memory_range_copy(b"object", "emitted");
        let raw = buffer.as_mut_ptr();
        std::mem::forget(buffer);
        // SAFETY: the wrapper relinquished ownership and no diagnostic was allocated.
        let result = unsafe { MemoryBuffer::from_output(status, ptr::null_mut(), raw, c"failed") };
        if status == 0 {
            assert_eq!(result.unwrap().as_slice(), b"object");
        } else {
            assert_eq!(&*result.unwrap_err(), c"failed");
        }
    }
}
