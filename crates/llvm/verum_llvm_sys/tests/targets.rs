//! Keep registry mutation in a dedicated process with one test.
use std::{ffi::CStr, ptr};
use verum_llvm_sys::{core::LLVMDisposeMessage, target::*, target_machine::*};

#[test]
fn registration_exposes_the_host_target_machine_and_rejects_unknown_architectures() {
    // SAFETY: this binary has only one test and does not use the registry
    // concurrently. Each owned C string is released after its last read.
    unsafe {
        assert_eq!(LLVM_InitializeNativeTarget(), 0, "native target");
        assert_eq!(LLVM_InitializeNativeAsmPrinter(), 0, "native printer");
        assert_eq!(LLVM_InitializeNativeAsmParser(), 0, "native parser");
        let triple = LLVMGetDefaultTargetTriple();
        assert!(!triple.is_null());
        let mut target = ptr::null_mut();
        let mut error = ptr::null_mut();
        let status = LLVMGetTargetFromTriple(triple, &mut target, &mut error);
        LLVMDisposeMessage(triple);
        if !error.is_null() {
            let message = CStr::from_ptr(error).to_string_lossy().into_owned();
            LLVMDisposeMessage(error);
            panic!("host target lookup failed: {message}");
        }
        assert_eq!(status, 0);
        assert!(!target.is_null());
        assert_ne!(LLVMTargetHasTargetMachine(target), 0);

        LLVM_InitializeAllTargetInfos();
        LLVM_InitializeAllTargets();
        LLVM_InitializeAllTargetMCs();
        LLVM_InitializeAllAsmPrinters();
        LLVM_InitializeAllAsmParsers();
        LLVM_InitializeAllDisassemblers();
        assert!(!LLVMGetFirstTarget().is_null());

        target = ptr::null_mut();
        assert_ne!(
            LLVMGetTargetFromTriple(c"no_such_arch-verum-none".as_ptr(), &mut target, &mut error),
            0
        );
        assert!(!error.is_null());
        let message = CStr::from_ptr(error).to_string_lossy().into_owned();
        LLVMDisposeMessage(error);
        assert!(!message.trim().is_empty());
    }
}
