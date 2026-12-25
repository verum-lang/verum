//! Type-check the pointer depth, line number and return values against
//! llvm-c/DebugInfo.h. A metadata handle is itself an opaque pointer.
use verum_llvm_sys::{debuginfo::*, prelude::*};

const _: unsafe extern "C" fn(
    LLVMDIBuilderRef,
    LLVMMetadataRef,
    *const std::ffi::c_char,
    usize,
    u32,
    LLVMMetadataRef,
    u64,
    u32,
    LLVMMetadataRef,
    *mut LLVMMetadataRef,
    u32,
    LLVMMetadataRef,
    LLVMMetadataRef,
    LLVMMetadataRef,
    LLVMMetadataRef,
    LLVMMetadataRef,
) -> LLVMMetadataRef = LLVMDIBuilderCreateDynamicArrayType;

const _: unsafe extern "C" fn(
    LLVMDIBuilderRef,
    LLVMMetadataRef,
    *const std::ffi::c_char,
    usize,
    LLVMMetadataRef,
    u32,
    LLVMBool,
) -> LLVMMetadataRef = LLVMDIBuilderCreateLabel;

const _: unsafe extern "C" fn(
    LLVMDIBuilderRef,
    LLVMMetadataRef,
    LLVMMetadataRef,
    LLVMBasicBlockRef,
) -> LLVMDbgRecordRef = LLVMDIBuilderInsertLabelAtEnd;
