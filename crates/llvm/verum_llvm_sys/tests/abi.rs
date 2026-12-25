//! Pin the C ABI to the version that is actually linked.
use verum_llvm_sys::{LLVM_VERSION, LLVMTypeKind, core::*};

#[test]
fn runtime_release_matches_the_binding() {
    let (mut major, mut minor, mut patch) = (0, 0, 0);
    // SAFETY: the three distinct output slots are valid for the duration of the call.
    unsafe { LLVMGetVersion(&mut major, &mut minor, &mut patch) };
    assert_eq!(format!("{major}.{minor}.{patch}"), LLVM_VERSION);
    #[cfg(verum_lld_embedded)]
    assert_eq!(verum_llvm_sys::lld::version(), LLVM_VERSION);
}

#[test]
fn byte_type_and_raw_data_keep_the_exact_bit_and_byte_counts() {
    let bytes = b"A\0B";
    // SAFETY: the context owns all types and constants below. The parser
    // receives exactly the indicated bytes and the returned slice never
    // outlives the context. LLVM writes the length into a size_t output slot.
    unsafe {
        let context = LLVMContextCreate();
        assert!(!context.is_null());
        let byte = LLVMByteTypeInContext(context, 8);
        assert_eq!(LLVMGetTypeKind(byte), LLVMTypeKind::LLVMByteTypeKind);
        assert_eq!(LLVMGetByteTypeWidth(byte), 8);
        let constant = LLVMConstByteOfStringAndSize(byte, c"127".as_ptr(), 3, 10);
        assert_eq!(LLVMIsAConstantByte(constant), constant);
        assert_eq!(LLVMConstByteGetZExtValue(constant), 127);
        let data = LLVMConstStringInContext2(context, bytes.as_ptr().cast(), bytes.len(), 1);
        let mut length = 0;
        let ptr = LLVMGetRawDataValues(data, &mut length);
        assert!(!ptr.is_null());
        assert_eq!(length, bytes.len());
        assert_eq!(std::slice::from_raw_parts(ptr.cast::<u8>(), length), bytes);
        LLVMContextDispose(context);
    }
}

// Match llvm-c/ExecutionEngine.h on the supported 64-bit compiler hosts.
// The initializer and MCJIT constructor both consume sizeof(options).
#[cfg(target_pointer_width = "64")]
const _: () = {
    use std::mem::{align_of, offset_of, size_of};
    use verum_llvm_sys::execution_engine::LLVMMCJITCompilerOptions as Options;
    assert!(size_of::<Options>() == 24);
    assert!(align_of::<Options>() == 8);
    assert!(offset_of!(Options, OptLevel) == 0);
    assert!(offset_of!(Options, CodeModel) == 4);
    assert!(offset_of!(Options, NoFramePointerElim) == 8);
    assert!(offset_of!(Options, EnableFastISel) == 12);
    assert!(offset_of!(Options, MCJMM) == 16);
};
