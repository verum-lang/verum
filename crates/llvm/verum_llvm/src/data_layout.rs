use std::ffi::CStr;
use std::fmt;

use crate::support::LLVMString;
use verum_llvm_sys::target::{LLVMCopyStringRepOfTargetData, LLVMTargetDataRef};

/// An owned snapshot of the target layout string. Linking or emitting the
/// module may replace its layout. Query the module again for its current value.
#[derive(PartialEq, Eq)]
pub struct DataLayout(LLVMString);

impl DataLayout {
    /// # Safety
    /// The caller must keep `layout` live for this synchronous copy.
    pub(crate) unsafe fn copy_from(layout: LLVMTargetDataRef) -> Self {
        assert!(!layout.is_null(), "missing LLVM target data");
        // SAFETY: the caller holds the owner while LLVM copies its layout.
        let ptr = unsafe { LLVMCopyStringRepOfTargetData(layout) };
        assert!(!ptr.is_null(), "LLVM could not copy the target layout");
        // SAFETY: Target.h assigns the new string to the caller and requires
        // LLVMDisposeMessage. LLVMString performs that disposal exactly once.
        Self(unsafe { LLVMString::new(ptr) })
    }

    pub fn as_str(&self) -> &CStr {
        &self.0
    }

    pub fn as_ptr(&self) -> *const ::libc::c_char {
        self.0.as_ptr()
    }
}

impl fmt::Debug for DataLayout {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.debug_struct("DataLayout")
            .field("address", &self.as_ptr())
            .field("repr", &self.as_str())
            .finish()
    }
}
