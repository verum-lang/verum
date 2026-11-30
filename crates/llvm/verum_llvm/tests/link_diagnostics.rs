use std::cell::Cell;
use std::ffi::c_void;
use verum_llvm::{context::{AsContextRef, Context}, module::Module};
use verum_llvm_sys::{
    core::{LLVMCloneModule, LLVMContextGetDiagnosticContext, LLVMContextGetDiagnosticHandler, LLVMContextSetDiagnosticHandler},
    linker::LLVMLinkModules2,
    prelude::LLVMDiagnosticInfoRef,
};

fn definition<'ctx>(context: &'ctx Context, name: &str) -> Module<'ctx> {
    let module = context.create_module(name);
    let function = module.add_function(name, context.void_type().fn_type(&[], false), None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(function, "entry"));
    builder.build_return(None).unwrap();
    module
}

extern "C" fn observe(_: LLVMDiagnosticInfoRef, data: *mut c_void) {
    // SAFETY: the test owns the counter throughout this context's lifetime.
    let count = unsafe { &*data.cast::<Cell<u32>>() };
    count.set(count.get() + 1);
}

#[test]
fn linking_restores_the_callers_diagnostic_callback_and_data() {
    let count = Cell::new(0_u32);
    let data = std::ptr::from_ref(&count).cast_mut().cast();
    let context = Context::create();
    let raw = (&context).as_ctx_ref();
    let dest = definition(&context, "existing");
    let conflict = definition(&context, "existing");
    // SAFETY: data and both modules outlive these synchronous calls. The raw
    // linker consumes only the clone passed into it.
    unsafe {
        LLVMContextSetDiagnosticHandler(raw, Some(observe), data);
        for name in ["another", "existing"] {
            let result = dest.link_in_module(definition(&context, name));
            if name == "existing" {
                assert!(result.unwrap_err().to_string().contains(name));
            } else {
                result.unwrap();
            }
            let callback = LLVMContextGetDiagnosticHandler(raw).unwrap();
            assert!(std::ptr::fn_addr_eq(callback, observe as extern "C" fn(_, _)));
            assert_eq!(LLVMContextGetDiagnosticContext(raw), data);
        }
        assert_eq!(count.get(), 0);
        assert_ne!(LLVMLinkModules2(dest.as_mut_ptr(), LLVMCloneModule(conflict.as_mut_ptr())), 0);
        assert_eq!(count.get(), 1);
    }
}

#[test]
fn linking_requires_a_common_context() {
    let left = Context::create();
    let right = Context::create();
    let dest = definition(&left, "left");
    assert!(dest.link_in_module(definition(&right, "other")).is_err());
    dest.verify().unwrap();
}
