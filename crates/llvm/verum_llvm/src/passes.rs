//! Options for LLVM pass pipelines.

use verum_llvm_sys::transforms::pass_builder::{
    LLVMCreatePassBuilderOptions, LLVMDisposePassBuilderOptions, LLVMPassBuilderOptionsRef,
    LLVMPassBuilderOptionsSetCallGraphProfile, LLVMPassBuilderOptionsSetDebugLogging,
    LLVMPassBuilderOptionsSetForgetAllSCEVInLoopUnroll, LLVMPassBuilderOptionsSetInlinerThreshold,
    LLVMPassBuilderOptionsSetLicmMssaNoAccForPromotionCap, LLVMPassBuilderOptionsSetLicmMssaOptCap,
    LLVMPassBuilderOptionsSetLoopInterleaving, LLVMPassBuilderOptionsSetLoopUnrolling,
    LLVMPassBuilderOptionsSetLoopVectorization, LLVMPassBuilderOptionsSetMergeFunctions,
    LLVMPassBuilderOptionsSetSLPVectorization, LLVMPassBuilderOptionsSetVerifyEach,
};

/// Configure the pass pipeline for [`Module::run_passes`](crate::module::Module::run_passes).
///
/// # Example
///
/// ```no_run
/// use verum_llvm::context::Context;
/// use verum_llvm::passes::PassBuilderOptions;
/// use verum_llvm::targets::{CodeModel, RelocMode, Target, TargetMachine, TargetTriple, InitializationConfig};
/// use verum_llvm::OptimizationLevel;
///
/// let context = Context::create();
/// let module = context.create_module("my_module");
///
/// Target::initialize_native(&InitializationConfig::default()).unwrap();
/// let triple = TargetMachine::get_default_triple();
/// let target = Target::from_triple(&triple).unwrap();
/// let target_machine = target.create_target_machine(
///  &triple,
///  "generic",
///  "",
///  OptimizationLevel::Default,
///  RelocMode::Default,
///  CodeModel::Default,
/// ).unwrap();
///
/// let options = PassBuilderOptions::create();
/// options.set_verify_each(true);
/// options.set_loop_vectorization(true);
///
/// // Run optimization passes
/// module.run_passes("default<O2>", &target_machine, options).unwrap();
/// ```
#[derive(Debug)]
pub struct PassBuilderOptions {
    pub(crate) options_ref: LLVMPassBuilderOptionsRef,
}

impl PassBuilderOptions {
    /// Create a new set of options for a PassBuilder
    pub fn create() -> Self {
        unsafe {
            PassBuilderOptions {
                options_ref: LLVMCreatePassBuilderOptions(),
            }
        }
    }

    /// Acquires the underlying raw pointer belonging to this `PassBuilderOptions` type.
    pub fn as_mut_ptr(&self) -> LLVMPassBuilderOptionsRef {
        self.options_ref
    }

    /// Toggle adding the VerifierPass for the PassBuilder, ensuring all functions
    /// inside the module is valid.
    pub fn set_verify_each(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetVerifyEach(self.options_ref, value as i32);
        }
    }

    /// Toggle debug logging when running the PassBuilder.
    pub fn set_debug_logging(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetDebugLogging(self.options_ref, value as i32);
        }
    }

    pub fn set_loop_interleaving(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetLoopInterleaving(self.options_ref, value as i32);
        }
    }

    /// Override the inliner cost threshold for this pass pipeline.
    pub fn set_inliner_threshold(&self, threshold: i32) {
        // SAFETY: the options handle is owned by self for this call.
        unsafe { LLVMPassBuilderOptionsSetInlinerThreshold(self.options_ref, threshold) }
    }

    pub fn set_loop_vectorization(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetLoopVectorization(self.options_ref, value as i32);
        }
    }

    pub fn set_loop_slp_vectorization(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetSLPVectorization(self.options_ref, value as i32);
        }
    }

    pub fn set_loop_unrolling(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetLoopUnrolling(self.options_ref, value as i32);
        }
    }

    pub fn set_forget_all_scev_in_loop_unroll(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetForgetAllSCEVInLoopUnroll(self.options_ref, value as i32);
        }
    }

    pub fn set_licm_mssa_opt_cap(&self, value: u32) {
        unsafe {
            LLVMPassBuilderOptionsSetLicmMssaOptCap(self.options_ref, value);
        }
    }

    pub fn set_licm_mssa_no_acc_for_promotion_cap(&self, value: u32) {
        unsafe {
            LLVMPassBuilderOptionsSetLicmMssaNoAccForPromotionCap(self.options_ref, value);
        }
    }

    pub fn set_call_graph_profile(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetCallGraphProfile(self.options_ref, value as i32);
        }
    }

    pub fn set_merge_functions(&self, value: bool) {
        unsafe {
            LLVMPassBuilderOptionsSetMergeFunctions(self.options_ref, value as i32);
        }
    }
}

impl Drop for PassBuilderOptions {
    fn drop(&mut self) {
        unsafe {
            LLVMDisposePassBuilderOptions(self.options_ref);
        }
    }
}

// Note: Module::run_passes is implemented in module.rs
