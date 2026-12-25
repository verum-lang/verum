use libc::c_int;
use verum_common::Text;
use verum_llvm_sys::execution_engine::{
    LLVMAddGlobalMapping, LLVMAddModule, LLVMDisposeExecutionEngine, LLVMExecutionEngineRef,
    LLVMExecutionEngineGetErrMsg, LLVMFindFunction, LLVMFreeMachineCodeForFunction, LLVMGenericValueRef,
    LLVMGetExecutionEngineTargetData, LLVMGetFunctionAddress, LLVMLinkInInterpreter,
    LLVMLinkInMCJIT, LLVMRemoveModule, LLVMRunFunction, LLVMRunFunctionAsMain,
    LLVMRunStaticConstructors, LLVMRunStaticDestructors,
};

use crate::context::Context;
use crate::module::Module;
use crate::support::{LLVMString, to_c_str};
use crate::targets::TargetData;
use crate::values::{AnyValue, AsValueRef, FunctionValue, GenericValue};

use std::cell::OnceCell;
use std::error::Error;
use std::fmt::{self, Debug, Display, Formatter};
use std::marker::PhantomData;
use std::mem::{ManuallyDrop, size_of, transmute_copy};
use std::ptr;
use std::rc::Rc;

#[derive(Debug, PartialEq, Eq)]
pub enum FunctionLookupError {
    JITNotEnabled,
    FunctionNotFound,
    /// LLVM may locate an entry before the containing image has linked.
    MaterializationFailed(Text),
}

impl Error for FunctionLookupError {}

impl FunctionLookupError {
    fn as_str(&self) -> &str {
        match self {
            FunctionLookupError::JITNotEnabled => {
                "ExecutionEngine does not have JIT functionality enabled"
            }
            FunctionLookupError::FunctionNotFound => "Function not found in ExecutionEngine",
            FunctionLookupError::MaterializationFailed(message) => message.as_str(),
        }
    }
}

impl Display for FunctionLookupError {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "FunctionLookupError({})", self.as_str())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum RemoveModuleError {    ModuleNotOwned,
    IncorrectModuleOwner,
    InitialModule,
    LLVMError(LLVMString),
}

impl Error for RemoveModuleError {
    // This method is deprecated on nighty so it's probably not
    // something we should worry about
    fn description(&self) -> &str {
        self.as_str()
    }

    fn cause(&self) -> Option<&dyn Error> {
        None
    }
}

impl RemoveModuleError {
    fn as_str(&self) -> &str {
        match self {
            RemoveModuleError::InitialModule => "The initial module belongs to the engine",
            RemoveModuleError::ModuleNotOwned => "Module is not owned by an Execution Engine",
            RemoveModuleError::IncorrectModuleOwner => {
                "Module is not owned by this Execution Engine"
            }
            RemoveModuleError::LLVMError(string) => {
                string.to_str().unwrap_or("LLVMError with invalid unicode")
            }
        }
    }
}

impl Display for RemoveModuleError {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "RemoveModuleError({})", self.as_str())
    }
}

/// The module, attached modules and callable handles all keep the native
/// owner alive. The owner holds no Rust module handles, so there is no cycle.
#[derive(PartialEq, Eq, Debug)]
pub(crate) struct EngineOwner<'ctx> {
    raw: LLVMExecutionEngineRef,
    // LLVMGetExecutionEngineTargetData returns an engine-owned borrow.
    target_data: ManuallyDrop<TargetData>,
    // Reading an LLVM diagnostic clears it. Preserve failed materialization
    // across all handles to the same image.
    materialization_error: OnceCell<Text>,
    _context: PhantomData<&'ctx Context>,
}

impl Drop for EngineOwner<'_> {
    fn drop(&mut self) {
        // SAFETY: the last Rc is the unique owner of the engine, which also
        // disposes its target data and every module still attached to it.
        unsafe { LLVMDisposeExecutionEngine(self.raw) };
    }
}

/// A shared execution engine and its original input module.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ExecutionEngine<'ctx> {
    owner: Rc<EngineOwner<'ctx>>,
    initial: Rc<Module<'ctx>>,
    jit_mode: bool,
}

impl<'ctx> ExecutionEngine<'ctx> {
    /// # Safety
    /// A successful creation call transferred this module to the non-null
    /// engine. The caller transfers its sole engine handle to this method.
    pub(crate) unsafe fn from_transferred_module(
        raw: LLVMExecutionEngineRef,
        module: verum_llvm_sys::prelude::LLVMModuleRef,
        jit_mode: bool,
    ) -> Self {
        // SAFETY: the live engine owns the data layout for its entire lifetime.
        let target_data = unsafe { TargetData::new(LLVMGetExecutionEngineTargetData(raw)) };
        let owner = Rc::new(EngineOwner {
            raw,
            target_data: ManuallyDrop::new(target_data),
            materialization_error: OnceCell::new(),
            _context: PhantomData,
        });
        // SAFETY: the original module is now live under the engine. Refresh
        // the cached layout because engine initialization may have set it.
        let initial = unsafe { Module::new(module) };
        *initial.owned_by_ee.borrow_mut() = Some(owner.clone());
        Self {
            owner,
            initial: Rc::new(initial),
            jit_mode,
        }
    }

    /// Borrow the exact IR passed to the engine. Values captured before
    /// transfer retain their identity, including unmaterialized imports.
    pub fn module(&self) -> &Module<'ctx> {
        &self.initial
    }

    /// Acquires the underlying raw pointer belonging to this execution engine.
    pub fn as_mut_ptr(&self) -> LLVMExecutionEngineRef {
        self.owner.raw
    }

    #[inline]
    pub(crate) fn execution_engine_inner(&self) -> LLVMExecutionEngineRef {
        self.owner.raw
    }

    /// This function probably doesn't need to be called, but is here due to
    /// linking(?) requirements. Bad things happen if we don't provide it.
    pub fn link_in_mc_jit() {
        unsafe { LLVMLinkInMCJIT() }
    }

    /// This function probably doesn't need to be called, but is here due to
    /// linking(?) requirements. Bad things happen if we don't provide it.
    pub fn link_in_interpreter() {
        unsafe {
            LLVMLinkInInterpreter();
        }
    }

    /// Maps the specified value to an address.
    ///
    /// # Example
    /// ```no_run
    /// use verum_llvm::targets::{InitializationConfig, Target};
    /// use verum_llvm::context::Context;
    /// use verum_llvm::OptimizationLevel;
    ///
    /// Target::initialize_native(&InitializationConfig::default()).unwrap();
    ///
    /// extern fn sumf(a: f64, b: f64) -> f64 {
    ///  a + b
    /// }
    ///
    /// let context = Context::create();
    /// let module = context.create_module("test");
    /// let builder = context.create_builder();
    ///
    /// let ft = context.f64_type();
    /// let fnt = ft.fn_type(&[], false);
    ///
    /// let f = module.add_function("test_fn", fnt, None);
    /// let b = context.append_basic_block(f, "entry");
    ///
    /// builder.position_at_end(b);
    ///
    /// let extf = module.add_function("sumf", ft.fn_type(&[ft.into(), ft.into()], false), None);
    ///
    /// let argf = ft.const_float(64.);
    /// let call_site_value = builder.build_call(extf, &[argf.into(), argf.into()], "retv").unwrap();
    /// let retv = call_site_value.try_as_basic_value().unwrap_basic().into_float_value();
    ///
    /// builder.build_return(Some(&retv)).unwrap();
    ///
    /// let mut ee = module.create_jit_execution_engine(OptimizationLevel::None).unwrap();
    /// ee.add_global_mapping(&extf, sumf as usize);
    ///
    /// let result = unsafe { ee.run_function(f, &[]) }.as_float(&ft);
    ///
    /// assert_eq!(result, 128.);
    /// ```
    pub fn add_global_mapping(&self, value: &dyn AnyValue<'ctx>, addr: usize) {
        unsafe {
            LLVMAddGlobalMapping(
                self.execution_engine_inner(),
                value.as_value_ref(),
                addr as *mut _,
            )
        }
    }

    /// Adds a module to an `ExecutionEngine`.
    ///
    /// Only verified modules without another owner can be attached.
    ///
    /// ```rust,no_run
    /// use verum_llvm::targets::{InitializationConfig, Target};
    /// use verum_llvm::context::Context;
    /// use verum_llvm::OptimizationLevel;
    ///
    /// Target::initialize_native(&InitializationConfig::default()).unwrap();
    ///
    /// let context = Context::create();
    /// let module = context.create_module("test");
    /// let mut ee = module.create_jit_execution_engine(OptimizationLevel::None).unwrap();
    ///
    /// assert!(ee.add_module(ee.module()).is_err());
    /// ```
    pub fn add_module(&self, module: &Module<'ctx>) -> Result<(), LLVMString> {
        let mut owner = module.owned_by_ee.borrow_mut();
        if owner.is_some() {
            return Err(LLVMString::create_from_c_str(
                c"Module already belongs to an engine",
            ));
        }
        module.verify()?;
        // SAFETY: reject an existing owner before LLVM takes the module.
        unsafe { LLVMAddModule(self.owner.raw, module.module.get()) };
        *owner = Some(self.owner.clone());
        Ok(())
    }

    /// Return an additional module to its caller. The initial module is
    /// borrowed through `module()` for the lifetime of this engine.
    pub fn remove_module(&self, module: &Module<'ctx>) -> Result<(), RemoveModuleError> {
        let mut owner = module.owned_by_ee.borrow_mut();
        let current = owner.as_ref().ok_or(RemoveModuleError::ModuleNotOwned)?;
        if !Rc::ptr_eq(current, &self.owner) {
            return Err(RemoveModuleError::IncorrectModuleOwner);
        }
        if ptr::eq(self.module(), module) {
            return Err(RemoveModuleError::InitialModule);
        }

        let mut removed = ptr::null_mut();
        let mut message = ptr::null_mut();
        // SAFETY: membership was checked above, and both output slots stay
        // live until LLVM transfers the module and optional diagnostic.
        unsafe {
            let status = LLVMRemoveModule(
                self.owner.raw,
                module.module.get(),
                &mut removed,
                &mut message,
            );
            LLVMString::check_status(status, message, c"LLVM could not remove module")
                .map_err(RemoveModuleError::LLVMError)?;
        }
        if removed != module.module.get() {
            return Err(RemoveModuleError::LLVMError(LLVMString::create_from_c_str(
                c"LLVM returned a different module",
            )));
        }
        *owner = None;
        Ok(())
    }

    /// Try to load a function from the execution engine.
    ///
    /// If a target hasn't already been initialized, spurious "function not
    /// found" errors may be encountered.
    ///
    /// The [`UnsafeFunctionPointer`] trait is designed so only `unsafe extern
    /// "C"` functions can be retrieved via the `get_function()` method. If you
    /// get funny type errors then it's probably because you have specified the
    /// wrong calling convention or forgotten to specify the retrieved function
    /// as `unsafe`.
    ///
    /// # Examples
    ///
    ///
    /// ```rust,no_run
    /// # use verum_llvm::targets::{InitializationConfig, Target};
    /// # use verum_llvm::context::Context;
    /// # use verum_llvm::OptimizationLevel;
    /// # Target::initialize_native(&InitializationConfig::default()).unwrap();
    /// let context = Context::create();
    /// let module = context.create_module("test");
    /// let builder = context.create_builder();
    ///
    /// // Set up the function signature
    /// let double = context.f64_type();
    /// let sig = double.fn_type(&[], false);
    ///
    /// // Add the function to our module
    /// let f = module.add_function("test_fn", sig, None);
    /// let b = context.append_basic_block(f, "entry");
    /// builder.position_at_end(b);
    ///
    /// // Insert a return statement
    /// let ret = double.const_float(64.0);
    /// builder.build_return(Some(&ret)).unwrap();
    ///
    /// // create the JIT engine
    /// let mut ee = module.create_jit_execution_engine(OptimizationLevel::None).unwrap();
    ///
    /// // fetch our JIT'd function and execute it
    /// unsafe {
    ///  let test_fn = ee.get_function::<unsafe extern "C" fn() -> f64>("test_fn").unwrap();
    ///  let return_value = test_fn.call();
    ///  assert_eq!(return_value, 64.0);
    /// }
    /// ```
    ///
    /// # Safety
    ///
    /// It is the caller's responsibility to ensure they call the function with
    /// the correct signature and calling convention.
    ///
    /// The `JitFunction` wrapper ensures a function won't accidentally outlive the
    /// execution engine it came from, but adding functions after calling this
    /// method *may* invalidate the function pointer.
    ///
    /// [`UnsafeFunctionPointer`]: trait.UnsafeFunctionPointer.html
    pub unsafe fn get_function<F>(
        &self,
        fn_name: &str,
    ) -> Result<JitFunction<'ctx, F>, FunctionLookupError>
    where
        F: UnsafeFunctionPointer,
    {
        if !self.jit_mode {
            return Err(FunctionLookupError::JITNotEnabled);
        }

        let address = self.get_function_address(fn_name)?;

        assert_eq!(
            size_of::<F>(),
            size_of::<usize>(),
            "The type `F` must have the same size as a function pointer"
        );

        Ok(JitFunction {
            _execution_engine: self.owner.clone(),
            inner: transmute_copy(&address),
        })
    }

    /// Attempts to look up a function's address by its name. May return Err if the function cannot be
    /// found or some other unknown error has occurred.
    ///
    /// It is recommended to use `get_function` instead of this method when intending to call the function
    /// pointer so that you don't have to do error-prone transmutes yourself.
    pub fn get_function_address(&self, fn_name: &str) -> Result<usize, FunctionLookupError> {
        if let Some(message) = self.owner.materialization_error.get() {
            return Err(FunctionLookupError::MaterializationFailed(message.clone()));
        }
        let c_string = to_c_str(fn_name);
        let engine = self.execution_engine_inner();
        // SAFETY: self retains the engine. The symbol name and the out-pointer
        // remain valid during both synchronous calls.
        let address = unsafe { LLVMGetFunctionAddress(engine, c_string.as_ptr()) };
        let mut error = std::ptr::null_mut();
        // SAFETY: on error LLVM writes an owned, LLVMDisposeMessage-compatible
        // diagnostic to the out-pointer and clears its internal error string.
        if unsafe { LLVMExecutionEngineGetErrMsg(engine, &mut error) } != 0 {
            let message = self.owner.materialization_error.get_or_init(|| {
                if error.is_null() {
                    return "LLVM failed to finalize the JIT image".into();
                }
                // SAFETY: this takes ownership of the one live LLVM message.
                let detail = unsafe { LLVMString::new(error) };
                format!("LLVM failed to finalize the JIT image for {fn_name}: {}", detail.to_string_lossy()).into()
            });
            return Err(FunctionLookupError::MaterializationFailed(message.clone()));
        }

        // REVIEW: Can also return 0 if no targets are initialized.
        // One option might be to set a (thread local?) global to true if any at all of the targets have been
        // initialized (maybe we could figure out which config in particular is the trigger)
        // and if not return an "NoTargetsInitialized" error, instead of not found.
        if address == 0 {
            return Err(FunctionLookupError::FunctionNotFound);
        }

        Ok(address as usize)
    }

    pub fn get_target_data(&self) -> &TargetData {
        &self.owner.target_data
    }

    pub fn get_function_value(
        &self,
        fn_name: &str,
    ) -> Result<FunctionValue<'ctx>, FunctionLookupError> {
        if !self.jit_mode {
            return Err(FunctionLookupError::JITNotEnabled);
        }

        let c_string = to_c_str(fn_name);
        let mut function = ptr::null_mut();
        // SAFETY: the name and initialized output slot live through the call.
        let status = unsafe { LLVMFindFunction(self.owner.raw, c_string.as_ptr(), &mut function) };
        if status != 0 || function.is_null() {
            return Err(FunctionLookupError::FunctionNotFound);
        }
        // SAFETY: a successful lookup returned an engine-owned function.
        unsafe { FunctionValue::new(function) }.ok_or(FunctionLookupError::FunctionNotFound)
    }

    /// Runs an LLVM function with the given arguments. Unsafe because the function
    /// may perform arbitrary operations; the caller must ensure safety of the JIT'd code.
    pub unsafe fn run_function(
        &self,
        function: FunctionValue<'ctx>,
        args: &[&GenericValue<'ctx>],
    ) -> GenericValue<'ctx> {
        let mut args: Vec<LLVMGenericValueRef> = args.iter().map(|val| val.generic_value).collect();

        let value = LLVMRunFunction(
            self.execution_engine_inner(),
            function.as_value_ref(),
            args.len() as u32,
            args.as_mut_ptr(),
        ); // REVIEW: usize to u32 ok??

        GenericValue::new(value)
    }

    /// Runs a function as if it were `main(argc, argv)`. Unsafe because the JIT'd code
    /// may perform arbitrary operations. Environment variables are not passed (empty envp).
    pub unsafe fn run_function_as_main(
        &self,
        function: FunctionValue<'ctx>,
        args: &[&str],
    ) -> c_int {
        let cstring_args: Vec<_> = args.iter().map(|&arg| to_c_str(arg)).collect();
        let raw_args: Vec<*const _> = cstring_args.iter().map(|arg| arg.as_ptr()).collect();

        let environment_variables = []; // envp is empty; LLVM requires null-terminated array

        LLVMRunFunctionAsMain(
            self.execution_engine_inner(),
            function.as_value_ref(),
            raw_args.len() as u32,
            raw_args.as_ptr(),
            environment_variables.as_ptr(),
        ) // REVIEW: usize to u32 cast ok??
    }

    pub fn free_fn_machine_code(&self, function: FunctionValue<'ctx>) {
        unsafe {
            LLVMFreeMachineCodeForFunction(self.execution_engine_inner(), function.as_value_ref())
        }
    }

    // REVIEW: Is this actually safe?
    pub fn run_static_constructors(&self) {
        unsafe { LLVMRunStaticConstructors(self.execution_engine_inner()) }
    }

    // REVIEW: Is this actually safe? Can you double destruct/free?
    pub fn run_static_destructors(&self) {
        unsafe { LLVMRunStaticDestructors(self.execution_engine_inner()) }
    }
}

/// A wrapper around a function pointer which ensures the function being pointed
/// to doesn't accidentally outlive its execution engine.
#[derive(Clone)]
pub struct JitFunction<'ctx, F> {
    _execution_engine: Rc<EngineOwner<'ctx>>,
    inner: F,
}

impl<F: Copy> JitFunction<'_, F> {
    /// Returns the raw function pointer, consuming self in the process.
    /// This function is unsafe because the function pointer may dangle
    /// if the ExecutionEngine it came from is dropped. The caller is
    /// thus responsible for ensuring the ExecutionEngine remains valid.
    pub unsafe fn into_raw(self) -> F {
        self.inner
    }

    /// Returns the raw function pointer.
    /// This function is unsafe because the function pointer may dangle
    /// if the ExecutionEngine it came from is dropped. The caller is
    /// thus responsible for ensuring the ExecutionEngine remains valid.
    pub unsafe fn as_raw(&self) -> F {
        self.inner
    }
}

impl<F> Debug for JitFunction<'_, F> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_tuple("JitFunction").field(&"<unnamed>").finish()
    }
}

/// Marker trait representing an unsafe function pointer (`unsafe extern "C" fn(A, B, ...) -> Output`).
pub trait UnsafeFunctionPointer: private::SealedUnsafeFunctionPointer {}

mod private {
    /// A sealed trait which ensures nobody outside this crate can implement
    /// `UnsafeFunctionPointer`.
    ///
    /// See https://rust-lang-nursery.github.io/api-guidelines/future-proofing.html
    pub trait SealedUnsafeFunctionPointer: Copy {}
}

impl<F: private::SealedUnsafeFunctionPointer> UnsafeFunctionPointer for F {}

macro_rules! impl_unsafe_fn {
    (@recurse $first:ident $( , $rest:ident )*) => {
        impl_unsafe_fn!($( $rest ),*);
    };

    (@recurse) => {};

    ($( $param:ident ),*) => {
        impl<Output, $( $param ),*> private::SealedUnsafeFunctionPointer for unsafe extern "C" fn($( $param ),*) -> Output {}

        impl<Output, $( $param ),*> JitFunction<'_, unsafe extern "C" fn($( $param ),*) -> Output> {
            /// This method allows you to call the underlying function while making
            /// sure that the backing storage is not dropped too early and
            /// preserves the `unsafe` marker for any calls.
            #[allow(non_snake_case)]
            #[inline(always)]
            pub unsafe fn call(&self, $( $param: $param ),*) -> Output {
                (self.inner)($( $param ),*)
            }
        }

        impl_unsafe_fn!(@recurse $( $param ),*);
    };
}

impl_unsafe_fn!(A, B, C, D, E, F, G, H, I, J, K, L, M);
