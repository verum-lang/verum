mod packed;
use crate::{Error, ir::Module, logical_result::LogicalResult, string_ref::StringRef};
pub use packed::{PackedSignature, PackedType, packed_signatures};
use std::ffi::CString;
use verum_mlir_sys::{
    MlirExecutionEngine, mlirExecutionEngineCreate, mlirExecutionEngineDestroy,
    mlirExecutionEngineDumpToObjectFile, mlirExecutionEngineInitialize,
    mlirExecutionEngineInvokePacked, mlirExecutionEngineLookup, mlirExecutionEngineLookupPacked,
    mlirExecutionEngineRegisterSymbol,
};

/// An execution engine.
pub struct ExecutionEngine {
    raw: MlirExecutionEngine,
}

impl ExecutionEngine {
    /// Creates an execution engine.
    pub fn new(
        module: &Module,
        optimization_level: usize,
        shared_library_paths: &[&str],
        enable_object_dump: bool,
        enable_pic: bool,
    ) -> Result<Self, Error> {
        if optimization_level > 3 {
            return Err(Error::ExecutionEngineCreation(
                "expected optimization level 0..=3",
            ));
        }
        let count = i32::try_from(shared_library_paths.len())
            .map_err(|_| Error::ExecutionEngineCreation("too many shared library paths"))?;
        // The LLVM 23 implementation reads MlirStringRef.data as a C string
        // for shared libraries. Keep the nul-terminated buffers alive across
        // creation and reject a path that would be truncated by that ABI.
        let paths = shared_library_paths
            .iter()
            .map(|path| {
                CString::new(*path)
                    .map_err(|_| Error::ExecutionEngineCreation("NUL in shared library path"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let refs = paths
            .iter()
            .map(|path| StringRef::from_c_str(path).to_raw())
            .collect::<Vec<_>>();
        // SAFETY: module and the count-matched string array are valid
        // throughout creation. The engine takes ownership of its own code.
        let raw = unsafe {
            mlirExecutionEngineCreate(
                module.to_raw(),
                optimization_level as i32,
                count,
                refs.as_ptr(),
                enable_object_dump,
                enable_pic,
            )
        };
        if raw.ptr.is_null() {
            return Err(Error::ExecutionEngineCreation(
                "MLIR returned a null engine",
            ));
        }
        Ok(Self { raw })
    }

    /// Run global constructors before direct calls.
    ///
    /// # Safety
    ///
    /// Constructors and the module must be safe to execute. Resolve the
    /// external symbols they reference before initialization.
    pub unsafe fn initialize(&self) {
        // SAFETY: the caller guarantees the module and constructors are ready.
        unsafe { mlirExecutionEngineInitialize(self.raw) }
    }

    /// Look up a packed wrapper by its original function name.
    pub fn lookup_packed(&self, name: &str) -> *mut () {
        // SAFETY: the engine is live and the name is borrowed for this call.
        unsafe { mlirExecutionEngineLookupPacked(self.raw, StringRef::new(name).to_raw()).cast() }
    }

    /// Searches a symbol in a module and returns a pointer to it.
    pub fn lookup(&self, name: &str) -> *mut () {
        unsafe { mlirExecutionEngineLookup(self.raw, StringRef::new(name).to_raw()) as *mut () }
    }

    /// Invokes a function in a module. The `arguments` argument includes
    /// pointers to results of the function as well as arguments.
    ///
    /// # Safety
    ///
    /// This function modifies memory locations pointed by the `arguments`
    /// argument. If those pointers are invalid or misaligned, calling this
    /// function might result in undefined behavior.
    pub unsafe fn invoke_packed(&self, name: &str, arguments: &mut [*mut ()]) -> Result<(), Error> {
        let result = LogicalResult::from_raw(unsafe {
            mlirExecutionEngineInvokePacked(
                self.raw,
                StringRef::new(name).to_raw(),
                arguments.as_mut_ptr() as _,
            )
        });

        if result.is_success() {
            Ok(())
        } else {
            Err(Error::InvokeFunction)
        }
    }

    /// Register a symbol. This symbol will be accessible to the JIT'd codes.
    ///
    /// # Safety
    ///
    /// This function makes a pointer accessible to the execution engine. If a
    /// given pointer is invalid or misaligned, calling this function might
    /// result in undefined behavior.
    pub unsafe fn register_symbol(&self, name: &str, ptr: *mut ()) {
        unsafe {
            mlirExecutionEngineRegisterSymbol(self.raw, StringRef::new(name).to_raw(), ptr as _);
        }
    }

    /// Ask MLIR to write its cache. This C function has no return status.
    ///
    /// # Safety
    ///
    /// Require an enabled cache and at least one compiled symbol. The caller
    /// must supply an unused path, verify the emitted object, and handle I/O
    /// failures independently before exposing the result.
    pub unsafe fn dump_to_object_file_unchecked(&self, path: &str) {
        // SAFETY: the declared cache and path preconditions are met by the caller.
        unsafe { mlirExecutionEngineDumpToObjectFile(self.raw, StringRef::new(path).to_raw()) }
    }
}

impl Drop for ExecutionEngine {
    fn drop(&mut self) {
        unsafe { mlirExecutionEngineDestroy(self.raw) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{pass, test::create_test_context};

    #[test]
    fn invoke_packed() {
        let context = create_test_context();

        let mut module = Module::parse(
            &context,
            r#"
            module {
                func.func @add(%arg0 : i32) -> i32 attributes { llvm.emit_c_interface } {
                    %res = arith.addi %arg0, %arg0 : i32
                    return %res : i32
                }
            }
            "#,
        )
        .unwrap();

        let pass_manager = pass::PassManager::new(&context);
        pass_manager.add_pass(pass::conversion::create_to_llvm());

        assert_eq!(pass_manager.run(&mut module), Ok(()));

        let engine = ExecutionEngine::new(&module, 2, &[], false, false).unwrap();

        let mut argument = 42;
        let mut result = -1;

        assert_eq!(
            unsafe {
                engine.invoke_packed(
                    "add",
                    &mut [
                        &mut argument as *mut i32 as *mut (),
                        &mut result as *mut i32 as *mut (),
                    ],
                )
            },
            Ok(())
        );

        assert_eq!(argument, 42);
        assert_eq!(result, 84);
    }
}
