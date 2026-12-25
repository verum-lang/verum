use super::{BlockRef, Location, Operation, OperationRef, operation::OperationRefMut};
use crate::{
    context::{Context, ContextRef},
    string_ref::StringRef,
};
use std::{ffi::CString, marker::PhantomData};
use verum_mlir_sys::{
    MlirModule, mlirModuleCreateEmpty, mlirModuleCreateParse, mlirModuleDestroy,
    mlirModuleFromOperation, mlirModuleGetBody, mlirModuleGetContext, mlirModuleGetOperation,
};

/// A module owned by its Rust wrapper and tied to its context.
///
/// ```compile_fail,E0515
/// use verum_mlir::{Context, ir::Module};
/// fn dangling() -> Module<'static> {
///     let context = Context::new();
///     Module::parse(&context, "module {}").unwrap()
/// }
/// ```
#[derive(Debug)]
pub struct Module<'c> {
    raw: MlirModule,
    _context: PhantomData<&'c Context>,
}

impl<'c> Module<'c> {
    /// Creates a module.
    pub fn new(location: Location<'c>) -> Self {
        // SAFETY: the new module is owned by the caller and tied to the
        // lifetime of the context owning the location.
        unsafe { Self::from_raw(mlirModuleCreateEmpty(location.to_raw())) }
    }

    /// Parses a module.
    /// Returns `None` for a source containing an embedded NUL.
    pub fn parse(context: &'c Context, source: &str) -> Option<Self> {
        // MLIR's C API (mlirModuleCreateParse) requires a null-terminated string
        // via StringRef, so CString conversion is necessary.
        let source = CString::new(source).ok()?;
        let source = StringRef::from_c_str(&source);

        // SAFETY: the NUL-terminated input remains alive during parsing and
        // the returned module cannot outlive its context.
        unsafe { Self::from_option_raw(mlirModuleCreateParse(context.to_raw(), source.to_raw())) }
    }

    /// Converts a module into an operation.
    pub fn as_operation(&self) -> OperationRef<'c, '_> {
        unsafe { OperationRef::from_raw(mlirModuleGetOperation(self.raw)) }
    }

    /// Converts a module into a mutable operation.
    pub fn as_operation_mut(&mut self) -> OperationRefMut<'c, '_> {
        unsafe { OperationRefMut::from_raw(mlirModuleGetOperation(self.raw)) }
    }

    /// Returns a context.
    pub fn context(&self) -> ContextRef<'c> {
        unsafe { ContextRef::from_raw(mlirModuleGetContext(self.raw)) }
    }

    /// Returns a block of a module body.
    pub fn body(&self) -> BlockRef<'c, '_> {
        unsafe { BlockRef::from_raw(mlirModuleGetBody(self.raw)) }
    }

    /// Creates a module from a raw object.
    ///
    /// # Safety
    ///
    /// A raw object must be valid.
    pub unsafe fn from_raw(raw: MlirModule) -> Self {
        Self {
            raw,
            _context: Default::default(),
        }
    }

    /// Creates an optional module from a raw object.
    ///
    /// # Safety
    ///
    /// A raw object must be valid.
    pub unsafe fn from_option_raw(raw: MlirModule) -> Option<Self> {
        if raw.ptr.is_null() {
            None
        } else {
            Some(unsafe { Self::from_raw(raw) })
        }
    }

    /// Converts a module into a raw object.
    pub const fn to_raw(&self) -> MlirModule {
        self.raw
    }
}

impl<'c> TryFrom<Operation<'c>> for Module<'c> {
    type Error = Operation<'c>;

    /// Transfer ownership only if the operation is a builtin module.
    /// A failed conversion returns the original, still-owned operation.
    fn try_from(operation: Operation<'c>) -> Result<Self, Self::Error> {
        // SAFETY: this C API performs a borrowing cast. It returns either
        // null or a view of the same live operation in the same context.
        let raw = unsafe { mlirModuleFromOperation(operation.to_raw()) };
        if raw.ptr.is_null() {
            return Err(operation);
        }

        std::mem::forget(operation);
        // SAFETY: the non-null module is now the sole owner of the operation.
        Ok(unsafe { Self::from_raw(raw) })
    }
}

impl Drop for Module<'_> {
    fn drop(&mut self) {
        unsafe { mlirModuleDestroy(self.raw) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ir::{
            Block, Region, RegionLike,
            attribute::StringAttribute,
            operation::{OperationBuilder, OperationLike, OperationMutLike},
        },
        test::create_test_context,
    };

    #[test]
    fn new() {
        Module::new(Location::new(&Context::new(), "foo", 42, 42));
    }

    #[test]
    fn context() {
        Module::new(Location::new(&Context::new(), "foo", 42, 42)).context();
    }

    #[test]
    fn parse() {
        assert!(Module::parse(&Context::new(), "module{}").is_some());
    }

    #[test]
    fn parse_none() {
        assert!(Module::parse(&Context::new(), "module{").is_none());
    }

    #[test]
    fn from_operation() {
        let context = create_test_context();

        let region = Region::new();
        region.append_block(Block::new(&[]));

        let module = Module::try_from(
            OperationBuilder::new("builtin.module", Location::unknown(&context))
                .add_regions([region])
                .build()
                .unwrap(),
        )
        .unwrap();

        assert!(module.as_operation().verify());
        assert_eq!(module.as_operation().to_string(), "module {\n}\n")
    }

    #[test]
    fn from_operation_fail() {
        let context = create_test_context();

        assert!(
            Module::try_from(
                OperationBuilder::new("func.func", Location::unknown(&context),)
                    .build()
                    .unwrap()
            )
            .is_err()
        );
    }

    #[test]
    fn set_attribute() {
        let context = create_test_context();

        let mut module = Module::new(Location::unknown(&context));

        module
            .as_operation_mut()
            .set_attribute("sym_name", StringAttribute::new(&context, "foo").into())
            .unwrap();

        assert!(module.as_operation().verify());
    }
}
