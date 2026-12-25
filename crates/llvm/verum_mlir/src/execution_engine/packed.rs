//! Scalar ABI of the generated LLVM C interfaces, before type erasure.
use crate::{
    Error, StringRef,
    ir::{
        AttributeLike, BlockLike, Module, RegionLike, TypeLike,
        attribute::{StringAttribute, TypeAttribute},
        operation::OperationLike,
    },
};
use verum_mlir_sys::{
    MlirType, mlirIntegerTypeGetWidth, mlirLLVMFunctionTypeGetInput,
    mlirLLVMFunctionTypeGetNumInputs, mlirLLVMFunctionTypeGetReturnType,
    mlirLLVMFunctionTypeIsVarArg, mlirLLVMPointerTypeGetAddressSpace, mlirLLVMVoidTypeGet,
    mlirStringAttrGetValue, mlirTypeEqual, mlirTypeGetContext, mlirTypeIsAF32, mlirTypeIsAF64,
    mlirTypeIsAInteger, mlirTypeIsALLVMFunctionType, mlirTypeIsALLVMPointerType,
};

/// Shape of one value stored in a packed slot. Integer signedness does
/// not change the in-memory ABI. Only host pointers use address space zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedType {
    Integer(u32),
    F32,
    F64,
    Pointer,
    Unsupported,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedSignature {
    pub parameters: Vec<PackedType>,
    /// A void interface has no result slot.
    pub result: Option<PackedType>,
}

fn classify(ty: MlirType) -> PackedType {
    // SAFETY: the caller supplies a live function component type. Each
    // specialized accessor follows its own type predicate.
    unsafe {
        if mlirTypeIsAInteger(ty) {
            PackedType::Integer(mlirIntegerTypeGetWidth(ty))
        } else if mlirTypeIsAF32(ty) {
            PackedType::F32
        } else if mlirTypeIsAF64(ty) {
            PackedType::F64
        } else if mlirTypeIsALLVMPointerType(ty) && mlirLLVMPointerTypeGetAddressSpace(ty) == 0 {
            PackedType::Pointer
        } else {
            PackedType::Unsupported
        }
    }
}

/// Read the actual C wrappers used by mlirExecutionEngineInvokePacked.
/// Unlowered source signatures can differ (for example for memrefs).
/// Ignore declarations and variadics because they have no fixed local ABI.
pub fn packed_signatures(module: &Module<'_>) -> Result<Vec<(String, PackedSignature)>, Error> {
    let mut signatures = Vec::new();
    let mut item = module.body().first_operation();
    while let Some(operation) = item {
        item = operation.next_in_block();
        if operation.name().as_string_ref().as_str()? != "llvm.func"
            || operation.region(0)?.first_block().is_none()
        {
            continue;
        }
        let symbol = StringAttribute::try_from(operation.attribute("sym_name")?)?;
        // SAFETY: the checked string attribute and its parent module live
        // throughout the read. Decode fallibly, including non-UTF-8 IR.
        let raw = unsafe { StringRef::from_raw(mlirStringAttrGetValue(symbol.to_raw())) };
        let Some(name) = raw.as_str()?.strip_prefix("_mlir_ciface_") else {
            continue;
        };
        if name.is_empty() || name.contains('\0') {
            return Err(Error::ExecutionEngineCreation("invalid C interface name"));
        }
        let ty = TypeAttribute::try_from(operation.attribute("function_type")?)?
            .value()
            .to_raw();
        // SAFETY: all accessors below require the checked LLVM function
        // type. The native input count bounds every index.
        unsafe {
            if !mlirTypeIsALLVMFunctionType(ty) || mlirLLVMFunctionTypeIsVarArg(ty) {
                continue;
            }
            let parameters = (0..mlirLLVMFunctionTypeGetNumInputs(ty))
                .map(|index| classify(mlirLLVMFunctionTypeGetInput(ty, index)))
                .collect();
            let output = mlirLLVMFunctionTypeGetReturnType(ty);
            let void = mlirLLVMVoidTypeGet(mlirTypeGetContext(ty));
            let result = (!mlirTypeEqual(output, void)).then(|| classify(output));
            signatures.push((name.to_owned(), PackedSignature { parameters, result }));
        }
    }
    Ok(signatures)
}
