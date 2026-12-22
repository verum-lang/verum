use super::error::{LlvmLoweringError, Result};
use verum_llvm::{context::Context, memory_buffer::MemoryBuffer, module::Module};
use verum_vbc::instruction::MlSubOpcode;
pub(super) fn operation(data: &[u8]) -> bool {
    matches!(
        data.first().copied().and_then(MlSubOpcode::from_byte),
        Some(MlSubOpcode::HessianBegin | MlSubOpcode::HessianFinish | MlSubOpcode::HessianProduct)
    )
}

pub(super) fn unary(byte: u8) -> Option<verum_vbc::instruction::UnaryFloatOp> {
    use verum_vbc::instruction::{MathSubOpcode as M, UnaryFloatOp as U};
    Some(match M::from_byte(byte)? {
        M::SinF64 => U::Sin,
        M::CosF64 => U::Cos,
        M::TanF64 => U::Tan,
        M::SqrtF64 => U::Sqrt,
        M::AbsF64 => U::Abs,
        M::ExpF64 => U::Exp,
        M::LogF64 => U::Log,
        M::SinhF64 => U::Sinh,
        M::CoshF64 => U::Cosh,
        M::TanhF64 => U::Tanh,
        M::AtanhF64 => U::Atanh,
        _ => return None,
    })
}
pub(super) fn install<'ctx>(context: &'ctx Context, module: &Module<'ctx>, reverse: bool) -> Result<()> {
    let mut ir = verum_common::Text::from(include_str!("dense_hessian.ll"));
    if reverse {
        ir.push_str(include_str!("reverse_tape.ll"));
    }
    let ir = ir
        .replace("STORAGE_LIMIT", &verum_common::layout::MAX_ALLOCATION_SIZE.to_string())
        .replace(
            "NODE_LIMIT",
            &(verum_vbc::interpreter::autodiff::MAX_TRACKED_TENSORS + 1).to_string(),
        )
        .replace(
            "MAX_DIM",
            &((verum_common::layout::MAX_ALLOCATION_SIZE / 8).isqrt()).to_string(),
        )
        .replace(
            "LIST_LENGTH",
            &verum_common::layout::LIST_LEN_OFFSET.to_string(),
        )
        .replace("LIST_ENCODING", &verum_vbc::TypeId::LIST.0.to_string());
    let buffer = MemoryBuffer::create_from_memory_range_copy(
        ir.as_bytes(),
        "scalar differentiation tape",
    );
    let guards = context
        .create_module_from_ir(buffer)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    guards.set_triple(&module.get_triple());
    guards.set_data_layout(&module.get_data_layout());
    if super::target_triple::target_is_linux(module) {
        for global in guards
            .get_globals()
            .filter(|global| global.is_thread_local())
        {
            global.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
        }
    }
    let mut linked = verum_common::List::new();
    for name in [
        "verum_alloc",
        "verum_dealloc",
        "verum_internal_memset",
        "verum_internal_memcpy",
        "verum_list_allocate_storage",
        "verum_list_storage_address_checked",
    ] {
        if let Some(function) = module.get_function(name) {
            linked.push((name, function.get_linkage()));
            function.set_linkage(verum_llvm::module::Linkage::External);
        }
    }
    let result = module
        .link_in_module(guards)
        .map_err(|e| LlvmLoweringError::internal(e.to_string()));
    for (name, linkage) in linked {
        if let Some(function) = module.get_function(name) {
            function.set_linkage(linkage);
        }
    }
    result
}
