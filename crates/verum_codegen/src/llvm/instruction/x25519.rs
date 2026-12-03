use super::{BuildExt, CallSiteExt, FunctionContext, LlvmLoweringError, OptionExt, Result};
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::types::BasicType;
use verum_llvm::values::{ArrayValue, FunctionValue};

fn runtime<'ctx>(ctx: &FunctionContext<'_, 'ctx>) -> Result<FunctionValue<'ctx>> {
    let cache = ctx
        .x25519_runtime
        .or_internal("X25519 requires module-owned lowering state")?;
    if let Some(&function) = cache.get() {
        return Ok(function);
    }
    let module = ctx.get_module();
    let ir = ctx
        .llvm_context()
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            include_bytes!("../x25519.ll"),
            "VBC X25519",
        ))
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    ir.set_triple(&module.get_triple());
    ir.set_data_layout(&module.get_data_layout());
    // The operation always calls the body it installed, including when a source
    // declaration or a foreign link name occupies the preferred spelling.
    let mut name = verum_common::Text::from("verum#x25519");
    while module.get_function(&name).is_some() || module.get_global(&name).is_some() {
        name.push('_');
    }
    ir.get_function("verum_x25519_value")
        .or_missing_fn("verum_x25519_value")?
        .as_global_value()
        .set_name(&name);
    module
        .link_in_module(ir)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    let function = module
        .get_function(&name)
        .or_internal("X25519 operation was not linked")?;
    function.set_linkage(verum_llvm::module::Linkage::Internal);
    cache
        .set(function)
        .map_err(|_| LlvmLoweringError::internal("duplicate X25519 emitter"))?;
    Ok(function)
}

pub(super) fn lower<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    if ctx.vbc_module().is_some_and(|module| {
        module.header.version_minor < verum_vbc::format::X25519_SCALAR_MULT_VERSION
    }) {
        return Err(LlvmLoweringError::unsupported("X25519 requires VBC 2.100"));
    }
    let (dst, words) = verum_vbc::encoding::decode_x25519_operands(operands, &mut 0)
        .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
    let module = ctx.get_module();
    let op = runtime(ctx)?;
    let octet = ctx.types().i8_type();
    let u32_type = ctx.types().i32_type();
    let octets = |input: &[verum_vbc::Reg]| -> Result<ArrayValue<'ctx>> {
        let mut array = octet.array_type(32).get_undef();
        for (index, word) in input.iter().enumerate() {
            let value = ctx.get_register(word.0)?;
            if !value.is_int_value() {
                return Err(LlvmLoweringError::unsupported(
                    "X25519 input requires integer words",
                ));
            }
            let word = ctx
                .builder()
                .build_int_cast(value.into_int_value(), u32_type, "word32")
                .or_llvm_err()?;
            for byte_index in 0..4_u32 {
                let shift = u32_type.const_int(u64::from(byte_index * 8), false);
                let shifted = ctx
                    .builder()
                    .build_right_shift(word, shift, false, "shifted")
                    .or_llvm_err()?;
                let byte = ctx
                    .builder()
                    .build_int_truncate(shifted, octet, "octet")
                    .or_llvm_err()?;
                array = ctx
                    .builder()
                    .build_insert_value(array, byte, index as u32 * 4 + byte_index, "octets")
                    .or_llvm_err()?
                    .into_array_value();
            }
        }
        Ok(array)
    };
    let (scalar, point) = words.split_at(8);
    let scalar = octets(scalar)?;
    let point = octets(point)?;
    let word = ctx.types().i64_type();
    let alloc = super::super::error::get_or_declare_function(
        module,
        "verum_cbgr_allocate",
        ctx.types().ptr_type().fn_type(&[word.into()], false),
    );
    let out = ctx
        .builder()
        .build_call(alloc, &[word.const_int(32, false).into()], "x25519_result")
        .or_llvm_err()?
        .basic_value_or("X25519 result allocation")?;
    ctx.builder()
        .build_call(op, &[out.into(), scalar.into(), point.into()], "")
        .or_llvm_err()?;
    ctx.set_register(dst.0, out);
    Ok(())
}
