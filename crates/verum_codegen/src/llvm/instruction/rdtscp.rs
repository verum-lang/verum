//! Read both RDTSCP outputs from one execution on the selected x86_64 target.
use super::*;
use verum_vbc::target::{EXTENDED_CPUID_FEATURES, EXTENDED_CPUID_MAX, RDTSCP_FEATURE};

/// LLVM has no portable CPUID intrinsic. Tie the two inputs to the EAX and
/// ECX outputs and declare all four writes, including the callee-saved RBX.
fn cpuid<'ctx>(ctx: &FunctionContext<'_, 'ctx>, leaf: u32, output: u32) -> Result<IntValue<'ctx>> {
    let c = ctx.llvm_context();
    let b = ctx.builder();
    let word = c.i32_type();
    let ty = c
        .struct_type(&[word.into(); 4], false)
        .fn_type(&[word.into(), word.into()], false);
    let asm = c.create_inline_asm(
        ty,
        "cpuid".into(),
        "={ax},={bx},={cx},={dx},0,2,~{memory}".into(),
        true,
        false,
        None,
        false,
    );
    let regs = b
        .build_indirect_call(
            ty,
            asm,
            &[
                word.const_int(u64::from(leaf), false).into(),
                word.const_zero().into(),
            ],
            "cpuid",
        )
        .or_llvm_err()?
        .basic_value_or("CPUID produced no registers")?
        .into_struct_value();
    Ok(b.build_extract_value(regs, output, "cpuid_register")
        .or_llvm_err()?
        .into_int_value())
}

pub(super) fn lower<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let vbc = ctx
        .vbc_module()
        .or_internal("RDTSCP requires VBC metadata")?;
    if vbc.header.version_minor < verum_vbc::format::RDTSCP_VERSION {
        return Err(LlvmLoweringError::unsupported("RDTSCP requires VBC 2.141"));
    }
    let dst = verum_vbc::encoding::decode_rdtscp(operands, &mut 0)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    let module = ctx.get_module();
    if !target_is_x86_64(module) {
        return Err(LlvmLoweringError::unsupported(
            "RDTSCP requires an x86_64 target",
        ));
    }
    let c = ctx.llvm_context();
    let b = ctx.builder();
    let word = c.i32_type();
    let features = c.append_basic_block(ctx.function(), "rdtscp_features");
    let unavailable = c.append_basic_block(ctx.function(), "rdtscp_unsupported");
    let read = c.append_basic_block(ctx.function(), "rdtscp_read");

    let max = cpuid(ctx, EXTENDED_CPUID_MAX, 0)?;
    let available = b
        .build_int_compare(
            IntPredicate::UGE,
            max,
            word.const_int(u64::from(EXTENDED_CPUID_FEATURES), false),
            "has_extended_cpuid",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(available, features, unavailable)
        .or_llvm_err()?;
    b.position_at_end(features);
    let edx = cpuid(ctx, EXTENDED_CPUID_FEATURES, 3)?;
    let flag = b
        .build_and(
            edx,
            word.const_int(u64::from(RDTSCP_FEATURE), false),
            "rdtscp_flag",
        )
        .or_llvm_err()?;
    let supported = b
        .build_int_compare(IntPredicate::NE, flag, word.const_zero(), "has_rdtscp")
        .or_llvm_err()?;
    b.build_conditional_branch(supported, read, unavailable)
        .or_llvm_err()?;

    b.position_at_end(unavailable);
    emit_runtime_abort(
        ctx,
        "execution CPU does not support RDTSCP",
        "rdtscp_unavailable",
    )?;
    b.build_unreachable().or_llvm_err()?;

    b.position_at_end(read);
    let intrinsic = verum_llvm::intrinsics::Intrinsic::find("llvm.x86.rdtscp")
        .and_then(|op| op.get_declaration(module, &[]))
        .or_internal("LLVM does not provide llvm.x86.rdtscp")?;
    let pair = b
        .build_call(intrinsic, &[], "rdtscp")
        .or_llvm_err()?
        .basic_value_or("RDTSCP produced no values")?
        .into_struct_value();
    let timestamp = b
        .build_extract_value(pair, 0, "timestamp")
        .or_llvm_err()?
        .into_int_value();
    let aux = b
        .build_extract_value(pair, 1, "tsc_aux")
        .or_llvm_err()?
        .into_int_value();
    let aux = b
        .build_int_z_extend(aux, c.i64_type(), "tsc_aux_slot")
        .or_llvm_err()?;
    let tuple = RuntimeLowering::new(c).lower_pack(b, module, &[timestamp, aux])?;
    ctx.set_register(dst.0, tuple.into());
    ctx.set_tuple_element_types(
        dst.0,
        vec![
            TypeRef::Concrete(TypeId::U64),
            TypeRef::Concrete(TypeId::U32),
        ],
    );
    Ok(())
}
