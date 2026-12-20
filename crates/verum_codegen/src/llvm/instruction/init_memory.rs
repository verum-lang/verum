//! Declared storage initialization (`Instruction::InitMemory`) lowering for Tier-1 LLVM.
//!
//! Shares layout authority with `verum_vbc::type_layout::storage_init_layout` so
//! both tiers allocate identical packed arrays, slot arrays, records, tuples, and
//! scalars and reject unsupported layouts identically.
use super::*;
use verum_vbc::type_layout::{StorageInitLayout, ZeroScalar, storage_init_layout};

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    type_ref: &TypeRef,
    zeroed: bool,
) -> Result<()> {
    let vbc_mod = ctx.vbc_module().ok_or_else(|| {
        LlvmLoweringError::unsupported("InitMemory requires a VBC module type table")
    })?;
    let Some(layout) = storage_init_layout(vbc_mod, type_ref)
        .map_err(|reason| LlvmLoweringError::TypeLowering(reason.into()))?
    else {
        if type_ref.is_generic() {
            // Unspecialized generic templates (`core.intrinsics.memory.{zeroed,uninit}`)
            // can coexist with their monomorphized specializations when reached via
            // mount aliases. Refuse any unspecialized call at runtime just like
            // `ScalarBitcast`, `TypeIdentity`, `TypeLayout`, and `LoadT` (T5654).
            return refuse_unresolved_witness(ctx, dst);
        }
        return Err(LlvmLoweringError::unsupported(
            "InitMemory requires a concrete type in Tier-1 lowering",
        ));
    };
    let value = emit_layout(ctx, &layout, zeroed, 0)?;
    match &layout {
        StorageInitLayout::Scalar(ZeroScalar::Unit) => {
            set_unit_register(ctx, dst);
        }
        StorageInitLayout::Scalar(ZeroScalar::Bool) => {
            ctx.set_register(dst.0, value);
            ctx.mark_bool_register(dst.0);
        }
        StorageInitLayout::Scalar(ZeroScalar::Float) => {
            ctx.set_register(dst.0, value);
            ctx.mark_float_register(dst.0);
        }
        StorageInitLayout::SlotArray { .. } => {
            ctx.set_register(dst.0, value);
            ctx.mark_list_register(dst.0);
        }
        StorageInitLayout::Record { type_id, fields } => {
            ctx.set_register(dst.0, value);
            if value.is_pointer_value() {
                ctx.record_reference_site_at(
                    crate::llvm::native_call::ReferenceSiteKind::RecordAllocation {
                        fields: fields.len() as u32,
                    },
                    value.into_pointer_value().as_instruction_value(),
                );
            }
            if std::env::var("VERUM_AOT_CLONE_COPY").as_deref() != Ok("0") {
                ctx.set_obj_alloc_size(
                    dst.0,
                    RuntimeLowering::OBJECT_HEADER_SIZE + (fields.len() as u64) * 8,
                );
            }
            if type_id.0 == 517 {
                ctx.mark_range_register(dst.0);
            }
            if let Some(vbc_mod) = ctx.vbc_module()
                && let Some(type_name) = vbc_mod.get_type_name(*type_id)
                && !is_primitive_type_name(&type_name)
            {
                ctx.set_obj_register_type(dst.0, type_name);
            }
        }
        _ => {
            ctx.set_register(dst.0, value);
        }
    }
    Ok(())
}

fn emit_layout<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    layout: &StorageInitLayout,
    zeroed: bool,
    depth: usize,
) -> Result<BasicValueEnum<'ctx>> {
    if depth >= 64 {
        return Err(LlvmLoweringError::TypeLowering(
            "InitMemory layout nesting exceeds depth limit".into(),
        ));
    }
    match layout {
        StorageInitLayout::Scalar(scalar) => Ok(match scalar {
            ZeroScalar::Unit | ZeroScalar::Int | ZeroScalar::Char | ZeroScalar::RawPtr => {
                ctx.types().i64_type().const_zero().into()
            }
            ZeroScalar::Bool => ctx.types().bool_type().const_int(0, false).into(),
            ZeroScalar::Int128 { .. } => ctx.llvm_context().i128_type().const_zero().into(),
            ZeroScalar::Float => ctx.types().f64_type().const_float(0.0).into(),
        }),
        StorageInitLayout::PackedByteArray { length } => {
            emit_packed_buffer(ctx, *length, "init_byte_array")
        }
        StorageInitLayout::PackedTypedArray { width, length, .. } => {
            let total_bytes = length
                .checked_mul(*width as u64)
                .filter(|&n| n <= isize::MAX as u64)
                .ok_or_else(|| LlvmLoweringError::TypeLowering("array storage size overflow".into()))?;
            emit_packed_buffer(ctx, total_bytes, "init_typed_array")
        }
        StorageInitLayout::SlotArray { element, length } => {
            let runtime = RuntimeLowering::new(ctx.llvm_context());
            let list_ptr = runtime.lower_new_list_with_capacity(
                ctx.builder(),
                ctx.get_module(),
                *length,
            )?;
            if *length > 0 {
                let llvm_ctx = ctx.llvm_context();
                let i64_ty = ctx.types().i64_type();
                let cur_bb = ctx
                    .builder()
                    .get_insert_block()
                    .or_internal("InitMemory SlotArray: no insert block")?;
                let func = cur_bb
                    .get_parent()
                    .or_internal("InitMemory SlotArray: block has no parent")?;
                let bb_check = llvm_ctx.append_basic_block(func, "init_arr_check");
                let bb_body = llvm_ctx.append_basic_block(func, "init_arr_body");
                let bb_done = llvm_ctx.append_basic_block(func, "init_arr_done");

                let zero = i64_ty.const_zero();
                let one = i64_ty.const_int(1, false);
                let bound = i64_ty.const_int(*length, false);
                ctx.builder().build_unconditional_branch(bb_check).or_llvm_err()?;

                ctx.builder().position_at_end(bb_check);
                let i_phi = ctx.builder().build_phi(i64_ty, "init_arr_i").or_llvm_err()?;
                i_phi.add_incoming(&[(&zero, cur_bb)]);
                let iv = i_phi.as_basic_value().into_int_value();
                let more = ctx
                    .builder()
                    .build_int_compare(IntPredicate::ULT, iv, bound, "init_arr_more")
                    .or_llvm_err()?;
                ctx.builder()
                    .build_conditional_branch(more, bb_body, bb_done)
                    .or_llvm_err()?;

                ctx.builder().position_at_end(bb_body);
                let elem_val = emit_layout(ctx, element, zeroed, depth + 1)?;
                runtime.lower_list_push(ctx.builder(), ctx.get_module(), list_ptr, elem_val)?;
                let next_i = ctx.builder().build_int_add(iv, one, "init_arr_next").or_llvm_err()?;
                let latch_bb = ctx
                    .builder()
                    .get_insert_block()
                    .or_internal("InitMemory SlotArray: no latch block")?;
                i_phi.add_incoming(&[(&next_i, latch_bb)]);
                ctx.builder().build_unconditional_branch(bb_check).or_llvm_err()?;

                ctx.builder().position_at_end(bb_done);
            }
            Ok(list_ptr.into())
        }
        StorageInitLayout::Record { type_id, fields } => {
            let mut field_words = Vec::with_capacity(fields.len());
            for field in fields {
                let val = emit_layout(ctx, field, zeroed, depth + 1)?;
                let word = as_i64(ctx, val, "init_field_word")?;
                field_words.push(word);
            }
            let runtime = RuntimeLowering::new(ctx.llvm_context());
            let field_count = fields.len() as u32;
            let obj_ptr = runtime.lower_new_object(ctx.builder(), ctx.get_module(), field_count)?;
            let i32_type = ctx.types().context().i32_type();
            let i8_type = ctx.types().i8_type();
            let i64_type = ctx.types().i64_type();
            ctx.builder()
                .build_store(obj_ptr, i32_type.const_int(type_id.0 as u64, false))
                .or_llvm_err()?;
            // SAFETY: in-bounds GEP within the 24-byte object header.
            let size_slot = unsafe {
                ctx.builder()
                    .build_in_bounds_gep(
                        i8_type,
                        obj_ptr,
                        &[i64_type.const_int(12, false)],
                        "init_hdr_size",
                    )
                    .or_llvm_err()?
            };
            let total = RuntimeLowering::OBJECT_HEADER_SIZE + (field_count as u64) * 8;
            ctx.builder()
                .build_store(size_slot, i32_type.const_int(total, false))
                .or_llvm_err()?;
            for (index, word) in field_words.into_iter().enumerate() {
                let byte_offset = RuntimeLowering::OBJECT_HEADER_SIZE + (index as u64) * 8;
                // SAFETY: in-bounds GEP to field slot `index < field_count`.
                let field_ptr = unsafe {
                    ctx.builder()
                        .build_in_bounds_gep(
                            i8_type,
                            obj_ptr,
                            &[i64_type.const_int(byte_offset, false)],
                            "init_field_slot",
                        )
                        .or_llvm_err()?
                };
                ctx.builder().build_store(field_ptr, word).or_llvm_err()?;
            }
            Ok(obj_ptr.into())
        }
        StorageInitLayout::Tuple(elements) => {
            let mut elem_words = Vec::with_capacity(elements.len());
            for element in elements {
                let val = emit_layout(ctx, element, zeroed, depth + 1)?;
                let word = as_i64(ctx, val, "init_tuple_word")?;
                elem_words.push(word);
            }
            let runtime = RuntimeLowering::new(ctx.llvm_context());
            let tuple_ptr = runtime.lower_pack(ctx.builder(), ctx.get_module(), &elem_words)?;
            Ok(tuple_ptr.into())
        }
    }
}

fn emit_packed_buffer<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    total_bytes: u64,
    label: &str,
) -> Result<BasicValueEnum<'ctx>> {
    let module = ctx.get_module();
    let ptr_ty = ctx.types().ptr_type();
    let i64_ty = ctx.types().i64_type();
    let i8_ty = ctx.types().i8_type();
    let bool_ty = ctx.types().bool_type();
    let void_ty = ctx.types().void_type();

    let size = i64_ty.const_int(total_bytes, false);
    let alloc_fn_ty = ptr_ty.fn_type(&[i64_ty.into()], false);
    let alloc_fn = module
        .get_function("verum_cbgr_allocate")
        .unwrap_or_else(|| module.add_function("verum_cbgr_allocate", alloc_fn_ty, None));
    let result = ctx
        .builder()
        .build_call(alloc_fn, &[size.into()], label)
        .or_llvm_err()?
        .basic_value_or("InitMemory: expected allocation pointer")?;

    if total_bytes > 0 {
        let memset_ty = void_ty.fn_type(
            &[ptr_ty.into(), i8_ty.into(), i64_ty.into(), bool_ty.into()],
            false,
        );
        let memset_fn = crate::llvm::error::get_or_declare_function(
            ctx.get_module(),
            "llvm.memset.p0.i64",
            memset_ty,
        );
        let _ = ctx.builder().build_call(
            memset_fn,
            &[
                result.into(),
                i8_ty.const_zero().into(),
                size.into(),
                bool_ty.const_zero().into(),
            ],
            "init_zero_fill",
        );
    }
    Ok(result)
}
