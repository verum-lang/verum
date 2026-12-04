use super::storage::word_slot;
use super::*;
use verum_llvm::builder::Builder;
use verum_llvm::values::IntValue;
use verum_vbc::dtype::DType;

impl<'ctx> TensorIR<'ctx> {
    /// A native real or integer occupies one word. Complex128 stores a pair of words.
    pub(super) fn native_tensor_element_bytes(
        &self,
        b: &Builder<'ctx>,
        dtype: IntValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        let word = self.context.i64_type();
        let paired = b
            .build_int_compare(
                IntPredicate::EQ,
                dtype,
                word.const_int(DType::Complex128 as u64, false),
                "complex128",
            )
            .or_llvm_err()?;
        Ok(b.build_select(
            paired,
            word.const_int(16, false),
            word.const_int(8, false),
            "element_bytes",
        )
        .or_llvm_err()?
        .into_int_value())
    }

    /// First materialize the complete logical source using the checked slice kernel.
    /// Reshape its private header in place, retaining every real/imaginary bit.
    pub(super) fn emit_tensor_complex_components(
        &self,
        module: &Module<'ctx>,
        pack: bool,
    ) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let two = word.const_int(2, false);
        let (name, source_dtype, target_dtype) = if pack {
            (
                "verum_tensor_pack_complex128",
                DType::F64,
                DType::Complex128,
            )
        } else {
            (
                "verum_tensor_unpack_complex128",
                DType::Complex128,
                DType::F64,
            )
        };
        let signature = word.fn_type(&[word.into()], false);
        let Some(function) = self.get_or_declare_new(module, name, signature) else {
            return Ok(());
        };
        let b = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let header = ctx.append_basic_block(function, "checked_header");
        let geometry = ctx.append_basic_block(function, "checked_geometry");
        let materialize = ctx.append_basic_block(function, "materialize");
        let invalid = ctx.append_basic_block(function, "invalid_layout");
        b.position_at_end(entry);
        let source = function
            .get_first_param()
            .or_internal("complex components input")?
            .into_int_value();
        let bounds = b
            .build_array_alloca(word, word.const_int(TENSOR_MAX_DIMS * 2, false), "bounds")
            .or_llvm_err()?;
        let live = module
            .get_function("verum_tensor_storage_live")
            .or_internal("tensor storage receipt")?;
        let live = b
            .build_call(live, &[source.into()], "live")
            .or_llvm_err()?
            .basic_value_or("tensor receipt")?
            .into_int_value();
        b.build_conditional_branch(live, header, invalid)
            .or_llvm_err()?;

        b.position_at_end(header);
        let input = self.handle_to_ptr(&b, source, "header")?;
        let rank_byte = self.load_header_i8(&b, input, OFF_NDIM, "rank_byte")?;
        let rank = b
            .build_int_z_extend(rank_byte, word, "rank")
            .or_llvm_err()?;
        let dtype = self.load_header_i8(&b, input, OFF_DTYPE, "dtype")?;
        let dtype_ok = b
            .build_int_compare(
                IntPredicate::EQ,
                dtype,
                ctx.i8_type().const_int(source_dtype as u64, false),
                "expected_dtype",
            )
            .or_llvm_err()?;
        let count = self.load_header_i64(&b, input, OFF_NUMEL, "input_count")?;
        let limit = word.const_int((i64::MAX as u64) / (source_dtype.size() as u64), false);
        let count_ok = b
            .build_int_compare(IntPredicate::ULE, count, limit, "fits_storage")
            .or_llvm_err()?;
        let maximum = word.const_int(TENSOR_MAX_DIMS - u64::from(!pack), false);
        let rank_ok = b
            .build_int_compare(IntPredicate::ULE, rank, maximum, "rank_fits")
            .or_llvm_err()?;
        let rank_ok = if pack {
            let nonzero = b
                .build_int_compare(IntPredicate::NE, rank, zero, "has_component_axis")
                .or_llvm_err()?;
            b.build_and(rank_ok, nonzero, "packable_rank")
                .or_llvm_err()?
        } else {
            rank_ok
        };
        let valid = b
            .build_and(dtype_ok, rank_ok, "type_and_rank")
            .or_llvm_err()?;
        let valid = b.build_and(valid, count_ok, "valid_layout").or_llvm_err()?;
        b.build_conditional_branch(valid, geometry, invalid)
            .or_llvm_err()?;

        b.position_at_end(geometry);
        let shape = self.header_field_ptr_in_bounds(&b, input, OFF_SHAPE, "shape")?;
        if pack {
            let last = b.build_int_sub(rank, one, "last_axis").or_llvm_err()?;
            let address = word_slot(&b, word, shape, last, "extent_cell")?;
            let extent = b
                .build_load(word, address, "last_extent")
                .or_llvm_err()?
                .into_int_value();
            let paired = b
                .build_int_compare(IntPredicate::EQ, extent, two, "paired_axis")
                .or_llvm_err()?;
            b.build_conditional_branch(paired, materialize, invalid)
                .or_llvm_err()?;
        } else {
            b.build_unconditional_branch(materialize).or_llvm_err()?;
        }
        b.position_at_end(materialize);
        for axis in 0..TENSOR_MAX_DIMS {
            let start = word_slot(&b, word, bounds, word.const_int(2 * axis, false), "begin")?;
            let stop = word_slot(&b, word, bounds, word.const_int(2 * axis + 1, false), "end")?;
            let extent = self.load_header_i64(&b, input, OFF_SHAPE + 8 * axis, "extent")?;
            b.build_store(start, zero).or_llvm_err()?;
            b.build_store(stop, extent).or_llvm_err()?;
        }
        let length = b.build_int_mul(rank, two, "bounds_count").or_llvm_err()?;
        let pointer = self.ptr_to_handle(&b, bounds, "bounds_ptr")?;
        let slice = module
            .get_function("verum_tensor_slice_storage")
            .or_internal("tensor materialization")?;
        let result = b
            .build_call(
                slice,
                &[
                    source.into(),
                    pointer.into(),
                    length.into(),
                    word.const_int(8, false).into(),
                ],
                "materialized",
            )
            .or_llvm_err()?
            .basic_value_or("component storage")?
            .into_int_value();
        let output = self.handle_to_ptr(&b, result, "new_header")?;
        let rank_out = if pack {
            b.build_int_sub(rank, one, "complex_rank")
        } else {
            b.build_int_add(rank, one, "component_rank")
        }
        .or_llvm_err()?;
        let count_out = if pack {
            b.build_int_unsigned_div(count, two, "complex_count")
        } else {
            b.build_int_mul(count, two, "component_count")
        }
        .or_llvm_err()?;
        for axis in 0..TENSOR_MAX_DIMS {
            let n = word.const_int(axis, false);
            let active = b
                .build_int_compare(IntPredicate::ULT, n, rank_out, "output_axis")
                .or_llvm_err()?;
            let stride =
                self.load_header_i64(&b, output, OFF_STRIDES + 8 * axis, "input_stride")?;
            let converted = if pack {
                b.build_int_unsigned_div(stride, two, "complex_stride")
            } else {
                b.build_int_mul(stride, two, "scalar_stride")
            }
            .or_llvm_err()?;
            let extent = self.load_header_i64(&b, output, OFF_SHAPE + 8 * axis, "copied_extent")?;
            let (stride, extent) = if pack {
                (converted, extent)
            } else {
                let last = b
                    .build_int_compare(IntPredicate::EQ, n, rank, "component_axis")
                    .or_llvm_err()?;
                (
                    b.build_select(last, one, converted, "output_stride")
                        .or_llvm_err()?
                        .into_int_value(),
                    b.build_select(last, two, extent, "output_extent")
                        .or_llvm_err()?
                        .into_int_value(),
                )
            };
            let stride = b
                .build_select(active, stride, zero, "stored_stride")
                .or_llvm_err()?
                .into_int_value();
            let extent = b
                .build_select(active, extent, zero, "stored_extent")
                .or_llvm_err()?
                .into_int_value();
            self.store_header_i64(&b, output, OFF_STRIDES + 8 * axis, stride, "stride")?;
            self.store_header_i64(&b, output, OFF_SHAPE + 8 * axis, extent, "extent")?;
        }
        let rank_out = b
            .build_int_truncate(rank_out, ctx.i8_type(), "stored_rank")
            .or_llvm_err()?;
        self.store_header_i8(&b, output, OFF_NDIM, rank_out, "rank")?;
        self.store_header_i8(
            &b,
            output,
            OFF_DTYPE,
            ctx.i8_type().const_int(target_dtype as u64, false),
            "dtype",
        )?;
        self.store_header_i64(&b, output, OFF_NUMEL, count_out, "numel")?;
        b.build_return(Some(&result)).or_llvm_err()?;
        b.position_at_end(invalid);
        self.emit_failure(
            module,
            &b,
            "invalid dtype, shape or storage for complex128 tensor components",
            name,
        )?;
        b.build_unreachable().or_llvm_err()?;
        Ok(())
    }
}
