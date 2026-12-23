//! The native tensor allocator issues its receipt alongside its positive reference count.
use super::*;
use verum_llvm::builder::Builder;
use verum_llvm::types::IntType;
use verum_llvm::values::{IntValue, PointerValue};

#[derive(Clone, Copy, PartialEq, Eq)]
enum SequenceInput {
    Fill,
    Real,
    Reshape,
}

/// Address an axis or element after the calling block has checked its index.
pub(super) fn word_slot<'ctx>(
    b: &Builder<'ctx>,
    word: IntType<'ctx>,
    base: PointerValue<'ctx>,
    index: IntValue<'ctx>,
    name: &str,
) -> Result<PointerValue<'ctx>> {
    // SAFETY: axis arrays have TENSOR_MAX_DIMS cells. Tensor payload indices
    // have separately been checked against the owning header's element count.
    unsafe { b.build_in_bounds_gep(word, base, &[index], name).or_llvm_err() }
}


impl<'ctx> TensorIR<'ctx> {
    /// Keep validation and diagnostics on the same atomic count as retain/release.
    fn storage_owners(
        &self,
        builder: &Builder<'ctx>,
        pointer: PointerValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        use verum_llvm::values::BasicValue;
        let count = self.load_header_i32(builder, pointer, OFF_REFCOUNT, "owners")?;
        count
            .as_instruction_value()
            .or_internal("tensor owner counter read")?
            .set_atomic_ordering(verum_llvm::AtomicOrdering::Monotonic)
            .map_err(|_| {
                super::super::error::LlvmLoweringError::internal("tensor owner counter ordering")
            })?;
        Ok(count)
    }

    pub(super) fn emit_tensor_storage_check(&self, module: &Module<'ctx>) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let signature = ctx.bool_type().fn_type(&[word.into()], false);
        let Some(function) =
            self.get_or_declare_new(module, "verum_tensor_storage_live", signature)
        else {
            return Ok(());
        };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let inspect = ctx.append_basic_block(function, "inspect_tensor");
        let refused = ctx.append_basic_block(function, "not_tensor_storage");
        builder.position_at_end(entry);
        let handle = function
            .get_first_param()
            .or_internal("tensor storage handle")?
            .into_int_value();
        let above_floor = builder
            .build_int_compare(
                IntPredicate::UGE,
                handle,
                word.const_int(super::super::target_triple::heap_floor(module), false),
                "plausible_tensor_address",
            )
            .or_llvm_err()?;
        let low_bits = builder
            .build_and(handle, word.const_int(7, false), "tensor_address_alignment")
            .or_llvm_err()?;
        let aligned = builder
            .build_int_compare(IntPredicate::EQ, low_bits, word.const_zero(), "aligned_header")
            .or_llvm_err()?;
        let plausible = builder
            .build_and(above_floor, aligned, "plausible_header")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(plausible, inspect, refused)
            .or_llvm_err()?;
        builder.position_at_end(refused);
        builder
            .build_return(Some(&ctx.bool_type().const_zero()))
            .or_llvm_err()?;
        builder.position_at_end(inspect);
        let pointer = self.handle_to_ptr(&builder, handle, "tensor_header")?;
        let count = self.storage_owners(&builder, pointer)?;
        let mut valid = builder
            .build_int_compare(
                IntPredicate::NE,
                count,
                ctx.i32_type().const_zero(),
                "has_owner",
            )
            .or_llvm_err()?;
        for (index, marker) in STORAGE_MARKER.iter().enumerate() {
            let byte = self.load_header_i8(
                &builder,
                pointer,
                OFF_STORAGE_MARKER + index as u64,
                "storage_marker",
            )?;
            let matches = builder
                .build_int_compare(
                    IntPredicate::EQ,
                    byte,
                    ctx.i8_type().const_int(u64::from(*marker), false),
                    "marker_matches",
                )
                .or_llvm_err()?;
            valid = builder
                .build_and(valid, matches, "tensor_receipt")
                .or_llvm_err()?;
        }
        builder.build_return(Some(&valid)).or_llvm_err()?;
        Ok(())
    }
}

impl<'ctx> TensorIR<'ctx> {
    /// Native scalar lanes carry f64. Apply the declared F32 precision before storing a lane.
    pub(super) fn round_real_storage(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        dtype: verum_llvm::values::IntValue<'ctx>,
        value: verum_llvm::values::FloatValue<'ctx>,
    ) -> Result<verum_llvm::values::FloatValue<'ctx>> {
        let single = builder
            .build_int_compare(
                IntPredicate::EQ,
                dtype,
                self.context
                    .i64_type()
                    .const_int(verum_vbc::dtype::DType::F32 as u64, false),
                "f32_storage",
            )
            .or_llvm_err()?;
        let narrow = builder
            .build_float_trunc(value, self.context.f32_type(), "round_f32")
            .or_llvm_err()?;
        let wide = builder
            .build_float_ext(narrow, self.context.f64_type(), "f32_lane")
            .or_llvm_err()?;
        Ok(builder
            .build_select(single, wide, value, "storage_value")
            .or_llvm_err()?
            .into_float_value())
    }

    pub(super) fn emit_tensor_fill_sequence(&self, module: &Module<'ctx>) -> Result<()> {
        self.emit_sequence_constructor(module, SequenceInput::Fill)?;
        self.emit_sequence_constructor(module, SequenceInput::Real)
    }

    pub(super) fn emit_tensor_reshape(&self, module: &Module<'ctx>) -> Result<()> {
        self.emit_sequence_constructor(module, SequenceInput::Reshape)
    }

    /// Decode and bound the shape before allocating or reading any source lanes.
    fn emit_sequence_constructor(&self, module: &Module<'ctx>, input_kind: SequenceInput) -> Result<()> {
        use verum_vbc::dtype::DType;
        let ctx = self.context;
        let word = ctx.i64_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let real = ctx.f64_type();
        let reshape = input_kind == SequenceInput::Reshape;
        let from_data = input_kind == SequenceInput::Real;
        let (name, signature) = if reshape {
            ("verum_tensor_reshape", word.fn_type(&[word.into(); 4], false))
        } else if from_data {
            (
                "verum_tensor_from_sequence",
                word.fn_type(&[word.into(); 8], false),
            )
        } else {
            (
                "verum_tensor_fill_sequence",
                word.fn_type(
                    &[
                        word.into(),
                        word.into(),
                        word.into(),
                        real.into(),
                        word.into(),
                    ],
                    false,
                ),
            )
        };
        let Some(function) = self.get_or_declare_new(module, name, signature) else {
            return Ok(());
        };
        let b = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let loop_head = ctx.append_basic_block(function, "read_shape");
        let read = ctx.append_basic_block(function, "read_axis");
        let write = ctx.append_basic_block(function, "write_axis");
        let size_check = ctx.append_basic_block(function, "check_size");
        let allocate = ctx.append_basic_block(function, "fill");
        let reject = ctx.append_basic_block(function, "invalid_shape");
        b.position_at_end(entry);
        let input = self.param_as_i64(
            &b,
            function.get_nth_param(0).or_internal("tensor shape data")?,
            "data",
        )?;
        let rank = self.param_as_i64(
            &b,
            function.get_nth_param(1).or_internal("tensor shape rank")?,
            "rank",
        )?;
        let width = self.param_as_i64(
            &b,
            function
                .get_nth_param(2)
                .or_internal("tensor shape width")?,
            "width",
        )?;
        let payload = function.get_nth_param(3).or_internal("tensor input")?;
        let dtype = if reshape {
            // The geometry accessor validates the storage receipt before reading the header.
            let read = module.get_function(geometry_function(TensorGeometryField::Dtype))
                .or_internal("tensor dtype accessor")?;
            b.build_call(read, &[payload.into(), zero.into()], "storage_dtype")
                .or_llvm_err()?
                .basic_value_or("tensor dtype")?
                .into_int_value()
        } else {
            self.param_as_i64(
                &b,
                function.get_nth_param(4).or_internal("tensor dtype")?,
                "dtype",
            )?
        };
        let shape = b
            .build_alloca(word.array_type(TENSOR_MAX_DIMS as u32), "dimensions")
            .or_llvm_err()?;
        let in_rank = b
            .build_int_compare(
                IntPredicate::ULE,
                rank,
                word.const_int(TENSOR_MAX_DIMS, false),
                "permitted_rank",
            )
            .or_llvm_err()?;
        let empty_shape = b
            .build_int_compare(IntPredicate::EQ, rank, zero, "scalar_shape")
            .or_llvm_err()?;
        let nonnull = b
            .build_int_compare(IntPredicate::NE, input, zero, "data_present")
            .or_llvm_err()?;
        let word32 = b
            .build_int_compare(IntPredicate::EQ, width, word.const_int(4, false), "word32")
            .or_llvm_err()?;
        let word64 = b
            .build_int_compare(IntPredicate::EQ, width, word.const_int(8, false), "word64")
            .or_llvm_err()?;
        let width_ok = b.build_or(word32, word64, "usize_width").or_llvm_err()?;
        let readable = b.build_and(nonnull, width_ok, "readable").or_llvm_err()?;
        let valid_source = b
            .build_or(empty_shape, readable, "valid_source")
            .or_llvm_err()?;
        let dtype_ok = b
            .build_int_compare(
                IntPredicate::ULE,
                dtype,
                word.const_int(DType::Complex128 as u64, false),
                "known_dtype",
            )
            .or_llvm_err()?;
        let valid = b
            .build_and(in_rank, valid_source, "valid_shape")
            .or_llvm_err()?;
        let valid = b.build_and(valid, dtype_ok, "valid_fill").or_llvm_err()?;
        b.build_conditional_branch(valid, loop_head, reject)
            .or_llvm_err()?;

        b.position_at_end(loop_head);
        let position = b.build_phi(word, "axis").or_llvm_err()?;
        let elements = b.build_phi(word, "bounded_product").or_llvm_err()?;
        position.add_incoming(&[(&zero, entry)]);
        elements.add_incoming(&[(&one, entry)]);
        let axis = position.as_basic_value().into_int_value();
        let count = elements.as_basic_value().into_int_value();
        let more = b
            .build_int_compare(IntPredicate::ULT, axis, rank, "has_axis")
            .or_llvm_err()?;
        b.build_conditional_branch(more, read, size_check)
            .or_llvm_err()?;
        b.position_at_end(read);
        let base = self.handle_to_ptr(&b, input, "shape_data")?;
        let offset = b.build_int_mul(axis, width, "shape_offset").or_llvm_err()?;
        // SAFETY: the live USize sequence has rank elements and axis < rank <= TENSOR_MAX_DIMS.
        let source = unsafe {
            b.build_in_bounds_gep(ctx.i8_type(), base, &[offset], "source_axis")
                .or_llvm_err()?
        };
        let cell = super::super::slice_cell::CellEnv {
            llvm: ctx,
            heap_floor: super::super::target_triple::heap_floor(module),
        };
        let extent = cell.elem_load(&b, width, source, "extent")?;
        let nonnegative = b
            .build_int_compare(IntPredicate::SGE, extent, zero, "nonnegative_extent")
            .or_llvm_err()?;
        b.build_conditional_branch(nonnegative, write, reject)
            .or_llvm_err()?;
        b.position_at_end(write);
        // SAFETY: shape has TENSOR_MAX_DIMS word slots and axis < rank <= TENSOR_MAX_DIMS.
        let dest = unsafe {
            b.build_in_bounds_gep(word, shape, &[axis], "normalized_axis")
                .or_llvm_err()?
        };
        b.build_store(dest, extent).or_llvm_err()?;
        // Saturate until a zero axis is found. Large empty shapes require no element allocation.
        let capacity = verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<u64>();
        let maximum = word.const_int(capacity as u64, false);
        let empty_axis = b
            .build_int_compare(IntPredicate::EQ, extent, zero, "zero_extent")
            .or_llvm_err()?;
        let divisor = b
            .build_select(empty_axis, one, extent, "nonzero_extent")
            .or_llvm_err()?
            .into_int_value();
        let limit = b
            .build_int_unsigned_div(maximum, divisor, "earlier_axis_limit")
            .or_llvm_err()?;
        let fits = b
            .build_int_compare(IntPredicate::ULE, count, limit, "fits_allocation")
            .or_llvm_err()?;
        let product = b.build_int_mul(count, extent, "product").or_llvm_err()?;
        let representable = b
            .build_or(empty_axis, fits, "representable")
            .or_llvm_err()?;
        let next_count = b
            .build_select(
                representable,
                product,
                word.const_int(capacity as u64 + 1, false),
                "next_count",
            )
            .or_llvm_err()?
            .into_int_value();
        let next_axis = b.build_int_add(axis, one, "next_axis").or_llvm_err()?;
        position.add_incoming(&[(&next_axis, write)]);
        elements.add_incoming(&[(&next_count, write)]);
        b.build_unconditional_branch(loop_head).or_llvm_err()?;
        b.position_at_end(size_check);
        let fits = b
            .build_int_compare(IntPredicate::ULE, count, maximum, "allocation_fits")
            .or_llvm_err()?;
        let valid = if reshape {
            let source = self.handle_to_ptr(&b, payload.into_int_value(), "source")?;
            let length = self.load_header_i64(&b, source, OFF_NUMEL, "source_count")?;
            let same = b.build_int_compare(IntPredicate::EQ, count, length, "same_count").or_llvm_err()?;
            let bytes = self.native_tensor_element_bytes(&b, dtype)?;
            let ceiling = word.const_int(verum_common::layout::MAX_ALLOCATION_SIZE as u64, false);
            let limit = b.build_int_unsigned_div(ceiling, bytes, "lane_limit").or_llvm_err()?;
            let bounded = b.build_int_compare(IntPredicate::ULE, count, limit, "fits_payload").or_llvm_err()?;
            b.build_and(same, bounded, "valid_reshape").or_llvm_err()?
        } else if from_data {
            let data = payload.into_int_value();
            let length = function
                .get_nth_param(5)
                .or_internal("tensor data length")?
                .into_int_value();
            let stride = function
                .get_nth_param(6)
                .or_internal("tensor data width")?
                .into_int_value();
            let lane = function
                .get_nth_param(7)
                .or_internal("tensor input encoding")?
                .into_int_value();
            let same = b
                .build_int_compare(IntPredicate::EQ, count, length, "same_length")
                .or_llvm_err()?;
            let empty = b
                .build_int_compare(IntPredicate::EQ, length, zero, "empty_payload")
                .or_llvm_err()?;
            let present = b
                .build_int_compare(IntPredicate::NE, data, zero, "payload_present")
                .or_llvm_err()?;
            let four = b
                .build_int_compare(
                    IntPredicate::EQ,
                    stride,
                    word.const_int(4, false),
                    "packed_lane",
                )
                .or_llvm_err()?;
            let eight = b
                .build_int_compare(
                    IntPredicate::EQ,
                    stride,
                    word.const_int(8, false),
                    "slot_lane",
                )
                .or_llvm_err()?;
            let width_ok = b.build_or(four, eight, "numeric_width").or_llvm_err()?;
            let readable = b
                .build_and(present, width_ok, "readable_data")
                .or_llvm_err()?;
            let accessible = b
                .build_or(empty, readable, "accessible_data")
                .or_llvm_err()?;
            let known = b
                .build_int_compare(
                    IntPredicate::ULE,
                    lane,
                    word.const_int(2, false),
                    "known_encoding",
                )
                .or_llvm_err()?;
            let real = b
                .build_int_compare(
                    IntPredicate::ULE,
                    dtype,
                    word.const_int(DType::F64 as u64, false),
                    "real_output",
                )
                .or_llvm_err()?;
            let numeric = b.build_and(known, real, "numeric_input").or_llvm_err()?;
            let valid = b
                .build_and(same, accessible, "valid_payload")
                .or_llvm_err()?;
            let valid = b.build_and(valid, numeric, "real_sequence").or_llvm_err()?;
            b.build_and(valid, fits, "valid_extent").or_llvm_err()?
        } else {
            fits
        };
        b.build_conditional_branch(valid, allocate, reject)
            .or_llvm_err()?;
        b.position_at_end(allocate);
        if reshape {
            self.materialize_region(module, &b, function, payload.into_int_value(), (rank, shape), None)?;
            b.position_at_end(reject);
            self.emit_failure(module, &b, "invalid tensor reshape or element count", "tensor_reshape_shape")?;
            b.build_unreachable().or_llvm_err()?;
            return Ok(());
        }
        let shape_ptr = self.ptr_to_handle(&b, shape, "shape_address")?;
        if from_data {
            self.copy_real_sequence(module, &b, function, shape_ptr, count)?;
            b.position_at_end(reject);
            self.emit_failure(
                module,
                &b,
                "invalid real tensor data, shape or dtype",
                "tensor_data_input",
            )?;
            b.build_unreachable().or_llvm_err()?;
            return Ok(());
        }
        let scalar = payload.into_float_value();
        let fill = self.get_or_declare(
            module,
            "verum_tensor_fill",
            word.fn_type(&[word.into(), word.into(), real.into(), word.into()], false),
        );
        let result = b
            .build_call(
                fill,
                &[rank.into(), shape_ptr.into(), scalar.into(), dtype.into()],
                "tensor",
            )
            .or_llvm_err()?
            .basic_value_or("tensor fill")?;
        b.build_return(Some(&result)).or_llvm_err()?;
        b.position_at_end(reject);
        self.emit_failure(
            module,
            &b,
            "invalid tensor shape, dtype or allocation extent",
            "tensor_fill_input",
        )?;
        b.build_unreachable().or_llvm_err()?;
        Ok(())
    }

    /// The caller has established shape product == data length, bounded by
    /// the allocation ceiling. The two descriptors may use different strides.
    fn copy_real_sequence(
        &self,
        module: &Module<'ctx>,
        b: &Builder<'ctx>,
        function: FunctionValue<'ctx>,
        shape: IntValue<'ctx>,
        count: IntValue<'ctx>,
    ) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let zero = word.const_zero();
        let param = |i| {
            function
                .get_nth_param(i)
                .or_internal("tensor sequence argument")
                .map(|value| value.into_int_value())
        };
        let rank = param(1)?;
        let data = param(3)?;
        let dtype = param(4)?;
        let width = param(6)?;
        let lane = param(7)?;
        let create = self.get_or_declare(
            module,
            "verum_tensor_new",
            word.fn_type(&[word.into(); 3], false),
        );
        let handle = b
            .build_call(create, &[rank.into(), shape.into(), dtype.into()], "tensor")
            .or_llvm_err()?
            .basic_value_or("tensor allocation")?
            .into_int_value();
        let failed = ctx.append_basic_block(function, "allocation_failed");
        let ready = ctx.append_basic_block(function, "payload_ready");
        let head = ctx.append_basic_block(function, "next_cell");
        let body = ctx.append_basic_block(function, "read_cell");
        let done = ctx.append_basic_block(function, "copied");
        let allocated = b
            .build_int_compare(IntPredicate::NE, handle, zero, "allocated")
            .or_llvm_err()?;
        b.build_conditional_branch(allocated, ready, failed)
            .or_llvm_err()?;
        b.position_at_end(failed);
        self.emit_failure(
            module,
            b,
            "tensor allocation failed",
            "tensor_from_sequence_allocation",
        )?;
        b.build_unreachable().or_llvm_err()?;
        b.position_at_end(ready);
        let header = self.handle_to_ptr(b, handle, "tensor_header")?;
        let output = self.load_header_ptr(b, header, OFF_DATA, "tensor_data")?;
        let base = self.handle_to_ptr(b, data, "input_data")?;
        let packed = b
            .build_int_compare(IntPredicate::EQ, width, word.const_int(4, false), "packed")
            .or_llvm_err()?;
        let floating = b
            .build_int_compare(IntPredicate::EQ, lane, zero, "float_input")
            .or_llvm_err()?;
        let signed = b
            .build_int_compare(
                IntPredicate::EQ,
                lane,
                word.const_int(1, false),
                "signed_input",
            )
            .or_llvm_err()?;
        b.build_unconditional_branch(head).or_llvm_err()?;

        b.position_at_end(head);
        let cursor = b.build_phi(word, "index").or_llvm_err()?;
        cursor.add_incoming(&[(&zero, ready)]);
        let index = cursor.as_basic_value().into_int_value();
        let more = b
            .build_int_compare(IntPredicate::ULT, index, count, "more")
            .or_llvm_err()?;
        b.build_conditional_branch(more, body, done).or_llvm_err()?;

        b.position_at_end(body);
        let offset = b
            .build_int_mul(index, width, "source_offset")
            .or_llvm_err()?;
        // SAFETY: the validated input spans count cells of width 4 or 8.
        // The loop does not dereference empty slices.
        let address = unsafe {
            b.build_in_bounds_gep(ctx.i8_type(), base, &[offset], "source_cell")
                .or_llvm_err()?
        };
        let cell = super::super::slice_cell::CellEnv {
            llvm: ctx,
            heap_floor: super::super::target_triple::heap_floor(module),
        };
        let bits = cell.elem_load(b, width, address, "tensor_input")?;
        // Packed F32 slices contain IEEE singles. List slots, including
        // widened F32 values, carry the binary64 encoding.
        let low = b
            .build_int_truncate(bits, ctx.i32_type(), "low_word")
            .or_llvm_err()?;
        let single = b
            .build_bit_cast(low, ctx.f32_type(), "single")
            .or_llvm_err()?
            .into_float_value();
        let widened = b
            .build_float_ext(single, ctx.f64_type(), "expanded")
            .or_llvm_err()?;
        let double = b
            .build_bit_cast(bits, ctx.f64_type(), "double")
            .or_llvm_err()?
            .into_float_value();
        let real = b
            .build_select(packed, widened, double, "real_lane")
            .or_llvm_err()?;
        let sign_extended = b
            .build_int_s_extend(low, word, "sign_extended")
            .or_llvm_err()?;
        let integer = b
            .build_select(packed, sign_extended, bits, "signed_number")
            .or_llvm_err()?
            .into_int_value();
        let positive = b
            .build_unsigned_int_to_float(bits, ctx.f64_type(), "unsigned_real")
            .or_llvm_err()?;
        let signed_real = b
            .build_signed_int_to_float(integer, ctx.f64_type(), "signed_real")
            .or_llvm_err()?;
        let number = b
            .build_select(signed, signed_real, positive, "int_lane")
            .or_llvm_err()?;
        let value = b
            .build_select(floating, real, number, "lane")
            .or_llvm_err()?
            .into_float_value();
        let rounded = self.round_real_storage(b, dtype, value)?;
        let target = word_slot(b, word, output, index, "destination")?;
        b.build_store(target, rounded).or_llvm_err()?;
        let next = b
            .build_int_add(index, word.const_int(1, false), "next")
            .or_llvm_err()?;
        cursor.add_incoming(&[(
            &next,
            b.get_insert_block().or_internal("sequence copy latch")?,
        )]);
        b.build_unconditional_branch(head).or_llvm_err()?;
        b.position_at_end(done);
        b.build_return(Some(&handle)).or_llvm_err()?;
        Ok(())
    }
}

use verum_vbc::instruction::TensorGeometryField;

pub(in crate::llvm) fn geometry_function(field: TensorGeometryField) -> &'static str {
    match field {
        TensorGeometryField::Rank => "verum_tensor_storage_rank",
        TensorGeometryField::Dtype => "verum_tensor_storage_dtype",
        TensorGeometryField::Extent => "verum_tensor_storage_extent",
        TensorGeometryField::Stride => "verum_tensor_storage_stride",
        TensorGeometryField::Generation => "verum_tensor_storage_generation",
        TensorGeometryField::StorageBytes => "verum_tensor_storage_bytes",
        TensorGeometryField::StorageOwners => "verum_tensor_storage_owners",
        TensorGeometryField::DataAddress => "verum_tensor_data_address",
        TensorGeometryField::DataAddressMut => "verum_tensor_data_address_mut",
    }
}

impl<'ctx> TensorIR<'ctx> {
    pub(super) fn emit_tensor_geometry(&self, module: &Module<'ctx>) -> Result<()> {
        use TensorGeometryField::{DataAddress, DataAddressMut, Dtype, Extent, Generation, Rank, StorageBytes, StorageOwners, Stride};
        let ctx = self.context;
        let word = ctx.i64_type();
        let signature = word.fn_type(&[word.into(), word.into()], false);
        let validator = module.get_function("verum_tensor_storage_live").or_internal("tensor storage receipt")?;
        for field in [Rank, Dtype, Extent, Stride, Generation, StorageBytes, StorageOwners, DataAddress, DataAddressMut] {
            let Some(function) = self.get_or_declare_new(module, geometry_function(field), signature) else { continue };
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(function, "entry");
            let inspect = ctx.append_basic_block(function, "inspect_header");
            let reject = ctx.append_basic_block(function, "invalid_tensor_geometry");
            builder.position_at_end(entry);
            let handle = function.get_first_param().or_internal("geometry storage")?.into_int_value();
            let axis = function.get_nth_param(1).or_internal("geometry axis")?.into_int_value();
            let valid = builder.build_call(validator, &[handle.into()], "live_storage").or_llvm_err()?
                .basic_value_or("storage receipt")?.into_int_value();
            builder.build_conditional_branch(valid, inspect, reject).or_llvm_err()?;
            builder.position_at_end(reject);
            self.emit_failure(module, &builder, "invalid tensor storage or geometry axis", "tensor_geometry_input")?;
            builder.build_unreachable().or_llvm_err()?;
            builder.position_at_end(inspect);
            let pointer = self.handle_to_ptr(&builder, handle, "tensor_header")?;
            let rank = self.load_header_i8(&builder, pointer, OFF_NDIM, "rank_byte")?;
            let rank = builder.build_int_z_extend(rank, word, "rank").or_llvm_err()?;
            let result = match field {
                Rank => rank,
                Dtype => {
                    let dtype = self.load_header_i8(&builder, pointer, OFF_DTYPE, "dtype_byte")?;
                    builder.build_int_z_extend(dtype, word, "dtype").or_llvm_err()?
                }
                Generation => self.load_header_i64(&builder, pointer, OFF_GENERATION, "generation")?,
                StorageBytes => {
                    let dtype = self.load_header_i8(&builder, pointer, OFF_DTYPE, "dtype_byte")?;
                    let dtype = builder.build_int_z_extend(dtype, word, "dtype").or_llvm_err()?;
                    let width = self.native_tensor_element_bytes(&builder, dtype)?;
                    let elements = self.load_header_i64(&builder, pointer, OFF_NUMEL, "elements")?;
                    // The allocator checked this product before publishing the header.
                    builder.build_int_mul(elements, width, "payload_bytes").or_llvm_err()?
                }
                StorageOwners => {
                    let data = self.load_header_ptr(&builder, pointer, OFF_DATA, "payload")?;
                    let present = builder.build_is_not_null(data, "has_payload").or_llvm_err()?;
                    let owners = self.storage_owners(&builder, pointer)?;
                    let count = builder.build_int_z_extend(owners, word, "payload_owners").or_llvm_err()?;
                    builder.build_select(present, count, word.const_zero(), "allocated_owners")
                        .or_llvm_err()?.into_int_value()
                }
                DataAddress | DataAddressMut => {
                    // Native handles point at the logical origin. Kernels currently
                    // materialize CPU storage, including for strided input views.
                    let data = self.load_header_ptr(&builder, pointer, OFF_DATA, "payload")?;
                    let count = self.load_header_i64(&builder, pointer, OFF_NUMEL, "elements")?;
                    let empty = builder.build_int_compare(IntPredicate::EQ, count, word.const_zero(), "empty").or_llvm_err()?;
                    let present = builder.build_is_not_null(data, "has_payload").or_llvm_err()?;
                    let valid = builder.build_or(empty, present, "has_origin").or_llvm_err()?;
                    let borrow = ctx.append_basic_block(function, "borrow_origin");
                    builder.build_conditional_branch(valid, borrow, reject).or_llvm_err()?;
                    builder.position_at_end(borrow);
                    if field == DataAddressMut {
                        let owners = self.storage_owners(&builder, pointer)?;
                        let unique = builder.build_int_compare(
                            IntPredicate::EQ, owners, ctx.i32_type().const_int(1, false), "unique"
                        ).or_llvm_err()?;
                        let writable = builder.build_or(empty, unique, "writable").or_llvm_err()?;
                        let access = ctx.append_basic_block(function, "unique_origin");
                        let shared = ctx.append_basic_block(function, "shared_origin");
                        builder.build_conditional_branch(writable, access, shared).or_llvm_err()?;
                        builder.position_at_end(shared);
                        self.emit_failure(module, &builder, "mutable tensor address requires unique writable storage", "shared_tensor_origin")?;
                        builder.build_unreachable().or_llvm_err()?;
                        builder.position_at_end(access);
                    }
                    let address = builder.build_ptr_to_int(data, word, "origin").or_llvm_err()?;
                    builder.build_select(empty, word.const_zero(), address, "origin_or_zero").or_llvm_err()?.into_int_value()
                }
                Extent | Stride => {
                    let in_bounds = builder.build_int_compare(IntPredicate::ULT, axis, rank, "axis_in_header").or_llvm_err()?;
                    let read = ctx.append_basic_block(function, "read_axis");
                    builder.build_conditional_branch(in_bounds, read, reject).or_llvm_err()?;
                    builder.position_at_end(read);
                    let offset = if field == Extent { OFF_SHAPE } else { OFF_STRIDES };
                    // SAFETY: the issued header stores eight i64 entries in each of these arrays.
                    let address = unsafe {
                        let base = builder.build_in_bounds_gep(ctx.i8_type(), pointer, &[word.const_int(offset, false)], "axis_fields").or_llvm_err()?;
                        builder.build_in_bounds_gep(word, base, &[axis], "axis_address").or_llvm_err()?
                    };
                    builder.build_load(word, address, "axis_value").or_llvm_err()?.into_int_value()
                }
            };
            builder.build_return(Some(&result)).or_llvm_err()?;
        }
        Ok(())
    }
}
