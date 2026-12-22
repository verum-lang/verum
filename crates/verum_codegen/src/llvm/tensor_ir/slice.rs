use super::*;
use super::storage::word_slot;
use verum_llvm::builder::Builder;
use verum_llvm::values::{IntValue, PointerValue};

impl<'ctx> TensorIR<'ctx> {
    /// Materialize a rectangular slice in row-major order. Each native payload
    /// lane occupies one word. Complex128 elements have two lanes.
    pub(super) fn emit_tensor_slice(&self, module: &Module<'ctx>) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let limit = word.const_int(TENSOR_MAX_DIMS, false);
        let signature = word.fn_type(&[word.into(); 4], false);
        let Some(function) = self.get_or_declare_new(module, "verum_tensor_slice_storage", signature) else {
            return Ok(());
        };
        let b = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let header = ctx.append_basic_block(function, "read_header");
        let axes = ctx.append_basic_block(function, "axes");
        let read = ctx.append_basic_block(function, "read_bounds");
        let save = ctx.append_basic_block(function, "save_axis");
        let allocate = ctx.append_basic_block(function, "allocate");
        let invalid = ctx.append_basic_block(function, "invalid_range");

        b.position_at_end(entry);
        let parameter =
            |index| function.get_nth_param(index).map(|p| p.into_int_value()).or_internal("tensor slice operand");
        let source = parameter(0)?;
        let bounds = parameter(1)?;
        let len = parameter(2)?;
        let width = parameter(3)?;
        let starts = b.build_array_alloca(word, limit, "starts").or_llvm_err()?;
        let shape = b.build_array_alloca(word, limit, "shape").or_llvm_err()?;
        let live = module.get_function("verum_tensor_storage_live").or_internal("tensor receipt")?;
        let present = b
            .build_call(live, &[source.into()], "live")
            .or_llvm_err()?
            .basic_value_or("tensor receipt")?
            .into_int_value();
        b.build_conditional_branch(present, header, invalid).or_llvm_err()?;

        b.position_at_end(header);
        let input = self.handle_to_ptr(&b, source, "input")?;
        let rank = self.load_header_i8(&b, input, OFF_NDIM, "rank_byte")?;
        let rank = b.build_int_z_extend(rank, word, "rank").or_llvm_err()?;
        let extents = self.header_field_ptr_in_bounds(&b, input, OFF_SHAPE, "extents")?;
        let bounded = b.build_int_compare(IntPredicate::ULE, rank, limit, "supported_rank").or_llvm_err()?;
        let pairs = b.build_int_add(rank, rank, "pair_words").or_llvm_err()?;
        let paired = b.build_int_compare(IntPredicate::EQ, len, pairs, "one_pair_per_axis").or_llvm_err()?;
        let scalar = b.build_int_compare(IntPredicate::EQ, rank, zero, "scalar").or_llvm_err()?;
        let has_data = b.build_int_compare(IntPredicate::NE, bounds, zero, "has_bounds").or_llvm_err()?;
        let w32 = b.build_int_compare(IntPredicate::EQ, width, word.const_int(4, false), "w32").or_llvm_err()?;
        let w64 = b.build_int_compare(IntPredicate::EQ, width, word.const_int(8, false), "w64").or_llvm_err()?;
        let words = b.build_or(w32, w64, "usize_cells").or_llvm_err()?;
        let readable = b.build_and(has_data, words, "readable_bounds").or_llvm_err()?;
        let usable = b.build_or(scalar, readable, "usable_bounds").or_llvm_err()?;
        let matching = b.build_and(bounded, paired, "matching_rank").or_llvm_err()?;
        let valid = b.build_and(matching, usable, "valid_input").or_llvm_err()?;
        b.build_conditional_branch(valid, axes, invalid).or_llvm_err()?;

        b.position_at_end(axes);
        let axis_phi = b.build_phi(word, "axis").or_llvm_err()?;
        axis_phi.add_incoming(&[(&zero, header)]);
        let axis = axis_phi.as_basic_value().into_int_value();
        let more = b.build_int_compare(IntPredicate::ULT, axis, rank, "more_axes").or_llvm_err()?;
        b.build_conditional_branch(more, read, allocate).or_llvm_err()?;

        b.position_at_end(read);
        let pair = b.build_int_add(axis, axis, "pair_index").or_llvm_err()?;
        let offset = b.build_int_mul(pair, width, "pair_offset").or_llvm_err()?;
        let base = self.handle_to_ptr(&b, bounds, "bounds")?;
        // SAFETY: the live bounds sequence contains exactly two cells for each axis.
        let (lo_ptr, hi_ptr) = unsafe {
            let lo = b.build_in_bounds_gep(ctx.i8_type(), base, &[offset], "start_cell").or_llvm_err()?;
            let hi = b.build_in_bounds_gep(ctx.i8_type(), lo, &[width], "end_cell").or_llvm_err()?;
            (lo, hi)
        };
        let cells = super::super::slice_cell::CellEnv {
            llvm: ctx,
            heap_floor: super::super::target_triple::heap_floor(module),
        };
        let lo = cells.elem_load(&b, width, lo_ptr, "start")?;
        let hi = cells.elem_load(&b, width, hi_ptr, "end")?;
        let extent_ptr = word_slot(&b, word, extents, axis, "input_extent")?;
        let extent = b.build_load(word, extent_ptr, "extent").or_llvm_err()?.into_int_value();
        let ordered = b.build_int_compare(IntPredicate::ULE, lo, hi, "ordered").or_llvm_err()?;
        let inside = b.build_int_compare(IntPredicate::ULE, hi, extent, "inside").or_llvm_err()?;
        let valid = b.build_and(ordered, inside, "valid_range").or_llvm_err()?;
        b.build_conditional_branch(valid, save, invalid).or_llvm_err()?;

        b.position_at_end(save);
        let count = b.build_int_sub(hi, lo, "axis_count").or_llvm_err()?;
        b.build_store(word_slot(&b, word, starts, axis, "saved_start")?, lo).or_llvm_err()?;
        b.build_store(word_slot(&b, word, shape, axis, "saved_extent")?, count).or_llvm_err()?;
        let next = b.build_int_add(axis, one, "next_axis").or_llvm_err()?;
        axis_phi.add_incoming(&[(&next, save)]);
        b.build_unconditional_branch(axes).or_llvm_err()?;

        b.position_at_end(allocate);
        self.materialize_region(module, &b, function, source, (rank, shape), Some(starts))?;
        b.position_at_end(invalid);
        self.emit_failure(module, &b, "tensor slice is outside its axes", "tensor_slice_bounds")?;
        b.build_unreachable().or_llvm_err()?;
        Ok(())
    }

    /// The caller has validated the source receipt and destination dimensions.
    /// A slice uses its starts and output shape to enumerate a source rectangle.
    /// A reshape enumerates the full source in logical order, independent of
    /// its destination rank. Both produce independently owned row-major storage.
    pub(super) fn materialize_region(
        &self,
        module: &Module<'ctx>,
        b: &Builder<'ctx>,
        function: FunctionValue<'ctx>,
        source: IntValue<'ctx>,
        destination: (IntValue<'ctx>, PointerValue<'ctx>),
        starts: Option<PointerValue<'ctx>>,
    ) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let (output_rank, output_shape) = destination;
        let allocate = ctx.append_basic_block(function, "allocate_output");
        let coordinate = ctx.append_basic_block(function, "nonempty_dimension");
        let storage = ctx.append_basic_block(function, "result_storage");
        let elements = ctx.append_basic_block(function, "elements");
        let coordinates = ctx.append_basic_block(function, "coordinates");
        let dimension = ctx.append_basic_block(function, "dimension");
        let step = ctx.append_basic_block(function, "advance_coordinate");
        let address = ctx.append_basic_block(function, "check_source_index");
        let copy = ctx.append_basic_block(function, "copy_word");
        let done = ctx.append_basic_block(function, "done");
        let invalid = ctx.append_basic_block(function, "invalid_region");
        let failed = ctx.append_basic_block(function, "allocation_failed");
        let input = self.handle_to_ptr(b, source, "input")?;
        let rank = self.load_header_i8(b, input, OFF_NDIM, "rank_byte")?;
        let rank = b.build_int_z_extend(rank, word, "rank").or_llvm_err()?;
        let dtype = self.load_header_i8(b, input, OFF_DTYPE, "dtype_byte")?;
        let dtype = b.build_int_z_extend(dtype, word, "dtype").or_llvm_err()?;
        let input_count = self.load_header_i64(b, input, OFF_NUMEL, "input_count")?;
        let element_bytes = self.native_tensor_element_bytes(b, dtype)?;
        let words_per_element = b.build_int_unsigned_div(element_bytes, word.const_int(8, false), "words_per_element").or_llvm_err()?;
        let strides = self.header_field_ptr_in_bounds(b, input, OFF_STRIDES, "strides")?;
        let shape = if starts.is_some() {
            output_shape
        } else {
            self.header_field_ptr_in_bounds(b, input, OFF_SHAPE, "source_shape")?
        };
        let bounded = b.build_int_compare(
            IntPredicate::ULE, rank, word.const_int(TENSOR_MAX_DIMS, false), "bounded_source_rank",
        ).or_llvm_err()?;
        b.build_conditional_branch(bounded, allocate, invalid).or_llvm_err()?;

        b.position_at_end(allocate);
        let allocator = module.get_function("verum_tensor_new").or_internal("tensor allocator")?;
        let shape_address = self.ptr_to_handle(b, output_shape, "shape_address")?;
        let result = b
            .build_call(allocator, &[output_rank.into(), shape_address.into(), dtype.into()], "result")
            .or_llvm_err()?
            .basic_value_or("slice result")?
            .into_int_value();
        let allocated = b.build_int_compare(IntPredicate::NE, result, zero, "allocated").or_llvm_err()?;
        b.build_conditional_branch(allocated, storage, failed).or_llvm_err()?;

        b.position_at_end(storage);
        let output = self.handle_to_ptr(b, result, "output")?;
        let output_count = self.load_header_i64(b, output, OFF_NUMEL, "output_count")?;
        let source_data = self.load_header_ptr(b, input, OFF_DATA, "source_data")?;
        let result_data = self.load_header_ptr(b, output, OFF_DATA, "result_data")?;
        b.build_unconditional_branch(elements).or_llvm_err()?;

        b.position_at_end(elements);
        let index_phi = b.build_phi(word, "output_index").or_llvm_err()?;
        index_phi.add_incoming(&[(&zero, storage)]);
        let index = index_phi.as_basic_value().into_int_value();
        let more = b.build_int_compare(IntPredicate::ULT, index, output_count, "more_elements").or_llvm_err()?;
        b.build_conditional_branch(more, coordinates, done).or_llvm_err()?;

        b.position_at_end(coordinates);
        let axis_phi = b.build_phi(word, "remaining_axes").or_llvm_err()?;
        let quotient_phi = b.build_phi(word, "remaining_index").or_llvm_err()?;
        let offset_phi = b.build_phi(word, "source_index").or_llvm_err()?;
        axis_phi.add_incoming(&[(&rank, elements)]);
        quotient_phi.add_incoming(&[(&index, elements)]);
        offset_phi.add_incoming(&[(&zero, elements)]);
        let axes_left = axis_phi.as_basic_value().into_int_value();
        let quotient = quotient_phi.as_basic_value().into_int_value();
        let source_index = offset_phi.as_basic_value().into_int_value();
        let more = b.build_int_compare(IntPredicate::NE, axes_left, zero, "has_dimension").or_llvm_err()?;
        b.build_conditional_branch(more, dimension, address).or_llvm_err()?;

        b.position_at_end(dimension);
        let axis = b.build_int_sub(axes_left, one, "dimension").or_llvm_err()?;
        let extent = b
            .build_load(word, word_slot(b, word, shape, axis, "extent_cell")?, "output_extent")
            .or_llvm_err()?
            .into_int_value();
        let nonzero = b.build_int_compare(IntPredicate::NE, extent, zero, "nonempty_axis").or_llvm_err()?;
        b.build_conditional_branch(nonzero, coordinate, invalid).or_llvm_err()?;
        b.position_at_end(coordinate);
        let start = if let Some(starts) = starts {
            b.build_load(word, word_slot(b, word, starts, axis, "start_cell")?, "start")
                .or_llvm_err()?
                .into_int_value()
        } else {
            zero
        };
        let stride = b
            .build_load(word, word_slot(b, word, strides, axis, "stride_cell")?, "stride")
            .or_llvm_err()?
            .into_int_value();
        // An empty result never enters this loop, so every extent is positive.
        let coord = b.build_int_unsigned_rem(quotient, extent, "coordinate").or_llvm_err()?;
        let coord = b.build_int_add(start, coord, "source_coordinate").or_llvm_err()?;
        let next_quotient = b.build_int_unsigned_div(quotient, extent, "outer_index").or_llvm_err()?;
        // The native header owns a flat allocation of input_count lanes. Check
        // the sum before multiplication, including zero-stride dimensions.
        let remaining = b.build_int_sub(input_count, source_index, "remaining_lanes").or_llvm_err()?;
        let last = b.build_int_sub(remaining, one, "last_offset").or_llvm_err()?;
        let broadcast = b.build_int_compare(IntPredicate::EQ, stride, zero, "zero_stride").or_llvm_err()?;
        let divisor = b.build_select(broadcast, one, stride, "positive_divisor").or_llvm_err()?.into_int_value();
        let max_coord = b.build_int_unsigned_div(last, divisor, "last_coordinate").or_llvm_err()?;
        let fits = b.build_int_compare(IntPredicate::ULE, coord, max_coord, "offset_fits").or_llvm_err()?;
        let fits = b.build_or(broadcast, fits, "valid_offset").or_llvm_err()?;
        let live_lane =
            b.build_int_compare(IntPredicate::ULT, source_index, input_count, "live_lane").or_llvm_err()?;
        let valid = b.build_and(live_lane, fits, "valid_coordinate").or_llvm_err()?;
        b.build_conditional_branch(valid, step, invalid).or_llvm_err()?;

        b.position_at_end(step);
        let delta = b.build_int_mul(coord, stride, "dimension_offset").or_llvm_err()?;
        let next_offset = b.build_int_add(source_index, delta, "next_offset").or_llvm_err()?;
        axis_phi.add_incoming(&[(&axis, step)]);
        quotient_phi.add_incoming(&[(&next_quotient, step)]);
        offset_phi.add_incoming(&[(&next_offset, step)]);
        b.build_unconditional_branch(coordinates).or_llvm_err()?;

        b.position_at_end(address);
        let in_bounds =
            b.build_int_compare(IntPredicate::ULT, source_index, input_count, "in_bounds").or_llvm_err()?;
        b.build_conditional_branch(in_bounds, copy, invalid).or_llvm_err()?;

        b.position_at_end(copy);
        let src_index = b.build_int_mul(source_index, words_per_element, "source_word").or_llvm_err()?;
        let dst_index = b.build_int_mul(index, words_per_element, "result_word").or_llvm_err()?;
        let src = word_slot(b, word, source_data, src_index, "source_lane")?;
        let dest = word_slot(b, word, result_data, dst_index, "result_lane")?;
        b.build_memcpy(dest, 8, src, 8, element_bytes).or_llvm_err()?;
        let next = b.build_int_add(index, one, "next_element").or_llvm_err()?;
        index_phi.add_incoming(&[(&next, copy)]);
        b.build_unconditional_branch(elements).or_llvm_err()?;

        b.position_at_end(done);
        b.build_return(Some(&result)).or_llvm_err()?;
        b.position_at_end(invalid);
        self.emit_failure(module, b, "invalid tensor region or stride", "tensor_region_bounds")?;
        b.build_unreachable().or_llvm_err()?;
        b.position_at_end(failed);
        self.emit_failure(module, b, "tensor materialization allocation failed", "tensor_region_allocation")?;
        b.build_unreachable().or_llvm_err()?;
        Ok(())
    }
}
