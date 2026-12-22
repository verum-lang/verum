use super::*;
use verum_vbc::dtype::DType;

impl<'ctx> TensorIR<'ctx> {
    /// Read the integer bytes of a rank-one tensor in its native descriptor.
    pub(super) fn emit_tensor_index_value(&self, module: &Module<'ctx>) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let byte = ctx.i8_type();
        let signature = word.fn_type(&[word.into(), word.into()], false);
        let Some(function) = self.get_or_declare_new(module, "verum_tensor_index_value", signature)
        else {
            return Ok(());
        };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let header = ctx.append_basic_block(function, "header");
        let read = ctx.append_basic_block(function, "read");
        let result = ctx.append_basic_block(function, "result");
        let reject = ctx.append_basic_block(function, "invalid");

        builder.position_at_end(entry);
        let handle = self.param_as_i64(
            &builder,
            function.get_nth_param(0).or_internal("missing tensor")?,
            "tensor",
        )?;
        let index = self.param_as_i64(
            &builder,
            function.get_nth_param(1).or_internal("missing index")?,
            "index",
        )?;
        let receipt = module
            .get_function("verum_tensor_storage_live")
            .or_internal("tensor storage receipt")?;
        let present = builder
            .build_call(receipt, &[handle.into()], "live_tensor")
            .or_llvm_err()?
            .basic_value_or("tensor storage receipt")?
            .into_int_value();
        builder
            .build_conditional_branch(present, header, reject)
            .or_llvm_err()?;

        builder.position_at_end(header);
        let record = self.handle_to_ptr(&builder, handle, "header")?;
        let rank = self.load_header_i8(&builder, record, OFF_NDIM, "rank")?;
        let dtype = self.load_header_i8(&builder, record, OFF_DTYPE, "dtype")?;
        let length = self.load_header_i64(&builder, record, OFF_NUMEL, "length")?;
        let stride = self.load_header_i64(&builder, record, OFF_STRIDES, "stride")?;
        let data = self.load_header_ptr(&builder, record, OFF_DATA, "data")?;
        let vector = builder
            .build_int_compare(IntPredicate::EQ, rank, byte.const_int(1, false), "vector")
            .or_llvm_err()?;
        let signed = builder
            .build_int_compare(
                IntPredicate::EQ,
                dtype,
                byte.const_int(DType::I64 as u64, false),
                "signed",
            )
            .or_llvm_err()?;
        let unsigned = builder
            .build_int_compare(
                IntPredicate::EQ,
                dtype,
                byte.const_int(DType::U64 as u64, false),
                "unsigned",
            )
            .or_llvm_err()?;
        let integer = builder
            .build_or(signed, unsigned, "integer")
            .or_llvm_err()?;
        let in_range = builder
            .build_int_compare(IntPredicate::ULT, index, length, "in_range")
            .or_llvm_err()?;
        let storage = builder.build_is_not_null(data, "storage").or_llvm_err()?;
        let layout = builder.build_and(vector, integer, "layout").or_llvm_err()?;
        let live = builder.build_and(in_range, storage, "live").or_llvm_err()?;
        // Native constructors materialize the backing in this allocation. Bound
        // the physical offset before multiplying the logical index by the stride.
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let broadcast = builder
            .build_int_compare(IntPredicate::EQ, stride, zero, "broadcast")
            .or_llvm_err()?;
        let divisor = builder
            .build_select(broadcast, one, stride, "divisor")
            .or_llvm_err()?
            .into_int_value();
        let last = builder.build_int_sub(length, one, "last").or_llvm_err()?;
        let limit = builder
            .build_int_unsigned_div(last, divisor, "last_index")
            .or_llvm_err()?;
        let in_backing = builder
            .build_int_compare(IntPredicate::ULE, index, limit, "in_backing")
            .or_llvm_err()?;
        let valid = builder
            .build_and(layout, live, "valid_operand")
            .or_llvm_err()?;
        let valid = builder
            .build_and(valid, in_backing, "valid_offset")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(valid, read, reject)
            .or_llvm_err()?;

        builder.position_at_end(read);
        let offset = builder
            .build_int_mul(index, stride, "offset")
            .or_llvm_err()?;
        // SAFETY: dtype identifies eight-byte elements and the logical and physical
        // indices were checked against this materialized native allocation.
        let cell = unsafe {
            builder
                .build_in_bounds_gep(word, data, &[offset], "index_cell")
                .or_llvm_err()?
        };
        let value = builder
            .build_load(word, cell, "value")
            .or_llvm_err()?
            .into_int_value();
        let nonnegative = builder
            .build_int_compare(IntPredicate::SGE, value, zero, "nonnegative")
            .or_llvm_err()?;
        let accepted = builder
            .build_or(unsigned, nonnegative, "accepted")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(accepted, result, reject)
            .or_llvm_err()?;

        builder.position_at_end(result);
        builder.build_return(Some(&value)).or_llvm_err()?;
        builder.position_at_end(reject);
        self.emit_failure(
            module,
            &builder,
            "expected a valid nonnegative entry in a rank-one index tensor",
            "tensor_index_error",
        )?;
        builder.build_unreachable().or_llvm_err()?;
        Ok(())
    }
}

impl<'ctx> TensorIR<'ctx> {
    /// Copy the initialized elements of a borrowed USize sequence before its lifetime ends.
    pub(super) fn emit_tensor_from_indices(&self, module: &Module<'ctx>) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let signature = word.fn_type(&[word.into(), word.into(), word.into()], false);
        let Some(function) =
            self.get_or_declare_new(module, "verum_tensor_from_indices", signature)
        else {
            return Ok(());
        };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let allocate = ctx.append_basic_block(function, "allocate");
        let ready = ctx.append_basic_block(function, "ready");
        let loop_head = ctx.append_basic_block(function, "copy");
        let loop_body = ctx.append_basic_block(function, "copy_entry");
        let done = ctx.append_basic_block(function, "done");
        let reject = ctx.append_basic_block(function, "invalid");

        builder.position_at_end(entry);
        let input = self.param_as_i64(
            &builder,
            function.get_nth_param(0).or_internal("missing data")?,
            "data",
        )?;
        let len = self.param_as_i64(
            &builder,
            function.get_nth_param(1).or_internal("missing length")?,
            "length",
        )?;
        let width = self.param_as_i64(
            &builder,
            function.get_nth_param(2).or_internal("missing width")?,
            "width",
        )?;
        let zero = word.const_zero();
        let empty = builder
            .build_int_compare(IntPredicate::EQ, len, zero, "empty")
            .or_llvm_err()?;
        let has_input = builder
            .build_int_compare(IntPredicate::NE, input, zero, "has_input")
            .or_llvm_err()?;
        let short = builder
            .build_int_compare(IntPredicate::EQ, width, word.const_int(4, false), "word32")
            .or_llvm_err()?;
        let long = builder
            .build_int_compare(IntPredicate::EQ, width, word.const_int(8, false), "word64")
            .or_llvm_err()?;
        let word_width = builder.build_or(short, long, "word_width").or_llvm_err()?;
        let capacity = verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<u64>();
        let fits = builder
            .build_int_compare(
                IntPredicate::ULE,
                len,
                word.const_int(capacity as u64, false),
                "fits",
            )
            .or_llvm_err()?;
        let readable = builder
            .build_and(has_input, word_width, "readable")
            .or_llvm_err()?;
        let valid = builder.build_or(empty, readable, "valid").or_llvm_err()?;
        let allowed = builder.build_and(fits, valid, "allowed").or_llvm_err()?;
        builder
            .build_conditional_branch(allowed, allocate, reject)
            .or_llvm_err()?;

        builder.position_at_end(allocate);
        let shape = builder.build_alloca(word, "shape").or_llvm_err()?;
        builder.build_store(shape, len).or_llvm_err()?;
        let shape = self.ptr_to_handle(&builder, shape, "shape_addr")?;
        let make = self.get_or_declare(module, "verum_tensor_new", signature);
        let dtype = word.const_int(DType::U64 as u64, false);
        let owned = builder
            .build_call(
                make,
                &[word.const_int(1, false).into(), shape.into(), dtype.into()],
                "owned_indices",
            )
            .or_llvm_err()?
            .basic_value_or("missing index tensor")?
            .into_int_value();
        let present = builder
            .build_int_compare(IntPredicate::NE, owned, zero, "allocated")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(present, ready, reject)
            .or_llvm_err()?;
        builder.position_at_end(ready);
        let record = self.handle_to_ptr(&builder, owned, "destination")?;
        let output = self.load_header_ptr(&builder, record, OFF_DATA, "index_data")?;
        let base = self.handle_to_ptr(&builder, input, "source")?;
        builder
            .build_unconditional_branch(loop_head)
            .or_llvm_err()?;

        builder.position_at_end(loop_head);
        let position = builder.build_phi(word, "position").or_llvm_err()?;
        position.add_incoming(&[(&zero, ready)]);
        let index = position.as_basic_value().into_int_value();
        let more = builder
            .build_int_compare(IntPredicate::ULT, index, len, "more")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(more, loop_body, done)
            .or_llvm_err()?;
        builder.position_at_end(loop_body);
        let offset = builder
            .build_int_mul(index, width, "byte_offset")
            .or_llvm_err()?;
        // SAFETY: index < len, the width and total byte count passed their bounds,
        // and the source view and destination allocation each contain len elements.
        let source = unsafe {
            builder
                .build_in_bounds_gep(ctx.i8_type(), base, &[offset], "source_cell")
                .or_llvm_err()?
        };
        let target = unsafe {
            builder
                .build_in_bounds_gep(word, output, &[index], "destination_cell")
                .or_llvm_err()?
        };
        let cell = super::super::slice_cell::CellEnv {
            llvm: ctx,
            heap_floor: super::super::target_triple::heap_floor(module),
        };
        let value = cell.elem_load(&builder, width, source, "usize_element")?;
        builder.build_store(target, value).or_llvm_err()?;
        let next = builder
            .build_int_add(index, word.const_int(1, false), "next")
            .or_llvm_err()?;
        position.add_incoming(&[(
            &next,
            builder
                .get_insert_block()
                .or_internal("missing copy block")?,
        )]);
        builder
            .build_unconditional_branch(loop_head)
            .or_llvm_err()?;

        builder.position_at_end(done);
        builder.build_return(Some(&owned)).or_llvm_err()?;
        builder.position_at_end(reject);
        self.emit_failure(
            module,
            &builder,
            "invalid USize storage for an index tensor",
            "index_tensor_input_error",
        )?;
        builder.build_unreachable().or_llvm_err()?;
        Ok(())
    }
}
