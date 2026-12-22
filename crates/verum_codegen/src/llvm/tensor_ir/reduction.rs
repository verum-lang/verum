//! Axis, keepdim and whole reductions over validated native tensor storage.
//! Native F32 and Bool values occupy the same word lanes as F64. The public
//! slice/transpose paths materialize their views, so the data pointer always
//! denotes the first accessible word, with no separate signed base offset.

use super::selection::saturating_mul_add;
use super::storage::word_slot;
use super::*;
use verum_common::List;
use verum_llvm::builder::Builder;
use verum_llvm::module::Linkage;
use verum_llvm::values::{FloatValue, IntValue, PointerValue};
use verum_vbc::{dtype::DType, instruction::TensorReduceOp as Op};

fn load_axis<'ctx>(b: &Builder<'ctx>, base: PointerValue<'ctx>, axis: IntValue<'ctx>) -> Result<IntValue<'ctx>> {
    let word = axis.get_type();
    let cell = word_slot(b, word, base, axis, "axis_cell")?;
    Ok(b.build_load(word, cell, "axis_value").or_llvm_err()?.into_int_value())
}

impl<'ctx> TensorIR<'ctx> {
    pub(super) fn emit_tensor_reductions(&self, module: &Module<'ctx>) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let flag = ctx.bool_type();
        let ptr = ctx.ptr_type(AddressSpace::default());
        let real = ctx.f64_type();
        let signature = word.fn_type(&[word.into(), word.into(), word.into(), flag.into(), ptr.into()], false);
        let mut emitted = None;

        // SumAll has a scalar ABI. Its result goes directly into the caller's
        // stack slot. ReduceFromArgs, including mode 1, always returns storage.
        for (name, keep, scalar) in [
            ("verum_tensor_reduce", false, false),
            ("verum_tensor_reduce_keepdim", true, false),
            ("verum_tensor_reduce_all", false, true),
        ] {
            let ty =
                if scalar { real.fn_type(&[word.into(); 2], false) } else { word.fn_type(&[word.into(); 3], false) };
            let Some(f) = self.get_or_declare_new(module, name, ty) else { continue };
            let kernel = match emitted {
                Some(kernel) => kernel,
                None => {
                    let kernel = module.add_function("__verum_tensor_reduction", signature, Some(Linkage::Internal));
                    self.build_tensor_reduction(module, kernel)?;
                    emitted = Some(kernel);
                    kernel
                }
            };
            let b = ctx.create_builder();
            b.position_at_end(ctx.append_basic_block(f, "entry"));
            let arg = |i| self.param_as_i64(&b, f.get_nth_param(i).or_internal("reduction parameter")?, "operand");
            let axis = if scalar { word.const_all_ones() } else { arg(2)? };
            let sink = if scalar { b.build_alloca(real, "scalar").or_llvm_err()? } else { ptr.const_null() };
            let result = b
                .build_call(
                    kernel,
                    &[
                        arg(0)?.into(),
                        arg(1)?.into(),
                        axis.into(),
                        flag.const_int(u64::from(keep), false).into(),
                        sink.into(),
                    ],
                    "reduced",
                )
                .or_llvm_err()?
                .basic_value_or("reduction result")?;
            let result = if scalar { b.build_load(real, sink, "sum").or_llvm_err()? } else { result };
            b.build_return(Some(&result)).or_llvm_err()?;
        }
        Ok(())
    }

    fn build_tensor_reduction(&self, module: &Module<'ctx>, f: FunctionValue<'ctx>) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let flag = ctx.bool_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let op_tag = |op: Op| word.const_int(op as u64, false);
        let dtype_tag = |dtype: DType| word.const_int(dtype as u64, false);
        let maximum = word.const_int(TENSOR_MAX_DIMS, false);
        let capacity = word.const_int((verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<u64>()) as u64, false);
        let b = ctx.create_builder();
        let block = |name| ctx.append_basic_block(f, name);
        let entry = block("entry");
        let check = block("storage");
        let header = block("header");
        let axes = block("axes");
        let read = block("dimension");
        let save = block("save_dimension");
        let advance = block("next_axis");
        let validate = block("validate_span");
        let choose = block("choose_destination");
        let allocate = block("allocate");
        let allocated = block("allocated");
        let destination = block("destination");
        let rows = block("rows");
        let line = block("line");
        let store = block("store");
        let done = block("done");
        let invalid = block("invalid_reduction");
        let bad_op = block("invalid_operation");
        let eq = |x, y| b.build_int_compare(IntPredicate::EQ, x, y, "equal").or_llvm_err();
        let select = |condition, a: IntValue<'ctx>, c| -> Result<IntValue<'ctx>> {
            Ok(b.build_select(condition, a, c, "selected").or_llvm_err()?.into_int_value())
        };

        b.position_at_end(entry);
        let parameter = |index| f.get_nth_param(index).or_internal("reduction operand");
        let source = parameter(0)?.into_int_value();
        let op = parameter(1)?.into_int_value();
        let axis = parameter(2)?.into_int_value();
        let keep = parameter(3)?.into_int_value();
        let sink = parameter(4)?.into_pointer_value();
        let shape = b.build_array_alloca(word, maximum, "shape").or_llvm_err()?;
        let known = b.build_int_compare(IntPredicate::ULE, op, op_tag(Op::Any), "known_op").or_llvm_err()?;
        if super::super::target_triple::target_is_darwin(module) {
            b.build_conditional_branch(known, check, bad_op).or_llvm_err()?;
        } else {
            // LLVM exp/log may call libm. Only Darwin provides those symbols
            // through the permitted system ABI. Also refuse zero-output calls.
            let backend = block("check_backend");
            let unavailable = block("unsupported_log_sum_exp");
            b.build_conditional_branch(known, backend, bad_op).or_llvm_err()?;
            b.position_at_end(backend);
            b.build_conditional_branch(eq(op, op_tag(Op::LogSumExp))?, unavailable, check).or_llvm_err()?;
            b.position_at_end(unavailable);
            self.emit_failure(
                module,
                &b,
                "tensor LogSumExp is unavailable on this target",
                "tensor_log_sum_exp_unavailable",
            )?;
            b.build_unreachable().or_llvm_err()?;
        }
        b.position_at_end(check);
        let live = module.get_function("verum_tensor_storage_live").or_internal("tensor receipt")?;
        let valid = b
            .build_call(live, &[source.into()], "live")
            .or_llvm_err()?
            .basic_value_or("tensor receipt")?
            .into_int_value();
        b.build_conditional_branch(valid, header, invalid).or_llvm_err()?;

        b.position_at_end(header);
        let input = self.handle_to_ptr(&b, source, "input")?;
        let rank =
            b.build_int_z_extend(self.load_header_i8(&b, input, OFF_NDIM, "rank_byte")?, word, "rank").or_llvm_err()?;
        let dtype = b
            .build_int_z_extend(self.load_header_i8(&b, input, OFF_DTYPE, "dtype_byte")?, word, "dtype")
            .or_llvm_err()?;
        let extents = self.header_field_ptr_in_bounds(&b, input, OFF_SHAPE, "extents")?;
        let strides = self.header_field_ptr_in_bounds(&b, input, OFF_STRIDES, "strides")?;
        let data = self.load_header_ptr(&b, input, OFF_DATA, "lanes")?;
        let count = self.load_header_i64(&b, input, OFF_NUMEL, "backing_words")?;
        // The raw VBC wire reserves negative axes for a whole reduction. The
        // public signed-axis API normalizes negative indices before dispatch.
        let whole = b.build_int_compare(IntPredicate::SLT, axis, zero, "whole").or_llvm_err()?;
        let bounded = b.build_int_compare(IntPredicate::ULE, rank, maximum, "rank_fits").or_llvm_err()?;
        let in_rank = b.build_int_compare(IntPredicate::ULT, axis, rank, "in_rank").or_llvm_err()?;
        let valid_axis = b.build_or(whole, in_rank, "valid_axis").or_llvm_err()?;
        let logical = b.build_or(eq(op, op_tag(Op::All))?, eq(op, op_tag(Op::Any))?, "logical").or_llvm_err()?;
        let mask = b.build_and(logical, eq(dtype, dtype_tag(DType::Bool))?, "mask").or_llvm_err()?;
        let real =
            b.build_or(eq(dtype, dtype_tag(DType::F32))?, eq(dtype, dtype_tag(DType::F64))?, "real").or_llvm_err()?;
        let supported = b.build_or(real, mask, "supported").or_llvm_err()?;
        let valid = b.build_and(bounded, valid_axis, "valid_geometry").or_llvm_err()?;
        let valid = b.build_and(valid, supported, "valid_type").or_llvm_err()?;
        let drop_axis = b.build_not(keep, "drop_axis").or_llvm_err()?;
        b.build_conditional_branch(valid, axes, invalid).or_llvm_err()?;

        // Walk the input once from the innermost dimension. A zero dimension
        // can collapse a large suffix to zero, so intermediate products saturate.
        b.position_at_end(axes);
        let remaining = b.build_phi(word, "remaining").or_llvm_err()?;
        let product = b.build_phi(word, "source_product").or_llvm_err()?;
        let out = b.build_phi(word, "output_product").or_llvm_err()?;
        let last = b.build_phi(word, "last_physical_lane").or_llvm_err()?;
        let inner = b.build_phi(word, "inner").or_llvm_err()?;
        let dense = b.build_phi(flag, "dense").or_llvm_err()?;
        for (phi, start) in
            [(remaining, rank), (product, one), (out, one), (last, zero), (inner, one), (dense, flag.const_all_ones())]
        {
            phi.add_incoming(&[(&start, header)]);
        }
        let left = remaining.as_basic_value().into_int_value();
        let suffix = product.as_basic_value().into_int_value();
        let lines = out.as_basic_value().into_int_value();
        let high = last.as_basic_value().into_int_value();
        let width = inner.as_basic_value().into_int_value();
        let contiguous = dense.as_basic_value().into_int_value();
        b.build_conditional_branch(eq(left, zero)?, validate, read).or_llvm_err()?;

        b.position_at_end(read);
        let dimension = b.build_int_sub(left, one, "dimension").or_llvm_err()?;
        let size = load_axis(&b, extents, dimension)?;
        let stride = load_axis(&b, strides, dimension)?;
        let chosen = eq(dimension, axis)?;
        let reduced = b.build_or(whole, chosen, "reduced").or_llvm_err()?;
        let output_size = select(reduced, one, size)?;
        let removed = b.build_and(chosen, drop_axis, "removed").or_llvm_err()?;
        let omit = b.build_or(whole, removed, "omit").or_llvm_err()?;
        b.build_conditional_branch(omit, advance, save).or_llvm_err()?;

        b.position_at_end(save);
        let after = b.build_int_compare(IntPredicate::UGT, dimension, axis, "after_axis").or_llvm_err()?;
        let compact = b.build_and(after, drop_axis, "compact").or_llvm_err()?;
        let slot = b.build_int_sub(dimension, select(compact, one, zero)?, "destination_axis").or_llvm_err()?;
        b.build_store(word_slot(&b, word, shape, slot, "result_axis")?, output_size).or_llvm_err()?;
        b.build_unconditional_branch(advance).or_llvm_err()?;

        b.position_at_end(advance);
        let max_coord = b.build_int_sub(size, one, "max_coordinate").or_llvm_err()?;
        let max_coord = select(eq(size, zero)?, zero, max_coord)?;
        let new_max = saturating_mul_add(&b, ctx.i128_type(), max_coord, stride, high)?;
        let next_count = saturating_mul_add(&b, ctx.i128_type(), suffix, size, zero)?;
        let next_lines = saturating_mul_add(&b, ctx.i128_type(), lines, output_size, zero)?;
        let next_width = select(chosen, suffix, width)?;
        let match_stride = b.build_or(eq(stride, suffix)?, eq(size, one)?, "matches_stride").or_llvm_err()?;
        let next_dense = b.build_and(contiguous, match_stride, "next_dense").or_llvm_err()?;
        for (phi, next) in [
            (remaining, dimension),
            (product, next_count),
            (out, next_lines),
            (last, new_max),
            (inner, next_width),
            (dense, next_dense),
        ] {
            phi.add_incoming(&[(&next, advance)]);
        }
        let sane = b.build_int_compare(IntPredicate::SGE, size, zero, "valid_extent").or_llvm_err()?;
        b.build_conditional_branch(sane, axes, invalid).or_llvm_err()?;

        b.position_at_end(validate);
        // Every header has eight physical cells even when rank is zero.
        let safe_axis = select(whole, zero, axis)?;
        let length = select(whole, count, load_axis(&b, extents, safe_axis)?)?;
        let step = select(whole, one, load_axis(&b, strides, safe_axis)?)?;
        let empty = eq(count, zero)?;
        let within = b.build_int_compare(IntPredicate::ULT, high, count, "within_backing").or_llvm_err()?;
        let present = b.build_is_not_null(data, "present").or_llvm_err()?;
        let readable = b.build_and(within, present, "readable").or_llvm_err()?;
        let reachable = b.build_or(empty, readable, "reachable").or_llvm_err()?;
        let extrema = b.build_or(eq(op, op_tag(Op::Min))?, eq(op, op_tag(Op::Max))?, "extrema").or_llvm_err()?;
        let defined = b
            .build_or(
                eq(lines, zero)?,
                b.build_int_compare(IntPredicate::NE, length, zero, "nonempty").or_llvm_err()?,
                "defined",
            )
            .or_llvm_err()?;
        let mut valid =
            b.build_or(b.build_not(extrema, "identity").or_llvm_err()?, defined, "has_result").or_llvm_err()?;
        for condition in [
            reachable,
            eq(suffix, count)?,
            b.build_int_compare(IntPredicate::ULE, count, capacity, "input_fits").or_llvm_err()?,
            b.build_int_compare(IntPredicate::ULE, lines, capacity, "output_fits").or_llvm_err()?,
        ] {
            valid = b.build_and(valid, condition, "bounded").or_llvm_err()?;
        }
        b.build_conditional_branch(valid, choose, invalid).or_llvm_err()?;

        b.position_at_end(choose);
        let scalar = b.build_is_not_null(sink, "scalar_result").or_llvm_err()?;
        b.build_conditional_branch(scalar, destination, allocate).or_llvm_err()?;
        b.position_at_end(allocate);
        let shorter = b.build_int_sub(rank, one, "shorter").or_llvm_err()?;
        let output_rank = select(whole, zero, select(keep, rank, shorter)?)?;
        let allocator = module.get_function("verum_tensor_new").or_internal("tensor allocator")?;
        let address = self.ptr_to_handle(&b, shape, "shape_address")?;
        let result = b
            .build_call(allocator, &[output_rank.into(), address.into(), dtype.into()], "result")
            .or_llvm_err()?
            .basic_value_or("reduction storage")?
            .into_int_value();
        b.build_conditional_branch(eq(result, zero)?, invalid, allocated).or_llvm_err()?;
        b.position_at_end(allocated);
        let target =
            self.load_header_ptr(&b, self.handle_to_ptr(&b, result, "result_header")?, OFF_DATA, "output_data")?;
        b.build_unconditional_branch(destination).or_llvm_err()?;
        b.position_at_end(destination);
        let returned = b.build_phi(word, "result_handle").or_llvm_err()?;
        returned.add_incoming(&[(&zero, choose), (&result, allocated)]);
        let buffer = b.build_phi(ctx.ptr_type(AddressSpace::default()), "output_buffer").or_llvm_err()?;
        buffer.add_incoming(&[(&sink, choose), (&target, allocated)]);
        let remap = b.build_not(contiguous, "strided").or_llvm_err()?;
        let strided_axis =
            b.build_and(remap, b.build_not(whole, "axis_only").or_llvm_err()?, "strided_axis").or_llvm_err()?;
        let remap_rows =
            b.build_and(strided_axis, b.build_not(empty, "nonempty").or_llvm_err()?, "remap_rows").or_llvm_err()?;
        let remap_values = b.build_and(remap, whole, "strided_whole").or_llvm_err()?;
        let whole_dense = b.build_and(whole, contiguous, "whole_dense").or_llvm_err()?;
        let whole_f32 = b.build_and(whole_dense, eq(dtype, dtype_tag(DType::F32))?, "whole_f32").or_llvm_err()?;
        b.build_unconditional_branch(rows).or_llvm_err()?;

        b.position_at_end(rows);
        let row = b.build_phi(word, "row").or_llvm_err()?;
        row.add_incoming(&[(&zero, destination)]);
        let index = row.as_basic_value().into_int_value();
        b.build_conditional_branch(eq(index, lines)?, done, line).or_llvm_err()?;
        b.position_at_end(line);
        // Rows exist only if width > 0. Each logical line starts at the
        // corresponding outer slab plus its coordinate in the inner slab.
        let outer = b.build_int_unsigned_div(index, width, "outer").or_llvm_err()?;
        let column = b.build_int_unsigned_rem(index, width, "column").or_llvm_err()?;
        let base = b.build_int_mul(outer, length, "slab").or_llvm_err()?;
        let base = b.build_int_mul(base, width, "slab_offset").or_llvm_err()?;
        let first = b.build_int_add(base, column, "logical_start").or_llvm_err()?;
        let layout = Layout { rank, extents, strides };
        let first = self.reduction_offset(&b, f, layout, first, remap_rows)?;
        let lanes = Line { layout, first, length, step, data, dtype, remap_values, whole_dense, whole_f32 };
        let folded = self.fold_reduction(module, &b, f, op, &lanes, bad_op)?;
        let rounded = self.round_real_storage(&b, dtype, folded)?;
        b.build_unconditional_branch(store).or_llvm_err()?;
        b.position_at_end(store);
        let output = buffer.as_basic_value().into_pointer_value();
        b.build_store(word_slot(&b, word, output, index, "destination_lane")?, rounded).or_llvm_err()?;
        let next = b.build_int_add(index, one, "next_row").or_llvm_err()?;
        row.add_incoming(&[(&next, store)]);
        b.build_unconditional_branch(rows).or_llvm_err()?;
        b.position_at_end(done);
        b.build_return(Some(&returned.as_basic_value())).or_llvm_err()?;

        for (block, text, name) in [
            (bad_op, "invalid tensor operation code", "invalid_reduction_op"),
            (invalid, "cannot reduce this tensor axis or element type", "invalid_tensor_reduction"),
        ] {
            b.position_at_end(block);
            self.emit_failure(module, &b, text, name)?;
            b.build_unreachable().or_llvm_err()?;
        }
        Ok(())
    }

    /// Convert a logical row start (or one whole-fold index) when the layout
    /// is strided. Dense tensors bypass coordinate division. An axis fold
    /// advances by its one physical stride after resolving the row start.
    fn reduction_offset(
        &self,
        b: &Builder<'ctx>,
        f: FunctionValue<'ctx>,
        layout: Layout<'ctx>,
        logical: IntValue<'ctx>,
        remap: IntValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let zero = word.const_zero();
        let direct = b.get_insert_block().or_internal("reduction offset entry")?;
        let coordinates = ctx.append_basic_block(f, "coordinates");
        let step = ctx.append_basic_block(f, "read_stride");
        let done = ctx.append_basic_block(f, "resolved");
        b.build_conditional_branch(remap, coordinates, done).or_llvm_err()?;
        b.position_at_end(coordinates);
        let axes = b.build_phi(word, "axes_left").or_llvm_err()?;
        let rest = b.build_phi(word, "logical_tail").or_llvm_err()?;
        let offset = b.build_phi(word, "physical").or_llvm_err()?;
        axes.add_incoming(&[(&layout.rank, direct)]);
        rest.add_incoming(&[(&logical, direct)]);
        offset.add_incoming(&[(&zero, direct)]);
        let remaining = axes.as_basic_value().into_int_value();
        let index = rest.as_basic_value().into_int_value();
        let base = offset.as_basic_value().into_int_value();
        let stop = b.build_int_compare(IntPredicate::EQ, remaining, zero, "all_axes").or_llvm_err()?;
        b.build_conditional_branch(stop, done, step).or_llvm_err()?;
        b.position_at_end(step);
        let axis = b.build_int_sub(remaining, word.const_int(1, false), "dimension").or_llvm_err()?;
        let extent = load_axis(b, layout.extents, axis)?;
        let stride = load_axis(b, layout.strides, axis)?;
        // The loop is reached only for nonempty storage, and the sum of
        // maximum offsets across all input dimensions has been validated.
        let dimension = b.build_int_unsigned_rem(index, extent, "coordinate").or_llvm_err()?;
        let tail = b.build_int_unsigned_div(index, extent, "remaining_index").or_llvm_err()?;
        let delta = b.build_int_mul(dimension, stride, "lane_delta").or_llvm_err()?;
        let next = b.build_int_add(base, delta, "lane_offset").or_llvm_err()?;
        axes.add_incoming(&[(&axis, step)]);
        rest.add_incoming(&[(&tail, step)]);
        offset.add_incoming(&[(&next, step)]);
        b.build_unconditional_branch(coordinates).or_llvm_err()?;
        b.position_at_end(done);
        let result = b.build_phi(word, "lane").or_llvm_err()?;
        result.add_incoming(&[(&logical, direct), (&base, coordinates)]);
        Ok(result.as_basic_value().into_int_value())
    }

    fn fold_reduction(
        &self,
        module: &Module<'ctx>,
        b: &Builder<'ctx>,
        f: FunctionValue<'ctx>,
        op: IntValue<'ctx>,
        line: &Line<'ctx>,
        bad_op: verum_llvm::basic_block::BasicBlock<'ctx>,
    ) -> Result<FloatValue<'ctx>> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let real = ctx.f64_type();
        let zero = real.const_zero();
        let one = real.const_float(1.0);
        let infinity = real.const_float(f64::INFINITY);
        let tag = |kind: Op| word.const_int(kind as u64, false);
        let is = |kind| b.build_int_compare(IntPredicate::EQ, op, tag(kind), "operation").or_llvm_err();
        let choose = |condition, a: FloatValue<'ctx>, c| -> Result<FloatValue<'ctx>> {
            Ok(b.build_select(condition, a, c, "chosen").or_llvm_err()?.into_float_value())
        };
        let math = |name: &str, arg: FloatValue<'ctx>| -> Result<FloatValue<'ctx>> {
            let intrinsic = module.get_function(name).or_internal("tensor math intrinsic")?;
            Ok(b.build_call(intrinsic, &[arg.into()], "math")
                .or_llvm_err()?
                .basic_value_or("tensor math result")?
                .into_float_value())
        };
        let block = |name| ctx.append_basic_block(f, name);
        let head = block("pass");
        let test = block("next_lane");
        let read = block("read_lane");
        let update = block("updated");
        let finish = block("finish_pass");
        let result = block("finish_line");
        let darwin = super::super::target_triple::target_is_darwin(module);
        let start = b.get_insert_block().or_internal("reduction row entry")?;
        let seed_one = b.build_or(is(Op::Prod)?, is(Op::All)?, "one_identity").or_llvm_err()?;
        let seed = choose(seed_one, one, zero)?;
        let seed = choose(is(Op::LogSumExp)?, real.const_float(f64::NEG_INFINITY), seed)?;
        let minimum = is(Op::Min)?;
        // The dense whole-input CPU extrema start at the opposite infinity,
        // ignoring NaNs. Axis reductions seed from the first element instead.
        let maximum_op = is(Op::Max)?;
        let extrema = b.build_or(minimum, maximum_op, "extrema").or_llvm_err()?;
        let dense_extrema = b.build_and(line.whole_dense, extrema, "dense_extrema").or_llvm_err()?;
        let opposite = choose(minimum, infinity, real.const_float(f64::NEG_INFINITY))?;
        let seed = choose(dense_extrema, opposite, seed)?;
        let extent = b.build_unsigned_int_to_float(line.length, real, "extent").or_llvm_err()?;
        let whole_round =
            |x| -> Result<FloatValue<'ctx>> { choose(line.whole_f32, self.round_real_storage(b, line.dtype, x)?, x) };
        b.build_unconditional_branch(head).or_llvm_err()?;
        b.position_at_end(head);
        // LogSumExp walks the same lanes twice, first to find a stable
        // maximum and then to sum exponentials relative to that maximum.
        let second = b.build_phi(ctx.bool_type(), "weighted_pass").or_llvm_err()?;
        let peak = b.build_phi(real, "peak").or_llvm_err()?;
        second.add_incoming(&[(&ctx.bool_type().const_zero(), start)]);
        peak.add_incoming(&[(&zero, start)]);
        let weighted = second.as_basic_value().into_int_value();
        let maximum = peak.as_basic_value().into_float_value();
        let initial = choose(weighted, zero, seed)?;
        b.build_unconditional_branch(test).or_llvm_err()?;

        b.position_at_end(test);
        let cursor = b.build_phi(word, "position").or_llvm_err()?;
        let total = b.build_phi(real, "accumulator").or_llvm_err()?;
        let average = b.build_phi(real, "running_mean").or_llvm_err()?;
        cursor.add_incoming(&[(&word.const_zero(), head)]);
        total.add_incoming(&[(&initial, head)]);
        average.add_incoming(&[(&zero, head)]);
        let pos = cursor.as_basic_value().into_int_value();
        let acc = total.as_basic_value().into_float_value();
        let mean = average.as_basic_value().into_float_value();
        let end = b.build_int_compare(IntPredicate::EQ, pos, line.length, "end_of_line").or_llvm_err()?;
        b.build_conditional_branch(end, finish, read).or_llvm_err()?;

        b.position_at_end(read);
        let delta = b.build_int_mul(pos, line.step, "lane_delta").or_llvm_err()?;
        let logical = b.build_int_add(line.first, delta, "source_lane").or_llvm_err()?;
        let index = self.reduction_offset(b, f, line.layout, logical, line.remap_values)?;
        let cell = word_slot(b, word, line.data, index, "source_cell")?;
        let lane = b.build_load(real, cell, "value").or_llvm_err()?.into_float_value();
        let value = self.round_real_storage(b, line.dtype, lane)?;
        let next_pos = b.build_int_add(pos, word.const_int(1, false), "next_position").or_llvm_err()?;
        let sum = block("sum");
        let product = block("product");
        let extrema = block("extrema");
        let variance = block("variance");
        let norm = block("norm");
        let logic = block("logic");
        let mut arms = List::from_iter([
            (tag(Op::Sum), sum),
            (tag(Op::Mean), sum),
            (tag(Op::Prod), product),
            (tag(Op::Max), extrema),
            (tag(Op::Min), extrema),
            (tag(Op::Var), variance),
            (tag(Op::Std), variance),
            (tag(Op::Norm), norm),
            (tag(Op::All), logic),
            (tag(Op::Any), logic),
        ]);
        let lse = darwin.then(|| block("log_sum_exp"));
        if let Some(lse) = lse {
            arms.push((tag(Op::LogSumExp), lse));
        }
        b.build_switch(op, bad_op, arms.as_slice()).or_llvm_err()?;

        b.position_at_end(update);
        let new_total = b.build_phi(real, "next_total").or_llvm_err()?;
        let new_mean = b.build_phi(real, "next_mean").or_llvm_err()?;
        let append = |value: FloatValue<'ctx>, next_mean: FloatValue<'ctx>| -> Result<()> {
            let from = b.get_insert_block().or_internal("reduction branch")?;
            new_total.add_incoming(&[(&value, from)]);
            new_mean.add_incoming(&[(&next_mean, from)]);
            b.build_unconditional_branch(update).or_llvm_err()?;
            Ok(())
        };
        b.position_at_end(sum);
        append(whole_round(b.build_float_add(acc, value, "sum").or_llvm_err()?)?, mean)?;
        b.position_at_end(product);
        append(whole_round(b.build_float_mul(acc, value, "product").or_llvm_err()?)?, mean)?;
        b.position_at_end(logic);
        let truth = b.build_float_compare(FloatPredicate::UNE, value, zero, "truth").or_llvm_err()?;
        let prior = b.build_float_compare(FloatPredicate::UNE, acc, zero, "prior").or_llvm_err()?;
        let conjunction = b.build_and(truth, prior, "all").or_llvm_err()?;
        let disjunction = b.build_or(truth, prior, "any").or_llvm_err()?;
        let logical =
            b.build_select(is(Op::All)?, conjunction, disjunction, "predicate").or_llvm_err()?.into_int_value();
        append(choose(logical, one, zero)?, mean)?;

        b.position_at_end(extrema);
        let first = b.build_int_compare(IntPredicate::EQ, pos, word.const_zero(), "first").or_llvm_err()?;
        let greater = b.build_float_compare(FloatPredicate::OGT, value, acc, "greater").or_llvm_err()?;
        let lesser = b.build_float_compare(FloatPredicate::OLT, value, acc, "lesser").or_llvm_err()?;
        let better = b.build_select(minimum, lesser, greater, "better").or_llvm_err()?.into_int_value();
        let take_first =
            b.build_and(first, b.build_not(dense_extrema, "use_first").or_llvm_err()?, "take_first").or_llvm_err()?;
        let replace = b.build_or(take_first, better, "replace").or_llvm_err()?;
        append(choose(replace, value, acc)?, mean)?;

        b.position_at_end(variance);
        // Welford's population variance, as in the strided VBC reducer.
        let difference = b.build_float_sub(value, mean, "difference").or_llvm_err()?;
        let n = b.build_unsigned_int_to_float(next_pos, real, "samples").or_llvm_err()?;
        let change = b.build_float_div(difference, n, "change").or_llvm_err()?;
        let next_mean = b.build_float_add(mean, change, "mean").or_llvm_err()?;
        let centered = b.build_float_sub(value, next_mean, "centered").or_llvm_err()?;
        let squares = b.build_float_mul(difference, centered, "squares").or_llvm_err()?;
        append(b.build_float_add(acc, squares, "m2").or_llvm_err()?, next_mean)?;

        b.position_at_end(norm);
        // Scaled hypot has no square of an unscaled input. Infinity dominates
        // NaN, and two zero arguments produce positive zero.
        let magnitude = math("llvm.fabs.f64", value)?;
        let larger = b.build_float_compare(FloatPredicate::OGT, magnitude, acc, "larger").or_llvm_err()?;
        let hi = choose(larger, magnitude, acc)?;
        let lo = choose(larger, acc, magnitude)?;
        let nonzero = b.build_float_compare(FloatPredicate::UNE, hi, zero, "nonzero").or_llvm_err()?;
        let ratio = b.build_float_div(lo, choose(nonzero, hi, one)?, "scaled").or_llvm_err()?;
        let square = b.build_float_mul(ratio, ratio, "square").or_llvm_err()?;
        let factor = math("llvm.sqrt.f64", b.build_float_add(one, square, "sum_of_squares").or_llvm_err()?)?;
        let finite = b.build_float_mul(hi, factor, "hypot").or_llvm_err()?;
        let inf = |x| b.build_float_compare(FloatPredicate::OEQ, x, infinity, "infinite").or_llvm_err();
        let infinite = b.build_or(inf(acc)?, inf(magnitude)?, "any_infinite").or_llvm_err()?;
        append(choose(infinite, infinity, finite)?, mean)?;

        if let Some(lse) = lse {
            b.position_at_end(lse);
            let weight = block("weight");
            b.build_conditional_branch(weighted, weight, extrema).or_llvm_err()?;
            b.position_at_end(weight);
            let centered = b.build_float_sub(value, maximum, "centered").or_llvm_err()?;
            let exp = math("llvm.exp.f64", centered)?;
            append(b.build_float_add(acc, exp, "weight_sum").or_llvm_err()?, mean)?;
        }
        b.position_at_end(update);
        cursor.add_incoming(&[(&next_pos, update)]);
        total.add_incoming(&[(&new_total.as_basic_value(), update)]);
        average.add_incoming(&[(&new_mean.as_basic_value(), update)]);
        b.build_unconditional_branch(test).or_llvm_err()?;

        b.position_at_end(finish);
        let moments = b.build_or(is(Op::Var)?, is(Op::Std)?, "moments").or_llvm_err()?;
        let divide = b.build_or(moments, is(Op::Mean)?, "divide").or_llvm_err()?;
        let normalize = block("normalize");
        let deviation = block("deviation");
        let direct = block("return_fold");
        b.build_conditional_branch(divide, normalize, direct).or_llvm_err()?;
        b.position_at_end(normalize);
        let normalized = b.build_float_div(acc, whole_round(extent)?, "normalized").or_llvm_err()?;
        b.build_conditional_branch(is(Op::Std)?, deviation, result).or_llvm_err()?;
        b.position_at_end(deviation);
        let std_dev = math("llvm.sqrt.f64", normalized)?;
        b.build_unconditional_branch(result).or_llvm_err()?;
        b.position_at_end(result);
        let value = b.build_phi(real, "line_value").or_llvm_err()?;
        value.add_incoming(&[(&normalized, normalize), (&std_dev, deviation), (&acc, direct)]);
        b.position_at_end(direct);
        if darwin {
            let check_peak = block("check_peak");
            let logarithm = block("weighted_log");
            let complete = block("log_sum_exp_done");
            b.build_conditional_branch(is(Op::LogSumExp)?, check_peak, result).or_llvm_err()?;
            b.position_at_end(check_peak);
            let finite = b
                .build_float_compare(FloatPredicate::UNE, math("llvm.fabs.f64", acc)?, infinity, "finite")
                .or_llvm_err()?;
            let repeat =
                b.build_and(finite, b.build_not(weighted, "first_pass").or_llvm_err()?, "repeat").or_llvm_err()?;
            second.add_incoming(&[(&ctx.bool_type().const_all_ones(), check_peak)]);
            peak.add_incoming(&[(&acc, check_peak)]);
            b.build_conditional_branch(repeat, head, complete).or_llvm_err()?;
            b.position_at_end(complete);
            b.build_conditional_branch(weighted, logarithm, result).or_llvm_err()?;
            b.position_at_end(logarithm);
            let answer = b.build_float_add(maximum, math("llvm.log.f64", acc)?, "log_sum_exp").or_llvm_err()?;
            b.build_unconditional_branch(result).or_llvm_err()?;
            value.add_incoming(&[(&acc, complete), (&answer, logarithm)]);
        } else {
            b.build_unconditional_branch(result).or_llvm_err()?;
        }
        b.position_at_end(result);
        Ok(value.as_basic_value().into_float_value())
    }
}

#[derive(Clone, Copy)]
struct Layout<'ctx> {
    rank: IntValue<'ctx>,
    extents: PointerValue<'ctx>,
    strides: PointerValue<'ctx>,
}

struct Line<'ctx> {
    layout: Layout<'ctx>,
    first: IntValue<'ctx>,
    length: IntValue<'ctx>,
    step: IntValue<'ctx>,
    data: PointerValue<'ctx>,
    dtype: IntValue<'ctx>,
    remap_values: IntValue<'ctx>,
    whole_dense: IntValue<'ctx>,
    whole_f32: IntValue<'ctx>,
}
