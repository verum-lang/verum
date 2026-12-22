use super::storage::word_slot;
use super::*;
use verum_common::List;
use verum_llvm::builder::Builder;
use verum_llvm::values::{IntValue, PointerValue};
use verum_vbc::{dtype::DType, instruction::{CompareOp, TensorBinaryOp}};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operation {
    Cast,
    Binary,
    Compare,
    Where,
}

struct Operand<'ctx> {
    rank: IntValue<'ctx>,
    dtype: IntValue<'ctx>,
    count: IntValue<'ctx>,
    extents: PointerValue<'ctx>,
    strides: PointerValue<'ctx>,
    data: PointerValue<'ctx>,
    aligned_strides: PointerValue<'ctx>,
}

fn load_word<'ctx>(
    b: &Builder<'ctx>,
    data: PointerValue<'ctx>,
    index: IntValue<'ctx>,
    name: &str,
) -> Result<IntValue<'ctx>> {
    let word = index.get_type();
    let address = word_slot(b, word, data, index, "cell")?;
    Ok(b.build_load(word, address, name).or_llvm_err()?.into_int_value())
}

/// Clamp factor * stride + previous to a word. Inputs are unsigned words, so
/// their full multiply and the addition of one word fit in i128. A zero axis
/// may still bring a saturated shape product back to zero.
pub(super) fn saturating_mul_add<'ctx>(
    b: &Builder<'ctx>,
    wide: verum_llvm::types::IntType<'ctx>,
    factor: IntValue<'ctx>,
    stride: IntValue<'ctx>,
    previous: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let word = previous.get_type();
    let a = b.build_int_z_extend(factor, wide, "factor").or_llvm_err()?;
    let c = b.build_int_z_extend(stride, wide, "stride").or_llvm_err()?;
    let addend = b.build_int_z_extend(previous, wide, "previous").or_llvm_err()?;
    let product = b.build_int_mul(a, c, "full_product").or_llvm_err()?;
    let sum = b.build_int_add(product, addend, "full_sum").or_llvm_err()?;
    let fits =
        b.build_int_compare(IntPredicate::ULE, sum, wide.const_int(u64::MAX, false), "fits_word").or_llvm_err()?;
    let low = b.build_int_truncate(sum, word, "low_word").or_llvm_err()?;
    Ok(b.build_select(fits, low, word.const_all_ones(), "bounded").or_llvm_err()?.into_int_value())
}

impl<'ctx> TensorIR<'ctx> {
    pub(super) fn emit_tensor_selection(&self, module: &Module<'ctx>) -> Result<()> {
        self.emit_selection(module, Operation::Cast)?;
        self.emit_selection(module, Operation::Binary)?;
        self.emit_selection(module, Operation::Compare)?;
        self.emit_selection(module, Operation::Where)
    }

    fn emit_selection(&self, module: &Module<'ctx>, operation: Operation) -> Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let boolean = ctx.bool_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let max_rank = word.const_int(TENSOR_MAX_DIMS, false);
        let dtype = |d: DType| word.const_int(d as u64, false);
        let (name, operand_count) = match operation {
            Operation::Cast => ("verum_tensor_cast", 1),
            Operation::Binary => ("verum_tensor_binop", 2),
            Operation::Compare => ("verum_tensor_cmp", 2),
            Operation::Where => ("verum_tensor_where", 3),
        };
        let arity = if operation == Operation::Cast { 2 } else { 3 };
        let signature = word.fn_type(&[word.into(); 3][..arity], false);
        let Some(f) = self.get_or_declare_new(module, name, signature) else {
            return Ok(());
        };
        let b = ctx.create_builder();
        let block = |name| ctx.append_basic_block(f, name);
        let entry = block("entry");
        let header = block("headers");
        let axes = block("axes");
        let dimension = block("dimension");
        let save = block("save_dimension");
        let validate = block("validate_backing");
        let allocate = block("allocate");
        let output = block("output");
        let elements = block("elements");
        let coords = block("coordinates");
        let step = block("read_strides");
        let write = block("write_lane");
        let done = block("done");
        let invalid = block("invalid_storage");

        b.position_at_end(entry);
        let live = module.get_function("verum_tensor_storage_live").or_internal("tensor storage check")?;
        let param = |index| self.param_as_i64(&b, f.get_nth_param(index).or_internal("tensor operand")?, "operand");
        let trailing = param(if operation == Operation::Cast { 1 } else { 2 })?;
        let shape = b.build_array_alloca(word, max_rank, "shape").or_llvm_err()?;
        if matches!(operation, Operation::Compare | Operation::Binary) {
            let last = if operation == Operation::Compare { CompareOp::Ge as u64 } else { TensorBinaryOp::Max as u64 };
            let known = b
                .build_int_compare(IntPredicate::ULE, trailing, word.const_int(last, false), "known_op")
                .or_llvm_err()?;
            let operands = block("operands");
            let bad_op = block("invalid_op");
            b.build_conditional_branch(known, operands, bad_op).or_llvm_err()?;
            b.position_at_end(bad_op);
            self.emit_failure(module, &b, "invalid tensor operation code", "invalid_tensor_operation")?;
            b.build_unreachable().or_llvm_err()?;
            b.position_at_end(operands);
        }
        let mut handles = List::new();
        let mut all_live = boolean.const_all_ones();
        for index in 0..operand_count {
            let handle = param(index)?;
            let present = b
                .build_call(live, &[handle.into()], "live")
                .or_llvm_err()?
                .basic_value_or("tensor storage check")?
                .into_int_value();
            all_live = b.build_and(all_live, present, "all_live").or_llvm_err()?;
            handles.push(handle);
        }
        b.build_conditional_branch(all_live, header, invalid).or_llvm_err()?;

        b.position_at_end(header);
        let mut inputs = List::new();
        let mut rank = zero;
        for handle in handles {
            let descriptor = self.handle_to_ptr(&b, handle, "storage")?;
            let rank_byte = self.load_header_i8(&b, descriptor, OFF_NDIM, "rank_byte")?;
            let input_rank = b.build_int_z_extend(rank_byte, word, "input_rank").or_llvm_err()?;
            let dtype_byte = self.load_header_i8(&b, descriptor, OFF_DTYPE, "dtype_byte")?;
            let larger = b.build_int_compare(IntPredicate::UGT, input_rank, rank, "larger_rank").or_llvm_err()?;
            rank = b.build_select(larger, input_rank, rank, "rank").or_llvm_err()?.into_int_value();
            inputs.push(Operand {
                rank: input_rank,
                dtype: b.build_int_z_extend(dtype_byte, word, "dtype").or_llvm_err()?,
                count: self.load_header_i64(&b, descriptor, OFF_NUMEL, "backing_count")?,
                extents: self.header_field_ptr_in_bounds(&b, descriptor, OFF_SHAPE, "extents")?,
                strides: self.header_field_ptr_in_bounds(&b, descriptor, OFF_STRIDES, "strides")?,
                data: self.load_header_ptr(&b, descriptor, OFF_DATA, "data")?,
                aligned_strides: b.build_array_alloca(word, max_rank, "aligned_strides").or_llvm_err()?,
            });
        }
        let equal = |a, c| b.build_int_compare(IntPredicate::EQ, a, c, "equal").or_llvm_err();
        let mut valid = b.build_int_compare(IntPredicate::ULE, rank, max_rank, "rank_supported").or_llvm_err()?;
        let value_type = inputs[if operation == Operation::Cast { 0 } else { 1 }].dtype;
        let result_dtype = match operation {
            Operation::Cast => {
                // Validate before allocating, including zero-element conversions.
                // A Complex128 identity copy would need a two-word lane.
                let fits = b
                    .build_int_compare(IntPredicate::ULE, value_type, dtype(DType::Complex64), "one_word_dtype")
                    .or_llvm_err()?;
                let mut supported = b.build_and(fits, equal(value_type, trailing)?, "identity").or_llvm_err()?;
                for &(src, dst) in DType::TENSOR_CASTS {
                    let pair = b
                        .build_and(equal(value_type, dtype(src))?, equal(trailing, dtype(dst))?, "cast_pair")
                        .or_llvm_err()?;
                    supported = b.build_or(supported, pair, "supported_cast").or_llvm_err()?;
                }
                valid = b.build_and(valid, supported, "valid_cast").or_llvm_err()?;
                trailing
            }
            Operation::Binary => {
                let real = b.build_int_compare(IntPredicate::ULE, value_type, dtype(DType::F64), "float_dtype").or_llvm_err()?;
                for condition in [equal(inputs[0].dtype, value_type)?, real] {
                    valid = b.build_and(valid, condition, "valid_binary").or_llvm_err()?;
                }
                value_type
            }
            Operation::Compare => {
                let same = equal(inputs[0].dtype, value_type)?;
                let real = b
                    .build_int_compare(IntPredicate::ULE, value_type, dtype(DType::F64), "float_dtype")
                    .or_llvm_err()?;
                let signed = b
                    .build_or(
                        equal(value_type, dtype(DType::I32))?,
                        equal(value_type, dtype(DType::I64))?,
                        "signed_dtype",
                    )
                    .or_llvm_err()?;
                let supported = b.build_or(real, signed, "numeric_dtype").or_llvm_err()?;
                for condition in [same, supported] {
                    valid = b.build_and(valid, condition, "valid_comparison").or_llvm_err()?;
                }
                dtype(DType::Bool)
            }
            Operation::Where => {
                // Complex128 requires two native words per lane.
                let fits = b
                    .build_int_compare(IntPredicate::ULE, value_type, dtype(DType::Complex64), "one_word_dtype")
                    .or_llvm_err()?;
                for condition in [
                    fits,
                    equal(inputs[0].dtype, dtype(DType::Bool))?,
                    equal(value_type, inputs[2].dtype)?,
                    equal(inputs[0].rank, inputs[1].rank)?,
                    equal(inputs[0].rank, inputs[2].rank)?,
                ] {
                    valid = b.build_and(valid, condition, "valid_selection").or_llvm_err()?;
                }
                value_type
            }
        };
        b.build_conditional_branch(valid, axes, invalid).or_llvm_err()?;

        b.position_at_end(axes);
        let axis_phi = b.build_phi(word, "axes_remaining").or_llvm_err()?;
        let count_phi = b.build_phi(word, "result_count").or_llvm_err()?;
        let mut last_indices = List::new();
        for _ in &inputs {
            let last = b.build_phi(word, "last_source_index").or_llvm_err()?;
            last.add_incoming(&[(&zero, header)]);
            last_indices.push(last);
        }
        axis_phi.add_incoming(&[(&rank, header)]);
        count_phi.add_incoming(&[(&one, header)]);
        let remaining = axis_phi.as_basic_value().into_int_value();
        let count = count_phi.as_basic_value().into_int_value();
        b.build_conditional_branch(equal(remaining, zero)?, validate, dimension).or_llvm_err()?;

        b.position_at_end(dimension);
        let axis = b.build_int_sub(remaining, one, "axis").or_llvm_err()?;
        let from_end = b.build_int_sub(rank, remaining, "axis_from_end").or_llvm_err()?;
        let mut extents = List::new();
        let mut strides = List::new();
        for input in &inputs {
            // A missing leading axis broadcasts like extent one, stride zero.
            // Axis zero is always a physical header slot, even in a scalar.
            let exists = b.build_int_compare(IntPredicate::ULT, from_end, input.rank, "has_axis").or_llvm_err()?;
            let depth = b.build_int_sub(input.rank, from_end, "input_depth").or_llvm_err()?;
            let raw = b.build_int_sub(depth, one, "input_axis").or_llvm_err()?;
            let index = b.build_select(exists, raw, zero, "header_axis").or_llvm_err()?.into_int_value();
            let e = load_word(&b, input.extents, index, "extent")?;
            let extent = b.build_select(exists, e, one, "aligned_extent").or_llvm_err()?.into_int_value();
            let stored_stride = load_word(&b, input.strides, index, "stored_stride")?;
            let stride = b
                .build_select(equal(extent, one)?, zero, stored_stride, "aligned_stride")
                .or_llvm_err()?
                .into_int_value();
            strides.push(stride);
            extents.push(extent);
        }
        let mut compatible = if operation == Operation::Cast {
            boolean.const_all_ones()
        } else {
            equal(extents[0], extents[1])?
        };
        let extent = match operation {
            Operation::Cast => extents[0],
            Operation::Where => {
                compatible = b.build_and(compatible, equal(extents[0], extents[2])?, "same_shape").or_llvm_err()?;
                extents[0]
            }
            Operation::Compare | Operation::Binary => {
                let first_one = equal(extents[0], one)?;
                let singleton = b.build_or(first_one, equal(extents[1], one)?, "singleton").or_llvm_err()?;
                compatible = b.build_or(compatible, singleton, "broadcastable").or_llvm_err()?;
                b.build_select(first_one, extents[1], extents[0], "broadcast_extent").or_llvm_err()?.into_int_value()
            }
        };
        let nonnegative = b.build_int_compare(IntPredicate::SGE, extent, zero, "valid_extent").or_llvm_err()?;
        b.build_conditional_branch(b.build_and(compatible, nonnegative, "valid_axis").or_llvm_err()?, save, invalid)
            .or_llvm_err()?;

        b.position_at_end(save);
        b.build_store(word_slot(&b, word, shape, axis, "output_axis")?, extent).or_llvm_err()?;
        let last = b.build_int_sub(extent, one, "extent_minus_one").or_llvm_err()?;
        let last = b.build_select(equal(extent, zero)?, zero, last, "last_coordinate").or_llvm_err()?.into_int_value();
        for ((input, stride), index_phi) in inputs.iter().zip(&strides).zip(&last_indices) {
            b.build_store(word_slot(&b, word, input.aligned_strides, axis, "input_stride")?, *stride).or_llvm_err()?;
            let old = index_phi.as_basic_value().into_int_value();
            let next = saturating_mul_add(&b, ctx.i128_type(), last, *stride, old)?;
            index_phi.add_incoming(&[(&next, save)]);
        }
        let next_count = saturating_mul_add(&b, ctx.i128_type(), count, extent, zero)?;
        count_phi.add_incoming(&[(&next_count, save)]);
        axis_phi.add_incoming(&[(&axis, save)]);
        b.build_unconditional_branch(axes).or_llvm_err()?;

        b.position_at_end(validate);
        let capacity = verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<u64>();
        let maximum = word.const_int(capacity as u64, false);
        let mut fits = b.build_int_compare(IntPredicate::ULE, count, maximum, "fits_allocation").or_llvm_err()?;
        let empty = equal(count, zero)?;
        for (input, last) in inputs.iter().zip(&last_indices) {
            let within = b
                .build_int_compare(
                    IntPredicate::ULT,
                    last.as_basic_value().into_int_value(),
                    input.count,
                    "within_source",
                )
                .or_llvm_err()?;
            let present = b.build_is_not_null(input.data, "has_backing").or_llvm_err()?;
            let bounded =
                b.build_int_compare(IntPredicate::ULE, input.count, maximum, "bounded_backing").or_llvm_err()?;
            let readable = b.build_and(within, present, "readable").or_llvm_err()?;
            let readable = b.build_and(bounded, readable, "source_fits").or_llvm_err()?;
            fits =
                b.build_and(fits, b.build_or(empty, readable, "can_read").or_llvm_err()?, "all_fit").or_llvm_err()?;
        }
        b.build_conditional_branch(fits, allocate, invalid).or_llvm_err()?;

        b.position_at_end(allocate);
        let allocator = module.get_function("verum_tensor_new").or_internal("tensor allocator")?;
        let address = self.ptr_to_handle(&b, shape, "shape_address")?;
        let result = b
            .build_call(allocator, &[rank.into(), address.into(), result_dtype.into()], "result")
            .or_llvm_err()?
            .basic_value_or("tensor result")?
            .into_int_value();
        b.build_conditional_branch(equal(result, zero)?, invalid, output).or_llvm_err()?;
        b.position_at_end(output);
        let target =
            self.load_header_ptr(&b, self.handle_to_ptr(&b, result, "result_header")?, OFF_DATA, "result_data")?;
        b.build_unconditional_branch(elements).or_llvm_err()?;

        b.position_at_end(elements);
        let element = b.build_phi(word, "element").or_llvm_err()?;
        element.add_incoming(&[(&zero, output)]);
        let index = element.as_basic_value().into_int_value();
        b.build_conditional_branch(equal(index, count)?, done, coords).or_llvm_err()?;

        b.position_at_end(coords);
        let axes_left = b.build_phi(word, "dimensions_left").or_llvm_err()?;
        let quotient = b.build_phi(word, "quotient").or_llvm_err()?;
        axes_left.add_incoming(&[(&rank, elements)]);
        quotient.add_incoming(&[(&index, elements)]);
        let mut offsets = List::new();
        for _ in &inputs {
            let phi = b.build_phi(word, "physical_lane").or_llvm_err()?;
            phi.add_incoming(&[(&zero, elements)]);
            offsets.push(phi);
        }
        let positions = axes_left.as_basic_value().into_int_value();
        let logical = quotient.as_basic_value().into_int_value();
        b.build_conditional_branch(equal(positions, zero)?, write, step).or_llvm_err()?;

        b.position_at_end(step);
        let axis = b.build_int_sub(positions, one, "coordinate_axis").or_llvm_err()?;
        let axis_extent = load_word(&b, shape, axis, "axis_extent")?;
        // The empty result exits from elements before this division. The sum
        // of each input's maximum axis offsets was checked against its backing.
        let coordinate = b.build_int_unsigned_rem(logical, axis_extent, "coordinate").or_llvm_err()?;
        let next = b.build_int_unsigned_div(logical, axis_extent, "outer_coordinates").or_llvm_err()?;
        for (input, offset) in inputs.iter().zip(&offsets) {
            let stride = load_word(&b, input.aligned_strides, axis, "step")?;
            let delta = b.build_int_mul(coordinate, stride, "offset_delta").or_llvm_err()?;
            let next =
                b.build_int_add(offset.as_basic_value().into_int_value(), delta, "source_offset").or_llvm_err()?;
            offset.add_incoming(&[(&next, step)]);
        }
        axes_left.add_incoming(&[(&axis, step)]);
        quotient.add_incoming(&[(&next, step)]);
        b.build_unconditional_branch(coords).or_llvm_err()?;

        b.position_at_end(write);
        let mut lanes = List::new();
        for (input, physical) in inputs.iter().zip(&offsets) {
            lanes.push(load_word(&b, input.data, physical.as_basic_value().into_int_value(), "source_bits")?);
        }
        let bits = match operation {
            Operation::Cast => self.cast_lane(module, &b, value_type, trailing, lanes[0])?,
            Operation::Binary => self.binary_lane(module, &b, value_type, trailing, lanes[0], lanes[1])?,
            Operation::Compare => self.compare_lanes(module, &b, value_type, trailing, lanes[0], lanes[1])?,
            Operation::Where => {
                let mask = b.build_bit_cast(lanes[0], ctx.f64_type(), "mask_lane").or_llvm_err()?.into_float_value();
                let condition = b
                    .build_float_compare(FloatPredicate::UNE, mask, ctx.f64_type().const_zero(), "condition")
                    .or_llvm_err()?;
                b.build_select(condition, lanes[1], lanes[2], "selected_bits").or_llvm_err()?.into_int_value()
            }
        };
        b.build_store(word_slot(&b, word, target, index, "result_lane")?, bits).or_llvm_err()?;
        let next = b.build_int_add(index, one, "next_element").or_llvm_err()?;
        element.add_incoming(&[(&next, b.get_insert_block().or_internal("tensor lane output")?)]);
        b.build_unconditional_branch(elements).or_llvm_err()?;
        b.position_at_end(done);
        b.build_return(Some(&result)).or_llvm_err()?;
        b.position_at_end(invalid);
        if operation == Operation::Binary {
            self.emit_failure(module, &b, "incompatible tensor operands or invalid storage", "tensor_binary_error")?;
            b.build_unreachable().or_llvm_err()?;
        } else if operation == Operation::Cast {
            self.emit_failure(module, &b, "unsupported tensor dtype conversion or invalid storage", "tensor_cast_error")?;
            b.build_unreachable().or_llvm_err()?;
        } else {
            b.build_return(Some(&zero)).or_llvm_err()?;
        }
        Ok(())
    }

    /// Both precisions use binary64 storage cells. Arithmetic itself must
    /// use the declared precision, including in a chain of operations.
    fn binary_lane(
        &self,
        module: &Module<'ctx>,
        b: &Builder<'ctx>,
        dtype: IntValue<'ctx>,
        opcode: IntValue<'ctx>,
        lhs: IntValue<'ctx>,
        rhs: IntValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        use TensorBinaryOp::*;
        let ctx = self.context;
        let word = dtype.get_type();
        let f = b
            .get_insert_block()
            .and_then(|bb| bb.get_parent())
            .or_internal("tensor binary function")?;
        let block = |name| ctx.append_basic_block(f, name);
        let single = block("single");
        let double = block("double");
        let merge = block("binary_result");
        let invalid = block("invalid_binary");
        let narrow = b
            .build_int_compare(
                IntPredicate::EQ,
                dtype,
                word.const_int(DType::F32 as u64, false),
                "is_f32",
            )
            .or_llvm_err()?;
        let x = b
            .build_bit_cast(lhs, ctx.f64_type(), "lhs")
            .or_llvm_err()?
            .into_float_value();
        let y = b
            .build_bit_cast(rhs, ctx.f64_type(), "rhs")
            .or_llvm_err()?
            .into_float_value();
        b.build_conditional_branch(narrow, single, double)
            .or_llvm_err()?;
        b.position_at_end(invalid);
        // The operation code was checked once before entering the loop.
        b.build_unreachable().or_llvm_err()?;
        b.position_at_end(merge);
        let result = b.build_phi(ctx.f64_type(), "binary_value").or_llvm_err()?;
        for (start, ty, suffix) in [
            (single, ctx.f32_type(), "f32"),
            (double, ctx.f64_type(), "f64"),
        ] {
            b.position_at_end(start);
            let (a, c) = if start == single {
                (
                    b.build_float_trunc(x, ty, "x32").or_llvm_err()?,
                    b.build_float_trunc(y, ty, "y32").or_llvm_err()?,
                )
            } else {
                (x, y)
            };
            let ops = [Add, Sub, Mul, Div, Pow, Mod, Min, Max];
            let cases = ops.map(|op| (word.const_int(op as u64, false), block("binary_case")));
            b.build_switch(opcode, invalid, &cases).or_llvm_err()?;
            for (op, (_, bb)) in ops.into_iter().zip(cases) {
                b.position_at_end(bb);
                let value = match op {
                    Add => b.build_float_add(a, c, "sum").or_llvm_err()?,
                    Sub => b.build_float_sub(a, c, "difference").or_llvm_err()?,
                    Mul => b.build_float_mul(a, c, "product").or_llvm_err()?,
                    Div => b.build_float_div(a, c, "quotient").or_llvm_err()?,
                    Mod => b.build_float_rem(a, c, "remainder").or_llvm_err()?,
                    Pow | Min | Max => {
                        let function = match op {
                            Pow => "pow",
                            Min => "minnum",
                            _ => "maxnum",
                        };
                        let intrinsic = self.get_or_declare(
                            module,
                            &format!("llvm.{function}.{suffix}"),
                            ty.fn_type(&[ty.into(), ty.into()], false),
                        );
                        b.build_call(intrinsic, &[a.into(), c.into()], "binary_intrinsic")
                            .or_llvm_err()?
                            .basic_value_or("tensor binary operation")?
                            .into_float_value()
                    }
                };
                let value = if start == single {
                    b.build_float_ext(value, ctx.f64_type(), "stored")
                        .or_llvm_err()?
                } else {
                    value
                };
                b.build_unconditional_branch(merge).or_llvm_err()?;
                result.add_incoming(&[(&value, bb)]);
            }
        }
        b.position_at_end(merge);
        Ok(
            b.build_bit_cast(result.as_basic_value(), word, "result_bits")
                .or_llvm_err()?
                .into_int_value(),
        )
    }

    fn cast_lane(
        &self,
        module: &Module<'ctx>,
        b: &Builder<'ctx>,
        src: IntValue<'ctx>,
        dst: IntValue<'ctx>,
        bits: IntValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        let ctx = self.context;
        let word = bits.get_type();
        let real = ctx.f64_type();
        let is = |tag, ty: DType| {
            b.build_int_compare(IntPredicate::EQ, tag, word.const_int(ty as u64, false), "is_dtype").or_llvm_err()
        };
        let value = b.build_bit_cast(bits, real, "numeric_lane").or_llvm_err()?.into_float_value();
        let mut number = value;
        // FILL/SET_SCALAR use binary64 numeric cells. Apply signed storage
        // precision (including saturation and NaN -> zero) on either side.
        for (dtype, ty, name) in [
            (DType::I8, ctx.i8_type(), "llvm.fptosi.sat.i8.f64"),
            (DType::I32, ctx.i32_type(), "llvm.fptosi.sat.i32.f64"),
            (DType::I64, word, "llvm.fptosi.sat.i64.f64"),
        ] {
            let f = self.get_or_declare(module, name, ty.fn_type(&[real.into()], false));
            let integer = b
                .build_call(f, &[value.into()], "signed_lane")
                .or_llvm_err()?
                .basic_value_or("signed tensor lane")?
                .into_int_value();
            let signed = b.build_signed_int_to_float(integer, real, "signed_value").or_llvm_err()?;
            let applies = b.build_or(is(src, dtype)?, is(dst, dtype)?, "signed_conversion").or_llvm_err()?;
            number = b.build_select(applies, signed, number, "typed_lane").or_llvm_err()?.into_float_value();
        }
        let nonzero = b.build_float_compare(FloatPredicate::UNE, value, real.const_zero(), "nonzero").or_llvm_err()?;
        let flag = b.build_unsigned_int_to_float(nonzero, real, "mask_value").or_llvm_err()?;
        number = b.build_select(is(src, DType::Bool)?, flag, number, "numeric").or_llvm_err()?.into_float_value();
        let rounded = self.round_real_storage(b, dst, number)?;

        // USize vectors carry raw unsigned bits, unlike numeric CPU cells.
        // In particular, do not round through f64 when the destination is F32.
        let narrow = b.build_unsigned_int_to_float(bits, ctx.f32_type(), "index_single").or_llvm_err()?;
        let single = b.build_float_ext(narrow, real, "stored_single").or_llvm_err()?;
        let double = b.build_unsigned_int_to_float(bits, real, "index_double").or_llvm_err()?;
        let index = b.build_select(is(dst, DType::F32)?, single, double, "index_value").or_llvm_err()?.into_float_value();
        let selected = b.build_select(is(src, DType::U64)?, index, rounded, "converted").or_llvm_err()?;
        let result = b.build_bit_cast(selected, word, "converted_bits").or_llvm_err()?.into_int_value();
        let same = b.build_int_compare(IntPredicate::EQ, src, dst, "same_dtype").or_llvm_err()?;
        Ok(b.build_select(same, bits, result, "cast_bits").or_llvm_err()?.into_int_value())
    }

    fn compare_lanes(
        &self,
        module: &Module<'ctx>,
        b: &Builder<'ctx>,
        dtype: IntValue<'ctx>,
        op: IntValue<'ctx>,
        left: IntValue<'ctx>,
        right: IntValue<'ctx>,
    ) -> Result<IntValue<'ctx>> {
        let ctx = self.context;
        let word = left.get_type();
        let single_int = b
            .build_int_compare(IntPredicate::EQ, dtype, word.const_int(DType::I32 as u64, false), "int32")
            .or_llvm_err()?;
        let x = b.build_bit_cast(left, ctx.f64_type(), "left_float").or_llvm_err()?.into_float_value();
        let y = b.build_bit_cast(right, ctx.f64_type(), "right_float").or_llvm_err()?.into_float_value();
        // FILL and SET_SCALAR materialize numeric CPU lanes as doubles. Apply
        // the signed dtype's conversion (including truncation and saturation)
        // before comparing, exactly as the interpreter's typed stores do.
        let signed = |value: verum_llvm::values::FloatValue<'ctx>| -> Result<_> {
            let cast = |name, ty: verum_llvm::types::IntType<'ctx>| -> Result<_> {
                let f = self.get_or_declare(module, name, ty.fn_type(&[ctx.f64_type().into()], false));
                Ok(b.build_call(f, &[value.into()], "signed_lane")
                    .or_llvm_err()?
                    .basic_value_or("signed tensor lane")?
                    .into_int_value())
            };
            let narrow = cast("llvm.fptosi.sat.i32.f64", ctx.i32_type())?;
            let wide = cast("llvm.fptosi.sat.i64.f64", word)?;
            let extended = b.build_int_s_extend(narrow, word, "signed_i32").or_llvm_err()?;
            Ok(b.build_select(single_int, extended, wide, "signed_word").or_llvm_err()?.into_int_value())
        };
        let a = signed(x)?;
        let c = signed(y)?;
        let real = b
            .build_int_compare(IntPredicate::ULE, dtype, word.const_int(DType::F64 as u64, false), "real")
            .or_llvm_err()?;
        let comparisons = [
            (CompareOp::Eq, FloatPredicate::OEQ, IntPredicate::EQ),
            (CompareOp::Ne, FloatPredicate::UNE, IntPredicate::NE),
            (CompareOp::Lt, FloatPredicate::OLT, IntPredicate::SLT),
            (CompareOp::Le, FloatPredicate::OLE, IntPredicate::SLE),
            (CompareOp::Gt, FloatPredicate::OGT, IntPredicate::SGT),
            (CompareOp::Ge, FloatPredicate::OGE, IntPredicate::SGE),
        ];
        let mut result = ctx.bool_type().const_zero();
        for (code, fp, ip) in comparisons {
            let floating = b.build_float_compare(fp, x, y, "floating_compare").or_llvm_err()?;
            let integer = b.build_int_compare(ip, a, c, "signed_compare").or_llvm_err()?;
            let value = b.build_select(real, floating, integer, "comparison").or_llvm_err()?.into_int_value();
            let selected = b
                .build_int_compare(IntPredicate::EQ, op, word.const_int(code as u64, false), "selected_op")
                .or_llvm_err()?;
            result = b.build_select(selected, value, result, "boolean").or_llvm_err()?.into_int_value();
        }
        // GET_SCALAR and FILL expose native numeric lanes as doubles.
        Ok(b.build_select(result, word.const_int(1.0f64.to_bits(), false), word.const_zero(), "bool_lane")
            .or_llvm_err()?
            .into_int_value())
    }
}
