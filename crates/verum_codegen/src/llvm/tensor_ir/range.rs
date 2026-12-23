//! Real-valued CPU ranges share the dense tensor allocator and element loop.
//! Only the third operand and the rule for deriving the extent differ.
use super::storage::word_slot;
use super::*;
use verum_llvm::values::FloatValue;
use verum_vbc::dtype::DType;

#[derive(Clone, Copy)]
pub(in crate::llvm) enum TensorRangeOp {
    Arange,
    Linspace,
}

impl TensorRangeOp {
    pub(in crate::llvm) fn declare<'ctx>(
        self,
        module: &Module<'ctx>,
    ) -> Result<FunctionValue<'ctx>> {
        let ctx = module.get_context();
        let word = ctx.i64_type();
        let real = ctx.f64_type();
        let (name, signature) = match self {
            Self::Arange => (
                "verum_tensor_arange",
                word.fn_type(&[real.into(); 3], false),
            ),
            Self::Linspace => (
                "verum_tensor_linspace",
                word.fn_type(&[real.into(), real.into(), word.into()], false),
            ),
        };
        let f = module
            .get_function(name)
            .unwrap_or_else(|| module.add_function(name, signature, None));
        if f.get_type() != signature || f.get_call_conventions() != 0 {
            return Err(super::super::error::LlvmLoweringError::internal(format!(
                "incompatible tensor range ABI for {name}"
            )));
        }
        Ok(f)
    }
}

impl<'ctx> TensorIR<'ctx> {
    pub(super) fn emit_tensor_ranges(&self, module: &Module<'ctx>) -> Result<()> {
        for op in [TensorRangeOp::Arange, TensorRangeOp::Linspace] {
            let f = op.declare(module)?;
            if f.count_basic_blocks() == 0 {
                self.emit_range_body(module, f, op)?;
            }
        }
        Ok(())
    }

    fn emit_range_body(
        &self,
        module: &Module<'ctx>,
        f: FunctionValue<'ctx>,
        op: TensorRangeOp,
    ) -> Result<()> {
        let ctx = self.context;
        let b = ctx.create_builder();
        let word = ctx.i64_type();
        let real = ctx.f64_type();
        let zero = word.const_zero();
        let one = word.const_int(1, false);
        let limit = (verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<f64>()) as u64;
        let block = |name| ctx.append_basic_block(f, name);
        let entry = block("entry");
        let allocate = block("allocate");
        let initialized = block("initialized");
        let fill = block("fill");
        let done = block("done");
        let invalid = block("invalid");
        let failed = block("allocation_failed");
        b.position_at_end(entry);
        let extent = b.build_alloca(word, "extent").or_llvm_err()?;
        let start = f
            .get_nth_param(0)
            .or_internal("missing range start")?
            .into_float_value();
        let end = f
            .get_nth_param(1)
            .or_internal("missing range end")?
            .into_float_value();
        let third = f.get_nth_param(2).or_internal("missing step or count")?;
        let finite = |x: FloatValue<'ctx>| {
            let abs = module
                .get_function("llvm.fabs.f64")
                .or_internal("missing fabs")?;
            let magnitude = b
                .build_call(abs, &[x.into()], "magnitude")
                .or_llvm_err()?
                .basic_value_or("range magnitude")?
                .into_float_value();
            b.build_float_compare(
                FloatPredicate::OLE,
                magnitude,
                real.const_float(f64::MAX),
                "finite",
            )
            .or_llvm_err()
        };
        let endpoints = b
            .build_and(finite(start)?, finite(end)?, "finite_endpoints")
            .or_llvm_err()?;
        let span = b.build_float_sub(end, start, "span").or_llvm_err()?;
        let (count, step, message) = match op {
            TensorRangeOp::Arange => {
                let step = third.into_float_value();
                let nonzero = b
                    .build_float_compare(FloatPredicate::ONE, step, real.const_zero(), "nonzero")
                    .or_llvm_err()?;
                let valid_step = b
                    .build_and(nonzero, finite(step)?, "valid_step")
                    .or_llvm_err()?;
                let valid = b
                    .build_and(endpoints, valid_step, "valid_inputs")
                    .or_llvm_err()?;
                let measure = block("measure");
                b.build_conditional_branch(valid, measure, invalid)
                    .or_llvm_err()?;
                b.position_at_end(measure);
                let distance = b.build_float_div(span, step, "distance").or_llvm_err()?;
                let ceil = module
                    .get_function("llvm.ceil.f64")
                    .or_internal("missing ceil")?;
                let rounded = b
                    .build_call(ceil, &[distance.into()], "length")
                    .or_llvm_err()?
                    .basic_value_or("range length")?
                    .into_float_value();
                let positive = b
                    .build_float_compare(
                        FloatPredicate::OGE,
                        rounded,
                        real.const_float(1.0),
                        "positive",
                    )
                    .or_llvm_err()?;
                let fits = b
                    .build_float_compare(
                        FloatPredicate::OLE,
                        rounded,
                        real.const_float(limit as f64),
                        "fits",
                    )
                    .or_llvm_err()?;
                let valid = b.build_and(positive, fits, "valid_length").or_llvm_err()?;
                b.build_conditional_branch(valid, allocate, invalid)
                    .or_llvm_err()?;
                b.position_at_end(allocate);
                // Conversion of infinity or out-of-range input produces poison in LLVM.
                let count = b
                    .build_float_to_unsigned_int(rounded, word, "count")
                    .or_llvm_err()?;
                (count, step, "invalid tensor arange")
            }
            TensorRangeOp::Linspace => {
                let count = third.into_int_value();
                let intervals = b.build_int_sub(count, one, "intervals").or_llvm_err()?;
                // Unsigned wrap on a zero count also exceeds the allocation limit.
                let fits = b
                    .build_int_compare(
                        IntPredicate::ULT,
                        intervals,
                        word.const_int(limit, false),
                        "fits",
                    )
                    .or_llvm_err()?;
                let singleton = b
                    .build_int_compare(IntPredicate::EQ, intervals, zero, "singleton")
                    .or_llvm_err()?;
                let denom = b
                    .build_select(singleton, one, intervals, "denominator")
                    .or_llvm_err()?
                    .into_int_value();
                let denom = b
                    .build_unsigned_int_to_float(denom, real, "divisor")
                    .or_llvm_err()?;
                let stride = b.build_float_div(span, denom, "stride").or_llvm_err()?;
                let step = b
                    .build_select(singleton, real.const_zero(), stride, "step")
                    .or_llvm_err()?
                    .into_float_value();
                let valid = b.build_and(endpoints, fits, "valid_inputs").or_llvm_err()?;
                let valid = b
                    .build_and(valid, finite(step)?, "valid_step")
                    .or_llvm_err()?;
                b.build_conditional_branch(valid, allocate, invalid)
                    .or_llvm_err()?;
                b.position_at_end(allocate);
                (count, step, "invalid tensor linspace")
            }
        };
        b.build_store(extent, count).or_llvm_err()?;
        let shape = self.ptr_to_handle(&b, extent, "shape")?;
        let dtype = word.const_int(DType::F64 as u64, false);
        let new = module
            .get_function("verum_tensor_new")
            .or_internal("missing tensor allocator")?;
        let handle = b
            .build_call(new, &[one.into(), shape.into(), dtype.into()], "handle")
            .or_llvm_err()?
            .basic_value_or("range handle")?
            .into_int_value();
        let present = b
            .build_int_compare(IntPredicate::NE, handle, zero, "allocated")
            .or_llvm_err()?;
        b.build_conditional_branch(present, initialized, failed)
            .or_llvm_err()?;
        b.position_at_end(initialized);
        let header = self.handle_to_ptr(&b, handle, "header")?;
        let data = self.load_header_ptr(&b, header, OFF_DATA, "data")?;
        b.build_unconditional_branch(fill).or_llvm_err()?;

        b.position_at_end(fill);
        let position = b.build_phi(word, "position").or_llvm_err()?;
        let index = position.as_basic_value().into_int_value();
        let scale = b
            .build_unsigned_int_to_float(index, real, "scale")
            .or_llvm_err()?;
        let delta = b.build_float_mul(step, scale, "delta").or_llvm_err()?;
        let value = b.build_float_add(start, delta, "value").or_llvm_err()?;
        let slot = word_slot(&b, word, data, index, "element")?;
        b.build_store(slot, value).or_llvm_err()?;
        let next = b.build_int_add(index, one, "next").or_llvm_err()?;
        position.add_incoming(&[(&zero, initialized), (&next, fill)]);
        let more = b
            .build_int_compare(IntPredicate::ULT, next, count, "more")
            .or_llvm_err()?;
        b.build_conditional_branch(more, fill, done).or_llvm_err()?;
        b.position_at_end(done);
        b.build_return(Some(&handle)).or_llvm_err()?;
        b.position_at_end(invalid);
        self.emit_failure(module, &b, message, "invalid_tensor_range")?;
        b.build_unreachable().or_llvm_err()?;
        b.position_at_end(failed);
        self.emit_failure(
            module,
            &b,
            "tensor range allocation failed",
            "tensor_range_allocation",
        )?;
        b.build_unreachable().or_llvm_err()?;
        Ok(())
    }
}
