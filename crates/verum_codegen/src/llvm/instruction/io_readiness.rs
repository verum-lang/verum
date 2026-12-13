//! Lower one descriptor wait. A zero deadline still performs one poll.
//! Neither operation may consume bytes or change the socket's timeout.
use super::{BuildExt, CallSiteExt, FunctionContext, LlvmLoweringError, OptionExt, Result};
use crate::llvm::{
    error::mark_platform_extern,
    syscall_registry::emit_linux_syscall_inline,
    target_triple::{target_is_aarch64, target_is_darwin, target_is_linux, target_is_x86_64},
};
use verum_llvm::{
    AddressSpace, IntPredicate,
    module::Linkage,
    values::{BasicValueEnum, FunctionValue, IntValue},
};
use verum_vbc::instruction::Reg;

const POLLIN: u64 = 0x01;
const POLLOUT: u64 = 0x04;
const POLLERR: u64 = 0x08;
const POLLHUP: u64 = 0x10;
const POLLNVAL: u64 = 0x20;

fn signed_word<'ctx>(ctx: &FunctionContext<'_, 'ctx>, reg: Reg) -> Result<IntValue<'ctx>> {
    // A missing alloca normally reads as zero. Here that would silently
    // select stdin or turn a wait into a nonblocking probe.
    if ctx.is_alloca_mode() && ctx.get_alloca_ptr(reg.0).is_none() {
        return Err(LlvmLoweringError::InvalidRegister(reg.0));
    }
    let BasicValueEnum::IntValue(value) = ctx.get_register(reg.0)? else {
        return Err(LlvmLoweringError::unsupported(
            "descriptor readiness requires Int operands",
        ));
    };
    let word = ctx.types().i64_type();
    match value.get_type().get_bit_width() {
        64 => Ok(value),
        32 => ctx
            .builder()
            .build_int_s_extend(value, word, "wait_signed")
            .or_llvm_err(),
        // A reused register can have an i128 slot for its entire function.
        128 if ctx.is_wide_int_register(reg.0) => ctx
            .builder()
            .build_int_truncate(value, word, "wait_word")
            .or_llvm_err(),
        _ => Err(LlvmLoweringError::unsupported(
            "invalid descriptor readiness operand width",
        )),
    }
}

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    operands: &[u8],
    readable: bool,
) -> Result<()> {
    let registers = verum_vbc::encoding::decode_io_wait_operands(operands).map_err(|error| {
        LlvmLoweringError::unsupported(format!("invalid descriptor readiness registers: {error}"))
    })?;
    if ctx
        .vbc_module()
        .is_some_and(|module| module.header.version_minor < verum_vbc::format::IO_READINESS_VERSION)
    {
        return Err(LlvmLoweringError::unsupported(
            "descriptor readiness requires a newer VBC version",
        ));
    }
    let count = ctx
        .body_register_count
        .or_internal("descriptor readiness requires an active body")?;
    if let Some(invalid) = registers.iter().find(|register| register.0 >= count) {
        return Err(LlvmLoweringError::InvalidRegister(invalid.0));
    }
    let [dst, fd, timeout] = registers;
    let fd = signed_word(ctx, fd)?;
    let timeout = signed_word(ctx, timeout)?;
    let events = ctx
        .llvm_context()
        .i16_type()
        .const_int(if readable { POLLIN } else { POLLOUT }, false);
    let runtime = runtime(ctx)?;
    let result = ctx
        .builder()
        .build_call(
            runtime,
            &[fd.into(), timeout.into(), events.into()],
            "readiness",
        )
        .or_llvm_err()?
        .basic_value_or("descriptor readiness returned void")?;
    ctx.set_register(dst.0, result);
    Ok(())
}

fn runtime<'ctx>(ctx: &FunctionContext<'_, 'ctx>) -> Result<FunctionValue<'ctx>> {
    let cache = ctx
        .readiness_runtime
        .or_internal("descriptor readiness requires module lowering state")?;
    if let Some(&function) = cache.get() {
        return Ok(function);
    }
    let module = ctx.get_module();
    let triple = module.get_triple();
    let target = triple.as_str().to_string_lossy();
    let linux = target_is_linux(module);
    let x86 = target_is_x86_64(module);
    if !(linux || target_is_darwin(module))
        || !(x86 || target_is_aarch64(module))
        || target.contains("x32")
        || target.contains("ilp32")
        || target.contains("arm64_32")
    {
        return Err(LlvmLoweringError::unsupported(format!(
            "descriptor readiness requires Darwin or Linux x86-64/AArch64 LP64, target is {target}"
        )));
    }
    let llvm = ctx.llvm_context();
    let word = llvm.i64_type();
    let int = llvm.i32_type();
    let flags = llvm.i16_type();
    let ty = word.fn_type(&[word.into(), word.into(), flags.into()], false);
    let function = module.add_function("__verum_descriptor_readiness", ty, Some(Linkage::Internal));
    let fd = function
        .get_nth_param(0)
        .or_internal("missing descriptor")?
        .into_int_value();
    let timeout = function
        .get_nth_param(1)
        .or_internal("missing timeout")?
        .into_int_value();
    let events = function
        .get_nth_param(2)
        .or_internal("missing events")?
        .into_int_value();
    let builder = llvm.create_builder();
    let entry = llvm.append_basic_block(function, "entry");
    let wait = llvm.append_basic_block(function, "wait");
    let classify = llvm.append_basic_block(function, "classify");
    let error = llvm.append_basic_block(function, "error");
    let done = llvm.append_basic_block(function, "done");
    builder.position_at_end(entry);

    // pollfd has a signed int descriptor followed by two short masks.
    let layout = llvm.struct_type(&[int.into(), flags.into(), flags.into()], false);
    let descriptor = builder.build_alloca(layout, "pollfd").or_llvm_err()?;
    let field = |index| {
        builder
            .build_struct_gep(layout, descriptor, index, "poll_field")
            .or_llvm_err()
    };
    let fd_ptr = field(0)?;
    let events_ptr = field(1)?;
    let revents_ptr = field(2)?;
    let timespec = if linux {
        let layout = llvm.struct_type(&[word.into(), word.into()], false);
        let slot = builder.build_alloca(layout, "timespec").or_llvm_err()?;
        Some((layout, slot))
    } else {
        None
    };
    let zero = word.const_zero();
    let max = word.const_int(i32::MAX as u64, false);
    // Unsigned comparison also rejects negative descriptors, which poll
    // would otherwise silently ignore. Validate before narrowing to int.
    let invalid = builder
        .build_int_compare(IntPredicate::UGT, fd, max, "invalid_fd")
        .or_llvm_err()?;
    let negative = builder
        .build_int_compare(IntPredicate::SLT, timeout, zero, "negative")
        .or_llvm_err()?;
    let initial = builder
        .build_select(negative, zero, timeout, "duration")
        .or_llvm_err()?
        .into_int_value();
    builder
        .build_conditional_branch(invalid, error, wait)
        .or_llvm_err()?;

    builder.position_at_end(wait);
    let remaining = builder.build_phi(word, "remaining").or_llvm_err()?;
    remaining.add_incoming(&[(&initial, entry)]);
    let left = remaining.as_basic_value().into_int_value();
    // Darwin poll takes a signed 32-bit millisecond count. Long waits
    // continue after complete timeout slices, without wrapping to -1.
    let long = builder
        .build_int_compare(IntPredicate::UGT, left, max, "long_wait")
        .or_llvm_err()?;
    let slice = builder
        .build_select(long, max, left, "slice_ms")
        .or_llvm_err()?
        .into_int_value();
    let fd32 = builder.build_int_truncate(fd, int, "fd").or_llvm_err()?;
    builder.build_store(fd_ptr, fd32).or_llvm_err()?;
    builder.build_store(events_ptr, events).or_llvm_err()?;
    builder
        .build_store(revents_ptr, flags.const_zero())
        .or_llvm_err()?;
    let status = if let Some((layout, slot)) = timespec {
        // The direct ppoll syscall may write back the remaining timeout.
        // Rebuild both native words for every slice. No signal mask.
        let thousand = word.const_int(1000, false);
        let seconds = builder
            .build_int_unsigned_div(slice, thousand, "seconds")
            .or_llvm_err()?;
        let millis = builder
            .build_int_unsigned_rem(slice, thousand, "millis")
            .or_llvm_err()?;
        let nanos = builder
            .build_int_mul(millis, word.const_int(1_000_000, false), "nanos")
            .or_llvm_err()?;
        for (index, value) in [(0, seconds), (1, nanos)] {
            let part = builder
                .build_struct_gep(layout, slot, index, "ts_field")
                .or_llvm_err()?;
            builder.build_store(part, value).or_llvm_err()?;
        }
        let address = builder
            .build_ptr_to_int(descriptor, word, "fds")
            .or_llvm_err()?;
        let timeout = builder
            .build_ptr_to_int(slot, word, "timeout_ptr")
            .or_llvm_err()?;
        // SYS_PPOLL in core.sys.linux.arch (x86-64, AArch64).
        emit_linux_syscall_inline(
            &builder,
            llvm,
            module,
            if x86 { 271 } else { 73 },
            &[address, word.const_int(1, false), timeout, zero, zero],
        )?
    } else {
        // The libSystem signature is int poll(struct pollfd *, nfds_t, int),
        // with 32-bit nfds_t. Reject a conflicting declaration or local body.
        let ptr = llvm.ptr_type(AddressSpace::default());
        let abi = int.fn_type(&[ptr.into(), int.into(), int.into()], false);
        let poll = module
            .get_function("poll")
            .unwrap_or_else(|| module.add_function("poll", abi, None));
        if poll.get_type() != abi
            || poll.get_call_conventions() != 0
            || poll.count_basic_blocks() != 0
        {
            return Err(LlvmLoweringError::unsupported(
                "incompatible Darwin poll declaration",
            ));
        }
        mark_platform_extern(llvm, poll);
        let ms = builder.build_int_truncate(slice, int, "ms").or_llvm_err()?;
        let value = builder
            .build_call(
                poll,
                &[descriptor.into(), int.const_int(1, false).into(), ms.into()],
                "poll_result",
            )
            .or_llvm_err()?
            .basic_value_or("Darwin poll returned void")?
            .into_int_value();
        builder
            .build_int_s_extend(value, word, "status")
            .or_llvm_err()?
    };
    let returned = builder
        .build_load(flags, revents_ptr, "revents")
        .or_llvm_err()?
        .into_int_value();
    let bad_mask = builder
        .build_and(returned, flags.const_int(POLLNVAL, false), "bad_mask")
        .or_llvm_err()?;
    let bad_fd = builder
        .build_int_compare(IntPredicate::NE, bad_mask, flags.const_zero(), "bad_fd")
        .or_llvm_err()?;
    let failed = builder
        .build_int_compare(IntPredicate::SLT, status, zero, "failed")
        .or_llvm_err()?;
    let bad = builder
        .build_or(failed, bad_fd, "error_result")
        .or_llvm_err()?;
    builder
        .build_conditional_branch(bad, error, classify)
        .or_llvm_err()?;

    builder.position_at_end(classify);
    let expired = builder
        .build_int_compare(IntPredicate::EQ, status, zero, "slice_expired")
        .or_llvm_err()?;
    let retry = builder.build_and(expired, long, "retry").or_llvm_err()?;
    let rest = builder.build_int_sub(left, slice, "rest").or_llvm_err()?;
    remaining.add_incoming(&[(&rest, classify)]);
    builder
        .build_conditional_branch(retry, wait, done)
        .or_llvm_err()?;

    builder.position_at_end(error);
    builder
        .build_return(Some(&word.const_all_ones()))
        .or_llvm_err()?;

    builder.position_at_end(done);
    // HUP/ERR let the next read or write observe EOF or its precise error.
    let mask = builder
        .build_or(
            events,
            flags.const_int(POLLERR | POLLHUP, false),
            "ready_mask",
        )
        .or_llvm_err()?;
    let selected = builder
        .build_and(returned, mask, "selected")
        .or_llvm_err()?;
    let ready = builder
        .build_int_compare(IntPredicate::NE, selected, flags.const_zero(), "ready")
        .or_llvm_err()?;
    let status = builder
        .build_select(expired, llvm.bool_type().const_zero(), ready, "observed")
        .or_llvm_err()?
        .into_int_value();
    let result = builder
        .build_int_z_extend(status, word, "result")
        .or_llvm_err()?;
    builder.build_return(Some(&result)).or_llvm_err()?;
    cache
        .set(function)
        .map_err(|_| LlvmLoweringError::internal("duplicate descriptor readiness helper"))?;
    Ok(function)
}
