//! A native image has no source compiler. It can still own engines and
//! independent failed outcomes. Only the VBC interpreter installs a hook.
use super::{
    BuildExt, CallSiteExt, FunctionContext, FunctionValue, IntPredicate, IntValue,
    LlvmLoweringError, OptionExt, PointerValue, Reg, Result, emit_runtime_abort,
};
use crate::llvm::error::get_or_declare_function;
use verum_common::Maybe;
use verum_llvm::{AtomicOrdering, module::Linkage, values::BasicValueEnum};
use verum_vbc::{
    instruction::ExtendedSubOpcode as Op,
    interpreter::script_engine::ScriptError,
    intrinsics::{INTRINSIC_REGISTRY, IntrinsicCategory, registry::CodegenStrategy},
};

// These cannot denote a valid handle or an error kind.
const INVALID: u64 = u64::MAX;
const EXHAUSTED: u64 = u64::MAX - 1;
const NAME: &str = "verum.script.transition";

#[derive(Clone, Copy, PartialEq)]
enum Action {
    Open,
    Run,
    ReadEngine,
    FreeEngine,
    ReadOutcome,
    FreeOutcome,
    ProjectNil,
}

// The registry owns arity and the destination convention, including multi-byte
// registers. The native failure path does not inspect source bytes or arguments.
fn decode(op: Op, operands: &[u8]) -> Result<(Maybe<Reg>, Maybe<Reg>)> {
    let table = &*INTRINSIC_REGISTRY;
    let intrinsic = table
        .by_category(IntrinsicCategory::Scripting)
        .iter()
        .filter_map(|name| table.lookup(name))
        .find(|item| matches!(&item.strategy, CodegenStrategy::ExtendedSubOp(code) if *code == op))
        .or_internal("script operation has no registry entry")?;
    let mut cursor = 0;
    let mut next = || {
        verum_vbc::encoding::decode_reg(operands, &mut cursor)
            .map_err(|_| LlvmLoweringError::unsupported("truncated script register"))
    };
    let dst = match intrinsic.return_count {
        0 => None,
        1 => Some(next()?),
        _ => {
            return Err(LlvmLoweringError::unsupported(
                "invalid script return count",
            ));
        }
    };
    let mut first = None;
    for index in 0..intrinsic.param_count {
        let reg = next()?;
        if index == 0 {
            first = Some(reg);
        }
    }
    if cursor != operands.len() {
        return Err(LlvmLoweringError::unsupported("trailing script operands"));
    }
    Ok((dst, first))
}

pub(super) fn lower(ctx: &mut FunctionContext<'_, '_>, op: Op, operands: &[u8]) -> Result<()> {
    use Op::*;
    enum Output {
        Unit,
        Word,
        NilInt,
        NilFloat,
        NilBool,
        IsOk,
        Error,
        Empty,
    }
    let (action, output) = match op {
        ScriptEngineNew | ScriptEngineNewSandboxed => (Action::Open, Output::Word),
        ScriptEngineEval | ScriptEngineCall | ScriptEngineCallArgs => (Action::Run, Output::Word),
        ScriptEngineFree => (Action::FreeEngine, Output::Unit),
        ScriptEngineStdout => (Action::ReadEngine, Output::Empty),
        ScriptEngineLastError => (Action::ReadEngine, Output::Error),
        ScriptEngineLastErrorKind => (Action::ReadEngine, Output::Word),
        ScriptOutcomeFree => (Action::FreeOutcome, Output::Unit),
        ScriptOutcomeListElemSub | ScriptOutcomeMapKeySub | ScriptOutcomeMapValueSub => {
            (Action::ProjectNil, Output::Word)
        }
        ScriptOutcomeIsOk => (Action::ReadOutcome, Output::IsOk),
        ScriptOutcomeError => (Action::ReadOutcome, Output::Error),
        ScriptOutcomeStdout
        | ScriptOutcomeAsText
        | ScriptOutcomeListElemText
        | ScriptOutcomeMapKeyText
        | ScriptOutcomeMapValueText => (Action::ReadOutcome, Output::Empty),
        ScriptOutcomeAsBool
        | ScriptOutcomeListElemBool
        | ScriptOutcomeMapKeyBool
        | ScriptOutcomeMapValueBool => (Action::ReadOutcome, Output::NilBool),
        ScriptOutcomeAsFloat
        | ScriptOutcomeListElemFloat
        | ScriptOutcomeMapKeyFloat
        | ScriptOutcomeMapValueFloat => (Action::ReadOutcome, Output::NilFloat),
        ScriptOutcomeKind
        | ScriptOutcomeAsInt
        | ScriptOutcomeListLen
        | ScriptOutcomeListElemKind
        | ScriptOutcomeListElemInt
        | ScriptOutcomeMapLen
        | ScriptOutcomeMapKeyKind
        | ScriptOutcomeMapKeyInt
        | ScriptOutcomeMapValueKind
        | ScriptOutcomeMapValueInt => (Action::ReadOutcome, Output::NilInt),
        _ => {
            return Err(LlvmLoweringError::unsupported(
                "script operation requires an interpreter",
            ));
        }
    };
    let (dst, first) = decode(op, operands)?;
    if dst.is_none() != matches!(output, Output::Unit) {
        return Err(LlvmLoweringError::unsupported(
            "inconsistent script result arity",
        ));
    }
    let word = ctx.types().i64_type();
    let b = ctx.builder();
    let key = if action == Action::Open {
        // Sandboxing applies to execution. Compilation fails before a VM starts.
        word.const_zero()
    } else {
        let input = first.or_internal("script operation requires a handle")?;
        match ctx.get_register(input.0)? {
            BasicValueEnum::IntValue(value) if value.get_type() == word => value,
            BasicValueEnum::PointerValue(ptr) => b
                .build_ptr_to_int(ptr, word, "script_handle")
                .or_llvm_err()?,
            _ => {
                return Err(LlvmLoweringError::unsupported(
                    "invalid script handle representation",
                ));
            }
        }
    };
    let value = b
        .build_call(
            transition(ctx)?,
            &[word.const_int(action as u64, false).into(), key.into()],
            "script_status",
        )
        .or_llvm_err()?
        .basic_value_or("native script transition")?
        .into_int_value();
    let block = |name| ctx.llvm_context().append_basic_block(ctx.function(), name);
    let invalid = block("invalid_script_handle");
    let exhausted = block("script_resource_exhausted");
    let ready = block("script_ready");
    b.build_switch(
        value,
        ready,
        &[
            (word.const_int(INVALID, false), invalid),
            (word.const_int(EXHAUSTED, false), exhausted),
        ],
    )
    .or_llvm_err()?;
    for (block, message) in [
        (invalid, "invalid or expired script handle"),
        (exhausted, "script handle allocation failed"),
    ] {
        b.position_at_end(block);
        emit_runtime_abort(ctx, message, "script_handle_error")?;
        b.build_unreachable().or_llvm_err()?;
    }
    b.position_at_end(ready);
    let Some(dst) = dst else { return Ok(()) };
    let dst = dst.0;
    // A failed compilation has a Nil value, empty stdout and a real error.
    // Projecting any missing element yields a separate, successful Nil outcome.
    match output {
        Output::IsOk | Output::NilBool => {
            let ok = if matches!(output, Output::IsOk) {
                b.build_int_compare(IntPredicate::EQ, value, word.const_zero(), "script_ok")
                    .or_llvm_err()?
            } else {
                ctx.types().bool_type().const_zero()
            };
            ctx.set_register(dst, ok.into());
            ctx.mark_bool_register(dst);
        }
        Output::NilFloat => {
            ctx.set_register(dst, ctx.types().f64_type().const_zero().into());
            ctx.mark_float_register(dst);
        }
        Output::Error | Output::Empty => {
            let text = if matches!(output, Output::Error) {
                diagnostic(ctx, value)?
            } else {
                super::static_text(ctx, "", "script_empty")?
            };
            ctx.set_register(dst, text.into());
            ctx.mark_text_register(dst);
        }
        Output::Word => ctx.set_register(dst, value.into()),
        Output::NilInt => ctx.set_register(dst, word.const_zero().into()),
        Output::Unit => return Err(LlvmLoweringError::internal("unexpected script destination")),
    }
    Ok(())
}

// Allocate one ordinary Text descriptor per read. Its bytes survive both frees.
fn diagnostic<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    kind: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let message = ScriptError::CompilerUnavailable.to_string();
    let data = b
        .build_global_string_ptr(&message, "script_unavailable")
        .or_llvm_err()?;
    let failed = b
        .build_int_compare(IntPredicate::NE, kind, word.const_zero(), "script_failed")
        .or_llvm_err()?;
    let len = b
        .build_select(
            failed,
            word.const_int(message.len() as u64, false),
            word.const_zero(),
            "script_message_len",
        )
        .or_llvm_err()?;
    let borrow = get_or_declare_function(
        ctx.get_module(),
        "verum_text_borrow",
        word.fn_type(&[ctx.types().ptr_type().into(), word.into()], false),
    );
    Ok(b.build_call(
        borrow,
        &[data.as_pointer_value().into(), len.into()],
        "script_message",
    )
    .or_llvm_err()?
    .basic_value_or("script diagnostic Text")?
    .into_int_value())
}

/// One private transition per native module. Both lists contain three-word
/// allocations [next, key, error kind]. A single increasing counter issues
/// both kinds of opaque handle. Reusing a node address must never revive a
/// retired outcome, even if its replacement has the same kind. Only a live chain
/// supplies addresses to load or release. Nothing can re-enter Verum while
/// the lock is held, including diagnostics and Text allocation.
fn transition<'ctx>(ctx: &FunctionContext<'_, 'ctx>) -> Result<FunctionValue<'ctx>> {
    let module = ctx.get_module();
    let c = ctx.llvm_context();
    let word = c.i64_type();
    let ptr = ctx.types().ptr_type();
    let small = c.i32_type();
    let signature = word.fn_type(&[word.into(), word.into()], false);
    if let Some(f) = module.get_function(NAME) {
        if f.get_linkage() != Linkage::Private
            || f.get_type() != signature
            || f.count_basic_blocks() == 0
        {
            return Err(LlvmLoweringError::internal(
                "native script transition name collision",
            ));
        }
        return Ok(f);
    }
    let f = module.add_function(NAME, signature, Some(Linkage::Private));
    let b = c.create_builder();
    let block = |name| c.append_basic_block(f, name);
    let entry = block("entry");
    let acquire = block("acquire");
    let locked = block("locked");
    let scan = block("scan");
    let compare = block("compare");
    let found = block("found");
    let release = block("release");
    let read = block("read");
    let child = block("create_outcome");
    let allocate = block("allocate");
    let publish = block("publish");
    let record = block("record_error");
    let issue = block("issue_id");
    let absent = block("absent");
    let exhausted = block("exhausted");
    let finish = block("finish");

    let head = |name| {
        let global = module.add_global(ptr, None, name);
        global.set_linkage(Linkage::Private);
        global.set_initializer(&ptr.const_null());
        global.as_pointer_value()
    };
    let engines = head("verum.script.engines");
    let outcomes = head("verum.script.outcomes");
    let next = module.add_global(word, None, "verum.script.next_id");
    next.set_linkage(Linkage::Private);
    next.set_initializer(&word.const_int(1, false));
    let lock = module.add_global(small, None, "verum.script.lock");
    lock.set_linkage(Linkage::Private);
    lock.set_initializer(&small.const_zero());
    let lock = lock.as_pointer_value();
    let op = f
        .get_first_param()
        .or_internal("script action")?
        .into_int_value();
    let handle = f
        .get_nth_param(1)
        .or_internal("script handle")?
        .into_int_value();
    let code = |action: Action| word.const_int(action as u64, false);
    let is = |action| {
        b.build_int_compare(IntPredicate::EQ, op, code(action), "is_action")
            .or_llvm_err()
    };
    let field = |node: PointerValue<'ctx>, index: u64| {
        // SAFETY: the node comes from a live chain or a fresh three-word
        // allocation. Index 1 addresses its key and index 2 its error kind.
        unsafe {
            b.build_in_bounds_gep(word, node, &[word.const_int(index, false)], "script_field")
                .or_llvm_err()
        }
    };
    let bytes = word.const_int(3 * verum_common::layout::POINTER_SIZE, false);
    let failure = word.const_int(ScriptError::CompilerUnavailable.kind_code() as u64, false);
    let os_alloc =
        get_or_declare_function(module, "verum_os_alloc", ptr.fn_type(&[word.into()], false));
    let os_free = get_or_declare_function(
        module,
        "verum_os_free",
        c.void_type().fn_type(&[ptr.into(), word.into()], false),
    );

    b.position_at_end(entry);
    let open = is(Action::Open)?;
    let eval = is(Action::Run)?;
    let outcome = b
        .build_or(
            is(Action::ReadOutcome)?,
            is(Action::FreeOutcome)?,
            "outcome_access",
        )
        .or_llvm_err()?;
    let outcome = b
        .build_or(outcome, is(Action::ProjectNil)?, "outcome_input")
        .or_llvm_err()?;
    let root = b
        .build_select(outcome, outcomes, engines, "script_list")
        .or_llvm_err()?
        .into_pointer_value();
    b.build_unconditional_branch(acquire).or_llvm_err()?;
    b.position_at_end(acquire);
    let cas = b
        .build_cmpxchg(
            lock,
            small.const_zero(),
            small.const_int(1, false),
            AtomicOrdering::Acquire,
            AtomicOrdering::Monotonic,
        )
        .or_llvm_err()?;
    let acquired = b
        .build_extract_value(cas, 1, "acquired")
        .or_llvm_err()?
        .into_int_value();
    b.build_conditional_branch(acquired, locked, acquire)
        .or_llvm_err()?;

    b.position_at_end(locked);
    let id = b
        .build_load(word, next.as_pointer_value(), "next_id")
        .or_llvm_err()?
        .into_int_value();
    b.build_conditional_branch(open, issue, scan)
        .or_llvm_err()?;
    b.position_at_end(issue);
    let owner = b.build_phi(ptr, "engine_state").or_llvm_err()?;
    owner.add_incoming(&[(&ptr.const_null(), locked)]);
    let room = b
        .build_int_compare(
            IntPredicate::ULE,
            id,
            word.const_int(verum_vbc::value::MAX_SMALL_INT as u64, false),
            "id_available",
        )
        .or_llvm_err()?;
    b.build_conditional_branch(room, allocate, exhausted)
        .or_llvm_err()?;

    b.position_at_end(scan);
    let link = b.build_phi(ptr, "link").or_llvm_err()?;
    link.add_incoming(&[(&root, locked)]);
    let location = link.as_basic_value().into_pointer_value();
    let node = b
        .build_load(ptr, location, "node")
        .or_llvm_err()?
        .into_pointer_value();
    let live = b.build_is_not_null(node, "live").or_llvm_err()?;
    b.build_conditional_branch(live, compare, absent)
        .or_llvm_err()?;
    b.position_at_end(compare);
    let key = b
        .build_load(word, field(node, 1)?, "key")
        .or_llvm_err()?
        .into_int_value();
    let matches = b
        .build_int_compare(IntPredicate::EQ, handle, key, "matches_handle")
        .or_llvm_err()?;
    link.add_incoming(&[(&node, compare)]);
    b.build_conditional_branch(matches, found, scan)
        .or_llvm_err()?;
    b.position_at_end(found);
    let state = field(node, 2)?;
    b.build_switch(
        op,
        absent,
        &[
            (code(Action::Run), child),
            (code(Action::ProjectNil), child),
            (code(Action::ReadEngine), read),
            (code(Action::ReadOutcome), read),
            (code(Action::FreeEngine), release),
            (code(Action::FreeOutcome), release),
        ],
    )
    .or_llvm_err()?;

    b.position_at_end(release);
    let successor = b.build_load(ptr, node, "successor").or_llvm_err()?;
    b.build_store(location, successor).or_llvm_err()?;
    b.build_call(os_free, &[node.into(), bytes.into()], "")
        .or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(read);
    let status = b
        .build_load(word, state, "error_kind")
        .or_llvm_err()?
        .into_int_value();
    b.build_unconditional_branch(finish).or_llvm_err()?;

    b.position_at_end(child);
    owner.add_incoming(&[(&state, child)]);
    b.build_unconditional_branch(issue).or_llvm_err()?;
    b.position_at_end(allocate);
    let fresh = b
        .build_call(os_alloc, &[bytes.into()], "script_allocation")
        .or_llvm_err()?
        .basic_value_or("native script node")?
        .into_pointer_value();
    let allocated = b.build_is_not_null(fresh, "allocated").or_llvm_err()?;
    b.build_conditional_branch(allocated, publish, exhausted)
        .or_llvm_err()?;

    b.position_at_end(publish);
    let chain = b
        .build_select(open, engines, outcomes, "publish_list")
        .or_llvm_err()?
        .into_pointer_value();
    let issued = id;
    let initial = b
        .build_select(eval, failure, word.const_zero(), "initial_error")
        .or_llvm_err()?;
    let previous = b.build_load(ptr, chain, "previous_head").or_llvm_err()?;
    b.build_store(fresh, previous).or_llvm_err()?;
    b.build_store(field(fresh, 1)?, issued).or_llvm_err()?;
    b.build_store(field(fresh, 2)?, initial).or_llvm_err()?;
    b.build_store(chain, fresh).or_llvm_err()?;
    let next_id = b
        .build_int_add(id, word.const_int(1, false), "next_id")
        .or_llvm_err()?;
    b.build_store(next.as_pointer_value(), next_id)
        .or_llvm_err()?;
    b.build_conditional_branch(eval, record, finish)
        .or_llvm_err()?;
    b.position_at_end(record);
    b.build_store(owner.as_basic_value().into_pointer_value(), failure)
        .or_llvm_err()?;
    b.build_unconditional_branch(finish).or_llvm_err()?;

    b.position_at_end(absent);
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(exhausted);
    b.build_unconditional_branch(finish).or_llvm_err()?;
    b.position_at_end(finish);
    let result = b.build_phi(word, "result").or_llvm_err()?;
    result.add_incoming(&[
        (&word.const_int(INVALID, false), absent),
        (&word.const_int(EXHAUSTED, false), exhausted),
        (&word.const_zero(), release),
        (&status, read),
        (&issued, publish),
        (&issued, record),
    ]);
    b.build_store(lock, small.const_zero())
        .or_llvm_err()?
        .set_atomic_ordering(AtomicOrdering::Release)
        .map_err(|_| LlvmLoweringError::internal("script registry release ordering"))?;
    b.build_return(Some(&result.as_basic_value()))
        .or_llvm_err()?;
    Ok(f)
}
