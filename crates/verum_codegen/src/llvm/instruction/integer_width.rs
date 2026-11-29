//! Each reaching integer definition is either a word or i128. At a mixed
//! join, dispatch the instruction with the actual width of each operand.
use super::{
    BuildExt, FunctionContext, FunctionId, Instruction, OptionExt, Result, lower_instruction_impl,
};
use verum_common::List;

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    instruction: &Instruction,
    reaching_callables: &[FunctionId],
) -> Result<()> {
    let conditional = ctx.conditional_integer_inputs;
    let static_words = ctx.integer_word_inputs;
    let entry = ctx
        .builder()
        .get_insert_block()
        .or_internal("mixed integer operation has no block")?;
    let llvm = ctx.llvm_context();
    let function = ctx.function();
    let done = llvm.append_basic_block(function, "integer_width_done");
    let mut choices = List::from_iter([(entry, static_words)]);

    // Load predicates before any operation can overwrite an aliased destination.
    let mut predicates = List::new();
    for (index, reg) in conditional.into_iter().enumerate() {
        if let Some(reg) = reg
            && !conditional[..index].contains(&Some(reg))
        {
            predicates.push((index, reg, ctx.read_integer_width(reg)?));
        }
    }
    // Numeric instructions have at most two inputs and therefore four native cases.
    for (index, reg, wide) in predicates {
        let mut next = List::new();
        for (block, words) in choices {
            ctx.position_at_end(block);
            let word_case = llvm.append_basic_block(function, "integer_word_input");
            let wide_case = llvm.append_basic_block(function, "integer_wide_input");
            ctx.builder()
                .build_conditional_branch(wide, wide_case, word_case)
                .or_llvm_err()?;
            next.push((wide_case, words));
            let mut narrow = words;
            narrow[index] = Some(reg);
            next.push((word_case, narrow));
        }
        choices = next;
    }
    for (block, words) in choices {
        ctx.position_at_end(block);
        ctx.integer_word_inputs = words;
        lower_instruction_impl(ctx, instruction, reaching_callables)?;
        ctx.builder()
            .build_unconditional_branch(done)
            .or_llvm_err()?;
    }
    ctx.integer_word_inputs = static_words;
    ctx.position_at_end(done);
    Ok(())
}
