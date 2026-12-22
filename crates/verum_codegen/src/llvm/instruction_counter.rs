//! Optional execution accounting for the VBC instructions selected for a native image.
//! Count at the VBC dispatch boundary, including branches and the query itself.
//! LLVM may combine unobserved increments, but an intervening callee sees the
//! same thread-local word and can both observe and reset it.
use super::{
    context::FunctionContext,
    error::{BuildExt, LlvmLoweringError, Result},
    vbc_lowering::instruction_flow::InstructionFlow,
};
use verum_llvm::{
    context::Context,
    module::{Linkage, Module},
    values::{GlobalValue, IntValue},
};
use verum_vbc::{
    Instruction, VbcModule,
    instruction::SysSubOpcode as Sys,
    intrinsics::{lookup_intrinsic, registry::CodegenStrategy},
};

#[derive(Clone, Copy)]
pub(super) struct Counter<'ctx>(GlobalValue<'ctx>);

fn observes(instruction: &Instruction) -> bool {
    matches!(instruction, Instruction::SysExtended { sub_op, .. }
        if matches!(Sys::from_byte(*sub_op), Some(Sys::DebugInstructionCount | Sys::DebugResetInstructionCount)))
}

// The driver decodes wire bodies before selecting roots. Restrict the second
// (intra-function) graph walk to bodies actually mentioning either operation.
fn needed(source: &VbcModule, selected: impl Fn(u32) -> bool) -> Result<bool> {
    for function in source.functions.iter().filter(|f| selected(f.id.0)) {
        if function.requires_intrinsic_implementation() {
            // First-class declarations acquire a generated wrapper during lowering.
            if let Some(entry) = function
                .intrinsic_name
                .and_then(|name| source.strings.get(name))
                .and_then(lookup_intrinsic)
                && entry.intrinsic.opcode_signature().is_some()
                && matches!(
                    entry.intrinsic.strategy,
                    CodegenStrategy::SystemRegisters(
                        Sys::DebugInstructionCount | Sys::DebugResetInstructionCount
                    )
                )
            {
                return Ok(true);
            }
            continue;
        }
        let Some(body) = &function.instructions else {
            continue;
        };
        let mut observers = body
            .iter()
            .enumerate()
            .filter(|(_, op)| observes(op))
            .peekable();
        if observers.peek().is_some() {
            let flow = InstructionFlow::build(source, body)?;
            if observers.any(|(pc, _)| flow.reachable[pc]) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

impl<'ctx> Counter<'ctx> {
    pub(super) fn install(
        context: &'ctx Context,
        module: &Module<'ctx>,
        source: &VbcModule,
        selected: impl Fn(u32) -> bool,
    ) -> Result<Option<Self>> {
        if !needed(source, selected)? {
            return Ok(None);
        }
        if source.header.version_minor < verum_vbc::format::INSTRUCTION_COUNTER_VERSION {
            return Err(LlvmLoweringError::unsupported(
                "VBC version predates instruction counters",
            ));
        }
        // Keep the LLVM identity, never rediscover a counter from a user symbol.
        let word = context.i64_type();
        let cell = module.add_global(word, None, "__verum_vbc_instruction_count");
        cell.set_initializer(&word.const_zero());
        cell.set_linkage(Linkage::Internal);
        cell.set_thread_local(true);
        if super::target_triple::target_is_linux(module) {
            cell.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
        }
        Ok(Some(Self(cell)))
    }

    pub(super) fn read(self, ctx: &FunctionContext<'_, 'ctx>) -> Result<IntValue<'ctx>> {
        Ok(ctx
            .builder()
            .build_load(
                ctx.types().i64_type(),
                self.0.as_pointer_value(),
                "vbc_count",
            )
            .or_llvm_err()?
            .into_int_value())
    }

    pub(super) fn reset(self, ctx: &FunctionContext<'_, 'ctx>) -> Result<()> {
        ctx.builder()
            .build_store(
                self.0.as_pointer_value(),
                ctx.types().i64_type().const_zero(),
            )
            .or_llvm_err()?;
        Ok(())
    }

    pub(super) fn tick(self, ctx: &FunctionContext<'_, 'ctx>) -> Result<()> {
        let one = ctx.types().i64_type().const_int(1, false);
        // Plain add implements a wrapping unsigned count. No signed or unsigned
        // no-overflow promises may be attached to a long-running counter.
        let next = ctx
            .builder()
            .build_int_add(self.read(ctx)?, one, "vbc_next")
            .or_llvm_err()?;
        ctx.builder()
            .build_store(self.0.as_pointer_value(), next)
            .or_llvm_err()?;
        Ok(())
    }
}
