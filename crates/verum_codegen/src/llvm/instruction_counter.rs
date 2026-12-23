//! Optional accounting at the VBC dispatch boundary of a native image.
//! Instruction and borrow counts are independent. LLVM may combine unobserved
//! increments, but a callee sees the same thread-local words as its caller.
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
    instruction::{CbgrSubOpcode, SysSubOpcode as Sys},
    intrinsics::{
        lookup_intrinsic,
        registry::{CodegenStrategy, InlineSequenceId},
    },
};

#[derive(Clone, Copy)]
pub(super) struct Counter<'ctx>(GlobalValue<'ctx>);

#[derive(Clone, Copy, Default)]
pub(super) struct ExecutionCounters<'ctx> {
    pub(super) instructions: Option<Counter<'ctx>>,
    references: Option<[Counter<'ctx>; 3]>,
}

#[derive(Default)]
struct Observations {
    instructions: bool,
    references: bool,
}

enum Query {
    Instructions,
    References,
}

impl Observations {
    fn include(&mut self, query: Query) {
        match query {
            Query::Instructions => self.instructions = true,
            Query::References => self.references = true,
        }
    }
}

fn query(instruction: &Instruction) -> Option<Query> {
    match instruction {
        Instruction::SysExtended { sub_op, .. }
            if matches!(
                Sys::from_byte(*sub_op),
                Some(Sys::DebugInstructionCount | Sys::DebugResetInstructionCount)
            ) =>
        {
            Some(Query::Instructions)
        }
        Instruction::CbgrExtended { sub_op, .. } if *sub_op == CbgrSubOpcode::GetStats as u8 => {
            Some(Query::References)
        }
        _ => None,
    }
}

// The driver decodes wire bodies before selecting roots. Restrict the second
// (intra-function) graph walk to bodies actually mentioning an observation.
fn needed(source: &VbcModule, selected: impl Fn(u32) -> bool) -> Result<Observations> {
    let mut needed = Observations::default();
    for function in source.functions.iter().filter(|f| selected(f.id.0)) {
        if needed.instructions && needed.references {
            break;
        }
        if function.requires_intrinsic_implementation() {
            // First-class declarations acquire a generated wrapper during lowering.
            if let Some(entry) = function
                .intrinsic_name
                .and_then(|name| source.strings.get(name))
                .and_then(lookup_intrinsic)
                && entry.intrinsic.opcode_signature().is_some()
            {
                match entry.intrinsic.strategy {
                    CodegenStrategy::SystemRegisters(
                        Sys::DebugInstructionCount | Sys::DebugResetInstructionCount,
                    ) => needed.include(Query::Instructions),
                    CodegenStrategy::InlineSequence(InlineSequenceId::CbgrGetStats) => {
                        needed.include(Query::References)
                    }
                    _ => {}
                }
            }
            continue;
        }
        let Some(body) = &function.instructions else {
            continue;
        };
        let mut observers = body
            .iter()
            .enumerate()
            .filter_map(|(pc, op)| Some((pc, query(op)?)))
            .peekable();
        if observers.peek().is_some() {
            let flow = InstructionFlow::build(source, body)?;
            for (pc, query) in observers {
                if flow.reachable[pc] {
                    needed.include(query);
                }
            }
        }
    }
    Ok(needed)
}

impl<'ctx> ExecutionCounters<'ctx> {
    pub(super) fn install(
        context: &'ctx Context,
        module: &Module<'ctx>,
        source: &VbcModule,
        selected: impl Fn(u32) -> bool,
    ) -> Result<Self> {
        let observations = needed(source, selected)?;
        if observations.instructions
            && source.header.version_minor < verum_vbc::format::INSTRUCTION_COUNTER_VERSION
        {
            return Err(LlvmLoweringError::unsupported(
                "VBC version predates instruction counters",
            ));
        }
        if observations.references
            && source.header.version_minor < verum_vbc::format::CBGR_STATS_VERSION
        {
            return Err(LlvmLoweringError::unsupported(
                "CBGR_GET_STATS requires VBC 2.154",
            ));
        }
        let cell = |name| Counter::new(context, module, name);
        Ok(Self {
            instructions: observations
                .instructions
                .then(|| cell("__verum_vbc_instruction_count")),
            references: observations.references.then(|| {
                [
                    cell("__verum_vbc_tier0_refs"),
                    cell("__verum_vbc_tier1_refs"),
                    cell("__verum_vbc_tier2_refs"),
                ]
            }),
        })
    }

    pub(super) fn is_empty(self) -> bool {
        self.instructions.is_none() && self.references.is_none()
    }

    pub(super) fn tick(self, ctx: &FunctionContext<'_, 'ctx>, op: &Instruction) -> Result<()> {
        if let Some(counter) = self.instructions {
            counter.tick(ctx)?;
        }
        if let Some([managed, checked, manual]) = self.references {
            // Count executed borrow instructions, not the representation of
            // the lowered pointer, dereferences, or eliminated safety checks.
            let counter = match op {
                Instruction::Ref { .. }
                | Instruction::RefMut { .. }
                | Instruction::RefLocal { .. }
                | Instruction::RefObj { .. } => managed,
                Instruction::RefChecked { .. } => checked,
                Instruction::RefUnsafe { .. } => manual,
                _ => return Ok(()),
            };
            counter.tick(ctx)?;
        }
        Ok(())
    }

    pub(super) fn read_references(
        self,
        ctx: &FunctionContext<'_, 'ctx>,
    ) -> Result<[IntValue<'ctx>; 3]> {
        let [managed, checked, manual] = self
            .references
            .ok_or_else(|| LlvmLoweringError::internal("missing native CBGR borrowing counters"))?;
        Ok([managed.read(ctx)?, checked.read(ctx)?, manual.read(ctx)?])
    }
}

impl<'ctx> Counter<'ctx> {
    fn new(context: &'ctx Context, module: &Module<'ctx>, name: &str) -> Self {
        // Keep the LLVM identity, never rediscover a counter from a user symbol.
        let word = context.i64_type();
        let cell = module.add_global(word, None, name);
        cell.set_initializer(&word.const_zero());
        cell.set_linkage(Linkage::Internal);
        cell.set_thread_local(true);
        if super::target_triple::target_is_linux(module) {
            cell.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
        }
        Self(cell)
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
