//! A raw function reference is neither a closure object nor an arbitrary word.
//! Select an exact declaration before lowering the call through its native ABI.
use super::InstructionFlow;
use std::borrow::Cow;
use crate::llvm::{LlvmLoweringError, Result, context::FunctionContext};
use verum_common::{Map, Set};
use verum_vbc::{
    ConstId, FunctionId, Instruction as I, Reg,
    instruction::RegRange,
    module::{CallingConvention, Constant},
};

impl InstructionFlow {
    pub(in crate::llvm) fn resolve_bare_calls(
        &self,
        ctx: &FunctionContext<'_, '_>,
        body: &mut Cow<'_, [I]>,
    ) -> Result<Map<usize, FunctionId>> {
        let mut targets = Map::new();
        if !body.iter().any(|op| matches!(op, I::CallR { .. })) {
            return Ok(targets);
        }
        let module = ctx
            .vbc_module()
            .ok_or_else(|| LlvmLoweringError::unsupported("CallR requires a declaration table"))?;
        // A slot exposed before its assignment may have an outstanding writer.
        let exposed: Set<_> = body
            .iter()
            .filter_map(super::callable::borrowed_slot)
            .collect();
        type Facts = Map<Reg, FunctionId>;
        self.propagate(
            body,
            Facts::new(),
            &Facts::new(),
            |block, facts| {
                for pc in block {
                    match &body[pc] {
                        I::LoadK { dst, const_id } => {
                            facts.remove(dst);
                            if let Some(Constant::Function(id)) =
                                module.get_constant(ConstId(*const_id))
                                && !exposed.contains(dst)
                            {
                                facts.insert(*dst, *id);
                            }
                        }
                        I::Mov { dst, src } => {
                            let target = facts.get(src).copied();
                            facts.remove(dst);
                            if let Some(id) = target
                                && !exposed.contains(dst)
                            {
                                facts.insert(*dst, id);
                            }
                        }
                        I::LoadI { dst, .. }
                        | I::LoadSmallI { dst, .. }
                        | I::LoadF { dst, .. }
                        | I::LoadTrue { dst }
                        | I::LoadFalse { dst }
                        | I::LoadUnit { dst }
                        | I::LoadNil { dst } => {
                            facts.remove(dst);
                        }
                        I::Jmp { .. }
                        | I::JmpIf { .. }
                        | I::JmpNot { .. }
                        | I::JmpCmp { .. }
                        | I::Switch { .. }
                        | I::Nop
                        | I::TryBegin { .. }
                        | I::TryEnd => {}
                        I::CallR { func, .. } => {
                            // A backedge can revoke a fact observed on the first visit.
                            targets.remove(&pc);
                            if let Some(id) = facts.get(func) {
                                targets.insert(pc, *id);
                            }
                            facts.clear();
                        }
                        // Calls, aliasing writes, deferred work and unmodelled
                        // operations end the proof. Recovery starts empty too.
                        _ => facts.clear(),
                    }
                }
            },
            |previous, offered| {
                let before = previous.len();
                previous.retain(|reg, id| offered.get(reg) == Some(id));
                previous.len() != before
            },
        )?;

        for pc in 0..body.len() {
            let I::CallR { dst, func, argc } = body[pc] else {
                continue;
            };
            if !self.reachable[pc] {
                continue;
            }
            let refuse = |reason: &str| {
                LlvmLoweringError::unsupported(format!(
                    "{} at VBC instruction {pc} (CallR, r{}): {reason}",
                    ctx.function_name(),
                    func.0
                ))
            };
            let caller = ctx
                .vbc_body()
                .ok_or_else(|| refuse("missing caller declaration"))?;
            if dst.0 >= caller.register_count
                || func.0.saturating_add(u16::from(argc)) >= caller.register_count
            {
                return Err(refuse("argument or result outside the caller frame"));
            }
            let id = targets
                .get(&pc)
                .copied()
                .ok_or_else(|| refuse("no unique bare function producer"))?;
            let target = module
                .get_function(id)
                .filter(|f| f.id == id)
                .ok_or_else(|| refuse("missing function declaration"))?;
            if target.closure_capture_count.is_some()
                || target.requires_intrinsic_implementation()
                || target.is_generic
                || !target.type_params.is_empty()
                || target.invocation_type_params != 0
                || target
                    .instructions
                    .as_ref()
                    .is_none_or(|ops| ops.is_empty())
            {
                return Err(refuse("target requires a bare monomorphic body"));
            }
            if matches!(
                target.calling_convention,
                CallingConvention::Interrupt | CallingConvention::Naked
            ) {
                return Err(refuse("target has no ordinary calling convention"));
            }
            if target.arity() != usize::from(argc) || target.register_count < u16::from(argc) {
                return Err(refuse("argument count or frame differs from the target"));
            }
            // Constants hold absolute IDs. A direct call may use a relocated
            // ID, but must select exactly the same declaration.
            let func_id = id.0.checked_sub(ctx.func_id_base()).unwrap_or(id.0);
            if !ctx
                .resolve_call_declaration(func_id)
                .is_ok_and(|f| std::ptr::eq(f, target))
            {
                return Err(refuse("direct call would select a different declaration"));
            }
            let native = ctx
                .resolve_declared_function(target)
                .map_err(|err| refuse(&err.to_string()))?;
            if native.count_params() != u32::from(argc) {
                return Err(refuse("argument count differs from the native declaration"));
            }
            if super::super::generator_forward(
                module.get_string(target.name).unwrap_or_default(),
                target.instructions.as_ref().map_or(0, |ops| ops.len()),
                native.count_params(),
            ) {
                return Err(refuse("generator forward has no independent bare body"));
            }
            let start = if argc == 0 { Reg(0) } else { Reg(func.0 + 1) };
            // A dead CallR or a rejected first target must leave the input
            // borrowed. Later rewrites reuse this same private instruction list.
            body.to_mut()[pc] = I::Call {
                dst,
                func_id,
                args: RegRange::new(start, argc),
            };
        }
        Ok(targets)
    }
}
