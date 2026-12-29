//! Fresh fixed arrays represented by a List of scalar words. A declared
//! array extent is only a cross-check; allocation and pushes own this proof.
use super::{ArrayResultFact, ArrayStorage, ContainerInputs};
use crate::llvm::{Result, vbc_lowering::instruction_flow::InstructionFlow};
use verum_common::{Map, Maybe};
use verum_vbc::{
    instruction::{BinaryIntOp, BitwiseOp, CompareOp, Instruction as I, Reg},
    module::{CallingConvention, ConstId, Constant, FunctionDescriptor, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::llvm) struct ScalarList {
    pub target: FunctionId,
    pub length: u64,
    pub maximum: u64,
}

/// The site distinguishes live allocation identities at a control-flow join.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::llvm) enum Value {
    Constant(i64),
    Below(Reg, u64),
    Word(u64),
    Tuple(u8),
    List(usize, ScalarList),
    Table(usize, u8, u64),
}

pub(in crate::llvm) type Facts = Map<Reg, Value>;
pub(in crate::llvm) const NAT: u64 = i64::MAX as u64;
pub(in crate::llvm) const WORD: u64 = u64::MAX;

impl Value {
    pub(in crate::llvm) fn upper(self) -> Maybe<u64> {
        match self {
            Value::Word(max) => Some(max),
            Value::Constant(n) => Some(u64::try_from(n).unwrap_or(WORD)),
            _ => None,
        }
    }
}

pub(in crate::llvm) fn upper(facts: &Facts, r: Reg) -> Maybe<u64> {
    facts.get(&r)?.upper()
}

/// A copied condition still refers to its original index. Overwriting the
/// index invalidates every copy. The bound was captured at comparison time.
pub(in crate::llvm) fn assign(facts: &mut Facts, dst: Reg, value: Maybe<Value>) {
    facts.retain(|_, fact| !matches!(*fact, Value::Below(index, _) if index == dst));
    if let Some(value) = value
        && !matches!(value, Value::Below(index, _) if index == dst)
    {
        facts.insert(dst, value);
    } else {
        facts.remove(&dst);
    }
}

/// A word bound below WORD proves a nonnegative value. Overflow forgets
/// the bound. Only integer constants and actual integer operations count.
pub(in crate::llvm) fn scalar(module: &VbcModule, facts: &mut Facts, op: &I) -> Maybe<()> {
    let (dst, new) = match *op {
        I::LoadI { dst, value } => (dst, Some(Value::Constant(value))),
        I::LoadSmallI { dst, value } => (dst, Some(Value::Constant(value.into()))),
        I::LoadK { dst, const_id } => {
            let Constant::Int(n) = module.get_constant(ConstId(const_id))? else {
                return None;
            };
            (dst, Some(Value::Constant(*n)))
        }
        I::Bitwise { dst, a, b, op } => {
            let (a, b) = (upper(facts, a)?, upper(facts, b)?);
            (
                dst,
                Some(Value::Word(if op == BitwiseOp::And {
                    a.min(b)
                } else {
                    WORD
                })),
            )
        }
        I::BinaryI { dst, a, b, op } => {
            let (a, b) = (upper(facts, a)?, upper(facts, b)?);
            let bound = match op {
                BinaryIntOp::Add => a.checked_add(b),
                BinaryIntOp::Mul => a.checked_mul(b),
                _ => None,
            };
            (
                dst,
                Some(Value::Word(bound.filter(|n| *n <= NAT).unwrap_or(WORD))),
            )
        }
        I::CmpI {
            dst,
            a,
            b,
            op: CompareOp::Lt,
        } => {
            let bound = upper(facts, b)?;
            (
                dst,
                (upper(facts, a)? <= NAT && (1..=NAT).contains(&bound))
                    .then_some(Value::Below(a, bound)),
            )
        }
        I::Mov { dst, src } if dst == src => return Some(()),
        I::Mov { dst, src } => (dst, facts.get(&src).copied()),
        I::LoadUnit { dst } => (dst, None),
        I::DropTyped {
            src,
            type_ref: TypeRef::Concrete(TypeId::INT),
        } => {
            upper(facts, src)?;
            (src, None)
        }
        _ => return None,
    };
    assign(facts, dst, new);
    Some(())
}

pub(super) fn selected(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
) -> Maybe<ScalarList> {
    let norm_return = super::normalize_byte_array(Some(module), &f.return_type);
    let TypeRef::Array { element, length } = norm_return.as_ref() else {
        return None;
    };
    let maximum = match **element {
        TypeRef::Concrete(TypeId::U8) => u8::MAX as u64,
        TypeRef::Concrete(TypeId::U16) => u16::MAX as u64,
        TypeRef::Concrete(TypeId::U32) => u32::MAX as u64,
        _ => return None,
    };
    if *length == 0
        || *length > 1024
        || body.len() > 1024
        || f.register_count > 128
        || !f.contexts.is_empty()
        || f.closure_capture_count.is_some()
        || f.is_generic
        || !f.type_params.is_empty()
        || f.invocation_type_params != 0
        || f.is_generator
        || f.is_gpu_only
        || f.suspend_point_count != 0
        || f.intrinsic_name.is_some()
        || !f.has_definition()
        || f.calling_convention != CallingConvention::C
        || f.semantic_return.as_ref().is_some_and(|t| {
            super::normalize_byte_array(Some(module), t).as_ref() != norm_return.as_ref()
        })
        || !module
            .get_function(f.id)
            .is_some_and(|d| std::ptr::eq(d, f))
    {
        return None;
    }

    let [prefix @ .., I::Ret { value }] = body else {
        return None;
    };
    let result = ScalarList {
        target: f.id,
        length: *length,
        maximum,
    };
    let mut facts = Facts::new();
    let mut created = false;
    let mut pushes = 0;
    for (pc, op) in prefix.iter().enumerate() {
        match op {
            // A copied tuple of signed machine words can feed integer
            // extraction, but neither the field nor its type proves a List.
            I::GetF { dst, .. } if !created => {
                assign(&mut facts, *dst, None);
            }
            I::CloneTyped {
                dst,
                type_ref: TypeRef::Tuple(fields),
                ..
            } if !created
                && fields
                    .iter()
                    .all(|ty| *ty == TypeRef::Concrete(TypeId::INT)) =>
            {
                assign(
                    &mut facts,
                    *dst,
                    Some(Value::Tuple(fields.len().try_into().ok()?)),
                );
            }
            I::Unpack {
                dst_start,
                tuple,
                count,
            } if !created && facts.get(tuple) == Some(&Value::Tuple(*count)) => {
                for i in 0..*count {
                    assign(
                        &mut facts,
                        Reg(dst_start.0.checked_add(u16::from(i))?),
                        Some(Value::Word(WORD)),
                    );
                }
            }
            I::NewList { dst, .. } if !created => {
                created = true;
                assign(&mut facts, *dst, Some(Value::List(pc, result)));
            }
            I::ListPush { list, val }
                if matches!(facts.get(list), Some(Value::List(..)))
                    && upper(&facts, *val)? <= maximum =>
            {
                pushes += 1;
            }
            _ => scalar(module, &mut facts, op)?,
        }
    }
    (pushes == *length && matches!(facts.get(value), Some(Value::List(..)))).then_some(result)
}

impl ArrayStorage {
    pub(in crate::llvm) fn classify_scalar_lists(
        &mut self,
        module: &VbcModule,
        flow: &InstructionFlow,
        body: &[I],
        inputs: &mut ContainerInputs,
        selected: impl Fn(u32, u8) -> Maybe<ScalarList>,
    ) -> Result<()> {
        if self.has_generic_access
            && !self.straight_line
            && self.first_packed.is_some()
            && let Some(proven) = flow.scalar_list_reads(module, body, selected)?
        {
            for (pc, (list, site, source)) in proven {
                self.scalar_calls.insert(site, source);
                inputs.insert(pc, (list, Some(ArrayResultFact::List)));
            }
            self.list_borrows = flow.scalar_list_borrows(body, &self.scalar_calls)?;
            self.has_generic_access = false;
        }
        Ok(())
    }

    /// Prior direct arguments are eligible for scratch reuse only when
    /// the selected IR contains the claimed register words, in order.
    pub(in crate::llvm) fn register_arguments(
        call: &crate::llvm::native_call::NativeCallReceipt<'_>,
        args: &verum_vbc::instruction::RegRange,
    ) -> bool {
        use verum_llvm::values::{AsValueRef, BasicValue};
        if call.call.count_arguments() != u32::from(args.count) {
            return false;
        }
        let value = call.call.try_as_basic_value();
        let Some(inst) = value.instruction().or_else(|| value.basic()?.as_instruction_value()) else {
            return false;
        };
        args.iter().zip(call.arguments.iter()).enumerate().all(|(i, (reg, arg))| {
            arg.carrier_register() == Some(reg)
                && inst.get_operand(i as u32).and_then(|operand| operand.value())
                    .is_some_and(|word| word.as_value_ref() == arg.value.as_value_ref())
        })
    }

    pub(in crate::llvm) fn needs_list_call_target(&self, pc: usize) -> bool {
        self.selected_read_calls.contains(&pc) || self.selected_word_calls.contains(&pc)
    }

    /// The analysis picked a source descriptor. Confirm the emitted call,
    /// even when later dispatch or a result adapter changed the selection.
    pub(in crate::llvm) fn verify_list_call<'ctx>(
        &mut self,
        pc: usize,
        op: &I,
        returns: &super::ArrayReturns<'ctx>,
        receipt: Maybe<&crate::llvm::native_call::NativeCallReceipt<'ctx>>,
        selected: Maybe<verum_llvm::values::FunctionValue<'ctx>>,
    ) -> Result<()> {
        use verum_llvm::values::AsValueRef;
        let scalar = self.scalar_calls.get(&pc);
        let read = self.selected_read_calls.contains(&pc);
        let needs_words = self.needs_list_call_target(pc);
        let repeated = self.repeated_reads.get(&pc);
        if scalar.is_none() && !needs_words {
            return Ok(());
        }
        if let I::Call { dst, args, .. } = op
            && let Some(call) = receipt
            && call.instruction == pc
            && call.destination == dst.0
            && call.arguments.len() == usize::from(args.count)
            && let Some(target) = call.call.get_called_fn_value()
            && scalar.is_none_or(|required| returns.scalar_lists.get(&target) == Some(required))
            && (!needs_words || (selected == Some(target) && Self::register_arguments(call, args)))
            && (!self.selected_identities.contains(&pc) || returns.identities.contains_key(&target))
            && (!self.selected_private_lists.contains(&pc) || returns.private_lists.contains_key(&target))
            && repeated.is_none_or(|(expected,proof)| *expected==*dst
                && self.received_repeats.contains(&pc)
                && returns.repeated.get(&target).is_some_and(|(actual,_)|actual==proof))
            && (!read || repeated.is_some() || returns.arrays.get(&target) == Some(&ArrayResultFact::List))
            && ((!read && scalar.is_none() && !self.selected_identities.contains(&pc))
                || (call.result_view == crate::llvm::native_call::ResultView::Word
                    && call.result.is_some_and(|value| value.as_value_ref() == call.call.as_value_ref())))
        {
            use crate::llvm::native_call::private_reads::{ReadCall, Source};
            let required = if let Some((_, proof)) = repeated {
                Some((Source::Repeat, proof.target))
            } else if self.selected_private_lists.contains(&pc) {
                returns.private_lists.get(&target).map(|id| (Source::List, *id))
            } else if self.selected_identities.contains(&pc) {
                returns.identities.get(&target).map(|id| (Source::Identity, *id))
            } else { None };
            if let Some((source, declaration)) = required {
                self.read_calls.insert(pc, ReadCall {source, declaration, dst: *dst, args: *args});
            }
            self.repeated_reads.remove(&pc);
            self.received_repeats.remove(&pc);
            self.selected_read_calls.remove(&pc);
            self.selected_identities.remove(&pc);
            self.selected_private_lists.remove(&pc);
            self.selected_word_calls.remove(&pc);
            return Ok(());
        }
        Err(super::LlvmLoweringError::UnprovenArrayStorage(
            format!("List read lost its selected native call at ordinal {pc}").into(),
        ))
    }

    /// A required word may come from a later-emitted backedge. Never accept
    /// a partially emitted body, even if no receipt ever arrived to validate.
    pub(in crate::llvm) fn check_selected_list_calls(&self) -> Result<()> {
        if let Some(pc) = self.selected_read_calls.iter().chain(self.selected_word_calls.iter())
            .chain(self.selected_indices.keys()).chain(self.selected_identities.iter())
            .chain(self.selected_private_lists.iter()).chain(self.repeated_reads.keys())
            .chain(self.received_repeats.iter()).min() {
            return Err(super::LlvmLoweringError::UnprovenArrayStorage(
                format!("missing native call for List read at ordinal {pc}").into(),
            ));
        }
        Ok(())
    }
}

/// Pick one physical read per formal before emitting LLVM. These proposals
/// grant no authority. Emission repeats the producer analysis on the actual
/// body and the sealed edges must agree, including *all* other callers.
/// Reject conflicting carriers instead of probing either header at runtime.
pub(super) fn plan_list_reads<'ctx>(
    module: &VbcModule,
    selected: &impl Fn(u32) -> Maybe<verum_llvm::values::FunctionValue<'ctx>>,
    callers: &[usize],
    returns: &mut super::ArrayReturns<'ctx>,
) {
    use crate::llvm::context::FunctionContext;
    if returns.scalar_lists.is_empty() {
        return;
    }
    for &index in callers {
        let caller = &module.functions[index];
        let Some(body) = caller.instructions.as_deref() else {
            continue;
        };
        let resolve = |id, count: u8| {
            let f = FunctionContext::resolve_call_in(module, caller.func_id_base, id).ok()?;
            (f.params.len() == usize::from(count)).then_some((selected(f.id.0)?, f.id))
        };
        let mut calls = Map::new();
        for (pc, op) in body.iter().enumerate() {
            if let I::Call { func_id, args, .. } = op
                && let Some((target, id)) = resolve(*func_id, args.count)
                && let Some(source) = returns.scalar_lists.get(&target)
                && source.target == id
            {
                calls.insert(pc, *source);
            }
        }
        if calls.is_empty() {
            continue;
        }
        let Ok(flow) = InstructionFlow::build(module, body) else {
            continue;
        };
        let Ok(borrows) = flow.scalar_list_borrows(body, &calls) else {
            continue;
        };
        if borrows.is_empty() {
            continue;
        }
        let mut proposal = ArrayStorage::default();
        for (pc, op) in body.iter().enumerate() {
            if flow.starts.binary_search(&pc).is_ok() {
                proposal.byte_views.clear();
            }
            proposal.advance_views(op);
            match op {
                I::Ref { dst, .. } => {
                    if let Some(&(_, view)) = borrows.get(&pc) {
                        proposal.byte_views.insert(*dst, view);
                    }
                }
                I::Call { func_id, args, .. } if !proposal.byte_views.is_empty() => {
                    if let Some((target, _)) = resolve(*func_id, args.count) {
                        for (i, arg) in args.iter().enumerate() {
                            if proposal.byte_views.contains_key(&arg) {
                                returns
                                    .list_reads
                                    .entry(target)
                                    .or_default()
                                    .insert(Reg(i as u16));
                            }
                        }
                    }
                }
                _ => {}
            }
            proposal.finish_views(op);
        }
    }
}
