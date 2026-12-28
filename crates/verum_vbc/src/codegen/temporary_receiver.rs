//! A temporary loan survives the observer and is retired on either exit.
//! Only the linker can see both actual bodies. Site records are private to
//! this compilation and never recovered from an imported instruction pattern.
use super::VbcCodegen;
use crate::{
    Instruction,
    drop_plan::{self, DropPlan},
    instruction::Reg,
    iteration_step::scalar,
    module::{FunctionDescriptor, FunctionId, VbcFunction, VbcModule},
    types::{TypeId, TypeRef},
    value_use::ValueUsePlan,
};
use verum_ast::{Expr, ExprKind, method_dispatch::ReceiverKind};
use verum_common::{List, Maybe};

const MAX_STEPS: usize = 96;
const MAX_FIELDS: usize = 32;

#[derive(Clone, Debug)]
pub(super) struct ReceiverSite {
    start: usize,
    owner: Reg,
    declaration: TypeRef,
    producer: FunctionId,
    observer: FunctionId,
}

pub(super) struct ReceiverSites {
    seal: [u8; 32],
    sites: List<ReceiverSite>,
}

impl VbcCodegen {
    pub(super) fn record_temporary_receiver(
        &mut self,
        expr: &Expr,
        start: usize,
        owner: Reg,
        ty: Maybe<&TypeRef>,
        observer: u32,
    ) {
        let Some(TypeRef::Concrete(id)) = ty else {
            return;
        };
        let observer = FunctionId(observer);
        if id.is_builtin()
            || id.is_semantic_type()
            || !matches!(&Self::normalized_place(expr).kind, ExprKind::Call { args, .. } if args.is_empty())
            || self.ctx.is_raw_pointer(owner)
            || self.ctx.registers.is_local_register(owner)
            || self.ctx.registers.is_referent_pinned(owner)
            || self
                .ctx
                .lookup_function_by_id(observer)
                .and_then(|m| self.declared_receiver_kind(m))
                != Some(ReceiverKind::SelfRef)
            || !self.can_extract_record_field(&TypeRef::Concrete(*id))
        {
            return;
        }
        let Some(
            [
                Instruction::Call { dst, func_id, args },
                Instruction::Mov { src, .. },
            ],
        ) = self.ctx.instructions.get(start..)
        else {
            return;
        };
        if *dst != owner
            || *src != owner
            || args.count != 0
            || self
                .ctx
                .has_label_in_instruction_range(start + 1, start + 2)
        {
            return;
        }
        self.ctx
            .registers
            .value_uses
            .receiver_sites
            .push(ReceiverSite {
                start,
                owner,
                declaration: TypeRef::Concrete(*id),
                producer: FunctionId(*func_id),
                observer,
            });
    }
}

impl ReceiverSites {
    pub(super) fn seal(code: &[Instruction], sites: List<ReceiverSite>) -> Maybe<Self> {
        (!sites.is_empty()).then(|| Self {
            seal: ValueUsePlan::body_hash(code),
            sites,
        })
    }

    pub(super) fn apply(
        &self,
        module: &mut VbcModule,
        function: &VbcFunction,
        index: usize,
        lookup: impl Fn(FunctionId) -> Maybe<FunctionId>,
    ) -> Maybe<Expansion> {
        if self.seal != ValueUsePlan::body_hash(&function.instructions) {
            return None;
        }
        let code = module.functions[index].instructions.as_deref()?;
        let mut selected = List::new();
        for site in &self.sites {
            let Some(producer) = lookup(site.producer) else {
                continue;
            };
            let Some(observer) = lookup(site.observer) else {
                continue;
            };
            if let Some(()) = site.check(module, code, producer, observer) {
                selected.push((site.start + 2, site.owner, site.declaration.clone()));
            }
        }
        if selected.is_empty() {
            return None;
        }
        let expansion = Expansion(selected);
        expansion.expand(&mut module.functions[index])?;
        Some(expansion)
    }
}

/// A validated chain of distinct use sites. New positions follow all
/// preceding expansions, and a call receipt points at the call itself.
pub(super) struct Expansion(List<(usize, Reg, TypeRef)>);
impl Expansion {
    fn offset(&self, slot: usize) -> usize {
        slot + 6 * self.0.partition_point(|(pc, ..)| *pc < slot)
    }

    pub(super) fn uses(
        &self,
        plan: &mut ValueUsePlan,
        descriptor: &FunctionDescriptor,
    ) -> Maybe<()> {
        for receipt in &mut plan.uses {
            let old = receipt.instruction as usize;
            let call = self.0.binary_search_by_key(&old, |site| site.0).is_ok();
            receipt.instruction = self
                .offset(old)
                .checked_add(usize::from(call))?
                .try_into()
                .ok()?;
        }
        plan.signature_hash = ValueUsePlan::signature_hash(descriptor, &plan.uses)?;
        Some(())
    }

    fn expand(&self, caller: &mut FunctionDescriptor) -> Maybe<()> {
        let body = caller.instructions.as_ref()?;
        let size = self.offset(body.len());
        if size > i32::MAX as usize || self.0.windows(2).any(|p| p[0].0 + 2 >= p[1].0) {
            return None;
        }
        let mut code = List::with_capacity(size);
        let mut sites = self.0.iter().peekable();
        for (index, mut op) in body.iter().cloned().enumerate() {
            let mut legal = true;
            crate::bytecode::map_control_offsets(&mut op, |old| {
                let Some(target) = index
                    .checked_add_signed(old as isize)
                    .filter(|t| *t <= body.len())
                else {
                    legal = false;
                    return old;
                };
                // No edge may bypass the producer to reach either the Mov or Call.
                let j = self.0.partition_point(|(pc, ..)| *pc < target);
                if self.0.get(j).is_some_and(|(pc, ..)| *pc <= target + 1) {
                    legal = false;
                }
                self.offset(target) as i32 - self.offset(index) as i32
            });
            if !legal {
                return None;
            }
            if let Some((_, src, ty)) = sites.next_if(|(pc, ..)| *pc == index) {
                let retire = || Instruction::DropTyped {
                    src: *src,
                    type_ref: ty.clone(),
                };
                code.extend([
                    Instruction::TryBegin { handler_offset: 4 },
                    op,
                    Instruction::TryEnd,
                    Instruction::Jmp { offset: 3 },
                    retire(),
                    Instruction::RethrowException,
                    retire(),
                ]);
            } else {
                code.push(op);
            }
        }
        if code.len() != size {
            return None;
        }
        let mut debug = caller.debug_variables.clone();
        for slot in &mut debug {
            slot.scope_start = self.offset(slot.scope_start as usize).try_into().ok()?;
            slot.scope_end = self.offset(slot.scope_end as usize).try_into().ok()?;
        }
        caller.debug_variables = debug;
        caller.instructions = Some(code.into());
        Some(())
    }
}

impl ReceiverSite {
    fn check(
        &self,
        module: &VbcModule,
        code: &[Instruction],
        producer: FunctionId,
        observer: FunctionId,
    ) -> Maybe<()> {
        use Instruction::*;
        let [
            Call {
                dst: root,
                func_id: make,
                args: first,
            },
            Mov { dst: arg, src },
            Call {
                dst,
                func_id: read,
                args,
            },
            ..,
        ] = code.get(self.start..)?
        else {
            return None;
        };
        if *root != self.owner
            || src != root
            || first.count != 0
            || arg == root
            || dst == root
            || dst == arg
            || *make != producer.0
            || *read != observer.0
            || args.start != *arg
            || args.count != 1
        {
            return None;
        }
        let input = plain_record(module, &self.declaration)?;
        let make = ordinary(module, producer, 0)?;
        let read = ordinary(module, observer, 1)?;
        if crate::record_call::source_record(module, make)? != input.id
            || crate::record_call::source_record(module, read)? != input.id
            || make.semantic_return.as_ref()? != &self.declaration
            || read.source_receiver.as_ref()? != &self.declaration
            || ReceiverKind::from_declaration(read.source_signature.as_deref()?)
                != ReceiverKind::SelfRef
            || !matches!(read.semantic_params.as_ref()?.first()?.as_ref()?,
                TypeRef::Reference { inner, mutability: crate::types::Mutability::Immutable, .. }
                    if inner.as_ref() == &self.declaration)
        {
            return None;
        }
        let output = read.semantic_return.as_ref()?;
        let result = if scalar(output) {
            None
        } else {
            Some(plain_record(module, output)?)
        };
        prove_body(make, None, Some(input))?;
        prove_body(read, Some(input), result)
    }
}

fn ordinary(module: &VbcModule, id: FunctionId, arity: usize) -> Maybe<&FunctionDescriptor> {
    let f = module.get_function(id)?;
    (f.id == id
        && f.has_source_body
        && f.source_signature.is_some()
        && f.params.len() == arity
        && f.type_params.is_empty()
        && f.contexts.is_empty()
        && !f.is_generator
        && f.intrinsic_name.is_none()
        && f.closure_capture_count.is_none()
        && !f.requires_intrinsic_implementation())
    .then_some(f)
}

#[derive(Clone, Copy)]
struct Layout {
    id: TypeId,
    fields: usize,
}

fn plain_record(module: &VbcModule, ty: &TypeRef) -> Maybe<Layout> {
    let TypeRef::Concrete(id) = ty else {
        return None;
    };
    let desc = module.get_type(*id)?;
    if id.is_builtin()
        || id.is_semantic_type()
        || desc.is_transparent_wrapper
        || desc.drop_fn.is_some()
        || desc.clone_fn.is_some()
        || desc.fields.is_empty()
        || desc.fields.len() > MAX_FIELDS
        || !desc
            .fields
            .iter()
            .all(|f| f.declaration_type.as_ref().is_some_and(scalar))
    {
        return None;
    }
    let DropPlan::Record { owner, fields, .. } = drop_plan::build(module, ty).ok()? else {
        return None;
    };
    (*id == owner
        && fields.len() == desc.fields.len()
        && fields.iter().all(|f| matches!(f, DropPlan::Ignore)))
    .then_some(Layout {
        id: owner,
        fields: fields.len(),
    })
}

/// Separate provenance for caller storage, scalar observations and an
/// independent allocation. Unknown operands, transfers, addresses, calls,
/// stores through self and non-linear flow all fail closed.
fn prove_body(f: &FunctionDescriptor, input: Maybe<Layout>, output: Maybe<Layout>) -> Maybe<()> {
    use Instruction::*;
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Origin {
        Unknown,
        Loan,
        Scalar,
        Fresh,
        Constant,
    }
    let body = f.instructions.as_deref()?;
    if body.len() > MAX_STEPS || f.register_count as usize > MAX_STEPS {
        return None;
    }
    let mut regs = [Origin::Unknown; MAX_STEPS];
    if input.is_some() {
        regs[0] = Origin::Loan;
    }
    let mut allocated = false;
    let mut initialized = 0u64;
    for op in body {
        let get = |r: Reg| regs.get(usize::from(r.0)).copied();
        let number = |r: Reg| get(r) == Some(Origin::Scalar);
        let (dst, origin) = match *op {
            Nop => continue,
            LoadI { dst, .. } | LoadSmallI { dst, .. } | LoadTrue { dst } | LoadFalse { dst } => {
                (dst, Origin::Scalar)
            }
            LoadK { dst, .. } => (dst, Origin::Constant),
            Mov { dst, src } => (dst, get(src)?),
            CloneTyped {
                dst,
                src,
                ref type_ref,
            } if scalar(type_ref) && number(src) => (dst, Origin::Scalar),
            GetF {
                dst,
                obj,
                field_idx,
            } if get(obj)? == Origin::Loan && (field_idx as usize) < input?.fields => {
                (dst, Origin::Scalar)
            }
            BinaryI { dst, a, b, .. } | CmpI { dst, a, b, .. } if number(a) && number(b) => {
                (dst, Origin::Scalar)
            }
            New {
                dst,
                type_id,
                field_count,
            } if !allocated
                && type_id == output?.id.0
                && field_count as usize == output?.fields =>
            {
                allocated = true;
                (dst, Origin::Fresh)
            }
            SetF {
                obj,
                field_idx,
                value,
            } if get(obj)? == Origin::Fresh
                && number(value)
                && (field_idx as usize) < output?.fields =>
            {
                initialized |= 1u64 << field_idx;
                continue;
            }
            Ret { value } => {
                return match output {
                    None if number(value) => Some(()),
                    Some(target)
                        if get(value)? == Origin::Fresh
                            && initialized == (1u64 << target.fields) - 1 =>
                    {
                        Some(())
                    }
                    _ => None,
                };
            }
            Panic { .. } if input.is_some() => return Some(()),
            PanicAt {
                message,
                file,
                line,
                column,
            } if input.is_some()
                && get(message)? == Origin::Constant
                && get(file)? == Origin::Constant
                && number(line)
                && number(column) =>
            {
                return Some(());
            }
            Throw { error } if input.is_some() && number(error) => return Some(()),
            _ => return None,
        };
        *regs.get_mut(usize::from(dst.0))? = origin;
    }
    None
}
