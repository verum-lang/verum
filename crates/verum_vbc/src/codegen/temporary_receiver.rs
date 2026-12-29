//! A temporary loan survives the observer and is retired on either exit.
//! Only the linker can see both actual bodies. Site records are private to
//! this compilation and never recovered from an imported instruction pattern.
use super::{VbcCodegen, context::ConstantEntry};
use crate::{
    Instruction,
    drop_plan::{self, DropPlan},
    instruction::{Reg, TextSubOpcode},
    iteration_step::scalar,
    module::{FunctionDescriptor, FunctionId, VbcFunction, VbcModule},
    types::{TypeId, TypeRef},
    value_use::ValueUsePlan,
};
use verum_ast::{Expr, ExprKind, UnOp, method_dispatch::ReceiverKind};
use verum_common::{List, Maybe};

const MAX_STEPS: usize = 96;
const MAX_FIELDS: usize = 32;

#[derive(Clone, Debug)]
pub(super) struct LoanSite {
    start: usize,
    call: usize,
    owner: Reg,
    declaration: TypeRef,
    producer: FunctionId,
    observer: FunctionId,
}

pub(super) struct LoanSites {
    seal: [u8; 32],
    sites: List<LoanSite>,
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
            .temporary_loans
            .push(LoanSite {
                start,
                call: start + 2,
                owner,
                declaration: TypeRef::Concrete(*id),
                producer: FunctionId(*func_id),
                observer,
            });
    }

    /// Only the single, explicit operand is evaluated. A sibling argument
    /// (including a default) could escape, throw, or install its own cleanup
    /// before the observer. Such calls require a larger lifetime proof.
    pub(super) fn record_temporary_argument(&mut self, arguments: &[Expr], start: usize) {
        let [argument] = arguments else { return };
        let ExprKind::Unary {
            op: UnOp::Ref,
            expr,
        } = &Self::normalized_place(argument).kind
        else {
            return;
        };
        if !matches!(&expr.kind, ExprKind::Call { args, .. } if args.is_empty()) {
            return;
        }
        let Some(body) = self.ctx.instructions.get(start..) else {
            return;
        };
        let Some(site) = LoanSite::text_argument(start, body) else {
            return;
        };
        let Instruction::Call { dst: root, .. } = body[0] else {
            return;
        };
        if !self.ctx.registers.is_referent_pinned(site.owner)
            || self.ctx.registers.is_referent_pinned(root)
            || [root, site.owner].into_iter().any(|r| {
                self.ctx.is_raw_pointer(r)
                    || self.ctx.registers.is_local_register(r)
                    || self.ctx.registers.value_uses.fact(r).is_some()
            })
            || self
                .ctx
                .has_label_in_instruction_range(start + 1, site.call)
        {
            return;
        }
        self.ctx.registers.value_uses.temporary_loans.push(site);
    }
}

impl LoanSites {
    pub(super) fn seal(code: &[Instruction], sites: List<LoanSite>) -> Maybe<Self> {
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
        constants: &[ConstantEntry],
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
            if let Some(()) = site.check(module, code, producer, observer, constants) {
                selected.push(site.clone());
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

/// Start the guard after the stable owner is initialized. Include Ref and
/// staging in the guard if present. Existing receipts still point at their
/// instructions, and every external edge lands outside the guarded region.
pub(super) struct Expansion(List<LoanSite>);
impl Expansion {
    fn offset(&self, slot: usize) -> usize {
        let before = self.0.partition_point(|site| site.call < slot);
        let inside = self.0.get(before).is_some_and(|site| site.guard() < slot);
        slot + 6 * before + usize::from(inside)
    }

    pub(super) fn uses(
        &self,
        plan: &mut ValueUsePlan,
        descriptor: &FunctionDescriptor,
    ) -> Maybe<()> {
        for receipt in &mut plan.uses {
            let old = receipt.instruction as usize;
            let guard = self.0.binary_search_by_key(&old, LoanSite::guard).is_ok();
            receipt.instruction = self
                .offset(old)
                .checked_add(usize::from(guard))?
                .try_into()
                .ok()?;
        }
        plan.signature_hash = ValueUsePlan::signature_hash(descriptor, &plan.uses)?;
        Some(())
    }

    fn expand(&self, caller: &mut FunctionDescriptor) -> Maybe<()> {
        let body = caller.instructions.as_ref()?;
        let size = self.offset(body.len());
        if size > i32::MAX as usize || self.0.windows(2).any(|p| p[0].call >= p[1].start) {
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
                // No edge may bypass production or enter an active loan.
                let j = self.0.partition_point(|site| site.call < target);
                if self.0.get(j).is_some_and(|site| site.start < target) {
                    legal = false;
                }
                self.offset(target) as i32 - self.offset(index) as i32
            });
            if !legal {
                return None;
            }
            if let Some(site) = sites.peek().filter(|site| site.guard() == index) {
                code.push(Instruction::TryBegin {
                    handler_offset: (site.call - index) as i32 + 4,
                });
            }
            code.push(op);
            if let Some(site) = sites.next_if(|site| site.call == index) {
                let retire = || Instruction::DropTyped {
                    src: site.owner,
                    type_ref: site.declaration.clone(),
                };
                code.extend([
                    Instruction::TryEnd,
                    Instruction::Jmp { offset: 3 },
                    retire(),
                    Instruction::RethrowException,
                    retire(),
                ]);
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

impl LoanSite {
    fn guard(&self) -> usize {
        self.start + 2
    }

    /// The producer result is immediately moved to a fresh pinned slot.
    /// Its reference is staged once and read by exactly one ordinary call.
    fn text_argument(start: usize, body: &[Instruction]) -> Maybe<Self> {
        use Instruction::*;
        let [
            Call {
                dst: root,
                func_id: make,
                args: first,
            },
            Mov { dst: owner, src },
            Ref {
                dst: loan,
                src: referent,
            },
            Mov {
                dst: staged,
                src: copy,
            },
            Call {
                dst,
                func_id: observe,
                args,
            },
        ] = body
        else {
            return None;
        };
        if first.count != 0
            || root != src
            || owner != referent
            || loan != copy
            || args.count != 1
            || args.start != *staged
            || dst == owner
            || dst == staged
            || root == owner
            || root == loan
            || root == staged
            || owner == loan
            || owner == staged
            || loan == staged
        {
            return None;
        }
        Some(Self {
            start,
            call: start + body.len() - 1,
            owner: *owner,
            declaration: TypeRef::Concrete(TypeId::TEXT),
            producer: FunctionId(*make),
            observer: FunctionId(*observe),
        })
    }

    fn check(
        &self,
        module: &VbcModule,
        code: &[Instruction],
        producer: FunctionId,
        observer: FunctionId,
        constants: &[ConstantEntry],
    ) -> Maybe<()> {
        use Instruction::*;
        if self.declaration == TypeRef::Concrete(TypeId::TEXT) {
            let linked = Self::text_argument(self.start, code.get(self.start..=self.call)?)?;
            let make = ordinary(module, producer, 0)?;
            let read = ordinary(module, observer, 1)?;
            if linked.owner != self.owner
                || linked.producer != producer
                || linked.observer != observer
                || !crate::record_call::source_text(module, make)
                || !crate::record_call::source_text(module, read)
                || !matches!(
                    drop_plan::build(module, &self.declaration).ok()?,
                    DropPlan::Text
                )
            {
                return None;
            }
            prove_body(make, Proof::FreshText(constants))?;
            return prove_body(read, Proof::ReadText);
        }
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
        prove_body(make, Proof::FreshRecord(input))?;
        prove_body(read, Proof::ReadRecord(input, result))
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

#[derive(Clone, Copy)]
enum Proof<'a> {
    FreshRecord(Layout),
    ReadRecord(Layout, Maybe<Layout>),
    FreshText(&'a [ConstantEntry]),
    ReadText,
}

/// Separate provenance for caller storage, scalar observations and an
/// independent allocation. Unknown operands, transfers, addresses, calls,
/// stores through self and non-linear flow all fail closed.
fn prove_body(f: &FunctionDescriptor, proof: Proof<'_>) -> Maybe<()> {
    use Instruction::*;
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Origin {
        Unknown,
        Loan,
        Scalar,
        Fresh,
        Text,
        Constant,
    }
    let (input, output) = match proof {
        Proof::FreshRecord(layout) => (None, Some(layout)),
        Proof::ReadRecord(layout, result) => (Some(layout), result),
        Proof::FreshText(_) | Proof::ReadText => (None, None),
    };
    let observer = matches!(proof, Proof::ReadRecord(..) | Proof::ReadText);
    let text_producer = matches!(proof, Proof::FreshText(_));
    let body = f.instructions.as_deref()?;
    if body.len() > MAX_STEPS || f.register_count as usize > MAX_STEPS {
        return None;
    }
    let mut regs = [Origin::Unknown; MAX_STEPS];
    if observer {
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
            LoadK { dst, const_id } => {
                // The linked pool is populated after this pass in the same
                // order. In particular, large integers also use LoadK.
                let origin = if let Proof::FreshText(constants) = proof {
                    match constants.get(const_id as usize)? {
                        ConstantEntry::Int(_) => Origin::Scalar,
                        ConstantEntry::String(_) => Origin::Constant,
                        _ => return None,
                    }
                } else {
                    Origin::Constant
                };
                (dst, origin)
            }
            Mov { dst, src } => {
                let origin = get(src)?;
                if origin == Origin::Text {
                    // A forwarded owner has one usable name. A later drop
                    // of the old slot cannot leave a fresh return witness.
                    regs[usize::from(src.0)] = Origin::Unknown;
                }
                (dst, origin)
            }
            Concat { dst, a, b }
                if text_producer
                    && [a, b]
                        .into_iter()
                        .all(|r| matches!(get(r), Some(Origin::Constant | Origin::Text))) =>
            {
                (dst, Origin::Text)
            }
            TextExtended {
                sub_op,
                ref operands,
            } => {
                let mut cursor = 0;
                let dst = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                let src = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() {
                    return None;
                }
                match (proof, TextSubOpcode::from_byte(sub_op)?, get(src)?) {
                    (
                        Proof::ReadText,
                        TextSubOpcode::ByteLen | TextSubOpcode::CharLen | TextSubOpcode::IsEmpty,
                        Origin::Loan,
                    ) => (dst, Origin::Scalar),
                    (
                        Proof::FreshText(_),
                        TextSubOpcode::IntToText | TextSubOpcode::UIntToText,
                        Origin::Scalar,
                    ) => (dst, Origin::Text),
                    _ => return None,
                }
            }
            DropTyped { src, ref type_ref }
                if text_producer
                    && match get(src)? {
                        Origin::Constant | Origin::Text => {
                            *type_ref == TypeRef::Concrete(TypeId::TEXT)
                        }
                        Origin::Scalar => scalar(type_ref),
                        _ => false,
                    } =>
            {
                (src, Origin::Unknown)
            }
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
                    None if text_producer && get(value)? == Origin::Text => Some(()),
                    None if observer && number(value) => Some(()),
                    Some(target)
                        if get(value)? == Origin::Fresh
                            && initialized == (1u64 << target.fields) - 1 =>
                    {
                        Some(())
                    }
                    _ => None,
                };
            }
            Panic { .. } if observer => return Some(()),
            PanicAt {
                message,
                file,
                line,
                column,
            } if observer
                && get(message)? == Origin::Constant
                && get(file)? == Origin::Constant
                && number(line)
                && number(column) =>
            {
                return Some(());
            }
            Throw { error } if observer && number(error) => return Some(()),
            _ => return None,
        };
        *regs.get_mut(usize::from(dst.0))? = origin;
    }
    None
}
