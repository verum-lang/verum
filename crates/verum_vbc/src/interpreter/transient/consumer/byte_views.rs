//! Whole-frame proof for temporary byte descriptors. A descriptor can be
//! copied, indexed by an integer or dropped. No slot carrying one can be
//! addressed, passed to an opaque consumer, stored or returned, even on a cold branch.
//! In particular a GetE with a range could produce an escaping subview.

use super::{Body, FunctionId, I, List, Maybe, Reg, TextSubOpcode, TypeRef, VbcModule};
use crate::{
    drop_plan::has_trivial_cleanup,
    types::{CbgrTier, Mutability, TypeId},
};

mod borrowed;
mod builder;
mod closed;
pub(in crate::interpreter) mod executable;
mod method;
mod scans;

const WIDTH: usize = 64;
const MAX_STEPS: usize = 256;
const MAX_WORK: usize = 2048;
const MAX_SLOTS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    Unknown,
    Input,
    Int,
    // Guarded projection facts persist through moves, never through a
    // join with an unproven word. A clone hint cannot establish either.
    ProjectedByte,
    DisjointResult,
    Bool,
    Unit,
    View(u16),
    // The only writer is a copy. A loop may have run zero times.
    // This is an exit obligation, never permission to read the slot.
    OptionalView(u16),
    Dropped(u16),
    // LoadUnit killed this copy, without DropTyped's generation bump.
    // Keep the slot reserved until return. It cannot be read or reused.
    Cleared,
    MaybeView,
    Char,
    Pending,
    ScalarSum,
    Table,
    SharedTable,
    AppendTo(Reg),
}

impl Fact {
    fn owned(self) -> bool {
        matches!(
            self,
            Self::View(_)
                | Self::OptionalView(_)
                | Self::Dropped(_)
                | Self::Cleared
                | Self::MaybeView
        )
    }
}

// A repeated move may refresh an alias, but never reissue an allocation.
// Exclude any slot with another definition, implicit receiver or address.
fn copy_destinations(body: &Body<'_>, ops: &[(Transfer, u16)]) -> u64 {
    let (mut seen, mut copies, mut excluded) = (0u64, 0u64, 0u64);
    for (step, &(op, _)) in body.steps.iter().zip(ops) {
        for reg in [step.borrow, step.receiver].into_iter().flatten() {
            excluded |= 1 << reg.0;
        }
        if let Some(dst) = step.writes {
            let bit = 1u64 << dst.0;
            excluded |= seen & bit;
            seen |= bit;
            if matches!(op, Transfer::Copy) {
                copies |= bit;
            }
        }
    }
    copies & !excluded
}

fn merge_copy(a: Fact, b: Fact) -> Maybe<Fact> {
    use Fact::{OptionalView, Unknown, View};
    match (a, b) {
        (View(site) | OptionalView(site), Unknown) | (Unknown, View(site) | OptionalView(site)) => {
            Some(OptionalView(site))
        }
        (View(a), OptionalView(b)) | (OptionalView(a), View(b)) if a == b => Some(OptionalView(a)),
        _ => None,
    }
}

type Row = [Fact; WIDTH];

// Keep only the transfer and the end PC. Body owns bounds, operands and
// both successors. Stop at the first unsupported instruction, including
// dead branches, before attempting any dynamic method resolution.
#[derive(Clone, Copy)]
enum Transfer {
    Copy,
    Constant(Fact),
    Bytes,
    ByteSpan(u8),
    Length,
    Arithmetic,
    Comparison,
    Unsigned,
    Index,
    DropInt,
    DropText,
    Rethrow,
    DropView,
    Jump,
    Branch,
    Return,
    ReturnUnit,
    Disjoint,
    EndTry,
    Generic(u32),
    Direct(u32),
    Method,
    CloneByte,
    CloneInt,
    Decode,
    Not,
    DropByte,
    DropChar,
    Append(Reg),
    MakeSum(TypeId, u32, u32),
    FillSum,
    DropAggregate(TypeId),
    BorrowTable,
    Table,
    Mutable,
    Witness,
    Unary,
    Blocked,
}

#[derive(Default)]
pub(super) struct Analysis {
    ops: List<(Transfer, u16)>,
    owner: bool,
    // A direct reader in a scalar-sum proof. Ordinary scans and append
    // proofs retain their own, narrower instruction vocabulary.
    reader: bool,
}

impl Analysis {
    pub(super) fn record(&mut self, op: &I, end: usize) -> Maybe<()> {
        if self.ops.len() == MAX_STEPS {
            return None;
        }
        let transfer = match op {
            I::TextExtended { sub_op, .. } => match TextSubOpcode::from_byte(*sub_op)? {
                TextSubOpcode::AsBytes => Transfer::Bytes,
                TextSubOpcode::ByteLen => Transfer::Length,
                _ => return None,
            },
            I::MemExtended { sub_op, .. } => {
                Transfer::ByteSpan(super::Step::byte_span_reads(*sub_op)?)
            }
            I::Mov { .. } => Transfer::Copy,
            I::LoadI { .. } => Transfer::Constant(Fact::Int),
            I::LoadTrue { .. } | I::LoadFalse { .. } => Transfer::Constant(Fact::Bool),
            I::LoadUnit { .. } => Transfer::Constant(Fact::Unit),
            I::BinaryI { .. } => Transfer::Arithmetic,
            I::CmpI { .. } => Transfer::Comparison,
            I::CmpU { .. } => Transfer::Unsigned,
            I::Not { .. } => Transfer::Not,
            I::CharExtended { sub_op, .. }
                if *sub_op == crate::instruction::CharSubOpcode::DecodeUtf8 as u8 =>
            {
                Transfer::Decode
            }
            I::GetE { .. } => Transfer::Index,
            I::DropTyped { type_ref, .. } if has_trivial_cleanup(type_ref) => match type_ref {
                TypeRef::Concrete(TypeId::INT) => Transfer::DropInt,
                TypeRef::Concrete(TypeId::U8) => Transfer::DropByte,
                TypeRef::Concrete(TypeId::CHAR) => Transfer::DropChar,
                TypeRef::Reference {
                    inner,
                    tier: CbgrTier::Tier0,
                    mutability: Mutability::Immutable,
                } if matches!(inner.as_ref(),TypeRef::Slice(el) if el.as_ref() == &TypeRef::Concrete(TypeId::U8)) => {
                    Transfer::DropView
                }
                _ => return None,
            },
            I::Jmp { .. } => Transfer::Jump,
            I::JmpIf { .. } | I::JmpNot { .. } => Transfer::Branch,
            I::Ret { .. } => Transfer::Return,
            I::RetV => Transfer::ReturnUnit,
            I::CallG { func_id, .. } => Transfer::Generic(*func_id),
            I::RethrowException => Transfer::Rethrow,
            I::DropTyped {
                type_ref: TypeRef::Concrete(TypeId::TEXT),
                ..
            } => Transfer::DropText,
            I::Call { func_id, .. } => Transfer::Direct(*func_id),
            I::CallM { .. } => Transfer::Method,
            I::MakeVariantTyped {
                type_id,
                tag,
                field_count,
                ..
            } if self.owner => Transfer::MakeSum(TypeId(*type_id), *tag, *field_count),
            I::SetVariantData { field: 0, .. } if self.owner => Transfer::FillSum,
            I::Ref { .. } if self.owner => Transfer::BorrowTable,
            I::DropTyped {
                type_ref: TypeRef::Instantiated { base, args },
                ..
            } if (self.owner || self.reader)
                && matches!(args.as_slice(), [TypeRef::Concrete(TypeId::INT)]) =>
            {
                Transfer::DropAggregate(*base)
            }
            I::NewList { .. } if self.reader => Transfer::Table,
            I::UnaryI { .. } if self.reader => Transfer::Unary,
            I::RefLocal { .. } if self.reader => Transfer::Mutable,
            I::SetCallWitness { .. } if self.reader => Transfer::Witness,
            I::TryEnd => Transfer::EndTry,
            I::LoadK { .. }
            | I::TryBegin { .. }
            | I::SetF { .. }
            | I::GetF { .. }
            | I::CvtToI { .. }
            | I::Bitwise { .. } => Transfer::Disjoint,
            I::CloneTyped {
                type_ref: TypeRef::Concrete(TypeId::U8),
                ..
            } => Transfer::CloneByte,
            I::CloneTyped {
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..
            } if self.owner || self.reader => Transfer::CloneInt,
            _ => return None,
        };
        self.ops.push((transfer, u16::try_from(end).ok()?));
        Some(())
    }
}

pub(in crate::interpreter) struct ViewPlan {
    pub slots: List<Reg>,
    pub scalar: Maybe<executable::Program>,
    pub arguments: Maybe<Reg>,
    pub reader_window: u16,
    pub reader_depth: u8,
    loan: Maybe<method::Loan>,
    pub builder: bool,
    pub length_only: bool,
    closed: Maybe<closed::Contract>,
    // An optional stronger proof about the *source*, independent of
    // retiring the descriptors. End PC identifies the one forwarding
    // edge that needs a selected, checked byte-copy body.
    pub confined_receiver: bool,
    pub forwarded_receiver: Maybe<u16>,
    producers: List<(u16, Reg)>,
    exits: List<(u16, Row)>,
}

/// The facts proved at one return. Borrow the same row for validation
/// and retirement, without copying the frame or caching a runtime PC.
pub(in crate::interpreter) struct ExitRow<'a> {
    facts: &'a Row,
    length_only: bool,
}

impl ExitRow<'_> {
    /// Only a primary binding may witness a descriptor in the seen mask.
    pub fn primary(&self, reg: Reg) -> Maybe<(u16, bool)> {
        match self.facts[usize::from(reg.0)] {
            Fact::View(site) => Some((site, false)),
            Fact::Dropped(site) => Some((site, true)),
            _ => None,
        }
    }

    pub fn optional(&self, reg: Reg) -> Maybe<u16> {
        match self.facts[usize::from(reg.0)] {
            Fact::OptionalView(site) => Some(site),
            _ => None,
        }
    }

    pub fn cleared(&self, reg: Reg) -> bool {
        self.length_only && self.facts[usize::from(reg.0)] == Fact::Cleared
    }

    pub fn needs_clear(&self, reg: Reg) -> bool {
        matches!(self.facts[usize::from(reg.0)], Fact::View(_) | Fact::OptionalView(_))
    }
}

impl ViewPlan {
    pub const MAX_ISSUES: usize = MAX_SLOTS;

    pub fn lends_method(&self) -> bool {
        self.loan.is_some()
    }

    pub fn method_window(
        &mut self,
        module: &VbcModule,
        target: FunctionId,
        pc: u32,
        receiver: Reg,
        args: crate::instruction::RegRange,
        dst: Reg,
    ) -> Maybe<u16> {
        self.loan
            .as_mut()?
            .window(module, target, pc, receiver, args, dst)
    }

    pub fn producer(&self, pc: u32, dst: Reg) -> bool {
        u16::try_from(pc).is_ok_and(|at| self.producers.contains(&(at, dst)))
    }

    pub fn exit(&self, pc: u32) -> Maybe<ExitRow<'_>> {
        let (_, facts) = self.exits.iter().find(|(end, _)| u32::from(*end) == pc)?;
        Some(ExitRow {
            facts,
            length_only: self.length_only,
        })
    }

    pub fn prove(module: &VbcModule, id: FunctionId) -> Maybe<Self> {
        let mut plan = Self {
            slots: List::new(),
            scalar: None,
            arguments: None,
            reader_window: 0,
            reader_depth: 0,
            loan: None,
            builder: false,
            length_only: false,
            closed: None,
            confined_receiver: false,
            forwarded_receiver: None,
            producers: List::new(),
            exits: List::new(),
        };
        let mut readers = scans::Readers::default();
        let mut budget = MAX_WORK;
        let mut next = Some(scans::Frame::owner(id));
        while let Some(frame) = next {
            plan.analyze(module, frame, &mut readers, &mut budget)?;
            next = readers.next();
        }
        (!plan.exits.is_empty()).then_some(plan)
    }

    fn analyze(
        &mut self,
        module: &VbcModule,
        frame: scans::Frame,
        readers: &mut scans::Readers,
        budget: &mut usize,
    ) -> Maybe<()> {
        let f = module.get_function(frame.id)?;
        if f.register_count as usize > WIDTH || f.params.len() > f.register_count as usize {
            return None;
        }
        let mut analysis = Analysis::default();
        let builder = frame.depth == 0 && builder::candidate(module, f);
        let body = if builder {
            self.builder = true;
            builder::graph(module, f, &mut analysis)?
        } else {
            analysis.owner = frame.depth == 0;
            analysis.reader = frame.depth != 0 && self.closed.is_some();
            let vocabulary = if analysis.reader {
                super::Vocabulary::Iteration
            } else {
                super::Vocabulary::Views
            };
            Body::read_with(module, f, vocabulary, Some(&mut |op, _, end| {
                analysis.record(op, end)
            }))?
        };
        let ops = analysis.ops;
        let plan = self;
        let scanning = frame.depth != 0;
        if !scanning && !builder {
            if ops
                .iter()
                .any(|(op, _)| matches!(op, Transfer::MakeSum(..)))
            {
                plan.closed = Some(closed::Contract::new(f, Fact::ScalarSum)?);
            } else if matches!(f.return_type, TypeRef::Concrete(TypeId::INT))
                && ops
                    .iter()
                    .any(|(op, _)| matches!(op, Transfer::BorrowTable))
            {
                // A declared result only selects an obligation. Every reachable
                // return through a live loan must independently establish it.
                plan.closed = Some(closed::Contract::new(f, Fact::Int)?);
            }
        }
        let closed = plan.closed.is_some();
        let start = if let Some(contract) = &plan.closed {
            contract.prepare(module, f, &body, &ops, frame)?
        } else {
            if ops.iter().any(|(op, _)| {
                matches!(
                    op,
                    Transfer::FillSum | Transfer::BorrowTable | Transfer::DropAggregate(_)
                )
            }) {
                return None;
            }
            0
        };
        // Handlers cannot publish or return. Exclude every slot they
        // touch, including arguments and aliases created after TryBegin.
        let cleanup = borrowed::unwind_slots(&body.steps, &ops, closed)?;
        let lender = !builder && !scanning && method::lender(f, &ops);
        let mut guarded = false;
        if !scanning {
            for (step, &(op, end)) in body.steps.iter().zip(&ops) {
                if matches!(op, Transfer::Bytes) {
                    plan.producers.push((end, step.writes?));
                }
            }
            if plan.producers.is_empty() || plan.producers.len() > MAX_SLOTS {
                return None;
            }

            if !builder
                && !lender
                && !closed
                && ops.iter().any(|(op, _)| {
                    matches!(
                        op,
                        Transfer::Generic(_)
                            | Transfer::Direct(_)
                            | Transfer::Disjoint
                            | Transfer::EndTry
                            | Transfer::CloneByte
                            | Transfer::Method
                    )
                })
            {
                guarded = borrowed::verify(f, &body.steps, &ops, plan)?;
            }
        }
        // A join may forget a scalar fact. It must never forget an owner,
        // confuse two origins or combine dropped and live slots.
        let copies = if !scanning && (plan.returns_integer() || guarded) {
            copy_destinations(&body, &ops)
        } else {
            0
        };
        let mut rows = List::new();
        rows.resize_with(ops.len(), || None);
        let mut args = [Fact::Unknown; WIDTH];
        args[..f.params.len()].fill(Fact::Input);
        if scanning {
            frame.seed(&mut args[..f.params.len()]);
            if cleanup != 0
                && args
                    .iter()
                    .enumerate()
                    .any(|(i, fact)| fact.owned() && cleanup & (1 << i) != 0)
            {
                return None;
            }
        } else if let Some(text) = plan.arguments {
            args[..f.params.len()].fill(Fact::Int);
            args[text.0 as usize] = Fact::Input;
        }
        // No non-parameter value computed before this cut is a fact.
        rows[start] = Some(args);
        let mut work = List::new();
        work.push(start);
        let mut returned = false;
        while let Some(index) = work.pop() {
            *budget = budget.checked_sub(1)?;
            let step = &body.steps[index];
            let (op, end) = ops[index];
            let mut row = rows[index]?;
            let read = |index: usize| step.reads[index].map(|src| row[src.0 as usize]);
            // A conditional alias is strictly a retirement obligation.
            // No later operand may rely on its existence on either edge.
            if guarded
                && row.iter().enumerate().any(|(slot, fact)| {
                    matches!(fact, Fact::OptionalView(_)) && step.operand(Reg(slot as u16))
                })
            {
                return None;
            }
            if plan.length_only {
                borrowed::disjoint(module, step, op, &row)?;
            }
            if closed && matches!(op, Transfer::Rethrow) {
                continue;
            }
            let output = match op {
                // No access to a descriptor. No integer fact is inferred
                // from a field, clone hint or a polymorphic operation.
                Transfer::CloneInt | Transfer::Arithmetic if plan.length_only => Fact::Unknown,
                Transfer::Method if plan.length_only => {
                    // A method can retain a reference to its receiver *slot*,
                    // even before a descriptor is copied there. Only parameters
                    // are permanently excluded from descriptor destinations.
                    if read(0)? != Fact::Input || usize::from(step.receiver?.0) >= f.params.len() {
                        return None;
                    }
                    Fact::Unknown
                }
                Transfer::Blocked => continue,
                Transfer::Method | Transfer::Append(_) if builder => {
                    // RefLocal is folded with append in the builder graph,
                    // and writes a second destination before the call.
                    if row
                        .iter()
                        .enumerate()
                        .any(|(i, fact)| fact.owned() && step.operand(Reg(i as u16)))
                    {
                        return None;
                    }
                    if let Transfer::Append(slot) = op {
                        if row[slot.0 as usize].owned() {
                            return None;
                        }
                        row[slot.0 as usize] = Fact::Unknown;
                    } else if read(0)? != Fact::Input
                        || usize::from(step.receiver?.0) >= f.params.len()
                    {
                        return None;
                    }
                    Fact::Unknown
                }
                // Keep the guarded language closed before the permissive
                // disjoint fallbacks. A false clone hint, even on a cold
                // edge, must never degrade into Unknown and be forgotten.
                Transfer::CloneByte if guarded => {
                    if read(0)? != Fact::ProjectedByte {
                        return None;
                    }
                    Fact::ProjectedByte
                }
                Transfer::Branch if guarded && read(0)? != Fact::Bool => return None,
                Transfer::Return
                    if guarded
                        && !matches!(
                            read(0)?,
                            Fact::Bool | Fact::Int | Fact::ProjectedByte | Fact::DisjointResult
                        ) =>
                {
                    return None;
                }
                Transfer::Direct(target) if guarded => {
                    let args = step.args?;
                    if args.count != 1
                        || *row.get(usize::from(args.start.0))? != Fact::ProjectedByte
                    {
                        return None;
                    }
                    borrowed::byte_predicate(module, target)?;
                    // Only the scalar byte crossed the ABI. The result is
                    // opaque until the existing dynamic return-tag check.
                    Fact::DisjointResult
                }
                Transfer::Generic(_)
                    if guarded && {
                        let args = step.args?;
                        args.count != 1
                            || !matches!(row.get(usize::from(args.start.0))?, Fact::View(_))
                    } =>
                {
                    return None;
                }
                Transfer::Direct(target) => {
                    readers.call(module, frame, plan, target, step, end, &row)?
                }
                Transfer::Method if lender => {
                    let args = step.args?;
                    if plan.loan.is_some()
                        || plan.producers.len() != 1
                        || args.count != 1
                        || !matches!(row[args.start.0 as usize], Fact::View(_))
                        || read(0)? != Fact::Input
                        || usize::from(step.receiver?.0) >= f.params.len()
                    {
                        return None;
                    }
                    plan.loan = Some(method::Loan {
                        end,
                        argument: args.start,
                        receiver: step.receiver?,
                        destination: step.writes?,
                        proven: None,
                    });
                    Fact::Unit
                }
                Transfer::Method if plan.arguments.is_some() => {
                    if row
                        .iter()
                        .enumerate()
                        .any(|(i, fact)| fact.owned() && step.operand(Reg(i as u16)))
                    {
                        return None;
                    }
                    if scanning {
                        if read(0)? != Fact::Char || step.args?.count != 0 {
                            return None;
                        }
                    } else if read(0)? != Fact::Input || step.receiver != plan.arguments {
                        return None;
                    }
                    Fact::Unknown
                }
                Transfer::CloneByte if (scanning || builder || closed) && read(0)? == Fact::Int => {
                    Fact::Int
                }
                Transfer::Decode
                    if scanning && matches!(read(0)?, Fact::View(_)) && read(1)? == Fact::Int =>
                {
                    Fact::Char
                }
                Transfer::Not
                    if scanning
                        && !read(0)?.owned()
                        && (!closed || matches!(read(0)?, Fact::Bool | Fact::Int)) =>
                {
                    Fact::Bool
                }
                Transfer::DropByte if (scanning || builder || closed) && read(0)? == Fact::Int => {
                    row[step.reads[0]?.0 as usize] = Fact::Unit;
                    Fact::Unit
                }
                Transfer::DropChar if scanning && read(0)? == Fact::Char => {
                    row[step.reads[0]?.0 as usize] = Fact::Unit;
                    Fact::Unit
                }
                Transfer::Disjoint if closed && step.handler => Fact::Unit,
                Transfer::EndTry if closed => Fact::Unit,
                Transfer::Generic(_)
                | Transfer::Disjoint
                | Transfer::EndTry
                | Transfer::CloneByte => {
                    if (scanning || closed) && !matches!(op, Transfer::Generic(_)) {
                        return None;
                    }
                    if row
                        .iter()
                        .enumerate()
                        .any(|(i, fact)| fact.owned() && step.operand(Reg(i as u16)))
                    {
                        let Transfer::Generic(target) = op else {
                            return None;
                        };
                        let args = step.args?;
                        if args.count != 1 || !matches!(row[args.start.0 as usize], Fact::View(_)) {
                            return None;
                        }
                        plan.reader_window =
                            plan.reader_window
                                .max(frame.window.checked_add(borrowed::length(
                                    module,
                                    target,
                                    scans::DEPTH - frame.depth,
                                )?)?);
                        Fact::Int
                    } else if scanning || closed {
                        return None;
                    } else {
                        Fact::Unknown
                    }
                }
                Transfer::Copy
                    if closed
                        && matches!(
                            read(0)?,
                            Fact::Pending | Fact::AppendTo(_) | Fact::OptionalView(_)
                        ) =>
                {
                    return None;
                }
                Transfer::Copy => read(0)?,
                Transfer::Constant(fact) => fact,
                Transfer::Bytes if !scanning && read(0)? == Fact::Input => Fact::View(end),
                Transfer::Length if read(0)? == Fact::Input => Fact::Int,
                // Polymorphic integer handlers can invoke user operators on
                // object inputs. Here both operands are produced by scalar
                // operations, never by a parameter type hint. Boxed i64 is
                // also disjoint from the object dispatch tag.
                Transfer::Arithmetic if read(0)? == Fact::Int && read(1)? == Fact::Int => Fact::Int,
                Transfer::Comparison if read(0)? == Fact::Int && read(1)? == Fact::Int => {
                    Fact::Bool
                }
                Transfer::Unsigned
                    if scanning && read(0)? == Fact::Int && read(1)? == Fact::Int =>
                {
                    Fact::Bool
                }
                // Check both view origins and every range operand on every
                // incoming edge. The interpreter still validates backing,
                // rights, bounds and Byte representation before each read.
                Transfer::ByteSpan(arity)
                    if !scanning
                        && !plan.length_only
                        && module.header.version_minor >= crate::format::BYTES_SPAN_OPS_VERSION
                        && matches!(read(0)?, Fact::View(_))
                        && read(1)? == Fact::Int
                        && read(2)? == Fact::Int
                        && match arity {
                            4 => read(3)? == Fact::Int,
                            6 => {
                                matches!(read(3)?, Fact::View(_))
                                    && read(4)? == Fact::Int
                                    && read(5)? == Fact::Int
                            }
                            _ => false,
                        } =>
                {
                    Fact::Int
                }
                Transfer::Index if matches!(read(0)?, Fact::View(_)) && read(1)? == Fact::Int => {
                    if guarded {
                        Fact::ProjectedByte
                    } else {
                        Fact::Int
                    }
                }
                Transfer::Rethrow if !scanning && plan.arguments.is_some() => continue,
                Transfer::DropText
                    if !scanning && plan.arguments.is_some() && !read(0)?.owned() =>
                {
                    row[step.reads[0]?.0 as usize] = Fact::Unit;
                    Fact::Unit
                }
                Transfer::DropInt if read(0)? == Fact::Int => {
                    row[step.reads[0]?.0 as usize] = Fact::Unit;
                    Fact::Unit
                }
                Transfer::DropView if !scanning => {
                    let Fact::View(site) = read(0)? else {
                        return None;
                    };
                    row[step.reads[0]?.0 as usize] = Fact::Dropped(site);
                    Fact::Unit
                }
                Transfer::Branch
                    if read(0)? == Fact::Bool || plan.arguments.is_some() && !read(0)?.owned() =>
                {
                    Fact::Unit
                }
                Transfer::Return if scanning && read(0)? == frame.output => {
                    returned = true;
                    continue;
                }
                Transfer::Return | Transfer::ReturnUnit if scanning => return None,
                Transfer::Return if closed && read(0)? == plan.closed.as_ref()?.output => continue,
                Transfer::Return | Transfer::ReturnUnit if closed => return None,
                Transfer::Return if (builder || plan.arguments.is_some()) && !read(0)?.owned() => {
                    continue;
                }
                Transfer::Jump => Fact::Unit,
                Transfer::Return if matches!(read(0)?, Fact::Bool | Fact::Int | Fact::Unit) => {
                    continue;
                }
                Transfer::ReturnUnit => continue,
                _ if closed => plan
                    .closed
                    .as_mut()?
                    .transfer(module, f, step, op, end, &mut row)?,
                _ => return None,
            };
            if let Some(dst) = step.writes {
                if output.owned() && cleanup & (1 << dst.0) != 0 {
                    return None;
                }
                // No reuse, including re-execution of an allocation on a
                // back edge. Ordinary scalar loop variables can be reused.
                // A selected method can return Unit into its former argument
                // temporary. The live alias and actual frame must still match.
                let replaces_view = lender
                    && matches!(op, Transfer::Method)
                    && matches!(row[dst.0 as usize], Fact::View(_));
                let clears = plan.length_only
                    && matches!(op, Transfer::Constant(Fact::Unit))
                    && matches!(row[dst.0 as usize], Fact::View(_));
                let refresh = copies & (1 << dst.0) != 0
                    && matches!(op, Transfer::Copy)
                    && matches!(
                        (row[dst.0 as usize], output),
                        (Fact::View(a) | Fact::OptionalView(a), Fact::View(b)) if a == b
                    );
                if !scanning
                    && ((row[dst.0 as usize].owned() && !replaces_view && !clears && !refresh)
                        || matches!(output, Fact::Dropped(_)))
                {
                    return None;
                }
                if !scanning && output.owned() && !plan.slots.contains(&dst) {
                    if plan.slots.len() == MAX_SLOTS || (dst.0 as usize) < f.params.len() {
                        return None;
                    }
                    plan.slots.push(dst);
                }
                row[dst.0 as usize] = if clears { Fact::Cleared } else { output };
            }
            // Exceptional edges revoke ownership. The independent cleanup
            // check above has proved their entire path through rethrow.
            let target = step.target.filter(|_| !(closed && step.handler));
            for next in [target, step.fallthrough.then_some(index + 1)]
                .into_iter()
                .flatten()
            {
                if let Some(old) = &mut rows[next] {
                    let mut changed = false;
                    for (slot, (a, &b)) in old.iter_mut().zip(&row).enumerate() {
                        if *a != b {
                            let merged = if a.owned() || b.owned() {
                                if scanning {
                                    Fact::MaybeView
                                } else if copies & (1 << slot) != 0 {
                                    merge_copy(*a, b)?
                                } else {
                                    return None;
                                }
                            } else {
                                Fact::Unknown
                            };
                            if *a != merged {
                                *a = merged;
                                changed = true;
                            }
                        }
                    }
                    if !changed {
                        continue;
                    }
                } else {
                    rows[next] = Some(row);
                }
                work.push(next);
            }
        }
        if scanning {
            return returned.then_some(());
        }
        if let Some(contract) = &mut plan.closed {
            contract.record_table(&body, &ops, &rows)?;
        }
        if lender && plan.loan.is_none() {
            return None;
        }
        if plan.length_only && plan.reader_window == 0 {
            return None;
        }
        // Without a direct reader, preserve the original CallG-only contract.
        // Direct calls here are disjoint and no method may consume an
        // implicit receiver or obtain the address of its slot.
        if plan.arguments.is_some()
            && plan.reader_depth == 0
            && (!ops.iter().any(|(op, _)| matches!(op, Transfer::Generic(_)))
                || ops.iter().any(|(op, _)| matches!(op, Transfer::Method)))
        {
            return None;
        }
        if (builder || plan.arguments == Some(Reg(0)))
            && let Some(forward) = confined_receiver(&body, &ops, builder)
        {
            plan.confined_receiver = true;
            plan.forwarded_receiver = forward;
        }
        if !closed
            && !builder
            && !lender
            && plan.arguments.is_none()
            && plan.reader_depth == 0
            && !plan.length_only
        {
            plan.scalar = executable::Program::lower(&body, &ops, &rows);
        }
        for ((op, pc), row) in ops.into_iter().zip(rows) {
            if matches!(op, Transfer::Return | Transfer::ReturnUnit)
                && let Some(row) = row
            {
                plan.exits.push((pc, row));
            }
        }
        Some(())
    }
}

// Parameter zero is immutable throughout both kinds of body. The builder
// can only lend it at a dynamically guarded receiver call. A projection
// may copy it once into a fixed argument slot, never into another object.
// The builder graph poisons all exits reachable from a blocked instruction.
fn confined_receiver(body: &Body<'_>, ops: &[(Transfer, u16)], builder: bool) -> Maybe<Maybe<u16>> {
    let root = Reg(0);
    let mut forwarded = None;
    for (step, (op, _)) in body.steps.iter().zip(ops) {
        if matches!(op, Transfer::Blocked) {
            continue;
        }
        if step.writes == Some(root) {
            return None;
        }
        if !step.operand(root) {
            continue;
        }
        match op {
            Transfer::Bytes | Transfer::Length => {}
            Transfer::Method
                if builder
                    && step.receiver == Some(root)
                    && (step.args?.count == 0 || step.args?.start != root) => {}
            Transfer::Copy if !builder && forwarded.is_none() => forwarded = Some(step.writes?),
            _ => return None,
        }
    }
    let Some(alias) = forwarded else {
        return Some(None);
    };
    let mut call = None;
    for (step, (op, end)) in body.steps.iter().zip(ops) {
        if step.operand(alias) {
            if !matches!(op, Transfer::Direct(_))
                || call.is_some()
                || step.args?.count != 5
                || step.args?.start.0.checked_add(2)? != alias.0
            {
                return None;
            }
            call = Some(*end);
        }
    }
    Some(Some(call?))
}
