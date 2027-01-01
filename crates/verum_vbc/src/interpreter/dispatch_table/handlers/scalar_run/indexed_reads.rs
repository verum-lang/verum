//! Short indexed regions over the unchanged wire image. Number scalar values
//! (not registers) within a single straight-line entry. A branch to the middle
//! starts with its own PC and its actual inputs, never a predecessor's values.
use super::super::{
    cbgr_helpers,
    list_storage::{DirectList, DirectStores, STORE_LIMIT},
    memory_collections::{DirectRecord, RepeatedReads, direct_record},
};
use super::{
    InterpreterState, POLL_MASK, arithmetic, float_arith,
    float_region::{Continuation, FloatOp},
    inline_int_i64,
};
use crate::{
    bytecode::decode_instruction,
    copy_plan::{self, CopyNode},
    instruction::{ExtendedSubOpcode, Instruction as I, Opcode, Reg},
    interpreter::transient,
    module::{ConstId, Constant, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};
use verum_common::{Heap, List, Maybe};

mod carry;
mod graph;
mod scope;
pub(crate) use graph::ReaderEdge;
pub(in crate::interpreter) use carry::TurnValues;
use carry::{Backedge, Turn};
pub(in crate::interpreter) use graph::{ObserverImage, run_observers};

const STEPS: usize = 32;
const VALUES: usize = 2 * STEPS;
const LISTS: usize = 6;
type Id = u8;
const _: () = assert!(VALUES <= u64::BITS as usize && LISTS <= u8::BITS as usize);

/// A value number consumed as an integer. Its producer must establish the
/// representation before any use, including uses through Mov and CloneTyped.
#[derive(Clone, Copy, PartialEq)]
struct Integer(Id);

impl Integer {
    #[inline]
    fn get(self, values: &[Value; VALUES], private: u64, words: &[i64]) -> i64 {
        let id = usize::from(self.0);
        if private & (1 << id) != 0 {
            words[id]
        } else {
            inline_int_i64(values[id])
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum ValueDef {
    IntegerInput(Reg),
    // Exact i64 wire bits without imposing i64 alignment on every node.
    Literal([u8; 8]),
    IntToFloat(Integer),
    Arithmetic(Opcode, Integer, Integer),
    Field(u8),
    // The memory version changes on every SetE, including through aliases.
    Read(u8, Integer, u8),
    Store(u8, Integer, Id, u8),
    Input(Reg),
    NumericConstant(u32),
    FloatArithmetic(FloatOp),
    FloatTest(Opcode, Id, Id),
    Unit,
    Equal(Integer, Integer, bool),
}

#[derive(Clone, Copy, PartialEq)]
enum Owner {
    Register(Reg),
    Field(Reg, u32),
}

impl Owner {
    fn root(self) -> Reg {
        match self {
            Self::Register(r) | Self::Field(r, _) => r,
        }
    }

    fn record(self, state: &InterpreterState, base: u32) -> Maybe<DirectRecord<'_>> {
        let receiver = state.registers.get(base, self.root());
        // An earlier output could rebind the second receiver via a reference
        // to this frame. Only direct values and one hop to a previous frame
        // survive. direct_record checks the actual generation and lifetime.
        if !receiver.is_regular_ptr()
            && (!cbgr_helpers::is_cbgr_ref(&receiver)
                || cbgr_helpers::decode_cbgr_ref(receiver).0 >= base)
        {
            return None;
        }
        direct_record(state, receiver)
    }
}

/// Checked roots for one immutable evaluation scope. A normal instruction
/// borrows them for one evaluation. A closed, store-free loop can retain the
/// same borrow until its exit image is ready. No entry is cached in the VM.
struct ReadRoots<'a> {
    lists: [Maybe<DirectList<'a>>; LISTS],
    fields: [Value; LISTS],
    sources: [usize; LISTS],
    protected: [usize; LISTS],
    // A closed store may have to protect descriptors from preceding
    // scalar call blocks. Only this block's owners index lists/sources.
    guarded: usize,
}

// A physical cursor may alias a list and may have reusable read receipts.
// A closed producer has no physical cursor. Its old receiver slot contains
// an unrelated value and must not be used to validate a borrow.
enum ReadScope<'a> {
    Physical(Maybe<&'a mut RepeatedReads>),
    Closed,
}

#[derive(Default)]
struct Plan {
    values: List<ValueDef>,
    owners: List<Owner>,
    outputs: List<(Reg, Id)>,
    // Bit i constrains the dynamic result of an indexed or constant-pool
    // read. A move retains the same value number even if its source is killed.
    integer_reads: u64,
    // Block-local arithmetic versions. Never a tagged input or an exit.
    private_integers: u64,
    // Rights are attached to the original operand, before equal owners
    // share storage. Only graph blocks have a proved producer cursor.
    store_owners: u8,
    cursor: Maybe<Reg>,
    stores: u8,
    steps: u8,
    #[cfg(feature = "portable_loops")]
    observed_backedge: bool,
    resume: u32,
    continuation: Maybe<Heap<Continuation>>,
    backedge: Maybe<Heap<Backedge>>,
}

impl Plan {
    // The float region can end at its instruction limit or before another
    // supported scalar operation. Only its actual exit proves a backedge.
    fn linear_exit(&self) -> (u32, &[Reg]) {
        match self.continuation.as_deref() {
            Some(tail) => tail.closed_exit(),
            None => (self.resume, &[]),
        }
    }

    /// Compute loop invariants over value numbers. This is a property of a
    /// particular incoming call edge, not just the byte PC of this read.
    /// The producer can write the cursor's memory. No load is invariant,
    /// even if its address is independent of the induction variable.
    fn invariant_lanes(&self, incoming: [Reg; 4]) -> u64 {
        let written = |reg: Reg| {
            incoming.contains(&reg)
                || self.current(reg).is_some()
                || self.continuation.as_ref().is_some_and(|s| s.writes(reg))
        };
        let mut stable = 0_u64;
        for (id, node) in self.values.iter().enumerate() {
            let invariant = |lane: Id| stable & (1_u64 << lane) != 0;
            let keep = match *node {
                ValueDef::IntegerInput(r) | ValueDef::Input(r) => !written(r),
                ValueDef::Literal(_) | ValueDef::Unit => true,
                ValueDef::IntToFloat(Integer(a)) => invariant(a),
                ValueDef::Arithmetic(_, Integer(a), Integer(b))
                | ValueDef::Equal(Integer(a), Integer(b), _)
                | ValueDef::FloatTest(_, a, b) => invariant(a) && invariant(b),
                ValueDef::FloatArithmetic(op) => op.inputs().all(invariant),
                ValueDef::Read(..)
                | ValueDef::Field(_)
                | ValueDef::Store(..)
                | ValueDef::NumericConstant(_) => false,
            };
            // A private version has no persistent tagged lane. Its consumers
            // must also be recomputed if this plan is entered again.
            if keep && self.private_integers & (1_u64 << id) == 0 {
                stable |= 1_u64 << id;
            }
        }
        stable
    }

    fn intern(&mut self, value: ValueDef) -> Maybe<Id> {
        if let Some(index) = self.values.iter().position(|&existing| existing == value) {
            return Some(index as Id);
        }
        if self.values.len() == VALUES {
            return None;
        }
        let index = self.values.len() as Id;
        self.values.push(value);
        Some(index)
    }

    fn current(&self, reg: Reg) -> Maybe<Id> {
        self.outputs
            .iter()
            .find(|(r, _)| *r == reg)
            .map(|&(_, id)| id)
    }

    fn integer(&mut self, reg: Reg) -> Maybe<Integer> {
        let Some(id) = self.current(reg) else {
            return self.intern(ValueDef::IntegerInput(reg)).map(Integer);
        };
        match self.values[id as usize] {
            // A Mov can introduce a raw input before its first integer use.
            // Read the original entry version even when its slot was rebound.
            ValueDef::Input(source) => {
                return self.intern(ValueDef::IntegerInput(source)).map(Integer);
            }
            ValueDef::Read(..) | ValueDef::NumericConstant(_) => self.integer_reads |= 1u64 << id,
            ValueDef::IntegerInput(_) | ValueDef::Literal(_) | ValueDef::Arithmetic(..) => {}
            _ => return None,
        }
        Some(Integer(id))
    }

    fn float(&mut self, reg: Reg) -> Maybe<Id> {
        match self.current(reg) {
            Some(id) => match self.values[id as usize] {
                ValueDef::Read(..)
                | ValueDef::Input(_)
                | ValueDef::FloatArithmetic(..)
                | ValueDef::IntToFloat(_)
                | ValueDef::NumericConstant(_) => Some(id),
                _ => None,
            },
            None => self.intern(ValueDef::Input(reg)),
        }
    }

    fn owner(&mut self, owner: Owner) -> Maybe<u8> {
        if self.current(owner.root()).is_some() {
            return None;
        }
        if let Some(slot) = self.owners.iter().position(|&r| r == owner) {
            return Some(slot as u8);
        }
        if self.owners.len() == LISTS {
            return None;
        }
        let slot = self.owners.len() as u8;
        self.owners.push(owner);
        Some(slot)
    }

    fn list_operand(&mut self, arr: Reg, carrier: &mut Maybe<(Reg, u8)>) -> Maybe<u8> {
        match carrier.take() {
            Some((pending, owner)) => (pending == arr).then_some(owner),
            None => self.owner(Owner::Register(arr)),
        }
    }

    /// Common SSA builder. Only a closed block has a retirement schedule
    /// and may import a raw register version for a move across a join.
    fn append(
        &mut self,
        op: Opcode,
        inst: I,
        slots: u16,
        carrier: &mut Maybe<(Reg, u8)>,
        drops: Maybe<&mut List<graph::Retirement>>,
    ) -> Maybe<()> {
        let (dst, id) = match inst {
            I::GetF {
                dst,
                obj,
                field_idx,
            } if obj.0 < slots => {
                let owner = self.owner(Owner::Field(obj, field_idx))?;
                *carrier = Some((dst, owner));
                (dst, self.intern(ValueDef::Field(owner))?)
            }
            I::CmpF { dst, a, b, .. } if drops.is_some() && a.0 < slots && b.0 < slots => {
                let left = self.float(a)?;
                let right = self.float(b)?;
                (dst, self.intern(ValueDef::FloatTest(op, left, right))?)
            }
            I::UnaryF { op, dst, src } if src.0 < slots => {
                let input = self.float(src)?;
                (
                    dst,
                    self.intern(ValueDef::FloatArithmetic(FloatOp::Unary(op, input)))?,
                )
            }
            I::BinaryF { dst, a, b, .. } if a.0 < slots && b.0 < slots => {
                let left = self.float(a)?;
                let right = self.float(b)?;
                (
                    dst,
                    self.intern(ValueDef::FloatArithmetic(FloatOp::Binary(op, left, right)))?,
                )
            }
            I::LoadI { dst, value } if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&value) => {
                (dst, self.intern(ValueDef::Literal(value.to_le_bytes()))?)
            }
            I::CvtIF { dst, src } if self.cursor.is_some() && drops.is_some() && src.0 < slots => {
                let input = self.integer(src)?;
                (dst, self.intern(ValueDef::IntToFloat(input))?)
            }
            I::LoadK { dst, const_id } if drops.is_some() => {
                (dst, self.intern(ValueDef::NumericConstant(const_id))?)
            }
            I::BinaryI { dst, a, b, .. }
                if a.0 < slots
                    && b.0 < slots
                    && (op != Opcode::ModI || self.cursor.is_some() && drops.is_some()) =>
            {
                let left = self.integer(a)?;
                let right = self.integer(b)?;
                (dst, self.intern(ValueDef::Arithmetic(op, left, right))?)
            }
            I::GetE { dst, arr, idx } if arr.0 < slots && idx.0 < slots => {
                let owner = self.list_operand(arr, carrier)?;
                let index = self.integer(idx)?;
                let read = self.intern(ValueDef::Read(owner, index, self.stores))?;
                (dst, read)
            }
            I::SetE { arr, idx, value }
                if drops.is_some()
                    && usize::from(self.stores) < STORE_LIMIT
                    && arr.0 < slots
                    && idx.0 < slots
                    && value.0 < slots =>
            {
                let owner = self.list_operand(arr, carrier)?;
                let index = self.integer(idx)?;
                let source = match self.current(value) {
                    Some(id) => id,
                    None => self.intern(ValueDef::Input(value))?,
                };
                self.intern(ValueDef::Store(owner, index, source, self.stores))?;
                self.store_owners |= 1 << owner;
                self.stores += 1;
                self.steps += 1;
                return Some(());
            }
            I::Mov { dst, src } if src.0 < slots => {
                let id = match self.current(src) {
                    Some(id) => id,
                    None if drops.is_some() => self.intern(ValueDef::Input(src))?,
                    None => return None,
                };
                if matches!(self.values[id as usize], ValueDef::Field(_)) {
                    return None;
                }
                (dst, id)
            }
            I::CloneTyped { dst, src, type_ref }
                if matches!(type_ref, TypeRef::Concrete(TypeId::INT | TypeId::FLOAT))
                    && matches!(copy_plan::direct_node(&type_ref), Some(CopyNode::Identity)) =>
            {
                (dst, self.current(src)?)
            }
            I::CmpI { dst, a, b, .. }
                if matches!(op, Opcode::EqI | Opcode::NeI) && a.0 < slots && b.0 < slots =>
            {
                use crate::interpreter::env_flags::{self, Flag};
                if op == Opcode::EqI && env_flags::is_set(Flag::TraceEqRuntime) {
                    return None;
                }
                let left = self.integer(a)?;
                let right = self.integer(b)?;
                (
                    dst,
                    self.intern(ValueDef::Equal(left, right, op == Opcode::NeI))?,
                )
            }
            I::LoadUnit { dst } => (dst, self.intern(ValueDef::Unit)?),
            I::DropTyped { src, type_ref }
                if matches!(type_ref, TypeRef::Concrete(TypeId::INT | TypeId::FLOAT))
                    && crate::drop_plan::has_trivial_cleanup(&type_ref) =>
            {
                drops?.push(graph::Retirement {
                    reg: src,
                    source: self.current(src),
                    float: matches!(type_ref, TypeRef::Concrete(TypeId::FLOAT)),
                });
                (src, self.intern(ValueDef::Unit)?)
            }
            _ => return None,
        };
        // A scalar overwrite changes the value number. Only the GetF
        // itself may write a projected carrier before its GetE or SetE.
        if dst.0 >= slots
            || self.owners.iter().any(|owner| owner.root() == dst)
            || (op != Opcode::GetF && carrier.is_some_and(|(pending, _)| pending == dst))
        {
            return None;
        }
        if let Some((_, old)) = self.outputs.iter_mut().find(|(r, _)| *r == dst) {
            *old = id;
        } else {
            self.outputs.push((dst, id));
        }
        self.steps += 1;
        Some(())
    }

    /// Resolve a single immutable register borrow. Never follow a reference
    /// to this block's outputs or carry a physical slot across an edge.
    fn frame_input<'s>(
        &self,
        state: &'s InterpreterState,
        slot: usize,
        reference: Value,
        scope: &ReadScope<'_>,
    ) -> Maybe<(Value, DirectList<'s>, usize)> {
        let cursor = self.cursor?;
        if self.store_owners & (1 << slot) != 0
            || !state.config.cbgr_enabled
            || !state.registers.direct_access()
            || cbgr_helpers::is_cbgr_ref_mutable(reference)
            || cbgr_helpers::decode_cbgr_ref(reference).1 == cbgr_helpers::CBGR_NO_CHECK_GENERATION
        {
            return None;
        }
        let absolute = cbgr_helpers::live_register_slot(state, reference).ok()??;
        if absolute >= state.reg_base() {
            return None;
        }
        let owner = state.registers.get_absolute(absolute);
        let physical = match scope {
            ReadScope::Physical(_) => Some(state.get_reg(cursor)),
            ReadScope::Closed => None,
        };
        let (list, backing) = DirectList::borrow_frame_input(state, owner, physical)?;
        Some((owner, list, backing))
    }

    /// Preflight is side-effect free. Private integer versions can use all
    /// 64 bits. Values reaching an observable boundary must still be inline:
    /// boxing during speculation would modify the thread's integer table.
    fn evaluate(
        &self,
        state: &InterpreterState,
        values: &mut [Value; VALUES],
        reads: Maybe<&mut RepeatedReads>,
        ready: u64,
        writes: Maybe<&mut DirectStores<'_>>,
    ) -> Maybe<()> {
        self.evaluate_at(state, state.reg_base(), values, reads, ready, writes)
    }

    // A parent preview preloads its scalar inputs and excludes writes and
    // register loans. Resolve the remaining stable read roots at the parent.
    fn evaluate_at(
        &self,
        state: &InterpreterState,
        base: u32,
        values: &mut [Value; VALUES],
        reads: Maybe<&mut RepeatedReads>,
        ready: u64,
        writes: Maybe<&mut DirectStores<'_>>,
    ) -> Maybe<()> {
        let roots = self.read_roots(state, base, ReadScope::Physical(reads))?;
        self.evaluate_bound(
            state,
            scope::Inputs::Frame(base),
            values,
            ready,
            writes,
            &roots,
        )
    }

    fn read_roots<'a>(
        &self,
        state: &'a InterpreterState,
        base: u32,
        mut scope: ReadScope<'_>,
    ) -> Maybe<ReadRoots<'a>> {
        let mut lists = [const { None }; LISTS];
        let mut fields = [Value::unit(); LISTS];
        let mut sources = [0; LISTS];
        // A slot protects its projecting record OR its borrowed backing.
        // fields[] protects the List descriptor in both cases.
        let mut protected = [0; LISTS];
        let mut record: Maybe<(Reg, DirectRecord<'_>)> = None;
        for (slot, &owner) in self.owners.iter().enumerate() {
            let value = match owner {
                Owner::Register(reg) => {
                    let value = state.registers.get(base, reg);
                    if cbgr_helpers::is_cbgr_ref(&value) {
                        if base != state.reg_base() {
                            return None;
                        }
                        // Re-read the referent on each entry even if its
                        // generation is unchanged. Do not cache the loan.
                        let (owner, list, backing) = self.frame_input(state, slot, value, &scope)?;
                        fields[slot] = owner;
                        lists[slot] = Some(list);
                        sources[slot] = slot;
                        protected[slot] = backing;
                        continue;
                    }
                    value
                }
                Owner::Field(reg, field) => {
                    // Reuse the checked record only for the same unmodified
                    // receiver. No borrow escapes this read-only evaluation.
                    if !matches!(&record, Some((root, _)) if *root == reg) {
                        record = Some((reg, owner.record(state, base)?));
                    }
                    let record = &record.as_ref()?.1;
                    protected[slot] = record.address();
                    record.field(field as usize)?
                }
            };
            // Distinct slots may refer to the very same List. Equality of
            // backing addresses alone would not establish equal live lengths.
            let source = fields[..slot].iter().position(|v| v.bits() == value.bits());
            sources[slot] = match source {
                Some(previous) => previous,
                None => {
                    lists[slot] = Some(DirectList::borrow_for_read(
                        state,
                        value,
                        slot,
                        match &mut scope {
                            ReadScope::Physical(reads) => reads.as_deref_mut(),
                            ReadScope::Closed => None,
                        },
                    )?);
                    slot
                }
            };
            fields[slot] = value;
        }
        Some(ReadRoots {
            lists,
            fields,
            sources,
            protected,
            guarded: self.owners.len(),
        })
    }

    fn evaluate_bound(
        &self,
        state: &InterpreterState,
        mut inputs: scope::Inputs<'_, '_>,
        values: &mut [Value; VALUES],
        ready: u64,
        mut writes: Maybe<&mut DirectStores<'_>>,
        roots: &ReadRoots<'_>,
    ) -> Maybe<()> {
        let ReadRoots {
            lists,
            fields,
            sources,
            protected,
            guarded,
        } = roots;
        // Numbering is topological. A private producer and all consumers
        // run in this invocation. Never import an unboxed word through a
        // tagged carry bank or allow it to become part of a rollback image.
        let private = self.private_integers;
        if private & ready != 0 {
            return None;
        }
        let mut scratch;
        let words: &mut [i64] = if private == 0 {
            &mut []
        } else {
            scratch = [0i64; VALUES];
            &mut scratch
        };
        let mut pending = u64::MAX
            .checked_shr((VALUES - self.values.len()) as u32)
            .unwrap_or(0)
            & !ready;
        while pending != 0 {
            let i = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            let value = self.values[i];
            let integer = |operand: Integer| operand.get(values, private, words);
            values[i] = match value {
                ValueDef::IntegerInput(reg) => inputs.read(state, reg, true)?,
                ValueDef::Field(owner) => fields[owner as usize],
                ValueDef::Input(reg) => inputs.read(state, reg, false)?,
                ValueDef::NumericConstant(id) => {
                    // A cached value or a non-immediate literal belongs to
                    // load_constant. Speculation must not populate that cache
                    // or issue a boxed handle before the block commits.
                    if matches!(state.literal_cache.get(id as usize), Some(Some(_))) {
                        return None;
                    }
                    match state.module.get_constant(ConstId(id))? {
                        Constant::Int(n) if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(n) => {
                            Value::from_i64(*n)
                        }
                        Constant::Float(n)
                            if self.integer_reads & (1u64 << i) == 0 && n.is_finite() =>
                        {
                            Value::from_f64(*n)
                        }
                        _ => return None,
                    }
                }
                ValueDef::Unit => Value::unit(),
                ValueDef::Equal(a, b, negate) => {
                    Value::from_bool((integer(a) == integer(b)) ^ negate)
                }
                ValueDef::FloatTest(op, a, b) => {
                    let a = float_arith::direct_operand(values[usize::from(a)])?;
                    let b = float_arith::direct_operand(values[usize::from(b)])?;
                    Value::from_bool(match op {
                        Opcode::EqF => a == b,
                        Opcode::NeF => a != b,
                        Opcode::LtF => a < b,
                        Opcode::LeF => a <= b,
                        Opcode::GtF => a > b,
                        Opcode::GeF => a >= b,
                        _ => return None,
                    })
                }
                ValueDef::FloatArithmetic(op) => Value::from_f64(
                    op.evaluate(|id| float_arith::direct_operand(values[usize::from(id)]))?,
                ),
                ValueDef::Literal(v) => Value::from_i64(i64::from_le_bytes(v)),
                ValueDef::IntToFloat(a) => super::integer_to_float(integer(a)),
                ValueDef::Arithmetic(op, a, b) => {
                    let n = arithmetic(op, integer(a), integer(b))?;
                    if private & (1 << i) != 0 {
                        words[i] = n;
                        continue;
                    }
                    if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n) {
                        return None;
                    }
                    Value::from_i64(n)
                }
                ValueDef::Read(owner, idx, _) => {
                    let list = lists[sources[owner as usize]].as_ref()?;
                    let index = integer(idx);
                    let value = match writes.as_deref() {
                        Some(batch) => batch.read(list, index)?,
                        None => list.get(index)?,
                    };
                    if !value.is_inline_int()
                        && (self.integer_reads & (1u64 << i) != 0 || !value.is_float())
                    {
                        return None;
                    }
                    value
                }
                ValueDef::Store(owner, idx, source, _) => {
                    let slot = usize::from(owner);
                    if let Owner::Field(root, _) = self.owners[slot] {
                        // direct_record checked the live generation. A
                        // projected store additionally needs write authority.
                        cbgr_helpers::require_reference_write(state, state.get_reg(root)).ok()?;
                    }
                    writes.as_deref_mut()?.stage(
                        fields[slot],
                        integer(idx),
                        values[usize::from(source)],
                        &fields[..*guarded],
                        &protected[..*guarded],
                    )?;
                    Value::unit()
                }
            }
        }
        Some(())
    }
}

/// Cheap filter for short GetF followed by indexing, with or without
/// integer index computation. Decline ordinary field pairs
/// before probing the plan cache. A false positive only reaches prepare.
#[inline]
pub(super) fn field_candidate(code: &[u8], pc: usize) -> bool {
    matches!(
        code[pc..].get(4).and_then(|&b| Opcode::from_byte(b)),
        Some(Opcode::GetE | Opcode::LoadI | Opcode::AddI | Opcode::SubI | Opcode::MulI)
    )
}

#[cold]
fn prepare(code: &[u8], start: usize, slots: u16) -> Maybe<Plan> {
    let mut plan = Plan::default();
    let mut pc = start;
    let mut reads = 0;
    let projected = code.get(start) == Some(&(Opcode::GetF as u8));
    let mut carrier = None;
    let mut mixed = false;
    while usize::from(plan.steps) < STEPS && pc < code.len() {
        let op = Opcode::from_byte(code[pc])?;
        // A field projection opens a single List read. Between reads we
        // may consume prior versions, but never rewrite a pending carrier.
        match op {
            Opcode::GetF if projected && carrier.is_none() => {}
            Opcode::LoadI | Opcode::AddI | Opcode::SubI | Opcode::MulI | Opcode::GetE
                if !projected || carrier.is_some() => {}
            Opcode::AddF
            | Opcode::SubF
            | Opcode::MulF
            | Opcode::DivF
            | Opcode::NegF
            | Opcode::AbsF
                if projected && carrier.is_none() => {}
            Opcode::Mov if !projected || mixed && carrier.is_none() => {}
            Opcode::Jmp if mixed && carrier.is_none() => {
                pc += 1;
                let delta = crate::bytecode::decode_branch_offset(code, &mut pc).ok()?;
                pc = pc.checked_add_signed(delta as isize)?;
                if pc > code.len() {
                    return None;
                }
                plan.steps += 1;
                break;
            }
            Opcode::Extended
                if !projected
                    && code.get(pc + 1) == Some(&(ExtendedSubOpcode::CloneTyped as u8)) =>
            {
                // Do not invoke the general decoder on nested type operands.
                let mut at = pc + 2;
                crate::encoding::decode_reg(code, &mut at).ok()?;
                crate::encoding::decode_reg(code, &mut at).ok()?;
                if *code.get(at)? != crate::bytecode::CONCRETE_TYPE_TAG {
                    return None;
                }
            }
            _ => break,
        }
        let before = pc;
        let inst = decode_instruction(code, &mut pc).ok()?;
        if matches!(inst, I::BinaryF { .. } | I::UnaryF { .. }) {
            // Keep a lone consumer at its own PC. Growing a guarded
            // transaction for one instruction adds a new failure point
            // without avoiding an intervening dispatch.
            if !mixed
                && !matches!(
                    code.get(pc).and_then(|&byte| Opcode::from_byte(byte)),
                    Some(
                        Opcode::GetF
                            | Opcode::AddF
                            | Opcode::SubF
                            | Opcode::MulF
                            | Opcode::DivF
                            | Opcode::NegF
                            | Opcode::AbsF
                            | Opcode::Mov
                            | Opcode::Jmp
                    )
                )
            {
                // The wire decoder may have consumed multi-byte registers.
                pc = before;
                break;
            }
            mixed = true;
        }
        reads += usize::from(op == Opcode::GetE);
        plan.append(op, inst, slots, &mut carrier, None)?;
    }
    if carrier.is_some() || reads < 2 || (!mixed && reads <= plan.owners.len()) {
        return None;
    }
    plan.resume = pc.try_into().ok()?;
    if !mixed {
        plan.continuation =
            Continuation::link::<VALUES>(code, pc, slots, &mut plan.outputs, plan.values.len());
    }
    Some(plan)
}

// Keyed by verified image (transient::Sites), function and actual byte PC.
// Collisions decline without repeated analysis or displacing a hot plan.
#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    // Scratch space belongs to this VM. No definition is live between
    // batches. Only TurnValues can authorize a read from a previous turn.
    spare: Maybe<Heap<[[Value; VALUES]; 2]>>,
    sites: List<Maybe<(FunctionId, usize, Maybe<Plan>)>>,
    // Append-only, at most one per admitted return proof. ProjectionEdge
    // owns its index, and Sites::admit resets both tables together.
    graphs: List<graph::Flow>,
    // Optional second graph of a physical observer. Keep all 256 slots of
    // the ordinary table available even if every observer has a closed route.
    method_graphs: List<graph::Flow>,
}

#[derive(Clone, Copy)]
enum ProjectionGraph {
    Ordinary(u8),
    Methods(u8),
}

/// A caller's first use of the private result. The edge carries neither the
/// payload nor any receiver address. Read slots never move or get recycled
/// independently of the return proofs in this image.
#[derive(Clone, Copy)]
pub(in crate::interpreter) struct ProjectionEdge {
    dst: Reg,
    next: u32,
    reads: Maybe<u8>,
    graph: Maybe<ProjectionGraph>,
    invariant: u64,
    linked: bool,
}

impl Cache {
    fn projection_move(
        module: &VbcModule,
        caller: FunctionId,
        end: u32,
        output: Reg,
    ) -> Maybe<(&[u8], usize, u16, Reg)> {
        let f = module.get_function(caller)?;
        let start = f.bytecode_offset as usize;
        let code = module
            .bytecode
            .get(start..start.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = end as usize;
        if *code.get(pc)? != Opcode::Mov as u8 {
            return None;
        }
        let I::Mov { dst, src } = decode_instruction(code, &mut pc).ok()? else {
            return None;
        };
        if src != output || dst.0 >= f.register_count || src.0 >= f.register_count {
            return None;
        }
        Some((code, pc, f.register_count, dst))
    }

    /// The live observer already owns its slot. Validate its optional
    /// whole-cycle graph privately, with no linear prefix or fallback.
    #[cold]
    pub(in crate::interpreter) fn link_method_projection(
        &mut self,
        module: &VbcModule,
        caller: FunctionId,
        end: u32,
        [result, condition, output]: [Reg; 3],
        cycle: transient::MethodCycle,
    ) -> Maybe<ProjectionEdge> {
        let index = u8::try_from(self.method_graphs.len()).ok()?;
        let (code, pc, slots, dst) = Self::projection_move(module, caller, end, output)?;
        let next = pc.try_into().ok()?;
        let incoming = [result, condition, output, dst];
        if incoming.contains(&cycle.scope.receiver) {
            return None;
        }
        let mut flow = graph::Flow::link(code, pc, slots, cycle.scope)?;
        flow.bind_projection(caller, incoming, slots, Some((cycle.resumes, cycle.skip_edge)))?;
        self.method_graphs.push(flow);
        Some(ProjectionEdge {
            dst,
            next,
            graph: Some(ProjectionGraph::Methods(index)),
            reads: None,
            linked: false,
            invariant: 0,
        })
    }

    /// Link once, while proving the actual consumer. An entry into the same
    /// code from any other predecessor still reads ordinary register values.
    #[cold]
    pub(in crate::interpreter) fn link_projection(
        &mut self,
        module: &VbcModule,
        caller: FunctionId,
        end: u32,
        output: Reg,
        [result, condition]: [Reg; 2],
        cycle: Maybe<transient::Cycle>,
    ) -> Maybe<ProjectionEdge> {
        let (code, pc, slots, dst) = Self::projection_move(module, caller, end, output)?;
        let reads = match code.get(pc).and_then(|&b| Opcode::from_byte(b)) {
            Some(Opcode::LoadI | Opcode::GetF) => self
                .find(caller, code, pc, slots)
                .and_then(|slot| u8::try_from(slot).ok()),
            _ => None,
        };
        let incoming = [result, condition, output, dst];
        let graph = cycle.and_then(|scope| {
            let linear = reads.and_then(|i| self.sites[i as usize].as_ref()?.2.as_ref());
            if incoming.contains(&scope.receiver)
                || linear.is_some_and(|p| p.linear_exit().0 as usize == scope.header)
            {
                return None;
            }
            let i = u8::try_from(self.graphs.len()).ok()?;
            let mut flow = graph::Flow::link(code, pc, slots, scope)?;
            flow.bind_projection(caller, incoming, slots, None)?;
            // Keep an existing float suffix if its replacement could lose
            // register coverage or needs a dynamic call before the backedge.
            if linear.is_some_and(|p| p.continuation.is_some()) && !flow.covers_linear_tail() {
                return None;
            }
            self.graphs.push(flow);
            Some(ProjectionGraph::Ordinary(i))
        });
        let reads = reads.filter(|_| graph.is_none());
        let linked = reads
            .and_then(|i| self.sites[i as usize].as_mut()?.2.as_mut())
            .is_some_and(|p| {
                if p.backedge.is_none() {
                    p.backedge = Backedge::link(p, incoming).map(Heap::new);
                }
                p.backedge.as_ref().is_some_and(|e| e.incoming == incoming)
            });
        Some(ProjectionEdge {
            linked,
            graph,
            dst,
            next: pc.try_into().ok()?,
            reads,
            invariant: reads
                .and_then(|i| self.sites[i as usize].as_ref()?.2.as_ref())
                .map_or(0, |p| match p.backedge.as_deref() {
                    Some(edge) if linked => edge.invariant,
                    _ => p.invariant_lanes(incoming),
                }),
        })
    }

    fn find(&mut self, id: FunctionId, code: &[u8], pc: usize, slots: u16) -> Maybe<usize> {
        const N: usize = 64;
        // Field accesses include many unrelated negative sites. Keep them
        // out of the direct-list set and bound both work and memory.
        let (base, probes) = if code.get(pc) == Some(&(Opcode::GetF as u8)) {
            (N, 4)
        } else {
            (0, 1)
        };
        if self.sites.len() < base + N {
            self.sites.resize_with(base + N, || None);
        }
        let hash = (id.0 as usize).wrapping_mul(31) ^ pc ^ (pc >> 6);
        for displacement in 0..probes {
            let slot = base + (hash.wrapping_add(displacement) & (N - 1));
            let (key, start, plan) =
                self.sites[slot].get_or_insert_with(|| (id, pc, prepare(code, pc, slots)));
            if *key == id && *start == pc {
                return plan.as_ref().map(|_| slot);
            }
        }
        None
    }
}

impl ProjectionEdge {
    pub(in crate::interpreter) fn paths(
        self,
        state: &InterpreterState,
        header: u32,
        receiver: Reg,
    ) -> Maybe<Maybe<[u16; 2]>> {
        let index = match self.graph {
            Some(ProjectionGraph::Ordinary(index)) => index,
            Some(ProjectionGraph::Methods(_)) => return None,
            None => return Some(None),
        };
        let flow = state
            .transient
            .indexed_reads
            .graphs
            .get(usize::from(index))?;
        flow.paths(header, receiver).map(Some)
    }

    /// Only after a committed private return. Its guards cover both frames,
    /// recording modes, tracing, and the projection, but no later instruction.
    /// Publish each affordable prefix before trying the next. In particular,
    /// a failed read resumes at the read region, never at the cursor update.
    #[inline]
    pub(in super::super) fn resume(
        self,
        state: &mut InterpreterState,
        value: Value,
        reads: Maybe<(&mut RepeatedReads, &mut TurnValues)>,
    ) {
        if matches!(self.graph, Some(ProjectionGraph::Methods(_))) {
            return;
        }
        let count = state.global_instruction_count;
        let Some(after) = count.checked_add(1) else {
            return;
        };
        // A private loan polls before the producer store and again before
        // publishing its indexed reads. The Mov in between can itself be
        // the poll instruction. Keep the physical return in its old window.
        if (state.config.max_instructions != 0 && after > state.config.max_instructions)
            || (count & POLL_MASK == POLL_MASK
                && (reads.is_none() || !super::may_publish(state, count, after)))
        {
            return;
        }
        let base = state.reg_base();
        state.registers.set(base, self.dst, value);
        state.set_pc(self.next);
        state.global_instruction_count = after;
        if state.config.typed_copy_limits.max_work == 0 {
            return;
        }
        if let Some(ProjectionGraph::Ordinary(index)) = self.graph {
            let sources = reads.map(|(sources, bank)| {
                bank.flush(state);
                sources
            });
            graph::run(state, base, index, sources);
        } else if let Some(slot) = self.reads {
            // The move above was the only charged instruction in this prefix.
            if let Some((sources, bank)) = reads {
                bank.run(state, base, slot, sources, self.invariant, self.linked);
            } else {
                let _ = execute_once(state, base, usize::from(slot), 1);
            }
        }
    }
}

#[inline]
pub(super) fn run(state: &mut InterpreterState, code: &[u8], pc: usize, prefix: u64) -> bool {
    execute(state, code, pc, prefix).is_some()
}

fn execute(state: &mut InterpreterState, code: &[u8], pc: usize, prefix: u64) -> Maybe<()> {
    let frame = state.call_stack.current()?;
    let id = frame.function;
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || prefix >= super::WIDTH
        || state.config.trace_enabled
        || state.config.count_instructions
        || state.config.typed_copy_limits.max_work == 0
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
    {
        return None;
    }
    let f = state.module.get_function(id)?;
    let start = f.bytecode_offset as usize;
    if frame.reg_count != f.register_count
        || !std::ptr::eq(
            code,
            state
                .module
                .bytecode
                .get(start..start.checked_add(f.bytecode_length as usize)?)?,
        )
    {
        return None;
    }
    let base = frame.reg_base;
    let slot = state
        .transient
        .indexed_reads
        .find(id, code, pc, frame.reg_count)?;
    execute_once(state, base, slot, prefix)?;
    // A mixed read can publish its own closing jump. In that case the
    // ordinary scalar jump never gets a chance to discover the loop.
    // Observe only a committed return to this site or an earlier PC.
    #[cfg(feature = "portable_loops")]
    if state.pc() as usize <= pc
        && let Some((_, _, Some(plan))) = &mut state.transient.indexed_reads.sites[slot]
        && !plan.observed_backedge
    {
        plan.observed_backedge = true;
        super::super::portable::discover(state, id);
    }
    Some(())
}

fn execute_once(state: &mut InterpreterState, base: u32, slot: usize, prefix: u64) -> Maybe<()> {
    execute_slot(
        state,
        base,
        slot,
        prefix,
        None,
        &mut [Value::unit(); VALUES],
        Turn::default(),
    )
    .map(|_| ())
}

fn execute_slot(
    state: &mut InterpreterState,
    base: u32,
    slot: usize,
    prefix: u64,
    reads: Maybe<&mut RepeatedReads>,
    values: &mut [Value; VALUES],
    turn: Turn<'_>,
) -> Maybe<bool> {
    let plan = state.transient.indexed_reads.sites[slot]
        .as_ref()?
        .2
        .as_ref()?;
    // Dispatch or a linked projection charged the first opcode. Check
    // exact fuel before evaluation and poll before publishing each exit.
    let extra = prefix + u64::from(plan.steps) - 1;
    let count = state.global_instruction_count;
    let end = count.checked_add(extra)?;
    if state.config.max_instructions != 0 && end > state.config.max_instructions {
        return None;
    }

    plan.evaluate(state, values, reads, turn.ready, None)?;
    // No live storage borrows or fallible operations remain. In this mode
    // plain register writes have no observer, generation change, or AD hook.
    let mut unlink = false;
    if let Some(edge) = plan.continuation.as_deref()
        && let Some(after) = end.checked_add(edge.steps())
        && (state.config.max_instructions == 0 || after <= state.config.max_instructions)
    {
        if edge
            .evaluate(&state.registers, base, values, turn.ready)
            .is_some()
        {
            if super::may_publish(state, count, after) {
                let resume = if turn.hold {
                    plan.hold(&mut state.registers, base, values)
                } else {
                    edge.publish(&mut state.registers, base, values, &plan.outputs)
                };
                state.global_instruction_count = after;
                state.set_pc(resume);
                #[cfg(feature = "dispatch_samples")]
                crate::interpreter::samples::region("indexed_reads_float");
                return Some(turn.hold);
            }
        } else {
            // Only a dynamic operand miss invalidates the continuation.
            unlink = true;
        }
    }
    // A refused suffix leaves every prefix lane intact. Publish the
    // prefix alone if its own poll and fuel still permit it.
    if !super::may_publish(state, count, end) {
        return None;
    }
    let held = turn.hold && plan.continuation.is_none();
    if held {
        plan.hold(&mut state.registers, base, values);
    } else {
        // The suffix could not commit. Recover the previous complete
        // turn before overlaying the already paid indexed prefix.
        if let Some(last) = turn.previous {
            plan.backedge.as_ref().expect("linked recovery").restore(
                &mut state.registers,
                base,
                last,
            );
        }
        for &(dst, value) in &plan.outputs {
            state.registers.set(base, dst, values[value as usize]);
        }
    }
    let resume = plan.resume;
    if unlink && let Some((_, _, Some(entry))) = &mut state.transient.indexed_reads.sites[slot] {
        entry.continuation = None;
    }
    state.global_instruction_count = end;
    state.set_pc(resume);
    #[cfg(feature = "dispatch_samples")]
    crate::interpreter::samples::region(if unlink {
        "indexed_reads_unlink"
    } else {
        "indexed_reads"
    });
    Some(held)
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/indexed_reads.rs"]
mod tests;

#[cfg(test)]
#[path = "../../../../../tests/interpreter/indexed_borrow.rs"]
mod indexed_borrow;
