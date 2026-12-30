//! Closure of byte loans under scalar sums, integer returns and private
//! integer tables. Only the normal frame exit may retire the descriptors.
//! The body of every direct reader must independently prove its return
//! fact. The VM must also witness the selected frames and actual appends.
use super::super::{Function, Step, decode_instruction};
use super::{
    Body, Fact, FunctionId, I, List, Maybe, Reg, Row, Transfer, TypeId, TypeRef, VbcModule,
    ViewPlan, scans,
};
use crate::instruction::RegRange;
use verum_common::well_known_types::WellKnownType;

type Edge = (u16, FunctionId, RegRange, Reg);

pub(super) struct Contract {
    pub(super) output: Fact,
    owner: TypeId,
    constructors: List<(u32, u32)>,
    calls: List<Edge>,
    appends: List<(FunctionId, u16, Reg, Reg)>,
    cleanups: List<(FunctionId, u16, Reg)>,
    published: List<(u16, Reg)>,
    shared_slots: Maybe<u64>,
}

impl Contract {
    pub(super) fn new(f: &Function, output: Fact) -> Maybe<Self> {
        let owner = match &f.return_type {
            TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => *id,
            _ => return None,
        };
        Some(Self {
            output,
            owner,
            constructors: List::new(),
            calls: List::new(),
            appends: List::new(),
            cleanups: List::new(),
            published: List::new(),
            shared_slots: None,
        })
    }

    pub(super) fn call(
        &mut self,
        module: &VbcModule,
        f: &Function,
        step: &Step,
        end: u16,
    ) -> Maybe<Fact> {
        let result = match &f.return_type {
            TypeRef::Concrete(TypeId::INT) => Fact::Int,
            TypeRef::Instantiated { base, args }
                if module.is_list_declaration(*base)
                    && matches!(args.as_slice(), [TypeRef::Concrete(TypeId::INT)]) =>
            {
                Fact::Table
            }
            _ => return None,
        };
        let edge = (end, f.id, step.args?, step.writes?);
        if !self.calls.contains(&edge) {
            self.calls.push(edge);
            if result == Fact::Table {
                self.published.push((end, step.writes?));
            }
        }
        Some(result)
    }

    // Optional stronger proof for retiring a borrowed table itself.
    // A shared address may be copied into a direct reader's arguments.
    // Every such reader has the same closed proof, with a SharedTable
    // input usable only for indexed integer reads. Its frame selection
    // and the owner's eventual detach are separate dynamic obligations.
    fn shared_table(
        &self,
        body: &Body<'_>,
        ops: &[(Transfer, u16)],
        rows: &[Maybe<Row>],
    ) -> Maybe<u64> {
        let &[(publish, dst)] = self.published.as_slice() else {
            return None;
        };
        let start = body.index(usize::from(publish))?;
        let mut slots = 1u64 << dst.0;
        let mut drops = List::new();
        let mut shared = false;
        body.walk_edges(start, false, None, |step| {
            let i = body.index(step.pc)?;
            let row = rows.get(i)?.as_ref()?;
            // Includes a second execution of the original publisher, even
            // through a backedge. No new loan may replace a revoked one.
            if step.writes == Some(dst)
                || step
                    .reads
                    .iter()
                    .flatten()
                    .any(|r| row[usize::from(r.0)] == Fact::Unknown)
            {
                return None;
            }
            match ops[i].0 {
                Transfer::Bytes | Transfer::Generic(_) | Transfer::Method => return None,
                Transfer::Direct(_) => {
                    let args = step.args?;
                    let first = usize::from(args.start.0);
                    if !row
                        .get(first..first + usize::from(args.count))?
                        .contains(&Fact::SharedTable)
                    {
                        return None;
                    }
                    shared = true;
                }
                Transfer::DropAggregate(_) => {
                    let src = step.reads[0]?;
                    if row[usize::from(src.0)] != Fact::Table {
                        return None;
                    }
                    drops.push(i);
                }
                Transfer::BorrowTable | Transfer::Copy => {
                    let src = step.reads[0]?;
                    if matches!(row[usize::from(src.0)], Fact::Table | Fact::SharedTable) {
                        slots |= 1u64 << step.writes?.0;
                    }
                }
                _ => {}
            }
            Some(true)
        })?;
        if !shared || drops.is_empty() {
            return None;
        }
        // The regular proof forgets killed facts. Keep the entire union
        // of owner and address slots here, including dead copies at joins.
        // A rethrow handler may repeat the typed drop of its cleared slot.
        let binding = body.steps[drops[0]].reads[0]?;
        let inside = |r: Reg| slots & (1u64 << r.0) != 0;
        body.walk_from(drops, true, None, |step| {
            if step.args.is_some() || step.writes.is_some_and(inside) {
                return None;
            }
            if step.reads.iter().flatten().copied().any(inside)
                && !(matches!(ops[body.index(step.pc)?].0, Transfer::DropAggregate(_))
                    && step.reads[0] == Some(binding))
            {
                return None;
            }
            Some(true)
        })?;
        Some(slots)
    }

    pub(super) fn record_table(
        &mut self,
        body: &Body<'_>,
        ops: &[(Transfer, u16)],
        rows: &[Maybe<Row>],
    ) -> Maybe<()> {
        self.shared_slots = self.shared_table(body, ops, rows);
        // The integer extension is strictly a shared-table contract. Reuse,
        // a second publisher or a late loan must deny it in its entirety.
        (self.output != Fact::Int || self.shared_slots.is_some()).then_some(())
    }

    // A slot borrowed as a table must never subsequently hold a view.
    // Restrict the addressable binding to a single initialization outside
    // loops. All mutable loans stay in a reader and terminate at one append.
    pub(super) fn prepare(
        &self,
        module: &VbcModule,
        f: &Function,
        body: &Body<'_>,
        ops: &[(Transfer, u16)],
        frame: scans::Frame,
    ) -> Maybe<usize> {
        if f.is_generator
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
            || Step::invalid_witness(&body.steps).is_some()
        {
            return None;
        }
        // An integer consumer can reject an input before issuing any
        // descriptor. Prove a unique entry to the checked region, including
        // cold branches and handlers. No callee inherits this exception.
        let start = if self.output == Fact::Int && frame.depth == 0 {
            ops.iter()
                .position(|(op, _)| matches!(op, Transfer::Bytes))?
        } else {
            0
        };
        // An overloaded operator on an unproven operand may borrow its
        // source. Permit it only on an early-return arm which cannot reach
        // the acquisition. The prefix has only forward edges.
        let mut issues = [false; super::MAX_STEPS];
        issues[start] = true;
        for i in (0..start).rev() {
            let step = &body.steps[i];
            if step.target.is_some_and(|to| to <= i || to > start) {
                return None;
            }
            issues[i] =
                (step.fallthrough && issues[i + 1]) || step.target.is_some_and(|to| issues[to]);
        }
        if !issues[0] {
            return None;
        }
        let mut addressed = 0u64;
        let mut written = 0u64;
        let mut reused = 0u64;
        let mut middle = [false; super::MAX_STEPS];
        for (i, step) in body.steps.iter().enumerate() {
            if let Some(dst) = step.writes {
                if usize::from(dst.0) < f.params.len() {
                    return None;
                }
                let bit = 1u64 << dst.0;
                reused |= written & bit;
                written |= bit;
            }
            if i < start {
                // A method can expose the receiver's *slot*. Only parameters
                // can be receivers here and are never written. No witness,
                // address creation, handler or transfer into the middle.
                match ops[i].0 {
                    Transfer::Method
                        if step.plain_method
                            && usize::from(step.receiver?.0) < f.params.len()
                            && step.args?.count == 0
                            && usize::from(step.args?.start.0) < f.params.len() => {}
                    Transfer::Comparison | Transfer::Arithmetic if !issues[i] => {}
                    Transfer::Constant(_)
                    | Transfer::Copy
                    | Transfer::Jump
                    | Transfer::Branch
                    | Transfer::Return => {}
                    _ => return None,
                }
                continue;
            }
            if step.target.is_some_and(|to| to < start) {
                return None;
            }
            if let Some(src) = step.borrow {
                addressed |= 1u64 << src.0;
            }
            match ops[i].0 {
                Transfer::Mutable => {
                    if frame.output != Fact::Table {
                        return None;
                    }
                    let mut next = i + 1;
                    if matches!(ops.get(next)?.0, Transfer::Witness) {
                        middle[next] = true;
                        next += 1;
                    }
                    let append = body.steps.get(next)?;
                    let mut pc = append.pc;
                    let I::CallM {
                        method_id, args, ..
                    } = decode_instruction(body.wire, &mut pc).ok()?
                    else {
                        return None;
                    };
                    if append.receiver != step.writes
                        || args.count != 1
                        || !crate::intrinsics::registry::appends_owned_element(
                            WellKnownType::List,
                            module
                                .get_string(crate::types::StringId(method_id))?
                                .rsplit('.')
                                .next()?,
                            usize::from(args.count),
                        )
                    {
                        return None;
                    }
                    middle[next] = true;
                }
                Transfer::Witness | Transfer::Method if !middle[i] => return None,
                Transfer::Direct(_) if frame.depth != 0 => return None,
                Transfer::Table if frame.output != Fact::Table => return None,
                Transfer::DropAggregate(id)
                    if !module.is_list_declaration(id) && id != self.owner =>
                {
                    return None;
                }
                _ => {}
            }
        }
        if addressed & reused != 0
            || body
                .steps
                .iter()
                .any(|s| s.target.is_some_and(|i| middle[i]))
        {
            return None;
        }
        Some(start)
    }

    pub(super) fn transfer(
        &mut self,
        module: &VbcModule,
        f: &Function,
        step: &Step,
        op: Transfer,
        end: u16,
        row: &mut Row,
    ) -> Maybe<Fact> {
        let source = |n: usize| step.reads[n].map(|r| usize::from(r.0));
        match op {
            Transfer::MakeSum(owner, tag, arity) if owner == self.owner && arity <= 1 => {
                if !self.constructors.contains(&(tag, arity)) {
                    self.constructors.push((tag, arity));
                }
                Some(if arity == 0 {
                    Fact::ScalarSum
                } else {
                    Fact::Pending
                })
            }
            Transfer::FillSum
                if row[source(0)?] == Fact::Pending && row[source(1)?] == Fact::Int =>
            {
                row[source(0)?] = Fact::ScalarSum;
                Some(Fact::Unit)
            }
            Transfer::CloneInt | Transfer::Unary if row[source(0)?] == Fact::Int => Some(Fact::Int),
            Transfer::Table => Some(Fact::Table),
            Transfer::Mutable if row[source(0)?] == Fact::Table => {
                Some(Fact::AppendTo(step.borrow?))
            }
            Transfer::BorrowTable if row[source(0)?] == Fact::Table => Some(Fact::SharedTable),
            Transfer::Witness => Some(Fact::Unit),
            Transfer::Method => {
                let Fact::AppendTo(origin) = row[source(0)?] else {
                    return None;
                };
                let args = step.args?;
                if args.count != 1
                    || row[usize::from(args.start.0)] != Fact::Int
                    || row[usize::from(origin.0)] != Fact::Table
                {
                    return None;
                }
                let edge = (f.id, end, origin, args.start);
                if !self.appends.contains(&edge) {
                    self.appends.push(edge);
                }
                row[source(0)?] = Fact::Unknown;
                Some(Fact::Unit)
            }
            Transfer::Index
                if matches!(row[source(0)?], Fact::Table | Fact::SharedTable)
                    && row[source(1)?] == Fact::Int =>
            {
                Some(Fact::Int)
            }
            Transfer::DropAggregate(owner) => {
                let src = source(0)?;
                match row[src] {
                    Fact::Table if module.is_list_declaration(owner) => {
                        let edge = (f.id, end, step.reads[0]?);
                        if !self.cleanups.contains(&edge) {
                            self.cleanups.push(edge);
                        }
                        // The alias group cannot seed an integer read after
                        // destruction, even through a former shared loan.
                        for fact in row.iter_mut() {
                            if matches!(fact, Fact::Table | Fact::SharedTable | Fact::AppendTo(_)) {
                                *fact = Fact::Unknown;
                            }
                        }
                    }
                    Fact::ScalarSum if owner == self.owner => {}
                    _ => return None,
                }
                row[src] = Fact::Unit;
                Some(Fact::Unit)
            }
            _ => None,
        }
    }
}

impl ViewPlan {
    pub fn issued_table(&self, pc: u32, dst: Reg) -> Maybe<u64> {
        let contract = self.closed.as_ref()?;
        let &[(publish, output)] = contract.published.as_slice() else {
            return None;
        };
        (u32::from(publish) == pc && dst == output).then_some(contract.shared_slots?)
    }

    pub fn closes_readers(&self) -> bool {
        self.closed.is_some()
    }

    pub fn returns_integer(&self) -> bool {
        self.closed.as_ref().is_some_and(|c| c.output == Fact::Int)
    }

    pub fn accepts_sum(&self, owner: TypeId, tag: u32, arity: u32) -> bool {
        self.closed
            .as_ref()
            .is_some_and(|c| c.owner == owner && c.constructors.contains(&(tag, arity)))
    }

    pub fn accepts_reader(&self, resume: u32, id: FunctionId, args: RegRange, dst: Reg) -> bool {
        self.closed.as_ref().is_some_and(|c| {
            u16::try_from(resume).is_ok_and(|end| c.calls.contains(&(end, id, args, dst)))
        })
    }

    pub fn accepts_cleanup(&self, id: FunctionId, pc: u32, src: Reg) -> bool {
        self.closed.as_ref().is_some_and(|c| {
            u16::try_from(pc).is_ok_and(|end| c.cleanups.contains(&(id, end, src)))
        })
    }

    pub fn append_slots(&self, id: FunctionId, pc: u32) -> Maybe<(Reg, Reg)> {
        self.closed
            .as_ref()?
            .appends
            .iter()
            .find_map(|&(f, end, owner, arg)| {
                (f == id && u32::from(end) == pc).then_some((owner, arg))
            })
    }
}
