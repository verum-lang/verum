//! Closure of byte loans under scalar sums, scalar reads and private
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
    owner: TypeId,
    constructors: List<(u32, u32)>,
    calls: List<Edge>,
    appends: List<(FunctionId, u16, Reg, Reg)>,
    cleanups: List<(FunctionId, u16, Reg)>,
}

impl Contract {
    pub(super) fn new(f: &Function) -> Maybe<Self> {
        let owner = match &f.return_type {
            TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => *id,
            _ => return None,
        };
        Some(Self {
            owner,
            constructors: List::new(),
            calls: List::new(),
            appends: List::new(),
            cleanups: List::new(),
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
        }
        Some(result)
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
    ) -> Maybe<()> {
        if f.is_generator
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
            || Step::invalid_witness(&body.steps).is_some()
        {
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
        Some(())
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
    pub fn returns_sum(&self) -> bool {
        self.closed.is_some()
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
