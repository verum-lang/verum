//! Finite native representation analysis, using actual selected-call receipts.
//!
//! A projection is symbolic until an exact caller supplies the aggregate fact.
//! Unknown effects and joins never prove a slot address. This is deliberately
//! finite and does not infer reference representation from type/method names.
use super::array_storage::operands::Operands;
use super::native_call::{
    ArgumentView, NativeCallReceipt, ReferenceSite, ReferenceSiteKind, ResultView,
};
use verum_common::{Heap, List, Map, OrderedMap, Set};
use verum_vbc::{
    Instruction as I, Reg,
    instruction::{
        ArithCategory, ArithSubOpcode, MemSubOpcode as Mem, SysSubOpcode as Sys, TensorSubOpcode,
        TextCategory, TextSubOpcode,
    },
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Representation {
    Unknown,
    Value,
    /// The selected shared indexed projection already read the backing slot.
    LoadedElement,
    /// A preloaded field word with a separately retained address in this frame.
    LoadedField,
    /// Positions actually stored as field addresses by this tuple producer.
    PackedFields { count: u8, cells: u64 },
    /// A projected field address. This fact only authorizes a read at Deref.
    PackedField,
    Slot,
    /// The selected native producer computed the address of a boxed field.
    ObjectFieldSlot,
    /// A writable element reference carrying its physical width.
    IndexedSlot,
    /// The same address after attenuating its access to read-only.
    ReadOnlyFieldSlot,
    /// A mutable local address issued by the selected native RefLocal producer.
    MutableLocalSlot,
    /// A complete word spilled by a shared borrow, usable for field reads.
    SharedLocalSlot,
    /// A declaration-backed headerless record address. Layout conveys no access permission.
    InlineRecord { declaration: u32, fields: u32 },
    Parameter(u16, Option<TypeId>),
    Projection(Heap<Representation>, TypeId, u32, u32),
    Sum(TypeId, List<(u32, List<Representation>)>),
    Allocation(usize),
    Test(Heap<Representation>, u32),
    /// A discriminant checked on this particular live register.
    RegisterTest(Reg, u32),
}
use Representation as R;
const MAX_FACT_NODES: usize = 512;
const MAX_FACT_DEPTH: usize = 16;

struct Nodes(usize);
impl Nodes {
    fn take(&mut self, depth: usize) -> Option<()> {
        if depth > MAX_FACT_DEPTH || self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        Some(())
    }
}
impl R {
    fn permits_object_view(&self) -> bool {
        matches!(self, Self::Slot | Self::IndexedSlot | Self::ObjectFieldSlot | Self::MutableLocalSlot)
    }

    /// Carrier conventions that depend only on the unmodified register word and
    /// therefore survive an exceptional unwind/recovery boundary when the
    /// register itself is neither overwritten nor address-taken.
    fn survives_recovery(&self) -> bool {
        matches!(
            self,
            Self::Value
                | Self::Slot
                | Self::IndexedSlot
                | Self::ObjectFieldSlot
                | Self::ReadOnlyFieldSlot
                | Self::MutableLocalSlot
                | Self::SharedLocalSlot
        )
    }

    fn incoming_place(&self) -> Option<mixed_inputs::Incoming> {
        if self.permits_object_view() {
            Some(mixed_inputs::Incoming::Cell { indexed: matches!(self, Self::IndexedSlot) })
        } else if let Self::Parameter(source, _) = self {
            Some(mixed_inputs::Incoming::Parameter(usize::from(*source)))
        } else {
            None
        }
    }

    fn copy_bounded(&self, budget: &mut Nodes, depth: usize) -> Option<Self> {
        budget.take(depth)?;
        Some(match self {
            Self::Projection(value, owner, tag, field) => Self::Projection(
                Heap::new(value.copy_bounded(budget, depth + 1)?),
                *owner,
                *tag,
                *field,
            ),
            Self::Test(value, tag) => {
                Self::Test(Heap::new(value.copy_bounded(budget, depth + 1)?), *tag)
            }
            Self::Sum(owner, variants) => {
                if variants.len() > 64 {
                    return None;
                }
                let mut result = List::new();
                for (tag, fields) in variants {
                    if fields.len() > 64 {
                        return None;
                    }
                    let mut copied = List::new();
                    for field in fields {
                        copied.push(field.copy_bounded(budget, depth + 1)?);
                    }
                    result.push((*tag, copied));
                }
                Self::Sum(*owner, result)
            }
            leaf => leaf.clone(),
        })
    }
    fn count_bounded(&self, budget: &mut Nodes, depth: usize) -> Option<()> {
        budget.take(depth)?;
        match self {
            R::Projection(inner, ..) | R::Test(inner, _) => inner.count_bounded(budget, depth + 1),
            R::Sum(_, variants) => {
                if variants.len() > 64 {
                    return None;
                }
                for (_, fields) in variants {
                    if fields.len() > 64 {
                        return None;
                    }
                    for field in fields {
                        field.count_bounded(budget, depth + 1)?;
                    }
                }
                Some(())
            }
            _ => Some(()),
        }
    }
    fn bounded(&self) -> bool {
        self.count_bounded(&mut Nodes(MAX_FACT_NODES), 0).is_some()
    }
    fn owner(&self) -> Option<TypeId> {
        match self {
            Self::Parameter(_, owner) => *owner,
            Self::Sum(owner, _) => Some(*owner),
            _ => None,
        }
    }
    /// Describe the payload words, never the identity or address of their
    /// container. Parameter projections remain symbolic until the caller
    /// supplies a matching sum. An arbitrary input slot proves no payload.
    fn sum_words(self, module: &VbcModule, owner: TypeId) -> Self {
        let Some(decl) = module.get_type(owner) else { return Self::Unknown; };
        if self.owner() != Some(owner) || decl.kind != verum_vbc::types::TypeKind::Sum {
            return Self::Unknown;
        }
        if matches!(self, Self::Sum(..)) { return self; }
        if !matches!(self, Self::Parameter(..)) || decl.variants.len() > 64 {
            return Self::Unknown;
        }
        let mut variants = List::new();
        let mut remaining = MAX_FACT_NODES - 1;
        for variant in &decl.variants {
            let count = variant.fields.len();
            if count > 64 || count > remaining / 2 { return Self::Unknown; }
            remaining -= 2 * count; // Projection plus its parameter leaf.
            let fields = (0..count).map(|field| {
                self.project(owner, variant.tag, field as u32)
            }).collect();
            variants.push((variant.tag, fields));
        }
        Self::Sum(owner, variants)
    }

    fn project(&self, owner: TypeId, tag: u32, field: u32) -> Self {
        self.project_with_budget(owner, tag, field, &mut Nodes(MAX_FACT_NODES), 0)
            .unwrap_or(Self::Unknown)
    }
    fn project_with_budget(
        &self,
        owner: TypeId,
        tag: u32,
        field: u32,
        budget: &mut Nodes,
        depth: usize,
    ) -> Option<Self> {
        budget.take(depth)?;
        Some(match self {
            Self::Sum(actual, variants) if *actual == owner => match variants
                .iter()
                .find(|(t, _)| *t == tag)
                .and_then(|(_, fields)| fields.get(field as usize))
            {
                Some(value) => value.copy_bounded(budget, depth + 1)?,
                None => Self::Unknown,
            },
            Self::Parameter(..) | Self::Projection(..) => Self::Projection(
                Heap::new(self.copy_bounded(budget, depth + 1)?),
                owner,
                tag,
                field,
            ),
            _ => Self::Unknown,
        })
    }
    fn substitute(&self, args: &[Self], _depth: usize) -> Self {
        fn expand(value: &R, args: &[R], budget: &mut Nodes, depth: usize) -> Option<R> {
            budget.take(depth)?;
            Some(match value {
                R::Parameter(index, _) => {
                    args.get(*index as usize)?.copy_bounded(budget, depth + 1)?
                }
                R::Projection(value, owner, tag, field) => {
                    let base = expand(value, args, budget, depth + 1)?;
                    base.project_with_budget(*owner, *tag, *field, budget, depth + 1)?
                }
                R::Sum(owner, variants) => {
                    let mut result = List::new();
                    for (tag, fields) in variants {
                        let mut expanded = List::new();
                        for field in fields {
                            expanded.push(expand(field, args, budget, depth + 1)?);
                        }
                        result.push((*tag, expanded));
                    }
                    R::Sum(*owner, result)
                }
                // A native local cannot outlive its issuing frame. A forwarded
                // caller slot enters through the Parameter substitution above.
                R::LoadedField | R::MutableLocalSlot | R::SharedLocalSlot
                | R::Allocation(_) | R::Test(..) | R::RegisterTest(..) => R::Unknown,
                leaf => leaf.clone(),
            })
        }
        expand(self, args, &mut Nodes(MAX_FACT_NODES), 0).unwrap_or(Self::Unknown)
    }
    fn join(&self, other: &Self) -> Self {
        fn meet(a: &R, b: &R, budget: &mut Nodes, depth: usize) -> Option<R> {
            budget.take(depth)?;
            if a == b {
                return a.copy_bounded(budget, depth + 1);
            }
            if a.permits_object_view() && b.permits_object_view() {
                return Some(if matches!(a, R::IndexedSlot) || matches!(b, R::IndexedSlot) { R::IndexedSlot } else { R::Slot });
            }
            if let (R::Sum(owner, xs), R::Sum(other, ys)) = (a, b) {
                if owner != other {
                    return Some(R::Unknown);
                }
                let mut tags: Set<u32> = xs.iter().chain(ys).map(|(tag, _)| *tag).collect();
                if tags.len() > 64 {
                    return None;
                }
                let mut tags: List<_> = tags.drain().collect();
                tags.sort_unstable();
                let mut result = List::new();
                for tag in tags {
                    let x = xs.iter().find(|(t, _)| *t == tag).map(|(_, fields)| fields);
                    let y = ys.iter().find(|(t, _)| *t == tag).map(|(_, fields)| fields);
                    let mut fields = List::new();
                    match (x, y) {
                        (Some(x), Some(y)) if x.len() == y.len() => {
                            for (a, b) in x.iter().zip(y) {
                                fields.push(meet(a, b, budget, depth + 1)?);
                            }
                        }
                        (Some(x), None) | (None, Some(x)) => {
                            for field in x {
                                fields.push(field.copy_bounded(budget, depth + 1)?);
                            }
                        }
                        _ => return Some(R::Unknown),
                    }
                    result.push((tag, fields));
                }
                return Some(R::Sum(*owner, result));
            }
            Some(R::Unknown)
        }
        meet(self, other, &mut Nodes(MAX_FACT_NODES), 0).unwrap_or(Self::Unknown)
    }
}

/// A taken edge can land on another test of exactly the same register
/// and polarity. There is no intervening write on that edge. Joining it
/// with the fallthrough path before evaluating the second condition would
/// incorrectly admit it to the second fallthrough (e.g. an absent payload
/// in a nested pattern). Follow only one validated forward edge here.
fn repeated_condition_target(body: &[I], pc: usize, target: usize) -> usize {
    if target <= pc {
        return target;
    }
    match (body.get(pc), body.get(target)) {
        (Some(I::JmpNot { cond, .. }), Some(I::JmpNot { cond: again, offset }))
        | (Some(I::JmpIf { cond, .. }), Some(I::JmpIf { cond: again, offset }))
            if cond == again && *offset > 0 =>
        {
            target.checked_add(*offset as usize).filter(|&next| next < body.len()).unwrap_or(target)
        }
        _ => target,
    }
}

/// Instruction, selected native callee, and formal parameter.
type SelectedArguments<T> = Map<usize, Map<u32, Map<usize, T>>>;

#[derive(Clone, Debug)]
pub(super) struct BodyFacts {
    pub result: Representation,
    pub value_inputs: Map<usize, Map<u16, bool>>,
    pub preloaded_scalars: Map<usize, u16>,
    headerless_fields: Map<usize, (u16, u32)>,
    pub parameter_uses: List<u8>,
    /// One VBC dispatch site may emit native callees with different receiver demands.
    pub call_inputs: SelectedArguments<bool>,
    /// Only this argument received the unpublished temporary shared borrow.
    private_foreign_spills: Map<usize, (u32, usize)>,
    /// Physical word passed to a selected formal that needs both the owning
    /// place and its current object. An absent fact is an unknown carrier.
    receiving_cells: SelectedArguments<mixed_inputs::Incoming>,
    /// A loaded word is only a candidate until its exact address operand is checked.
    projected_inputs: SelectedArguments<u16>,
    /// Exact field cells that were wrapped again for a read-only place consumer.
    field_spills: SelectedArguments<u16>,
    pub may_write: bool,
    /// True only for direct object reads preceding any possible mutation
    /// of the shared cell on every incoming path.
    entry_reads: List<bool>,
    /// A selected Never body with no reachable normal return.
    no_normal_return: bool,
}
impl BodyFacts {
    fn unknown(_count: usize) -> Self {
        Self {
            result: R::Unknown,
            value_inputs: Map::new(),
            preloaded_scalars: Map::new(),
            headerless_fields: Map::new(),
            parameter_uses: List::new(),
            call_inputs: Map::new(),
            private_foreign_spills: Map::new(),
            receiving_cells: Map::new(),
            projected_inputs: Map::new(),
            field_spills: Map::new(),
            may_write: true,
            entry_reads: List::new(),
            no_normal_return: false,
        }
    }
}
/// Relative age, valid only until another call, heap write or loop edge.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SumOrigin {
    Received,
    Fresh,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    sums: Map<u16, SumOrigin>,
    after_write: bool,
    registers: Map<u16, R>,
    objects: Map<usize, R>,
    guards: List<(R, u32)>,
    cells: Map<u16, bool>,
    // Word identity outlives knowledge of the memory it addresses. Preserve it
    // across effect barriers so a later return/store is still a non-value use.
    parameter_origins: Map<u16, Set<u16>>,
}
impl State {
    fn bounded(&self) -> bool {
        if self.cells.len() > 256 || self.parameter_origins.len() > 256 {
            return false;
        }
        let mut budget = Nodes(4096);
        for _ in self
            .cells
            .keys()
            .chain(self.parameter_origins.values().flatten())
        {
            if budget.take(0).is_none() {
                return false;
            }
        }
        self.registers
            .values()
            .chain(self.objects.values())
            .chain(self.guards.iter().map(|(value, _)| value))
            .all(|value| value.count_bounded(&mut budget, 0).is_some())
    }
    fn raw(&self, reg: Reg) -> R {
        self.registers.get(&reg.0).cloned().unwrap_or(R::Unknown)
    }
    fn value(&self, reg: Reg) -> R {
        self.materialize(&self.raw(reg), 0)
    }
    fn materialize(&self, value: &R, _depth: usize) -> R {
        fn expand(state: &State, value: &R, budget: &mut Nodes, depth: usize) -> Option<R> {
            budget.take(depth)?;
            match value {
                R::Allocation(id) => expand(state, state.objects.get(id)?, budget, depth + 1),
                R::Sum(owner, variants) => {
                    let mut result = List::new();
                    for (tag, fields) in variants {
                        let mut expanded = List::new();
                        for field in fields {
                            expanded.push(expand(state, field, budget, depth + 1)?);
                        }
                        result.push((*tag, expanded));
                    }
                    Some(R::Sum(*owner, result))
                }
                _ => value.copy_bounded(budget, depth + 1),
            }
        }
        expand(self, value, &mut Nodes(MAX_FACT_NODES), 0).unwrap_or(R::Unknown)
    }
    fn put(&mut self, reg: Reg, value: R) {
        // A copied boolean still describes the old source word once that
        // register is rebound. No later branch may narrow its replacement.
        self.registers.retain(|_, fact| !matches!(fact, R::RegisterTest(source, _) if *source == reg));
        self.sums.remove(&reg.0);
        self.parameter_origins.remove(&reg.0);
        if let R::Parameter(index, _) = value {
            self.parameter_origins.entry(reg.0).or_default().insert(index);
        }
        self.registers.insert(reg.0, value);
        self.cells.insert(reg.0, false);
    }
    fn assume_variant_test(&mut self, condition: Reg) {
        match self.raw(condition) {
            R::Test(value, tag) if matches!(*value, R::Parameter(..) | R::Allocation(_)) => {
                // These words have object identity, so their aliases share the guard.
                self.guards.push((*value, tag));
            }
            R::RegisterTest(subject, tag) => {
                // A returned sum has a known layout but no symbolic identity.
                // Narrow only the word whose discriminant was actually checked.
                if let Some(R::Sum(_, variants)) = self.registers.get_mut(&subject.0) {
                    variants.retain(|(actual, _)| *actual == tag);
                }
            }
            _ => {}
        }
    }
    fn tag(&self, reg: Reg) -> Option<u32> {
        let raw = self.raw(reg);
        self.guards
            .iter()
            .find(|(value, _)| *value == raw)
            .map(|(_, tag)| *tag)
            .or_else(|| match self.value(reg) {
                R::Sum(_, variants) if variants.len() == 1 => Some(variants[0].0),
                _ => None,
            })
    }
    fn projection(&self, reg: Reg, field: u32) -> R {
        let value = self.value(reg);
        match (value.owner(), self.tag(reg)) {
            (Some(owner), Some(tag)) => value.project(owner, tag, field),
            _ => R::Unknown,
        }
    }
    // Invalidate future reads of possibly changed storage, not a word already
    // extracted from that storage. This distinction matters for call effects.
    fn invalidate_storage(&mut self) {
        // A mutable alias could change which word a local register holds.
        self.registers.retain(|_, fact| !matches!(fact, R::LoadedElement | R::InlineRecord { .. }));
        self.invalidate_heap();
    }
    /// A returned sum of tuples may be consumed after its lent elements
    /// have been projected into a new sum. The new allocation cannot be
    /// owned by the older input. Preserve only its element representation,
    /// never the previous allocation, aliases, tags or cleanup authority.
    fn retire_tuple_sum(&mut self, source: Reg, owner: TypeId) {
        let mut detached = Map::new();
        if self.sums.get(&source.0) == Some(&SumOrigin::Received)
            && matches!(self.raw(source), R::Sum(actual, _) if actual == owner)
        {
            for (&reg, &origin) in &self.sums {
                if origin != SumOrigin::Fresh { continue; }
                let value = self.value(Reg(reg));
                if matches!(&value, R::Sum(_, variants) if variants.iter().all(|(_, fields)|
                    fields.iter().all(|field| matches!(field, R::PackedField))))
                {
                    detached.insert(reg, value);
                }
            }
        }
        self.invalidate_storage();
        self.registers.extend(detached);
    }
    fn invalidate_heap(&mut self) {
        self.sums.clear();
        for value in self.registers.values_mut() {
            if matches!(value, R::Parameter(..) | R::Allocation(_) | R::Sum(..) | R::PackedFields { .. } | R::RegisterTest(..)) {
                *value = R::Unknown;
            }
        }
        self.objects.clear();
        self.guards.clear();
    }
    fn recovery_view(&self, addressed: &Set<u16>, keep_loaded: bool, force_after_write: bool) -> Self {
        let mut registers = Map::new();
        let mut cells = Map::new();
        for (&reg, fact) in &self.registers {
            if addressed.contains(&reg) {
                continue;
            }
            if fact.survives_recovery() || (keep_loaded && *fact == R::LoadedElement) {
                registers.insert(reg, fact.clone());
                if let Some(&cell) = self.cells.get(&reg) {
                    cells.insert(reg, cell);
                }
            }
        }
        Self {
            after_write: force_after_write || self.after_write,
            parameter_origins: self.parameter_origins.clone(),
            registers,
            cells,
            ..Self::default()
        }
    }
    fn join(&self, other: &Self) -> Self {
        let mut result = Self {
            after_write: self.after_write || other.after_write,
            ..Self::default()
        };
        for (&reg, value) in &self.registers {
            let joined = self.materialize(value, 0).join(&other.value(Reg(reg)));
            if joined != R::Unknown {
                result.registers.insert(reg, joined);
            }
        }
        // Guards are path-specific. Equal facts survive a join; a predicate
        // from just one incoming edge never becomes a field-layout proof.
        for guard in &self.guards {
            if other.guards.contains(guard) {
                result.guards.push(guard.clone());
            }
        }
        // Parameter use is a may-property: any incoming origin counts when the
        // merged word is used, even if its physical representation is unknown.
        result.parameter_origins.clone_from(&self.parameter_origins);
        for (reg, origins) in &other.parameter_origins {
            result
                .parameter_origins
                .entry(*reg)
                .or_default()
                .extend(origins.iter().copied());
        }
        for (&reg, &origin) in &self.sums {
            if other.sums.get(&reg) == Some(&origin) {
                result.sums.insert(reg, origin);
            }
        }
        for (&reg, &cell) in &self.cells {
            if other.cells.get(&reg) == Some(&cell) {
                result.cells.insert(reg, cell);
            }
        }
        result
    }
}
// An omitted receipt is not evidence that payload extraction left the raw
// word intact: site-budget exhaustion may have omitted an eager adapter too.
fn payload_projection(
    state: &State,
    sites: &Map<usize, List<ReferenceSiteKind>>,
    pc: usize,
    dst: Reg,
    variant: Reg,
    field: u32,
) -> R {
    if sites.get(&pc).is_some_and(|sites| {
        sites.contains(&ReferenceSiteKind::PayloadOutput {
            register: dst.0,
            raw_word: true,
        })
    }) {
        state.projection(variant, field)
    } else {
        R::Unknown
    }
}

fn replace_payload(object: &R, field: usize, payload: &R) -> R {
    let R::Sum(owner, variants) = object else {
        return R::Unknown;
    };
    let mut budget = Nodes(MAX_FACT_NODES - 1);
    let mut result = List::new();
    for (tag, fields) in variants {
        let mut copied = List::new();
        for (index, old) in fields.iter().enumerate() {
            let value = if index == field { payload } else { old };
            let Some(value) = value.copy_bounded(&mut budget, 1) else {
                return R::Unknown;
            };
            copied.push(value);
        }
        result.push((*tag, copied));
    }
    R::Sum(*owner, result)
}

/// The private allocation pointer of a canonical counted handle addresses
/// the slots initialized by ptr_write, without an object header. An unsafe
/// reference held by an arbitrary record can still point at a boxed value.
fn counted_allocation_field(module: &VbcModule, owner: TypeId, index: u32) -> Option<R> {
    use verum_common::well_known_types::RuntimeCopyStorage;
    use verum_vbc::types::{CbgrTier, Mutability, TypeKind};

    let carrier = module.declared_runtime_carrier(owner)?;
    if carrier.runtime_copy_storage() != Some(RuntimeCopyStorage::Retained) {
        return None;
    }
    let handle = module.get_type(owner)?;
    let field = handle.fields.get(usize::try_from(index).ok()?)?;
    if module.get_string(field.name)? != "ptr" {
        return None;
    }
    let TypeRef::Reference {
        inner, tier: CbgrTier::Tier2, mutability: Mutability::Mutable,
    } = field.declaration_type.as_ref()? else { return None; };
    let (TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. }) = inner.as_ref() else {
        return None;
    };
    let allocation = module.get_type(*id)?;
    if allocation.kind != TypeKind::Record || allocation.origin_module != handle.origin_module {
        return None;
    }
    Some(R::InlineRecord {
        declaration: allocation.id.0,
        fields: u32::try_from(allocation.fields.len()).ok()?,
    })
}

fn nominal(ty: &TypeRef) -> Option<TypeId> {
    match ty {
        TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => Some(*id),
        TypeRef::Reference { inner, .. } => nominal(inner),
        _ => None,
    }
}

pub(super) struct Analysis<'a, 'ctx> {
    module: &'a VbcModule,
    calls: &'a Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
    sites: &'a Map<u32, List<ReferenceSite<'ctx>>>,
    declarations: Map<u32, FunctionId>,
    cache: Map<u32, BodyFacts>,
    active: Set<u32>,
    recursive_inputs: Map<u32, SelectedArguments<mixed_inputs::Incoming>>,
    work: usize,
    borrowed_fields: Set<(u32, usize)>,
}

/// Return the only instruction which can enter this recovery handler. Scalar
/// moves and witness selection cannot throw. An incoming branch could have
/// entered with a different exception handler, even at the same call site.
fn single_protected_call(
    body: &[I],
    begin: usize,
    handler: usize,
    targets: &Set<usize>,
) -> Option<usize> {
    let mut call = None;
    for pc in begin + 1..handler {
        if targets.contains(&pc) {
            return None;
        }
        match body.get(pc)? {
            I::Nop | I::SetCallWitness { .. } | I::BindMethodReceiver { .. }
            | I::BindProtocolReceiver { .. } => {}
            I::Call { .. } | I::CallG { .. } | I::CallM { .. } if call.is_none() => {
                call = Some(pc);
            }
            I::Mov { .. } | I::LoadUnit { .. } | I::LoadTrue { .. } | I::LoadFalse { .. }
            | I::LoadI { .. } | I::LoadSmallI { .. } => {}
            I::TryEnd => return call,
            _ => return None,
        }
    }
    None
}

/// Bounded CFG walk computing the active innermost enclosing `TryBegin` handler
/// at every reachable instruction. Fails closed (`None`) on mismatched handler
/// stacks, underflow, unsupported multi-way transfers, or budget exhaustion.
fn enclosing_try_handlers(body: &[I]) -> Option<List<Option<usize>>> {
    if body.is_empty() {
        return Some(List::new());
    }
    let mut stacks: List<Option<List<usize>>> = List::from_elem(None, body.len());
    let mut queue: std::collections::VecDeque<usize> = std::collections::VecDeque::new();
    stacks[0] = Some(List::new());
    queue.push_back(0);
    let mut steps = 0usize;
    let push_edge = |target: usize,
                     next_stack: List<usize>,
                     stacks: &mut List<Option<List<usize>>>,
                     queue: &mut std::collections::VecDeque<usize>|
     -> Option<()> {
        if target >= body.len() || next_stack.len() > 32 {
            return None;
        }
        match &stacks[target] {
            Some(existing) if existing == &next_stack => Some(()),
            Some(_) => None,
            None => {
                stacks[target] = Some(next_stack);
                queue.push_back(target);
                Some(())
            }
        }
    };
    while let Some(pc) = queue.pop_front() {
        steps += 1;
        if steps > 65_536 {
            return None;
        }
        let current = stacks[pc].clone()?;
        match &body[pc] {
            I::TryBegin { handler_offset } => {
                let handler = pc.checked_add_signed(*handler_offset as isize)?;
                // Entering the handler pops itself (runs under the outer stack).
                push_edge(handler, current.clone(), &mut stacks, &mut queue)?;
                if pc + 1 < body.len() {
                    let mut inner = current;
                    inner.push(handler);
                    push_edge(pc + 1, inner, &mut stacks, &mut queue)?;
                }
            }
            I::TryEnd => {
                let mut outer = current;
                outer.pop()?;
                if pc + 1 < body.len() {
                    push_edge(pc + 1, outer, &mut stacks, &mut queue)?;
                }
            }
            I::Jmp { offset } => {
                let target = pc.checked_add_signed(*offset as isize)?;
                push_edge(target, current, &mut stacks, &mut queue)?;
            }
            I::JmpIf { offset, .. } | I::JmpNot { offset, .. } | I::JmpCmp { offset, .. } => {
                let target = pc.checked_add_signed(*offset as isize)?;
                push_edge(target, current.clone(), &mut stacks, &mut queue)?;
                if pc + 1 < body.len() {
                    push_edge(pc + 1, current, &mut stacks, &mut queue)?;
                }
            }
            I::Ret { .. }
            | I::RetV
            | I::Panic { .. }
            | I::PanicValue { .. }
            | I::Throw { .. }
            | I::RethrowException
            | I::Unreachable => {}
            // A zero-offset provider falls through. It has no branch or handler of its own.
            I::CtxProvide { body_offset, .. } if *body_offset != 0 => return None,
            I::TailCall { .. } | I::Switch { .. } => return None,
            _ => {
                if pc + 1 < body.len() {
                    push_edge(pc + 1, current, &mut stacks, &mut queue)?;
                }
            }
        }
    }
    Some(
        stacks
            .into_iter()
            .map(|stack| stack.and_then(|s| s.last().copied()))
            .collect(),
    )
}

/// A read-only identity call does not publish its argument. Its caller
/// observes the same word in the result register. Do not count this one
/// return as an escape in the caller as well as the later use of that word.
fn shared_identity_body(fd: &FunctionDescriptor) -> bool {
    use verum_vbc::types::{CbgrTier, Mutability};
    let Some([Some(input)]) = fd.semantic_parameter_types() else { return false };
    if !matches!(input, TypeRef::Reference {
        tier: CbgrTier::Tier0, mutability: Mutability::Immutable, ..
    }) || fd.semantic_return.as_ref() != Some(input) {
        return false;
    }
    let Some((I::Ret { value }, prefix)) = fd.instructions.as_deref().and_then(|body| body.split_last()) else {
        return false;
    };
    if prefix.len() > 16 { return false; }
    let mut current = Reg(0);
    for op in prefix {
        match op {
            I::Mov { dst, src } if *src == current => current = *dst,
            I::Nop => {}
            _ => return false,
        }
    }
    *value == current
}

/// Identify the only native argument holding a freshly emitted shared spill.
/// Copies inside one basic block cannot publish its address. Another incoming
/// edge, an opaque adaptation or an intervening operation ends that proof.
fn private_spill_argument(
    body: &[I],
    call: usize,
    targets: &Set<usize>,
    sites: &Map<usize, List<ReferenceSiteKind>>,
    arguments: impl Iterator<Item = Option<Reg>>,
) -> Option<usize> {
    if targets.contains(&call) {
        return None;
    }
    let mut origin = call;
    let spilled = loop {
        origin = origin.checked_sub(1)?;
        match body.get(origin)? {
            I::Ref { dst, .. } => {
                if !sites.get(&origin)?.contains(&ReferenceSiteKind::FreshSharedSpill(dst.0)) {
                    return None;
                }
                break *dst;
            }
            I::Mov { .. } | I::Nop | I::SetCallWitness { .. } | I::BindMethodReceiver { .. }
            | I::BindProtocolReceiver { .. } if !targets.contains(&origin) => {}
            _ => return None,
        }
    };
    // The setup ends at the preceding borrow or non-copy operation. Track
    // its copies once, regardless of the number of actual native arguments.
    let mut aliases = Set::from_iter([spilled]);
    for op in &body[origin + 1..call] {
        if let I::Mov { dst, src } = op {
            if aliases.contains(src) {
                aliases.insert(*dst);
            } else {
                aliases.remove(dst);
            }
        }
    }
    let mut selected = None;
    for (index, reg) in arguments.enumerate() {
        if aliases.contains(&reg?) {
            if selected.is_some() { return None; }
            selected = Some(index);
        }
    }
    selected
}

/// A sum read observes the caller's entry word only through the object view
/// emitted for this exact operand. The projected slot belongs to the payload,
/// not the caller's cell. An untracked/raw parameter gives no such evidence.
fn observes_sum_input(
    instruction: &I,
    markers: Option<&List<ReferenceSiteKind>>,
    input: Reg,
    declaration: &FunctionDescriptor,
    origin: u16,
) -> bool {
    use verum_vbc::types::CbgrTier;
    let Some(markers) = markers else { return false };
    match instruction {
        I::IsVar { .. } | I::GetVariantData { .. } => {}
        I::GetVariantDataRef { dst, .. }
            if markers.contains(&ReferenceSiteKind::SlotOutput(dst.0)) => {}
        _ => return false,
    }
    markers.contains(&ReferenceSiteKind::ValueInput(input.0))
        && matches!(
            declaration.semantic_params.as_ref()
                .and_then(|types| types.get(usize::from(origin)))
                .and_then(Option::as_ref),
            Some(TypeRef::Reference { tier: CbgrTier::Tier0 | CbgrTier::Tier1, .. })
        )
}

impl<'a, 'ctx> Analysis<'a, 'ctx> {
    #[cfg(test)]
    pub(super) fn new(
        module: &'a VbcModule,
        calls: &'a Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        sites: &'a Map<u32, List<ReferenceSite<'ctx>>>,
    ) -> Self {
        Self::for_bodies(module, calls, sites, calls.keys().map(|&id| (id, FunctionId(id))).collect())
    }

    fn for_bodies(
        module: &'a VbcModule,
        calls: &'a Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        sites: &'a Map<u32, List<ReferenceSite<'ctx>>>,
        declarations: Map<u32, FunctionId>,
    ) -> Self {
        Self {
            module,
            calls,
            sites,
            declarations,
            cache: Map::new(),
            active: Set::new(),
            recursive_inputs: Map::new(),
            work: 0,
            borrowed_fields: Set::new(),
        }
    }
    #[cfg(test)]
    pub fn body(&mut self, id: FunctionId) -> BodyFacts { self.emitted_body(id.0) }

    fn declaration(&self, instance: u32) -> Option<&'a FunctionDescriptor> {
        self.module.get_function(*self.declarations.get(&instance)?)
    }

    fn immutable_reference_parameter(&self, instance: u32, index: usize) -> bool {
        self.declaration(instance)
            .and_then(|fd| fd.semantic_params.as_ref()?.get(index)?.as_ref())
            .is_some_and(|ty| {
                matches!(
                    ty,
                    TypeRef::Reference {
                        mutability: verum_vbc::types::Mutability::Immutable,
                        ..
                    }
                )
            })
    }

    // A back edge initially sees an opaque target. Once every selected body
    // has a summary, match its final input demand to the caller's joined
    // carrier. This cannot refine return, alias or write facts through a cycle.
    fn finish_recursive_inputs(&mut self) {
        for (caller, edges) in std::mem::take(&mut self.recursive_inputs) {
            for (pc, targets) in edges {
                for (target, arguments) in targets {
                    for (index, place) in arguments {
                        let Some(&demand) = self.cache.get(&target).and_then(|b| b.parameter_uses.get(index)) else {
                            continue;
                        };
                        let Some(body) = self.cache.get_mut(&caller) else { continue };
                        if mixed_inputs::observes_mixed(demand) {
                            body.receiving_cells.entry(pc).or_default().entry(target).or_default().insert(index, place);
                        } else if demand == 1 && let mixed_inputs::Incoming::Cell { indexed } = place {
                            body.call_inputs.entry(pc).or_default().entry(target).or_default().insert(index, indexed);
                        }
                    }
                }
            }
        }
    }

    fn emitted_body(&mut self, instance: u32) -> BodyFacts {
        // Presence proves a surviving sealed native source body, including a
        // body with no calls. A readable VBC body alone confers no authority.
        if !self.calls.contains_key(&instance) {
            return BodyFacts::unknown(0);
        }
        if let Some(cached) = self.cache.get(&instance) {
            return cached.clone();
        }
        let Some(fd) = self.declaration(instance) else {
            return BodyFacts::unknown(0);
        };
        let Some(instructions) = fd.instructions.as_deref() else {
            return BodyFacts::unknown(0);
        };
        if fd.params.len() > 1024
            || instructions.is_empty()
            || instructions.len() > 16_384
            || self.active.len() >= 32
            || self.work >= 2_000_000
            || !self.active.insert(instance)
        {
            return BodyFacts::unknown(instructions.len());
        }
        let result = self.analyze(instance, fd, instructions, None);
        self.active.remove(&instance);
        self.cache.insert(instance, result.clone());
        result
    }
    fn analyze(&mut self, instance: u32, fd: &FunctionDescriptor, instructions: &[I],
        incoming_cells: Option<&Map<usize, bool>>) -> BodyFacts {
        let mut initial = State::default();
        for (i, param) in fd.params.iter().enumerate() {
            initial.put(
                Reg(i as u16),
                R::Parameter(i as u16, nominal(&param.type_ref)),
            );
            if let Some(indexed) = incoming_cells.and_then(|cells| cells.get(&i)) {
                // The parameter still designates its original caller slot even
                // when a replacement invalidates the object's earlier contents.
                initial.registers.insert(i as u16, if *indexed { R::IndexedSlot } else { R::Slot });
            }
        }
        // Keep incoming facts at branch targets. Every other instruction has at
        // most one predecessor and needs storage only while it is queued.
        let mut branch_targets = Set::new();
        for (pc, op) in instructions.iter().enumerate() {
            match op {
                I::Jmp { offset } | I::JmpIf { offset, .. } | I::JmpNot { offset, .. }
                | I::JmpCmp { offset, .. } | I::TryBegin { handler_offset: offset } => {
                    let target = pc as i64 + i64::from(*offset);
                    if target < 0 || target as usize >= instructions.len() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    branch_targets.insert(target as usize);
                }
                _ => {}
            }
        }
        let mut entries: Map<usize, State> = Map::new();
        if branch_targets.contains(&0) {
            entries.insert(0, initial.clone());
        }
        let mut pending = OrderedMap::new();
        pending.insert(0, initial);
        let mut returns: Option<R> = None;
        let mut value_inputs: Map<usize, Map<u16, bool>> = Map::new();
        let mut preloaded_scalars = Map::new();
        let mut headerless_fields = Map::new();
        let mut parameter_uses = List::from_elem(0_u8, fd.params.len());
        let cleanups = super::vbc_lowering::unwind_cleanup_ranges(instructions);
        let cleanup_owners: Set<_> = cleanups.iter().flat_map(|(&start, &end)| {
            instructions[start..end].iter().filter_map(|op| match op {
                I::DropTyped { src, type_ref } if !verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => Some(*src),
                _ => None,
            })
        }).collect();
        // A cleanup can run after any throwing operation. Account for every
        // parameter that can occupy one of its owner registers, including
        // copies made after TryBegin and on either side of a control-flow join.
        for reg in &cleanup_owners {
            if let Some(usage) = parameter_uses.get_mut(usize::from(reg.0)) { *usage |= 4; }
        }
        let mut call_inputs: SelectedArguments<bool> = Map::new();
        let mut private_foreign_spills = Map::new();
        let mut receiving_cells: SelectedArguments<mixed_inputs::Incoming> = Map::new();
        let mut projected_inputs: SelectedArguments<u16> = Map::new();
        let mut field_spills: SelectedArguments<u16> = Map::new();
        let mut recursive_inputs: SelectedArguments<mixed_inputs::Incoming> = Map::new();
        let mut any_write = false;
        let mut entry_reads = List::from_elem(true, fd.params.len());
        let mut fallthrough = false;
        let mut multiple_calls = Set::new();
        let sites: Map<usize, List<ReferenceSiteKind>> = self
            .sites
            .get(&instance)
            .into_iter()
            .flatten()
            .fold(Map::new(), |mut map, site| {
                map.entry(site.instruction).or_default().push(site.kind);
                map
            });
        let mut calls = Map::new();
        let mut object_calls: Map<usize, List<_>> = Map::new();
        let protected_calls: Map<_, _> = instructions.iter().enumerate().filter_map(|(pc, op)| {
            let I::TryBegin { handler_offset } = op else { return None };
            let handler = pc.checked_add_signed(*handler_offset as isize)?;
            Some((pc, single_protected_call(instructions, pc, handler, &branch_targets)?))
        }).collect();
        let mut readonly_recoveries = Map::new();
        let mut readonly_handler_targets = Set::new();
        for (id, call) in self.calls.get(&instance).into_iter().flatten() {
            if sites.get(&call.instruction).is_some_and(|markers|
                markers.iter().any(|marker| matches!(marker, ReferenceSiteKind::ObjectMethodArms { .. }))) {
                object_calls.entry(call.instruction).or_default().push((*id, call.clone()));
            } else if calls.insert(call.instruction, (*id, call.clone())).is_some() {
                multiple_calls.insert(call.instruction);
            }
        }
        // Frame registers whose stack-slot address can be exposed mutably. Any
        // write or recovery boundary must clear their carrier conventions.
        let mut addressed: Set<u16> = Set::new();
        for (pc, op) in instructions.iter().enumerate() {
            match op {
                I::LocalStorage { local, .. } => {
                    addressed.insert(local.0);
                }
                I::RefLocal { src, .. }
                | I::RefChecked { src, mutable: true, .. }
                | I::RefUnsafe { src, .. } => {
                    addressed.insert(src.0);
                }
                I::RefMut { dst, src } | I::RefObj { dst, src } => {
                    let passthrough = sites.get(&pc).is_some_and(|markers| {
                        markers.contains(&ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: src.0,
                        })
                    });
                    if !passthrough {
                        addressed.insert(src.0);
                    }
                }
                _ => {}
            }
        }
        for (&begin, &call) in &protected_calls {
            if let I::TryBegin { handler_offset } = instructions[begin]
                && let Some(handler) = begin.checked_add_signed(handler_offset as isize)
                && !cleanups.contains_key(&handler)
                && let Some((target, _)) = calls.get(&call)
                && !self.emitted_body(*target).may_write
            {
                readonly_recoveries.insert(call, handler);
                readonly_handler_targets.insert(handler);
            }
        }
        let enclosing_handlers = enclosing_try_handlers(instructions);
        while let Some((pc, mut state)) = pending.pop_first() {
            self.work += 1;
            if !state.bounded()
                || self.work > 2_000_000
                || pending.len() > 64
                || entries.len() > 256
                || state.registers.len() > 256
                || state.objects.len() > 64
            {
                return BodyFacts::unknown(instructions.len());
            }
            let instruction = &instructions[pc];
            value_inputs.remove(&pc);
            preloaded_scalars.remove(&pc);
            headerless_fields.remove(&pc);
            for site in sites.get(&pc).into_iter().flatten() {
                if let ReferenceSiteKind::BoxedWordField { base, field } = *site
                    && let R::InlineRecord { fields, .. } = state.raw(Reg(base))
                    && field < fields
                {
                    headerless_fields.insert(pc, (base, field));
                }
            }
            call_inputs.remove(&pc);
            private_foreign_spills.remove(&pc);
            receiving_cells.remove(&pc);
            projected_inputs.remove(&pc);
            field_spills.remove(&pc);
            recursive_inputs.remove(&pc);
            let mut edges: List<(usize, State)> = List::new();
            if let Some(&handler) = readonly_recoveries.get(&pc) {
                // The selected callee cannot write through an alias. The
                // exceptional edge precedes its result assignment. Carry only
                // possible input identities, completed element reads, and
                // unaddressed carrier conventions. Heap and variant facts do
                // not cross this exceptional edge.
                edges.push((handler, state.recovery_view(&addressed, true, false)));
            } else if let Some(Some(handler)) =
                enclosing_handlers.as_ref().and_then(|active| active.get(pc).copied())
                && !readonly_handler_targets.contains(&handler)
            {
                // Any throwing or unwinding instruction inside a protected
                // region may transfer to its enclosing handler/cleanup with
                // the pre-instruction carrier state of unmodified, unaddressed
                // registers. Conflicting reassignments collapse at `handler`.
                edges.push((handler, state.recovery_view(&addressed, false, true)));
            }
            let mut next = true;
            let mut may_write = false;
            let mut write: Option<(Reg, R)> = None;
            let mut written_cell = Some(false);
            let mut written_origin = None;
            let mut written_sum = None;
            if matches!(instruction, I::Call { .. } | I::CallM { .. } | I::CallG { .. }) {
                state.sums.clear();
            }
            let text_op = match instruction {
                I::TextExtended { sub_op, .. } => TextSubOpcode::from_byte(*sub_op),
                _ => None,
            };
            let reads_text_extent = matches!(text_op,
                Some(TextSubOpcode::ByteLen | TextSubOpcode::IsEmpty | TextSubOpcode::Capacity));
            // Both inputs require independent descriptor receipts. Trim also has
            // three registers, but its last operand is a scalar mode.
            let reads_two_texts = matches!(text_op, Some(
                TextSubOpcode::HasPrefix | TextSubOpcode::HasSuffix | TextSubOpcode::Split
                | TextSubOpcode::Eq | TextSubOpcode::Cmp
            ));
            let reads_text_object = reads_text_extent || reads_two_texts
                || matches!(text_op, Some(
                    TextSubOpcode::Copy | TextSubOpcode::AsBytes | TextSubOpcode::AppendReserved
                    | TextSubOpcode::Slice | TextSubOpcode::Trim | TextSubOpcode::FxHash
                ))
                || matches!(instruction, I::CloneTyped { type_ref: TypeRef::Concrete(TypeId::TEXT), .. })
                || matches!(instruction, I::Extended { sub_op, .. }
                    if *sub_op == verum_vbc::instruction::ExtendedSubOpcode::WriteStderr.to_byte());
            let mut use_input = |reg: Reg, demand: u8, state: &State| {
                if let Some(origins) = state.parameter_origins.get(&reg.0) {
                    for &origin in origins {
                        parameter_uses[usize::from(origin)] |= demand;
                        // A later element copy or destructor can run user code.
                        // It cannot change a read which has already finished.
                        // Do not extend this to forwarding or indirect uses.
                        entry_reads[usize::from(origin)] &= !state.after_write
                            && demand == 1 && (reads_text_extent || matches!(instruction,
                                I::GetF { .. } | I::GetE { .. } | I::Len { .. })
                                || observes_sum_input(instruction, sites.get(&pc), reg, fd, origin));
                    }
                }
                // A borrowed pattern binding is a field address on this
                // path. Equality reads its payload, never its identity.
                // Do not infer an address from a parameter or raw word.
                if demand == 8
                    && matches!(instruction, I::CmpI { .. } | I::CmpG { .. })
                    && matches!(state.registers.get(&reg.0), Some(R::ObjectFieldSlot | R::ReadOnlyFieldSlot))
                {
                    value_inputs.entry(pc).or_default().insert(reg.0, false);
                }
                if demand == 1 && state.registers.get(&reg.0).is_some_and(|value| {
                    value.permits_object_view()
                        || (matches!(value, R::PackedField) && matches!(instruction, I::Deref { .. }))
                        || (matches!(value, R::ReadOnlyFieldSlot | R::SharedLocalSlot)
                            && (reads_text_object || matches!(instruction, I::Deref { .. } | I::GetF { .. }
                                | I::GetE { .. } | I::Len { .. } | I::IsVar { .. }
                                | I::GetVariantData { .. } | I::GetVariantDataRef { .. } | I::AsVar { .. })
                                || matches!(instruction, I::CbgrExtended { sub_op, .. }
                                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField.to_byte())))
                }) {
                    let indexed = matches!(state.registers.get(&reg.0), Some(R::IndexedSlot));
                    value_inputs.entry(pc).or_default().insert(reg.0, indexed);
                }
            };
            match instruction {
                I::Mov { dst, src } => {
                    write = Some((*dst, state.raw(*src)));
                    written_sum = state.sums.get(&src.0).copied();
                    written_cell = state.cells.get(&src.0).copied();
                    written_origin = state.parameter_origins.get(&src.0).cloned();
                }
                I::LoadI { dst, .. }
                | I::LoadK { dst, .. }
                | I::LoadF { dst, .. }
                | I::LoadUnit { dst }
                | I::LoadTrue { dst }
                | I::LoadFalse { dst }
                | I::LoadSmallI { dst, .. }
                | I::NewList { dst, .. }
                | I::New { dst, .. }
                | I::NewG { dst, .. } => write = Some((*dst, R::Value)),
                // Creating an iterator consumes the iterable word. Advancing it
                // mutates its cursor and can replace both output slots. Neither
                // operation changes the carrier of an unrelated, unaddressed
                // parameter forwarded from inside the loop.
                I::IterNew { dst, iterable } => {
                    use_input(*iterable, 8, &state);
                    write = Some((*dst, R::Value));
                }
                I::IterNext { dst, has_next, iter } => {
                    if dst == has_next {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(*iter, 8, &state);
                    may_write = true;
                    state.invalidate_storage();
                    state.put(*has_next, R::Value);
                    write = Some((*dst, R::Unknown));
                    written_cell = None;
                }
                // The scalar kernel reads a storage handle and a logical
                // index. Its floating result carries no reference. In
                // particular it cannot consume a slot used to read a field
                // of the outer record earlier in this function.
                // The registry emits GetElementFromArgs for TENSOR_GET_SCALAR.
                // Both scalar-read encodings have the same three-register ABI.
                I::TensorExtended { sub_op, operands }
                    if matches!(TensorSubOpcode::from_byte(*sub_op),
                        Some(TensorSubOpcode::GetElementFromArgs | TensorSubOpcode::GetScalar)) =>
                {
                    let Ok([dst, handle, index]) =
                        verum_vbc::encoding::decode_tensor_scalar_operands(operands, &mut 0)
                    else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    use_input(handle, 8, &state);
                    use_input(index, 8, &state);
                    write = Some((dst, R::Value));
                }
                // Both operations read exactly three input words and allocate
                // fresh storage. SetElementFromArgs writes only its clone. The
                // subsequent SetF that publishes that clone is a separate write.
                I::TensorExtended { sub_op, operands }
                    if matches!(TensorSubOpcode::from_byte(*sub_op),
                        Some(TensorSubOpcode::FromSliceArgs | TensorSubOpcode::SetElementFromArgs)) =>
                {
                    let Ok(registers) = super::instruction::exact_operand_registers::<4>(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if registers.iter().any(|r| r.0 > Reg::MAX || r.0 >= fd.register_count)
                        || registers.iter().copied().map(verum_vbc::encoding::reg_size).sum::<usize>() != operands.len()
                    {
                        return BodyFacts::unknown(instructions.len());
                    }
                    let [dst, first, second, third] = registers;
                    for source in [first, second, third] {
                        use_input(source, 8, &state);
                    }
                    write = Some((dst, R::Value));
                }
                I::ListPush { list, val } => {
                    // The selected list operation may grow its backing store and
                    // retain the appended word. Its receiver may already have
                    // been dereferenced by native lowering.
                    use_input(*list, 8, &state);
                    use_input(*val, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::MemExtended { sub_op, operands } if *sub_op == Mem::NewByteList.to_byte() => {
                    let Ok([dst, capacity]) = super::instruction::exact_operand_registers(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    // The allocator takes a scalar extent and returns a fresh
                    // owner. It cannot read or replace any caller-owned place.
                    use_input(capacity, 8, &state);
                    write = Some((dst, R::Value));
                }
                I::TypeResource { dst, .. } | I::TypeIdentity { dst, .. } | I::TypeLayout { dst, .. } => {
                    write = Some((*dst, R::Value));
                }
                I::DebugPrint { value } => use_input(*value, 8, &state),
                I::SysExtended { sub_op, operands }
                    if Sys::from_byte(*sub_op) == Some(Sys::DebugDisassemble) =>
                {
                    let Ok([dst, id]) = verum_vbc::encoding::decode_disassembly(operands, &mut 0) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if dst.0 >= fd.register_count || id.0 >= fd.register_count {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(id, 8, &state);
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((dst, R::Value));
                }
                I::SysExtended { sub_op, operands }
                    if matches!(Sys::from_byte(*sub_op),
                        Some(Sys::GetPid | Sys::GetTid | Sys::RandomU64 | Sys::RandomFloat
                            | Sys::ExecutionTier | Sys::IsInterpreted | Sys::ArgumentCount
                            | Sys::DebugInstructionCount | Sys::DebugResetInstructionCount)) =>
                {
                    // These queries write one scalar and consume no caller words.
                    // A single destination alone does not prove that contract:
                    // heap results and changes to context frames stay opaque.
                    let Ok([dst]) = super::instruction::exact_operand_registers(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if dst.0 >= fd.register_count {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // Keep the call's write barrier for storage-derived facts.
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((dst, R::Value));
                }
                op if let Some((dst, src)) = Operands::scalar_conversion(op) => {
                    if dst.0 >= fd.register_count || src.0 >= fd.register_count
                        || dst.0 > Reg::MAX || src.0 > Reg::MAX
                    {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // Observe the old argument even for an in-place conversion.
                    // State::put then retires only the destination's origin.
                    use_input(src, 8, &state);
                    write = Some((dst, R::Value));
                }
                I::ArithExtended { sub_op, .. } if ArithSubOpcode::from_byte(*sub_op)
                    .is_some_and(|kind| kind.meta().category == ArithCategory::TypeConversions) =>
                {
                    // A malformed conversion cannot supply even a partial call summary.
                    return BodyFacts::unknown(instructions.len());
                }
                I::Exp10 { dst, src, .. } | I::ScalarBitcast { dst, src, .. } |
                I::Not { dst, src }
                | I::UnaryI { dst, src, .. } | I::UnaryF { dst, src, .. } => {
                    use_input(*src, 8, &state);
                    write = Some((*dst, R::Value));
                }
                I::InitMemory { dst, .. } => {
                    write = Some((*dst, R::Value));
                }
                I::AtomicLoad { dst, ptr, .. } => {
                    use_input(*ptr, 2, &state);
                    write = Some((*dst, R::Value));
                }
                I::RetainCopy { dst, src, counter, .. } => {
                    // The selected native operation reads the wrapper object
                    // and updates the separate counter through its own place.
                    let object = sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::ValueInput(src.0)));
                    use_input(*src, if object { 1 } else { 8 }, &state);
                    use_input(*counter, 2, &state);
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((*dst, R::Value));
                }
                I::PtrWriteRecord { address, value, .. } => {
                    use_input(*address, 2, &state);
                    use_input(*value, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                    // The native transfer consumes the boxed owner and clears its word.
                    write = Some((*value, R::Value));
                }
                I::Spec { reg, expected_type } => {
                    // This annotation can select headerless record layout for its
                    // operand. It never mutates another register or heap storage.
                    use_input(*reg, 8, &state);
                    written_cell = state.cells.get(&reg.0).copied();
                    written_origin = state.parameter_origins.get(&reg.0).cloned();
                    let layout = sites.get(&pc).into_iter().flatten().find_map(|site| match *site {
                        ReferenceSiteKind::InlineRecordOutput { register, declaration, fields }
                            if register == reg.0 && declaration == *expected_type && fields > 1 =>
                                Some(R::InlineRecord { declaration, fields }),
                        _ => None,
                    });
                    write = Some((*reg, layout.unwrap_or(R::Unknown)));
                }
                I::Unpack { dst_start, tuple, count } => {
                    if dst_start.0.checked_add(u16::from(count.saturating_sub(1))).is_none() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // Capture before any destination can overwrite the tuple.
                    use_input(*tuple, 8, &state);
                    let cells = match state.raw(*tuple) {
                        R::PackedFields { count: width, cells } if width == *count && width <= 64 => cells,
                        _ => 0,
                    };
                    for (i, register) in verum_vbc::instruction::RegRange::new(*dst_start, *count).iter().enumerate() {
                        let field = if i < 64 && cells & (1_u64 << i) != 0 { R::PackedField } else { R::Unknown };
                        state.put(register, field);
                    }
                }
                I::Pack { dst, src_start, count } => {
                    if src_start.0.checked_add(u16::from(count.saturating_sub(1))).is_none() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // The receipt selects an operand, but the sidecar can be
                    // zero on some paths. Require its presence on every path.
                    let mut cells = 0_u64;
                    for (i, reg) in verum_vbc::instruction::RegRange::new(*src_start, *count).iter().enumerate() {
                        use_input(reg, 8, &state);
                        if *count <= 64 && state.cells.get(&reg.0) == Some(&true)
                            && sites.get(&pc).is_some_and(|markers| markers.contains(
                                &ReferenceSiteKind::PackedFieldCell { tuple: dst.0, source: reg.0, index: i as u8 }))
                        {
                            cells |= 1_u64 << i;
                        }
                    }
                    let tuple = if cells == 0 { R::Value } else { R::PackedFields { count: *count, cells } };
                    write = Some((*dst, tuple));
                }
                I::MemExtended { sub_op, operands } if *sub_op == Mem::PtrRead.to_byte() => {
                    // The selected LLVM read still takes its width at byte 2.
                    // Prove only envelopes for which both decoders agree.
                    let [_, _, width, stamp @ ..] = operands.as_slice() else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let Ok([dst, address]) = super::instruction::exact_operand_registers(&operands[..2]) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if dst.0 >= fd.register_count || address.0 >= fd.register_count {
                        return BodyFacts::unknown(instructions.len());
                    }
                    match (*width, stamp) {
                        (1 | 2 | 4 | 8, []) => {}
                        (size, [a, b, c, d]) if size > 8 && size.is_multiple_of(8) => {
                            let owner = TypeId(u32::from_le_bytes([*a, *b, *c, *d]));
                            if owner.is_builtin() || self.module.get_type(owner).is_none_or(|record|
                                record.id != owner || record.kind != verum_vbc::types::TypeKind::Record
                                    || record.fields.len() != usize::from(size / 8))
                            {
                                return BodyFacts::unknown(instructions.len());
                            }
                        }
                        _ => return BodyFacts::unknown(instructions.len()),
                    }
                    // Reading an address consumes only that operand. A new
                    // destination never inherits the previous word's origins.
                    use_input(address, 2, &state);
                    write = Some((dst, R::Unknown));
                }
                I::MemExtended { sub_op, operands }
                    if matches!(verum_vbc::instruction::MemSubOpcode::from_byte(*sub_op),
                        Some(verum_vbc::instruction::MemSubOpcode::PtrAddT
                            | verum_vbc::instruction::MemSubOpcode::PtrSubT)) =>
                {
                    let Some((_, registers)) = operands.split_last() else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let Ok([dst, pointer, count]) = super::instruction::exact_operand_registers(registers) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    // Computing an address reads its two operands; neither the
                    // original storage nor independent parameter words change.
                    use_input(pointer, 8, &state);
                    use_input(count, 8, &state);
                    write = Some((dst, R::Unknown));
                }
                I::MemExtended { sub_op, operands }
                    if verum_vbc::encoding::PackedArrayLayout::for_subopcode(*sub_op).is_some() =>
                {
                    use verum_vbc::encoding::PackedArrayLayout;
                    let Some(layout) = PackedArrayLayout::for_subopcode(*sub_op) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let Ok(array) = layout.decode(operands, &mut 0) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let [first, second, third] = array.regs;
                    use_input(second, 8, &state);
                    use_input(third, 8, &state);
                    if matches!(Mem::from_byte(*sub_op), Some(Mem::ByteArrayStore | Mem::TypedArrayStore)) {
                        // A store can affect aliased contents, but observes only its
                        // base, index and value. Other parameter words keep their identity.
                        use_input(first, 8, &state);
                        may_write = true;
                        state.invalidate_storage();
                    } else {
                        write = Some((first, R::Value));
                    }
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::GetStats.to_byte() =>
                {
                    let Ok(dst) = verum_vbc::encoding::decode_cbgr_stats_destination(operands, &mut 0) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if dst.0 >= fd.register_count {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // A fresh Pack of three words has no borrowed cells and
                    // retains no caller-owned inputs.
                    write = Some((dst, R::Value));
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::SliceLen.to_byte() =>
                {
                    let Ok([dst, slice]) = super::instruction::exact_operand_registers(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    // The emitted slice classifier only reads its input. Its
                    // different slice layouts still require the original word.
                    use_input(slice, 8, &state);
                    write = Some((dst, R::Value));
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefListElement.to_byte() =>
                {
                    let Ok(([dst, container, index], access)) =
                        verum_vbc::encoding::decode_element_projection(operands, &mut 0)
                    else { return BodyFacts::unknown(instructions.len()); };
                    use_input(container, 1, &state);
                    use_input(index, 8, &state);
                    let indexed = access == verum_vbc::encoding::ElementProjectionAccess::Mutable
                        && sites.get(&pc).is_some_and(|markers| markers.contains(&ReferenceSiteKind::SlotOutput(dst.0)));
                    let loaded = access != verum_vbc::encoding::ElementProjectionAccess::Mutable
                        && sites.get(&pc).is_some_and(|markers| markers.contains(&ReferenceSiteKind::LoadedElement(dst.0)));
                    write = Some((dst, if indexed { R::IndexedSlot } else if loaded { R::LoadedElement } else { R::Unknown }));
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte() =>
                {
                    let Ok(([dst, source, start, len], _)) =
                        verum_vbc::encoding::SliceProjectionLayout::decode(operands, &mut 0)
                    else { return BodyFacts::unknown(instructions.len()); };
                    let container = sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::ValueInput(source.0)))
                        && state.parameter_origins.get(&source.0).is_some_and(|origins|
                            origins.iter().all(|origin| {
                                let ty = &fd.params[usize::from(*origin)].type_ref;
                                let referent = match ty {
                                    TypeRef::Reference { inner, .. } => inner.as_ref(),
                                    ty => ty,
                                };
                                matches!(referent, TypeRef::Slice(_))
                                    || nominal(referent).is_some_and(|id|
                                        id == TypeId::LIST || id == TypeId::BYTE_LIST ||
                                        self.module.declared_runtime_carrier(id)
                                            == Some(verum_common::well_known_types::WellKnownType::List))
                            }));
                    use_input(source, if container { 1 } else { 8 }, &state);
                    use_input(start, 8, &state);
                    use_input(len, 8, &state);
                    write = Some((dst, R::Value));
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::CapAttenuate.to_byte() =>
                {
                    let mut cursor = 0;
                    let mut reg = || verum_vbc::encoding::decode_reg(operands, &mut cursor);
                    let (Ok(dst), Ok(src)) = (reg(), reg()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let Ok(bytes) = <[u8; 2]>::try_from(&operands[cursor..]) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let mask = u16::from_le_bytes(bytes);
                    let retained = sites.get(&pc).is_some_and(|markers| markers.contains(
                        &ReferenceSiteKind::PassthroughOutput { register: dst.0, source: src.0 }
                    ));
                    let value = if retained && mask & verum_vbc::value::Capabilities::READ != 0 {
                        match (state.raw(src), mask & verum_vbc::value::Capabilities::WRITE != 0) {
                            (R::ObjectFieldSlot | R::ReadOnlyFieldSlot, false) => R::ReadOnlyFieldSlot,
                            (R::MutableLocalSlot | R::SharedLocalSlot, false) => R::SharedLocalSlot,
                            (layout @ R::InlineRecord { .. }, false) => layout,
                            (value, true) => value,
                            _ => R::Unknown,
                        }
                    } else { R::Unknown };
                    written_cell = if retained && mask & verum_vbc::value::Capabilities::READ != 0 {
                        state.cells.get(&src.0).copied()
                    } else {
                        None
                    };
                    write = Some((dst, value));
                }
                I::Attenuate {
                    dst,
                    context,
                    capabilities,
                } => {
                    let retained = sites.get(&pc).is_some_and(|markers| {
                        markers.contains(&ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: context.0,
                        })
                    });
                    let can_write = verum_vbc::validate_attenuate_mask(*capabilities).ok();
                    let value = match (retained, can_write) {
                        (true, Some(false)) => match state.raw(*context) {
                            R::ObjectFieldSlot | R::ReadOnlyFieldSlot | R::Slot => {
                                R::ReadOnlyFieldSlot
                            }
                            R::MutableLocalSlot | R::SharedLocalSlot => R::SharedLocalSlot,
                            layout @ R::InlineRecord { .. } => layout,
                            _ => R::Unknown,
                        },
                        (true, Some(true)) => state.raw(*context),
                        _ => R::Unknown,
                    };
                    written_cell = if retained && can_write.is_some() {
                        state.cells.get(&context.0).copied()
                    } else {
                        None
                    };
                    write = Some((*dst, value));
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::MakeExclusive.to_byte() =>
                {
                    let mut cursor = 0;
                    let mut reg = || verum_vbc::encoding::decode_reg(operands, &mut cursor);
                    let (Ok(dst), Ok(src)) = (reg(), reg()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if cursor != operands.len() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    let retained = sites.get(&pc).is_some_and(|markers| {
                        markers.contains(&ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: src.0,
                        })
                    });
                    let value = if retained {
                        match state.raw(src) {
                            R::ReadOnlyFieldSlot | R::ObjectFieldSlot => R::ObjectFieldSlot,
                            R::SharedLocalSlot | R::MutableLocalSlot => R::MutableLocalSlot,
                            layout @ R::InlineRecord { .. } => layout,
                            _ => R::Unknown,
                        }
                    } else {
                        R::Unknown
                    };
                    written_cell = if retained {
                        state.cells.get(&src.0).copied()
                    } else {
                        None
                    };
                    write = Some((dst, value));
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::ToRawPtr.to_byte() =>
                {
                    let Ok((dst, src, layout)) = verum_vbc::encoding::decode_raw_pointer_operands(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if let Some(layout) = layout {
                        use_input(layout, 8, &state);
                    }
                    // An unchanged address still designates the selected field
                    // or local cell. Local slots keep their original access and scope.
                    use_input(src, 8, &state);
                    let preserved = sites.get(&pc).is_some_and(|sites| {
                        sites.contains(&ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: src.0,
                        })
                    });
                    let value = match state.registers.get(&src.0) {
                        Some(cell @ (R::ObjectFieldSlot | R::ReadOnlyFieldSlot | R::MutableLocalSlot | R::SharedLocalSlot)) if preserved => cell.clone(),
                        _ => R::Unknown,
                    };
                    write = Some((dst, value));
                }
                I::TextExtended { sub_op, operands } if *sub_op == TextSubOpcode::AppendReserved as u8 => {
                    let Ok([dst, out, src]) = verum_vbc::encoding::decode_text_append(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if [dst, out, src].iter().any(|r| r.0 >= fd.register_count) {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // Both borrows end inside the operation. The descriptor
                    // address stays stable, but its old extent is invalid.
                    for reg in [out, src] {
                        let descriptor = sites.get(&pc).is_some_and(|site|
                            site.contains(&ReferenceSiteKind::ValueInput(reg.0)));
                        use_input(reg, if descriptor { 1 } else { 8 }, &state);
                    }
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((dst, R::Value));
                }
                I::TextExtended { sub_op, operands } if *sub_op == TextSubOpcode::Slice as u8 => {
                    let Ok([dst, text, start, end]) = verum_vbc::encoding::decode_text_slice(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if [dst, text, start, end].iter().any(|r| r.0 >= fd.register_count) {
                        return BodyFacts::unknown(instructions.len());
                    }
                    let descriptor = sites.get(&pc).is_some_and(|site|
                        site.contains(&ReferenceSiteKind::ValueInput(text.0)));
                    use_input(text, if descriptor { 1 } else { 8 }, &state);
                    use_input(start, 8, &state);
                    use_input(end, 8, &state);
                    write = Some((dst, R::Value));
                }
                I::TextExtended { operands, .. } if reads_two_texts => {
                    let Ok([dst, lhs, rhs]) = verum_vbc::encoding::decode_text_ternary(operands, "binary Text") else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if [dst, lhs, rhs].iter().any(|r| r.0 >= fd.register_count) {
                        return BodyFacts::unknown(instructions.len());
                    }
                    for reg in [lhs, rhs] {
                        let descriptor = sites.get(&pc).is_some_and(|site|
                            site.contains(&ReferenceSiteKind::ValueInput(reg.0)));
                        use_input(reg, if descriptor { 1 } else { 8 }, &state);
                    }
                    write = Some((dst, R::Value));
                }
                I::TextExtended { sub_op, operands } if *sub_op == TextSubOpcode::Trim as u8 => {
                    let Ok([dst, text, mode]) = verum_vbc::encoding::decode_text_ternary(operands, "Text trim") else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if [dst, text, mode].iter().any(|r| r.0 >= fd.register_count) {
                        return BodyFacts::unknown(instructions.len());
                    }
                    let descriptor = sites.get(&pc).is_some_and(|site|
                        site.contains(&ReferenceSiteKind::ValueInput(text.0)));
                    use_input(text, if descriptor { 1 } else { 8 }, &state);
                    use_input(mode, 8, &state);
                    write = Some((dst, R::Value));
                }
                I::TextExtended { sub_op, operands } if *sub_op == TextSubOpcode::AdoptOwned as u8 => {
                    let Ok([dst, buffer, len, capacity]) = super::instruction::exact_operand_registers(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    // The new descriptor retains the supplied buffer. Its extents are
                    // scalar inputs. An unrelated mutable place keeps its origin.
                    use_input(buffer, 4, &state);
                    use_input(len, 8, &state);
                    use_input(capacity, 8, &state);
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((dst, R::Value));
                }
                I::TextExtended { sub_op, operands }
                    if reads_text_object || *sub_op == TextSubOpcode::TryZeroOwned as u8 || TextSubOpcode::from_byte(*sub_op)
                        .is_some_and(|op| op.meta().category == TextCategory::ConvertToText) =>
                {
                    let Ok([dst, src]) = super::instruction::exact_operand_registers(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let erases_text = *sub_op == TextSubOpcode::TryZeroOwned as u8;
                    let reads_descriptor = (reads_text_object || erases_text) && sites.get(&pc)
                        .is_some_and(|site| site.contains(&ReferenceSiteKind::ValueInput(src.0)));
                    use_input(src, if reads_descriptor { 1 } else { 8 }, &state);
                    if erases_text { may_write = true; }
                    write = Some((dst, R::Value));
                }
                I::Extended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::ExtendedSubOpcode::WriteStderr.to_byte() =>
                {
                    let Ok([src]) = super::instruction::exact_operand_registers(operands) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let reads_descriptor = sites.get(&pc)
                        .is_some_and(|site| site.contains(&ReferenceSiteKind::ValueInput(src.0)));
                    use_input(src, if reads_descriptor { 1 } else { 8 }, &state);
                    may_write = true;
                }
                I::Assert { cond, .. } => use_input(*cond, 8, &state),
                I::CloneTyped { dst, src, .. } if reads_text_object && sites.get(&pc)
                    .is_some_and(|site| site.contains(&ReferenceSiteKind::ValueInput(src.0))) =>
                {
                    use_input(*src, 1, &state);
                    write = Some((*dst, R::Value));
                }
                I::CloneTyped { dst, src, type_ref } => {
                    use_input(*src, 4, &state);
                    if verum_vbc::drop_plan::has_trivial_cleanup(type_ref) {
                        write = Some((*dst, state.raw(*src)));
                        written_origin = state.parameter_origins.get(&src.0).cloned();
                    } else if let Some(owner) = nominal(type_ref)
                        && sites.get(&pc).is_some_and(|markers| markers.contains(
                            &ReferenceSiteKind::FlatAggregateCopy { source: src.0, register: dst.0, owner }
                        ))
                    {
                        // A fresh flat record has no known sum payload, but
                        // its copy cannot invalidate an unrelated projection.
                        write = Some((*dst, state.value(*src).sum_words(self.module, owner)));
                    } else {
                        may_write = true;
                        state.invalidate_storage();
                        write = Some((*dst, R::Unknown));
                    }
                }
                I::BoundedInteger { dst, a, b, .. } | I::RemQuo { dst, a, b, .. } | I::BinaryI { dst, a, b, .. } | I::BinaryF { dst, a, b, .. }
                | I::CmpI { dst, a, b, .. } | I::CmpF { dst, a, b, .. }
                | I::CmpU { dst, a, b, .. } | I::Bitwise { dst, a, b, .. }
                | I::Concat { dst, a, b } => {
                    // The instruction reads these scalar words. It neither
                    // changes storage nor consumes any other parameter.
                    use_input(*a, 8, &state);
                    use_input(*b, 8, &state);
                    write = Some((*dst, R::Value));
                }
                I::ToString { dst, src } => {
                    // Formatting observes the source word and produces separate Text.
                    // A projected field does not expose the enclosing variant or peers.
                    // This alone proves nothing about the layout of the field.
                    use_input(*src, 8, &state);
                    write = Some((*dst, R::Value));
                }
                I::GetVariantDataRef { dst, variant, .. } => {
                    use_input(*variant, 1, &state);
                    write = Some((
                        *dst,
                        if sites.get(&pc).is_some_and(|sites| {
                            sites.contains(&ReferenceSiteKind::SlotOutput(dst.0))
                        }) {
                            if matches!(state.raw(*variant), R::ReadOnlyFieldSlot | R::SharedLocalSlot) {
                                R::ReadOnlyFieldSlot
                            } else {
                                R::ObjectFieldSlot
                            }
                        } else {
                            R::Unknown
                        },
                    ));
                }
                I::GetVariantData {
                    dst,
                    variant,
                    field,
                } => {
                    use_input(*variant, 1, &state);
                    write = Some((
                        *dst,
                        payload_projection(&state, &sites, pc, *dst, *variant, *field),
                    ));
                }
                I::AsVar { dst, value, .. } => {
                    use_input(*value, 1, &state);
                    write = Some((
                        *dst,
                        payload_projection(&state, &sites, pc, *dst, *value, 0),
                    ));
                }
                I::MakeVariantTyped {
                    dst,
                    type_id,
                    tag,
                    field_count,
                } if *field_count <= 64 => {
                    let mut variants = List::new();
                    variants.push((*tag, List::from_elem(R::Unknown, *field_count as usize)));
                    state.objects.insert(pc, R::Sum(TypeId(*type_id), variants));
                    if !state.sums.is_empty() {
                        written_sum = Some(SumOrigin::Fresh);
                    }
                    write = Some((*dst, R::Allocation(pc)));
                }
                I::SetVariantData {
                    variant,
                    field,
                    value,
                } => {
                    use_input(*value, 4, &state);
                    use_input(*variant, 1, &state);
                    let payload = state.value(*value);
                    if let R::Allocation(site) = state.raw(*variant) {
                        let updated = state
                            .objects
                            .get(&site)
                            .map(|object| replace_payload(object, *field as usize, &payload))
                            .unwrap_or(R::Unknown);
                        state.objects.insert(site, updated);
                    } else {
                        may_write = true;
                        state.invalidate_storage();
                    }
                }
                I::IsVar { dst, value, tag } => {
                    use_input(*value, 1, &state);
                    let subject = state.raw(*value);
                    let test = if dst != value && matches!(subject, R::Sum(..)) {
                        R::RegisterTest(*value, *tag)
                    } else {
                        R::Test(Heap::new(subject), *tag)
                    };
                    write = Some((*dst, test));
                }
                I::Jmp { offset } => {
                    let target = pc as i64 + i64::from(*offset);
                    edges.push((target as usize, state.clone()));
                    next = false;
                }
                I::JmpCmp { a, b, offset, .. } => {
                    use_input(*a, 8, &state);
                    use_input(*b, 8, &state);
                    edges.push(((pc as i64 + i64::from(*offset)) as usize, state.clone()));
                }
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                    let target = (pc as i64 + i64::from(*offset)) as usize;
                    let target = repeated_condition_target(instructions, pc, target);
                    use_input(*cond, 8, &state);
                    let mut yes = state.clone();
                    yes.assume_variant_test(*cond);
                    // On the opposite edge a returned sum cannot still be
                    // the tested constructor. Keep all remaining alternatives.
                    if let R::RegisterTest(subject, tag) = state.raw(*cond)
                        && let Some(R::Sum(_, variants)) = state.registers.get_mut(&subject.0)
                    {
                        variants.retain(|(actual, _)| *actual != tag);
                    }
                    if matches!(instruction, I::JmpIf { .. }) {
                        edges.push((target, yes));
                    } else {
                        edges.push((target, state.clone()));
                        state = yes;
                    }
                }
                I::Ret { value } => {
                    use_input(*value, 4, &state);
                    let result = state.value(*value);
                    returns = Some(
                        returns
                            .as_ref()
                            .map(|old| old.join(&result))
                            .unwrap_or(result),
                    );
                    next = false;
                }
                I::RetV => {
                    returns = Some(
                        returns
                            .as_ref()
                            .map(|old| old.join(&R::Value))
                            .unwrap_or(R::Value),
                    );
                    next = false;
                }
                I::TakePanic { message, file, line, column } => {
                    for register in [message, file, line, column] { state.put(*register, R::Value); }
                }
                I::PanicAt { message, file, line, column } => {
                    for register in [message, file, line, column] { use_input(*register, 8, &state); }
                    next = false;
                }
                I::PanicValue { message } => {
                    use_input(*message, 8, &state);
                    next = false;
                }
                I::Panic { .. } | I::Unreachable => next = false,
                I::TryBegin { handler_offset } => {
                    let handler = (pc as i64 + i64::from(*handler_offset)) as usize;
                    if readonly_handler_targets.contains(&handler) {
                        // Edge is emitted precisely at the protected read-only call.
                    } else if let Some(ref _active) = enclosing_handlers {
                        if !cleanups.contains_key(&handler) {
                            for uses in &mut parameter_uses { *uses |= 8; }
                        }
                        edges.push((handler, state.recovery_view(&addressed, false, true)));
                    } else if cleanups.contains_key(&handler) {
                        edges.push((handler, State::default()));
                    } else {
                        for uses in &mut parameter_uses { *uses |= 8; }
                        edges.push((handler, State::default()));
                    }
                }
                I::TryEnd => {}
                I::GetException { dst } => write = Some((*dst, R::Unknown)),
                I::DiscardException { dst } => {
                    // Native discard frees only the runtime-owned panic packet
                    // and its Text fields. A raw throw runs no user destructor.
                    state.invalidate_heap();
                    write = Some((*dst, R::Value));
                }
                I::Throw { error } => {
                    use_input(*error, 4, &state);
                    next = false;
                }
                I::RethrowException => next = false,
                // A function-scoped provider publishes its exact word to the
                // context stack. Keep that word opaque, invalidate aliased
                // storage, and continue collecting later local borrow receipts.
                // No analogous inference is made for a nonzero body offset.
                I::CtxProvide { value, body_offset: 0, .. } => {
                    if value.0 >= fd.register_count {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(*value, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::CtxEnd => {
                    may_write = true;
                    state.invalidate_storage();
                }
                I::TailCall { .. }
                | I::Switch { .. }
                | I::CtxProvide { .. } => return BodyFacts::unknown(instructions.len()),
                I::CallM { dst, receiver, args, .. } if sites.get(&pc).is_some_and(|markers|
                    markers.iter().any(|site| matches!(site, ReferenceSiteKind::ObjectMethodArms { .. }))) => {
                    let arms = object_calls.get(&pc).map_or(&[][..], |calls| calls.as_slice());
                    let registers: List<_> = std::iter::once(*receiver)
                        .chain((0..args.count).map(|i| Reg(args.start.0 + u16::from(i)))).collect();
                    let complete = !arms.is_empty()
                        && sites[&pc].contains(&ReferenceSiteKind::ObjectMethodArms {
                            receiver: receiver.0, count: arms.len(),
                        })
                        && arms.iter().all(|(_, receipt)| receipt.arguments.len() == registers.len());
                    let mut writes = !complete;
                    use_input(*receiver, 1, &state);
                    if complete {
                        // Only the header lookup consumes the current object. Each
                        // selected method can independently require its storage cell.
                        // The switch shares one VBC argument setup. A native arm can
                        // use its private spill only when all physical operands carry
                        // those same registers, including the receiver.
                        let private_spill = private_spill_argument(instructions, pc, &branch_targets, &sites,
                            registers.iter().copied().map(Some));
                        for (target, receipt) in arms {
                            let body = self.emitted_body(*target);
                            let private_input = private_spill.filter(|_| receipt.arguments.iter()
                                .zip(&registers).all(|(arg, reg)| arg.carrier_register() == Some(*reg)));
                            writes |= body.may_write;
                            for (index, &reg) in registers.iter().enumerate() {
                                if !matches!(receipt.arguments[index].view, ArgumentView::Register(source) if source == reg.0) {
                                    use_input(reg, 8, &state);
                                    continue;
                                }
                                let demand = body.parameter_uses.get(index).copied().unwrap_or(8);
                                use_input(reg, demand, &state);
                                let value = state.value(reg);
                                let reads_shared = matches!(value, R::SharedLocalSlot | R::ReadOnlyFieldSlot)
                                    && (!body.may_write || (private_input == Some(index)
                                        && self.immutable_reference_parameter(*target, index)));
                                if demand == 1 && (value.permits_object_view() || reads_shared) {
                                    call_inputs.entry(pc).or_default().entry(*target).or_default().insert(index, matches!(value, R::IndexedSlot));
                                } else if mixed_inputs::observes_mixed(demand)
                                    && let Some(place) = value.incoming_place()
                                {
                                    receiving_cells.entry(pc).or_default().entry(*target).or_default().insert(index, place);
                                }
                            }
                        }
                    } else {
                        for reg in &registers { use_input(*reg, 8, &state); }
                    }
                    if complete {
                        let header = state.value(*receiver);
                        if header.permits_object_view() || matches!(header, R::SharedLocalSlot | R::ReadOnlyFieldSlot) {
                            value_inputs.entry(pc).or_default().insert(receiver.0, matches!(header, R::IndexedSlot));
                        }
                    }
                    if writes {
                        may_write = true;
                        state.invalidate_storage();
                    }
                    write = Some((*dst, R::Unknown));
                }
                I::Call { dst, args, .. } | I::CallG { dst, args, .. } | I::CallM { dst, args, .. } => {
                    let result = if let Some((id, receipt)) = calls.get(&pc) {
                        let recursive = self.active.contains(id) && !multiple_calls.contains(&pc);
                        let callee = self.emitted_body(*id);
                        // The missing value arm of a projection may end in a
                        // chain of calls. Only a single selected direct edge
                        // with a proved terminal body can stop propagation.
                        // TryBegin already contributed its recovery edge.
                        if callee.no_normal_return && matches!(instruction, I::Call { .. })
                            && !multiple_calls.contains(&pc)
                            && receipt.arguments.len() == usize::from(args.count)
                        {
                            next = false;
                        }
                        if callee.parameter_uses.contains(&foreign_records::C_RECORD_INPUT)
                            && receipt.arguments.len() == usize::from(args.count)
                            && let Some(index) = private_spill_argument(
                                instructions, pc, &branch_targets, &sites, args.iter().map(Some),
                            )
                            && callee.parameter_uses.get(index) == Some(&foreign_records::C_RECORD_INPUT)
                        {
                            private_foreign_spills.insert(pc, (*id, index));
                        }
                        let private_spill = if callee.may_write && callee.parameter_uses.contains(&1) {
                            private_spill_argument(instructions, pc, &branch_targets, &sites,
                                receipt.arguments.iter().map(|arg| arg.carrier_register()))
                        } else { None };
                        let inputs: List<_> = receipt
                            .arguments
                            .iter()
                            .enumerate()
                            .map(|(index, argument)| {
                                let (reg, mut value) = match argument.view {
                                    ArgumentView::Register(reg) => (reg, state.value(Reg(reg))),
                                    ArgumentView::TemporaryCell(reg) => (reg, R::Slot),
                                    ArgumentView::FieldCellOrRegister(reg) => (
                                        reg,
                                        match state.cells.get(&reg) {
                                            Some(true) => match state.raw(Reg(reg)) {
                                                place @ (R::ReadOnlyFieldSlot | R::SharedLocalSlot) => place,
                                                _ => R::Slot,
                                            },
                                            Some(false) => state.value(Reg(reg)),
                                            None => R::Unknown,
                                        },
                                    ),
                                    ArgumentView::Adjusted(reg) => (reg, R::Unknown),
                                };
                                let demand = callee.parameter_uses.get(index).copied().unwrap_or(8);
                                if matches!(argument.view, ArgumentView::TemporaryCell(_))
                                    && !multiple_calls.contains(&pc) && demand == 2 && !callee.may_write
                                    && matches!(state.registers.get(&reg), Some(R::ObjectFieldSlot | R::ReadOnlyFieldSlot))
                                {
                                    field_spills.entry(pc).or_default().entry(*id).or_default().insert(index, reg);
                                }
                                if recursive && argument.carrier_register().is_some()
                                    && let Some(place) = value.incoming_place()
                                {
                                    recursive_inputs.entry(pc).or_default().entry(*id).or_default().insert(index, place);
                                }
                                if mixed_inputs::observes_mixed(demand)
                                    && matches!(argument.view, ArgumentView::Register(_))
                                {
                                    if let Some(incoming) = value.incoming_place() {
                                        receiving_cells.entry(pc).or_default().entry(*id).or_default().insert(index, incoming);
                                    } else if value == R::LoadedField && state.cells.get(&reg) == Some(&true) {
                                        projected_inputs.entry(pc).or_default().entry(*id).or_default().insert(index, reg);
                                    }
                                }
                                // An adapted cell is not the caller register's carrier.
                                let identity = matches!(argument.view, ArgumentView::Register(_))
                                    || (matches!(
                                        argument.view,
                                        ArgumentView::FieldCellOrRegister(_)
                                    ) && state.cells.get(&reg) == Some(&false));
                                // State::put restores the parameter origin on the returned
                                // register. A carrier adaptation, a join or any other use
                                // of the parameter inside the callee defeats this proof.
                                let forwarded = identity && demand == 4 && index == 0
                                    && receipt.arguments.len() == 1 && receipt.result_view == ResultView::Word
                                    && !multiple_calls.contains(&pc) && !callee.may_write
                                    && matches!(callee.result, R::Parameter(0, _))
                                    && matches!(value, R::Parameter(origin, _)
                                        if state.parameter_origins.get(&reg).is_some_and(|origins|
                                            origins.len() == 1 && origins.contains(&origin)))
                                    && self.declaration(*id).is_some_and(shared_identity_body);
                                if !forwarded {
                                    use_input(Reg(reg), if identity { demand } else { 8 }, &state);
                                }
                                // Aliased shared storage must remain live across effects. A
                                // private spill reaches only this object-consuming argument,
                                // so writes through other inputs cannot replace its word.
                                let reads_shared = matches!(value, R::SharedLocalSlot | R::ReadOnlyFieldSlot)
                                    && (!callee.may_write || private_spill == Some(index)
                                        || callee.entry_reads.get(index) == Some(&true))
                                    && self.immutable_reference_parameter(*id, index);
                                if demand == 1 && (value.permits_object_view() || reads_shared) {
                                    call_inputs.entry(pc).or_default().entry(*id).or_default().insert(index, matches!(value, R::IndexedSlot));
                                    value = R::Unknown; // contents are not another proved cell
                                }
                                value
                            })
                            .collect();
                        let result = callee.result.substitute(&inputs, 0);
                        if callee.may_write {
                            may_write = true;
                            state.invalidate_storage();
                        }
                        match receipt.result_view {
                            ResultView::Word => result,
                            ResultView::LoadedSlot | ResultView::Opaque => R::Unknown,
                        }
                    } else {
                        // An opaque call can inspect its actual operands and mutate
                        // published storage. Unrelated parameters keep their carrier.
                        if let I::CallM { receiver, .. } = instruction {
                            use_input(*receiver, 8, &state);
                        }
                        for reg in args.iter() { use_input(reg, 8, &state); }
                        may_write = true;
                        state.invalidate_storage();
                        R::Unknown
                    };
                    if matches!(result, R::Sum(..)) {
                        written_sum = Some(SumOrigin::Received);
                    }
                    write = Some((*dst, result));
                }
                I::GetF { dst, obj, field_idx } => {
                    use_input(*obj, 1, &state);
                    let boxed_load = sites.get(&pc).is_some_and(|sites| sites.contains(
                        &ReferenceSiteKind::BoxedWordField { base: obj.0, field: *field_idx },
                    ));
                    let layout = state.raw(*obj).owner().filter(|_| boxed_load)
                        .and_then(|owner| counted_allocation_field(self.module, owner, *field_idx));
                    let stored = boxed_load && self.borrowed_fields.contains(&(instance, pc));
                    write = Some((*dst, if stored { R::Slot } else { layout.unwrap_or(R::Unknown) }));
                }
                I::Len { dst, arr, .. } => {
                    // A packed extent can be constant. Only a native length read
                    // with a value input needs the selected container object.
                    if sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::ValueInput(arr.0)))
                    {
                        use_input(*arr, 1, &state);
                    }
                    write = Some((*dst, R::Value));
                }
                I::GetE { dst, arr, idx } => {
                    // The selected indexed access reads only the container and index.
                    // Its element may itself be a reference with an unknown carrier.
                    let container = sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::ValueInput(arr.0)));
                    use_input(*arr, if container { 1 } else { 8 }, &state);
                    use_input(*idx, 8, &state);
                    write = Some((*dst, R::Unknown));
                }
                I::SetE { arr, idx, value } => {
                    let container = sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::ValueInput(arr.0)));
                    use_input(*arr, if container { 1 } else { 8 }, &state);
                    use_input(*idx, 8, &state);
                    use_input(*value, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::Ref { dst, src } => {
                    let value = if sites.get(&pc).is_some_and(|sites| {
                        sites.contains(&ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: src.0,
                        })
                    }) {
                        written_origin = state.parameter_origins.get(&src.0).cloned();
                        match state.raw(*src) {
                            R::ObjectFieldSlot | R::ReadOnlyFieldSlot | R::Slot => {
                                R::ReadOnlyFieldSlot
                            }
                            R::MutableLocalSlot | R::SharedLocalSlot => R::SharedLocalSlot,
                            R::IndexedSlot => {
                                use_input(*src, 8, &state);
                                R::Unknown
                            }
                            other => other,
                        }
                    } else {
                        use_input(*src, 8, &state);
                        let shared_slot = sites.get(&pc).is_some_and(|sites| {
                            sites.contains(&ReferenceSiteKind::FreshSharedSpill(dst.0))
                                || sites.contains(&ReferenceSiteKind::SlotOutput(dst.0))
                        });
                        if shared_slot {
                            R::SharedLocalSlot
                        } else {
                            R::Unknown
                        }
                    };
                    write = Some((*dst, value));
                }
                I::CmpG { dst, a, b, .. } => {
                    use_input(*a, 8, &state);
                    use_input(*b, 8, &state);
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((*dst, R::Value));
                }
                I::DerefWideRef { dst, reference } => {
                    use_input(*reference, 2, &state);
                    write = Some((*dst, R::Value));
                }
                I::HeapSlot { dst, address, action, .. } => {
                    use verum_vbc::instruction::HeapSlotAction;
                    use_input(*address, 2, &state);
                    if matches!(action, HeapSlotAction::Borrow { .. }) {
                        let slot = sites.get(&pc).is_some_and(|sites|
                            sites.contains(&ReferenceSiteKind::SlotOutput(dst.0)));
                        write = Some((*dst, if slot { R::Slot } else { R::Unknown }));
                    } else {
                        if let Some(value) = action.initializer() { use_input(value, 4, &state); }
                        may_write = true;
                        state.invalidate_storage();
                        write = Some((*dst, if *action == HeapSlotAction::TryReleaseCallable { R::Value } else { R::Unknown }));
                    }
                }
                I::Deref { dst, ref_reg } => {
                    let identity = sites.get(&pc).is_some_and(|sites| {
                        sites.contains(&ReferenceSiteKind::ValueInput(ref_reg.0))
                    });
                    use_input(*ref_reg, if identity { 1 } else { 2 }, &state);
                    let value = state.value(*ref_reg);
                    let words = match value.owner() {
                        Some(owner) if identity || sites.get(&pc).is_some_and(|markers| markers.contains(
                            &ReferenceSiteKind::CheckedObjectDeref {
                                source: ref_reg.0, register: dst.0, owner,
                            }
                        )) => value.sum_words(self.module, owner),
                        _ => R::Unknown,
                    };
                    write = Some((*dst, words));
                }
                // A mutable reborrow can pass through an existing place. Follow
                // only the exact emitted input/output pair: a spill or a fresh
                // slot is not evidence that the source address was forwarded.
                I::RefMut { dst, src } | I::RefObj { dst, src } => {
                    let value = if sites.get(&pc).is_some_and(|sites| {
                        sites.contains(&ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: src.0,
                        })
                    }) {
                        written_origin = state.parameter_origins.get(&src.0).cloned();
                        state.raw(*src)
                    } else {
                        use_input(*src, 8, &state);
                        if sites
                            .get(&pc)
                            .is_some_and(|sites| sites.contains(&ReferenceSiteKind::SlotOutput(dst.0)))
                        {
                            R::MutableLocalSlot
                        } else {
                            R::Unknown
                        }
                    };
                    write = Some((*dst, value));
                }
                I::StaticSlotRef { dst, mutable, .. } => {
                    let markers = sites.get(&pc);
                    let representation = if markers.is_some_and(|m| m.contains(&ReferenceSiteKind::StaticObjectOutput(dst.0))) {
                        R::Value
                    } else if markers.is_some_and(|m| m.contains(&ReferenceSiteKind::SlotOutput(dst.0))) {
                        if *mutable { R::Slot } else { R::ReadOnlyFieldSlot }
                    } else {
                        R::Unknown
                    };
                    write = Some((*dst, representation));
                }
                I::RefLocal { dst, src }
                | I::RefChecked { dst, src, .. }
                | I::RefUnsafe { dst, src, .. } => {
                    use_input(*src, 8, &state);
                    let slot = if !sites.get(&pc).is_some_and(|sites|
                        sites.contains(&ReferenceSiteKind::SlotOutput(dst.0)))
                    {
                        R::Unknown
                    } else if matches!(instruction, I::RefChecked { mutable: false, .. }
                        | I::RefUnsafe { mutable: false, .. })
                    {
                        R::SharedLocalSlot
                    } else {
                        R::MutableLocalSlot
                    };
                    write = Some((*dst, slot));
                }
                I::SetF { obj, value, .. } => {
                    use_input(*obj, 1, &state);
                    // A proven stored record borrow consumes the place. The
                    // mixed-input pass can then read that place at prior GetF
                    // observations while leaving the original address live.
                    // Conversely, storing a local record slot into a raw-pointer
                    // aggregate field (`&unsafe mut Record`) materializes the
                    // heap object address so cross-function readers see `Record*`.
                    let demand = if self.borrowed_fields.contains(&(instance, pc)) {
                        2
                    } else if sites.get(&pc).is_some_and(|markers| {
                        markers.contains(&ReferenceSiteKind::ValueInput(value.0))
                    }) {
                        1
                    } else {
                        4
                    };
                    use_input(*value, demand, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::DerefMut { ref_reg, value } => {
                    use_input(*ref_reg, 2, &state);
                    use_input(*value, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::MemExtended { sub_op, operands } if *sub_op == Mem::Swap.to_byte() => {
                    let mut cursor = 0;
                    let mut operand = || verum_vbc::encoding::decode_reg(operands, &mut cursor);
                    let (Ok(left), Ok(right)) = (operand(), operand()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if cursor != operands.len() { return BodyFacts::unknown(instructions.len()); }
                    use_input(left, 2, &state);
                    use_input(right, 2, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::MemExtended { sub_op, operands } if *sub_op == Mem::DerefScalarRef.to_byte() => {
                    let mut pos = 0;
                    let mut reg = || verum_vbc::encoding::decode_reg(operands, &mut pos);
                    let (Ok(dst), Ok(source)) = (reg(), reg()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let [representation] = operands[pos..] else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if verum_vbc::module::CType::narrow_scalar(TypeId(u32::from(representation))).is_none() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(source, 2, &state);
                    if state.raw(source) == R::LoadedElement {
                        preloaded_scalars.insert(pc, source.0);
                    }
                    write = Some((dst, R::Value));
                }
                I::MemExtended { sub_op, operands } if *sub_op == Mem::DerefValue as u8 => {
                    let mut cursor = 0;
                    let mut operand = || verum_vbc::encoding::decode_reg(operands, &mut cursor);
                    let (Ok(dst), Ok(source)) = (operand(), operand()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if cursor != operands.len() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(source, 2, &state);
                    let slot = sites.get(&pc).is_some_and(|sites|
                        sites.contains(&ReferenceSiteKind::SlotOutput(dst.0)));
                    write = Some((dst, if !slot { R::Unknown }
                        else if matches!(state.raw(source), R::IndexedSlot) { R::IndexedSlot }
                        else { R::Slot }));
                }
                I::MemExtended { sub_op, operands } if matches!(
                    Mem::from_byte(*sub_op),
                    Some(Mem::ListStorageStride
                        | Mem::ListStorageEmptyLike
                        | Mem::ListStorageRead
                        | Mem::ListStorageWrite
                        | Mem::ListStorageMove
                        | Mem::ListStorageTransfer
                        | Mem::ListStorageResize
                        | Mem::DequeStorageResize
                        | Mem::DequeStorageTake
                        | Mem::DequeStorageWrite
                        | Mem::DequeStorageRef
                        | Mem::DequeStorageRefMut
                        | Mem::DequeStorageSlice
                        | Mem::DequeStorageSliceMut)
                ) => {
                    let operation = Mem::from_byte(*sub_op);
                    let mut position = 0;
                    let mut operand = || verum_vbc::encoding::decode_reg(operands, &mut position);
                    let (Ok(dst), Ok(owner)) = (operand(), operand()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    use_input(owner, 1, &state);
                    if !matches!(operation, Some(Mem::ListStorageStride | Mem::ListStorageEmptyLike)) {
                        let Ok(index) = operand() else { return BodyFacts::unknown(instructions.len()); };
                        use_input(index, 8, &state);
                    }
                    if matches!(operation, Some(Mem::ListStorageWrite | Mem::DequeStorageWrite)) {
                        let Ok(value) = operand() else { return BodyFacts::unknown(instructions.len()); };
                        use_input(value, 4, &state);
                    }
                    if operation == Some(Mem::ListStorageTransfer) {
                        let (Ok(src_owner), Ok(src_off), Ok(count)) = (operand(), operand(), operand()) else {
                            return BodyFacts::unknown(instructions.len());
                        };
                        use_input(src_owner, 1, &state);
                        use_input(src_off, 8, &state);
                        use_input(count, 8, &state);
                    }
                    if matches!(operation, Some(Mem::ListStorageMove | Mem::DequeStorageSlice | Mem::DequeStorageSliceMut)) {
                        let Ok(offset_or_count) = operand() else { return BodyFacts::unknown(instructions.len()); };
                        use_input(offset_or_count, 8, &state);
                    }
                    if operation == Some(Mem::ListStorageMove) {
                        let Ok(count) = operand() else { return BodyFacts::unknown(instructions.len()); };
                        use_input(count, 8, &state);
                    }
                    if position != operands.len() { return BodyFacts::unknown(instructions.len()); }
                    let mutates = matches!(operation, Some(Mem::ListStorageWrite | Mem::ListStorageMove
                        | Mem::ListStorageTransfer | Mem::ListStorageResize | Mem::DequeStorageTake
                        | Mem::DequeStorageWrite | Mem::DequeStorageResize));
                    if mutates {
                        may_write = true;
                        state.invalidate_storage();
                    }
                    let projects_slot = sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::SlotOutput(dst.0)));
                    let result = match operation {
                        Some(Mem::DequeStorageRef) if projects_slot => R::ReadOnlyFieldSlot,
                        Some(Mem::DequeStorageRefMut) if projects_slot => R::Slot,
                        _ => R::Unknown,
                    };
                    write = Some((dst, result));
                }
                I::MemExtended { sub_op, operands }
                    if *sub_op == Mem::MapProbeHash as u8 => {
                    let mut pos = 0;
                    let mut reg = || verum_vbc::encoding::decode_reg(operands, &mut pos);
                    let (Ok(dst), Ok(entries), Ok(cap), Ok(start_probed), Ok(target_hash)) =
                        (reg(), reg(), reg(), reg(), reg())
                    else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if pos + 2 != operands.len() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(entries, 1, &state);
                    use_input(cap, 8, &state);
                    use_input(start_probed, 8, &state);
                    use_input(target_hash, 8, &state);
                    write = Some((dst, R::Unknown));
                }
                I::MemExtended { sub_op, operands }
                    if *sub_op == Mem::ListFill as u8 => {
                    let mut pos = 0;
                    let mut reg = || verum_vbc::encoding::decode_reg(operands, &mut pos);
                    let (Ok(list_r), Ok(val_r), Ok(cnt_r)) = (reg(), reg(), reg()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if pos != operands.len() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    use_input(list_r, 1, &state);
                    use_input(val_r, 4, &state);
                    use_input(cnt_r, 8, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::MemExtended { sub_op, operands }
                    if *sub_op == Mem::Replace as u8 => {
                    let mut pos = 0;
                    let mut reg = || verum_vbc::encoding::decode_reg(operands, &mut pos);
                    let (Ok(dst), Ok(place), Ok(value)) = (reg(), reg(), reg()) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if pos != operands.len() { return BodyFacts::unknown(instructions.len()); }
                    use_input(place, 2, &state);
                    // Descriptor exchange observes the current object at a
                    // mutable place. A scalar exchange only consumes the cell.
                    if sites.get(&pc).is_some_and(|site|
                        site.contains(&ReferenceSiteKind::ValueInput(place.0)))
                    {
                        use_input(place, 1, &state);
                    }
                    use_input(value, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((dst, R::Unknown));
                }
                I::CallClosure { dst, closure, args } | I::CallClosureTyped { dst, closure, args, .. } => {
                    // The callee can write through published storage and every
                    // actual argument. Its unknown return has no representation proof.
                    use_input(*closure, 8, &state);
                    for reg in args.iter() { use_input(reg, 8, &state); }
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((*dst, R::Unknown));
                }
                I::NewClosure { dst, captures, .. } => {
                    for &reg in captures { use_input(reg, 8, &state); }
                    may_write = true;
                    state.invalidate_storage();
                    write = Some((*dst, R::Value));
                }
                I::DropTyped { src, type_ref } if verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {
                    // Retiring this register observes neither its bits nor any other parameter.
                    write = Some((*src, R::Value));
                }
                I::DropTyped { src, .. } => {
                    use_input(*src, 4, &state);
                    may_write = true;
                    let structural = sites.get(&pc).into_iter().flatten().find_map(|site| match site {
                        ReferenceSiteKind::TupleSumDrop { source, owner } if *source == src.0 => Some(*owner),
                        _ => None,
                    });
                    if let Some(owner) = structural {
                        state.retire_tuple_sum(*src, owner);
                    } else {
                        state.invalidate_storage();
                    }
                    write = Some((*src, R::Value));
                }
                I::DropRef { src } => {
                    use_input(*src, 8, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                // CBGR validates the original reference. Loading its pointee
                // before this check would validate a different word.
                I::ChkRef { ref_reg } => use_input(*ref_reg, 2, &state),
                I::Nop | I::LocalStorage { .. } | I::SetCallWitness { .. } | I::BindMethodReceiver { .. } | I::BindProtocolReceiver { .. } => {}
                I::FfiExtended { .. } if sites.get(&pc).is_some_and(|markers|
                    markers.iter().any(|marker| matches!(marker, ReferenceSiteKind::ForeignCallResult(_)))) => {
                    let markers = &sites[&pc];
                    for marker in markers {
                        match *marker {
                            ReferenceSiteKind::ForeignInput(reg) => use_input(Reg(reg), 8, &state),
                            ReferenceSiteKind::ForeignRecordInput { register, .. } =>
                                use_input(Reg(register), foreign_records::C_RECORD_INPUT, &state),
                            ReferenceSiteKind::ForeignWriteback(reg) => use_input(Reg(reg), 8, &state),
                            _ => {}
                        }
                    }
                    // Foreign code may write through an earlier escape or a global. Keep
                    // only argument origins so later uses of untouched register words
                    // still contribute to the calling convention. Forget every layout.
                    may_write = true;
                    state = State {
                        parameter_origins: std::mem::take(&mut state.parameter_origins),
                        ..State::default()
                    };
                    for marker in markers {
                        if let ReferenceSiteKind::ForeignWriteback(reg) | ReferenceSiteKind::ForeignCallResult(reg) = *marker {
                            state.parameter_origins.remove(&reg);
                        }
                    }
                }
                I::FfiExtended { sub_op, .. } if matches!(
                    verum_vbc::instruction::SystemSubOpcode::from_byte(*sub_op),
                    Some(verum_vbc::instruction::SystemSubOpcode::MarshalToC | verum_vbc::instruction::SystemSubOpcode::MarshalFromC)
                ) && sites.get(&pc).is_some_and(|markers|
                    markers.iter().any(|marker| matches!(marker, ReferenceSiteKind::PassthroughOutput { .. }))) => {
                    for marker in &sites[&pc] {
                        if let ReferenceSiteKind::PassthroughOutput { register, source } = *marker {
                            write = Some((Reg(register), state.raw(Reg(source))));
                            written_cell = state.cells.get(&source).copied();
                            written_origin = state.parameter_origins.get(&source).cloned();
                        }
                    }
                }
                I::FfiExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::SystemSubOpcode::StructFieldStore.to_byte() =>
                {
                    let Ok(([value, address], _)) =
                        verum_vbc::encoding::ForeignScalarField::decode(operands, &mut 0)
                    else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    if address.0 >= fd.register_count || value.0 >= fd.register_count {
                        return BodyFacts::unknown(instructions.len());
                    }
                    // A raw field store publishes its value and changes the
                    // pointed-to storage. It cannot read unrelated arguments.
                    use_input(address, 2, &state);
                    use_input(value, 4, &state);
                    may_write = true;
                    state.invalidate_storage();
                }
                I::FfiExtended { sub_op, operands }
                    if *sub_op == verum_vbc::instruction::SystemSubOpcode::StructFieldAddr as u8 =>
                {
                    let Ok(([dst, base], _, _)) = verum_vbc::encoding::decode_field_address(operands, &mut 0) else {
                        return BodyFacts::unknown(instructions.len());
                    };
                    let boxed = sites.get(&pc).is_some_and(|markers|
                        markers.contains(&ReferenceSiteKind::SlotOutput(dst.0))
                            && markers.contains(&ReferenceSiteKind::ValueInput(base.0))
                    );
                    use_input(base, if boxed { 1 } else { 8 }, &state);
                    write = Some((dst, if boxed { R::ObjectFieldSlot } else { R::Unknown }));
                }
                // Unhandled writes/effects are a barrier, never a stale fact.
                I::CbgrExtended { .. } | I::FfiExtended { .. }
                    if sites.get(&pc).is_some_and(|sites| {
                        sites
                            .iter()
                            .any(|site| matches!(site, ReferenceSiteKind::FieldOutput { .. }))
                    }) =>
                {
                    for site in &sites[&pc] {
                        if let ReferenceSiteKind::FieldOutput {
                            register,
                            base,
                            slot,
                        } = site
                        {
                            use_input(Reg(*base), 1, &state);
                            write =
                                Some((Reg(*register), if *slot { R::ObjectFieldSlot } else { R::LoadedField }));
                            written_cell = Some(true);
                        }
                    }
                }
                _ => {
                    for uses in &mut parameter_uses {
                        *uses |= 8;
                    }
                    may_write = true;
                    state = State::default();
                    if let Some(Some(handler)) =
                        enclosing_handlers.as_ref().and_then(|active| active.get(pc).copied())
                    {
                        edges.push((handler, State::default()));
                    }
                }
            }
            any_write |= may_write;
            state.after_write |= may_write;
            if may_write && !addressed.is_empty() {
                for &reg in &addressed {
                    state.registers.remove(&reg);
                    state.cells.remove(&reg);
                }
            }
            if let Some((dst, mut value)) = write {
                if !value.bounded() {
                    value = R::Unknown;
                }
                state.put(dst, value);
                if let Some(origin) = written_sum {
                    state.sums.insert(dst.0, origin);
                }
                if let Some(origin) = written_origin {
                    state.parameter_origins.insert(dst.0, origin);
                }
                if cleanup_owners.contains(&dst)
                    && let Some(origins) = state.parameter_origins.get(&dst.0)
                {
                    for &origin in origins { parameter_uses[usize::from(origin)] |= 4; }
                }
                if let Some(cell) = written_cell {
                    state.cells.insert(dst.0, cell);
                } else {
                    state.cells.remove(&dst.0);
                }
            }
            if next {
                if pc + 1 < instructions.len() {
                    edges.push((pc + 1, state));
                } else {
                    fallthrough = true;
                }
            }
            for (target, mut incoming) in edges {
                if target <= pc {
                    // A new iteration can allocate a different object at the
                    // same instruction. A word's carrier and argument origins
                    // survive, but a previous allocation's tag cannot prove it.
                    incoming.registers.retain(|_, value| {
                        matches!(value, R::Value | R::LoadedElement | R::LoadedField | R::Slot | R::IndexedSlot | R::ObjectFieldSlot | R::ReadOnlyFieldSlot | R::MutableLocalSlot | R::SharedLocalSlot | R::Parameter(..))
                    });
                    incoming.guards.clear();
                    incoming.sums.clear();
                    incoming.objects.clear();
                }
                if branch_targets.contains(&target) {
                    if let Some(old) = entries.get(&target) {
                        if old == &incoming {
                            continue;
                        }
                        let joined = old.join(&incoming);
                        if joined == *old {
                            continue;
                        }
                        incoming = joined;
                    }
                    if !incoming.bounded() {
                        return BodyFacts::unknown(instructions.len());
                    }
                    entries.insert(target, incoming.clone());
                }
                pending.insert(target, incoming);
            }
        }
        let no_normal_return = fd.return_type == TypeRef::Concrete(TypeId::NEVER)
            && returns.is_none() && !fallthrough;
        let result = returns.unwrap_or(R::Unknown);
        let result = if result.bounded() { result } else { R::Unknown };
        // Never retain a partial path proof after a failed analysis.
        if !recursive_inputs.is_empty() {
            self.recursive_inputs.insert(instance, recursive_inputs);
        }
        BodyFacts {
            result,
            value_inputs,
            preloaded_scalars,
            headerless_fields,
            parameter_uses,
            call_inputs,
            private_foreign_spills,
            receiving_cells,
            projected_inputs,
            field_spills,
            may_write: any_write,
            entry_reads,
            no_normal_return,
        }
    }
}

mod borrowed_text;
mod borrowed_fields {
    //! Prove the representation of a stored mutable record borrow from the
    //! complete set of selected calls. The field declaration only selects a
    //! candidate. Every path must end at a local cell issued by native lowering.
    use super::*;
    use verum_llvm::values::AsValueRef;
    use verum_vbc::types::{CbgrTier, Mutability, TypeKind};

    pub(super) fn field_owner(module: &VbcModule, fd: &FunctionDescriptor, reg: Reg, field: u32) -> Option<TypeId> {
        let TypeRef::Reference { inner, tier: CbgrTier::Tier0, .. } =
            fd.semantic_parameter_types()?.get(usize::from(reg.0))?.as_ref()?
        else {
            return None;
        };
        let owner = module.get_type(match inner.as_ref() {
            TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => *id,
            _ => return None,
        })?;
        let selected = owner.fields.get(field as usize)?;
        let TypeRef::Reference { inner, tier: CbgrTier::Tier0, mutability: Mutability::Mutable } =
            selected.declaration_type.as_ref()?
        else {
            return None;
        };
        // Text is a builtin, not a user record with an entry in the type table.
        // Its semantic reference makes this a candidate only. The actual
        // constructor and its caller-provided storage are proved below.
        if **inner == TypeRef::Concrete(TypeId::TEXT) {
            return (owner.kind == TypeKind::Record && !owner.is_transparent_wrapper
                && selected.type_ref == TypeRef::Concrete(TypeId::TEXT)
                && u64::from(selected.offset) == u64::from(field) * verum_common::layout::VALUE_SLOT_SIZE)
                .then_some(owner.id);
        }
        let target = module.get_type(match inner.as_ref() {
            TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => *id,
            _ => return None,
        })?;
        (owner.kind == TypeKind::Record
            && target.kind == TypeKind::Record
            && !owner.is_transparent_wrapper
            && !target.is_transparent_wrapper)
            .then_some(owner.id)
    }

    type Path = List<(TypeId, u32)>;
    type Edge = (u32, usize);

    // The selected record argument can change other fields, such as cursor
    // positions, without replacing its borrow. Reject publication of the owner,
    // mutation of the selected field or any operation outside this small set.
    pub(super) fn stable_input(body: &[I], reg: Reg, field: u32) -> bool {
        body.iter().all(|op| match op {
            I::LoadI { dst, .. }
            | I::LoadSmallI { dst, .. }
            | I::LoadUnit { dst }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::GetF { dst, .. }
            | I::MakeVariantTyped { dst, .. } => *dst != reg,
            I::Mov { dst, src } => *src != reg && *dst != reg,
            I::CloneTyped { dst, src, type_ref } => {
                *src != reg && *dst != reg && verum_vbc::drop_plan::has_trivial_cleanup(type_ref)
            }
            I::BinaryI { dst, a, b, .. } | I::CmpI { dst, a, b, .. } => *dst != reg && *a != reg && *b != reg,
            // A different register is not evidence of a different owner.
        // Only a sibling on this very record is known disjoint.
        I::SetF { obj, field_idx, value } => *obj == reg && *field_idx != field && *value != reg,
            I::CallM { dst, receiver, args, .. } => *dst != reg && *receiver != reg && !args.iter().any(|arg| arg == reg),
            I::Call { dst, args, .. } | I::CallG { dst, args, .. } => *dst != reg && !args.iter().any(|arg| arg == reg),
            I::DropTyped { src, type_ref } => *src != reg && verum_vbc::drop_plan::has_trivial_cleanup(type_ref),
            I::Ret { value } => *value != reg,
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } => *cond != reg,
            I::SetCallWitness { .. } | I::BindMethodReceiver { .. } | I::Jmp { .. } | I::Nop => true,
            _ => false,
        })
    }

    // A cursor can remain live across a for loop. Require a single step
    // immediately after the receiver witness and a backedge whose body never
    // publishes or replaces that cursor. The exit must leave this region.
    pub(super) fn unmodified_loop(body: &[I], head: usize, reg: Reg) -> bool {
        if !matches!(body.get(head), Some(I::BindMethodReceiver { .. }))
            || !matches!(body.get(head+1), Some(I::CallM { dst, receiver, args, .. })
                if *receiver == reg && *dst != reg && args.count == 0)
        {
            return false;
        }
        let Some(I::CallM { dst: result, .. }) = body.get(head + 1) else { return false };
        let mut element = None;
        let mut exit = None;
        for (pc, op) in body.iter().enumerate().skip(head + 2) {
            match op {
                I::IsVar { dst, value, .. } if *dst != reg && *value != reg => {}
                I::JmpIf { cond, offset } if *cond != reg && *offset > 0 && exit.is_none() => {
                    exit = pc.checked_add_signed(*offset as isize)
                }
                I::GetVariantData { dst, variant, field: 0 } if *dst != reg && *variant == *result && element.is_none() => {
                    element = Some(*dst)
                }
                I::Mov { dst, src } if *dst != reg && *src != reg && Some(*dst) != element => {
                    if Some(*src) == element {
                        element = Some(*dst);
                    }
                }
                I::LoadI { dst, .. } if *dst != reg && Some(*dst) != element => {}
                I::BinaryI { dst, a, b, .. } if *dst != reg && *a != reg && *b != reg && Some(*dst) != element => {}
                I::ChkRef { ref_reg } if Some(*ref_reg) == element => {}
                I::Deref { dst, ref_reg } if *dst != reg && *dst != *ref_reg && Some(*ref_reg) == element => {}
                I::DerefMut { ref_reg, value } if Some(*ref_reg) == element && *value != reg => {}
                I::Jmp { offset } => {
                    if pc.checked_add_signed(*offset as isize) != Some(head) || exit != Some(pc + 1) {
                        return false;
                    }
                    // No edge from outside this loop may bypass its producer.
                    return body.iter().enumerate().all(|(index, op)| match op {
                        I::Jmp { offset }
                        | I::JmpIf { offset, .. }
                        | I::JmpNot { offset, .. }
                        | I::JmpCmp { offset, .. }
                        | I::TryBegin { handler_offset: offset } => {
                            index == pc
                                || index
                                    .checked_add_signed(*offset as isize)
                                    .is_some_and(|target| !(head..=pc).contains(&target))
                        }
                        I::Switch { .. } => false,
                        _ => true,
                    });
                }
                _ => return false,
            }
        }
        false
    }

    // Once a field is passed to a nested consumer, the rest of the
    // forwarding body must neither expose nor replace its parent record.
    pub(super) fn projection_tail(
        body: &[I],
        parent: Reg,
        structural_drop: impl Fn(usize, Reg, TypeId) -> bool,
    ) -> bool {
        body.iter().enumerate().all(|(index, op)| match op {
            I::Mov { dst, src } => *dst != parent && *src != parent,
            I::IsVar { dst, value, .. } => *dst != parent && *value != parent,
            I::GetVariantData { dst, variant, .. } => *dst != parent && *variant != parent,
            I::Unpack { dst_start, tuple, count } => {
                *tuple != parent
                    && dst_start.0.checked_add(u16::from(*count)).is_some_and(|end| !(dst_start.0..end).contains(&parent.0))
            }
            I::SetVariantData { variant, value, .. } => *variant != parent && *value != parent,
            I::LoadTrue { dst } | I::LoadFalse { dst } | I::LoadUnit { dst } | I::MakeVariantTyped { dst, .. } => {
                *dst != parent
            }
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => *cond != parent && *offset > 0,
            I::Jmp { offset } => *offset > 0,
            I::Panic { .. } | I::Nop => true,
            // A destructor may call user code even when its register is
            // distinct. Require a trivial plan or the selected structural
            // cleanup of this exact constructor, source and instruction.
            I::DropTyped { src, type_ref } if *src != parent => {
                verum_vbc::drop_plan::has_trivial_cleanup(type_ref)
                    || match type_ref {
                        TypeRef::Instantiated { base, .. } | TypeRef::Concrete(base) =>
                            structural_drop(index, *src, *base),
                        _ => false,
                    }
            }
            I::Ret { value } => *value != parent,
            _ => false,
        })
    }

    struct Proof<'a, 'ctx> {
        analysis: &'a Analysis<'a, 'ctx>,
        incoming: Map<u32, List<Edge>>,
        budget: std::cell::Cell<usize>,
        structural_records: Map<TypeId, bool>,
        stores: Set<(u32, usize)>,
        text: bool,
        inactive: &'a Set<usize>,
    }

    impl Proof<'_, '_> {
        fn structural_record(&mut self, ty: &TypeRef) -> bool {
            let TypeRef::Concrete(owner) = ty else { return false };
            if let Some(&known) = self.structural_records.get(owner) {
                return known;
            }
            // Both the copy graph and the destruction plan are bounded.
            // Charge the upper bound once for each concrete sibling type.
            if self.charge(2 * verum_vbc::types::MAX_TYPE_REF_NODES).is_none() {
                return false;
            }
            let structural = borrowed_text::structural_record(self.analysis.module, ty);
            self.structural_records.insert(*owner, structural);
            structural
        }

        fn charge(&self, cost: usize) -> Option<()> {
            let left = self.budget.get().checked_sub(cost);
            self.budget.set(left.unwrap_or(0));
            left.map(|_| ())
        }

        fn marker(&self, id: u32, pc: usize, expected: ReferenceSiteKind) -> bool {
            self.analysis.sites.get(&id).is_some_and(|sites| {
                self.charge(sites.len()).is_some() && sites.iter().any(|s| s.instruction == pc && s.kind == expected)
            })
        }

        fn prove(&mut self, instance: u32, parameter: Reg, path: Path) -> Option<()> {
            let mut pending = List::from_iter([(instance, parameter, path)]);
            let mut remaining = 128usize;
            while let Some((id, formal, path)) = pending.pop() {
                let edges = self.incoming.get(&id)?;
                remaining = remaining.checked_sub(edges.len().max(1))?;
                if edges.is_empty() {
                    return None;
                }
                let edges = (*edges).clone();
                let mut users = Set::new();
                let mut function = None;
                let mut live = false;
                for &(caller, edge) in &edges {
                    let (_, receipt) = &self.analysis.calls[&caller][edge];
                    let target = receipt.call.get_called_fn_value()?;
                    if function.replace(target).is_some_and(|first| first != target)
                        || !users.insert(receipt.call.as_value_ref() as usize)
                    {
                        return None;
                    }
                    if self.inactive.contains(&(receipt.call.as_value_ref() as usize)) {
                        continue;
                    }
                    live = true;
                    let actual = receipt.arguments.get(usize::from(formal.0))?.carrier_register()?;
                    if self.text && receipt.arguments.iter()
                        .filter(|arg| arg.carrier_register() == Some(actual)).count() != 1
                    {
                        return None;
                    }
                    let mut site = (caller, receipt.instruction, actual, path.clone());
                    loop {
                        remaining = remaining.checked_sub(1)?;
                        let (source, stop, word, fields) = site;
                        match self.origin(source, stop, word, fields)? {
                            Origin::Cell => break,
                            Origin::Input(reg, fields) => {
                                pending.push((source, reg, fields));
                                break;
                            }
                            Origin::Result(target, end, result, fields) if self.text => {
                                // A returned writer outlives its constructor. Even
                                // a genuine word alloca in that frame is dead.
                                // Require the constructor to store one of its
                                // borrowed Text inputs and prove every caller.
                                remaining = remaining.checked_sub(1)?;
                                let Origin::Input(reg, fields) = self.origin(target, end, result, fields)? else {
                                    return None;
                                };
                                let ty = self.analysis.declaration(target)?.semantic_parameter_types()?
                                    .get(usize::from(reg.0))?.as_ref()?;
                                if !fields.is_empty() || !matches!(ty,
                                    TypeRef::Reference { inner, tier: CbgrTier::Tier0, mutability: Mutability::Mutable }
                                        if **inner == TypeRef::Concrete(TypeId::TEXT))
                                {
                                    return None;
                                }
                                pending.push((target, reg, fields));
                                break;
                            }
                            Origin::Result(target, end, result, fields) => site = (target, end, result, fields),
                        }
                    }
                }
                if !live || !mixed_inputs::all_uses_are_calls(function?, &users) {
                    return None;
                }
            }
            Some(())
        }

        fn origin(&mut self, id: u32, stop: usize, mut word: Reg, mut path: Path) -> Option<Origin> {
            let fd = self.analysis.declaration(id)?;
            let body = fd.instructions.as_deref()?;
            if body.len() > 256 || path.len() > 8 {
                return None;
            }
            self.charge(4 * body.len() + 1)?;
            let protected_constructor = self.text && !path.is_empty()
                && borrowed_text::protected_return(body) == Some((stop, word));
            let mut targets = Set::new();
            for (pc, op) in body.iter().enumerate() {
                match op {
                    I::Jmp { offset }
                    | I::JmpIf { offset, .. }
                    | I::JmpNot { offset, .. }
                    | I::JmpCmp { offset, .. }
                    | I::TryBegin { handler_offset: offset } => {
                        let target = pc.checked_add_signed(*offset as isize)?;
                        // A later cleanup block can jump to the start of a
                        // fresh construction. For Text we check every join
                        // back to the producer below and all predecessors of
                        // forwarded parameter observations in stable_at.
                        if target >= body.len()
                            || (!self.text && pc >= stop
                                && target < stop
                                && !(target + 1 == stop && !path.is_empty() && unmodified_loop(body, target, word)))
                        {
                            return None;
                        }
                        targets.insert(target);
                    }
                    I::Switch { .. } => return None,
                    _ => {}
                }
            }
            let mut copied = Set::new();
            for (pc, op) in body.get(..stop)?.iter().enumerate().rev() {
                if self.text && copied.contains(&word) {
                    return None;
                }
                // Parameters not written on any path retain their word even
                // across a join before the constructor.
                if (word.0 as usize) < fd.params.len() {
                    self.charge(pc + 1)?;
                    if self.text {
                        self.charge(body.len())?;
                        let field = path.last().map_or(0, |&(_, field)| field);
                        if borrowed_text::stable_at(body, pc + 1, word, field) {
                            return Some(Origin::Input(word, path));
                        }
                        return None;
                    }
                    if body[..=pc].iter().all(|op| match op {
                        I::LoadI { dst, .. }
                        | I::LoadUnit { dst }
                        | I::Mov { dst, .. }
                        | I::GetF { dst, .. }
                        | I::New { dst, .. } => *dst != word,
                        I::CloneTyped { dst, src, type_ref } => {
                            *dst != word && *src != word && verum_vbc::drop_plan::has_trivial_cleanup(type_ref)
                        }
                        I::Jmp { .. } | I::JmpIf { .. } | I::JmpNot { .. } | I::Nop => true,
                        _ => false,
                    }) {
                        return Some(Origin::Input(word, path));
                    }
                }
                if targets.contains(&(pc + 1))
                    && !(pc + 2 == stop && !path.is_empty() && unmodified_loop(body, pc + 1, word))
                {
                    return None;
                }
                match op {
                    I::Mov { dst, src } if *dst == word => word = *src,
                    I::RefLocal { dst, src }
                        if *dst == word && self.marker(id, pc, ReferenceSiteKind::SlotOutput(dst.0)) =>
                    {
                        if path.is_empty() {
                            if self.text && (copied.contains(src)
                                || !borrowed_text::word_cell(self.analysis.sites.get(&id)?, pc, *dst))
                            {
                                return None;
                            }
                            return Some(Origin::Cell);
                        }
                        word = *src;
                    }
                    I::CbgrExtended { sub_op, operands }
                        if !self.text && *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField.to_byte() && !path.is_empty() =>
                    {
                        let ([dst, base], field) =
                            verum_vbc::encoding::decode_record_field_projection(operands, &mut 0).ok()?;
                        let owner = nominal(fd.semantic_parameter_types()?.get(base.0 as usize)?.as_ref()?)?;
                        if pc != 0
                            || !projection_tail(body.get(stop + 1..)?, base, |offset, source, owner| {
                                self.marker(id, stop + 1 + offset, ReferenceSiteKind::TupleSumDrop {
                                    source: source.0, owner,
                                })
                            })
                            || targets.contains(&0)
                            || dst != word
                            || !self.marker(
                                id,
                                pc,
                                ReferenceSiteKind::FieldOutput { register: dst.0, base: base.0, slot: false },
                            )
                            || !self.marker(id, pc, ReferenceSiteKind::BoxedWordField { base: base.0, field })
                        {
                            return None;
                        }
                        path.push((owner, field));
                        return Some(Origin::Input(base, path));
                    }
                    I::SetF { obj, field_idx, value } if *obj == word && !path.is_empty() => {
                        if *value == word {
                            return None;
                        }
                        let &(owner, field) = path.last()?;
                        if *field_idx == field {
                            if !self.marker(id, pc, ReferenceSiteKind::BoxedWordField { base: word.0, field })
                                || (self.text && self.marker(id, pc, ReferenceSiteKind::ValueInput(value.0)))
                                || !self.fresh(id, body, pc, word, owner, field, &targets)
                            {
                                return None;
                            }
                            path.pop();
                            if path.is_empty() {
                                self.stores.insert((id, pc));
                            }
                            word = *value;
                        }
                    }
                    I::Call { dst, .. } | I::CallG { dst, .. } | I::CallM { dst, .. }
                        if *dst == word && !path.is_empty() =>
                    {
                        let selected = self.analysis.calls.get(&id)?;
                        self.charge(selected.len())?;
                        let mut edges = selected.iter().filter(|(_, r)| r.instruction == pc);
                        let (target, call) = edges.next()?;
                        if edges.next().is_some() || call.result_view != ResultView::Word {
                            return None;
                        }
                        let callee = self.analysis.declaration(*target)?.instructions.as_deref()?;
                        if callee.len() > 256 {
                            return None;
                        }
                        self.charge(callee.len())?;
                        if self.text && let Some((end, value)) = borrowed_text::protected_return(callee) {
                            return Some(Origin::Result(*target, end, value, path));
                        }
                        let (I::Ret { value }, prefix) = callee.split_last()? else {
                            return None;
                        };
                        if prefix.iter().any(|op| matches!(op, I::Ret { .. } | I::RetV | I::TailCall { .. })) {
                            return None;
                        }
                        return Some(Origin::Result(*target, prefix.len(), *value, path));
                    }
                    I::LoadI { dst, .. }
                    | I::LoadSmallI { dst, .. }
                    | I::LoadUnit { dst }
                    | I::LoadTrue { dst }
                    | I::LoadFalse { dst }
                    | I::New { dst, .. }
                    | I::GetF { dst, .. }
                        if *dst != word => {}
                    I::Mov { dst, src } if *dst != word && *src != word => {
                        if self.text { copied.insert(*src); }
                    }
                    // Argument preparation may also borrow a different input
                    // or copy an owned sibling. If the backwards walk reaches
                    // that source later, it is no longer a private owner.
                    I::Ref { dst, src } if self.text && !path.is_empty() && *dst != word && *src != word => {
                        copied.insert(*src);
                    }
                    I::CloneTyped { dst, src, type_ref }
                        if self.text && *dst != word && *src != word && self.structural_record(type_ref) =>
                    {
                        copied.insert(*src);
                    }
                    I::DropTyped { src, type_ref }
                        if protected_constructor && !path.is_empty() && *src != word
                            && fd.semantic_parameter_types()
                                .and_then(|params| params.get(usize::from(src.0)))
                                .and_then(Option::as_ref) == Some(type_ref)
                            && self.structural_record(type_ref) =>
                    {
                        copied.insert(*src);
                    }
                    I::LoadK { dst, .. } if self.text && *dst != word => {}
                    // A nullary initializer for a sibling field cannot
                    // receive the record while it is still private.
                    I::Call { dst, args, .. } | I::CallG { dst, args, .. }
                        if self.text && !path.is_empty() && *dst != word && args.count == 0 => {}
                    I::DropTyped { src, type_ref }
                        if *src != word && verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {}
                    I::SetCallWitness { .. } | I::BindMethodReceiver { .. } | I::TryBegin { .. } | I::TryEnd | I::Nop => {}
                    _ => return None,
                }
            }
            // An empty prefix (including a move from a formal at pc 0)
            // does not prove the initial word if control can re-enter it.
            if self.text && targets.contains(&0) {
                self.charge(body.len())?;
                let field = path.last().map_or(0, |&(_, field)| field);
                if !borrowed_text::stable_at(body, 0, word, field) {
                    return None;
                }
            }
            (!copied.contains(&word) && (word.0 as usize) < fd.params.len()).then_some(Origin::Input(word, path))
        }

        fn fresh(
            &self,
            id: u32,
            body: &[I],
            end: usize,
            word: Reg,
            owner: TypeId,
            field: u32,
            targets: &Set<usize>,
        ) -> bool {
            if self.charge(end).is_none() {
                return false;
            }
            for (pc, op) in body[..end].iter().enumerate().rev() {
                if targets.contains(&(pc + 1)) {
                    return false;
                }
                match op {
                    I::New { dst, type_id, field_count } if *dst == word => {
                        return *type_id == owner.0
                            && field < *field_count
                            && self.marker(id, pc, ReferenceSiteKind::RecordAllocation { fields: *field_count });
                    }
                    I::SetF { obj, field_idx, value } if (*obj != word || *field_idx != field) && *value != word => {}
                    I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::GetF { dst, .. } | I::New { dst, .. }
                        if *dst != word => {}
                    I::Mov { dst, src } if *dst != word && *src != word => {}
                    I::CallM { dst, receiver, args, .. }
                        if *dst != word && *receiver != word && !args.iter().any(|arg| arg == word) => {}
                    I::Call { dst, args, .. } | I::CallG { dst, args, .. }
                        if *dst != word && !args.iter().any(|arg| arg == word) => {}
                    I::SetCallWitness { .. } | I::Nop => {}
                    _ => return false,
                }
            }
            false
        }
    }

    enum Origin {
        Cell,
        Input(Reg, Path),
        Result(u32, usize, Reg, Path),
    }

    pub(super) fn resolve<'a>(
        analysis: &Analysis<'_, '_>, inactive: impl FnOnce() -> &'a Set<usize>,
    ) -> Set<(u32, usize)> {
        let mut candidates = List::new();
        let mut ids: List<_> = analysis.sites.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            let Some(fd) = analysis.declaration(id) else { continue };
            let Some(body) = fd.instructions.as_deref().filter(|body| body.len() <= 256) else { continue };
            for (pc, op) in body.iter().enumerate() {
                let I::GetF { obj, field_idx, .. } = op else { continue };
                let Some(owner) = field_owner(analysis.module, fd, *obj, *field_idx) else { continue };
                if candidates.len() >= 4096 {
                    return Set::new();
                }
                let text = analysis.module.get_type(owner).and_then(|ty| ty.fields.get(*field_idx as usize))
                    .and_then(|f| f.declaration_type.as_ref()).and_then(nominal) == Some(TypeId::TEXT);
                if text || stable_input(body, *obj, *field_idx) {
                    candidates.push((id, pc, *obj, owner, *field_idx, text));
                }
            }
        }
        if candidates.is_empty() {
            return Set::new();
        }
        let inactive = inactive();
        let mut proof =
            Proof { analysis, incoming: Map::new(), structural_records: Map::new(), stores: Set::new(),
                text: false, inactive, budget: std::cell::Cell::new(1_000_000) };
        for (&caller, calls) in analysis.calls {
            for (index, &(target, _)) in calls.iter().enumerate() {
                proof.incoming.entry(target).or_default().push((caller, index));
            }
        }
        let mut proved = Set::new();
        for (id, pc, obj, owner, field, text) in candidates {
            proof.stores.clear();
            proof.text = text;
            if text && !analysis.declaration(id).and_then(|fd| fd.instructions.as_deref())
                .is_some_and(|body| proof.charge(body.len()).is_some() && borrowed_text::stable_at(body, pc, obj, field))
            {
                continue;
            }
            if proof.marker(id, pc, ReferenceSiteKind::BoxedWordField { base: obj.0, field })
                && proof.prove(id, obj, List::from_iter([(owner, field)])).is_some()
                && !proof.stores.is_empty()
            {
                proved.insert((id, pc));
                proved.extend(proof.stores.iter().copied());
            }
        }
        proved
    }
}

mod mixed_inputs;
pub(super) use mixed_inputs::all_uses_are_calls;
mod foreign_records;
mod field_arguments;
mod field_spills;

/// Compute the complete edit plan before changing any sealed body. Each load
/// is a use-local view; original registers and cell addresses remain untouched.
pub(super) fn apply<'ctx>(
    context: &'ctx verum_llvm::context::Context,
    module: &verum_llvm::module::Module<'ctx>,
    vbc: &VbcModule,
    authority: &super::native_call::NativeCallAuthority<'ctx>,
    calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
    sites: &Map<u32, List<ReferenceSite<'ctx>>>,
    closed_program: bool,
    record_loads: &mut RecordLoads<'ctx>,
) -> super::error::Result<()> {
    use super::error::{BuildExt, LlvmLoweringError};
    use verum_llvm::values::{AsValueRef, BasicValue, BasicValueEnum, InstructionOpcode, InstructionValue, IntValue};
    // This value-slot ABI is currently 64 bits. A different target needs its
    // own exact storage authority, never an implicit i64 pointer assumption.
    if !super::target_triple::target_is_x86_64(module)
        && !super::target_triple::target_is_aarch64(module)
    {
        return Ok(());
    }
    let mut analysis = Analysis::for_bodies(vbc, calls, sites, authority.declarations());
    // A library export can be attached after lowering. An internal caller
    // without users is then a possible root, even if it looks dead here.
    // Both proofs must consider the same edges before any native rewrites.
    let excluded = std::cell::OnceCell::new();
    let inactive = || excluded.get_or_init(|| {
        if closed_program {
            mixed_inputs::unreachable_calls(calls.values().flatten().map(|(_, receipt)| receipt.call))
        } else {
            Set::new()
        }
    });
    analysis.borrowed_fields = borrowed_fields::resolve(&analysis, inactive);
    let mut plans: List<(InstructionValue<'ctx>, Option<u32>, BasicValueEnum<'ctx>, bool)> = List::new();
    let mut scalar_reads = List::new();
    let mut spill_edits = List::new();
    let mut field_offsets = List::new();
    let mut ids: List<_> = sites.keys().copied().collect();
    ids.sort_unstable();
    for &id in &ids {
        if !analysis.cache.contains_key(&id) { analysis.emitted_body(id); }
    }
    analysis.finish_recursive_inputs();
    if !authority.list_slots.is_empty() {
        // A callee that exclusively consumes a place needs the address
        // unchanged. Unknown, mixed and truncated inputs prove no ABI.
        for (&id, facts) in &analysis.cache {
            for (index, &demand) in facts.parameter_uses.iter().enumerate() {
                if demand == 2 {
                    record_loads.places.insert((id, index));
                }
            }
        }
    }
    let foreign_operands = foreign_records::plan(sites, calls, &analysis.cache);
    let field_arguments = field_arguments::plan(context, &mut analysis, sites, calls);
    let mut refined = Map::new();
    let incoming = mixed_inputs::resolve(calls, &analysis.cache, inactive);
    let mut observation_budget = 1_000_000;
    for (&id, cells) in &incoming {
        if let Some(fd) = analysis.declaration(id)
            && let Some(instructions) = fd.instructions.as_deref()
        {
            refined.insert(id, analysis.analyze(id, fd, instructions, Some(cells)));
        }
    }
    let parameter_uses: Map<u32, List<u8>> = analysis
        .cache
        .iter()
        .map(|(&func_id, facts)| (func_id, facts.parameter_uses.clone()))
        .collect();
    for id in ids {
        let body_sites = &sites[&id];
        let Some(facts) = refined.remove(&id).or_else(|| analysis.cache.remove(&id)) else {
            continue;
        };
        let mut scalar_words = Map::new();
        for site in body_sites {
            match site.kind {
                ReferenceSiteKind::BoxedWordField { base, field } => {
                    if facts.headerless_fields.get(&site.instruction) == Some(&(base, field))
                        && let Some(gep) = site.anchor
                        && gep.get_opcode() == InstructionOpcode::GetElementPtr
                        && gep.get_num_operands() == 2
                        && gep.get_gep_source_element_type().ok() == Some(context.i8_type().into())
                        && let Some(BasicValueEnum::IntValue(offset)) = gep.get_operand(1).and_then(|op| op.value())
                        && offset.get_type() == context.i64_type()
                        && offset.get_zero_extended_constant() == Some(verum_common::layout::object_field_offset(u64::from(field)))
                    {
                        field_offsets.push((gep, u64::from(field) * verum_common::layout::VALUE_SLOT_SIZE));
                    }
                    continue;
                }
                ReferenceSiteKind::ScalarReferenceWord(reg) if facts.preloaded_scalars.get(&site.instruction) == Some(&reg) => {
                    if let Some(word) = site.anchor.and_then(|anchor| IntValue::try_from(anchor).ok()) {
                        scalar_words.insert((site.instruction, reg), word);
                    }
                    continue;
                }
                ReferenceSiteKind::ScalarReferenceLoad(reg) => {
                    if let Some(word) = scalar_words.remove(&(site.instruction, reg))
                        && let Some(load) = site.anchor
                        && load.get_opcode() == InstructionOpcode::Load
                    {
                        scalar_reads.push((load, word));
                    }
                    continue;
                }
                _ => {}
            }
            let ReferenceSiteKind::ValueInput(register) = site.kind else {
                continue;
            };
            let Some(anchor) = site.anchor else { continue };
            let Some(value) = anchor.get_operand(0).and_then(|operand| operand.value()) else { continue };
            let proved = facts.value_inputs.get(&site.instruction)
                .and_then(|regs| regs.get(&register)).copied();
            let indexed = proved.or_else(|| {
                let cells = incoming.get(&id)?;
                let instruction = analysis.declaration(id)?.instructions.as_ref()?.get(site.instruction)?;
                // Only a recorded object observation can use a proved
                // incoming cell. Match the exact receiver, including the
                // place operand of descriptor exchange.
                let receiver = match instruction {
                    I::GetF { obj, .. } | I::SetF { obj, .. } => *obj,
                    // A list slot is still a place after an opaque operation.
                    // Only the container has a recorded object view.
                    I::Len { arr, .. } | I::GetE { arr, .. } | I::SetE { arr, .. } => *arr,
                    // Field and element projections observe the record/container
                    // object even after an opaque call clears forward dataflow.
                    I::CbgrExtended { sub_op, operands }
                        if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefField.to_byte() =>
                    {
                        let ([_, base], _) =
                            verum_vbc::encoding::decode_record_field_projection(operands, &mut 0).ok()?;
                        base
                    }
                    I::CbgrExtended { sub_op, operands }
                        if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefListElement.to_byte() =>
                    {
                        let ([_, container, _], _) =
                            verum_vbc::encoding::decode_element_projection(operands, &mut 0).ok()?;
                        container
                    }
                    I::FfiExtended { sub_op, operands }
                        if *sub_op == verum_vbc::instruction::SystemSubOpcode::StructFieldAddr as u8 =>
                    {
                        let ([_, base], _, _) =
                            verum_vbc::encoding::decode_field_address(operands, &mut 0).ok()?;
                        base
                    }
                    I::MemExtended { sub_op, operands } if *sub_op == Mem::Replace as u8 => {
                        let [_, place, _] = super::instruction::exact_operand_registers(operands).ok()?;
                        place
                    }
                    _ => return None,
                };
                if receiver.0 != register { return None; }
                let parameter = foreign_records::original_parameter(anchor, value, &mut observation_budget)?;
                cells.get(&parameter).copied()
            });
            let Some(indexed) = indexed else { continue };
            plans.push((anchor, None, value, indexed));
        }
        for (target, call) in calls.get(&id).into_iter().flatten() {
            if let Some(arguments) = facts.field_spills.get(&call.instruction).and_then(|bodies| bodies.get(target)) {
                field_spills::plan(call, arguments, &mut spill_edits);
            }
            let call_args = facts
                .call_inputs
                .get(&call.instruction)
                .and_then(|bodies| bodies.get(target));
            let incoming_cells = incoming.get(&id);
            if call_args.is_none() && incoming_cells.is_none() {
                continue;
            }
            let target_uses = parameter_uses.get(target);
            // This is the actual emitted argument list, after static receiver
            // omission and ABI adaptation, not a reconstructed VBC arg range.
            let instruction = unsafe { InstructionValue::new(call.call.as_value_ref()) };
            for (index, argument) in call.arguments.iter().enumerate() {
                let Some(value) = instruction
                    .get_operand(index as u32)
                    .and_then(|operand| operand.value())
                else {
                    continue;
                };
                if value.as_value_ref() != argument.value.as_value_ref() {
                    continue;
                }
                let indexed = call_args.and_then(|args| args.get(&index).copied()).or_else(|| {
                    let cells = incoming_cells?;
                    if !matches!(argument.view, ArgumentView::Register(_)) {
                        return None;
                    }
                    if target_uses?.get(index).copied() != Some(1) {
                        return None;
                    }
                    let parameter = foreign_records::original_parameter(
                        instruction,
                        value,
                        &mut observation_budget,
                    )?;
                    cells.get(&parameter).copied()
                });
                if let Some(indexed) = indexed {
                    plans.push((instruction, Some(index as u32), value, indexed));
                }
            }
        }
    }
    field_spills::apply(spill_edits)?;
    foreign_records::apply(context, foreign_operands)?;
    field_arguments::apply(context, field_arguments, &incoming)?;
    for (gep, offset) in field_offsets {
        if !gep.set_operand(1, context.i64_type().const_int(offset, false)) {
            return Err(LlvmLoweringError::internal("validated record offset disappeared"));
        }
    }
    let builder = context.create_builder();
    // Keep the consumer's sign/zero extension. Only its ordinary, nonvolatile
    // memory read is replaced, using the word from this exact emission site.
    for (load, word) in scalar_reads {
        let Ok(typed_load) = IntValue::try_from(load) else { continue; };
        let ty = typed_load.get_type();
        if word.get_type().get_bit_width() != 64 || !matches!(ty.get_bit_width(), 8 | 16 | 32) { continue; }
        builder.position_before(&load);
        let scalar = builder.build_int_truncate(word, ty, "preloaded_element").or_llvm_err()?;
        typed_load.replace_all_uses_with(scalar);
        load.erase_from_basic_block();
    }
    for (instruction, operand, value, indexed) in plans {
        builder.position_before(&instruction);
        let pointer = match value {
            BasicValueEnum::IntValue(bits) if bits.get_type().get_bit_width() == 64 => {
                builder
                    .build_int_to_ptr(
                        bits,
                        context.ptr_type(verum_llvm::AddressSpace::default()),
                        "reference_cell",
                    )
                    .or_llvm_err()?
            }
            BasicValueEnum::PointerValue(pointer) => pointer,
            _ => continue,
        };
        let loaded = if indexed {
            let bits = builder.build_ptr_to_int(pointer, context.i64_type(), "indexed_reference").or_llvm_err()?;
            super::element_reference::load(context, module, &builder, Some(vbc), bits, "reference_value_load")?.into()
        } else {
            builder.build_load(context.i64_type(), pointer, "reference_value_load").or_llvm_err()?
        };
        if let Some(index) = operand {
            let adapted = if value.is_pointer_value() {
                builder
                    .build_int_to_ptr(
                        loaded.into_int_value(),
                        value.into_pointer_value().get_type(),
                        "reference_argument",
                    )
                    .map(Into::into)
                    .or_llvm_err()?
            } else {
                loaded
            };
            // Competing conversions are not interchangeable. Check the
            // original word immediately before committing the replacement.
            let record_input = (index == 0 || !authority.list_slots.is_empty()) && !indexed
                && instruction.get_operand(index).and_then(|op| op.value()) == Some(value);
            if !instruction.set_operand(index, adapted) {
                return Err(LlvmLoweringError::internal(
                    "validated reference operand disappeared",
                ));
            }
            if record_input {
                record_loads.operands.insert((instruction, index), (value, adapted));
            }
        } else {
            let replacement = loaded.as_instruction_value().ok_or_else(|| {
                LlvmLoweringError::internal("reference view load is not an instruction")
            })?;
            instruction.replace_all_uses_with(&replacement);
            instruction.erase_from_basic_block();
        }
    }
    Ok(())
}

/// A mutable record or List argument can start as the address
/// of a private local. Only the non-indexed load actually installed by
/// this pass proves the object word at that same call.
#[derive(Default)]
pub(in crate::llvm) struct RecordLoads<'ctx> {
    places: Set<(u32, usize)>,
    operands: Map<
        (verum_llvm::values::InstructionValue<'ctx>, u32),
        (
            verum_llvm::values::BasicValueEnum<'ctx>,
            verum_llvm::values::BasicValueEnum<'ctx>,
        ),
    >,
}

impl<'ctx> RecordLoads<'ctx> {
    pub(in crate::llvm) fn matches(&self, edge: &NativeCallReceipt<'ctx>, register: Reg) -> bool {
        self.matches_at(edge, 0, register)
    }

    pub(in crate::llvm) fn proves_argument(
        &self, edge: &NativeCallReceipt<'ctx>, target: u32, index: usize, register: Reg,
    ) -> bool {
        if !self.places.contains(&(target, index)) {
            return self.matches_at(edge, index, register);
        }
        use verum_llvm::values::{AsValueRef, InstructionValue};
        let Some(arg) = edge.arguments.get(index) else { return false; };
        // SAFETY: this is a live, sealed call after operand adaptation.
        let call = unsafe { InstructionValue::new(edge.call.as_value_ref()) };
        arg.carrier_register() == Some(register)
            && call.get_operand(index as u32).and_then(|op| op.value())
                .is_some_and(|word| word.as_value_ref() == arg.value.as_value_ref())
    }

    fn matches_at(&self, edge: &NativeCallReceipt<'ctx>, index: usize, register: Reg) -> bool {
        use verum_llvm::values::{AsValueRef, InstructionValue};
        let Some(arg) = edge.arguments.get(index) else {
            return false;
        };
        // SAFETY: the edge was resolved from the live, sealed caller. This
        // pass only changed the operand and did not replace the call.
        let call = unsafe { InstructionValue::new(edge.call.as_value_ref()) };
        let Some(&(before, after)) = self.operands.get(&(call, index as u32)) else {
            return false;
        };
        arg.carrier_register() == Some(register)
            && arg.value.as_value_ref() == before.as_value_ref()
            && call.get_operand(index as u32).and_then(|operand| operand.value()) == Some(after)
    }
}

#[cfg(test)]
#[path = "../../tests/llvm/returned_representation_budget.rs"]
mod budget_tests;

#[cfg(test)]
#[path = "../../tests/llvm/returned_field_spills.rs"]
mod field_spill_tests;

#[cfg(test)]
#[path = "../../tests/llvm/list_cell_observations.rs"]
mod list_cell_observations;
