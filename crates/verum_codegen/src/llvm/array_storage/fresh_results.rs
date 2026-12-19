//! Closed construction of fresh packed arrays. An ordinary array summary
//! describes a layout only. Here a private allocation must survive every
//! normal edge, and the exceptional path must terminate without returning it.
use super::{ArrayResultFact, ArrayReturns};
use verum_common::{List, Map, Maybe};
use verum_llvm::values::FunctionValue;
use verum_vbc::{
    encoding::PackedArrayLayout,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, MemSubOpcode, Reg},
    module::{CallingConvention, ConstId, Constant, FunctionDescriptor, FunctionId, VbcModule},
    types::{TypeId, TypeRef},
};

#[derive(Default)]
pub(super) struct Forwarders<'ctx>(Map<FunctionValue<'ctx>, List<FunctionValue<'ctx>>>);

impl<'ctx> Forwarders<'ctx> {
    /// Called only for unique, source-backed, still-unemitted targets.
    pub(super) fn observe(
        &mut self,
        module: &VbcModule,
        f: &FunctionDescriptor,
        target: FunctionValue<'ctx>,
        selected: impl Fn(u32) -> Maybe<FunctionValue<'ctx>>,
        body: &[I],
        returns: &mut ArrayReturns<'ctx>,
    ) {
        if body.len() > 1024
            || !f.params.is_empty()
            || !f.contexts.is_empty()
            || f.parent_type.is_some()
            || f.source_receiver.is_some()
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
            || f.semantic_return.as_ref().is_some_and(|ty| {
                super::normalize_byte_array(Some(module), ty).as_ref()
                    != super::normalize_byte_array(Some(module), &f.return_type).as_ref()
            })
            || !module
                .get_function(f.id)
                .is_some_and(|d| std::ptr::eq(d, f))
            || target.get_type().is_var_arg()
            || !target
                .get_type()
                .get_return_type()
                .is_some_and(|ty| ty.is_int_type() && ty.into_int_type().get_bit_width() == 64)
        {
            return;
        }
        if let [
            I::Call { dst, func_id, args },
            copies @ ..,
            I::Ret { value },
        ] = body
        {
            // Const getters return the result directly. Ordinary source
            // wrappers can transfer the same word through local MOVs.
            let mut result = *dst;
            for op in copies {
                let I::Mov { dst, src } = op else { return };
                if *src != result || dst.0 >= f.register_count {
                    return;
                }
                result = *dst;
            }
            if args.count == 0
                && result == *value
                && dst.0 < f.register_count
                && let Some(callee) = direct_target(module, f, *func_id)
                && let Some(native) = selected(callee.id.0)
            {
                self.0.entry(native).or_default().push(target);
            }
        } else if let TypeRef::Array { element, length } =
            super::normalize_byte_array(Some(module), &f.return_type).as_ref()
            && **element == TypeRef::Concrete(TypeId::U8)
            && *length > 0
            && let [init @ .., I::Ret { value }] = body
            && super::byte_copies::private_bytes(init, f.register_count, *value, *length).is_some()
        {
            // A layout summary alone permits calls and other observable
            // operations. Only the closed initializer can run between two
            // borrows without invalidating the first one.
            returns.literal_bytes.insert(target, f.id);
        } else if let Some(fact) = counted_builder(module, f, body) {
            returns.arrays.insert(target, fact);
            returns.fresh_packed.insert(target);
        }
    }

    /// Only proven allocations seed the queue. Each wrapper has a single
    /// edge, so cycles and failed selections cannot create evidence.
    pub(super) fn finish(mut self, returns: &mut ArrayReturns<'ctx>) {
        let mut pending: List<_> = returns.fresh_packed.iter().copied().collect();
        while let Some(target) = pending.pop() {
            let Some(callers) = self.0.remove(&target) else {
                continue;
            };
            let fact = returns.arrays[&target];
            for caller in callers {
                returns.arrays.insert(caller, fact);
                returns.fresh_packed.insert(caller);
                pending.push(caller);
            }
        }
    }
}

/// Restrict resolve_call_declaration to unambiguous local IDs. No band,
/// name chase, intrinsic interception or callable-parameter specialization.
fn direct_target<'a>(
    module: &'a VbcModule,
    caller: &FunctionDescriptor,
    raw: u32,
) -> Maybe<&'a FunctionDescriptor> {
    if raw == crate::llvm::context::UNRESOLVED_CALL_ID
        || verum_vbc::stub_ranges::is_stub_id(raw)
        || verum_vbc::stub_ranges::is_xmod_name_reference(raw)
        || module.resolve_band_id(raw).is_some()
    {
        return None;
    }
    let id = FunctionId(raw.checked_add(caller.func_id_base)?);
    let callee = module.get_function(id)?;
    let name = module.get_string(callee.name)?;
    let (owner, leaf) = name.rsplit_once('.')?;
    // lower_call intercepts bare builtins, qualified __* primitives and
    // channel operations before the ordinary LLVM-ID dispatch.
    if owner.is_empty()
        || leaf.is_empty()
        || leaf.starts_with("__")
        || name.starts_with("llvm.")
        || name.contains(verum_common::well_known_types::WellKnownType::Channel.as_str())
        || callee.id != id
        || super::normalize_byte_array(Some(module), &callee.return_type).as_ref()
            != super::normalize_byte_array(Some(module), &caller.return_type).as_ref()
        || !callee.params.is_empty()
    {
        return None;
    }
    Some(callee)
}

fn packed(op: &I, kind: MemSubOpcode) -> Maybe<[Reg; 3]> {
    let I::MemExtended { sub_op, operands } = op else {
        return None;
    };
    if *sub_op != kind.to_byte() {
        return None;
    }
    let decoded = PackedArrayLayout::for_subopcode(*sub_op)?
        .decode(operands, &mut 0)
        .ok()?;
    (decoded.format == 4).then_some(decoded.regs)
}

fn integer_drop(op: &I, reg: Reg) -> bool {
    matches!(op, I::DropTyped { src, type_ref: TypeRef::Concrete(TypeId::INT) } if *src == reg)
}

/// A counted initialization starts at zero, compares against the allocation
/// count, stores at that exact index, and advances by one. The scalar region
/// may contain branches and nested loops but cannot change the index, use
/// either allocation alias, escape, or jump past the store.
fn counted_builder(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
) -> Maybe<ArrayResultFact> {
    let TypeRef::Array { element, length } = &f.return_type else {
        return None;
    };
    if **element != TypeRef::Concrete(TypeId::U32)
        || *length == 0
        || *length > u32::MAX as u64 / 4
        || f.register_count > 128
    {
        return None;
    }
    let [
        I::LoadI {
            dst: size,
            value: count,
        },
        I::LoadI { dst: fill, .. },
        allocation,
        I::Mov { dst: root, src },
        I::TryBegin { handler_offset },
        guarded @ ..,
        I::TryEnd,
        I::Jmp { offset: 3 },
        I::DropTyped {
            src: cleanup,
            type_ref,
        },
        I::RethrowException,
        I::Ret { value: result },
    ] = body
    else {
        return None;
    };
    let [fresh, n, init] = packed(allocation, MemSubOpcode::NewTypedArray)?;
    let valid = |r: Reg| r.0 < f.register_count;
    if u64::try_from(*count).ok()? != *length
        || n != *size
        || init != *fill
        || size == fill
        || fresh != *src
        || fresh == *root
        || [fresh, *root].iter().any(|r| r == size || r == fill)
        || ![n, init, fresh, *root, *result].into_iter().all(valid)
        || *handler_offset as usize != guarded.len() + 3
        || cleanup != root
        || type_ref != &f.return_type
    {
        return None;
    }
    let ordinary = |r: Reg| valid(r) && r != fresh && r != *root;
    let [
        I::LoadI {
            dst: zero,
            value: 0,
        },
        I::Mov {
            dst: index,
            src: first,
        },
        I::LoadI {
            dst: limit,
            value: bound,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: cond,
            a,
            b,
        },
        drop_limit,
        I::JmpNot {
            cond: test,
            offset: exit,
        },
        iteration @ ..,
        I::LoadUnit { dst: unit },
        I::Mov {
            dst: output,
            src: returned,
        },
        drop_index,
    ] = guarded
    else {
        return None;
    };
    if ![*zero, *index, *limit, *cond, *unit, *output]
        .into_iter()
        .all(ordinary)
        || first != zero
        || index == limit
        || index == cond
        || cond == limit
        || index != a
        || b != limit
        || bound != count
        || !integer_drop(drop_limit, *limit)
        || cond != test
        || *exit as usize != iteration.len() + 1
        || *unit == *index
        || *output == *index
        || output != result
        || returned != root
        || !integer_drop(drop_index, *index)
    {
        return None;
    }
    let store = iteration
        .iter()
        .position(|op| matches!(op, I::MemExtended { .. }))?;
    let (scalar, latch) = iteration.split_at(store);
    let [
        write,
        I::LoadI { dst: one, value: 1 },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: next,
            a,
            b,
        },
        I::Mov {
            dst: updated,
            src: sum,
        },
        cleanup @ ..,
        I::Jmp { offset: back },
    ] = latch
    else {
        return None;
    };
    let [base, at, value] = packed(write, MemSubOpcode::TypedArrayStore)?;
    if base != *root
        || at != *index
        || !ordinary(*one)
        || !ordinary(*next)
        || one == index
        || a != index
        || b != one
        || sum != next
        || updated != index
        || *back != -(iteration.len() as i32 + 3)
        || !cleanup.iter().all(|op| match op {
            I::Mov { dst, src } => ordinary(*dst) && ordinary(*src) && dst != index,
            I::DropTyped { src, type_ref } => {
                ordinary(*src)
                    && src != index
                    && verum_vbc::drop_plan::has_trivial_cleanup(type_ref)
            }
            _ => false,
        })
    {
        return None;
    }
    scalar_region(module, scalar, *index, value, ordinary)?;
    Some(ArrayResultFact::Packed {
        width: 4,
        float: false,
        count: *length,
    })
}

/// Definite scalar definitions meet by intersection. A register can be
/// removed at most once per program point. No recursion, pointer-producing
/// instructions, register places, or alternate exits.
fn scalar_region(
    module: &VbcModule,
    body: &[I],
    index: Reg,
    value: Reg,
    ordinary: impl Fn(Reg) -> bool,
) -> Maybe<()> {
    let bit = |r: Reg| ordinary(r).then(|| 1u128 << r.0);
    let mut states = List::new();
    states.resize(body.len() + 1, None);
    states[0] = Some(bit(index)?);
    let mut pending = List::new();
    pending.push(0usize);
    while let Some(pc) = pending.pop() {
        let Some(op) = body.get(pc) else { continue };
        let mut state = states[pc]?;
        let defined = |r: Reg| (state & bit(r)? != 0).then_some(());
        let mut branch = None;
        let dst = match op {
            I::LoadI { dst, .. } | I::LoadUnit { dst } => Some(*dst),
            I::LoadK { dst, const_id }
                if matches!(
                    module.get_constant(ConstId(*const_id)),
                    Some(Constant::Int(_))
                ) =>
            {
                Some(*dst)
            }
            I::Mov { dst, src } => {
                defined(*src)?;
                Some(*dst)
            }
            I::BinaryI {
                op: BinaryIntOp::Add | BinaryIntOp::Sub,
                dst,
                a,
                b,
            }
            | I::Bitwise { dst, a, b, .. }
            | I::CmpI { dst, a, b, .. } => {
                defined(*a)?;
                defined(*b)?;
                Some(*dst)
            }
            I::DropTyped { src, type_ref }
                if *src != index && verum_vbc::drop_plan::has_trivial_cleanup(type_ref) =>
            {
                defined(*src)?;
                state &= !bit(*src)?;
                None
            }
            I::Jmp { offset } => {
                branch = Some(pc.checked_add_signed(*offset as isize)?);
                None
            }
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                defined(*cond)?;
                branch = Some(pc.checked_add_signed(*offset as isize)?);
                None
            }
            _ => return None,
        };
        if let Some(reg) = dst {
            if reg == index {
                return None;
            }
            state |= bit(reg)?;
        }
        let fallthrough = (!matches!(op, I::Jmp { .. })).then_some(pc + 1);
        for next in fallthrough.into_iter().chain(branch) {
            let old = states.get_mut(next)?;
            let new = old.map_or(state, |previous| previous & state);
            if *old != Some(new) {
                *old = Some(new);
                pending.push(next);
            }
        }
    }
    (states.iter().all(Option::is_some) && states[body.len()]? & bit(value)? != 0).then_some(())
}
