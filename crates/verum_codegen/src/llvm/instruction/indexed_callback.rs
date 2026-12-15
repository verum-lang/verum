//! RefListElement preloads shared values. A typed scalar predicate borrows
//! the actual element, including its storage width, instead of those bits.
//! Keep this address separate from fields and writable indexed places.

use super::{BuildExt, FunctionContext, Instruction, IntPredicate, IntValue, Reg, Result, TypeRef};
use verum_common::{List, Map, Set};
use verum_vbc::{
    encoding::{ElementProjectionAccess, decode_element_projection},
    module::CType,
    types::{CbgrTier, Mutability},
};

fn borrows_scalar(instruction: &Instruction, index: usize) -> bool {
    let Instruction::CallClosureTyped {
        type_ref: TypeRef::Function { params, .. },
        ..
    } = instruction
    else {
        return false;
    };
    matches!(params.get(index),
        Some(TypeRef::Reference { inner, mutability: Mutability::Immutable, tier: CbgrTier::Tier0 | CbgrTier::Tier1 })
            if matches!(inner.as_ref(), TypeRef::Concrete(id) if CType::native_scalar(*id).is_some()))
}

pub(super) fn expand(reachable: &mut Set<u16>, edges: &Map<u16, List<u16>>) {
    let mut pending: List<_> = reachable.iter().copied().collect();
    while let Some(source) = pending.pop() {
        if let Some(destinations) = edges.get(&source) {
            for &destination in destinations {
                if reachable.insert(destination) {
                    pending.push(destination);
                }
            }
        }
    }
}

/// Allocate only on paths from a shared element to a scalar borrow. The
/// register graph bounds storage, never proves a value: emitted stores and
/// clears in the actual branches select the address, also on backedges.
pub(super) fn prepare(
    ctx: &mut FunctionContext<'_, '_>,
    body: &[Instruction],
    moves: &Map<u16, List<u16>>,
) -> Result<()> {
    let mut wanted = Set::new();
    let mut indexed = Set::new();
    for op in body {
        match op {
            Instruction::CallClosureTyped { args, .. } => {
                for (index, reg) in args.iter().enumerate() {
                    if borrows_scalar(op, index) {
                        wanted.insert(reg.0);
                    }
                }
            }
            Instruction::CbgrExtended {
                sub_op: super::CBGR_SUB_REF_LIST_ELEMENT,
                operands,
            } => {
                if let Ok(([dst, _, _], access)) = decode_element_projection(operands, &mut 0)
                    && access != ElementProjectionAccess::Mutable
                {
                    indexed.insert(dst.0);
                }
            }
            _ => {}
        }
    }
    if indexed.is_empty() || wanted.is_empty() {
        return Ok(());
    }
    expand(&mut indexed, moves);
    let mut sources: Map<u16, List<u16>> = Map::new();
    for (&src, destinations) in moves {
        for &dst in destinations {
            sources.entry(dst).or_default().push(src);
        }
    }
    expand(&mut wanted, &sources);
    let mut registers: List<_> = wanted.into_iter().filter(|r| indexed.contains(r)).collect();
    registers.sort_unstable();
    for reg in registers {
        let word = ctx.types().i64_type();
        let cell = ctx
            .builder()
            .build_alloca(word, &format!("r{reg}_indexed_addr"))
            .or_llvm_err()?;
        ctx.builder()
            .build_store(cell, word.const_zero())
            .or_llvm_err()?;
        ctx.indexed_callback_slots.insert(reg, cell);
    }
    Ok(())
}

/// Only identity operations forward the selected place. Ordinary register
/// writes clear it before the caller installs the next value.
pub(super) fn copy(ctx: &FunctionContext<'_, '_>, dst: u16, src: u16) -> Result<()> {
    if let Some(to) = ctx.indexed_callback_slots.get(&dst)
        && let Some(from) = ctx.indexed_callback_slots.get(&src)
    {
        let address = ctx
            .builder()
            .build_load(ctx.types().i64_type(), *from, "indexed_addr")
            .or_llvm_err()?;
        ctx.builder().build_store(*to, address).or_llvm_err()?;
    }
    Ok(())
}

pub(super) fn argument<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    instruction: &Instruction,
    index: usize,
    register: Reg,
    word: IntValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    if !borrows_scalar(instruction, index) {
        return Ok(word);
    }
    // A join can select a field, an indexed element or an ordinary
    // address. Only the executed producer has a nonzero address slot.
    let word = super::field_address_or_value(ctx, register.0, word.into(), "callback_field")?
        .into_int_value();
    let Some(slot) = ctx.indexed_callback_slots.get(&register.0) else {
        return Ok(word);
    };
    let address = ctx
        .builder()
        .build_load(ctx.types().i64_type(), *slot, "indexed_addr")
        .or_llvm_err()?
        .into_int_value();
    let present = ctx
        .builder()
        .build_int_compare(
            IntPredicate::NE,
            address,
            ctx.types().i64_type().const_zero(),
            "indexed_place",
        )
        .or_llvm_err()?;
    Ok(ctx
        .builder()
        .build_select(present, address, word, "indexed_callback_arg")
        .or_llvm_err()?
        .into_int_value())
}
