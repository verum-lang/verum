//! Storage requirements for a mutable fixed array passed as a List word.
//! No fact here grants a List from a reference type. Each is conditional on
//! the native graph closing every edge, including calls made after a copy.
use super::{
    Edges, InstructionFlow,
    field_transfer::elements_only,
    parameter_fields::{LIMIT, Requirement, path},
};
use crate::llvm::array_storage::{
    ContainerInputs,
    operands::{Assignment, Operands},
    scalar_lists::ScalarList,
};
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    array_storage::ArrayResultFact as Fact,
    instruction::{CbgrSubOpcode as Cbgr, Instruction as I, Reg},
    module::FunctionDescriptor,
    types::{TypeId, TypeRef},
};

#[derive(Debug, Default)]
pub(in crate::llvm) struct Reader {
    pub producers: Map<usize, (Reg, ScalarList)>,
    pub inputs: ContainerInputs,
}

/// Only the argument and an independent selected table may be indexed as
/// Lists. Normal and exceptional joins require availability on every path.
pub(in crate::llvm) fn reader(
    flow: &InstructionFlow,
    f: &FunctionDescriptor,
    selected: impl Fn(u32, u8) -> Maybe<ScalarList>,
) -> Maybe<Reader> {
    let body = f.instructions.as_deref()?;
    let ty = &f.params.first()?.type_ref;
    if body.len() > LIMIT
        || !matches!(ty,TypeRef::Array{element,length}
        if matches!(**element,TypeRef::Concrete(TypeId::U16|TypeId::U32)) && *length>0)
        || !elements_only(f, ty)
    {
        return None;
    }
    let mut reads = Reader::default();
    let mut table = None;
    for (pc, op) in body.iter().enumerate() {
        if let I::Call { func_id, args, dst } = op {
            if table.is_some() || args.count != 0 {
                return None;
            }
            let proof = selected(*func_id, 0)?;
            let I::Mov { dst: local, src } = body.get(pc + 1)? else {
                return None;
            };
            if *src != *dst || local == dst || flow.starts.binary_search(&(pc + 1)).is_ok() {
                return None;
            }
            reads.producers.insert(pc, (*dst, proof));
            table = Some((pc, *dst, *local));
        }
    }
    let mut valid = true;
    let mut borrowed = false;
    let mut table_read = false;
    let mut protected = Set::new();
    if let Some((_, source, local)) = table {
        protected.insert(source);
        protected.insert(local);
    }
    flow.propagate(
        body,
        false,
        &false,
        |block, live| {
            for pc in block {
                let op = &body[pc];
                if let I::GetE { arr, .. } | I::SetE { arr, .. } = op {
                    if *arr == Reg(0) {
                        borrowed = true;
                    } else if *arr == Reg(1) && f.params.len() == 2 && matches!(op, I::GetE { .. })
                    {
                        // elements_only proves the untouched slice formal.
                    } else if *live
                        && table.is_some_and(|(_, _, local)| local == *arr)
                        && matches!(op, I::GetE { .. })
                    {
                        table_read = true;
                    } else {
                        valid = false;
                        return;
                    }
                    if *arr != Reg(1) || f.params.len() != 2 {
                        reads.inputs.insert(pc, (*arr, Some(Fact::List)));
                    }
                }
                if let Some((init, _, _)) = table {
                    if init + 1 == pc {
                        *live = true;
                    } else if *live
                        && !matches!(op, I::TryBegin { .. } | I::TryEnd)
                        && !Operands::decode(op)
                            .is_some_and(|op| op.preserves_slice_parameters(&protected))
                    {
                        *live = false;
                    }
                }
            }
        },
        |prior, next| {
            let lost = *prior && !*next;
            *prior &= *next;
            lost
        },
    )
    .ok()?;
    (valid && borrowed && table_read == table.is_some()).then_some(reads)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(in crate::llvm) enum Loan {
    Projected { site: usize, field: u32, reg: Reg },
    Copy { site: usize, source: Reg, reg: Reg },
}

/// A conditional alias discovered on one predecessor is insufficient.
/// Reconstruct the *actual* first argument on an unbranched prefix.
pub(in crate::llvm) fn loan(flow: &InstructionFlow, body: &[I], call: usize) -> Maybe<Loan> {
    let I::Call { args, .. } = body.get(call)? else {
        return None;
    };
    let argument = args.iter().next()?;
    let mut live = argument;
    for site in (call.saturating_sub(24)..call).rev() {
        if flow.starts.binary_search(&(site + 1)).is_ok() {
            return None;
        }
        match &body[site] {
            I::DropTyped { .. }
            | I::DropRef { .. }
            | I::Call { .. }
            | I::CallG { .. }
            | I::CallM { .. } => return None,
            I::RefMut { dst, src } if *dst == live => {
                return Some(Loan::Copy {
                    site,
                    source: *src,
                    reg: *dst,
                });
            }
            I::CbgrExtended { sub_op, operands } if *sub_op == Cbgr::RefField.to_byte() => {
                let mut cursor = 0;
                let ([dst, base], field) =
                    verum_vbc::encoding::decode_record_field_projection(operands, &mut cursor)
                        .ok()?;
                if cursor != operands.len() || dst != live || base != Reg(0) {
                    return None;
                }
                return Some(Loan::Projected {
                    site,
                    field,
                    reg: dst,
                });
            }
            I::Mov { dst, src } if *dst == live => live = *src,
            op => {
                let keep = Set::from_iter([live]);
                if !Operands::decode(op)?.preserves_slice_parameters(&keep) {
                    return None;
                }
            }
        }
    }
    None
}

#[derive(Debug)]
pub(in crate::llvm) struct CopyUses {
    pub need: Requirement,
    pub calls: Set<(usize, Loan)>,
    pub reads: ContainerInputs,
}

/// The two registers may only be read, loaned and finally retired. Follow
/// every temporary reference through all overwrites, joins and exceptional
/// successors. A borrower is itself a required, independently selected leaf.
pub(in crate::llvm) fn copied(
    flow: &InstructionFlow,
    body: &[I],
    need: Requirement,
) -> Maybe<CopyUses> {
    if body.len() > LIMIT || need.expected != Fact::List {
        return None;
    }
    let copy = need.read + 1;
    let I::CloneTyped { dst: tmp, .. } = body.get(copy)? else {
        return None;
    };
    let I::Mov { dst: owner, src } = body.get(copy + 1)? else {
        return None;
    };
    if tmp != src || tmp == owner || !path(body).contains(&(copy + 1)) {
        return None;
    }
    let protected = Set::from_iter([*tmp, *owner]);
    let mut result = CopyUses {
        need,
        calls: Set::new(),
        reads: Map::new(),
    };
    let mut work = List::new();
    let mut valid = true;
    flow.propagate(
        body,
        false,
        &false,
        |block, live| {
            for pc in block {
                let op = &body[pc];
                if pc == copy + 1 {
                    *live = true;
                    continue;
                }
                match op {
                    I::RefMut { src, dst } if protected.contains(src) => {
                        if !*live || src != owner || protected.contains(dst) {
                            valid = false;
                            return;
                        }
                        work.push((
                            pc + 1,
                            *dst,
                            Loan::Copy {
                                site: pc,
                                source: *src,
                                reg: *dst,
                            },
                        ));
                        continue;
                    }
                    I::GetE { arr, .. } if protected.contains(arr) => {
                        if !*live || arr != owner {
                            valid = false;
                            return;
                        }
                        result.reads.insert(pc, (*arr, Some(Fact::List)));
                    }
                    I::SetE { arr, .. } | I::Len { arr, .. } if protected.contains(arr) => {
                        valid = false;
                        return;
                    }
                    I::Ret { value } if protected.contains(value) => {
                        valid = false;
                        return;
                    }
                    I::DropTyped { src, .. } if protected.contains(src) => {
                        *live = false;
                        continue;
                    }
                    I::TryBegin { .. } | I::TryEnd | I::RethrowException => continue,
                    _ => {}
                }
                if *live
                    && !Operands::for_packed_result(op)
                        .is_some_and(|ops| ops.preserves_slice_parameters(&protected))
                {
                    valid = false;
                    return;
                }
            }
        },
        |prior, next| {
            let lost = *prior && !*next;
            *prior &= *next;
            lost
        },
    )
    .ok()?;
    if !valid || work.is_empty() {
        return None;
    }
    let mut seen = Set::new();
    while let Some((pc, reg, origin)) = work.pop() {
        if seen.len() > 16384 {
            return None;
        }
        if !seen.insert((pc, reg, origin)) {
            continue;
        }
        let op = body.get(pc)?;
        let mut moved = None;
        let mut keep = true;
        match op {
            I::TryBegin { .. } | I::TryEnd | I::RethrowException => {}
            I::Ret { value } if *value == reg => return None,
            I::GetE { arr, .. } | I::SetE { arr, .. } | I::Len { arr, .. } if *arr == reg => {
                return None;
            }
            _ => {
                let roles = Operands::for_packed_result(op)?;
                if roles.projection == Some(reg) || roles.packed_base == Some(reg) {
                    return None;
                }
                if roles.escapes.contains(&reg) {
                    if !matches!(op,I::Call{args,..} if args.start==reg && args.count>=1)
                        || loan(flow, body, pc) != Some(origin)
                    {
                        return None;
                    }
                    result.calls.insert((pc, origin));
                }
                keep = match roles.assignment {
                    Assignment::None => true,
                    Assignment::Move(dst, src) => {
                        if src == reg {
                            moved = Some(dst);
                        }
                        dst != reg
                    }
                    Assignment::Overwrite(dst) | Assignment::Allocate(dst) => dst != reg,
                    _ => return None,
                };
            }
        }
        Edges::of(op)
            .successors(pc, body.len(), |next| {
                if keep {
                    work.push((next, reg, origin));
                }
                if let Some(dst) = moved {
                    work.push((next, dst, origin));
                }
            })
            .ok()?;
    }
    (!result.calls.is_empty()).then_some(result)
}
