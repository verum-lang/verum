//! Closed-world proof that a concrete record field always stores a packed
//! `[Byte; N]` allocation of exact length `N`.
//!
//! Only closed executables (`reachable.is_some()`) can seal record fields.
//! Unsealed library/whole-module builds return an empty table and fail closed.
use super::{ArrayReturns, normalize_byte_array};
use crate::llvm::vbc_lowering::instruction_flow::{Edges, InstructionFlow, ProvenVariantTag};
use std::collections::HashSet;
use verum_common::{List, Map, Maybe, OrderedSet, Set, Text};
use verum_llvm::values::FunctionValue;
use verum_vbc::{
    array_storage::ArrayResultFact as Fact,
    encoding::{PackedArrayLayout, decode_record_field_projection},
    instruction::{
        CbgrSubOpcode, GpuSubOpcode, Instruction as I, MemSubOpcode, Reg, SyncSubOpcode,
        SysSubOpcode, SystemSubOpcode, TextSubOpcode, TimeSubOpcode,
    },
    module::{FunctionDescriptor, ParamDescriptor, VbcModule},
    types::{StringId, TypeId, TypeKind, TypeParamId, TypeRef},
    value::Capabilities,
};

const MAX_BODY_LEN: usize = 16_384;
const MAX_REGISTERS: usize = 1024;
const MAX_WORKLIST_MULTIPLIER: usize = 8;

/// Closed-world map of concrete non-generic record fields `(owner, field_idx)`
/// proven to hold a packed `[Byte; count]` allocation across every reachable
/// producer in the program.
#[derive(Default, Debug, Clone)]
pub(in crate::llvm) struct SealedRecordFields {
    fields: Map<(TypeId, u32), u64>,
}

impl SealedRecordFields {
    pub(in crate::llvm) fn get(&self, owner: TypeId, field_idx: u32) -> Maybe<u64> {
        self.fields.get(&(owner, field_idx)).copied()
    }

    pub(in crate::llvm) fn is_empty(&self) -> bool {
        self.fields.is_empty()
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Lat<T> {
    Known(T),
    Conflict,
}

impl<T: PartialEq> Lat<T> {
    fn join_with(&mut self, other: &Self) -> bool {
        match (&*self, other) {
            (Lat::Conflict, _) => false,
            (Lat::Known(a), Lat::Known(b)) if a == b => false,
            (Lat::Known(_), Lat::Known(_) | Lat::Conflict) => {
                *self = Lat::Conflict;
                true
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
enum TypeLat {
    Top,
    Known(TypeRef),
    /// Finite union of at most 4 distinct possible types (e.g. `GetVariantData`
    /// over a sum type such as `Result<(A, B), Err>`). Every member is checked
    /// conservatively at mutation/borrow sites; read-only sealing requires `Known`.
    AnyOf(List<TypeRef>),
    /// Fresh unmanaged raw memory allocation (`cbgr_allocate`, `alloc`,
    /// `alloc_zeroed`, `CAlloc`) — structurally disjoint from every managed
    /// VBC `New(TypeId)` record whose `[Byte; N]` fields are sealed.
    UnmanagedAlloc,
    Conflict,
}

impl TypeLat {
    fn from_items(items: List<TypeRef>) -> Self {
        let mut uniq: List<TypeRef> = List::new();
        for ty in items {
            if !uniq.contains(&ty) {
                if uniq.len() >= 4 {
                    return Self::Conflict;
                }
                uniq.push(ty);
            }
        }
        match uniq.len() {
            0 => Self::Conflict,
            1 => Self::Known(uniq.into_iter().next().unwrap_or(TypeRef::Concrete(TypeId::PTR))),
            _ => Self::AnyOf(uniq),
        }
    }

    fn join_with(&mut self, other: &Self) -> bool {
        match (&mut *self, other) {
            (_, Self::Top) | (Self::Conflict, _) => false,
            (Self::Top, v) => {
                *self = v.clone();
                true
            }
            (_, Self::Conflict) => {
                *self = Self::Conflict;
                true
            }
            (Self::UnmanagedAlloc, Self::UnmanagedAlloc) => false,
            (Self::UnmanagedAlloc, _) | (_, Self::UnmanagedAlloc) => {
                *self = Self::Conflict;
                true
            }
            (Self::Known(x), Self::Known(y)) if x == y => false,
            (
                Self::Known(TypeRef::Instantiated {
                    base: b1,
                    args: a1,
                }),
                Self::Known(TypeRef::Instantiated {
                    base: b2,
                    args: a2,
                }),
            ) if *b1 == TypeId::MAYBE && *b2 == TypeId::MAYBE => {
                // `Maybe.None` (`args: []`) carries no payload; joining with
                // `Maybe.Some(T)` (`args: [T]`) preserves `Maybe<T>` soundly.
                if a1.is_empty() && a2.len() == 1 {
                    *self = Self::Known(TypeRef::Instantiated {
                        base: TypeId::MAYBE,
                        args: a2.clone(),
                    });
                    true
                } else if a2.is_empty() && a1.len() == 1 {
                    false
                } else {
                    let mut v = List::new();
                    v.push(TypeRef::Instantiated {
                        base: *b1,
                        args: a1.clone(),
                    });
                    v.push(TypeRef::Instantiated {
                        base: *b2,
                        args: a2.clone(),
                    });
                    *self = Self::AnyOf(v);
                    true
                }
            }
            (Self::Known(TypeRef::Tuple(xs)), Self::Known(TypeRef::Tuple(ys)))
                if xs.len() == ys.len() =>
            {
                let mut changed = false;
                let unknown_elem = TypeRef::Generic(TypeParamId(u16::MAX));
                for (xe, ye) in xs.iter_mut().zip(ys.iter()) {
                    if xe != ye && *xe != unknown_elem {
                        *xe = unknown_elem.clone();
                        changed = true;
                    }
                }
                changed
            }
            (Self::Known(x), Self::Known(y)) => {
                let mut v = List::new();
                v.push(x.clone());
                v.push(y.clone());
                *self = Self::AnyOf(v);
                true
            }
            (Self::Known(x), Self::AnyOf(ys)) => {
                let mut v = ys.clone();
                if !v.contains(x) {
                    if v.len() >= 4 {
                        *self = Self::Conflict;
                        return true;
                    }
                    v.push(x.clone());
                }
                *self = Self::AnyOf(v);
                true
            }
            (Self::AnyOf(xs), Self::Known(y)) => {
                if xs.contains(y) {
                    return false;
                }
                if xs.len() >= 4 {
                    *self = Self::Conflict;
                    return true;
                }
                xs.push(y.clone());
                true
            }
            (Self::AnyOf(xs), Self::AnyOf(ys)) => {
                let mut changed = false;
                for y in ys {
                    if !xs.contains(y) {
                        if xs.len() >= 4 {
                            *self = Self::Conflict;
                            return true;
                        }
                        xs.push(y.clone());
                        changed = true;
                    }
                }
                changed
            }
        }
    }
}

fn variant_field_payloads(
    module: &VbcModule,
    ty: &TypeRef,
    field_idx: u32,
    proven: Maybe<ProvenVariantTag>,
) -> TypeLat {
    match peel_ref(ty) {
        TypeRef::Instantiated { base, args } => {
            if *base == TypeId::MAYBE && field_idx == 0 {
                if args.is_empty() {
                    return TypeLat::Top;
                }
                if args.len() == 1 {
                    return TypeLat::Known(args[0].clone());
                }
            }
            if *base == TypeId::RESULT && args.len() == 2 && field_idx == 0 {
                // A payload read in a proved arm carries only that arm's
                // receiver. A join without this proof still checks both.
                if let Some(ProvenVariantTag::Is(tag @ (0 | 1))) = proven {
                    return TypeLat::Known(args[tag as usize].clone());
                }
                let mut out = List::new();
                out.push(args[0].clone());
                out.push(args[1].clone());
                return TypeLat::from_items(out);
            }
            let Some(desc) = module.get_type(*base) else {
                return TypeLat::Conflict;
            };
            let mut out = List::new();
            for v in &desc.variants {
                if field_idx == 0 && let Some(payload) = &v.payload {
                    let Some(sub) = substitute_type_params(payload, &desc.type_params, args, 0)
                    else {
                        return TypeLat::Conflict;
                    };
                    out.push(sub);
                } else if let Some(f) = v.fields.get(field_idx as usize) {
                    let raw = f.declaration_type.as_ref().unwrap_or(&f.type_ref);
                    let Some(sub) = substitute_type_params(raw, &desc.type_params, args, 0)
                    else {
                        return TypeLat::Conflict;
                    };
                    out.push(sub);
                }
            }
            TypeLat::from_items(out)
        }
        TypeRef::Concrete(owner) => {
            let Some(desc) = module.get_type(*owner) else {
                return TypeLat::Conflict;
            };
            let mut out = List::new();
            for v in &desc.variants {
                if field_idx == 0 && let Some(payload) = &v.payload {
                    out.push(payload.clone());
                } else if let Some(f) = v.fields.get(field_idx as usize) {
                    out.push(f.declaration_type.as_ref().unwrap_or(&f.type_ref).clone());
                }
            }
            TypeLat::from_items(out)
        }
        _ => TypeLat::Conflict,
    }
}

fn peel_ref(mut ty: &TypeRef) -> &TypeRef {
    while let TypeRef::Reference { inner, .. } = ty {
        ty = inner;
    }
    ty
}

fn substitute_type_params(
    ty: &TypeRef,
    type_params: &[verum_vbc::types::TypeParamDescriptor],
    args: &[TypeRef],
    depth: usize,
) -> Maybe<TypeRef> {
    if depth > 16 {
        return None;
    }
    match ty {
        TypeRef::Concrete(_)
        | TypeRef::ConstValue(_)
        | TypeRef::ConstSequence(_)
        | TypeRef::Dynamic(_) => Some(ty.clone()),
        TypeRef::Generic(tp) => {
            if let Some(pos) = type_params.iter().position(|p| p.id == *tp)
                && let Some(arg) = args.get(pos)
            {
                return Some(arg.clone());
            }
            Some(TypeRef::Generic(*tp))
        }
        TypeRef::Reference {
            inner,
            mutability,
            tier,
        } => Some(TypeRef::Reference {
            inner: Box::new(substitute_type_params(inner, type_params, args, depth + 1)?),
            mutability: *mutability,
            tier: *tier,
        }),
        TypeRef::Slice(inner) => Some(TypeRef::Slice(Box::new(substitute_type_params(
            inner,
            type_params,
            args,
            depth + 1,
        )?))),
        TypeRef::Array { element, length } => Some(TypeRef::Array {
            element: Box::new(substitute_type_params(
                element,
                type_params,
                args,
                depth + 1,
            )?),
            length: *length,
        }),
        TypeRef::Instantiated {
            base,
            args: inner_args,
        } => {
            let mut out = Vec::with_capacity(inner_args.len());
            for a in inner_args {
                out.push(substitute_type_params(a, type_params, args, depth + 1)?);
            }
            Some(TypeRef::Instantiated {
                base: *base,
                args: out,
            })
        }
        TypeRef::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(substitute_type_params(e, type_params, args, depth + 1)?);
            }
            Some(TypeRef::Tuple(out))
        }
        TypeRef::Function { .. }
        | TypeRef::Rank2Function { .. }
        | TypeRef::AssociatedProjection { .. }
        | TypeRef::RecordFieldProjection { .. } => None,
    }
}

fn collect_mentioned_types(ty: &TypeRef, out: &mut Set<TypeId>) {
    let mut stack = List::from_single(ty);
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > 256 {
            return;
        }
        match cur {
            TypeRef::Concrete(id) => {
                out.insert(*id);
            }
            TypeRef::Instantiated { base, args } => {
                out.insert(*base);
                for arg in args {
                    stack.push(arg);
                }
            }
            TypeRef::Reference { inner, .. }
            | TypeRef::Slice(inner)
            | TypeRef::Array { element: inner, .. } => stack.push(inner),
            TypeRef::Tuple(elems) => {
                for elem in elems {
                    stack.push(elem);
                }
            }
            TypeRef::Function {
                params,
                return_type,
                ..
            }
            | TypeRef::Rank2Function {
                params,
                return_type,
                ..
            } => {
                for p in params {
                    stack.push(p);
                }
                stack.push(return_type);
            }
            TypeRef::AssociatedProjection { base, args, .. } => {
                stack.push(base);
                for arg in args {
                    stack.push(arg);
                }
            }
            TypeRef::RecordFieldProjection { owner, .. } => {
                out.insert(*owner);
            }
            TypeRef::Generic(_)
            | TypeRef::ConstValue(_)
            | TypeRef::ConstSequence(_)
            | TypeRef::Dynamic(_) => {}
        }
    }
}

fn read_only_attenuation(op: &I) -> Maybe<[Reg; 2]> {
    let I::CbgrExtended { sub_op, operands } = op else {
        return None;
    };
    if *sub_op != CbgrSubOpcode::CapAttenuate.to_byte() || operands.len() < 4 {
        return None;
    }
    let end = operands.len().checked_sub(2)?;
    let mask = u16::from_le_bytes([operands[end], operands[end + 1]]);
    if mask & Capabilities::READ == 0 || mask & Capabilities::WRITE != 0 {
        return None;
    }
    let mut cursor = 0;
    let dst = verum_vbc::encoding::decode_reg(&operands[..end], &mut cursor).ok()?;
    let src = verum_vbc::encoding::decode_reg(&operands[..end], &mut cursor).ok()?;
    (cursor == end).then_some([dst, src])
}

fn immutable_slice_element(result: &TypeRef) -> Maybe<&TypeRef> {
    use verum_vbc::types::Mutability;
    match result {
        TypeRef::Reference { inner, mutability: Mutability::Immutable, .. } => {
            let TypeRef::Slice(element) = inner.as_ref() else {
                return None;
            };
            Some(element.as_ref())
        }
        TypeRef::Slice(element) => Some(element.as_ref()),
        _ => None,
    }
}

/// A witness can select a source specialization before the native List
/// identity cast runs. Mirror that selection and require the exact returned
/// value to be an immutable, receiver-strided projection of the input List.
pub(super) fn witnessed_list_view(
    module: &VbcModule,
    selector: StringId,
    element: &TypeRef,
) -> bool {
    use verum_vbc::{
        encoding::{ProjectionAccess, SliceProjectionLayout},
        instruction::BinaryIntOp,
        types::Mutability,
    };
    let (generic, arguments) =
        match module.witnessed_source_method(selector, 0, std::slice::from_ref(element)) {
            Ok(None) => return true, // No witnessed override. The caller still checks ordinary dispatch.
            Ok(Some(selected)) => selected,
            Err(_) => return false,
        };
    let Some(id) = module.specialized_function_id(generic, &arguments) else {
        return false;
    };
    let Some(target) = module.get_function(id) else {
        return false;
    };
    let [param] = target.params.as_slice() else {
        return false;
    };
    let Some([ops @ .., I::Ret { value }]) = target.instructions.as_deref() else {
        return false;
    };
    if ops.len() > 64
        || target.id != id
        || !target.has_definition()
        || module.get_string(target.name).and_then(|name| module.source_instance_method(name, 0))
            != Some(id)
        || !matches!(&param.type_ref, TypeRef::Reference { inner, mutability: Mutability::Immutable, .. }
            if matches!(inner.as_ref(), TypeRef::Instantiated { base, args }
                if module.is_list_declaration(*base) && args.as_slice() == std::slice::from_ref(element)))
        || immutable_slice_element(&target.return_type) != Some(element)
    {
        return false;
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Origin {
        Input,
        Zero,
        Length,
        View,
    }
    let mut origins = Map::new();
    origins.insert(Reg(0), Origin::Input);
    for op in ops {
        let (dst, origin) = match op {
            I::LoadSmallI { dst, value: 0 } | I::LoadI { dst, value: 0 } => (*dst, Origin::Zero),
            I::Len { dst, arr, type_hint: 0 | 1 } if origins.get(arr) == Some(&Origin::Input) => {
                (*dst, Origin::Length)
            }
            I::BinaryI { op: BinaryIntOp::Sub, dst, a, b }
                if origins.get(a) == Some(&Origin::Length)
                    && origins.get(b) == Some(&Origin::Zero) =>
            {
                (*dst, Origin::Length)
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == CbgrSubOpcode::RefSlice.to_byte() =>
            {
                let mut cursor = 0;
                let Ok(([dst, input, start, count], layout)) =
                    SliceProjectionLayout::decode(operands, &mut cursor)
                else {
                    return false;
                };
                if cursor != operands.len()
                    || layout.stride != 0
                    || layout.access != ProjectionAccess::Shared
                    || origins.get(&input) != Some(&Origin::Input)
                    || origins.get(&start) != Some(&Origin::Zero)
                    || origins.get(&count) != Some(&Origin::Length)
                {
                    return false;
                }
                (dst, Origin::View)
            }
            I::Mov { dst, src } => {
                let Some(&origin) = origins.get(src) else {
                    return false;
                };
                (*dst, origin)
            }
            I::Nop => continue,
            _ => return false,
        };
        if dst.0 >= target.register_count {
            return false;
        }
        origins.insert(dst, origin);
    }
    origins.get(value) == Some(&Origin::View)
}

/// Prove that a selected accessor returns an immutable view of an actual
/// List field. A slice result type alone does not establish the producer.
/// Track only linear, read-only accessors, with no branch, store, indirect
/// call or other operation capable of substituting the backing storage.
pub(super) fn returns_shared_list_view(
    module: &VbcModule,
    function: &FunctionDescriptor,
    body: &[I],
) -> bool {
    let result = function.semantic_return.as_ref().unwrap_or(&function.return_type);
    let Some(element) = immutable_slice_element(result) else {
        return false;
    };
    let [param] = function.params.as_slice() else {
        return false;
    };
    let [ops @ .., I::Ret { value }] = body else {
        return false;
    };
    if ops.len() > 64 || type_ref_contains_generic(element, 0) {
        return false;
    }
    let input = function.semantic_params.as_ref().and_then(|p| p.first())
        .and_then(Option::as_ref).unwrap_or(&param.type_ref);
    let owner = TypeLat::Known(input.clone());
    let list_field = |index| {
        matches!(record_field_type(module, &owner, index),
            TypeLat::Known(TypeRef::Instantiated { base, args })
                if module.is_list_declaration(base) && args.as_slice() == std::slice::from_ref(element))
    };
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Origin { Record, List, Field, Shared, View }
    let mut origins = Map::new();
    origins.insert(Reg(0), Origin::Record);
    let mut witness = false;
    for op in ops {
        if witness && !matches!(op, I::CallM { .. }) {
            return false;
        }
        let (dst, origin) = match op {
            I::GetF { dst, obj, field_idx }
                if origins.get(obj) == Some(&Origin::Record) && list_field(*field_idx) =>
            {
                (*dst, Origin::List)
            }
            I::CbgrExtended { sub_op, operands } if *sub_op == CbgrSubOpcode::RefField.to_byte() => {
                let mut cursor = 0;
                let Ok(([dst, base], field)) = decode_record_field_projection(operands, &mut cursor)
                else {
                    return false;
                };
                if cursor != operands.len() || origins.get(&base) != Some(&Origin::Record)
                    || !list_field(field)
                {
                    return false;
                }
                (dst, Origin::Field)
            }
            I::CbgrExtended { .. } => {
                let Some([dst, src]) = read_only_attenuation(op) else {
                    return false;
                };
                if origins.get(&src) != Some(&Origin::Field) {
                    return false;
                }
                (dst, Origin::Shared)
            }
            I::SetCallWitness { type_args } if type_args.as_slice() == std::slice::from_ref(element) => {
                witness = true;
                continue;
            }
            I::CallM { dst, receiver, method_id, args }
                if args.count == 0 && origins.get(receiver) == Some(&Origin::Shared) =>
            {
                let selector = StringId(*method_id);
                let Some(name) = module.get_string(selector) else {
                    return false;
                };
                // Ordinary overrides and protocol dispatch are opaque. An
                // adjacent witness can also select a generic source method.
                if !matches!(name, "as_slice" | "List.as_slice" | "core.collections.list.List.as_slice")
                    || (witness && !witnessed_list_view(module, selector, element))
                    || module.source_instance_method(name, 0).is_some()
                    || !matches!(module.nominal_protocol_receiver(selector), Ok(None))
                {
                    return false;
                }
                witness = false;
                (*dst, Origin::View)
            }
            I::Mov { dst, src } => {
                let Some(&origin) = origins.get(src) else {
                    return false;
                };
                (*dst, origin)
            }
            I::Nop => continue,
            _ => return false,
        };
        origins.insert(dst, origin);
    }
    !witness && origins.get(value) == Some(&Origin::View)
}

/// Strictly checks that a `RefField` at `pc` is immediately attenuated to a
/// read-only reference at `pc + 1` (never `&mut rec.bytes`).
fn is_readonly_ref_field(body: &[I], pc: usize, dst: Reg) -> bool {
    let Some(next) = body.get(pc + 1) else {
        return false;
    };
    let Some([att_dst, att_src]) = read_only_attenuation(next) else {
        return false;
    };
    if att_src != dst {
        return false;
    }
    if att_dst == dst {
        return true;
    }
    // If attenuation writes a distinct register, ensure `dst` is not reused
    // later without first being overwritten.
    for op in &body[pc + 2..] {
        if let Some(operands) = super::operands::Operands::for_packed_result(op) {
            if operands.escapes.contains(&dst)
                || operands.packed_base == Some(dst)
                || matches!(
                    operands.assignment,
                    super::operands::Assignment::Move(_, src) if src == dst
                )
            {
                return false;
            }
            match operands.assignment {
                super::operands::Assignment::Overwrite(w)
                | super::operands::Assignment::Allocate(w)
                | super::operands::Assignment::Move(w, _)
                    if w == dst =>
                {
                    return true;
                }
                super::operands::Assignment::OverwritePair(a, b) if a == dst || b == dst => {
                    return true;
                }
                super::operands::Assignment::OverwriteRange(range)
                    if range.iter().any(|r| r == dst) =>
                {
                    return true;
                }
                _ => {}
            }
        } else {
            return false;
        }
    }
    true
}

#[derive(Clone, PartialEq, Eq)]
struct RegState {
    ty: List<TypeLat>,
    packed: List<Lat<u64>>,
    ints: List<Lat<i64>>,
}

impl RegState {
    fn entry(
        n: usize,
        params: &[ParamDescriptor],
        semantic_params: Option<&[Option<TypeRef>]>,
    ) -> Self {
        // None in the CFG table already denotes an unseen path. A reached
        // path with an unassigned register cannot certify the other arm.
        let mut s = Self {
            ty: List::from_elem(TypeLat::Conflict, n),
            packed: List::from_elem(Lat::Conflict, n),
            ints: List::from_elem(Lat::Conflict, n),
        };
        for (i, param) in params.iter().enumerate() {
            if i < n {
                let ty = semantic_params
                    .and_then(|sp| sp.get(i))
                    .and_then(|opt| opt.as_ref())
                    .unwrap_or(&param.type_ref);
                s.ty[i] = TypeLat::Known(ty.clone());
            }
        }
        s
    }

    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (a, b) in self.ty.iter_mut().zip(other.ty.iter()) {
            changed |= a.join_with(b);
        }
        for (a, b) in self.packed.iter_mut().zip(other.packed.iter()) {
            changed |= a.join_with(b);
        }
        for (a, b) in self.ints.iter_mut().zip(other.ints.iter()) {
            changed |= a.join_with(b);
        }
        changed
    }

    fn set_unknown(&mut self, r: Reg) {
        let i = usize::from(r.0);
        if i < self.ty.len() {
            self.ty[i] = TypeLat::Conflict;
            self.packed[i] = Lat::Conflict;
            self.ints[i] = Lat::Conflict;
        }
    }

    fn clear_all(&mut self) {
        for slot in &mut self.ty {
            *slot = TypeLat::Conflict;
        }
        for slot in &mut self.packed {
            *slot = Lat::Conflict;
        }
        for slot in &mut self.ints {
            *slot = Lat::Conflict;
        }
    }

    fn get_ty(&self, r: Reg) -> &TypeLat {
        self.ty.get(usize::from(r.0)).unwrap_or(&TypeLat::Conflict)
    }

    fn get_packed(&self, r: Reg) -> &Lat<u64> {
        self.packed.get(usize::from(r.0)).unwrap_or(&Lat::Conflict)
    }

    fn get_int(&self, r: Reg) -> &Lat<i64> {
        self.ints.get(usize::from(r.0)).unwrap_or(&Lat::Conflict)
    }
}

fn builtin_container_leaf(id: TypeId) -> Maybe<&'static str> {
    match id {
        TypeId::LIST => Some("List"),
        TypeId::MAP => Some("Map"),
        TypeId::SET => Some("Set"),
        TypeId::TEXT => Some("Text"),
        TypeId::DEQUE => Some("Deque"),
        TypeId::MAYBE => Some("Maybe"),
        TypeId::RESULT => Some("Result"),
        TypeId::HEAP => Some("Heap"),
        TypeId::SHARED => Some("Shared"),
        TypeId::RANGE => Some("Range"),
        _ => None,
    }
}

fn type_leaf_name<'a>(module: &'a VbcModule, id: TypeId) -> Maybe<&'a str> {
    if let Some(b) = builtin_container_leaf(id) {
        return Some(b);
    }
    let desc = module.get_type(id)?;
    let raw = module.get_string(desc.name)?;
    Some(raw.rsplit('.').next().unwrap_or(raw))
}

fn type_ref_contains_generic(ty: &TypeRef, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    match ty {
        TypeRef::Generic(_) => true,
        TypeRef::Concrete(_)
        | TypeRef::ConstValue(_)
        | TypeRef::ConstSequence(_)
        | TypeRef::Dynamic(_) => false,
        TypeRef::Reference { inner, .. }
        | TypeRef::Slice(inner)
        | TypeRef::Array { element: inner, .. } => type_ref_contains_generic(inner, depth + 1),
        TypeRef::Instantiated { args, .. } => {
            args.iter().any(|a| type_ref_contains_generic(a, depth + 1))
        }
        TypeRef::Tuple(elems) => elems.iter().any(|e| type_ref_contains_generic(e, depth + 1)),
        TypeRef::Function {
            params,
            return_type,
            ..
        }
        | TypeRef::Rank2Function {
            params,
            return_type,
            ..
        } => {
            params.iter().any(|p| type_ref_contains_generic(p, depth + 1))
                || type_ref_contains_generic(return_type, depth + 1)
        }
        TypeRef::AssociatedProjection { base, args, .. } => {
            type_ref_contains_generic(base, depth + 1)
                || args.iter().any(|a| type_ref_contains_generic(a, depth + 1))
        }
        TypeRef::RecordFieldProjection { .. } => false,
    }
}

fn iter_element_type(module: &VbcModule, ty: &TypeRef, depth: usize) -> Maybe<TypeRef> {
    if depth > 4 {
        return None;
    }
    match peel_ref(ty) {
        TypeRef::Slice(inner) | TypeRef::Array { element: inner, .. } => Some((**inner).clone()),
        TypeRef::Instantiated { base, args } if args.len() == 1 => {
            let leaf = type_leaf_name(module, *base);
            if matches!(leaf, Some("Enumerate" | "EnumerateIter")) {
                let inner = iter_element_type(module, &args[0], depth + 1)?;
                return Some(TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::INT), inner]));
            }
            if matches!(
                *base,
                TypeId::LIST | TypeId::SET | TypeId::DEQUE | TypeId::RANGE
            ) || leaf.is_some_and(|l| {
                l.ends_with("Iter")
                    || l.ends_with("IterMut")
                    || l == "IntoIter"
                    || l == "Drain"
            }) {
                return Some(args[0].clone());
            }
            None
        }
        _ => None,
    }
}

struct MethodIndex<'a> {
    by_exact_name: Map<&'a str, List<&'a FunctionDescriptor>>,
    by_owner_bare: Map<(TypeId, &'a str), List<&'a FunctionDescriptor>>,
    by_leaf_bare: Map<(&'a str, &'a str), List<&'a FunctionDescriptor>>,
    enumerate_tid: Maybe<TypeId>,
}

impl<'a> MethodIndex<'a> {
    fn build(module: &'a VbcModule) -> Self {
        let mut by_exact_name: Map<&'a str, List<&'a FunctionDescriptor>> = Map::new();
        let mut by_owner_bare: Map<(TypeId, &'a str), List<&'a FunctionDescriptor>> = Map::new();
        let mut by_leaf_bare: Map<(&'a str, &'a str), List<&'a FunctionDescriptor>> = Map::new();
        let enumerate_tid = module.types.iter().find_map(|desc| {
            let name = module.get_string(desc.name)?;
            let leaf = name.rsplit('.').next().unwrap_or(name);
            (matches!(leaf, "Enumerate" | "EnumerateIter") && desc.type_params.len() == 1)
                .then_some(desc.id)
        });

        for fd in &module.functions {
            let Some(full) = module.get_string(fd.name) else {
                continue;
            };
            // Skip specialized clones (`$mono$...`) from method return index;
            // the generic/source declaration carries the canonical signature.
            if full.contains("$mono$") {
                continue;
            }
            by_exact_name.entry(full).or_default().push(fd);
            let mut parts = full.rsplit('.');
            let bare = parts.next().unwrap_or(full);
            let owner_leaf = parts.next();
            if let Some(parent) = fd.parent_type {
                by_owner_bare.entry((parent, bare)).or_default().push(fd);
            }
            if let Some(leaf) = owner_leaf {
                by_leaf_bare.entry((leaf, bare)).or_default().push(fd);
            }
        }

        Self {
            by_exact_name,
            by_owner_bare,
            by_leaf_bare,
            enumerate_tid,
        }
    }

    fn resolve_return(
        &self,
        module: &VbcModule,
        recv_ty: &TypeRef,
        method_id: u32,
        arg_count: u8,
        first_arg_ty: Option<&TypeLat>,
        witness_args: Option<&[TypeRef]>,
    ) -> TypeLat {
        let (base_tid, recv_args): (TypeId, &[TypeRef]) = match peel_ref(recv_ty) {
            TypeRef::Concrete(tid) => (*tid, &[]),
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            _ => return TypeLat::Conflict,
        };
        if matches!(base_tid, TypeId::UNIT | TypeId::PTR) {
            return TypeLat::Conflict;
        }
        if let Some(desc) = module.get_type(base_tid)
            && desc.kind == TypeKind::Protocol
        {
            return TypeLat::Conflict;
        }
        let Some(method_name) = module.get_string(StringId(method_id)) else {
            return TypeLat::Conflict;
        };
        let expected_arity = 1 + usize::from(arg_count);
        let owner_leaf = type_leaf_name(module, base_tid);
        let bare = method_name.rsplit('.').next().unwrap_or(method_name);

        // Concrete standard-library `Result<T, E>.map_err(f)` / `.map(f)` when
        // the callback argument has a known function signature.
        if base_tid == TypeId::RESULT
            && recv_args.len() == 2
            && arg_count == 1
            && let Some(TypeLat::Known(arg0)) = first_arg_ty
            && let TypeRef::Function { return_type, .. } | TypeRef::Rank2Function { return_type, .. } =
                peel_ref(arg0)
        {
            if bare == "map_err" {
                return TypeLat::Known(TypeRef::Instantiated {
                    base: TypeId::RESULT,
                    args: vec![recv_args[0].clone(), (**return_type).clone()],
                });
            }
            if bare == "map" {
                return TypeLat::Known(TypeRef::Instantiated {
                    base: TypeId::RESULT,
                    args: vec![(**return_type).clone(), recv_args[1].clone()],
                });
            }
        }

        // Concrete standard-library iterator adaptors (`ListIter`, `Enumerate`,
        // `SliceIter`, `IntoIter`) whose `.next()` / `.enumerate()` signatures
        // project through `Self.Item` or `Iterator` default methods.
        if arg_count == 0
            && let Some(elem) = iter_element_type(module, recv_ty, 0)
        {
            if bare == "next" {
                return TypeLat::Known(TypeRef::Instantiated {
                    base: TypeId::MAYBE,
                    args: vec![elem],
                });
            }
            if bare == "enumerate"
                && let Some(enum_tid) = self.enumerate_tid
            {
                return TypeLat::Known(TypeRef::Instantiated {
                    base: enum_tid,
                    args: vec![peel_ref(recv_ty).clone()],
                });
            }
        }

        let matches_owner = |fd: &FunctionDescriptor| -> bool {
            if fd.params.len() != expected_arity {
                return false;
            }
            if fd.parent_type == Some(base_tid) {
                return true;
            }
            if let Some(leaf) = owner_leaf
                && let Some(full) = module.get_string(fd.name)
            {
                let mut parts = full.rsplit('.');
                let _bare = parts.next();
                if parts.next() == Some(leaf) {
                    return true;
                }
            }
            false
        };

        let mut matched: List<&FunctionDescriptor> = List::new();
        if method_name.contains('.') {
            if let Some(cands) = self.by_exact_name.get(&method_name) {
                for &fd in cands {
                    if matches_owner(fd) {
                        matched.push(fd);
                    }
                }
            }
        }
        if matched.is_empty() {
            let bare = method_name.rsplit('.').next().unwrap_or(method_name);
            if let Some(cands) = self.by_owner_bare.get(&(base_tid, bare)) {
                for &fd in cands {
                    if fd.params.len() == expected_arity {
                        matched.push(fd);
                    }
                }
            }
            if matched.is_empty()
                && let Some(leaf) = owner_leaf
                && let Some(cands) = self.by_leaf_bare.get(&(leaf, bare))
            {
                for &fd in cands {
                    if matches_owner(fd) {
                        matched.push(fd);
                    }
                }
            }
        }

        if matched.is_empty() {
            return TypeLat::Conflict;
        }

        let mut results = List::new();
        for fd in matched {
            let raw = fd.semantic_return.as_ref().unwrap_or(&fd.return_type);
            let sub = if fd.type_params.is_empty() {
                raw.clone()
            } else if let Some(wa) = witness_args
                && wa.len() == fd.type_params.len()
            {
                let Some(s) = substitute_type_params(raw, &fd.type_params, wa, 0) else {
                    return TypeLat::Conflict;
                };
                s
            } else if !recv_args.is_empty() {
                // Receiver supplies the leading type parameters (e.g. `T` on
                // `Heap<T>.as_mut`, `K, V` on `Map<K, V>.remove_slot`, `T, E`
                // on `Result<T, E>.map_err`). Also accept a trailing witness.
                let mut combined: List<TypeRef> = List::new();
                for a in recv_args {
                    combined.push(a.clone());
                }
                if let Some(wa) = witness_args
                    && combined.len() + wa.len() == fd.type_params.len()
                {
                    for a in wa {
                        combined.push(a.clone());
                    }
                }
                let Some(s) = substitute_type_params(raw, &fd.type_params, &combined, 0) else {
                    return TypeLat::Conflict;
                };
                if type_ref_contains_generic(&s, 0) && !type_ref_contains_generic(recv_ty, 0) {
                    return TypeLat::Conflict;
                }
                s
            } else if !type_ref_contains_generic(raw, 0) {
                raw.clone()
            } else {
                return TypeLat::Conflict;
            };
            results.push(sub);
        }
        TypeLat::from_items(results)
    }
}

/// A declaration can veto a physical scalar proof. It never supplies one.
pub(super) fn declared_scalar_field(module: &VbcModule, owner: &TypeRef, field: u32) -> Maybe<TypeId> {
    match record_field_type(module, &TypeLat::Known(owner.clone()), field) {
        TypeLat::Known(TypeRef::Concrete(id @ (TypeId::INT | TypeId::BOOL))) => Some(id),
        _ => None,
    }
}

fn record_field_type(module: &VbcModule, base_ty: &TypeLat, field_idx: u32) -> TypeLat {
    match base_ty {
        TypeLat::Known(t) => match peel_ref(t) {
            TypeRef::Concrete(owner) => module
                .get_type(*owner)
                .and_then(|desc| desc.fields.get(field_idx as usize))
                .map(|f| {
                    TypeLat::Known(
                        f.declaration_type
                            .as_ref()
                            .unwrap_or(&f.type_ref)
                            .clone(),
                    )
                })
                .unwrap_or(TypeLat::Conflict),
            TypeRef::Instantiated { base, args } => module
                .get_type(*base)
                .and_then(|desc| {
                    let field = desc.fields.get(field_idx as usize)?;
                    let raw = field.declaration_type.as_ref().unwrap_or(&field.type_ref);
                    substitute_type_params(raw, &desc.type_params, args, 0)
                })
                .map(TypeLat::Known)
                .unwrap_or(TypeLat::Conflict),
            TypeRef::Tuple(elems) => match elems.get(field_idx as usize) {
                Some(e) if *e != TypeRef::Generic(TypeParamId(u16::MAX)) => {
                    TypeLat::Known(e.clone())
                }
                _ => TypeLat::Conflict,
            },
            _ => TypeLat::Conflict,
        },
        TypeLat::Top => TypeLat::Top,
        TypeLat::AnyOf(_) | TypeLat::UnmanagedAlloc | TypeLat::Conflict => TypeLat::Conflict,
    }
}

fn step_state<'ctx>(
    module: &VbcModule,
    methods: Option<&MethodIndex<'_>>,
    tls_slots: Option<&Map<i64, TypeLat>>,
    selected: Option<&impl Fn(u32) -> Maybe<FunctionValue<'ctx>>>,
    returns: Option<&ArrayReturns<'ctx>>,
    witness_args: Option<&[TypeRef]>,
    proven: Maybe<ProvenVariantTag>,
    op: &I,
    state: &mut RegState,
) {
    match op {
        I::LoadSmallI { dst, value } => {
            let i = usize::from(dst.0);
            if i < state.ty.len() {
                state.ty[i] = TypeLat::Known(TypeRef::Concrete(TypeId::INT));
                state.packed[i] = Lat::Conflict;
                state.ints[i] = Lat::Known(i64::from(*value));
            }
        }
        I::LoadI { dst, value } => {
            let i = usize::from(dst.0);
            if i < state.ty.len() {
                state.ty[i] = TypeLat::Known(TypeRef::Concrete(TypeId::INT));
                state.packed[i] = Lat::Conflict;
                state.ints[i] = Lat::Known(*value);
            }
        }
        I::Mov { dst, src } => {
            let d = usize::from(dst.0);
            let s = usize::from(src.0);
            if d < state.ty.len() {
                if s < state.ty.len() {
                    state.ty[d] = state.ty[s].clone();
                    state.packed[d] = state.packed[s].clone();
                    state.ints[d] = state.ints[s].clone();
                } else {
                    state.set_unknown(*dst);
                }
            }
        }
        I::Ref { dst, src }
        | I::RefMut { dst, src }
        | I::RefLocal { dst, src }
        | I::RefObj { dst, src }
        | I::RefChecked { dst, src, .. }
        | I::RefUnsafe { dst, src, .. } => {
            let d = usize::from(dst.0);
            let ty = state.get_ty(*src).clone();
            if d < state.ty.len() {
                state.ty[d] = ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::Deref { dst, ref_reg } => {
            let d = usize::from(dst.0);
            let peel_deref = |t: &TypeRef| -> TypeRef {
                let p = peel_ref(t);
                if let TypeRef::Instantiated { base, args } = p
                    && args.len() == 1
                    && (*base == TypeId::HEAP
                        || *base == TypeId::SHARED
                        || type_leaf_name(module, *base) == Some("MutexGuard"))
                {
                    return args[0].clone();
                }
                p.clone()
            };
            let ty = match state.get_ty(*ref_reg) {
                TypeLat::Known(t) => TypeLat::Known(peel_deref(t)),
                TypeLat::AnyOf(ts) => TypeLat::from_items(ts.iter().map(peel_deref).collect()),
                other => other.clone(),
            };
            if d < state.ty.len() {
                state.ty[d] = ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::New { dst, type_id, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = TypeLat::Known(TypeRef::Concrete(TypeId(*type_id)));
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::NewG { dst, type_id, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let tid = TypeId(*type_id);
                let is_generic = module
                    .get_type(tid)
                    .is_some_and(|desc| !desc.type_params.is_empty());
                state.ty[d] = if is_generic {
                    TypeLat::Known(TypeRef::Instantiated {
                        base: tid,
                        args: Vec::new(),
                    })
                } else {
                    TypeLat::Known(TypeRef::Concrete(tid))
                };
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::InitMemory { dst, type_ref, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = TypeLat::Known(type_ref.clone());
                state.packed[d] = match normalize_byte_array(Some(module), type_ref).as_ref() {
                    TypeRef::Array { element, length }
                        if matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8))
                            && *length > 0 =>
                    {
                        Lat::Known(*length)
                    }
                    _ => Lat::Conflict,
                };
                state.ints[d] = Lat::Conflict;
            }
        }
        I::MemExtended { sub_op, operands }
            if *sub_op == MemSubOpcode::NewByteArray.to_byte() =>
        {
            if let Ok(layout) = PackedArrayLayout::for_subopcode(*sub_op)
                .ok_or(())
                .and_then(|l| l.decode(operands, &mut 0).map_err(|_| ()))
            {
                let [dst, len_reg, _] = layout.regs;
                let count = match state.get_int(len_reg) {
                    Lat::Known(n) if *n > 0 => Lat::Known(*n as u64),
                    _ => Lat::Conflict,
                };
                let d = usize::from(dst.0);
                if d < state.ty.len() {
                    state.ty[d] = match count {
                        Lat::Known(n) => TypeLat::Known(TypeRef::Array {
                            element: Box::new(TypeRef::Concrete(TypeId::U8)),
                            length: n,
                        }),
                        _ => TypeLat::Conflict,
                    };
                    state.packed[d] = count;
                    state.ints[d] = Lat::Conflict;
                }
            }
        }
        I::CloneTyped { dst, src, type_ref } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let src_packed = state.get_packed(*src).clone();
                let next_packed = match (
                    &src_packed,
                    normalize_byte_array(Some(module), type_ref).as_ref(),
                ) {
                    (
                        Lat::Known(count),
                        TypeRef::Array { element, length },
                    ) if matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8))
                        && count == length =>
                    {
                        Lat::Known(*count)
                    }
                    _ => Lat::Conflict,
                };
                state.ty[d] = TypeLat::Known(type_ref.clone());
                state.packed[d] = next_packed;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::GetF { dst, obj, field_idx } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let field_ty = record_field_type(module, state.get_ty(*obj), *field_idx);
                state.ty[d] = field_ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::AsVar { dst, value, tag } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let payload_ty = match state.get_ty(*value) {
                    TypeLat::Known(t) => match peel_ref(t) {
                        TypeRef::Instantiated { base, args } => {
                            if *base == TypeId::RESULT && args.len() == 2 {
                                match *tag {
                                    0 => TypeLat::Known(args[0].clone()),
                                    1 => TypeLat::Known(args[1].clone()),
                                    _ => TypeLat::Conflict,
                                }
                            } else if *base == TypeId::MAYBE && args.len() == 1 {
                                if *tag == 1 {
                                    TypeLat::Known(args[0].clone())
                                } else {
                                    TypeLat::Top
                                }
                            } else {
                                module
                                    .get_type(*base)
                                    .and_then(|desc| {
                                        let v = desc.variants.iter().find(|v| v.tag == *tag)?;
                                        let p = v.payload.as_ref()?;
                                        substitute_type_params(p, &desc.type_params, args, 0)
                                    })
                                    .map(TypeLat::Known)
                                    .unwrap_or(TypeLat::Conflict)
                            }
                        }
                        TypeRef::Concrete(owner) => module
                            .get_type(*owner)
                            .and_then(|desc| {
                                desc.variants
                                    .iter()
                                    .find(|v| v.tag == *tag)
                                    .and_then(|v| v.payload.clone())
                            })
                            .map(TypeLat::Known)
                            .unwrap_or(TypeLat::Conflict),
                        _ => TypeLat::Conflict,
                    },
                    TypeLat::Top => TypeLat::Top,
                    TypeLat::AnyOf(_) | TypeLat::UnmanagedAlloc | TypeLat::Conflict => {
                        TypeLat::Conflict
                    }
                };
                state.ty[d] = payload_ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::GetVariantData {
            dst,
            variant,
            field,
        }
        | I::GetVariantDataRef {
            dst,
            variant,
            field,
        } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let payload_ty = match state.get_ty(*variant) {
                    TypeLat::Known(t) => variant_field_payloads(module, t, *field, proven),
                    TypeLat::Top => TypeLat::Top,
                    TypeLat::AnyOf(_) | TypeLat::UnmanagedAlloc | TypeLat::Conflict => {
                        TypeLat::Conflict
                    }
                };
                state.ty[d] = payload_ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::GetE { dst, arr, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let elem_ty = match state.get_ty(*arr) {
                    TypeLat::Known(t) => match peel_ref(t) {
                        TypeRef::Instantiated { args, .. } if args.len() == 1 => {
                            TypeLat::Known(args[0].clone())
                        }
                        TypeRef::Slice(inner) | TypeRef::Array { element: inner, .. } => {
                            TypeLat::Known((**inner).clone())
                        }
                        _ => TypeLat::Conflict,
                    },
                    TypeLat::Top => TypeLat::Top,
                    TypeLat::AnyOf(_) | TypeLat::UnmanagedAlloc | TypeLat::Conflict => {
                        TypeLat::Conflict
                    }
                };
                state.ty[d] = elem_ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::Pack {
            dst,
            src_start,
            count,
        } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let mut elems = Vec::with_capacity(usize::from(*count));
                for offset in 0..*count {
                    let elem = src_start
                        .0
                        .checked_add(u16::from(offset))
                        .and_then(|r| match state.get_ty(Reg(r)) {
                            TypeLat::Known(t) => Some(t.clone()),
                            _ => None,
                        })
                        .unwrap_or(TypeRef::Generic(TypeParamId(u16::MAX)));
                    elems.push(elem);
                }
                state.ty[d] = TypeLat::Known(TypeRef::Tuple(elems));
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::Unpack {
            dst_start,
            tuple,
            count,
        } => {
            let elems = match state.get_ty(*tuple) {
                TypeLat::Known(t) => match peel_ref(t) {
                    TypeRef::Tuple(es) if es.len() == usize::from(*count) => Some(es.clone()),
                    _ => None,
                },
                _ => None,
            };
            for offset in 0..*count {
                let Some(r) = dst_start.0.checked_add(u16::from(offset)) else {
                    break;
                };
                let d = usize::from(r);
                if d < state.ty.len() {
                    state.ty[d] = match elems.as_ref().map(|es| &es[usize::from(offset)]) {
                        Some(t) if *t != TypeRef::Generic(TypeParamId(u16::MAX)) => {
                            TypeLat::Known(t.clone())
                        }
                        _ => TypeLat::Conflict,
                    };
                    state.packed[d] = Lat::Conflict;
                    state.ints[d] = Lat::Conflict;
                }
            }
        }
        I::Call { dst, func_id, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let callee = crate::llvm::context::FunctionContext::resolve_call_in(
                    module, 0, *func_id,
                )
                .ok();
                state.ty[d] = callee
                    .map(|fd| {
                        TypeLat::Known(
                            fd.semantic_return
                                .as_ref()
                                .unwrap_or(&fd.return_type)
                                .clone(),
                        )
                    })
                    .unwrap_or(TypeLat::Conflict);
                let packed = callee
                    .and_then(|fd| {
                        let target = selected?(fd.id.0)?;
                        let ret = returns?;
                        let fact = ret
                            .arrays
                            .get(&target)
                            .copied()
                            .or_else(|| ret.projections.get(&target).map(|p| p.fact))?;
                        match fact {
                            Fact::Packed {
                                width: 1,
                                float: false,
                                count,
                            } if count > 0 => Some(count),
                            _ => None,
                        }
                    })
                    .map(Lat::Known)
                    .unwrap_or(Lat::Conflict);
                state.packed[d] = packed;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::CallG {
            dst,
            func_id,
            type_args,
            ..
        } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let callee = crate::llvm::context::FunctionContext::resolve_call_in(
                    module, 0, *func_id,
                )
                .ok();
                state.ty[d] = callee
                    .and_then(|fd| {
                        let raw = fd.semantic_return.as_ref().unwrap_or(&fd.return_type);
                        substitute_type_params(raw, &fd.type_params, type_args, 0)
                    })
                    .map(TypeLat::Known)
                    .unwrap_or(TypeLat::Conflict);
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::CallM {
            dst,
            receiver,
            method_id,
            args,
        } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let first_arg_ty = (args.count > 0).then(|| state.get_ty(args.start));
                let ret_ty = match (methods, state.get_ty(*receiver)) {
                    (Some(idx), TypeLat::Known(recv_ty)) => idx.resolve_return(
                        module,
                        recv_ty,
                        *method_id,
                        args.count,
                        first_arg_ty,
                        witness_args,
                    ),
                    _ => TypeLat::Conflict,
                };
                state.ty[d] = ret_ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::LoadK { dst, const_id } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let ty = match module.constants.get(*const_id as usize) {
                    Some(verum_vbc::module::Constant::Function(fid)) => {
                        crate::llvm::context::FunctionContext::resolve_call_in(module, 0, fid.0)
                            .ok()
                            .map(|fd| {
                                let ret = fd
                                    .semantic_return
                                    .as_ref()
                                    .unwrap_or(&fd.return_type)
                                    .clone();
                                TypeLat::Known(TypeRef::Function {
                                    is_async: false,
                                    params: Vec::new(),
                                    return_type: Box::new(ret),
                                    contexts: smallvec::SmallVec::new(),
                                })
                            })
                            .unwrap_or(TypeLat::Conflict)
                    }
                    Some(verum_vbc::module::Constant::String(_)) => {
                        TypeLat::Known(TypeRef::Concrete(TypeId::TEXT))
                    }
                    Some(verum_vbc::module::Constant::Int(_)) => {
                        TypeLat::Known(TypeRef::Concrete(TypeId::INT))
                    }
                    _ => TypeLat::Conflict,
                };
                state.ty[d] = ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = match module.constants.get(*const_id as usize) {
                    Some(verum_vbc::module::Constant::Int(v)) => Lat::Known(*v),
                    _ => Lat::Conflict,
                };
            }
        }
        I::NewClosure { dst, func_id, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let ty = crate::llvm::context::FunctionContext::resolve_call_in(module, 0, *func_id)
                    .ok()
                    .map(|fd| {
                        let ret = fd
                            .semantic_return
                            .as_ref()
                            .unwrap_or(&fd.return_type)
                            .clone();
                        TypeLat::Known(TypeRef::Function {
                            is_async: false,
                            params: Vec::new(),
                            return_type: Box::new(ret),
                            contexts: smallvec::SmallVec::new(),
                        })
                    })
                    .unwrap_or(TypeLat::Conflict);
                state.ty[d] = ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::CallClosureTyped { dst, type_ref, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = match peel_ref(type_ref) {
                    TypeRef::Function { return_type, .. }
                    | TypeRef::Rank2Function { return_type, .. } => {
                        TypeLat::Known((**return_type).clone())
                    }
                    _ => TypeLat::Conflict,
                };
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::CallClosure { dst, closure, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = match state.get_ty(*closure) {
                    TypeLat::Known(t) => match peel_ref(t) {
                        TypeRef::Function { return_type, .. }
                        | TypeRef::Rank2Function { return_type, .. } => {
                            TypeLat::Known((**return_type).clone())
                        }
                        _ => TypeLat::Conflict,
                    },
                    _ => TypeLat::Conflict,
                };
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::IterNew { dst, iterable } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = state.get_ty(*iterable).clone();
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::IterNext {
            dst,
            has_next,
            iter,
        } => {
            let elem_ty = match state.get_ty(*iter) {
                TypeLat::Known(t) => iter_element_type(module, t, 0)
                    .map(TypeLat::Known)
                    .unwrap_or(TypeLat::Conflict),
                _ => TypeLat::Conflict,
            };
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = elem_ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
            let h = usize::from(has_next.0);
            if h < state.ty.len() {
                state.ty[h] = TypeLat::Known(TypeRef::Concrete(TypeId::BOOL));
                state.packed[h] = Lat::Conflict;
                state.ints[h] = Lat::Conflict;
            }
        }
        I::StaticSlotRef { dst, type_ref, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = TypeLat::Known(type_ref.clone());
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::GpuExtended { sub_op, operands } => {
            if GpuSubOpcode::from_byte(*sub_op).is_some() {
                if !operands.is_empty() {
                    if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                        state.set_unknown(dst);
                    } else {
                        state.clear_all();
                    }
                }
            } else {
                state.clear_all();
            }
        }
        I::CbgrExtended { sub_op, operands } => {
            if *sub_op == CbgrSubOpcode::RefField.to_byte() {
                if let Ok(([dst, base], field_idx)) =
                    decode_record_field_projection(operands, &mut 0)
                {
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        let field_ty = record_field_type(module, state.get_ty(base), field_idx);
                        state.ty[d] = field_ty;
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            } else if *sub_op == CbgrSubOpcode::RefListElement.to_byte() {
                if let Ok(([dst, container, _], _)) =
                    verum_vbc::encoding::decode_element_projection(operands, &mut 0)
                {
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        let elem_ty = match state.get_ty(container) {
                            TypeLat::Known(t) => match peel_ref(t) {
                                TypeRef::Instantiated { args, .. } if args.len() == 1 => {
                                    TypeLat::Known(args[0].clone())
                                }
                                TypeRef::Slice(inner) | TypeRef::Array { element: inner, .. } => {
                                    TypeLat::Known((**inner).clone())
                                }
                                _ => TypeLat::Conflict,
                            },
                            TypeLat::Top => TypeLat::Top,
                            TypeLat::AnyOf(_) | TypeLat::UnmanagedAlloc | TypeLat::Conflict => {
                                TypeLat::Conflict
                            }
                        };
                        state.ty[d] = elem_ty;
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            } else if *sub_op == CbgrSubOpcode::AllocateUser.to_byte() {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        state.ty[d] = TypeLat::UnmanagedAlloc;
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            } else if *sub_op == CbgrSubOpcode::Alloc.to_byte()
                || *sub_op == CbgrSubOpcode::AllocZeroed.to_byte()
                || *sub_op == CbgrSubOpcode::ReallocInternal.to_byte()
            {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        state.ty[d] = TypeLat::Known(TypeRef::Instantiated {
                            base: TypeId::RESULT,
                            args: vec![
                                TypeRef::Tuple(vec![
                                    TypeRef::Concrete(TypeId::PTR),
                                    TypeRef::Concrete(TypeId::U32),
                                    TypeRef::Concrete(TypeId::U16),
                                ]),
                                TypeRef::Tuple(Vec::new()),
                            ],
                        });
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            } else if let Ok(Some([dst, src])) = crate::llvm::instruction::place_alias(*sub_op, operands) {
                let d = usize::from(dst.0);
                let s = usize::from(src.0);
                if d < state.ty.len() {
                    if s < state.ty.len() {
                        state.ty[d] = state.ty[s].clone();
                        state.packed[d] = state.packed[s].clone();
                        state.ints[d] = state.ints[s].clone();
                    } else {
                        state.set_unknown(dst);
                    }
                }
            } else if let Some(ops) = super::operands::Operands::for_packed_result(op) {
                clear_written(state, ops.assignment);
            }
        }
        I::FfiExtended { sub_op, operands } => match SystemSubOpcode::from_byte(*sub_op) {
            Some(SystemSubOpcode::StructFieldAddr) => {
                if let Ok(([dst, _], _, _)) =
                    verum_vbc::encoding::decode_field_address(operands, &mut 0)
                {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
            Some(SystemSubOpcode::StructFieldLoad) => {
                if let Ok(([dst, _], _)) =
                    verum_vbc::encoding::ForeignScalarField::decode(operands, &mut 0)
                {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
            Some(
                SystemSubOpcode::StructFieldStore
                | SystemSubOpcode::SetErrno
                | SystemSubOpcode::ClearErrno
                | SystemSubOpcode::CFree
                | SystemSubOpcode::FreeCallback,
            ) => {}
            Some(SystemSubOpcode::CAlloc) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        state.ty[d] = TypeLat::UnmanagedAlloc;
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            }
            Some(
                SystemSubOpcode::LoadSymbol
                | SystemSubOpcode::GetLibrary
                | SystemSubOpcode::IsSymbolResolved
                | SystemSubOpcode::MarshalToC
                | SystemSubOpcode::MarshalFromC
                | SystemSubOpcode::StringToC
                | SystemSubOpcode::StringFromC
                | SystemSubOpcode::ArrayToC
                | SystemSubOpcode::ArrayFromC
                | SystemSubOpcode::StructToC
                | SystemSubOpcode::StructFromC
                | SystemSubOpcode::GetErrno
                | SystemSubOpcode::GetLastError
                | SystemSubOpcode::CRealloc
                | SystemSubOpcode::CMemcpy
                | SystemSubOpcode::CMemset
                | SystemSubOpcode::CMemmove
                | SystemSubOpcode::CMemcmp
                | SystemSubOpcode::CreateCallback,
            ) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
            Some(
                SystemSubOpcode::CallFfiC
                | SystemSubOpcode::CallFfiStdcall
                | SystemSubOpcode::CallFfiSysV64
                | SystemSubOpcode::CallFfiFastcall
                | SystemSubOpcode::CallFfiAarch64
                | SystemSubOpcode::CallFfiWin64Arm64,
            ) => {
                let decoded = (|| -> Option<()> {
                    if operands.len() < 6 {
                        return None;
                    }
                    let arg_count = usize::from(operands[4]);
                    let mut pos = 5usize;
                    let ret_reg = verum_vbc::encoding::decode_reg(operands, &mut pos).ok()?;
                    state.set_unknown(ret_reg);
                    for _ in 0..arg_count {
                        let _ = verum_vbc::encoding::decode_reg(operands, &mut pos).ok()?;
                    }
                    if pos < operands.len() {
                        let wb_count = usize::from(operands[pos]);
                        pos += 1;
                        for _ in 0..wb_count {
                            if pos >= operands.len() {
                                return None;
                            }
                            pos += 1;
                            let src = verum_vbc::encoding::decode_reg(operands, &mut pos).ok()?;
                            state.set_unknown(src);
                        }
                    }
                    Some(())
                })();
                if decoded.is_none() {
                    state.clear_all();
                }
            }
            Some(SystemSubOpcode::CallFfiVariadic | SystemSubOpcode::CallFfiIndirect) => {
                if operands.len() >= 7 {
                    let mut pos = 6usize;
                    if let Ok(ret_reg) = verum_vbc::encoding::decode_reg(operands, &mut pos) {
                        state.set_unknown(ret_reg);
                    } else {
                        state.clear_all();
                    }
                } else {
                    state.clear_all();
                }
            }
            None => state.clear_all(),
        },
        I::TextExtended { sub_op, operands } => {
            if TextSubOpcode::from_byte(*sub_op).is_some()
                && let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0)
            {
                state.set_unknown(dst);
            } else {
                state.clear_all();
            }
        }
        I::MathExtended { operands, .. } | I::CharExtended { operands, .. } => {
            if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                state.set_unknown(dst);
            } else {
                state.clear_all();
            }
        }
        I::MemExtended { sub_op, operands } => match MemSubOpcode::from_byte(*sub_op) {
            Some(
                MemSubOpcode::Dealloc
                | MemSubOpcode::Swap
                | MemSubOpcode::VolatileCopy
                | MemSubOpcode::VolatileSet
                | MemSubOpcode::SharedSlotInit
                | MemSubOpcode::SharedSlotDrop
                | MemSubOpcode::DerefMutRaw
                | MemSubOpcode::PtrWriteVolatile
                | MemSubOpcode::PtrWrite
                | MemSubOpcode::PtrWriteRecord
                | MemSubOpcode::PtrWriteUnalignedRecord
                | MemSubOpcode::ByteArrayStore
                | MemSubOpcode::TypedArrayStore
                | MemSubOpcode::HeapSlotDrop,
            ) => {}
            Some(MemSubOpcode::Alloc | MemSubOpcode::AllocZeroed) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        state.ty[d] = TypeLat::UnmanagedAlloc;
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            }
            Some(
                MemSubOpcode::PtrAdd
                | MemSubOpcode::PtrSub
                | MemSubOpcode::PtrAddT
                | MemSubOpcode::PtrSubT,
            ) => {
                let mut cursor = 0usize;
                if let (Ok(dst), Ok(ptr)) = (
                    verum_vbc::encoding::decode_reg(operands, &mut cursor),
                    verum_vbc::encoding::decode_reg(operands, &mut cursor),
                ) {
                    let next_ty = match state.get_ty(ptr) {
                        TypeLat::UnmanagedAlloc => TypeLat::UnmanagedAlloc,
                        TypeLat::Known(t) => match peel_ref(t) {
                            TypeRef::Instantiated { base, .. }
                                if !base.is_builtin() || is_disjoint_builtin_container(*base) =>
                            {
                                TypeLat::Known(t.clone())
                            }
                            TypeRef::Concrete(owner) if is_disjoint_builtin_container(*owner) => {
                                TypeLat::Known(t.clone())
                            }
                            TypeRef::Slice(_) | TypeRef::Array { .. } | TypeRef::Tuple(_) => {
                                TypeLat::Known(t.clone())
                            }
                            _ => TypeLat::Conflict,
                        },
                        _ => TypeLat::Conflict,
                    };
                    let d = usize::from(dst.0);
                    if d < state.ty.len() {
                        state.ty[d] = next_ty;
                        state.packed[d] = Lat::Conflict;
                        state.ints[d] = Lat::Conflict;
                    }
                } else {
                    state.clear_all();
                }
            }
            Some(_) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
            None => state.clear_all(),
        },
        I::TimeExtended { sub_op, operands } => match TimeSubOpcode::from_byte(*sub_op) {
            Some(TimeSubOpcode::SleepNanos | TimeSubOpcode::SleepMillis) => {}
            Some(_) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
            None => state.clear_all(),
        },
        I::ArithExtended { operands, .. } => {
            if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                state.set_unknown(dst);
            } else {
                state.clear_all();
            }
        }
        I::CubicalExtended { dst, .. } => {
            state.set_unknown(*dst);
        }
        I::TakePanic {
            message,
            file,
            line,
            column,
        } => {
            state.set_unknown(*message);
            state.set_unknown(*file);
            state.set_unknown(*line);
            state.set_unknown(*column);
        }
        I::SysExtended { sub_op, operands } => match SysSubOpcode::from_byte(*sub_op) {
            Some(
                SysSubOpcode::EnvSet
                | SysSubOpcode::EnvUnset
                | SysSubOpcode::ContextSlotSet
                | SysSubOpcode::ContextSlotClear
                | SysSubOpcode::ContextSlotSetPointer,
            ) => {}
            Some(SysSubOpcode::LinuxSignalWatch) | None => state.clear_all(),
            Some(_) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
        },
        I::SyncExtended { sub_op, operands } => match SyncSubOpcode::from_byte(*sub_op) {
            Some(
                SyncSubOpcode::SpinlockLock
                | SyncSubOpcode::SpinlockUnlock
                | SyncSubOpcode::ParkNs
                | SyncSubOpcode::Unpark
                | SyncSubOpcode::WaitgroupAdd
                | SyncSubOpcode::WaitgroupDone
                | SyncSubOpcode::WaitgroupWait
                | SyncSubOpcode::WaitgroupDestroy
                | SyncSubOpcode::ThreadFence
                | SyncSubOpcode::CompilerFence
                | SyncSubOpcode::TlsSlotSet
                | SyncSubOpcode::TlsSlotClear,
            ) => {}
            Some(_) => {
                if let Ok(dst) = verum_vbc::encoding::decode_reg(operands, &mut 0) {
                    state.set_unknown(dst);
                } else {
                    state.clear_all();
                }
            }
            None => state.clear_all(),
        },
        I::SetVariantData {
            variant,
            field,
            value,
        } => {
            if *field == 0
                && matches!(
                    state.get_ty(*variant),
                    TypeLat::Known(TypeRef::Concrete(tid)) if *tid == TypeId::MAYBE
                )
                && let TypeLat::Known(vty) = state.get_ty(*value).clone()
            {
                let v = usize::from(variant.0);
                if v < state.ty.len() {
                    state.ty[v] = TypeLat::Known(TypeRef::Instantiated {
                        base: TypeId::MAYBE,
                        args: vec![vty],
                    });
                }
            }
        }
        I::MakeVariant {
            dst,
            field_count,
            ..
        } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                // Untyped MakeVariant does not identify the nominal sum type.
                let _ = field_count;
                state.set_unknown(*dst);
            }
        }
        I::MakeVariantTyped {
            dst,
            type_id,
            field_count,
            ..
        } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                if *type_id == TypeId::MAYBE.0 {
                    state.ty[d] = if *field_count == 0 {
                        TypeLat::Known(TypeRef::Instantiated {
                            base: TypeId::MAYBE,
                            args: Vec::new(),
                        })
                    } else {
                        TypeLat::Known(TypeRef::Concrete(TypeId::MAYBE))
                    };
                    state.packed[d] = Lat::Conflict;
                    state.ints[d] = Lat::Conflict;
                } else {
                    state.set_unknown(*dst);
                }
            }
        }
        I::TlsGet { dst, slot } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let ty = match (tls_slots, state.get_int(*slot)) {
                    (Some(slots), Lat::Known(k)) => match slots.get(k) {
                        Some(t) if !matches!(t, TypeLat::Top) => t.clone(),
                        _ => TypeLat::Conflict,
                    },
                    _ => TypeLat::Conflict,
                };
                state.ty[d] = ty;
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::TypeResource { dst, type_ref } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let mode = module.resource_discipline(type_ref);
                state.ty[d] = TypeLat::Known(TypeRef::Concrete(TypeId::INT));
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Known(i64::from(mode as u8));
            }
        }
        I::CmpI { op, dst, a, b } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                let res = match (state.get_int(*a), state.get_int(*b)) {
                    (Lat::Known(x), Lat::Known(y)) => {
                        use verum_vbc::instruction::CompareOp;
                        let bval = match op {
                            CompareOp::Eq => x == y,
                            CompareOp::Ne => x != y,
                            CompareOp::Lt => x < y,
                            CompareOp::Le => x <= y,
                            CompareOp::Gt => x > y,
                            CompareOp::Ge => x >= y,
                        };
                        Lat::Known(i64::from(bval))
                    }
                    _ => Lat::Conflict,
                };
                state.ty[d] = TypeLat::Known(TypeRef::Concrete(TypeId::BOOL));
                state.packed[d] = Lat::Conflict;
                state.ints[d] = res;
            }
        }
        I::SetF { .. }
        | I::SetE { .. }
        | I::SetFieldNamed { .. }
        | I::TlsSet { .. }
        | I::DerefMut { .. }
        | I::Jmp { .. }
        | I::JmpIf { .. }
        | I::JmpNot { .. }
        | I::JmpCmp { .. }
        | I::Switch { .. }
        | I::Ret { .. }
        | I::RetV
        | I::Nop
        | I::TryBegin { .. }
        | I::TryEnd
        | I::RethrowException
        | I::DropRef { .. }
        | I::DropTyped { .. }
        | I::SetCallWitness { .. }
        | I::BindMethodReceiver { .. }
        | I::BindProtocolReceiver { .. }
        | I::Assert { .. }
        | I::ListPush { .. }
        | I::ChkRef { .. }
        | I::Panic { .. }
        | I::Throw { .. }
        | I::LocalStorage { .. }
        | I::TailCall { .. }
        | I::MapSet { .. }
        | I::ProgramStaticSet { .. }
        | I::PtrWriteRecord { .. }
        | I::Yield { .. }
        | I::AsyncYield
        | I::NurseryEnter { .. }
        | I::NurseryExit { .. }
        | I::NurserySetTimeout { .. }
        | I::NurserySetMaxTasks { .. }
        | I::NurserySetErrorBehavior { .. }
        | I::AtomicStore { .. }
        | I::AtomicFence { .. }
        | I::NurseryCancel { .. }
        | I::Spec { .. }
        | I::Guard { .. }
        | I::LogExtended { .. }
        | I::LoopHint { .. }
        | I::BranchHint { .. }
        | I::PrefetchHint { .. }
        | I::PanicAt { .. }
        | I::PanicValue { .. }
        | I::Trap
        | I::Unreachable => {}
        I::NewMap { dst, .. } => {
            let d = usize::from(dst.0);
            if d < state.ty.len() {
                state.ty[d] = TypeLat::Known(TypeRef::Concrete(TypeId::MAP));
                state.packed[d] = Lat::Conflict;
                state.ints[d] = Lat::Conflict;
            }
        }
        I::AtomicLoad { dst, .. }
        | I::AtomicCas { dst, .. }
        | I::CallV { dst, .. }
        | I::CallR { dst, .. }
        | I::IsType { dst, .. }
        | I::LoadF { dst, .. }
        | I::LoadT { dst, .. }
        | I::TypeIdentity { dst, .. }
        | I::TypeInspect { dst, .. }
        | I::TypeLayout { dst, .. }
        | I::ProgramStaticGet { dst, .. }
        | I::TargetHasAtomic { dst, .. }
        | I::TargetHasFeature { dst, .. }
        | I::CvtIC { dst, .. }
        | I::CvtCI { dst, .. }
        | I::BinaryF { dst, .. }
        | I::BinaryG { dst, .. }
        | I::UnaryF { dst, .. }
        | I::CmpF { dst, .. }
        | I::CmpG { dst, .. }
        | I::CvtIF { dst, .. }
        | I::CvtFI { dst, .. }
        | I::CvtToF { dst, .. }
        | I::ListPop { dst, .. }
        | I::MapGet { dst, .. }
        | I::MapContains { dst, .. }
        | I::Clone { dst, .. }
        | I::RetainCopy { dst, .. }
        | I::DerefWideRef { dst, .. }
        | I::HeapSlot { dst, .. }
        | I::GenCreate { dst, .. }
        | I::GenNext { dst, .. }
        | I::GenHasNext { dst, .. }
        | I::NurseryInit { dst, .. }
        | I::NurserySpawn { dst, .. }
        | I::NurseryGetError { dst, .. }
        | I::ToString { dst, .. }
        | I::Concat { dst, .. }
        | I::GetException { dst }
        | I::DiscardException { dst } => {
            state.set_unknown(*dst);
        }
        _ => {
            if let Some(ops) = super::operands::Operands::for_packed_result(op) {
                clear_written(state, ops.assignment);
            } else {
                // Unknown opcode may clobber an arbitrary register: fail closed.
                state.clear_all();
            }
        }
    }
}

fn clear_written(state: &mut RegState, assignment: super::operands::Assignment) {
    use super::operands::Assignment;
    match assignment {
        Assignment::None => {}
        Assignment::Overwrite(r) | Assignment::Allocate(r) | Assignment::Move(r, _) => {
            state.set_unknown(r);
        }
        Assignment::OverwritePair(a, b) => {
            state.set_unknown(a);
            state.set_unknown(b);
        }
        Assignment::OverwriteRange(range) => {
            for r in range.iter() {
                state.set_unknown(r);
            }
        }
    }
}

fn preceding_call_witness(body: &[I], pc: usize) -> Option<&[TypeRef]> {
    let mut back = pc;
    for _ in 0..3 {
        back = back.checked_sub(1)?;
        match &body[back] {
            I::SetCallWitness { type_args } => return Some(type_args.as_slice()),
            I::BindMethodReceiver { .. } | I::BindProtocolReceiver { .. } => continue,
            _ => return None,
        }
    }
    None
}

fn run_cfg_dataflow<'ctx>(
    module: &VbcModule,
    methods: Option<&MethodIndex<'_>>,
    tls_slots: Option<&Map<i64, TypeLat>>,
    body: &[I],
    params: &[ParamDescriptor],
    semantic_params: Option<&[Option<TypeRef>]>,
    reg_count: usize,
    selected: Option<&impl Fn(u32) -> Maybe<FunctionValue<'ctx>>>,
    returns: Option<&ArrayReturns<'ctx>>,
) -> Maybe<List<Option<RegState>>> {
    if body.is_empty() || body.len() > MAX_BODY_LEN || reg_count > MAX_REGISTERS {
        return None;
    }
    let mut states: List<Option<RegState>> = List::from_elem(None, body.len());
    states[0] = Some(RegState::entry(reg_count, params, semantic_params));
    let tags = if body.iter().any(|op| matches!(op, I::GetVariantData { field: 0, .. })) {
        InstructionFlow::build(module, body).ok()?.proven_variant_tags(body).ok()?
    } else {
        Map::new()
    };
    // Visit forward branches in instruction order. This coalesces incoming
    // edges at their join before walking a long common tail. Backedges still
    // re-enqueue their headers under the same work limit.
    let mut worklist = OrderedSet::new();
    worklist.insert(0usize);
    let max_steps = body.len().saturating_mul(MAX_WORKLIST_MULTIPLIER).max(64);
    let mut steps = 0usize;

    while let Some(pc) = worklist.pop_first() {
        steps += 1;
        if steps > max_steps {
            return None;
        }
        let Some(mut out) = states[pc].clone() else {
            continue;
        };
        let witness_args = matches!(body[pc], I::CallM { .. })
            .then(|| preceding_call_witness(body, pc))
            .flatten();
        step_state(
            module,
            methods,
            tls_slots,
            selected,
            returns,
            witness_args,
            tags.get(&pc).copied(),
            &body[pc],
            &mut out,
        );
        // Unconditionally aborting compile-time-false asserts (e.g. unresolved
        // generic `TypeResource` ownership checks) and unresolved generic witness
        // queries cannot fall through at runtime.
        match &body[pc] {
            I::Assert { cond, .. } if matches!(out.get_int(*cond), Lat::Known(0)) => continue,
            I::TypeLayout {
                type_ref, property, ..
            } if verum_vbc::type_layout::query(module, type_ref, *property).is_none() => {
                continue;
            }
            I::LoadT { type_ref, .. } if type_ref.is_generic() => continue,
            I::InitMemory { type_ref, .. }
                if type_ref.is_generic()
                    && verum_vbc::type_layout::storage_init_layout(module, type_ref)
                        .ok()
                        .flatten()
                        .is_none() =>
            {
                continue;
            }
            _ => {}
        }
        let edges = Edges::of(&body[pc]);
        let mut ok = true;
        if edges
            .successors(pc, body.len(), |target| {
                if target >= body.len() {
                    return;
                }
                let changed = match &mut states[target] {
                    Some(existing) => existing.join_from(&out),
                    slot @ None => {
                        *slot = Some(out.clone());
                        true
                    }
                };
                if changed {
                    worklist.insert(target);
                }
            })
            .is_err()
        {
            ok = false;
        }
        if !ok {
            return None;
        }
    }
    Some(states)
}

fn is_disjoint_builtin_container(id: TypeId) -> bool {
    matches!(
        id,
        TypeId::MAP
            | TypeId::LIST
            | TypeId::SET
            | TypeId::TEXT
            | TypeId::DEQUE
            | TypeId::ARRAY
            | TypeId::MAYBE
            | TypeId::RESULT
            | TypeId::HEAP
            | TypeId::SHARED
            | TypeId::RANGE
    )
}

fn is_raw_write_mem_subop(sub_op: u8) -> bool {
    matches!(
        MemSubOpcode::from_byte(sub_op),
        Some(
            MemSubOpcode::PtrWrite
                | MemSubOpcode::PtrWriteVolatile
                | MemSubOpcode::DerefMutRaw
                | MemSubOpcode::Swap
                | MemSubOpcode::Replace
                | MemSubOpcode::VolatileCopy
                | MemSubOpcode::VolatileSet
                | MemSubOpcode::RawStoreU8
                | MemSubOpcode::RawStoreI32
                | MemSubOpcode::RawStoreI64
                | MemSubOpcode::PtrWriteRecord
                | MemSubOpcode::PtrWriteUnalignedRecord
        )
    )
}

/// A store into a different instance is not an initializer. Follow the
/// fresh register to the first installation on each path, stopping before
/// any publication, overwrite, read or unmodelled instruction. The normal
/// SetF analysis still checks every subsequent replacement of this field.
fn initialized_before_use(
    body: &[I],
    states: &[Option<RegState>],
    allocation: usize,
    object: Reg,
    field: u32,
    count: u64,
    budget: &mut usize,
) -> bool {
    let protected = Set::from_iter([object]);
    let mut pending = OrderedSet::new();
    pending.insert(allocation + 1);
    while let Some(pc) = pending.pop_first() {
        let Some(remaining) = budget.checked_sub(1) else {
            return false;
        };
        *budget = remaining;
        let Some(op) = body.get(pc) else { return false };
        match op {
            I::SetF {
                obj,
                field_idx,
                value,
            } if *obj == object => {
                if *value == object {
                    return false;
                }
                if *field_idx == field {
                    if !states[pc]
                        .as_ref()
                        .is_some_and(|st| st.get_packed(*value) == &Lat::Known(count))
                    {
                        return false;
                    }
                    continue;
                }
            }
            // These operand roles omit the container from the escape list:
            // reading even an unexposed, uninitialized record is inadmissible.
            I::GetE { arr, .. } | I::SetE { arr, .. } | I::Len { arr, .. } if *arr == object => {
                return false;
            }
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if *cond == object => return false,
            I::JmpCmp { a, b, .. } if *a == object || *b == object => return false,
            I::TimeExtended { sub_op, operands } if TimeSubOpcode::from_byte(*sub_op).is_some() => {
                let mut cursor = 0;
                if !verum_vbc::encoding::decode_reg(operands, &mut cursor)
                    .is_ok_and(|reg| reg != object && cursor == operands.len())
                {
                    return false;
                }
            }
            _ if super::operands::Operands::for_packed_result(op)
                .is_some_and(|roles| roles.preserves_slice_parameters(&protected)) => {}
            _ => return false,
        }
        let mut forward = false;
        let mut valid = true;
        if Edges::of(op)
            .successors(pc, body.len(), |next| {
                if next <= pc || next >= body.len() {
                    valid = false;
                } else {
                    forward = true;
                    pending.insert(next);
                }
            })
            .is_err()
            || !valid
            || !forward
        {
            return false;
        }
    }
    true
}

/// Closed-world whole-program analysis of concrete record `[Byte; N]` fields.
pub(in crate::llvm) fn analyze<'ctx>(
    module: &VbcModule,
    reachable: Option<&HashSet<u32>>,
    selected: &impl Fn(u32) -> Maybe<FunctionValue<'ctx>>,
    returns: &ArrayReturns<'ctx>,
) -> SealedRecordFields {
    let Some(reachable) = reachable else {
        return SealedRecordFields::default();
    };

    let mut candidates: Map<(TypeId, u32), u64> = Map::new();
    let mut by_owner: Map<TypeId, List<u32>> = Map::new();
    let mut by_field_idx: Map<u32, List<TypeId>> = Map::new();
    let mut by_field_name: Map<Text, List<(TypeId, u32)>> = Map::new();

    for desc in &module.types {
        if desc.id.is_builtin() || desc.kind != TypeKind::Record || !desc.type_params.is_empty() {
            continue;
        }
        for (idx, field) in desc.fields.iter().enumerate() {
            let fidx = idx as u32;
            if let TypeRef::Array { element, length } =
                normalize_byte_array(Some(module), &field.type_ref).as_ref()
                && matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8))
                && *length > 0
            {
                candidates.insert((desc.id, fidx), *length);
                by_owner.entry(desc.id).or_default().push(fidx);
                by_field_idx.entry(fidx).or_default().push(desc.id);
                if let Some(name) = module.get_string(field.name) {
                    by_field_name
                        .entry(Text::from(name))
                        .or_default()
                        .push((desc.id, fidx));
                }
            }
        }
    }

    if candidates.is_empty() {
        return SealedRecordFields::default();
    }

    let mut seen_packed: Set<(TypeId, u32)> = Set::new();
    let mut disqualified: Set<(TypeId, u32)> = Set::new();
    let method_index = MethodIndex::build(module);

    // Closed-world TLS slot type inference for `verum_tls_get`/`verum_tls_set`:
    // sound per slot when every reachable `TlsSet` uses a constant slot index,
    // and any slot whose mutable address is taken via `StaticSlotRef` or
    // `StaticMutAddr` is poisoned to `TypeLat::Conflict`.
    // Note: `SyncSubOpcode::TlsSlotSet` writes the separate `__verum_tls_slots`
    // array and never aliases `verum_tls_set`/`verum_tls_get`.
    let mut tls_slots: Map<i64, TypeLat> = Map::new();
    let mut tls_sound = true;
    let trace = std::env::var_os("VERUM_TRACE_SEALED_FIELDS").is_some();
    for fd in &module.functions {
        if !reachable.contains(&fd.id.0) {
            continue;
        }
        let Some(body) = fd.instructions.as_deref().filter(|b| !b.is_empty()) else {
            continue;
        };
        for (pc, op) in body.iter().enumerate() {
            match op {
                I::StaticSlotRef {
                    thread_local: true,
                    mutable: true,
                    slot,
                    ..
                } => {
                    tls_slots.insert(i64::from(*slot), TypeLat::Conflict);
                }
                I::MemExtended { sub_op, operands }
                    if matches!(
                        MemSubOpcode::from_byte(*sub_op),
                        Some(MemSubOpcode::StaticMutAddr | MemSubOpcode::StaticMutAddrSized)
                    ) =>
                {
                    let mut cursor = 0usize;
                    let trailing =
                        if *sub_op == MemSubOpcode::StaticMutAddrSized.to_byte() { 4 } else { 2 };
                    if verum_vbc::encoding::decode_reg(operands, &mut cursor).is_ok()
                        && cursor + trailing == operands.len()
                    {
                        let slot = u16::from_le_bytes([operands[cursor], operands[cursor + 1]]);
                        // Compiler-emitted `__tls_init_*` mirror suffix writes the exact
                        // same register already observed at the preceding `TlsSet`.
                        let is_init_mirror = *sub_op == MemSubOpcode::StaticMutAddr.to_byte()
                            && pc + 3 == body.len()
                            && verum_vbc::module::scalar_initializer_mirror(body, slot).is_some();
                        if !is_init_mirror {
                            tls_slots.insert(i64::from(slot), TypeLat::Conflict);
                        }
                    } else {
                        tls_sound = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !tls_sound {
            break;
        }
        if !body.iter().any(|op| matches!(op, I::TlsSet { .. })) {
            continue;
        }
        let reg_count = usize::from(fd.register_count)
            .max(fd.params.len())
            .max(1);
        let Some(states) = run_cfg_dataflow(
            module,
            Some(&method_index),
            None,
            body,
            &fd.params,
            fd.semantic_parameter_types(),
            reg_count,
            Some(selected),
            Some(returns),
        ) else {
            if trace {
                let fn_name = module.get_string(fd.name).unwrap_or("<?>");
                eprintln!("[sealed-fields] tls bail: budget fn={fn_name}");
            }
            tls_sound = false;
            break;
        };
        for (pc, op) in body.iter().enumerate() {
            if let I::TlsSet { slot, val } = op
                && let Some(ref st) = states[pc]
            {
                if let Lat::Known(slot_idx) = *st.get_int(*slot) {
                    tls_slots
                        .entry(slot_idx)
                        .or_insert(TypeLat::Top)
                        .join_with(st.get_ty(*val));
                } else {
                    if trace {
                        let fn_name = module.get_string(fd.name).unwrap_or("<?>");
                        eprintln!("[sealed-fields] tls bail: dynamic slot fn={fn_name} pc={pc}");
                    }
                    tls_sound = false;
                    break;
                }
            }
        }
        if !tls_sound {
            break;
        }
    }
    if !tls_sound {
        tls_slots.clear();
    } else if trace {
        for (slot, ty) in &tls_slots {
            let label = match ty {
                TypeLat::Known(_) => "Known",
                TypeLat::AnyOf(_) => "AnyOf",
                TypeLat::Top => "Top",
                TypeLat::UnmanagedAlloc => "Unmanaged",
                TypeLat::Conflict => "Conflict",
            };
            eprintln!("[sealed-fields] tls slot={slot} state={label}");
        }
    }
    let disqualify_owner = |owner: TypeId, disqualified: &mut Set<(TypeId, u32)>, why: &str, fn_name: &str| {
        if let Some(fields) = by_owner.get(&owner) {
            if trace {
                let tname = module.get_type_name(owner);
                let tname = tname.as_deref().unwrap_or("?");
                eprintln!("[sealed-fields] disqualify_owner({tname}) why={why} fn={fn_name}");
            }
            for &fidx in fields {
                disqualified.insert((owner, fidx));
            }
        }
    };

    let disqualify_field_idx = |fidx: u32, disqualified: &mut Set<(TypeId, u32)>, why: &str, fn_name: &str, pc: usize| {
        if trace && by_field_idx.contains_key(&fidx) {
            eprintln!("[sealed-fields] disqualify_field_idx({fidx}) why={why} fn={fn_name} pc={pc}");
        }
        if let Some(owners) = by_field_idx.get(&fidx) {
            for &owner in owners {
                disqualified.insert((owner, fidx));
            }
        }
    };

    for fd in &module.functions {
        if !reachable.contains(&fd.id.0) {
            continue;
        }
        let fn_name = module.get_string(fd.name).unwrap_or("<?>");
        let body = fd.instructions.as_deref().filter(|b| !b.is_empty());
        let Some(body) = body else {
            if fd.has_source_body && !fd.requires_intrinsic_implementation() {
                if std::env::var_os("VERUM_TRACE_SEALED_FIELDS").is_some() {
                    eprintln!(
                        "[sealed-fields] global bail: missing body for source fn id={} name={:?}",
                        fd.id.0,
                        module.get_string(fd.name)
                    );
                }
                // Missing body for a reachable source function -> fail closed globally.
                return SealedRecordFields::default();
            }
            // Bodyless extern/FFI/intrinsic declaration: disqualify any candidate
            // record type appearing in its signature.
            let mut mentioned = Set::new();
            collect_mentioned_types(&fd.return_type, &mut mentioned);
            for p in &fd.params {
                collect_mentioned_types(&p.type_ref, &mut mentioned);
            }
            for owner in mentioned {
                disqualify_owner(owner, &mut disqualified, "bodyless", fn_name);
            }
            continue;
        };

        let needs_scan = body.iter().any(|op| {
            matches!(op, I::New { type_id, .. } if by_owner.contains_key(&TypeId(*type_id))) || matches!(
                op,
                I::SetF { .. }
                    | I::NewG { .. }
                    | I::InitMemory { .. }
                    | I::SetFieldNamed { .. }
                    | I::PtrWriteRecord { .. }
            ) || matches!(
                op,
                I::CbgrExtended { sub_op, .. }
                    if *sub_op == CbgrSubOpcode::RefField.to_byte()
                        || *sub_op == CbgrSubOpcode::RefFieldNamed.to_byte()
            ) || matches!(
                op,
                I::FfiExtended { sub_op, .. }
                    if *sub_op == SystemSubOpcode::StructFieldAddr.to_byte()
                        || *sub_op == SystemSubOpcode::StructFieldStore.to_byte()
            ) || matches!(
                op,
                I::MemExtended { sub_op, .. } if is_raw_write_mem_subop(*sub_op)
            )
        });
        if !needs_scan {
            continue;
        }

        let reg_count = usize::from(fd.register_count)
            .max(fd.params.len())
            .max(1);
        let states = run_cfg_dataflow(
            module,
            Some(&method_index),
            (!tls_slots.is_empty()).then_some(&tls_slots),
            body,
            &fd.params,
            fd.semantic_parameter_types(),
            reg_count,
            Some(selected),
            Some(returns),
        );

        let Some(states) = states else {
            // Exceeded budget on a function with field writes/borrows -> disqualify
            // conservatively any candidate touched in this function.
            for (pc, op) in body.iter().enumerate() {
                match op {
                    I::SetF { field_idx, .. } => disqualify_field_idx(*field_idx, &mut disqualified, "budget-setf", fn_name, pc),
                    I::New { type_id, .. } | I::NewG { type_id, .. } => {
                        disqualify_owner(TypeId(*type_id), &mut disqualified, "budget-new", fn_name);
                    }
                    I::InitMemory { type_ref, .. } => {
                        let mut mentioned = Set::new();
                        collect_mentioned_types(type_ref, &mut mentioned);
                        for owner in mentioned {
                            disqualify_owner(owner, &mut disqualified, "budget-initmem", fn_name);
                        }
                    }
                    I::SetFieldNamed { name, .. } => {
                        if let Some(field_name) = module.get_string(StringId(*name))
                            && let Some(entries) = by_field_name.get(&Text::from(field_name))
                        {
                            for &k in entries {
                                disqualified.insert(k);
                            }
                        }
                    }
                    I::CbgrExtended { sub_op, operands }
                        if *sub_op == CbgrSubOpcode::RefField.to_byte() =>
                    {
                        if let Ok((_, fidx)) = decode_record_field_projection(operands, &mut 0) {
                            disqualify_field_idx(fidx, &mut disqualified, "budget-reffield", fn_name, pc);
                        }
                    }
                    I::CbgrExtended { sub_op, operands }
                        if *sub_op == CbgrSubOpcode::RefFieldNamed.to_byte() =>
                    {
                        if let Ok((_, name_id)) = decode_record_field_projection(operands, &mut 0)
                            && let Some(name) = module.get_string(StringId(name_id))
                            && let Some(entries) = by_field_name.get(&Text::from(name))
                        {
                            for &k in entries {
                                disqualified.insert(k);
                            }
                        }
                    }
                    I::FfiExtended { sub_op, operands }
                        if *sub_op == SystemSubOpcode::StructFieldAddr.to_byte() =>
                    {
                        if let Ok((_, slot, storage)) =
                            verum_vbc::encoding::decode_field_address(operands, &mut 0)
                        {
                            if matches!(
                                storage,
                                verum_vbc::encoding::FieldAddressStorage::Managed
                                    | verum_vbc::encoding::FieldAddressStorage::Legacy
                            ) && slot.is_multiple_of(8)
                            {
                                disqualify_field_idx(
                                    u32::from(slot / 8),
                                    &mut disqualified,
                                    "budget-sfa",
                                    fn_name,
                                    pc,
                                );
                            } else {
                                if trace {
                                    eprintln!("[sealed-fields] global bail: budget-sfa-foreign fn={fn_name} pc={pc}");
                                }
                                return SealedRecordFields::default();
                            }
                        } else {
                            return SealedRecordFields::default();
                        }
                    }
                    I::FfiExtended { sub_op, operands }
                        if *sub_op == SystemSubOpcode::StructFieldStore.to_byte() =>
                    {
                        if let Ok((_, field)) =
                            verum_vbc::encoding::ForeignScalarField::decode(operands, &mut 0)
                            && field.offset.is_multiple_of(8)
                        {
                            disqualify_field_idx(
                                u32::from(field.offset / 8),
                                &mut disqualified,
                                "budget-sfs",
                                fn_name,
                                pc,
                            );
                        }
                    }
                    _ => {}
                }
            }
            continue;
        };

        let has_raw_write = body.iter().any(|op| {
            matches!(op, I::PtrWriteRecord { .. })
                || matches!(
                    op,
                    I::MemExtended { sub_op, .. } if is_raw_write_mem_subop(*sub_op)
                )
        });
        if has_raw_write {
            let mut mentioned = Set::new();
            collect_mentioned_types(&fd.return_type, &mut mentioned);
            for p in &fd.params {
                collect_mentioned_types(&p.type_ref, &mut mentioned);
            }
            for op in body {
                match op {
                    I::New { type_id, .. } | I::NewG { type_id, .. } => {
                        mentioned.insert(TypeId(*type_id));
                    }
                    I::CloneTyped { type_ref, .. } | I::InitMemory { type_ref, .. } => {
                        collect_mentioned_types(type_ref, &mut mentioned);
                    }
                    _ => {}
                }
            }
            for owner in mentioned {
                disqualify_owner(owner, &mut disqualified, "raw-write", fn_name);
            }
        }

        let mut budget = body.len().saturating_mul(MAX_WORKLIST_MULTIPLIER).max(64);
        for (pc, op) in body.iter().enumerate() {
            let Some(ref st) = states[pc] else {
                continue;
            };
            match op {
                I::New { dst, type_id, field_count } => {
                    let owner = TypeId(*type_id);
                    for &field in by_owner.get(&owner).into_iter().flatten() {
                        let key = (owner, field);
                        if !disqualified.contains(&key)
                            && (field >= *field_count || !initialized_before_use(
                                body, &states, pc, *dst, field, candidates[&key], &mut budget,
                            ))
                        {
                            if trace {
                                eprintln!("[sealed-fields] incomplete record owner={owner:?} field={field} fn={fn_name} pc={pc}");
                            }
                            disqualified.insert(key);
                        }
                    }
                }
                I::NewG { type_id, .. } => {
                    disqualify_owner(TypeId(*type_id), &mut disqualified, "newg", fn_name);
                }
                I::InitMemory { type_ref, .. } => {
                    let mut mentioned = Set::new();
                    collect_mentioned_types(type_ref, &mut mentioned);
                    for owner in mentioned {
                        disqualify_owner(owner, &mut disqualified, "initmem", fn_name);
                    }
                }
                I::SetFieldNamed { name, .. } => {
                    if let Some(field_name) = module.get_string(StringId(*name))
                        && let Some(entries) = by_field_name.get(&Text::from(field_name))
                    {
                        for &k in entries {
                            disqualified.insert(k);
                        }
                    }
                }
                I::FfiExtended { sub_op, operands }
                    if *sub_op == SystemSubOpcode::StructFieldAddr.to_byte() =>
                {
                    let Ok(([_, receiver], slot, storage)) =
                        verum_vbc::encoding::decode_field_address(operands, &mut 0)
                    else {
                        return SealedRecordFields::default();
                    };
                    let managed_field = matches!(
                        storage,
                        verum_vbc::encoding::FieldAddressStorage::Managed
                            | verum_vbc::encoding::FieldAddressStorage::Legacy
                    ) && slot.is_multiple_of(8);
                    let fidx = u32::from(slot / 8);
                    let check_sfa = |t: &TypeRef, disqualified: &mut Set<(TypeId, u32)>| -> bool {
                        match peel_ref(t) {
                            TypeRef::Concrete(owner) if !owner.is_builtin() => {
                                if managed_field {
                                    if candidates.contains_key(&(*owner, fidx)) {
                                        disqualified.insert((*owner, fidx));
                                    }
                                } else {
                                    disqualify_owner(*owner, disqualified, "sfa-foreign", fn_name);
                                }
                                true
                            }
                            TypeRef::Concrete(owner) if is_disjoint_builtin_container(*owner) => {
                                true
                            }
                            TypeRef::Instantiated { base, .. }
                                if !base.is_builtin() || is_disjoint_builtin_container(*base) =>
                            {
                                true
                            }
                            TypeRef::Slice(_)
                            | TypeRef::Array { .. }
                            | TypeRef::Tuple(_)
                            | TypeRef::Function { .. }
                            | TypeRef::Rank2Function { .. } => true,
                            _ => false,
                        }
                    };
                    match st.get_ty(receiver) {
                        TypeLat::Known(t) => {
                            if !check_sfa(t, &mut disqualified) {
                                if managed_field {
                                    disqualify_field_idx(
                                        fidx,
                                        &mut disqualified,
                                        "sfa-other",
                                        fn_name,
                                        pc,
                                    );
                                } else {
                                    if trace {
                                        eprintln!("[sealed-fields] global bail: sfa-other fn={fn_name} pc={pc} ty={t:?}");
                                    }
                                    return SealedRecordFields::default();
                                }
                            }
                        }
                        TypeLat::AnyOf(ts) => {
                            for t in ts {
                                if !check_sfa(t, &mut disqualified) {
                                    if managed_field {
                                        disqualify_field_idx(
                                            fidx,
                                            &mut disqualified,
                                            "sfa-anyof-other",
                                            fn_name,
                                            pc,
                                        );
                                    } else {
                                        if trace {
                                            eprintln!("[sealed-fields] global bail: sfa-other fn={fn_name} pc={pc} ty={t:?}");
                                        }
                                        return SealedRecordFields::default();
                                    }
                                }
                            }
                        }
                        TypeLat::UnmanagedAlloc => {}
                        TypeLat::Top | TypeLat::Conflict => {
                            if managed_field {
                                disqualify_field_idx(
                                    fidx,
                                    &mut disqualified,
                                    "sfa-unknown",
                                    fn_name,
                                    pc,
                                );
                            } else {
                                if trace {
                                    eprintln!("[sealed-fields] global bail: sfa-unknown fn={fn_name} pc={pc}");
                                }
                                return SealedRecordFields::default();
                            }
                        }
                    }
                }
                I::FfiExtended { sub_op, operands }
                    if *sub_op == SystemSubOpcode::StructFieldStore.to_byte() =>
                {
                    if let Ok(([_, receiver], field)) =
                        verum_vbc::encoding::ForeignScalarField::decode(operands, &mut 0)
                    {
                        let fidx = u32::from(field.slot / 8);
                        let check_sfs = |t: &TypeRef, disqualified: &mut Set<(TypeId, u32)>| {
                            match peel_ref(t) {
                                TypeRef::Concrete(owner) if !owner.is_builtin() => {
                                    if candidates.contains_key(&(*owner, fidx)) {
                                        if trace {
                                            let tname = module.get_type_name(*owner);
                                            let tname = tname.as_deref().unwrap_or("?");
                                            eprintln!("[sealed-fields] disqualify_candidate({tname}#{fidx}) why=sfs fn={fn_name} pc={pc}");
                                        }
                                        disqualified.insert((*owner, fidx));
                                    }
                                }
                                TypeRef::Concrete(owner)
                                    if is_disjoint_builtin_container(*owner) => {}
                                TypeRef::Instantiated { base, .. }
                                    if !base.is_builtin()
                                        || is_disjoint_builtin_container(*base) => {}
                                TypeRef::Slice(_)
                                | TypeRef::Array { .. }
                                | TypeRef::Tuple(_)
                                | TypeRef::Function { .. }
                                | TypeRef::Rank2Function { .. } => {}
                                _ => {
                                    disqualify_field_idx(
                                        fidx,
                                        disqualified,
                                        "sfs-other",
                                        fn_name,
                                        pc,
                                    );
                                }
                            }
                        };
                        match st.get_ty(receiver) {
                            TypeLat::Known(t) => check_sfs(t, &mut disqualified),
                            TypeLat::AnyOf(ts) => {
                                for t in ts {
                                    check_sfs(t, &mut disqualified);
                                }
                            }
                            TypeLat::UnmanagedAlloc => {}
                            TypeLat::Top | TypeLat::Conflict => {
                                disqualify_field_idx(
                                    fidx,
                                    &mut disqualified,
                                    "sfs-unknown",
                                    fn_name,
                                    pc,
                                );
                            }
                        }
                    }
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == CbgrSubOpcode::RefFieldNamed.to_byte() =>
                {
                    if let Ok((_, name_id)) = decode_record_field_projection(operands, &mut 0)
                        && let Some(name) = module.get_string(StringId(name_id))
                        && let Some(entries) = by_field_name.get(&Text::from(name))
                    {
                        for &k in entries {
                            disqualified.insert(k);
                        }
                    }
                }
                I::CbgrExtended { sub_op, operands }
                    if *sub_op == CbgrSubOpcode::RefField.to_byte() =>
                {
                    let Ok(([dst, base], fidx)) = decode_record_field_projection(operands, &mut 0)
                    else {
                        return SealedRecordFields::default();
                    };
                    if !is_readonly_ref_field(body, pc, dst) {
                        let check_rf = |t: &TypeRef, disqualified: &mut Set<(TypeId, u32)>| {
                            match peel_ref(t) {
                                TypeRef::Concrete(owner) if !owner.is_builtin() => {
                                    if candidates.contains_key(&(*owner, fidx)) {
                                        if trace {
                                            let tname = module.get_type_name(*owner);
                                            let tname = tname.as_deref().unwrap_or("?");
                                            eprintln!("[sealed-fields] disqualify_candidate({tname}#{fidx}) why=reffield fn={fn_name} pc={pc}");
                                        }
                                        disqualified.insert((*owner, fidx));
                                    }
                                }
                                TypeRef::Concrete(owner)
                                    if is_disjoint_builtin_container(*owner) => {}
                                TypeRef::Instantiated { base, .. }
                                    if !base.is_builtin()
                                        || is_disjoint_builtin_container(*base) => {}
                                TypeRef::Slice(_)
                                | TypeRef::Array { .. }
                                | TypeRef::Tuple(_)
                                | TypeRef::Function { .. }
                                | TypeRef::Rank2Function { .. } => {}
                                _ => {
                                    disqualify_field_idx(fidx, disqualified, "reffield-other", fn_name, pc);
                                }
                            }
                        };
                        match st.get_ty(base) {
                            TypeLat::Known(t) => check_rf(t, &mut disqualified),
                            TypeLat::AnyOf(ts) => {
                                for t in ts {
                                    check_rf(t, &mut disqualified);
                                }
                            }
                            TypeLat::UnmanagedAlloc => {}
                            TypeLat::Top | TypeLat::Conflict => {
                                disqualify_field_idx(fidx, &mut disqualified, "reffield-unknown", fn_name, pc);
                            }
                        }
                    }
                }
                I::SetF {
                    obj,
                    field_idx,
                    value,
                } => match st.get_ty(*obj) {
                    TypeLat::Known(t) => match peel_ref(t) {
                        TypeRef::Concrete(owner) if !owner.is_builtin() => {
                            if let Some(&expected_count) = candidates.get(&(*owner, *field_idx)) {
                                if *st.get_packed(*value) == Lat::Known(expected_count) {
                                    seen_packed.insert((*owner, *field_idx));
                                } else {
                                    if trace {
                                        let tname = module.get_type_name(*owner);
                                        let tname = tname.as_deref().unwrap_or("?");
                                        eprintln!("[sealed-fields] disqualify_candidate({tname}#{field_idx}) why=setf-nonpacked fn={fn_name} pc={pc}");
                                    }
                                    disqualified.insert((*owner, *field_idx));
                                }
                            }
                        }
                        TypeRef::Concrete(owner) if is_disjoint_builtin_container(*owner) => {}
                        TypeRef::Instantiated { base, .. }
                            if !base.is_builtin() || is_disjoint_builtin_container(*base) => {}
                        TypeRef::Slice(_)
                        | TypeRef::Array { .. }
                        | TypeRef::Tuple(_)
                        | TypeRef::Function { .. }
                        | TypeRef::Rank2Function { .. } => {}
                        _ => {
                            disqualify_field_idx(*field_idx, &mut disqualified, "setf-other", fn_name, pc);
                        }
                    },
                    TypeLat::AnyOf(ts) => {
                        // A union receiver can never certify `seen_packed`; conservatively
                        // disqualify any candidate concrete type or unknown member.
                        for t in ts {
                            match peel_ref(t) {
                                TypeRef::Concrete(owner) if !owner.is_builtin() => {
                                    if candidates.contains_key(&(*owner, *field_idx)) {
                                        disqualified.insert((*owner, *field_idx));
                                    }
                                }
                                TypeRef::Concrete(owner)
                                    if is_disjoint_builtin_container(*owner) => {}
                                TypeRef::Instantiated { base, .. }
                                    if !base.is_builtin()
                                        || is_disjoint_builtin_container(*base) => {}
                                TypeRef::Slice(_)
                                | TypeRef::Array { .. }
                                | TypeRef::Tuple(_)
                                | TypeRef::Function { .. }
                                | TypeRef::Rank2Function { .. } => {}
                                _ => {
                                    disqualify_field_idx(*field_idx, &mut disqualified, "setf-anyof-other", fn_name, pc);
                                }
                            }
                        }
                    }
                    TypeLat::UnmanagedAlloc => {}
                    TypeLat::Top | TypeLat::Conflict => {
                        disqualify_field_idx(*field_idx, &mut disqualified, "setf-unknown", fn_name, pc);
                    }
                },
                _ => {}
            }
        }
    }

    let mut fields = Map::new();
    for (&key, &count) in &candidates {
        if seen_packed.contains(&key) && !disqualified.contains(&key) {
            fields.insert(key, count);
        }
    }
    if std::env::var_os("VERUM_TRACE_SEALED_FIELDS").is_some() {
        eprintln!(
            "[sealed-fields] candidates={} seen_packed={} disqualified={} sealed={}",
            candidates.len(),
            seen_packed.len(),
            disqualified.len(),
            fields.len()
        );
        for (&(tid, fidx), &count) in &candidates {
            let seen = seen_packed.contains(&(tid, fidx));
            let disq = disqualified.contains(&(tid, fidx));
            let tname = module.get_type_name(tid);
            let tname = tname.as_deref().unwrap_or("?");
            if seen || tname.contains("G1Point") || tname.contains("G2Point") {
                eprintln!(
                    "[sealed-fields]   {tname}#{fidx} len={count} seen_packed={seen} disqualified={disq}"
                );
            }
        }
    }
    SealedRecordFields { fields }
}

/// Identifies reachable read-only `RefField` instructions in `body` whose base
/// object has a uniquely proven concrete `TypeId` and whose `(owner, field_idx)`
/// is certified in `sealed`.
pub(in crate::llvm) fn plan_readonly_field_reads(
    module: &VbcModule,
    flow: &InstructionFlow,
    body: &[I],
    params: &[ParamDescriptor],
    semantic_params: Option<&[Option<TypeRef>]>,
    reg_count: usize,
    sealed: &SealedRecordFields,
) -> Map<usize, u64> {
    let mut reads = Map::new();
    if sealed.is_empty() {
        return reads;
    }
    let has_ref_field = body.iter().any(|op| {
        matches!(
            op,
            I::CbgrExtended { sub_op, .. } if *sub_op == CbgrSubOpcode::RefField.to_byte()
        )
    });
    if !has_ref_field {
        return reads;
    }
    let reg_count = reg_count.max(params.len()).max(1);
    let no_selected: Option<&fn(u32) -> Maybe<FunctionValue<'static>>> = None;
    let Some(states) = run_cfg_dataflow(
        module,
        None,
        None,
        body,
        params,
        semantic_params,
        reg_count,
        no_selected,
        None,
    ) else {
        return reads;
    };
    for (pc, op) in body.iter().enumerate() {
        if !flow.reachable.get(pc).copied().unwrap_or(false) {
            continue;
        }
        let I::CbgrExtended { sub_op, operands } = op else {
            continue;
        };
        if *sub_op != CbgrSubOpcode::RefField.to_byte() {
            continue;
        }
        let Ok(([dst, base], fidx)) = decode_record_field_projection(operands, &mut 0) else {
            continue;
        };
        if !is_readonly_ref_field(body, pc, dst) {
            continue;
        }
        let Some(ref st) = states[pc] else {
            continue;
        };
        if let TypeLat::Known(t) = st.get_ty(base)
            && let TypeRef::Concrete(owner) = peel_ref(t)
            && let Some(count) = sealed.get(*owner, fidx)
        {
            reads.insert(pc, count);
        }
    }
    reads
}
