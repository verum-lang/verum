//! An immutable slice method can pass its input to a generic, closed
//! length projection. Keep this evidence separate from the ordinary direct
//! call graph: a generic invocation needs a checked binder on both ends.
use super::{ArchiveSynchrony, CoreMetadata, FunctionDescriptor};
use verum_ast::{
    FunctionParamKind,
    ty::{GenericParamKind, TypeKind},
};
use verum_common::{
    Text,
    value_use::{BindingId, ValueUseId, ValueUseOperation, ValueUseSite},
};
use verum_vbc::{
    CbgrTier, Instruction, Mutability, TypeId, TypeParamId, TypeRef, VbcModule,
    instruction::{CbgrSubOpcode, Reg},
};

pub(super) struct Projection {
    owner: Text,
    binder: Text,
    receiver: Option<Text>,
}

pub(super) fn selected(
    module: &VbcModule,
    f: &verum_vbc::FunctionDescriptor,
    ops: &[Instruction],
) -> Option<Projection> {
    use Instruction::*;
    if !f.is_generic || f.params.len() != 1 || f.type_params.len() != 1 || ops.len() > 4 {
        return None;
    }
    let formal = TypeRef::Generic(TypeParamId(0));
    let [
        Some(
            parameter @ TypeRef::Reference {
                inner,
                mutability: Mutability::Immutable,
                tier: CbgrTier::Tier0,
            },
        ),
    ] = f.semantic_parameter_types()?
    else {
        return None;
    };
    if !matches!(inner.as_ref(), TypeRef::Slice(item) if **item==formal) {
        return None;
    }
    let source = f.source_signature.as_ref()?;
    let [input] = source.params.as_slice() else {
        return None;
    };
    let symbol = &f.type_params[0];
    let binder = module.get_string(symbol.name)?;
    let owner = verum_vbc::module::declaration_origin(&module.name, f.origin_module, |i| {
        module.get_string(i)
    })
    .ok()?;
    if symbol.id != TypeParamId(0)
        || symbol.default.is_some()
        || !symbol.bounds.is_empty()
        || !symbol.type_bounds.is_empty()
        || f.invocation_type_params != 0
        || f.intrinsic_name.is_some()
        || !f.owned_value_parameters
        || source.is_cofix
        || source.is_variadic
        || source.generic_where_clause.is_some()
        || source.meta_where_clause.is_some()
        || source.is_unsafe
        || source.throws_clause.is_some()
        || !input.attributes.is_empty()
        || f.params[0].is_mut
        || f.params[0].default.is_some()
        || f.instructions.is_some()
        || !module
            .get_function(f.id)
            .is_some_and(|other| std::ptr::eq(other, f))
        || module
            .function_variants
            .iter()
            .any(|v| v.function_id == f.id)
    {
        return None;
    }
    let receiver = match ops {
        [
            Mov {
                dst: arg,
                src: Reg(0),
            },
            CallG {
                dst,
                func_id,
                type_args,
                args,
            },
            Mov { dst: ret, src },
            Ret { value },
        ] => {
            let catalogue = module.get_type(f.parent_type?)?;
            let receiver = module.get_string(catalogue.name)?;
            let plan = f.value_uses.as_ref()?;
            let [usage] = plan.uses.as_slice() else {
                return None;
            };
            if !source.generics.is_empty()
                || !matches!(input.kind, FunctionParamKind::SelfRef)
                || catalogue.structural_method_kind() != Some(verum_vbc::types::TypeKind::Slice)
                || catalogue.id != f.parent_type?
                || !matches!(&source.return_type.as_ref()?.kind, TypeKind::Int)
                || f.source_receiver.as_ref() != Some(inner)
                || module.get_string(f.name)?
                    != format!("{owner}.{}.{}", receiver, source.name.name)
                || f.params[0].type_ref != *parameter
                || f.semantic_return.as_ref() != Some(&f.return_type)
                || f.return_type != TypeRef::Concrete(TypeId::INT)
                || module.resolve_band_id(*func_id).is_some()
                || !matches!(type_args.as_slice(),[binding] if *binding==formal)
                || args.count != 1
                || args.start != *arg
                || arg.0 == 0
                || dst == arg
                || dst.0 == 0
                || ret.0 == 0
                || src != dst
                || ret != value
                || [arg, dst, ret].iter().any(|r| r.0 >= f.register_count)
                || !plan.matches_body(ops)
                || !plan.matches_signature(f)
                || usage.event.id != ValueUseId(0)
                || usage.event.binding != BindingId(0)
                || usage.event.site != ValueUseSite::Argument(0)
                || usage.event.operation != ValueUseOperation::Borrow
                || usage.event.destination.is_some()
                || usage.operand != *arg
                || usage.instruction != 1
                || usage.declaration_type.as_ref() != Some(parameter)
            {
                return None;
            }
            Some(receiver.into())
        }
        [
            query @ CbgrExtended { sub_op, operands },
            Mov { dst, src },
            Ret { value },
        ] => {
            let [declaration] = source.generics.as_slice() else {
                return None;
            };
            let GenericParamKind::Type {
                name,
                bounds,
                default: None,
            } = &declaration.kind
            else {
                return None;
            };
            let FunctionParamKind::Regular {
                ty,
                default_value: None,
                ..
            } = &input.kind
            else {
                return None;
            };
            let TypeKind::Reference {
                inner: referent,
                mutable: false,
            } = &ty.kind
            else {
                return None;
            };
            let TypeKind::Slice(item) = &referent.kind else {
                return None;
            };
            if !matches!(&item.kind,TypeKind::Path(p) if p.as_ident().is_some_and(|n|n.name==binder))
                || declaration.is_implicit
                || name.name != binder
                || !bounds.is_empty()
                || !matches!(&source.return_type.as_ref()?.kind, TypeKind::Path(path)
                    if path.as_ident().is_some_and(|id| id.name == "USize"))
                || f.value_uses.is_some()
                || f.parent_type.is_some()
                || f.source_receiver.is_some()
                || f.params[0].type_ref != **inner
                || f.return_type != TypeRef::Concrete(TypeId::USIZE)
                || f.semantic_return != Some(TypeRef::Concrete(TypeId::U64))
                || module.get_string(f.name)? != format!("{owner}.{}", source.name.name)
                || *sub_op != CbgrSubOpcode::SliceLen.to_byte()
                || !super::local_register_query(f.register_count, query)
                || src.0 == 0
                || dst.0 == 0
                || dst != value
                || dst.0 >= f.register_count
            {
                return None;
            }
            let mut cursor = 0;
            if verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()? != *src
                || verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()? != Reg(0)
            {
                return None;
            }
            None
        }
        _ => return None,
    };
    Some(Projection {
        owner: owner.into(),
        binder: binder.into(),
        receiver,
    })
}

impl Projection {
    pub(super) fn method(&self) -> bool {
        self.receiver.is_some()
    }

    // Only this one generic hand-off is admissible. Both ends have a
    // closed declaration and the leaf must be the actual slice query.
    // The fixed-point walk still independently requires that leaf to be
    // published, rejecting a missing definition or a conflicting site.
    pub(super) fn valid_edge(
        &self,
        caller: &FunctionDescriptor,
        calls: &[(Text, usize)],
        graph: &ArchiveSynchrony,
        metadata: &CoreMetadata,
    ) -> bool {
        let [(target, 1)] = calls else { return false };
        let Some(leaf) = graph
            .definitions
            .get(target)
            .and_then(Option::as_ref)
            .and_then(|selected| selected.projection.as_ref())
        else {
            return false;
        };
        self.matches(caller)
            && !leaf.method()
            && metadata
                .synchronous_definition(target)
                .is_some_and(|d| leaf.matches(d))
    }

    fn matches(&self, d: &FunctionDescriptor) -> bool {
        let [g] = d.generic_params.as_slice() else {
            return false;
        };
        let [param] = d.params.as_slice() else {
            return false;
        };
        d.origin_module_path.as_ref().unwrap_or(&d.module_path) == &self.owner
            && !d.is_unsafe
            && !d.is_async
            && d.contexts.is_empty()
            && d.intrinsic_id.is_none()
            && d.parent_type == self.receiver
            && !param.has_default
            && param.default_literal.is_none()
            && g.name == self.binder
            && g.pid == Some(0)
            && g.bounds.is_empty()
            && g.type_bounds.is_empty()
            && g.default.is_none()
            && param.ty == "&[__generic_0]"
            && if self.method() {
                d.return_type == "Int"
                    && matches!(d.impl_generic_names.as_slice(),[name] if *name==self.binder)
            } else {
                d.return_type == "UInt64" && d.impl_generic_names.is_empty()
            }
    }
}
