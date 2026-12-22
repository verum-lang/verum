//! Check source positions before ABI lowering erases the difference between
//! an ordinary void result and a function that never returns.

use super::{CodegenError, CodegenResult, VbcCodegen};
use smallvec::SmallVec;
use verum_ast::ty::{GenericArg, Type, TypeKind};
use verum_common::{Maybe, Set, Span};

/// Position being checked in the source signature, before ABI erasure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FfiDirection {
    /// A parameter or nested data position must carry a value.
    Input,
    /// Only an immediate result may describe a divergent call.
    Output,
}

impl FfiDirection {
    /// An output slot admits `!` only as its entire type. A callback starts
    /// its own signature even when the callback itself is a parameter.
    pub fn misplaced_never(self, ty: &Type) -> Maybe<Span> {
        self.find_never_data(ty, "", None)
    }

    fn find_never_data<'a>(
        self,
        ty: &'a Type,
        scope: &'a str,
        codegen: Maybe<&'a VbcCodegen>,
    ) -> Maybe<Span> {
        let mut pending = SmallVec::<[(&Type, &str, Self); 8]>::new();
        let mut aliases = Set::new();
        pending.push((ty, scope, self));
        while let Some((ty, scope, slot)) = pending.pop() {
            // Every nested data position loses the enclosing return privilege.
            let data = |child: &'a Type| (child, scope, Self::Input);
            match &ty.kind {
                TypeKind::Never if slot != Self::Output => return Some(ty.span),
                TypeKind::Function {
                    params,
                    return_type,
                    ..
                }
                | TypeKind::Rank2Function {
                    params,
                    return_type,
                    ..
                } => {
                    pending.push((return_type, scope, Self::Output));
                    pending.extend(params.iter().rev().map(data));
                }
                TypeKind::Pointer { inner, .. }
                | TypeKind::VolatilePointer { inner, .. }
                | TypeKind::Reference { inner, .. }
                | TypeKind::CheckedReference { inner, .. }
                | TypeKind::UnsafeReference { inner, .. }
                | TypeKind::Ownership { inner, .. }
                | TypeKind::GenRef { inner }
                | TypeKind::Meta { inner }
                | TypeKind::PureCallable(inner)
                | TypeKind::CallableInput { domain: inner, .. }
                | TypeKind::Array { element: inner, .. }
                | TypeKind::Tensor { element: inner, .. }
                | TypeKind::Refined { base: inner, .. }
                | TypeKind::Slice(inner) => pending.push(data(inner)),
                TypeKind::Tuple(fields) => pending.extend(fields.iter().rev().map(data)),
                TypeKind::Record { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| data(&field.ty)));
                }
                TypeKind::Generic { base, args } => {
                    for arg in args.iter().rev() {
                        match arg {
                            GenericArg::Type(child) => pending.push(data(child)),
                            GenericArg::Binding(binding) => pending.push(data(&binding.ty)),
                            GenericArg::Const(_) | GenericArg::Lifetime(_) => {}
                        }
                    }
                    pending.push(data(base));
                }
                // VBC also accepts ASTs directly. Follow each resolved alias
                // once per position, in its defining module, even under pointers.
                TypeKind::Path(path) => {
                    if let Some(backend) = codegen
                        && let Some(id) = backend.nominal_type_id_in_scope(&path.to_string(), scope)
                        && let Some((owner, target)) = backend.ffi_type_targets.get(&id)
                        && aliases.insert((id, slot))
                    {
                        pending.push((target, owner.as_str(), slot));
                    }
                }
                _ => {}
            }
        }
        None
    }
}

impl VbcCodegen {
    pub(super) fn validate_ffi_slot(
        &self,
        ty: &Type,
        scope: &str,
        direction: FfiDirection,
    ) -> CodegenResult<()> {
        let (expanded, owner) = self.expand_ffi_type(ty, scope)?;
        if direction
            .find_never_data(&expanded, owner.as_str(), Some(self))
            .is_some()
        {
            return Err(CodegenError::unsupported_expr(
                "the never type (!) is only valid as a direct FFI function or callback result",
            ));
        }
        if matches!(expanded.kind, TypeKind::Array { .. }) {
            return Err(CodegenError::unsupported_expr(
                "native FFI signatures cannot pass or return fixed arrays by value; pass a pointer or reference instead",
            ));
        }
        Ok(())
    }
}
