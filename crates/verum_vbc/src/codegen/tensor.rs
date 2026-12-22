//! Language tensors use the same registry operations and ownership plans as
//! opaque tensor storage. Shape extents, dtype and the data are independent
//! operands, including an empty shape for a rank-zero scalar.

use super::*;
use crate::dtype::DType;
use crate::instruction::TensorBinaryOp;
use crate::types::{TypeId, TypeRef};
use verum_ast::{ArrayExpr, Span};

const CARRIER: TypeRef = TypeRef::Concrete(TypeId::TENSOR);

impl VbcCodegen {
    pub(super) fn tensor_carrier(ty: Option<&TypeRef>) -> bool {
        ty == Some(&CARRIER)
    }

    /// Reject a declared wrapper before either backend interprets its address
    /// as kernel storage. Raw intrinsic results can lack a source declaration,
    /// and the low-level tensor ABI carries handles through Int. Neither case
    /// proves ownership, which must still be checked by the consuming tier.
    pub(super) fn check_tensor_scalar_storage(
        &self,
        info: &IntrinsicInfo,
        arg: &Expr,
        value: Reg,
        start: usize,
    ) -> CodegenResult<()> {
        let Some(declared) = self.copy_source_type(arg, value, start, self.ctx.instructions.len()) else {
            return Ok(());
        };
        let carrier = self.expand_declared_alias(declared.clone());
        if Self::tensor_carrier(carrier.as_ref())
            || matches!(carrier, Some(TypeRef::Concrete(TypeId::INT)))
            || matches!(carrier, Some(TypeRef::Concrete(id))
                if crate::resource_discipline::declares_tensor_storage_with(self, &self.config.module_name, id))
        {
            return Ok(());
        }
        let found = self.type_ref_to_field_name(&declared).unwrap_or_else(|| format!("{declared:?}"));
        Err(CodegenError::with_span(
            CodegenErrorKind::InvalidSourceSignature(format!(
                "{} requires tensor storage as its first operand, found {found}. Use get or set on a DynTensor",
                info.intrinsic.name,
            ).into()),
            arg.span,
        ))
    }

    fn tensor_operation(
        &mut self,
        name: &'static str,
        args: [Reg; 3],
        dest: Reg,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let info = lookup_intrinsic(name).or_internal("missing tensor intrinsic")?;
        if usize::from(info.intrinsic.param_count) != args.len() || info.intrinsic.return_count != 1 {
            return Err(CodegenError::internal(format!(
                "invalid tensor intrinsic signature for {name}"
            )));
        }
        self.emit_intrinsic_instructions(&info, &args, dest, 1, Some(&CARRIER))?;
        self.ctx.declared_result_types.insert(span, Some(CARRIER));
        Ok(Some(dest))
    }

    pub(super) fn compile_tensor_binary(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let a = self
            .compile_expr(left)?
            .or_internal("tensor left operand has no value")?;
        let b = self
            .compile_expr(right)?
            .or_internal("tensor right operand has no value")?;
        let dst = self.ctx.alloc_temp();
        self.emit_tensor_binary(op, (left, a), (right, b), dst, span)
    }

    pub(super) fn emit_tensor_binary(
        &mut self,
        op: BinOp,
        (left, a): (&Expr, Reg),
        (right, b): (&Expr, Reg),
        dst: Reg,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let code = match op {
            BinOp::Add => TensorBinaryOp::Add,
            BinOp::Sub => TensorBinaryOp::Sub,
            BinOp::Mul => TensorBinaryOp::Mul,
            BinOp::Div => TensorBinaryOp::Div,
            _ => {
                return Err(CodegenError::with_span(
                    CodegenErrorKind::TypeInference("unsupported tensor operator".into()),
                    span,
                ));
            }
        };
        let operation = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadI {
            dst: operation,
            value: code as i64,
        });
        let output = self.tensor_operation("TENSOR_BINOP", [a, b, operation], dst, span)?;
        self.ctx.free_temp(operation);
        self.retire_observed_operand(right, b, Some(&CARRIER));
        self.retire_observed_operand(left, a, Some(&CARRIER));
        Ok(output)
    }

    fn retire_tensor_sequence(&mut self, reg: Reg, element: TypeId) {
        let ty = TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TypeRef::Concrete(element)],
        };
        self.emit_local_drop(reg, Some(&ty));
        self.ctx.free_temp(reg);
    }

    pub(super) fn compile_tensor_literal(
        &mut self,
        shape: &[u64],
        elem_type: &verum_ast::Type,
        data: &Expr,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let invalid = |span, message: &'static str| {
            CodegenError::with_span(CodegenErrorKind::TypeInference(message.into()), span)
        };
        let storage = match self
            .explicit_type_witness(elem_type, None)
            .and_then(|ty| self.expand_declared_alias(ty))
        {
            Some(TypeRef::Concrete(TypeId::F32)) => DType::F32,
            Some(TypeRef::Concrete(TypeId::F64)) => DType::F64,
            _ => {
                return Err(invalid(
                    elem_type.span,
                    "tensor literal storage requires Float32 or Float64",
                ));
            }
        };
        let count = shape
            .iter()
            .try_fold(1usize, |size, &extent| size.checked_mul(usize::try_from(extent).ok()?))
            .filter(|n| *n > 0 && *n <= verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<u64>())
            .filter(|_| shape.len() <= crate::interpreter::tensor::MAX_DIMS)
            .ok_or_else(|| invalid(span, "unsupported tensor shape"))?;

        let axes = self.emit_empty_list(None, None, shape.len() as u16);
        for &extent in shape {
            let dim = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadI {
                dst: dim,
                value: i64::try_from(extent).map_err(|_| invalid(span, "tensor extent exceeds the runtime limit"))?,
            });
            self.ctx.emit(Instruction::ListPush { list: axes, val: dim });
            self.ctx.free_temp(dim);
        }

        let dtype = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadI {
            dst: dtype,
            value: storage as i64,
        });
        let dst = self.ctx.alloc_temp();
        let output = match &data.kind {
            ExprKind::Array(ArrayExpr::List(items)) if !items.is_empty() => {
                // The shape checker validates each axis. Visit leaves in source
                // order once. The u16 capacity hint never limits the data.
                let values = self.emit_empty_list(None, None, u16::try_from(count).unwrap_or(0));
                let mut pending = List::from_single(data);
                let mut written = 0usize;
                while let Some(value) = pending.pop() {
                    match &value.kind {
                        ExprKind::Array(ArrayExpr::List(children)) => pending.extend(children.iter().rev()),
                        ExprKind::Array(_) => return Err(invalid(value.span, "unsupported tensor array initializer")),
                        _ => {
                            self.push_array_element(values, value, None)?;
                            written += 1;
                        }
                    }
                }
                if written != count {
                    return Err(invalid(
                        data.span,
                        "tensor initializer length differs from the storage size",
                    ));
                }
                let result = self.tensor_operation("TENSOR_FROM_SLICE", [values, axes, dtype], dst, span)?;
                self.retire_tensor_sequence(values, TypeId::FLOAT);
                result
            }
            _ => {
                let scalar = match &data.kind {
                    ExprKind::Array(ArrayExpr::List(_)) => self.compile_literal(&Literal::float(0.0, data.span))?,
                    ExprKind::Array(_) => return Err(invalid(data.span, "unsupported tensor array initializer")),
                    _ => self.compile_expr(data)?,
                }
                .or_internal("tensor fill value has no result")?;
                let result = self.tensor_operation("TENSOR_FILL", [axes, scalar, dtype], dst, span)?;
                self.ctx.free_temp(scalar);
                result
            }
        };
        self.ctx.free_temp(dtype);
        self.retire_tensor_sequence(axes, TypeId::INT);
        Ok(output)
    }
}
