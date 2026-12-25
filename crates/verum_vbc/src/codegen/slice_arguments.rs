//! Selected slice formals and generic witnesses share one declaration contract.
//! Materialization reuses explicit range-borrow lowering and its storage facts.
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::{
    instruction::{Instruction, Reg},
    types::{CbgrTier, Mutability, TypeRef},
};
use verum_ast::{Expr, ExprKind, UnOp};
use verum_common::{Heap, well_known_types::WellKnownType};

impl VbcCodegen {
    /// A generic raw-parts function receives the pointee in its ordinary
    /// call witness. Select one of the scalar layouts supported by the
    /// raw-slice instruction before publishing the view.
    pub(super) fn emit_declared_raw_slice(
        &mut self,
        dest: Reg,
        ptr: Reg,
        len: Reg,
        pointee: TypeRef,
        mutable: bool,
    ) -> CodegenResult<()> {
        use crate::{
            encoding::RawSliceOperands,
            instruction::{CompareOp, LayoutProperty},
        };
        let raw = if mutable { dest } else { self.ctx.alloc_temp() };
        let view =
            |width| RawSliceOperands::new(raw, ptr, len, width).map(RawSliceOperands::instruction);
        if let Some(stride) =
            crate::type_layout::foldable_with(&pointee, LayoutProperty::Stride, |id| {
                self.type_by_id(id)
            })
        {
            let instruction = u8::try_from(stride).ok().and_then(view).ok_or_else(|| {
                CodegenError::new(CodegenErrorKind::TypeInference(format!(
                    "raw slice has unsupported element stride {stride}"
                )))
            })?;
            self.ctx.emit(instruction);
        } else {
            let stride = self.ctx.alloc_temp();
            let width = self.ctx.alloc_temp();
            let matched = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::TypeLayout {
                dst: stride,
                type_ref: pointee,
                property: LayoutProperty::Stride,
            });
            let ready = self.ctx.new_label("raw_slice_ready");
            for bytes in [1_u8, 2, 4, 8] {
                let next = self.ctx.new_label("raw_slice_next_width");
                self.ctx.emit(Instruction::LoadI {
                    dst: width,
                    value: i64::from(bytes),
                });
                self.ctx.emit(Instruction::CmpI {
                    op: CompareOp::Eq,
                    dst: matched,
                    a: stride,
                    b: width,
                });
                self.ctx
                    .emit_forward_jump(&next, |offset| Instruction::JmpNot {
                        cond: matched,
                        offset,
                    });
                self.ctx
                    .emit(view(bytes).expect("supported raw slice width"));
                self.ctx
                    .emit_forward_jump(&ready, |offset| Instruction::Jmp { offset });
                self.ctx.define_label(&next);
            }
            let message_id = self.intern_string("unsupported raw slice element stride");
            self.ctx.emit(Instruction::Panic { message_id });
            self.ctx.define_label(&ready);
            for reg in [matched, width, stride] {
                self.ctx.free_temp(reg);
            }
        }
        if !mutable {
            let zero = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadI {
                dst: zero,
                value: 0,
            });
            let shared = self.emit_slice_projection(raw, zero, len, 0, false);
            self.ctx.emit(Instruction::Mov {
                dst: dest,
                src: shared,
            });
            for reg in [shared, zero, raw] {
                self.ctx.free_temp(reg);
            }
        }
        Ok(())
    }

    pub(super) fn emit_slice_projection(
        &mut self, source: Reg, start: Reg, length: Reg, stride: u16, mutable: bool,
    ) -> Reg {
        let result = self.ctx.alloc_temp();
        let mut operands = Vec::with_capacity(12);
        for reg in [result, source, start, length] {
            Self::write_reg(&mut operands, reg.0);
        }
        crate::encoding::SliceProjectionLayout {
            stride,
            access: crate::encoding::ProjectionAccess::for_borrow(mutable),
        }.encode(&mut operands);
        self.ctx.emit(Instruction::CbgrExtended {
            sub_op: crate::instruction::CbgrSubOpcode::RefSlice.to_byte(),
            operands,
        });
        result
    }

    pub(super) fn slice_parameter_element(&self, ty: &TypeRef) -> Option<TypeRef> {
        let TypeRef::Reference {
            inner,
            tier: CbgrTier::Tier0,
            ..
        } = self.expand_declared_alias(ty.clone())?
        else {
            return None;
        };
        let TypeRef::Slice(element) = self.expand_declared_alias(*inner)? else {
            return None;
        };
        Some(*element)
    }

    /// The source supplies the element witness. The formal selects the borrow
    /// operation, never an element type, storage permission or write capability.
    pub(super) fn declared_slice_argument_type(
        &self,
        formal: &TypeRef,
        actual: &TypeRef,
    ) -> Option<TypeRef> {
        let TypeRef::Reference {
            inner,
            mutability: wanted,
            tier: CbgrTier::Tier0,
        } = self.expand_declared_alias(formal.clone())?
        else {
            return None;
        };
        if !matches!(self.expand_declared_alias(*inner)?, TypeRef::Slice(_)) {
            return None;
        }
        let TypeRef::Reference {
            inner,
            mutability,
            tier: CbgrTier::Tier0,
        } = self.expand_declared_alias(actual.clone())?
        else {
            return None;
        };
        if wanted == Mutability::Mutable && mutability != Mutability::Mutable {
            return None;
        }
        let element = match self.expand_declared_alias(*inner)? {
            TypeRef::Slice(element) => *element,
            TypeRef::Instantiated { base, args }
                if self.declared_runtime_carrier(base) == Some(WellKnownType::List) =>
            {
                let [element] = args.as_slice() else {
                    return None;
                };
                element.clone()
            }
            array => array.fixed_array_parts()?.0.clone(),
        };
        if !self.declared_type_in_scope(&element) {
            return None;
        }
        Some(TypeRef::Reference {
            inner: Heap::new(TypeRef::Slice(Heap::new(element))),
            mutability,
            tier: CbgrTier::Tier0,
        })
    }

    pub(super) fn source_collection_id(&self, collection: WellKnownType) -> Option<crate::types::TypeId> {
        collection.canonical_archive_modules().iter().find_map(|module| {
            self.nominal_type_id(&format!("{module}.{}", collection.as_str()))
        })
    }

    /// Only an open nominal receiver and its actual empty allocation introduce
    /// a fresh element variable. An explicit type argument remains rigid.
    pub(super) fn unbound_list_allocation(
        &self,
        initializer: &Expr,
        output: Reg,
        start: usize,
    ) -> Option<crate::types::TypeId> {
        let crate::Instruction::NewList { dst, .. } = self.ctx.instructions.get(start..)?.last()? else {
            return None;
        };
        if *dst != output { return None; }
        let owner = match &Self::normalized_place(initializer).kind {
            ExprKind::Array(verum_ast::ArrayExpr::List(items)) if items.is_empty() => {
                self.source_collection_id(WellKnownType::List)?
            }
            ExprKind::MethodCall { receiver, type_args, .. } if type_args.is_empty() => {
                let ExprKind::Path(path) = &receiver.kind else { return None; };
                let name = path.as_ident()?.as_str();
                if self.is_value_receiver_binding(name) { return None; }
                self.nominal_type_id(name)?
            }
            _ => return None,
        };
        (self.declared_runtime_carrier(owner) == Some(WellKnownType::List)).then_some(owner)
    }

    /// Bind the local element from a selected collection parameter before the
    /// borrow is emitted. Subsequent slice calls can then select the List's own
    /// element declaration. A slice parameter cannot supply this evidence.
    pub(super) fn constrain_list_borrow(
        &mut self,
        argument: &Expr,
        expected: Option<&TypeRef>,
    ) -> CodegenResult<()> {
        let ExprKind::Unary {
            op: op @ (UnOp::Ref | UnOp::RefMut),
            expr,
        } = &Self::normalized_place(argument).kind
        else {
            return Ok(());
        };
        let Some(name) = Self::named_place_binding(expr) else {
            return Ok(());
        };
        let Some(TypeRef::Reference {
            inner,
            mutability,
            tier: CbgrTier::Tier0,
        }) = expected
            .cloned()
            .and_then(|ty| self.expand_declared_alias(ty))
        else {
            return Ok(());
        };
        let Some(list @ TypeRef::Instantiated { .. }) = self.expand_declared_alias(*inner) else {
            return Ok(());
        };
        let TypeRef::Instantiated { base, args } = &list else {
            unreachable!()
        };
        if args.len() != 1
            || self.declared_runtime_carrier(*base) != Some(WellKnownType::List)
            || !self.declared_type_in_scope(&list)
        {
            return Ok(());
        }
        let Some(binding) = self.ctx.lookup_var(name) else {
            return Ok(());
        };
        let invalid = |message: &str| {
            CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(message.into()),
                argument.span,
            )
        };
        if mutability == Mutability::Mutable && *op != UnOp::RefMut {
            return Err(invalid(
                "a mutable List parameter requires a mutable source borrow",
            ));
        }
        let reg = binding.reg;
        if let Some(owner) = binding.pending_list_element {
            if *op == UnOp::RefMut && !binding.is_mutable {
                return Err(invalid("a mutable List borrow requires a mutable local"));
            }
            if owner != *base {
                return Err(invalid(
                    "List borrow differs from its selected parameter declaration",
                ));
            }
            if !self.ctx.array_result_facts.is_fresh_list(reg) {
                // The source may have gained elements or escaped. This borrow
                // cannot independently establish their declaration.
                return Ok(());
            }
            self.ctx.lookup_var_mut(name).unwrap().pending_list_element = None;
            self.publish_resolved_binding_type(name, &list);
        } else if let Some(actual) = self.declared_named_binding_type(name, reg)
            && let Some(TypeRef::Instantiated {
                base: actual_owner, ..
            }) = self.expand_declared_alias(actual.clone())
            && self.declared_runtime_carrier(actual_owner) == Some(WellKnownType::List)
            && self.body_declaration_type(&actual).as_ref()
                != self.body_declaration_type(&list).as_ref()
        {
            return Err(invalid(
                "List borrow differs from its selected parameter declaration",
            ));
        }
        Ok(())
    }

    pub(super) fn compile_borrowed_slice_argument(
        &mut self,
        argument: &Expr,
        expected: Option<&TypeRef>,
    ) -> CodegenResult<Option<Reg>> {
        let Some(expected) = expected else {
            return Ok(None);
        };
        let Some(element) = self.slice_parameter_element(expected) else {
            return Ok(None);
        };
        let invalid = |message: &str| {
            CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(message.into()),
                argument.span,
            )
        };
        let TypeRef::Reference { mutability: wanted, .. } =
            self.expand_declared_alias(expected.clone()).unwrap()
        else { unreachable!() };
        if let ExprKind::Unary { op: op @ (UnOp::Ref | UnOp::RefMut), expr } =
            &Self::normalized_place(argument).kind
            && let ExprKind::Array(array) = &Self::normalized_place(expr).kind
        {
            if wanted == Mutability::Mutable && *op != UnOp::RefMut {
                return Err(invalid("a mutable slice parameter requires a mutable source borrow"));
            }
            // A fresh literal has no prior element declaration. Construct its
            // storage using the same fixed-length element contract as an array
            // initializer so post-operand declaration receipts retain the extent.
            let storage = match array {
                verum_ast::ArrayExpr::List(items) => TypeRef::Array {
                    element: Box::new(element.clone()),
                    length: items.len() as u64,
                },
                verum_ast::ArrayExpr::Repeat { count, .. } => match self
                    .const_eval_i64(count)
                    .ok()
                    .flatten()
                    .and_then(|n| u64::try_from(n).ok())
                {
                    Some(length) => TypeRef::Array {
                        element: Box::new(element.clone()),
                        length,
                    },
                    None => TypeRef::Instantiated {
                        base: crate::types::TypeId::ARRAY,
                        args: vec![element.clone()],
                    },
                },
            };
            if let verum_ast::ArrayExpr::Repeat { value, .. } = array
                && self.source_expression_declaration(value, Some(&element), 0).as_ref() != Some(&element)
            {
                return Err(invalid("array element differs from its selected slice declaration"));
            }
            let source = self.compile_call_operand(expr, Some(&storage))?
                .ok_or_else(|| invalid("array literal requires a value"))?;
            let start = self.ctx.alloc_temp();
            let length = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadSmallI { dst: start, value: 0 });
            self.ctx.emit(Instruction::Len { dst: length, arr: source, type_hint: 0 });
            let view = self.emit_slice_projection(source, start, length, 0, wanted == Mutability::Mutable);
            for register in [source, start, length] {
                self.ctx.free_temp(register);
            }
            self.ctx
                .declared_result_types
                .insert(argument.span, Some(expected.clone()));
            return Ok(Some(view));
        }
        if let ExprKind::Unary {
            op: UnOp::Ref | UnOp::RefMut,
            expr,
        } = &Self::normalized_place(argument).kind
            && let Some(name) = Self::named_place_binding(expr)
            && self
                .ctx
                .lookup_var(name)
                .is_some_and(|binding| binding.pending_list_element.is_some())
        {
            return Err(invalid(
                "slice argument requires its source element declaration",
            ));
        }
        let actual = self
            .source_expression_declaration(argument, None, 0)
            .and_then(|ty| self.expand_declared_alias(ty))
            .ok_or_else(|| invalid("slice argument requires its source element declaration"))?;
        let TypeRef::Reference {
            inner,
            mutability: supplied,
            ..
        } = &actual
        else {
            return Err(invalid("slice argument requires an explicit source borrow"));
        };
        if wanted == Mutability::Mutable && *supplied != Mutability::Mutable {
            return Err(invalid(
                "a mutable slice parameter requires a mutable source borrow",
            ));
        }
        let adapted = self
            .declared_slice_argument_type(expected, &actual)
            .ok_or_else(|| invalid("slice argument has no supported collection borrow"))?;
        let source_element = self.slice_parameter_element(&adapted).unwrap();
        let element = self.expand_declared_alias(element);
        if element.is_none() || self.expand_declared_alias(source_element) != element {
            return Err(invalid(
                "slice argument element differs from its selected parameter declaration",
            ));
        }
        let source_type = self
            .expand_declared_alias((**inner).clone())
            .ok_or_else(|| invalid("slice argument requires its source declaration"))?;
        if matches!(source_type, TypeRef::Slice(_)) {
            return Ok(None);
        }
        if let Some((_, crate::types::ArrayExtent::Parameter(count))) = source_type.fixed_array_parts() {
            // The count belongs to the array declaration. Reading it through
            // LoadT preserves the same slot under forwarding and specialization.
            let source = self.compile_expr(argument)?.ok_or_else(|| invalid("array borrow requires a source place"))?;
            let start = self.ctx.alloc_temp();
            let length = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::LoadSmallI { dst: start, value: 0 });
            self.ctx.emit(Instruction::LoadT { dst: length, type_ref: TypeRef::Generic(count) });
            // Abstract element types supply no physical stride. The projection
            // uses the managed descriptor or the selected native storage.
            let view = self.emit_slice_projection(source, start, length, 0, wanted == Mutability::Mutable);
            self.ctx.free_temp(source);
            self.ctx.free_temp(start);
            self.ctx.free_temp(length);
            return Ok(Some(view));
        }

        // A direct borrow uses the original place. A saved List reference must
        // load its borrowed descriptor; a saved array borrow can already be a
        // slice descriptor and the range producer preserves that representation.
        let (source, end) = match &Self::normalized_place(argument).kind {
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut,
                expr,
            } => ((**expr).clone(), None),
            _ => match source_type {
                TypeRef::Array { length, .. } => (
                    argument.clone(),
                    Some(Heap::new(Expr::new(
                        ExprKind::Literal(verum_ast::Literal::int(
                            i128::from(length),
                            argument.span,
                        )),
                        argument.span,
                    ))),
                ),
                _ => (
                    Expr::new(
                        ExprKind::Unary {
                            op: UnOp::Deref,
                            expr: Heap::new(argument.clone()),
                        },
                        argument.span,
                    ),
                    None,
                ),
            },
        };
        let range = Expr::new(
            ExprKind::Range {
                start: None,
                end,
                inclusive: false,
            },
            source.span,
        );
        let indexed = Expr::new(
            ExprKind::Index {
                expr: Heap::new(source),
                index: Heap::new(range),
            },
            argument.span,
        );
        let borrowed = Expr::new(
            ExprKind::Unary {
                op: if wanted == Mutability::Mutable {
                    UnOp::RefMut
                } else {
                    UnOp::Ref
                },
                expr: Heap::new(indexed),
            },
            argument.span,
        );
        self.compile_expr(&borrowed)
    }
}
