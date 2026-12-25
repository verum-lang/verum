//! Native products share one layout; the retained carrier distinguishes
//! a record's slots from a fixed array's element storage.
use super::*;
use verum_common::List;

impl VbcCodegen {
    /// The requested minimum applies to the complete record, including its stride in an array.
    pub(super) fn record_alignment(
        attributes: &[verum_ast::attr::Attribute],
    ) -> CodegenResult<Option<u32>> {
        use verum_ast::{BinOp, Expr, ExprKind, LiteralKind};

        fn is_align(expr: &Expr) -> bool {
            matches!(&expr.kind, ExprKind::Path(path) if path.as_ident().is_some_and(|id| id.as_str() == "align"))
        }
        fn value(args: &[Expr]) -> CodegenResult<u32> {
            if let [expr] = args
                && let ExprKind::Literal(literal) = &expr.kind
                && let LiteralKind::Int(integer) = &literal.kind
                && let Ok(value) = u32::try_from(integer.value)
                && value.is_power_of_two()
            {
                return Ok(value);
            }
            Err(CodegenError::unsupported_expr("record alignment must be a positive power-of-two integer"))
        }

        let mut requested: Option<u32> = None;
        for attr in attributes {
            let args = attr.args.as_ref().map_or(&[][..], |args| args.as_slice());
            match attr.name.as_str() {
                "align" => {
                    let alignment = value(args)?;
                    requested = Some(alignment.max(requested.unwrap_or(1)));
                }
                "repr" => {
                    for arg in args {
                        let alignment = match &arg.kind {
                            ExprKind::Call { func, args, .. } if is_align(func) => value(args)?,
                            ExprKind::Binary { op: BinOp::Assign, left, right } if is_align(left) =>
                                value(std::slice::from_ref(right.as_ref()))?,
                            _ => continue,
                        };
                        requested = Some(alignment.max(requested.unwrap_or(1)));
                    }
                }
                _ => {}
            }
        }
        Ok(requested)
    }

    /// Extracts an explicit integer C-enum representation (`@repr(UInt8)`,
    /// `@repr(Int32, bits = 4)`, etc.) from a unit-only sum type's attributes.
    pub(super) fn enum_repr_ctype(
        attributes: &[verum_ast::attr::Attribute],
    ) -> Option<CType> {
        use verum_ast::ExprKind;
        for attr in attributes {
            if attr.name.as_str() != "repr" {
                continue;
            }
            let Some(args) = attr.args.as_ref() else {
                continue;
            };
            for arg in args.iter() {
                if let ExprKind::Path(path) = &arg.kind
                    && let Some(ident) = path.as_ident()
                {
                    let ctype = match ident.as_str() {
                        "Int8" | "I8" | "i8" => CType::I8,
                        "UInt8" | "U8" | "u8" | "Byte" => CType::U8,
                        "Int16" | "I16" | "i16" => CType::I16,
                        "UInt16" | "U16" | "u16" => CType::U16,
                        "Int32" | "I32" | "i32" => CType::I32,
                        "UInt32" | "U32" | "u32" => CType::U32,
                        "Int64" | "I64" | "i64" | "Int" => CType::I64,
                        "UInt64" | "U64" | "u64" | "UInt" => CType::U64,
                        "ISize" | "IntSize" | "Isize" | "isize" => CType::Ssize,
                        "USize" | "UIntSize" | "Usize" | "usize" => CType::Size,
                        _ => continue,
                    };
                    return Some(ctype);
                }
            }
        }
        None
    }

    pub(super) fn scalar_name_to_ctype(name: &str) -> Option<CType> {
        Some(match name {
            "Int" | "Int64" | "I64" | "i64" => CType::I64,
            "Int32" | "I32" | "i32" => CType::I32,
            "Int16" | "I16" | "i16" => CType::I16,
            "Int8" | "I8" | "i8" => CType::I8,
            "UInt" | "UInt64" | "U64" | "u64" => CType::U64,
            "UInt32" | "U32" | "u32" => CType::U32,
            "UInt16" | "U16" | "u16" => CType::U16,
            "UInt8" | "U8" | "u8" | "Byte" => CType::U8,
            "ISize" | "IntSize" | "Isize" | "isize" => CType::Ssize,
            "USize" | "UIntSize" | "Usize" | "usize" => CType::Size,
            "Float" | "Float64" | "F64" | "f64" => CType::F64,
            "Float32" | "F32" | "f32" => CType::F32,
            "Bool" | "bool" => CType::Bool,
            "Char" | "char" => CType::U32,
            _ => return None,
        })
    }

    fn builtin_type_id_to_ctype(id: crate::types::TypeId) -> Option<CType> {
        use crate::types::TypeId;
        Some(match id {
            TypeId::INT => CType::I64,
            TypeId::I32 => CType::I32,
            TypeId::I16 => CType::I16,
            TypeId::I8 => CType::I8,
            TypeId::U64 => CType::U64,
            TypeId::U32 => CType::U32,
            TypeId::U16 => CType::U16,
            TypeId::U8 => CType::U8,
            TypeId::FLOAT => CType::F64,
            TypeId::F32 => CType::F32,
            TypeId::BOOL => CType::Bool,
            TypeId::CHAR => CType::U32,
            TypeId::PTR => CType::Ptr,
            _ => return None,
        })
    }

    /// Expands a type through declared `type Alias is Target;` aliases and
    /// transparent single-field newtypes (`type Handle is (Int);`) in bounded
    /// depth (at most 8 hops) with explicit cycle rejection.
    pub(super) fn expand_ffi_type(
        &self,
        ty: &verum_ast::ty::Type,
        initial_scope: &str,
    ) -> CodegenResult<(verum_ast::ty::Type, Text)> {
        use verum_ast::ty::TypeKind;
        const MAX_ALIAS_DEPTH: usize = 8;

        let mut current = ty.clone();
        let mut scope = Text::from(initial_scope);
        let mut seen: List<crate::types::TypeId> = List::new();
        loop {
            let TypeKind::Path(path) = &current.kind else {
                return Ok((current, scope));
            };
            let name = path.to_string();
            if Self::scalar_name_to_ctype(&name).is_some()
                || matches!(name.as_str(), "()" | "Unit")
            {
                return Ok((current, scope));
            }
            let Some(tid) = self.nominal_type_id_in_scope(&name, scope.as_str()) else {
                return Ok((current, scope));
            };
            let Some((target_scope, target_ty)) = self.ffi_type_targets.get(&tid) else {
                return Ok((current, scope));
            };
            if seen.contains(&tid) {
                return Err(CodegenError::unsupported_expr(format!(
                    "cyclic native type alias `{name}`"
                )));
            }
            if seen.len() >= MAX_ALIAS_DEPTH {
                return Err(CodegenError::unsupported_expr(format!(
                    "native type alias chain for `{name}` exceeds {MAX_ALIAS_DEPTH} levels"
                )));
            }
            seen.push(tid);
            current = target_ty.clone();
            scope = target_scope.clone();
        }
    }

    /// Resolves a type's target `TypeId` when it names an imported archive
    /// alias or transparent single-field newtype.
    fn resolve_archived_ffi_type_id(
        &self,
        mut tid: crate::types::TypeId,
    ) -> CodegenResult<(Option<CType>, Option<crate::types::TypeId>)> {
        const MAX_ALIAS_DEPTH: usize = 8;
        let mut seen: List<crate::types::TypeId> = List::new();
        loop {
            if let Some(ctype) = Self::builtin_type_id_to_ctype(tid) {
                return Ok((Some(ctype), Some(tid)));
            }
            if self.ffi_record_layouts.contains_key(&tid) {
                return Ok((Some(CType::StructValue), Some(tid)));
            }
            if let Some(&enum_ctype) = self.ffi_enum_ctypes.get(&tid) {
                return Ok((Some(enum_ctype), Some(tid)));
            }
            let Some(desc) = self.types.iter().find(|d| d.id == tid) else {
                return Ok((None, Some(tid)));
            };
            let next_tid = match desc.kind {
                crate::types::TypeKind::Alias => match desc.alias_target {
                    Some(crate::types::TypeRef::Concrete(target)) => Some(target),
                    _ => None,
                },
                crate::types::TypeKind::Newtype => match desc.fields.first().map(|f| &f.type_ref) {
                    Some(crate::types::TypeRef::Concrete(target)) => Some(*target),
                    _ => None,
                },
                _ => None,
            };
            let Some(next) = next_tid else {
                return Ok((None, Some(tid)));
            };
            if seen.contains(&tid) {
                return Err(CodegenError::unsupported_expr(
                    "cyclic native type alias in archived descriptor",
                ));
            }
            if seen.len() >= MAX_ALIAS_DEPTH {
                return Err(CodegenError::unsupported_expr(
                    "native type alias chain exceeds 8 levels",
                ));
            }
            seen.push(tid);
            tid = next;
        }
    }

    /// Strict C ABI type classifier for fields inside native records.
    /// Rejects unsupported types (`Tuple`, `Slice`, `Text`, `Generic`, unit,
    /// unresolved paths, non-C sums) rather than silently fabricating `CType::Ptr`.
    pub(super) fn ffi_field_ctype(
        &self,
        expanded_ty: &verum_ast::ty::Type,
        scope: &str,
    ) -> CodegenResult<(CType, Option<u16>)> {
        use verum_ast::ty::TypeKind;
        match &expanded_ty.kind {
            TypeKind::Int => Ok((CType::I64, None)),
            TypeKind::Float => Ok((CType::F64, None)),
            TypeKind::Bool => Ok((CType::Bool, None)),
            TypeKind::Char => Ok((CType::U32, None)),
            TypeKind::Function { .. } | TypeKind::Rank2Function { .. } => {
                Ok((CType::FnPtr, None))
            }
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
            | TypeKind::Pointer { inner, .. }
            | TypeKind::VolatilePointer { inner, .. } => {
                let (expanded_inner, inner_scope) = self.expand_ffi_type(inner, scope)?;
                if let TypeKind::Path(path) = &expanded_inner.kind {
                    let name = path.to_string();
                    if let Some(tid) = self.nominal_type_id_in_scope(&name, inner_scope.as_str()) {
                        if self.ffi_record_layouts.contains_key(&tid) {
                            return Ok((CType::StructPtr, None));
                        }
                        if let (_, Some(resolved)) = self.resolve_archived_ffi_type_id(tid)?
                            && self.ffi_record_layouts.contains_key(&resolved)
                        {
                            return Ok((CType::StructPtr, None));
                        }
                    }
                }
                Ok((CType::Ptr, None))
            }
            TypeKind::Path(path) => {
                let name = path.to_string();
                if let Some(scalar) = Self::scalar_name_to_ctype(&name) {
                    return Ok((scalar, None));
                }
                if let Some(tid) = self.nominal_type_id_in_scope(&name, scope) {
                    if let Some(layout) = self.ffi_record_layouts.get(&tid) {
                        return Ok((CType::StructValue, Some(layout.index)));
                    }
                    if let Some(&enum_ctype) = self.ffi_enum_ctypes.get(&tid) {
                        return Ok((enum_ctype, None));
                    }
                    let (resolved_ctype, resolved_tid) = self.resolve_archived_ffi_type_id(tid)?;
                    if let Some(ctype) = resolved_ctype {
                        let nested = if ctype == CType::StructValue {
                            resolved_tid
                                .and_then(|id| self.ffi_record_layouts.get(&id))
                                .map(|layout| layout.index)
                        } else {
                            None
                        };
                        return Ok((ctype, nested));
                    }
                }
                Err(CodegenError::unsupported_expr(format!(
                    "native record field type `{name}` has no supported C ABI layout"
                )))
            }
            _ => Err(CodegenError::unsupported_expr(
                "native record field type has no supported C ABI layout",
            )),
        }
    }

    /// Resolves whether an FFI signature type references a local/unit native
    /// record (directly or through one reference/pointer layer and aliases).
    pub(super) fn resolve_ffi_referenced_record_id(
        &self,
        ty: &verum_ast::ty::Type,
        scope: &str,
    ) -> CodegenResult<Option<crate::types::TypeId>> {
        use verum_ast::ty::TypeKind;
        let (expanded, expanded_scope) = self.expand_ffi_type(ty, scope)?;
        let (candidate, candidate_scope) = match &expanded.kind {
            TypeKind::Path(_) => (expanded, expanded_scope),
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
            | TypeKind::Pointer { inner, .. }
            | TypeKind::VolatilePointer { inner, .. } => {
                self.expand_ffi_type(inner, expanded_scope.as_str())?
            }
            _ => return Ok(None),
        };
        let TypeKind::Path(path) = &candidate.kind else {
            return Ok(None);
        };
        let name = path.to_string();
        let Some(tid) = self.nominal_type_id_in_scope(&name, candidate_scope.as_str()) else {
            return Ok(None);
        };
        if self.ffi_record_decls.contains_key(&tid) {
            Ok(Some(tid))
        } else {
            Ok(None)
        }
    }

    pub(super) fn ffi_field_layout(
        &mut self,
        ty: &verum_ast::ty::Type,
        siblings: &Map<Text, &verum_ast::decl::TypeDecl>,
        active: &mut List<Text>,
        array_depth: usize,
    ) -> CodegenResult<(CType, u16, u16, Option<u16>)> {
        if active.len() + array_depth >= 8 {
            return Err(CodegenError::unsupported_expr(
                "native aggregate nesting exceeds 8 levels",
            ));
        }
        let current_scope = self.lexical_type_scope().to_owned();
        let (expanded, expanded_scope) = self.expand_ffi_type(ty, &current_scope)?;
        let previous_scope = if expanded_scope.as_str() != current_scope {
            Some(std::mem::replace(
                &mut self.ctx.current_source_module,
                Some(expanded_scope.to_string()),
            ))
        } else {
            None
        };
        let result = self.ffi_field_layout_expanded(
            &expanded,
            expanded_scope.as_str(),
            siblings,
            active,
            array_depth,
        );
        if let Some(prev) = previous_scope {
            self.ctx.current_source_module = prev;
        }
        result
    }

    fn ffi_field_layout_expanded(
        &mut self,
        expanded: &verum_ast::ty::Type,
        expanded_scope: &str,
        siblings: &Map<Text, &verum_ast::decl::TypeDecl>,
        active: &mut List<Text>,
        array_depth: usize,
    ) -> CodegenResult<(CType, u16, u16, Option<u16>)> {
        use verum_ast::ty::TypeKind;
        if let TypeKind::Array { element, size } = &expanded.kind {
            let count = size
                .as_deref()
                .map(|size| self.const_eval_i64(size))
                .transpose()?
                .flatten()
                .filter(|count| *count > 0)
                .ok_or_else(|| {
                    CodegenError::unsupported_expr(
                        "native fixed-array fields require a positive resolved extent",
                    )
                })?;
            let (element_type, width, align, nested) =
                self.ffi_field_layout(element, siblings, active, array_depth + 1)?;
            // Array offsets use allocation stride, not the number of
            // payload bytes stored for a scalar. Keep field.size unpadded.
            let mask = u32::from(align) - 1;
            let stride = (u32::from(width) + mask) & !mask;
            let bytes = count
                .checked_mul(i64::from(stride))
                .and_then(|size| u16::try_from(size).ok())
                .filter(|size| *size != 0)
                .ok_or_else(|| {
                    CodegenError::unsupported_expr(
                        "native fixed-array field exceeds the layout size limit",
                    )
                })?;
            let name = format!("<array:{element_type:?}:{width}:{nested:?};{count}>");
            let index = if let Some(index) = self.ffi_array_layouts.get_borrowed(name.as_str()) {
                *index
            } else {
                let index = u16::try_from(self.ffi_layouts.len()).map_err(|_| {
                    CodegenError::unsupported_expr("too many native aggregate layouts")
                })?;
                let name_id = crate::types::StringId(self.intern_string(&name));
                let mut layout = FfiStructLayout::new(name_id, u32::from(bytes), align);
                layout.verum_type = Some(crate::types::TypeId::ARRAY);
                for element in 0..count as u32 {
                    layout.fields.push(FfiStructField {
                        name: crate::types::StringId(self.intern_string(&element.to_string())),
                        c_type: element_type,
                        offset: element * stride,
                        size: width,
                        align,
                        nested_layout: nested,
                    });
                }
                self.ffi_layouts.push(layout);
                self.ffi_array_layouts.insert(name.into(), index);
                index
            };
            return Ok((CType::StructValue, bytes, align, Some(index)));
        }
        if let TypeKind::Path(path) = &expanded.kind {
            let name = path.to_string();
            let tid = self.nominal_type_id_in_scope(&name, expanded_scope);
            let already_laid_out = tid.is_some_and(|id| self.ffi_record_layouts.contains_key(&id));
            if !already_laid_out {
                let record_key = tid.map(|id| Text::from(format!("type#{}", id.0)));
                let is_active = active.iter().any(|entry| {
                    entry.as_str() == name
                        || record_key.as_ref().is_some_and(|k| entry == k)
                });
                if is_active {
                    return Err(CodegenError::unsupported_expr(
                        "recursive by-value native record",
                    ));
                }
                if let Some(record) = siblings.get_borrowed(name.as_str()) {
                    self.generate_ffi_struct_layout(record, siblings, active)?;
                } else if let Some((decl_scope, record)) =
                    tid.and_then(|id| self.ffi_record_decls.get(&id).cloned())
                {
                    let prev = std::mem::replace(
                        &mut self.ctx.current_source_module,
                        Some(decl_scope.to_string()),
                    );
                    let res = self.generate_ffi_struct_layout(&record, siblings, active);
                    self.ctx.current_source_module = prev;
                    res?;
                }
            }
        }
        let (c_type, nested) = self.ffi_field_ctype(expanded, expanded_scope)?;
        let (size, align) = if c_type == CType::StructValue {
            let layout = nested
                .and_then(|index| self.ffi_layouts.get(index as usize))
                .ok_or_else(|| {
                    CodegenError::unsupported_expr("native record field has no declared layout")
                })?;
            (
                u16::try_from(layout.size).map_err(|_| {
                    CodegenError::unsupported_expr(
                        "native record field exceeds the layout size limit",
                    )
                })?,
                layout.align,
            )
        } else {
            self.native_record_abi()?.foreign_scalar(c_type).ok_or_else(|| {
                CodegenError::unsupported_expr("native record field has no scalar ABI")
            })?
        };
        if size == 0 || !align.is_power_of_two() {
            return Err(CodegenError::unsupported_expr(
                "native record field has no resolved storage layout",
            ));
        }
        Ok((c_type, size, align, nested))
    }

    pub(super) fn validate_ffi_layout_depth(&self, root: u16) -> CodegenResult<()> {
        let mut pending = List::new();
        let mut deepest = Map::new();
        pending.push((root, 0));
        while let Some((index, depth)) = pending.pop() {
            if depth >= 8 {
                return Err(CodegenError::unsupported_expr(
                    "native aggregate nesting exceeds 8 levels",
                ));
            }
            if deepest.get(&index).is_some_and(|seen| *seen >= depth) {
                continue;
            }
            deepest.insert(index, depth);
            for field in &self.ffi_layouts[index as usize].fields {
                if let Some(child) = field.nested_layout {
                    pending.push((child, depth + 1));
                }
            }
        }
        Ok(())
    }
}
