//! One ordinary, owned callable holds the mutable scalar. Its environment owns
//! a typed single-element tuple. Copying the callable retains the environment,
//! so all captures share the same tuple. The register declared as the source
//! scalar never stands in for a heap owner.
use super::{RegisterKind, VbcCodegen};
use crate::{
    instruction::{Instruction as I, Reg, RegRange},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcFunction},
    types::{StringId, TypeId, TypeRef},
};
use verum_ast::{Block, Expr, ExprKind, PatternKind, StmtKind, Visitor};
use verum_common::{Maybe, Set, Text};

#[derive(Clone, Copy, Debug)]
pub(super) struct ScalarCapture {
    pub owner: Reg,
    pub payload: TypeId,
}

impl ScalarCapture {
    pub(super) fn signature(self) -> TypeRef {
        TypeRef::Function {
            is_async: false,
            params: vec![
                TypeRef::Concrete(TypeId::BOOL),
                TypeRef::Concrete(self.payload),
            ],
            return_type: Box::new(TypeRef::Concrete(self.payload)),
            contexts: Default::default(),
        }
    }
}

#[derive(Default)]
pub(super) struct CaptureScan {
    names: Set<Text>,
    borrowed: Set<Text>,
    depth: usize,
    incomplete: bool,
}

impl Visitor for CaptureScan {
    fn visit_expr(&mut self, expr: &Expr) {
        if self.depth >= 24 {
            self.incomplete = true;
            return;
        }
        if let ExprKind::Unary { op, expr } = &expr.kind
            && matches!(
                op,
                verum_ast::UnOp::Ref
                    | verum_ast::UnOp::RefMut
                    | verum_ast::UnOp::RefChecked
                    | verum_ast::UnOp::RefCheckedMut
                    | verum_ast::UnOp::RefUnsafe
                    | verum_ast::UnOp::RefUnsafeMut
                    | verum_ast::UnOp::Own
                    | verum_ast::UnOp::OwnMut
            )
            && let Some(name) = VbcCodegen::named_place_binding(expr)
        {
            self.borrowed.insert(name.into());
        }
        self.depth += 1;
        verum_ast::walk_expr(self, expr);
        self.depth -= 1;
        // Inspect the bounded body before asking for its lexical inputs. A
        // name is only a candidate, never authority to retain the binding.
        if !self.incomplete
            && let ExprKind::Closure { params, body, .. } = &expr.kind
        {
            self.names
                .extend(crate::closure_inputs::closure_input_names(body, params));
        }
    }
    fn visit_item(&mut self, _: &verum_ast::Item) {}
    fn visit_pattern(&mut self, _: &verum_ast::Pattern) {}
}

impl CaptureScan {
    pub(super) fn in_block(block: &Block) -> Self {
        let mut scan = Self::default();
        if block.stmts.iter().any(|s| {
            matches!(&s.kind, StmtKind::Let {
            pattern, value: Some(_), ..
        } if matches!(pattern.kind, PatternKind::Ident { mutable: true, .. }))
        }) {
            scan.visit_block(block);
        }
        scan
    }
}

impl VbcCodegen {
    // Install at the local's declaration so a skipped branch cannot leave a
    // later read without an owner. The owner is an ordinary local subject to
    // the compiler's lexical, early return and exceptional cleanup.
    pub(super) fn install_scalar_capture(&mut self, stmt: &verum_ast::Stmt, scan: &CaptureScan) {
        let StmtKind::Let {
            pattern,
            value: Some(_),
            ..
        } = &stmt.kind
        else {
            return;
        };
        let PatternKind::Ident {
            mutable: true,
            by_ref: false,
            name,
            subpattern: None,
        } = &pattern.kind
        else {
            return;
        };
        let name = name.as_str();
        let key = Text::from(name);
        if scan.incomplete || !scan.names.contains(&key) || scan.borrowed.contains(&key) {
            return;
        }
        let Some(binding) = self.ctx.lookup_var(name) else {
            return;
        };
        if binding.kind != RegisterKind::Local
            || !binding.is_mutable
            || binding.is_cell
            || !binding.is_initialized
            || binding.declared_uninit
            || binding.pattern_alias.is_some()
            || binding.scope_level != self.ctx.registers.scope_level()
            || self.ctx.is_raw_pointer(binding.reg)
        {
            return;
        }
        let Some(TypeRef::Concrete(payload)) =
            self.ctx.registers.value_uses.captured_declaration(binding)
        else {
            return;
        };
        // The accessor replaces one scalar in place. Boxed 128-bit numbers
        // require their own lifetime, as do nominal and borrowed payloads.
        // Keep the exact numeric identity in both the tuple and accessor.
        if payload != TypeId::BOOL
            && (!payload.is_numeric() || matches!(payload, TypeId::I128 | TypeId::U128))
        {
            return;
        }
        let source = binding.reg;
        let slot = self.next_func_id;
        let owner = self.ctx.define_var(&format!("$scalar_owner${slot}"), false);
        let capture = ScalarCapture { owner, payload };
        let signature = capture.signature();
        let discipline = self.value_resource_discipline(&signature);
        self.ctx
            .registers
            .value_uses
            .set_type(owner, signature, discipline);
        let tuple = TypeRef::Tuple(vec![TypeRef::Concrete(payload)]);
        let func_id = self.scalar_accessor(payload);
        let seed = self.ctx.alloc_temp();
        self.ctx.emit(I::Pack {
            dst: seed,
            src_start: source,
            count: 1,
        });
        let region = self.begin_initialized_unwind([seed].into_iter().collect());
        self.ctx.emit(I::NewClosure {
            dst: owner,
            func_id,
            captures: vec![seed],
            capture_types: Some(vec![Some(tuple.clone())]),
            lexical_types: Default::default(),
            owns_captures: true,
        });
        self.ctx.emit(I::DropTyped {
            src: seed,
            type_ref: tuple.clone(),
        });
        self.end_local_unwind(region, [(seed, tuple)].into_iter().collect());
        self.ctx.free_temp(seed);
        let binding = self
            .ctx
            .lookup_var_mut(name)
            .expect("source scalar remains in scope");
        binding.is_cell = true;
        binding.scalar_capture = Some(capture);
    }

    // Invoke with (write, value). The tuple is the sole captured register.
    // User arguments start at r1 and r2. Only a write touches the owned slot.
    fn scalar_accessor(&mut self, payload: TypeId) -> u32 {
        let id = self.next_func_id;
        self.next_func_id = self.next_func_id.saturating_add(1);
        let name = format!(
            "{}$closure${}",
            self.ctx.current_function.as_deref().unwrap_or("anon"),
            self.closure_counter
        );
        self.closure_counter += 1;
        let mut descriptor = FunctionDescriptor::new(StringId(self.intern_string(&name)));
        descriptor.id = FunctionId(id);
        descriptor.has_source_body = true;
        descriptor.owned_value_parameters = true;
        descriptor.register_count = 4;
        descriptor.locals_count = 3;
        descriptor.closure_capture_count = Some(1);
        for (name, ty) in [
            ("__closure_env", TypeId::PTR),
            ("write", TypeId::BOOL),
            ("value", payload),
        ] {
            descriptor.params.push(ParamDescriptor {
                name: StringId(self.intern_string(name)),
                type_ref: TypeRef::Concrete(ty),
                is_mut: false,
                default: None,
                type_name: StringId::EMPTY,
            });
        }
        descriptor.semantic_params = Some(
            vec![
                None,
                Some(TypeRef::Concrete(TypeId::BOOL)),
                Some(TypeRef::Concrete(payload)),
            ]
            .into(),
        );
        descriptor.return_type = TypeRef::Concrete(payload);
        descriptor.semantic_return = Some(descriptor.return_type.clone());
        let code = vec![
            I::JmpNot {
                cond: Reg(1),
                offset: 2,
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(2),
            },
            I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(3) },
        ];
        self.functions.push(VbcFunction::new(descriptor, code));
        id
    }

    pub(super) fn scalar_access(&mut self, cell: ScalarCapture, write: Maybe<Reg>) -> Reg {
        let flag = self.ctx.registers.alloc_fresh();
        let value = self.ctx.registers.alloc_fresh();
        if let Some(src) = write {
            self.ctx.emit(I::LoadTrue { dst: flag });
            self.ctx.emit(I::Mov { dst: value, src });
        } else {
            self.ctx.emit(I::LoadFalse { dst: flag });
            self.ctx.emit(if cell.payload == TypeId::BOOL {
                I::LoadFalse { dst: value }
            } else if cell.payload.is_float() {
                I::LoadF { dst: value, value: 0.0 }
            } else {
                I::LoadI {
                    dst: value,
                    value: 0,
                }
            });
        }
        let dst = self.ctx.alloc_temp();
        self.ctx.emit(I::CallClosureTyped {
            dst,
            closure: cell.owner,
            args: RegRange::new(flag, 2),
            type_ref: cell.signature(),
        });
        self.ctx.free_temp(value);
        self.ctx.free_temp(flag);
        dst
    }
}
