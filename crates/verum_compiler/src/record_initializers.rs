//! Select the values supplied to record and variant constructors before
//! registration. All subsequent users, including ownership and VBC, see the
//! same source order, shorthand bindings and field set as the type checker.
use super::select_in_place;
use verum_ast::cfg::CfgEvaluator;
use verum_ast::decl::{
    FunctionBody, FunctionDecl, FunctionParamKind, ImplItemKind, LayerKind, ProtocolItem,
    ProtocolItemKind, TypeDeclBody, VariantData,
};
use verum_ast::visit_mut::{each_child_expr_and_item_mut, each_child_in_block};
use verum_ast::{Expr, ExprKind, Item, ItemKind, Span};
use verum_common::List;

pub(super) fn select(items: &mut [Item], cfg: &CfgEvaluator) -> Result<(), Span> {
    let mut work = Pending {
        items: items.iter_mut().rev().collect(),
        values: List::new(),
    };
    while let Some(item) = work.items.pop() {
        work.item(item);
        while let Some(expr) = work.values.pop() {
            if let ExprKind::Record { fields, .. } = &mut expr.kind {
                select_in_place(fields, |field| cfg.checked_attributes(&field.attributes))?;
            }
            // Descend only into retained initializers and the optional base.
            each_child_expr_and_item_mut(expr, &mut |child| work.values.push(child), &mut |item| {
                work.items.push(item)
            });
        }
    }
    Ok(())
}

// Every entry is a distinct child of the source tree. No expression is cloned
// or revisited and nested functions use the same queues as module items.
struct Pending<'a> {
    items: List<&'a mut Item>,
    values: List<&'a mut Expr>,
}

impl<'a> Pending<'a> {
    fn body(&mut self, body: &'a mut FunctionBody) {
        match body {
            FunctionBody::Block(block) => {
                each_child_in_block(block, &mut |expr| self.values.push(expr), &mut |item| {
                    self.items.push(item)
                })
            }
            FunctionBody::Expr(expr) => self.values.push(expr),
        }
    }

    fn function(&mut self, function: &'a mut FunctionDecl) {
        for parameter in &mut function.params {
            if let FunctionParamKind::Regular {
                default_value: Some(value),
                ..
            } = &mut parameter.kind
            {
                self.values.push(value);
            }
        }
        self.values.extend(&mut function.requires);
        self.values.extend(&mut function.ensures);
        self.values.extend(&mut function.decreases);
        if let Some(body) = &mut function.body {
            self.body(body);
        }
    }

    fn protocol(&mut self, members: &'a mut [ProtocolItem]) {
        for member in members {
            if let ProtocolItemKind::Function { decl, default_impl } = &mut member.kind {
                self.function(decl);
                if let Some(body) = default_impl {
                    self.body(body);
                }
            }
        }
    }

    fn item(&mut self, item: &'a mut Item) {
        match &mut item.kind {
            ItemKind::Module(module) => {
                if let Some(children) = &mut module.items {
                    self.items.extend(children.iter_mut().rev());
                }
            }
            ItemKind::Function(function) => self.function(function),
            ItemKind::Const(declaration) => self.values.push(&mut declaration.value),
            ItemKind::Static(declaration) => self.values.push(&mut declaration.value),
            ItemKind::Type(declaration) => match &mut declaration.body {
                TypeDeclBody::Record(fields) => self.values.extend(
                    fields
                        .iter_mut()
                        .filter_map(|field| field.default_value.as_mut()),
                ),
                TypeDeclBody::Variant(cases) | TypeDeclBody::Inductive(cases) => {
                    for case in cases {
                        if let Some(VariantData::Record(fields)) = &mut case.data {
                            self.values.extend(
                                fields
                                    .iter_mut()
                                    .filter_map(|field| field.default_value.as_mut()),
                            );
                        }
                    }
                }
                TypeDeclBody::Protocol(protocol) | TypeDeclBody::Coinductive(protocol) => {
                    self.protocol(&mut protocol.items)
                }
                _ => {}
            },
            ItemKind::Protocol(protocol) => self.protocol(&mut protocol.items),
            ItemKind::Impl(declaration) => {
                for member in &mut declaration.items {
                    match &mut member.kind {
                        ImplItemKind::Function(function) => self.function(function),
                        ImplItemKind::Const { value, .. } => self.values.push(value),
                        _ => {}
                    }
                }
            }
            ItemKind::Context(context) => {
                let mut pending = List::from_single(context);
                while let Some(context) = pending.pop() {
                    for method in &mut context.methods {
                        self.function(method);
                    }
                    self.values.extend(
                        context
                            .associated_consts
                            .iter_mut()
                            .map(|member| &mut member.value),
                    );
                    pending.extend(&mut context.sub_contexts);
                }
            }
            ItemKind::Meta(declaration) => self
                .values
                .extend(declaration.rules.iter_mut().map(|rule| &mut rule.expansion)),
            ItemKind::Pattern(declaration) => self.values.push(&mut declaration.body),
            ItemKind::Predicate(declaration) => self.values.push(&mut declaration.body),
            ItemKind::Layer(layer) => {
                if let LayerKind::Inline { provides } = &mut layer.kind {
                    self.values
                        .extend(provides.iter_mut().map(|(_, expr)| expr));
                }
            }
            ItemKind::ExternBlock(block) => {
                for function in &mut block.functions {
                    self.function(function);
                }
            }
            _ => {}
        }
    }
}
