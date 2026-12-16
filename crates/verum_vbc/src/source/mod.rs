//! Source selection and expansion shared by the compiler and standalone VBC inputs.
//! Operate on an unpublished module so failed preparation never registers partial
//! declarations, and preserve source order throughout.

use verum_ast::ItemKind;
use verum_ast::cfg::CfgEvaluator;
use verum_common::List;

pub mod derives;
pub mod reflection;

/// Project a list in place, preserving order and the allocation. On error the
/// caller discards the entire unpublished roster.
fn select_in_place<T>(
    items: &mut List<T>,
    mut include: impl FnMut(&mut T) -> Result<bool, verum_ast::Span>,
) -> Result<(), verum_ast::Span> {
    let mut result = Ok(());
    items.retain_mut(|item| {
        if result.is_err() {
            return true;
        }
        match include(item) {
            Ok(enabled) => enabled,
            Err(span) => {
                result = Err(span);
                true
            }
        }
    });
    result
}

mod record_initializers;

/// Keep active declarations, fields and constructor inputs in their source
/// order before a derive inspects the type. Discard the input on failure.
pub fn select_members(
    items: &mut List<verum_ast::Item>,
    evaluator: &CfgEvaluator,
) -> Result<(), verum_ast::Span> {
    select_declarations(items, evaluator)?;
    record_initializers::select(items, evaluator)
}

fn select_declarations(
    items: &mut List<verum_ast::Item>,
    evaluator: &CfgEvaluator,
) -> Result<(), verum_ast::Span> {
    use verum_ast::decl::{
        ImplItemKind, ProtocolItem, ProtocolItemKind, RecordField, TypeDeclBody, VariantData,
    };

    let select_fields = |fields: &mut List<RecordField>| {
        select_in_place(fields, |field| {
            evaluator.checked_attributes(&field.attributes)
        })
    };
    let select_protocol = |items: &mut List<ProtocolItem>| {
        select_in_place(items, |item| match &item.kind {
            ProtocolItemKind::Function { decl, .. } => {
                evaluator.checked_attributes(&decl.attributes)
            }
            _ => Ok(true),
        })
    };

    select_in_place(items, |item| {
        let mut enabled = evaluator.checked_attributes(&item.attributes)?;
        match &mut item.kind {
            ItemKind::Module(module) => {
                if let Some(children) = &mut module.items {
                    select_declarations(children, evaluator)?;
                }
            }
            ItemKind::Function(function) => {
                enabled &= evaluator.checked_attributes(&function.attributes)?
            }
            ItemKind::Type(declaration) => {
                enabled &= evaluator.checked_attributes(&declaration.attributes)?;
                match &mut declaration.body {
                    TypeDeclBody::Record(fields) => select_fields(fields)?,
                    TypeDeclBody::Variant(cases) | TypeDeclBody::Inductive(cases) => {
                        select_in_place(cases, |case| {
                            let keep = evaluator.checked_attributes(&case.attributes)?;
                            if let Some(VariantData::Record(fields)) = &mut case.data {
                                select_fields(fields)?;
                            }
                            Ok(keep)
                        })?
                    }
                    TypeDeclBody::Protocol(protocol) | TypeDeclBody::Coinductive(protocol) => {
                        select_protocol(&mut protocol.items)?
                    }
                    _ => {}
                }
            }
            ItemKind::Protocol(protocol) => select_protocol(&mut protocol.items)?,
            ItemKind::Impl(declaration) => select_in_place(&mut declaration.items, |member| {
                let mut keep = evaluator.checked_attributes(&member.attributes)?;
                if let ImplItemKind::Function(function) = &member.kind {
                    keep &= evaluator.checked_attributes(&function.attributes)?;
                }
                Ok(keep)
            })?,
            _ => {}
        }
        Ok(enabled)
    })
}
