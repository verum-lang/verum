//! Selector syntax shared by source diagnostics, inference and VBC lowering.
use std::borrow::Cow;
use verum_ast::{Expr, ExprKind, LiteralKind, PathSegment};

/// Historical selectors for a read operation which has no implementation.
/// These names are diagnostics only. They must never resolve to GRAD_CUSTOM.
pub const UNSUPPORTED_GRAD_LOOKUPS: &[&str] = &["GRAD_GET_VJP_RULE", "GRAD_GET_JVP_RULE"];

/// Operations implemented as field access on a known source carrier.
/// Their names are independent of any runtime opcode number.
pub const CELL_OPERATIONS: &[&str] = &[
    "CELL_SET",
    "LAZYCELL_FORCE",
    "LAZYCELL_INIT",
    "ONCECELL_SET",
    "ONCECELL_TAKE",
    "REFCELL_BORROW",
    "REFCELL_BORROW_MUT",
    "REFCELL_REPLACE",
    "REFCELL_SET",
];

/// The opcode form also accepts a qualified path. Reject non-name
/// segments rather than silently turning a different path into a selector.
pub fn operand_name<'a>(surface: &str, operand: &'a Expr) -> Option<Cow<'a, str>> {
    match (surface, &operand.kind) {
        ("intrinsic", ExprKind::Literal(lit)) => match &lit.kind {
            LiteralKind::Text(text) => Some(Cow::Borrowed(text.as_str())),
            _ => None,
        },
        ("vbc", ExprKind::Path(path)) => {
            if let Some(name) = path.as_ident() {
                return Some(Cow::Borrowed(name.name.as_str()));
            }
            let mut parts = verum_common::List::new();
            for segment in &path.segments {
                let PathSegment::Name(name) = segment else {
                    return None;
                };
                parts.push(name.as_str());
            }
            (!parts.is_empty()).then(|| Cow::Owned(parts.join("_").into()))
        }
        _ => None,
    }
}
