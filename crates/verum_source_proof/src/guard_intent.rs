//! Extract a single guard's syntax and its abstract projection target.
//!
//! This module is not a source proof profile. An Int slot is a source type,
//! never evidence that Int equality implements a kernel identity type.
//! A host must separately justify resolved operators, arithmetic semantics,
//! Boolean reflection and the complete source VC plan.
use crate::{SourceBinding, SourceSpan, elaborator_identity, sha256};
use serde::Serialize;
use verum_ast::decl::{FunctionBody, FunctionDecl, FunctionParamKind, ItemKind};
use verum_ast::literal::LiteralKind;
use verum_ast::pattern::PatternKind;
use verum_ast::ty::TypeKind;
use verum_ast::{BinOp, Expr, ExprKind, Span, UnOp};
use verum_common::{List, Set, Text, span::FileId};
use verum_proof::{
    admission,
    projection::{Atom, Projection, ProjectionError},
    proof_checker::Term,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Parse,
    Limit,
    Unsupported,
    UnknownParameter,
    WrongType,
    Duplicate,
    Missing,
    InvalidSpan,
    ChangedContext,
    ChangedRoot,
}
type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Primitive {
    Bool,
    Int,
}

/// Operands always refer to zero-based positions in the *source* telescope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Predicate {
    Flag(usize),
    Nonnegative(usize),
    Equal(usize, usize),
    Less(usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Intent {
    pub schema: Text,
    pub declared_mode: Text,
    pub owner: SourceBinding,
    pub elaborator: Text,
    pub checker: Text,
    pub clause: usize,
    pub clause_count: usize,
    pub clause_span: SourceSpan,
    pub body_span: SourceSpan,
    pub parameters: List<(Text, Primitive)>,
    pub premises: List<(SourceSpan, Predicate)>,
    pub denied: (usize, usize),
    pub factors: List<(SourceSpan, Predicate)>,
}

fn location(source: &str, span: Span) -> Result<SourceSpan> {
    let text = source
        .get(span.start as usize..span.end as usize)
        .filter(|s| !s.is_empty())
        .ok_or(Error::InvalidSpan)?;
    Ok(SourceSpan {
        start: span.start,
        end: span.end,
        sha256: sha256(text.as_bytes()),
    })
}

fn strip(mut expr: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

fn name(expr: &Expr) -> Result<&str> {
    let ExprKind::Path(path) = &strip(expr).kind else {
        return Err(Error::Unsupported);
    };
    path.as_ident()
        .map(|id| id.as_str())
        .ok_or(Error::Unsupported)
}

fn primitive(t: &TypeKind) -> Result<Primitive> {
    match t {
        TypeKind::Bool => Ok(Primitive::Bool),
        TypeKind::Int => Ok(Primitive::Int),
        _ => Err(Error::Unsupported),
    }
}

type Params = List<(Text, Primitive)>;

// The parser deliberately erases ghost prefixes and quantitative parameters.
// Check just the declaration header and contracts with the production lexer.
// Ordinary identifiers and comments containing "ghost" carry no modifier.
fn check_surface(source: &str, f: &FunctionDecl, attr: Span, ret: Span) -> Result<()> {
    use verum_lexer::{Lexer, TokenKind as K};
    let body = match f.body.as_ref().ok_or(Error::Unsupported)? {
        FunctionBody::Block(b) => b.span,
        FunctionBody::Expr(e) => e.span,
    };
    if attr.end > f.span.start
        || !f.span.contains(ret)
        || !f.span.contains(body)
        || ret.end > body.start
    {
        return Err(Error::InvalidSpan);
    }
    let header = source
        .get(attr.start as usize..body.start as usize)
        .ok_or(Error::InvalidSpan)?;
    for item in Lexer::new_at(header, f.span.file_id, attr.start) {
        let token = item.map_err(|_| Error::Parse)?;
        let start = token.span.start;
        if start < attr.end || matches!(token.kind, K::Eof) {
            continue;
        }
        let allowed = if start < f.span.start {
            // A ghost declaration drops its prefix before FunctionDecl::span.
            matches!(token.kind, K::Pub | K::Public | K::Internal | K::Protected)
        } else if start < ret.end {
            // Only plain primitive input and result types. In particular the
            // parser can erase "async" before Int and "1" or "*" before a name.
            matches!(
                token.kind,
                K::Fn | K::Ident(_) | K::LParen | K::RParen | K::Colon | K::Comma | K::RArrow
            )
        } else {
            // @ghost clauses and empty context lists may leave no AST node.
            !matches!(token.kind, K::At | K::Using | K::LBracket | K::RBracket)
        };
        if !allowed {
            return Err(Error::Unsupported);
        }
    }
    Ok(())
}

pub(crate) fn signature(source: &str, f: &FunctionDecl) -> Result<(Params, Primitive)> {
    if f.is_async
        || f.is_meta
        || f.stage_level != 0
        || f.is_generator
        || f.is_cofix
        || f.is_unsafe
        || f.is_transparent
        || f.is_variadic
        || f.extern_abi.is_some()
        || f.throws_clause.is_some()
        || f.std_attr.is_some()
        || !f.generics.is_empty()
        || !f.contexts.is_empty()
        || f.generic_where_clause.is_some()
        || f.meta_where_clause.is_some()
        || !f.decreases.is_empty()
    {
        return Err(Error::Unsupported);
    }
    let [attr] = f.attributes.as_slice() else {
        return Err(Error::Unsupported);
    };
    let args = attr.args.as_ref().ok_or(Error::Unsupported)?;
    let [arg] = args.as_slice() else {
        return Err(Error::Unsupported);
    };
    if attr.name.as_str() != "verify"
        || !matches!(&arg.kind, ExprKind::Path(_))
        || name(arg)? != "formal"
    {
        return Err(Error::Unsupported);
    }
    if f.params.len() > admission::MAX_DEPTH {
        return Err(Error::Limit);
    }
    let result = f.return_type.as_ref().ok_or(Error::Unsupported)?;
    check_surface(source, f, attr.span, result.span)?;
    let mut params = Params::new();
    for p in &f.params {
        let FunctionParamKind::Regular {
            pattern,
            ty,
            default_value: None,
        } = &p.kind
        else {
            return Err(Error::Unsupported);
        };
        let PatternKind::Ident {
            by_ref: false,
            mutable: false,
            name,
            subpattern: None,
        } = &pattern.kind
        else {
            return Err(Error::Unsupported);
        };
        if !p.attributes.is_empty() || name.as_str() == "result" {
            return Err(Error::Unsupported);
        }
        if params.iter().any(|(n, _)| n == &name.name) {
            return Err(Error::Duplicate);
        }
        params.push((name.name.clone(), primitive(&ty.kind)?));
    }
    Ok((params, primitive(&result.kind)?))
}

fn slot(params: &Params, expr: &Expr, expected: Primitive) -> Result<usize> {
    let id = name(expr)?;
    let i = params
        .iter()
        .position(|(n, _)| n.as_str() == id)
        .ok_or(Error::UnknownParameter)?;
    if params[i].1 != expected {
        return Err(Error::WrongType);
    }
    Ok(i)
}

fn pair(params: &Params, l: &Expr, r: &Expr) -> Result<(usize, usize)> {
    Ok((
        slot(params, l, Primitive::Int)?,
        slot(params, r, Primitive::Int)?,
    ))
}

// Preserve order without recursing through arbitrarily long conjunctions.
fn factors(
    source: &str,
    params: &Params,
    root: &Expr,
    premise: bool,
    out: &mut List<(SourceSpan, Predicate)>,
) -> Result<()> {
    let mut pending = List::from_single(root);
    while let Some(expr) = pending.pop() {
        if pending.len() + out.len() >= admission::MAX_DEPTH {
            return Err(Error::Limit);
        }
        let pred = match &strip(expr).kind {
            ExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                pending.push(right);
                pending.push(left);
                continue;
            }
            ExprKind::Binary {
                op: BinOp::Ge,
                left,
                right,
            } if premise => {
                let ExprKind::Literal(zero) = &strip(right).kind else {
                    return Err(Error::Unsupported);
                };
                if !matches!(&zero.kind, LiteralKind::Int(n) if n.value == 0 && n.suffix.is_none())
                {
                    return Err(Error::Unsupported);
                }
                Predicate::Nonnegative(slot(params, left, Primitive::Int)?)
            }
            ExprKind::Path(_) if !premise => Predicate::Flag(slot(params, expr, Primitive::Bool)?),
            ExprKind::Binary {
                op: BinOp::Eq,
                left,
                right,
            } if !premise => {
                let (x, y) = pair(params, left, right)?;
                Predicate::Equal(x, y)
            }
            ExprKind::Binary {
                op: BinOp::Lt,
                left,
                right,
            } if !premise => {
                let (x, y) = pair(params, left, right)?;
                Predicate::Less(x, y)
            }
            _ => return Err(Error::Unsupported),
        };
        out.push((location(source, expr.span)?, pred));
    }
    Ok(())
}

// Other clauses are never premises. Check the scope of their guards as well.
fn guard<'a>(params: &Params, clause: &'a Expr) -> Result<&'a Expr> {
    let ExprKind::Binary {
        op: BinOp::Imply,
        left,
        right,
    } = &strip(clause).kind
    else {
        return Err(Error::Unsupported);
    };
    let ExprKind::Unary {
        op: UnOp::Not,
        expr,
    } = &strip(right).kind
    else {
        return Err(Error::Unsupported);
    };
    if name(expr)? != "result" {
        return Err(Error::Unsupported);
    }
    let mut todo: List<&Expr> = List::from_single(left.as_ref());
    while let Some(e) = todo.pop() {
        if todo.len() >= admission::MAX_DEPTH {
            return Err(Error::Limit);
        }
        match &strip(e).kind {
            ExprKind::Binary {
                op: BinOp::Or | BinOp::And,
                left,
                right,
            } => {
                todo.push(right);
                todo.push(left);
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr,
            } => todo.push(expr),
            ExprKind::Path(_) => {
                slot(params, e, Primitive::Bool)?;
            }
            ExprKind::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::Ge | BinOp::Lt,
                left,
                right,
            } => {
                pair(params, left, right)?;
            }
            _ => return Err(Error::Unsupported),
        }
    }
    Ok(strip(left))
}

/// Preflight information from the host. There is no accepting state here.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Worker {
    NotRun,
    Unavailable,
}

#[derive(Debug, Serialize)]
pub struct Inventory {
    schema: &'static str,
    declared_mode: &'static str,
    owner: SourceBinding,
    elaborator: Text,
    checker: Text,
    source_status: &'static str,
    ensures: List<Clause>,
}

#[derive(Debug, Serialize)]
struct Clause {
    id: Text,
    index: usize,
    span: SourceSpan,
    projection: &'static str,
    diagnostic: &'static str,
    worker: Option<Worker>,
}

struct ParsedGuard {
    owner: SourceBinding,
    body_span: SourceSpan,
    parameters: Params,
    premises: List<(SourceSpan, Predicate)>,
    factors: List<(SourceSpan, Predicate)>,
    clauses: List<(SourceSpan, Selector)>,
}

enum Selector {
    Denied(usize, usize),
    Unsupported(&'static str),
}

fn selector(params: &Params, condition: &Expr) -> Result<Selector> {
    let (x, y) = match &condition.kind {
        ExprKind::Binary {
            op: BinOp::Ne,
            left,
            right,
        } => pair(params, left, right)?,
        ExprKind::Unary { op: UnOp::Not, expr } => {
            let ExprKind::Binary {
                op: BinOp::Eq,
                left,
                right,
            } = &strip(expr).kind
            else {
                return Ok(Selector::Unsupported("negated_non_equality"));
            };
            pair(params, left, right)?
        }
        ExprKind::Binary {
            op: BinOp::Ge | BinOp::Lt,
            ..
        } => return Ok(Selector::Unsupported("order_guard")),
        ExprKind::Binary { op: BinOp::Or, .. } => {
            return Ok(Selector::Unsupported("disjunction_guard"));
        }
        _ => return Ok(Selector::Unsupported("unsupported_guard")),
    };
    Ok(if x == y {
        Selector::Unsupported("reflexive_denial")
    } else {
        Selector::Denied(x, y)
    })
}

pub mod plan;

// Both the projection selector and the wider, non-proving source plan use
// exactly the same binder, signature and single-expression body admission.
fn inspect<T>(
    source: &str,
    declaration: &str,
    expected_result: Primitive,
    mut visit: impl FnMut(&FunctionDecl, Params, &Expr) -> Result<T>,
) -> Result<T> {
    let mut selected = None;
    visit_functions(source, |f, params, ret| {
        if f.name.as_str() == declaration {
            if ret != expected_result {
                return Err(Error::WrongType);
            }
            selected = Some(visit(f, params, body_expression(f)?)?);
        }
        Ok(())
    })?;
    selected.ok_or(Error::Missing)
}

fn visit_functions(
    source: &str,
    mut visit: impl FnMut(&FunctionDecl, Params, Primitive) -> Result<()>,
) -> Result<()> {
    if source.len() > admission::MAX_BYTES {
        return Err(Error::Limit);
    }
    let module = verum_fast_parser::FastParser::new()
        .parse_module_str(source, FileId::new(0))
        .map_err(|errors| {
            if errors.iter().any(|e| e.kind.is_resource_limit()) {
                Error::Limit
            } else {
                Error::Parse
            }
        })?;
    if !module.attributes.is_empty() {
        return Err(Error::Unsupported);
    }
    let mut seen = Set::new();
    for item in &module.items {
        let ItemKind::Function(f) = &item.kind else {
            return Err(Error::Unsupported);
        };
        if !item.attributes.is_empty() {
            return Err(Error::Unsupported);
        }
        if !seen.insert(f.name.name.clone()) {
            return Err(Error::Duplicate);
        }
        let (params, ret) = signature(source, f)?;
        visit(f, params, ret)?;
    }
    Ok(())
}

pub(crate) fn body_expression(f: &FunctionDecl) -> Result<&Expr> {
    let body = match &f.body {
        Some(FunctionBody::Block(block)) if block.stmts.is_empty() => {
            block.expr.as_deref().ok_or(Error::Unsupported)?
        }
        Some(FunctionBody::Expr(expr)) => expr,
        _ => return Err(Error::Unsupported),
    };
    Ok(body)
}

fn parse_guard(source: &str, declaration: &str) -> Result<ParsedGuard> {
    inspect(source, declaration, Primitive::Bool, |f, parameters, body| {
        parse_projection(source, declaration, f, parameters, body)
    })
}

fn parse_projection(
    source: &str,
    declaration: &str,
    f: &FunctionDecl,
    parameters: Params,
    body: &Expr,
) -> Result<ParsedGuard> {
    let mut premises = List::new();
    for e in &f.requires {
        factors(source, &parameters, e, true, &mut premises)?;
    }
    let mut body_factors = List::new();
    factors(source, &parameters, body, false, &mut body_factors)?;
    if body_factors.len() < 2 {
        return Err(Error::Unsupported);
    }
    if f.ensures.is_empty() {
        return Err(Error::Missing);
    }
    if f.ensures.len() > admission::MAX_NODES {
        return Err(Error::Limit);
    }
    if !f.span.contains(body.span) {
        return Err(Error::InvalidSpan);
    }
    let mut clauses = List::new();
    for post in &f.ensures {
        if !f.span.contains(post.span) {
            return Err(Error::InvalidSpan);
        }
        let condition = guard(&parameters, post)?;
        clauses.push((location(source, post.span)?, selector(&parameters, condition)?));
    }
    Ok(ParsedGuard {
        owner: SourceBinding {
            sha256: sha256(source.as_bytes()),
            declaration: declaration.into(),
            span: Some(location(source, f.span)?),
        },
        body_span: location(source, body.span)?,
        parameters,
        premises,
        factors: body_factors,
        clauses,
    })
}

fn clause_id(owner: &SourceBinding, index: usize, span: &SourceSpan) -> Text {
    sha256(
        format!(
            "verum-guard-ensures/1:{}:{index}:{}:{}:{}",
            owner.sha256, span.start, span.end, span.sha256,
        )
        .as_bytes(),
    ).into()
}

/// Enumerate syntax-level projection opportunities, never a source proof.
/// `worker` records availability only where the guard selector is supported.
/// `None` on unsupported clauses means the worker cannot be consulted.
pub fn inventory(source: &str, declaration: &str, worker: Worker) -> Result<Inventory> {
    let parsed = parse_guard(source, declaration)?;
    let mut ensures = List::new();
    for (index, (span, selector)) in parsed.clauses.into_iter().enumerate() {
        let id = clause_id(&parsed.owner, index, &span);
        let (projection, diagnostic, worker) = match selector {
            Selector::Denied(_, _) => ("pending", "requires_reviewed_projection", Some(worker)),
            Selector::Unsupported(code) => ("unsupported", code, None),
        };
        ensures.push(Clause {
            id,
            index,
            span,
            projection,
            diagnostic,
            worker,
        });
    }
    Ok(Inventory {
        schema: "verum-guard-inventory/1",
        declared_mode: "formal",
        owner: parsed.owner,
        elaborator: elaborator_identity().into(),
        checker: admission::checker_identity().into(),
        source_status: "unknown",
        ensures,
    })
}

/// Select one goal from the same ordered inventory as `inventory`.
pub fn extract(source: &str, declaration: &str, clause: usize) -> Result<Intent> {
    let parsed = parse_guard(source, declaration)?;
    let (span, selector) = parsed.clauses.get(clause).ok_or(Error::Missing)?;
    let Selector::Denied(x, y) = selector else {
        return Err(Error::Unsupported);
    };
    Ok(Intent {
        schema: "verum-guard-intent/1".into(),
        declared_mode: "formal".into(),
        owner: parsed.owner,
        elaborator: elaborator_identity().into(),
        checker: admission::checker_identity().into(),
        clause,
        clause_count: parsed.clauses.len(),
        clause_span: span.clone(),
        body_span: parsed.body_span,
        parameters: parsed.parameters,
        premises: parsed.premises,
        denied: (*x, *y),
        factors: parsed.factors,
    })
}

impl Intent {
    /// A stronger abstract target for separate review. This is neither a
    /// source verdict nor an interpretation of Int, order or program execution.
    pub fn abstract_statement(&self) -> Result<Term> {
        let ints: List<_> = self
            .parameters
            .iter()
            .enumerate()
            .filter_map(|(i, (_, ty))| (*ty == Primitive::Int).then_some(i))
            .collect();
        let value = |slot| ints.iter().position(|&i| i == slot).ok_or(Error::WrongType);
        let mut propositions = self.premises.len();
        let premises: List<_> = (0..propositions).collect();
        let mut conjunction = List::new();
        for (_, atom) in &self.factors {
            conjunction.push(match *atom {
                Predicate::Equal(i, j) => Atom::Equal(value(i)?, value(j)?),
                Predicate::Flag(_) | Predicate::Less(_, _) => {
                    let p = Atom::Proposition(propositions);
                    propositions += 1;
                    p
                }
                Predicate::Nonnegative(_) => return Err(Error::Unsupported),
            });
        }
        Projection {
            values: ints.len(),
            propositions,
            premises: premises.as_slice(),
            denied: (value(self.denied.0)?, value(self.denied.1)?),
            conjunction: conjunction.as_slice(),
        }
        .statement()
        .map_err(|e| match e {
            ProjectionError::TooLarge => Error::Limit,
            _ => Error::Unsupported,
        })
    }

    /// Rebuild with the host's selector. Both inputs retained for review must
    /// come from the host. Equal projected types alone cannot bind a source.
    pub fn check_binding(&self, source: &str, expected: &Term) -> Result<()> {
        let actual = extract(source, &self.owner.declaration, self.clause)?;
        if &actual != self {
            return Err(Error::ChangedContext);
        }
        if actual.abstract_statement()? != *expected {
            return Err(Error::ChangedRoot);
        }
        Ok(())
    }
}
