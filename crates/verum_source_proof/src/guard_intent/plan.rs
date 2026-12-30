//! Preflight trace for pure Bool expressions, independent of projection
//! availability. No operator resolution, VC discharge or certificate here.
use super::{
    BinOp, Error, Expr, ExprKind, List, LiteralKind, Params, Predicate, Primitive, Result,
    Serialize, SourceBinding, SourceSpan, Text, UnOp, admission, clause_id, elaborator_identity,
    inspect, location, name, pair, sha256, slot, strip,
};

/// Postfix syntax over declaration-order slots. Occurrences and operand
/// order are significant. Do not commute comparisons or rewrite Ge to !Lt.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Op {
    Atom(Predicate),
    Ge(usize, usize),
    Result,
    Literal(bool),
    Not,
    And,
    Or,
    Implies,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Formula {
    pub span: SourceSpan,
    pub postfix: List<Op>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Component {
    pub index: usize,
    pub id: Text,
    pub formula: Formula,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Slot {
    pub index: usize,
    pub id: Text,
    pub span: SourceSpan,
    pub conjuncts: List<Component>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Context {
    pub owner: SourceBinding,
    pub parameters: List<(Text, Primitive)>,
    pub result_type: Primitive,
    pub declared_mode: &'static str,
    pub arithmetic: &'static str,
    pub elaborator: Text,
    pub checker: Text,
    pub requires: List<Formula>,
    pub result_equals: Formula,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Plan {
    pub schema: &'static str,
    pub context: Context,
    pub ensures: List<Slot>,
}

impl Plan {
    /// The receiver is independently pinned before dispatch. A match says
    /// only that this ordered manifest and source agree, never that a
    /// backend actually checked each component of the merged obligation.
    pub fn check_binding(&self, source: &str, reported: &[Slot]) -> Result<()> {
        if self != &build(source, &self.context.owner.declaration)? {
            return Err(Error::ChangedContext);
        }
        if self.ensures.as_slice() != reported {
            return Err(Error::ChangedRoot);
        }
        Ok(())
    }
}

fn digest(value: &impl Serialize) -> Result<Text> {
    let bytes = serde_json::to_vec(value).map_err(|_| Error::Unsupported)?;
    Ok(sha256(&bytes).into())
}

fn charge(left: &mut usize) -> Result<()> {
    *left = left.checked_sub(1).ok_or(Error::Limit)?;
    Ok(())
}

fn formula(
    source: &str,
    params: &Params,
    root: &Expr,
    post: bool,
    left: &mut usize,
) -> Result<Formula> {
    enum Visit<'a> {
        Read(&'a Expr),
        Emit(Op),
    }
    let mut stack = List::from_single(Visit::Read(root));
    let mut postfix = List::new();
    while let Some(next) = stack.pop() {
        if stack.len() >= admission::MAX_DEPTH {
            return Err(Error::Limit);
        }
        charge(left)?;
        let expr = match next {
            Visit::Read(expr) => strip(expr),
            Visit::Emit(op) => {
                postfix.push(op);
                continue;
            }
        };
        let atom = match &expr.kind {
            ExprKind::Path(_) if post && name(expr)? == "result" => Op::Result,
            ExprKind::Path(_) => Op::Atom(Predicate::Flag(slot(params, expr, Primitive::Bool)?)),
            ExprKind::Literal(value) => match &value.kind {
                LiteralKind::Bool(flag) => Op::Literal(*flag),
                _ => return Err(Error::WrongType),
            },
            ExprKind::Unary { op: UnOp::Not, expr } => {
                stack.push(Visit::Emit(Op::Not));
                stack.push(Visit::Read(expr));
                continue;
            }
            ExprKind::Binary { op, left: x, right: y } => match op {
                BinOp::Imply | BinOp::And | BinOp::Or => {
                    let op = match op {
                        BinOp::Imply => Op::Implies,
                        BinOp::And => Op::And,
                        _ => Op::Or,
                    };
                    stack.push(Visit::Emit(op));
                    stack.push(Visit::Read(y));
                    stack.push(Visit::Read(x));
                    continue;
                }
                BinOp::Ge if matches!(&strip(y).kind, ExprKind::Literal(value)
                    if matches!(&value.kind, LiteralKind::Int(n) if n.value == 0 && n.suffix.is_none())) =>
                {
                    Op::Atom(Predicate::Nonnegative(slot(params, x, Primitive::Int)?))
                }
                BinOp::Eq | BinOp::Ne | BinOp::Ge | BinOp::Lt => {
                    let (a, b) = pair(params, x, y)?;
                    match op {
                        BinOp::Ge => Op::Ge(a, b),
                        BinOp::Lt => Op::Atom(Predicate::Less(a, b)),
                        BinOp::Ne => {
                            postfix.push(Op::Atom(Predicate::Equal(a, b)));
                            Op::Not
                        }
                        _ => Op::Atom(Predicate::Equal(a, b)),
                    }
                }
                _ => return Err(Error::Unsupported),
            },
            _ => return Err(Error::Unsupported),
        };
        postfix.push(atom);
    }
    Ok(Formula { span: location(source, root.span)?, postfix })
}

/// Split only top-level conjunctions within a postcondition. Never split
/// inside an implication, a negation, an antecedent or a disjunction.
pub fn build(source: &str, declaration: &str) -> Result<Plan> {
    inspect(source, declaration, |f, params, body| {
        if f.ensures.is_empty() {
            return Err(Error::Missing);
        }
        if !f.span.contains(body.span) {
            return Err(Error::InvalidSpan);
        }
        let mut left = admission::MAX_NODES;
        let mut requires = List::new();
        for e in &f.requires {
            if !f.span.contains(e.span) {
                return Err(Error::InvalidSpan);
            }
            requires.push(formula(source, &params, e, false, &mut left)?);
        }
        let context = Context {
            owner: SourceBinding {
                sha256: sha256(source.as_bytes()),
                declaration: declaration.into(),
                span: Some(location(source, f.span)?),
            },
            result_type: Primitive::Bool,
            declared_mode: "formal",
            arithmetic: "source_int_unresolved",
            elaborator: elaborator_identity().into(),
            checker: admission::checker_identity().into(),
            requires,
            result_equals: formula(source, &params, body, false, &mut left)?,
            parameters: params,
        };
        let schema = "verum-guard-plan/1";
        let context_id = digest(&(schema, &context))?;
        let mut ensures = List::new();
        for (index, clause) in f.ensures.iter().enumerate() {
            if !f.span.contains(clause.span) {
                return Err(Error::InvalidSpan);
            }
            let span = location(source, clause.span)?;
            let id = clause_id(&context.owner, index, &span);
            let mut stack = List::from_single(clause);
            let mut conjuncts = List::new();
            while let Some(expr) = stack.pop() {
                if stack.len() >= admission::MAX_DEPTH {
                    return Err(Error::Limit);
                }
                if let ExprKind::Binary { op: BinOp::And, left: x, right: y } = &strip(expr).kind {
                    charge(&mut left)?;
                    stack.push(y);
                    stack.push(x);
                    continue;
                }
                if !clause.span.contains(expr.span) {
                    return Err(Error::InvalidSpan);
                }
                let formula = formula(source, &context.parameters, expr, true, &mut left)?;
                let ordinal = conjuncts.len();
                let key = digest(&("guard-component/1", &context_id, &id, ordinal, &formula))?;
                conjuncts.push(Component { index: ordinal, id: key, formula });
            }
            ensures.push(Slot { index, id, span, conjuncts });
        }
        Ok(Plan { schema, context, ensures })
    })
}
