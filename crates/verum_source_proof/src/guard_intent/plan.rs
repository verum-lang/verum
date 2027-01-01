//! Preflight trace for pure Bool and Int expressions, independent of projection
//! availability. No operator resolution, VC discharge or certificate here.
use super::{
    BinOp, Error, Expr, ExprKind, List, LiteralKind, Params, Predicate, Primitive, Result,
    Serialize, SourceBinding, SourceSpan, Text, UnOp, admission, clause_id, elaborator_identity,
    inspect, location, name, pair, sha256, slot, strip,
};

pub mod coverage;
pub mod difference;
pub mod file;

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
    Integer(IntOp),
}

/// Source syntax only. Arithmetic semantics and operator resolution require
/// a separate, independently checked elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum IntOp {
    Param(usize),
    Constant(i64),
    Add,
    Sub,
    Mul,
    Eq,
    Ne,
    Ge,
    Lt,
    Le,
    Gt,
    Select,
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

/// The identity of a declared domain can be compared across changes to the
/// body. It cannot authorize a proof for another implementation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InputDomain {
    /// Ordered parameter names and types, declared result and verification
    /// semantics. Independent of the body, source offsets and requirements.
    pub signature_id: Text,
    /// Signature and ordered premise IDs, including an empty premise list.
    pub id: Text,
    /// One ID per requires clause, in declaration order, including duplicates.
    pub premise_ids: List<Text>,
}

impl InputDomain {
    fn from_context(schema: &str, context: &Context) -> Result<Self> {
        // Hash the parameter telescope once, independently of source offsets.
        // Each premise remains identifiable if another clause is edited.
        let signature_id = digest(&(
            "verum-plan-signature/1",
            schema,
            &context.owner.declaration,
            &context.parameters,
            context.result_type,
            context.declared_mode,
            context.arithmetic,
            &context.elaborator,
            &context.checker,
        ))?;
        let mut premise_ids = List::new();
        for (index, premise) in context.requires.iter().enumerate() {
            premise_ids.push(digest(&(
                "verum-plan-requires/1",
                &signature_id,
                index,
                &premise.postfix,
            ))?);
        }
        let id = digest(&("verum-plan-input/1", &signature_id, &premise_ids))?;
        Ok(Self { signature_id, id, premise_ids })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Plan {
    pub schema: &'static str,
    pub context: Context,
    /// Required for every result type, even without requires clauses.
    /// Never a cache key for proving a postcondition.
    pub input_domain: InputDomain,
    pub ensures: List<Slot>,
}

impl Plan {
    /// Compare a complete returned inventory with this independently pinned
    /// plan. Slot evidence alone cannot bind a separately reported input
    /// domain, arithmetic, implementation, or schema. No VC is discharged.
    pub fn check_inventory(&self, source: &str, reported: &Self) -> Result<()> {
        if self.schema != reported.schema
            || self.input_domain != reported.input_domain
            || self.context != reported.context
        {
            return Err(Error::ChangedContext);
        }
        self.check_binding(source, reported.ensures.as_slice())
    }

    /// The receiver is independently pinned before dispatch. A match says
    /// only that this ordered manifest and source agree, never that a
    /// backend actually checked each component of the merged obligation.
    pub fn check_binding(&self, source: &str, reported: &[Slot]) -> Result<()> {
        if self != &build_for(source, &self.context.owner.declaration, self.context.result_type)? {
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
    expected: Primitive,
    result_type: Primitive,
) -> Result<Formula> {
    use verum_ast::expr::ConditionKind;
    use Primitive::{Bool, Int};

    enum Visit<'a> {
        Read(&'a Expr, Primitive),
        Emit(Op),
    }
    let mut stack = List::from_single(Visit::Read(root, expected));
    let mut postfix = List::new();
    while let Some(next) = stack.pop() {
        if stack.len() >= admission::MAX_DEPTH {
            return Err(Error::Limit);
        }
        charge(left)?;
        let (expr, need) = match next {
            Visit::Read(expr, ty) => (strip(expr), ty),
            Visit::Emit(op) => {
                postfix.push(op);
                continue;
            }
        };
        let atom = match &expr.kind {
            ExprKind::Path(_) if post && name(expr)? == "result" => {
                if need != result_type {
                    return Err(Error::WrongType);
                }
                Op::Result
            }
            ExprKind::Path(_) => match need {
                Bool => Op::Atom(Predicate::Flag(slot(params, expr, Bool)?)),
                Int => Op::Integer(IntOp::Param(slot(params, expr, Int)?)),
            },
            ExprKind::Literal(value) => match (&value.kind, need) {
                (LiteralKind::Bool(flag), Bool) => Op::Literal(*flag),
                (LiteralKind::Int(n), Int) if n.suffix.is_none() => {
                    // A source minus is a separate unary node. A negative literal
                    // here holds the bits of a magnitude above i128::MAX.
                    if n.value < 0 {
                        return Err(Error::Unsupported);
                    }
                    let k = i64::try_from(n.value).map_err(|_| Error::Unsupported)?;
                    Op::Integer(IntOp::Constant(k))
                }
                _ => return Err(Error::WrongType),
            },
            ExprKind::Unary { op: UnOp::Not, expr } if need == Bool => {
                stack.push(Visit::Emit(Op::Not));
                stack.push(Visit::Read(expr, Bool));
                continue;
            }
            ExprKind::If { condition, then_branch, else_branch: Some(other) } if need == Int => {
                let [ConditionKind::Expr(guard)] = condition.conditions.as_slice() else {
                    return Err(Error::Unsupported);
                };
                let ExprKind::Block(other) = &other.kind else {
                    return Err(Error::Unsupported);
                };
                if !then_branch.stmts.is_empty() || !other.stmts.is_empty() {
                    return Err(Error::Unsupported);
                }
                let yes = then_branch.expr.as_deref().ok_or(Error::Unsupported)?;
                let no = other.expr.as_deref().ok_or(Error::Unsupported)?;
                stack.push(Visit::Emit(Op::Integer(IntOp::Select)));
                stack.push(Visit::Read(no, Int));
                stack.push(Visit::Read(yes, Int));
                stack.push(Visit::Read(guard, Bool));
                continue;
            }
            ExprKind::Binary { op, left: x, right: y } => match op {
                BinOp::Imply | BinOp::And | BinOp::Or if need == Bool => {
                    let op = match op {
                        BinOp::Imply => Op::Implies,
                        BinOp::And => Op::And,
                        _ => Op::Or,
                    };
                    stack.push(Visit::Emit(op));
                    stack.push(Visit::Read(y, Bool));
                    stack.push(Visit::Read(x, Bool));
                    continue;
                }
                _ if result_type == Int => {
                    let op = match (op, need) {
                        (BinOp::Add, Int) => IntOp::Add,
                        (BinOp::Sub, Int) => IntOp::Sub,
                        (BinOp::Mul, Int) => IntOp::Mul,
                        (BinOp::Eq, Bool) => IntOp::Eq,
                        (BinOp::Ne, Bool) => IntOp::Ne,
                        (BinOp::Ge, Bool) => IntOp::Ge,
                        (BinOp::Lt, Bool) => IntOp::Lt,
                        (BinOp::Le, Bool) => IntOp::Le,
                        (BinOp::Gt, Bool) => IntOp::Gt,
                        _ => return Err(Error::Unsupported),
                    };
                    stack.push(Visit::Emit(Op::Integer(op)));
                    stack.push(Visit::Read(y, Int));
                    stack.push(Visit::Read(x, Int));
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
    build_for(source, declaration, Primitive::Bool)
}

/// Inventory for a pure Int result. No projection, worker or solver is invoked.
pub fn build_integer(source: &str, declaration: &str) -> Result<Plan> {
    build_for(source, declaration, Primitive::Int)
}

fn build_for(source: &str, declaration: &str, result_type: Primitive) -> Result<Plan> {
    inspect(source, declaration, result_type, |f, params, body| {
        Planner::new(source).build(f, params, body, result_type)
    })
}

// The whole-file path shares one digest, checker identity and admission
// budget. A selected declaration uses the identical per-function lowering.
struct Planner<'a> {
    source: &'a str,
    source_sha256: Text,
    checker: Text,
    remaining: usize,
}

impl<'a> Planner<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            source_sha256: sha256(source.as_bytes()).into(),
            checker: admission::checker_identity().into(),
            remaining: admission::MAX_NODES,
        }
    }

    fn build(
        &mut self,
        f: &super::FunctionDecl,
        params: Params,
        body: &Expr,
        result_type: Primitive,
    ) -> Result<Plan> {
        let source = self.source;
        if f.ensures.is_empty() {
            return Err(Error::Missing);
        }
        if !f.span.contains(body.span) {
            return Err(Error::InvalidSpan);
        }
        let left = &mut self.remaining;
        let mut requires = List::new();
        for e in &f.requires {
            if !f.span.contains(e.span) {
                return Err(Error::InvalidSpan);
            }
            requires.push(formula(
                source, &params, e, false, left, Primitive::Bool, result_type,
            )?);
        }
        let context = Context {
            owner: SourceBinding {
                sha256: self.source_sha256.as_str().into(),
                declaration: f.name.as_str().into(),
                span: Some(location(source, f.span)?),
            },
            result_type,
            declared_mode: "formal",
            arithmetic: "source_int_unresolved",
            elaborator: elaborator_identity().into(),
            checker: self.checker.clone(),
            requires,
            result_equals: formula(
                source, &params, body, false, left, result_type, result_type,
            )?,
            parameters: params,
        };
        let schema = match result_type {
            Primitive::Bool => "verum-guard-plan/2",
            Primitive::Int => "verum-int-plan/2",
        };
        let input_domain = InputDomain::from_context(schema, &context)?;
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
                    charge(left)?;
                    stack.push(y);
                    stack.push(x);
                    continue;
                }
                if !clause.span.contains(expr.span) {
                    return Err(Error::InvalidSpan);
                }
                let formula = formula(
                    source, &context.parameters, expr, true, left, Primitive::Bool, result_type,
                )?;
                let ordinal = conjuncts.len();
                let key = digest(&("guard-component/1", &context_id, &id, ordinal, &formula))?;
                conjuncts.push(Component { index: ordinal, id: key, formula });
            }
            ensures.push(Slot { index, id, span, conjuncts });
        }
        Ok(Plan { schema, context, input_domain, ensures })
    }
}
