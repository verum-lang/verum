//! Exact source arithmetic over signed machine words and immutable record projections.
//! A refutation can disqualify a proposed proof. A separate automatic tactic
//! requires an inhabited domain and an unsatisfiable negated, fully translated
//! local judgment. Neither path grants kernel authority.
use crate::{Context, proof_search::SolverStop};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use verum_ast::decl::{FunctionBody, FunctionParam, FunctionParamKind, TheoremDecl, TypeDeclBody};
use verum_ast::expr::{BinOpCategory, Block, ConditionKind};
use verum_ast::visitor::{Visitor, walk_expr};
use verum_ast::{
    BinOp, Expr, ExprKind, ItemKind, LiteralKind, Module, Pattern, PatternKind, StmtKind, Type,
    TypeKind, UnOp,
};
use verum_common::{List, Maybe};
use z3::ast::{self, Ast, BV, Bool};

const MAX_DEPTH: usize = 48;
const MAX_NODES: usize = 65536;
const MAX_CONCRETE_WHILE_ITERS: usize = 256;

type Bindings = BTreeMap<String, Value>;

#[derive(Clone, Eq, Hash, PartialEq)]
enum Value {
    Word(BV),
    Unsigned(BV, u32),
    Truth(Bool),
    Record(String, Rc<Bindings>),
    // Keep immutable borrows distinct from values. Only projection and
    // forwarding to an immutable parameter are admissible.
    SharedRecord(String, Rc<Bindings>),
    // Finite nullary-variant enum represented by its declaration-order tag in [0, N).
    Enum(String, BV),
    SharedEnum(String, BV),
}

impl Value {
    fn scalar_ast(&self) -> Option<&dyn Ast> {
        match self {
            Self::Word(value) | Self::Unsigned(value, _) | Self::Enum(_, value) => Some(value),
            Self::Truth(value) => Some(value),
            Self::Record(..) | Self::SharedRecord(..) | Self::SharedEnum(..) => None,
        }
    }

    fn truth(self) -> Option<Bool> {
        match self {
            Self::Truth(value) => Some(value),
            _ => None,
        }
    }

    fn unsigned_type_width(ty: &Type) -> Option<u32> {
        match &ty.kind {
            TypeKind::Path(path) => match path.as_ident()?.as_str() {
                "Byte" | "UInt8" | "U8" => Some(8),
                "UInt16" | "U16" => Some(16),
                "UInt32" | "U32" => Some(32),
                "UInt64" | "U64" => Some(64),
                _ => None,
            },
            _ => None,
        }
    }

    fn has_type(&self, ty: &Type) -> bool {
        self.has_type_with_self(ty, None)
    }

    fn has_type_with_self(&self, ty: &Type, self_record: Option<&str>) -> bool {
        let matches_record_path = |path: &verum_ast::Path, name: &str| {
            (matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])
                && self_record.is_some_and(|s| s == name))
                || path.as_ident().is_some_and(|id| {
                    id.as_str() == name
                        || (id.as_str() == "Self" && self_record.is_some_and(|s| s == name))
                })
        };
        match (&ty.kind, self) {
            (TypeKind::Int, Self::Word(_)) | (TypeKind::Bool, Self::Truth(_)) => true,
            (_, Self::Unsigned(_, width)) => Self::unsigned_type_width(ty) == Some(*width),
            (TypeKind::Path(path), Self::Record(name, _))
            | (TypeKind::Path(path), Self::Enum(name, _)) => matches_record_path(path, name),
            (
                TypeKind::Reference {
                    mutable: false,
                    inner,
                },
                Self::SharedRecord(name, _),
            )
            | (
                TypeKind::Reference {
                    mutable: false,
                    inner,
                },
                Self::SharedEnum(name, _),
            ) => match &inner.kind {
                TypeKind::Path(path) => matches_record_path(path, name),
                _ => false,
            },
            _ => false,
        }
    }

    fn conditional(guard: &Bool, yes: Self, no: Self) -> Maybe<Self> {
        match (yes, no) {
            (Self::Word(a), Self::Word(b)) => Some(Self::Word(guard.ite(&a, &b))),
            (Self::Unsigned(a, wa), Self::Unsigned(b, wb)) if wa == wb => {
                Some(Self::Unsigned(guard.ite(&a, &b), wa))
            }
            (Self::Truth(a), Self::Truth(b)) => Some(Self::Truth(guard.ite(&a, &b))),
            (Self::Enum(ta, a), Self::Enum(tb, b)) if ta == tb => {
                Some(Self::Enum(ta, guard.ite(&a, &b)))
            }
            (Self::SharedEnum(ta, a), Self::SharedEnum(tb, b)) if ta == tb => {
                Some(Self::SharedEnum(ta, guard.ite(&a, &b)))
            }
            (Self::Record(ty, a), Self::Record(other, b)) if ty == other && a.len() == b.len() => {
                let mut fields = Bindings::new();
                for (name, left) in a.iter() {
                    // Constructor support is limited to flat scalar records.
                    let value = match (left, b.get(name)?) {
                        (Self::Word(x), Self::Word(y)) => Self::Word(guard.ite(x, y)),
                        (Self::Unsigned(x, wx), Self::Unsigned(y, wy)) if wx == wy => {
                            Self::Unsigned(guard.ite(x, y), *wx)
                        }
                        (Self::Truth(x), Self::Truth(y)) => Self::Truth(guard.ite(x, y)),
                        _ => return None,
                    };
                    fields.insert(name.clone(), value);
                }
                Some(Self::Record(ty, Rc::new(fields)))
            }
            _ => None,
        }
    }
}

/// Specialize the conclusion using ground word equalities that must hold in
/// every model of the checked hypotheses. Keep the original solver assertions
/// and model inputs so a reported counterexample still belongs to the source.
fn specialize(scope: &Bindings, hypotheses: &[Bool]) -> Bindings {
    let mut known = HashMap::new();
    let mut pending = hypotheses.to_vec();
    let mut visited = std::collections::HashSet::new();
    while let Some(h) = pending.pop() {
        if visited.len() >= MAX_NODES {
            break;
        }
        if !visited.insert(h.clone()) {
            continue;
        }
        let Ok(decl) = h.safe_decl() else { continue };
        match decl.kind() {
            z3::DeclKind::And => {
                pending.extend(h.children().into_iter().filter_map(|c| c.as_bool()))
            }
            z3::DeclKind::Eq => {
                if let (Some(a), Some(b)) = (
                    h.nth_child(0).and_then(|c| c.as_bv()),
                    h.nth_child(1).and_then(|c| c.as_bv()),
                ) {
                    match (a.as_u64(), b.as_u64()) {
                        (None, Some(_)) => {
                            known.insert(a, b);
                        }
                        (Some(_), None) => {
                            known.insert(b, a);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn narrowed(scope: &Bindings, known: &HashMap<BV, BV>) -> Bindings {
        scope
            .iter()
            .map(|(name, value)| {
                let value = match value {
                    Value::Word(w) => Value::Word(known.get(w).unwrap_or(w).clone()),
                    Value::Unsigned(w, width) => {
                        Value::Unsigned(known.get(w).unwrap_or(w).clone(), *width)
                    }
                    Value::Record(ty, fields) => {
                        Value::Record(ty.clone(), Rc::new(narrowed(fields, known)))
                    }
                    Value::Truth(_)
                    | Value::SharedRecord(..)
                    | Value::Enum(..)
                    | Value::SharedEnum(..) => value.clone(),
                };
                (name.clone(), value)
            })
            .collect()
    }
    if known.is_empty() {
        scope.clone()
    } else {
        narrowed(scope, &known)
    }
}

pub(crate) fn word_arithmetic(op: BinOp, lhs: &BV, rhs: &BV) -> Option<BV> {
    Some(match op {
        BinOp::Add => lhs.bvadd(rhs),
        BinOp::Sub => lhs.bvsub(rhs),
        BinOp::Mul => lhs.bvmul(rhs),
        BinOp::Div | BinOp::Rem => {
            // Both executable operations truncate towards zero. Use only
            // divisors whose totality is independent of the dividend.
            let divisor = rhs.simplify();
            if divisor.as_u64()? == 0 || divisor == BV::from_i64(-1, rhs.get_size()) {
                return None;
            }
            if op == BinOp::Div {
                lhs.bvsdiv(&divisor)
            } else {
                lhs.bvsrem(&divisor)
            }
        }
        _ => return None,
    })
}

fn parameter(param: &FunctionParam) -> Option<(&str, &Type)> {
    let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind else {
        return None;
    };
    Some((binding_name(pattern)?, ty))
}

fn binding_name(pattern: &Pattern) -> Option<&str> {
    match &pattern.kind {
        PatternKind::Ident {
            name,
            by_ref: false,
            subpattern: None,
            ..
        } => Some(name.as_str()),
        _ => None,
    }
}

// If exact translation stops, inspect the rest of the judgment and its
// reachable helper bodies. An unsupported operand must not conceal word
// arithmetic from verification. Exhausting the inspection budget is inconclusive.
#[derive(Default)]
struct WordUse {
    found: bool,
    depth: usize,
    visited: usize,
    calls: BTreeSet<String>,
}

impl Visitor for WordUse {
    fn visit_expr(&mut self, expr: &Expr) {
        if self.found {
            return;
        }
        self.visited += 1;
        if self.visited >= MAX_NODES || self.depth >= MAX_DEPTH {
            self.found = true;
            return;
        }
        match &expr.kind {
            ExprKind::Binary { op, .. }
                if matches!(
                    op.category(),
                    BinOpCategory::Arithmetic | BinOpCategory::Bitwise
                ) =>
            {
                self.found = true
            }
            ExprKind::Binary {
                op: BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                ..
            }
            | ExprKind::Unary {
                op: UnOp::Neg | UnOp::BitNot,
                ..
            } => self.found = true,
            ExprKind::Forall { bindings, .. } | ExprKind::Exists { bindings, .. }
                if bindings.iter().any(|b| {
                    b.ty.as_ref()
                        .is_some_and(|t| matches!(t.kind, TypeKind::Int))
                }) =>
            {
                self.found = true
            }
            ExprKind::Call { func, .. } => {
                if let ExprKind::Path(path) = &func.kind {
                    if let Some(name) = path.as_ident() {
                        self.calls.insert(name.as_str().to_owned());
                    }
                }
            }
            _ => {}
        }
        self.depth += 1;
        walk_expr(self, expr);
        self.depth -= 1;
    }
}

fn needs_word_check(theorem: &TheoremDecl, conclusion: &Expr, module: Option<&Module>) -> bool {
    let mut uses = WordUse::default();
    uses.visit_expr(conclusion);
    for hyp in &theorem.requires {
        uses.visit_expr(hyp);
    }
    if let Some(module) = module {
        let mut visited = BTreeSet::new();
        while !uses.found {
            let Some(name) = uses.calls.pop_first() else {
                break;
            };
            if !visited.insert(name.clone()) {
                continue;
            }
            for item in &module.items {
                if let ItemKind::Function(f) = &item.kind {
                    if f.name.as_str() == name {
                        match f.body.as_ref() {
                            Some(FunctionBody::Expr(e)) => uses.visit_expr(e),
                            Some(FunctionBody::Block(b)) => uses.visit_block(b),
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    uses.found
}

/// Explicit type imports keyed by the spelling bound in the checked file.
/// The importer cannot supply declarations for unqualified types in a provider.
pub type MountedTypes<'a> = verum_common::Map<verum_common::Text, &'a verum_ast::TypeDecl>;

/// Explicit pure function imports keyed by the local spelling bound in the
/// checked file, paired with their declaring module so bodies resolve strictly
/// inside their own defining lexical scope.
pub type MountedFunctions<'a> =
    verum_common::Map<verum_common::Text, (&'a verum_ast::Module, &'a verum_ast::FunctionDecl)>;

fn plain_record(decl: &verum_ast::TypeDecl) -> bool {
    decl.generics.is_empty()
        && decl.attributes.is_empty()
        && decl.value_params.is_empty()
        && decl.resource_modifier.is_none()
        && decl.generic_where_clause.is_none()
        && decl.meta_where_clause.is_none()
}

struct Encoding<'a> {
    mounted: &'a MountedTypes<'a>,
    mounted_fns: &'a MountedFunctions<'a>,
    module: Option<&'a Module>,
    inputs: Bindings,
    calls: HashMap<(String, Bindings), Value>,
    has_words: bool,
    remaining: usize,
    stopped_at: Option<verum_ast::Span>,
    depth_exhausted: bool,
    // Input predicates are assumptions. Each corresponding check on a
    // newly constructed value or argument is an obligation instead.
    domain: List<Bool>,
    obligations: List<Bool>,
    local_judgment: bool,
    expanded_call: bool,
    complete: bool,
    requires_exact: bool,
}

impl Encoding<'_> {
    // Only inline comparisons of the implicit subject against signed
    // integer literals are accepted. In particular no caller binding,
    // uninterpreted predicate or imported alias may restrict the domain.
    fn refinement(&mut self, ty: &Type, value: &Value) -> Maybe<Bool> {
        let TypeKind::Refined { base, predicate } = &ty.kind else {
            return None;
        };
        if !matches!(base.kind, TypeKind::Int) || predicate.binding.is_some() {
            return None;
        }
        let Value::Word(word) = value else {
            return None;
        };
        let mut pending = List::new();
        pending.push(&predicate.expr);
        let mut bounds = List::new();
        while let Some(expr) = pending.pop() {
            self.remaining = self.remaining.checked_sub(1)?;
            let ExprKind::Binary { op, left, right } = &expr.kind else {
                return None;
            };
            if *op == BinOp::And {
                pending.push(left.as_ref());
                pending.push(right.as_ref());
                continue;
            }
            let ExprKind::Path(path) = &left.kind else {
                return None;
            };
            if path.as_ident()?.as_str() != "it" {
                return None;
            }
            let ExprKind::Literal(lit) = &right.kind else {
                return None;
            };
            let LiteralKind::Int(n) = &lit.kind else {
                return None;
            };
            if n.suffix.is_some() {
                return None;
            }
            let bound = BV::from_i64(i64::try_from(n.value).ok()?, i64::BITS);
            bounds.push(match op {
                BinOp::Lt => word.bvslt(&bound),
                BinOp::Le => word.bvsle(&bound),
                BinOp::Gt => word.bvsgt(&bound),
                BinOp::Ge => word.bvsge(&bound),
                BinOp::Eq => word.eq(&bound),
                BinOp::Ne => word.eq(&bound).not(),
                _ => return None,
            });
        }
        Some(Bool::and(bounds.as_slice()))
    }

    fn check_value(&mut self, value: &Value, ty: &Type) -> Maybe<()> {
        if matches!(ty.kind, TypeKind::Refined { .. }) {
            let bound = self.refinement(ty, value)?;
            self.obligations.push(bound);
        } else if !value.has_type(ty) {
            return None;
        }
        Some(())
    }

    fn construct(
        &mut self,
        head: &str,
        fields: &[verum_ast::expr::FieldInit],
        scope: &Bindings,
        depth: usize,
    ) -> Maybe<Value> {
        self.requires_exact = true;
        let mut found = self
            .module?
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Type(t) if t.name.as_str() == head => Some((item, t)),
                _ => None,
            });
        let (item, decl) = found.next()?;
        if !item.attributes.is_empty() || found.next().is_some() || !plain_record(decl) {
            return None;
        }
        let TypeDeclBody::Record(declared) = &decl.body else {
            return None;
        };
        if fields.is_empty() || fields.len() != declared.len() || fields.len() > self.remaining {
            return None;
        }
        let mut expected = BTreeMap::new();
        for field in declared {
            if !field.attributes.is_empty()
                || field.bit_spec.is_some()
                || field.default_value.is_some()
                || expected.insert(field.name.as_str(), &field.ty).is_some()
            {
                return None;
            }
        }
        let mut values = Bindings::new();
        for field in fields {
            if !field.attributes.is_empty() {
                return None;
            }
            let name = field.name.as_str();
            let ty = expected.remove(name)?;
            let value = match &field.value {
                Some(expr) => self.value(expr, scope, depth)?,
                None => scope.get(name)?.clone(),
            };
            value.scalar_ast()?;
            self.check_value(&value, ty)?;
            values.insert(name.to_owned(), value);
        }
        Some(Value::Record(head.to_owned(), Rc::new(values)))
    }

    fn input(&mut self, name: &str, ty: &Type, depth: usize) -> Option<Value> {
        if depth >= MAX_DEPTH {
            self.depth_exhausted = true;
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        let value = match &ty.kind {
            TypeKind::Int => {
                self.has_words = true;
                Value::Word(BV::fresh_const(name, i64::BITS))
            }
            TypeKind::Bool => Value::Truth(Bool::fresh_const(name)),
            TypeKind::Refined { .. } => {
                let value = Value::Word(BV::fresh_const(name, i64::BITS));
                let bound = self.refinement(ty, &value)?;
                self.domain.push(bound);
                self.has_words = true;
                value
            }
            TypeKind::Reference {
                mutable: false,
                inner,
            } => match self.input(name, inner, depth + 1)? {
                Value::Record(head, fields) => return Some(Value::SharedRecord(head, fields)),
                Value::Enum(head, tag) => return Some(Value::SharedEnum(head, tag)),
                _ => return None,
            },
            TypeKind::Path(path) => {
                if let Some(width) = Value::unsigned_type_width(ty) {
                    self.has_words = true;
                    let value = Value::Unsigned(BV::fresh_const(name, width), width);
                    self.inputs.insert(name.to_owned(), value.clone());
                    return Some(value);
                }
                let head = path.as_ident()?.as_str();
                let mut found = self
                    .module?
                    .items
                    .iter()
                    .filter_map(|item| match &item.kind {
                        ItemKind::Type(t) if t.name.as_str() == head => Some((item, t)),
                        _ => None,
                    });
                let local = match found.next() {
                    Some((item, t)) if item.attributes.is_empty() => Some(t),
                    Some(_) => return None,
                    None => None,
                };
                let decl = local.or_else(|| self.mounted.get_borrowed(head).copied())?;
                if found.next().is_some() {
                    return None;
                }
                // Unit-variant sum types (e.g. `EpistemicStatus`) encode exactly as
                // a bounded 32-bit tag in `[0, num_variants)`.
                if let TypeDeclBody::Variant(variants) = &decl.body
                    && decl.generics.is_empty()
                    && !variants.is_empty()
                    && variants.iter().all(|v| v.data.is_none())
                {
                    let tag = BV::fresh_const(name, 32);
                    let bound = tag.bvult(&BV::from_u64(variants.len() as u64, 32));
                    self.domain.push(bound);
                    self.has_words = true;
                    let value = Value::Enum(head.to_owned(), tag);
                    self.inputs.insert(name.to_owned(), value.clone());
                    return Some(value);
                }
                if !plain_record(decl) {
                    return None;
                }
                let TypeDeclBody::Record(fields) = &decl.body else {
                    return None;
                };
                let mut values = Bindings::new();
                for field in fields {
                    // Only scalar (or inline-refined Int) leaves are independent
                    // of the exporting scope; `self.refinement` strictly enforces
                    // literal-only integer bounds with no external names.
                    if !field.attributes.is_empty()
                        || field.bit_spec.is_some()
                        || field.default_value.is_some()
                        || (local.is_none()
                            && !matches!(
                                &field.ty.kind,
                                TypeKind::Int
                                    | TypeKind::Bool
                                    | TypeKind::Refined { .. }
                            ))
                    {
                        return None;
                    }
                    let field_name = field.name.as_str();
                    let value =
                        self.input(&format!("{name}.{field_name}"), &field.ty, depth + 1)?;
                    if values.insert(field_name.to_owned(), value).is_some() {
                        return None;
                    }
                }
                return Some(Value::Record(head.to_owned(), Rc::new(values)));
            }
            _ => return None,
        };
        self.inputs.insert(name.to_owned(), value.clone());
        Some(value)
    }

    fn binary(&mut self, op: BinOp, lhs: Value, rhs: Value) -> Option<Value> {
        let result = match (lhs, rhs) {
            (Value::Word(a), Value::Word(b)) => {
                // Only source Int reaches this branch. VBC masks the shift
                // count even when it is negative. Z3 shifts do not wrap it.
                match op {
                    BinOp::BitAnd => return Some(Value::Word(a.bvand(&b))),
                    BinOp::BitOr => return Some(Value::Word(a.bvor(&b))),
                    BinOp::BitXor => return Some(Value::Word(a.bvxor(&b))),
                    BinOp::Shl | BinOp::Shr => {
                        let count = b.bvand(&BV::from_u64(u64::from(i64::BITS - 1), i64::BITS));
                        return Some(Value::Word(if op == BinOp::Shl {
                            a.bvshl(&count)
                        } else {
                            a.bvashr(&count)
                        }));
                    }
                    BinOp::Eq => a.eq(&b),
                    BinOp::Ne => a.eq(&b).not(),
                    BinOp::Lt => a.bvslt(&b),
                    BinOp::Le => a.bvsle(&b),
                    BinOp::Gt => a.bvsgt(&b),
                    BinOp::Ge => a.bvsge(&b),
                    BinOp::Div | BinOp::Rem if b.simplify().as_u64().is_none() => {
                        // Neither division by zero nor MIN / -1 has a total
                        // signed source interpretation. Z3 defines both, so
                        // validating the divisor is part of the obligation.
                        let zero = BV::from_i64(0, i64::BITS);
                        let minus_one = BV::from_i64(-1, i64::BITS);
                        let min = BV::from_i64(i64::MIN, i64::BITS);
                        self.obligations.push(b.eq(&zero).not());
                        self.obligations
                            .push(Bool::and(&[a.eq(&min), b.eq(&minus_one)]).not());
                        return Some(Value::Word(if op == BinOp::Div {
                            a.bvsdiv(&b)
                        } else {
                            a.bvsrem(&b)
                        }));
                    }
                    _ => return word_arithmetic(op, &a, &b).map(Value::Word),
                }
            }
            (Value::Unsigned(a, wa), Value::Unsigned(b, wb)) if wa == wb => match op {
                BinOp::BitAnd => return Some(Value::Unsigned(a.bvand(&b), wa)),
                BinOp::BitOr => return Some(Value::Unsigned(a.bvor(&b), wa)),
                BinOp::BitXor => return Some(Value::Unsigned(a.bvxor(&b), wa)),
                BinOp::Eq => a.eq(&b),
                BinOp::Ne => a.eq(&b).not(),
                BinOp::Lt => a.bvult(&b),
                BinOp::Le => a.bvule(&b),
                BinOp::Gt => a.bvugt(&b),
                BinOp::Ge => a.bvuge(&b),
                _ => return None,
            },
            (Value::Truth(a), Value::Truth(b)) => match op {
                BinOp::Imply => a.implies(&b),
                BinOp::Iff | BinOp::Eq => a.iff(&b),
                BinOp::Ne => a.iff(&b).not(),
                _ => return None,
            },
            (Value::Enum(ta, a) | Value::SharedEnum(ta, a), Value::Enum(tb, b) | Value::SharedEnum(tb, b))
                if ta == tb =>
            {
                match op {
                    BinOp::Eq => a.eq(&b),
                    BinOp::Ne => a.eq(&b).not(),
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some(Value::Truth(result))
    }

    // Binary source chains form one ordered Boolean obligation. Visit their
    // leaves iteratively and preserve left-to-right short-circuit evaluation.
    fn logical(&mut self, op: BinOp, root: &Expr, scope: &Bindings, depth: usize) -> Option<Bool> {
        let mut pending = vec![root];
        let mut values = List::new();
        let mut reached = Bool::from_bool(true);
        let neutral = op == BinOp::And;
        while let Some(expr) = pending.pop() {
            if let ExprKind::Binary {
                op: nested,
                left,
                right,
            } = &expr.kind
                && *nested == op
            {
                self.remaining = self.remaining.checked_sub(1)?;
                pending.push(right);
                pending.push(left);
                continue;
            }
            let start = self.obligations.len();
            let value = self.value(expr, scope, depth)?.truth()?;
            for check in &mut self.obligations.as_mut_slice()[start..] {
                *check = reached.implies(&*check);
            }
            match value.as_bool() {
                Some(b) if b == neutral => continue,
                Some(_) if !self.complete => return Some(value),
                // An exact discharge must still translate the skipped tail.
                // If that fails, an opaque Boolean fallback cannot certify it.
                Some(_) => self.requires_exact = true,
                None => {}
            }
            let advance = if neutral { value.clone() } else { value.not() };
            reached = Bool::and(&[&reached, &advance]);
            values.push(value);
        }
        Some(if neutral {
            Bool::and(values.as_slice())
        } else {
            Bool::or(values.as_slice())
        })
    }

    fn exec_stmt(&mut self, stmt: &verum_ast::Stmt, locals: &mut Bindings, depth: usize) -> Option<()> {
        match &stmt.kind {
            StmtKind::Let {
                pattern,
                ty,
                value: Some(rhs),
            } => {
                let name = binding_name(pattern)?;
                let value = self.value(rhs, locals, depth)?;
                if ty.as_ref().is_some_and(|ty| !value.has_type(ty)) {
                    return None;
                }
                locals.insert(name.to_owned(), value);
                Some(())
            }
            // `assert(cond, ...);` inside a pure helper is a mandatory
            // well-definedness obligation on the caller's arguments.
            StmtKind::Expr { expr, .. }
                if matches!(
                    &expr.kind,
                    ExprKind::Call { func, args, .. }
                        if !args.is_empty()
                            && matches!(
                                &func.kind,
                                ExprKind::Path(p)
                                    if p.as_ident().is_some_and(|id| id.as_str() == "assert")
                            )
                ) =>
            {
                if let ExprKind::Call { args, .. } = &expr.kind {
                    let cond = self.value(&args[0], locals, depth)?.truth()?;
                    self.obligations.push(cond);
                }
                Some(())
            }
            StmtKind::Expr { expr, .. }
                if matches!(
                    &expr.kind,
                    ExprKind::Binary { op, .. } if op.is_assignment()
                ) =>
            {
                let ExprKind::Binary { op, left, right } = &expr.kind else {
                    return None;
                };
                let ExprKind::Path(path) = &left.kind else {
                    return None;
                };
                let name = path.as_ident()?.as_str();
                if !locals.contains_key(name) {
                    return None;
                }
                let rhs = self.value(right, locals, depth)?;
                let new_val = match op {
                    BinOp::Assign => rhs,
                    BinOp::AddAssign => self.binary(BinOp::Add, locals.get(name)?.clone(), rhs)?,
                    BinOp::SubAssign => self.binary(BinOp::Sub, locals.get(name)?.clone(), rhs)?,
                    BinOp::MulAssign => self.binary(BinOp::Mul, locals.get(name)?.clone(), rhs)?,
                    BinOp::BitAndAssign => self.binary(BinOp::BitAnd, locals.get(name)?.clone(), rhs)?,
                    BinOp::BitOrAssign => self.binary(BinOp::BitOr, locals.get(name)?.clone(), rhs)?,
                    BinOp::BitXorAssign => self.binary(BinOp::BitXor, locals.get(name)?.clone(), rhs)?,
                    BinOp::ShlAssign => self.binary(BinOp::Shl, locals.get(name)?.clone(), rhs)?,
                    BinOp::ShrAssign => self.binary(BinOp::Shr, locals.get(name)?.clone(), rhs)?,
                    _ => return None,
                };
                locals.insert(name.to_owned(), new_val);
                Some(())
            }
            StmtKind::Expr { expr, .. } if matches!(&expr.kind, ExprKind::If { .. }) => {
                let ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } = &expr.kind
                else {
                    return None;
                };
                let [ConditionKind::Expr(test)] = condition.conditions.as_slice() else {
                    return None;
                };
                let guard = self.value(test, locals, depth)?.truth()?;
                if let Some(taken) = guard.simplify().as_bool() {
                    if taken {
                        for s in &then_branch.stmts {
                            self.exec_stmt(s, locals, depth)?;
                        }
                    } else if let Some(el) = else_branch
                        && let ExprKind::Block(eb) = &el.kind
                    {
                        for s in &eb.stmts {
                            self.exec_stmt(s, locals, depth)?;
                        }
                    } else if else_branch.is_some() {
                        return None;
                    }
                    return Some(());
                }
                let mut yes_locals = locals.clone();
                let start = self.obligations.len();
                for s in &then_branch.stmts {
                    self.exec_stmt(s, &mut yes_locals, depth)?;
                }
                for check in &mut self.obligations.as_mut_slice()[start..] {
                    *check = guard.implies(&*check);
                }
                let mut no_locals = locals.clone();
                if let Some(el) = else_branch {
                    let ExprKind::Block(eb) = &el.kind else {
                        return None;
                    };
                    let start = self.obligations.len();
                    for s in &eb.stmts {
                        self.exec_stmt(s, &mut no_locals, depth)?;
                    }
                    for check in &mut self.obligations.as_mut_slice()[start..] {
                        *check = guard.not().implies(&*check);
                    }
                }
                for (k, orig) in locals.iter_mut() {
                    let y = yes_locals.get(k)?.clone();
                    let n = no_locals.get(k)?.clone();
                    if y != n {
                        *orig = Value::conditional(&guard, y, n)?;
                    } else {
                        *orig = y;
                    }
                }
                Some(())
            }
            StmtKind::Expr { expr, .. } if matches!(&expr.kind, ExprKind::While { .. }) => {
                let ExprKind::While {
                    condition, body, ..
                } = &expr.kind
                else {
                    return None;
                };
                for _ in 0..MAX_CONCRETE_WHILE_ITERS {
                    let cond_val = self.value(condition, locals, depth)?.truth()?.simplify();
                    match cond_val.as_bool() {
                        Some(false) => return Some(()),
                        Some(true) => {
                            for s in &body.stmts {
                                self.exec_stmt(s, locals, depth)?;
                            }
                        }
                        None => return None,
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn block(&mut self, block: &Block, scope: &Bindings, depth: usize) -> Option<Value> {
        if block.stmts.is_empty() {
            return self.value(block.expr.as_deref()?, scope, depth);
        }
        let mut locals = scope.clone();
        for stmt in &block.stmts {
            self.exec_stmt(stmt, &mut locals, depth)?;
        }
        self.value(block.expr.as_deref()?, &locals, depth)
    }

    fn lookup_unit_enum_variant(&mut self, type_name: &str, ctor_name: &str) -> Option<Value> {
        let mut found = self
            .module?
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Type(t) if t.name.as_str() == type_name => Some(t),
                _ => None,
            });
        let local = found.next();
        if found.next().is_some() {
            return None;
        }
        let decl = local.or_else(|| self.mounted.get_borrowed(type_name).copied())?;
        let TypeDeclBody::Variant(variants) = &decl.body else {
            return None;
        };
        if !decl.generics.is_empty() || !variants.iter().all(|v| v.data.is_none()) {
            return None;
        }
        let idx = variants.iter().position(|v| v.name.as_str() == ctor_name)?;
        self.has_words = true;
        Some(Value::Enum(type_name.to_owned(), BV::from_u64(idx as u64, 32)))
    }

    fn value(&mut self, expr: &Expr, scope: &Bindings, depth: usize) -> Option<Value> {
        let value = self.translate(expr, scope, depth);
        if value.is_none() && self.stopped_at.is_none() {
            self.stopped_at = Some(expr.span);
        }
        value
    }

    fn translate(&mut self, expr: &Expr, scope: &Bindings, depth: usize) -> Option<Value> {
        if depth >= MAX_DEPTH {
            self.depth_exhausted = true;
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        let next = depth + 1;
        match &expr.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Bool(b) => Some(Value::Truth(Bool::from_bool(*b))),
                LiteralKind::Int(n) => match n.suffix {
                    None => {
                        self.has_words = true;
                        Some(Value::Word(BV::from_i64(
                            i64::try_from(n.value).ok()?,
                            i64::BITS,
                        )))
                    }
                    Some(verum_ast::literal::IntSuffix::U8) => {
                        self.has_words = true;
                        Some(Value::Unsigned(
                            BV::from_u64(u64::from(u8::try_from(n.value).ok()?), 8),
                            8,
                        ))
                    }
                    Some(verum_ast::literal::IntSuffix::U16) => {
                        self.has_words = true;
                        Some(Value::Unsigned(
                            BV::from_u64(u64::from(u16::try_from(n.value).ok()?), 16),
                            16,
                        ))
                    }
                    Some(verum_ast::literal::IntSuffix::U32) => {
                        self.has_words = true;
                        Some(Value::Unsigned(
                            BV::from_u64(u64::from(u32::try_from(n.value).ok()?), 32),
                            32,
                        ))
                    }
                    Some(verum_ast::literal::IntSuffix::U64) => {
                        self.has_words = true;
                        Some(Value::Unsigned(
                            BV::from_u64(u64::try_from(n.value).ok()?, 64),
                            64,
                        ))
                    }
                    _ => None,
                },
                _ => None,
            },
            ExprKind::Path(path) => {
                if path.segments.len() == 1
                    && matches!(path.segments[0], verum_ast::PathSegment::SelfValue)
                {
                    return scope.get("self").cloned();
                }
                if let [
                    verum_ast::PathSegment::Name(owner),
                    verum_ast::PathSegment::Name(ctor),
                ] = path.segments.as_slice()
                {
                    return self.lookup_unit_enum_variant(owner.as_str(), ctor.as_str());
                }
                let ident = path.as_ident()?.as_str();
                if let Some(val) = scope.get(ident) {
                    return Some(val.clone());
                }
                // Resolve unique local module-level scalar constants (e.g. `HAMMING7_H1`).
                let mut found = self
                    .module?
                    .items
                    .iter()
                    .filter_map(|item| match &item.kind {
                        ItemKind::Const(c) if c.name.as_str() == ident => Some((item, c)),
                        _ => None,
                    });
                let (item, cdecl) = found.next()?;
                if found.next().is_some()
                    || !item.attributes.is_empty()
                    || !cdecl.generics.is_empty()
                {
                    return None;
                }
                let empty = Bindings::new();
                let val = self.value(&cdecl.value, &empty, next)?;
                val.has_type(&cdecl.ty).then_some(val)
            }
            ExprKind::Record {
                path,
                fields,
                base: None,
            } => self.construct(path.as_ident()?.as_str(), fields.as_slice(), scope, next),
            ExprKind::Field { expr, field } => {
                if let ExprKind::Path(p) = &expr.kind
                    && let Some(owner) = p.as_ident()
                    && !scope.contains_key(owner.as_str())
                {
                    if matches!(owner.as_str(), "Int" | "Int64" | "I64") {
                        match field.as_str() {
                            "MAX" => {
                                self.has_words = true;
                                return Some(Value::Word(BV::from_i64(i64::MAX, i64::BITS)));
                            }
                            "MIN" => {
                                self.has_words = true;
                                return Some(Value::Word(BV::from_i64(i64::MIN, i64::BITS)));
                            }
                            _ => {}
                        }
                    }
                    if let Some(ev) = self.lookup_unit_enum_variant(owner.as_str(), field.as_str())
                    {
                        return Some(ev);
                    }
                }
                let (Value::Record(_, fields) | Value::SharedRecord(_, fields)) =
                    self.value(expr, scope, next)?
                else {
                    return None;
                };
                fields.get(field.as_str()).cloned()
            }
            ExprKind::Match { expr, arms } => {
                let subj = self.value(expr, scope, next)?;
                let (enum_ty, tag_bv) = match &subj {
                    Value::Enum(ty, bv) | Value::SharedEnum(ty, bv) => (ty.clone(), bv.clone()),
                    _ => return None,
                };
                let mut chain: Option<Value> = None;
                for arm in arms.iter().rev() {
                    if arm.guard.is_some() || arm.with_clause.is_some() {
                        return None;
                    }
                    let arm_val = self.value(&arm.body, scope, next)?;
                    match &arm.pattern.kind {
                        PatternKind::Wildcard => {
                            chain = Some(arm_val);
                        }
                        PatternKind::Variant { path, data: None } => {
                            let ctor_name = match path.segments.as_slice() {
                                [
                                    verum_ast::PathSegment::Name(owner),
                                    verum_ast::PathSegment::Name(ctor),
                                ] if owner.as_str() == enum_ty => ctor.as_str(),
                                [verum_ast::PathSegment::Name(ctor)] => ctor.as_str(),
                                _ => return None,
                            };
                            let Value::Enum(_, expected_bv) =
                                self.lookup_unit_enum_variant(&enum_ty, ctor_name)?
                            else {
                                return None;
                            };
                            chain = match chain {
                                None => Some(arm_val),
                                Some(fallback) => {
                                    let cond = tag_bv.eq(&expected_bv);
                                    Some(Value::conditional(&cond, arm_val, fallback)?)
                                }
                            };
                        }
                        _ => return None,
                    }
                }
                chain
            }
            ExprKind::Paren(x) => self.value(x, scope, next),
            ExprKind::Block(block) => self.block(block, scope, next),
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                ..
            } => self.logical(*op, expr, scope, next).map(Value::Truth),
            ExprKind::Binary { op, left, right } => {
                let lhs = self.value(left, scope, next)?;
                let rhs = self.value(right, scope, next)?;
                self.binary(*op, lhs, rhs)
            }
            ExprKind::Unary { op, expr } => match (op, self.value(expr, scope, next)?) {
                (UnOp::Ref, Value::Record(name, fields)) => Some(Value::SharedRecord(name, fields)),
                (UnOp::Ref, Value::Enum(name, tag)) => Some(Value::SharedEnum(name, tag)),
                (UnOp::Deref, Value::SharedEnum(name, tag)) => Some(Value::Enum(name, tag)),
                (UnOp::Neg, Value::Word(x)) => Some(Value::Word(x.bvneg())),
                (UnOp::BitNot, Value::Word(x)) => Some(Value::Word(x.bvnot())),
                (UnOp::Not, Value::Truth(x)) => Some(Value::Truth(x.not())),
                _ => None,
            },
            ExprKind::Forall { bindings, body } | ExprKind::Exists { bindings, body } => {
                self.local_judgment = false;
                let mut locals = scope.clone();
                let mut bounds = Vec::new();
                for binding in bindings {
                    if binding.domain.is_some() || binding.guard.is_some() {
                        return None;
                    }
                    let name = binding_name(&binding.pattern)?;
                    let variable = match &binding.ty.as_ref()?.kind {
                        TypeKind::Int => {
                            self.has_words = true;
                            Value::Word(BV::fresh_const(name, i64::BITS))
                        }
                        TypeKind::Bool => Value::Truth(Bool::fresh_const(name)),
                        _ => return None,
                    };
                    locals.insert(name.to_owned(), variable.clone());
                    bounds.push(variable);
                }
                let pred = self.value(body, &locals, next)?.truth()?;
                let refs = bounds
                    .iter()
                    .map(Value::scalar_ast)
                    .collect::<Option<Vec<_>>>()?;
                Some(Value::Truth(
                    if matches!(expr.kind, ExprKind::Forall { .. }) {
                        ast::forall_const(&refs, &[], &pred)
                    } else {
                        ast::exists_const(&refs, &[], &pred)
                    },
                ))
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let [ConditionKind::Expr(test)] = condition.conditions.as_slice() else {
                    return None;
                };
                let guard = self.value(test, scope, next)?.truth()?;
                if let Some(taken) = guard.simplify().as_bool() {
                    if !self.complete {
                        return if taken {
                            self.block(then_branch, scope, next)
                        } else {
                            self.value(else_branch.as_deref()?, scope, next)
                        };
                    }
                    self.requires_exact = true;
                }
                let start = self.obligations.len();
                let yes = self.block(then_branch, scope, next)?;
                for check in &mut self.obligations.as_mut_slice()[start..] {
                    *check = guard.implies(&*check);
                }
                let start = self.obligations.len();
                let no = self.value(else_branch.as_deref()?, scope, next)?;
                for check in &mut self.obligations.as_mut_slice()[start..] {
                    *check = guard.not().implies(&*check);
                }
                Value::conditional(&guard, yes, no)
            }
            ExprKind::Call {
                func,
                type_args,
                args,
            } if type_args.is_empty() => {
                let ExprKind::Path(path) = &func.kind else {
                    return None;
                };
                let name = path.as_ident()?.as_str();
                if scope.contains_key(name) {
                    return None;
                }
                let mut found = self
                    .module?
                    .items
                    .iter()
                    .filter_map(|item| match &item.kind {
                        ItemKind::Function(f) if f.name.as_str() == name => Some((item, f)),
                        _ => None,
                    });
                let (item_attrs, f, callee_module): (&[verum_ast::attr::Attribute], &verum_ast::FunctionDecl, Option<&verum_ast::Module>) =
                    if let Some((item, f)) = found.next() {
                        if found.next().is_some() {
                            return None;
                        }
                        (item.attributes.as_slice(), f, self.module)
                    } else if let Some((owner_mod, f)) = self.mounted_fns.get_borrowed(name) {
                        (&[], *f, Some(*owner_mod))
                    } else {
                        return None;
                    };
                if expr.resolved_call_target.is_some()
                    || !f.generics.is_empty()
                    || f.is_meta
                    || f.is_async
                    || f.is_generator
                    || f.is_cofix
                    || f.is_unsafe
                    || f.is_variadic
                    || f.extern_abi.is_some()
                    || f.std_attr.is_some()
                    || !f.contexts.is_empty()
                    || f.throws_clause.is_some()
                    || !f.requires.is_empty()
                    || f.generic_where_clause.is_some()
                    || f.meta_where_clause.is_some()
                    || f.params.len() != args.len()
                {
                    return None;
                }
                // Exact total-bitvector semantics for bodyless `@intrinsic("llvm.ctpop.i64")`.
                if f.body.is_none() {
                    let is_ctpop_i64 = item_attrs
                        .iter()
                        .chain(f.attributes.iter())
                        .any(|attr| {
                            attr.name.as_str() == "intrinsic"
                                && attr.args.as_ref().is_some_and(|a| {
                                    a.len() == 1
                                        && matches!(
                                            &a[0].kind,
                                            ExprKind::Literal(lit)
                                                if matches!(
                                                    &lit.kind,
                                                    LiteralKind::Text(
                                                        verum_ast::literal::StringLit::Regular(s)
                                                    ) if s.as_str() == "llvm.ctpop.i64"
                                                )
                                        )
                                })
                        });
                    if is_ctpop_i64
                        && args.len() == 1
                        && f.return_type
                            .as_ref()
                            .is_some_and(|rt| Value::unsigned_type_width(rt) == Some(32))
                    {
                        let Value::Unsigned(x, 64) = self.value(&args[0], scope, next)? else {
                            return None;
                        };
                        let mut acc = BV::from_u64(0, 32);
                        for bit in 0..64u32 {
                            acc = acc.bvadd(&x.extract(bit, bit).zero_ext(31));
                        }
                        self.has_words = true;
                        self.expanded_call = true;
                        return Some(Value::Unsigned(acc, 32));
                    }
                    return None;
                }
                if !item_attrs.is_empty() || !f.attributes.is_empty() {
                    return None;
                }
                let mut locals = Bindings::new();
                for (param, arg) in f.params.iter().zip(args) {
                    let (name, ty) = parameter(param)?;
                    if !param.attributes.is_empty()
                        || !matches!(
                            param.kind,
                            FunctionParamKind::Regular {
                                default_value: None,
                                ..
                            }
                        )
                    {
                        return None;
                    }
                    let value = self.value(arg, scope, next)?;
                    self.check_value(&value, ty)?;
                    if locals.insert(name.to_owned(), value).is_some() {
                        return None;
                    }
                }
                // The admitted helper fragment is deterministic and has no effects
                // on caller storage. Symbolic arguments include record field values.
                let key = (name.to_owned(), locals);
                if let Some(result) = self.calls.get(&key) {
                    return Some(result.clone());
                }
                let before = self.obligations.len();
                let saved_module = self.module;
                self.module = callee_module;
                let result = match f.body.as_ref() {
                    Some(FunctionBody::Expr(e)) => self.value(e, &key.1, next),
                    Some(FunctionBody::Block(b)) => self.block(b, &key.1, next),
                    _ => None,
                };
                self.module = saved_module;
                let result = result?;
                if matches!(result, Value::SharedRecord(..) | Value::SharedEnum(..)) {
                    return None;
                }
                self.check_value(&result, f.return_type.as_ref()?)?;
                self.expanded_call = true;
                // Reusing a result across branches must not forget the field
                // checks from the original branch. Only unconditional values
                // without body obligations may be reused.
                if self.obligations.len() == before {
                    self.calls.insert(key, result.clone());
                }
                Some(result)
            }
            ExprKind::MethodCall {
                receiver,
                method,
                type_args,
                args,
            } if type_args.is_empty() => {
                let recv_val = self.value(receiver, scope, next)?;
                let (record_name, self_ref_val, self_own_val) = match &recv_val {
                    Value::Record(n, f) | Value::SharedRecord(n, f) => (
                        n.clone(),
                        Value::SharedRecord(n.clone(), f.clone()),
                        Value::Record(n.clone(), f.clone()),
                    ),
                    Value::Enum(n, t) | Value::SharedEnum(n, t) => (
                        n.clone(),
                        Value::SharedEnum(n.clone(), t.clone()),
                        Value::Enum(n.clone(), t.clone()),
                    ),
                    _ => return None,
                };
                let method_name = method.as_str();
                // Locate the unique matching non-generic impl method for `record_name`.
                let mut matches = Vec::new();
                for item in &self.module?.items {
                    let ItemKind::Impl(imp) = &item.kind else {
                        continue;
                    };
                    if !imp.generics.is_empty()
                        || imp.generic_where_clause.is_some()
                        || imp.meta_where_clause.is_some()
                    {
                        continue;
                    }
                    let target_ty = match &imp.kind {
                        verum_ast::decl::ImplKind::Inherent(ty) => ty,
                        verum_ast::decl::ImplKind::Protocol { for_type, .. } => for_type,
                    };
                    let matches_target = matches!(
                        &target_ty.kind,
                        TypeKind::Path(p) if p.as_ident().is_some_and(|id| id.as_str() == record_name)
                    );
                    if !matches_target {
                        continue;
                    }
                    for ii in &imp.items {
                        if let verum_ast::decl::ImplItemKind::Function(f) = &ii.kind
                            && f.name.as_str() == method_name
                        {
                            matches.push(f);
                        }
                    }
                }
                if matches.len() != 1 {
                    return None;
                }
                let f = matches[0];
                if !f.generics.is_empty()
                    || !f.attributes.is_empty()
                    || f.is_meta
                    || f.is_async
                    || f.is_generator
                    || f.is_cofix
                    || f.is_unsafe
                    || f.is_variadic
                    || f.extern_abi.is_some()
                    || f.std_attr.is_some()
                    || !f.contexts.is_empty()
                    || f.throws_clause.is_some()
                    || !f.requires.is_empty()
                    || !f.ensures.is_empty()
                    || f.generic_where_clause.is_some()
                    || f.meta_where_clause.is_some()
                {
                    return None;
                }
                let (self_param, rest_params) = f.params.split_first()?;
                let self_val = match &self_param.kind {
                    FunctionParamKind::SelfRef
                    | FunctionParamKind::SelfRefChecked
                    | FunctionParamKind::SelfRefUnsafe => self_ref_val,
                    FunctionParamKind::SelfValue => self_own_val,
                    _ => return None,
                };
                if rest_params.len() != args.len() {
                    return None;
                }
                let mut locals = Bindings::new();
                locals.insert("self".to_owned(), self_val);
                for (param, arg) in rest_params.iter().zip(args) {
                    let (pname, pty) = parameter(param)?;
                    if !param.attributes.is_empty()
                        || !matches!(
                            param.kind,
                            FunctionParamKind::Regular {
                                default_value: None,
                                ..
                            }
                        )
                    {
                        return None;
                    }
                    let val = self.value(arg, scope, next)?;
                    if !val.has_type_with_self(pty, Some(record_name.as_str())) {
                        return None;
                    }
                    if locals.insert(pname.to_owned(), val).is_some() {
                        return None;
                    }
                }
                let result = match f.body.as_ref()? {
                    FunctionBody::Expr(e) => self.value(e, &locals, next)?,
                    FunctionBody::Block(b) => self.block(b, &locals, next)?,
                    _ => return None,
                };
                if matches!(result, Value::SharedRecord(..) | Value::SharedEnum(..)) {
                    return None;
                }
                if !result.has_type_with_self(f.return_type.as_ref()?, Some(record_name.as_str())) {
                    return None;
                }
                self.expanded_call = true;
                Some(result)
            }
            _ => None,
        }
    }
}

/// Only a model of the exact source judgment is a source counterexample.
#[derive(Debug, thiserror::Error)]
pub enum Refutation {
    #[error("{0}")]
    Counterexample(verum_common::Text),
    #[error("{0}")]
    Inconclusive(verum_common::Text),
    #[error("signed-word verification inconclusive: {0}")]
    Stopped(SolverStop),
}

/// Check the negated judgment only when all source inputs, hypotheses, calls
/// and the conclusion admit an exact total-word translation. No uninterpreted
/// fallback, tactic hint or reflected integer axiom participates in this query.
pub fn refute(
    ctx: &Context,
    theorem: &TheoremDecl,
    conclusion: &Expr,
    module: Option<&Module>,
    mounted: &MountedTypes<'_>,
) -> verum_common::Maybe<Refutation> {
    let empty_fns = MountedFunctions::new();
    check_source(ctx, None, theorem, conclusion, module, mounted, &empty_fns).err()
}

pub fn refute_with_functions(
    ctx: &Context,
    theorem: &TheoremDecl,
    conclusion: &Expr,
    module: Option<&Module>,
    mounted: &MountedTypes<'_>,
    mounted_fns: &MountedFunctions<'_>,
) -> verum_common::Maybe<Refutation> {
    check_source(ctx, None, theorem, conclusion, module, mounted, mounted_fns).err()
}

/// Outcome of checking an unhinted automatic tactic against a source judgment.
/// The ordinary refutation API cannot produce this kind of evidence.
pub enum AutoCheck {
    NeedsTactic,
    ExactLocalDischarge,
}

/// Only a complete source translation can close the tactic.
/// A successful guard check on any other judgment still needs proof search.
pub fn check_auto(
    ctx: &Context,
    statistics: &Context,
    theorem: &TheoremDecl,
    module: Option<&Module>,
    mounted: &MountedTypes<'_>,
) -> Result<AutoCheck, Refutation> {
    let empty_fns = MountedFunctions::new();
    check_source(
        ctx,
        Some(statistics),
        theorem,
        &theorem.proposition,
        module,
        mounted,
        &empty_fns,
    )
}

pub fn check_auto_with_functions(
    ctx: &Context,
    statistics: &Context,
    theorem: &TheoremDecl,
    module: Option<&Module>,
    mounted: &MountedTypes<'_>,
    mounted_fns: &MountedFunctions<'_>,
) -> Result<AutoCheck, Refutation> {
    check_source(
        ctx,
        Some(statistics),
        theorem,
        &theorem.proposition,
        module,
        mounted,
        mounted_fns,
    )
}

fn check_source(
    ctx: &Context,
    statistics: Maybe<&Context>,
    theorem: &TheoremDecl,
    conclusion: &Expr,
    module: Option<&Module>,
    mounted: &MountedTypes<'_>,
    mounted_fns: &MountedFunctions<'_>,
) -> Result<AutoCheck, Refutation> {
    let start = std::time::Instant::now();
    let incomplete = |enc: &Encoding<'_>| {
        if (enc.complete && enc.requires_exact)
            || needs_word_check(theorem, conclusion, module)
            || !enc.obligations.is_empty()
            || !enc.domain.is_empty()
        {
            let reason = if enc.remaining == 0 {
                "expression budget exhausted"
            } else if enc.depth_exhausted {
                "expression depth exhausted"
            } else {
                "source operation or type has no exact total-word translation"
            };
            Err(Refutation::Inconclusive(
                match enc.stopped_at {
                    Some(span) => {
                        format!("signed-word verification inconclusive: {reason} at {span}")
                    }
                    None => format!("signed-word verification inconclusive: {reason}"),
                }
                .into(),
            ))
        } else {
            Ok(AutoCheck::NeedsTactic)
        }
    };
    let mut enc = Encoding {
        module,
        mounted,
        mounted_fns,
        inputs: Bindings::new(),
        calls: HashMap::new(),
        has_words: false,
        remaining: MAX_NODES,
        stopped_at: None,
        depth_exhausted: false,
        local_judgment: theorem.return_type.is_none()
            && theorem.params.iter().all(|p| {
                p.attributes.is_empty()
                    && matches!(
                        p.kind,
                        FunctionParamKind::Regular {
                            default_value: None,
                            ..
                        }
                    )
            }),
        domain: List::new(),
        obligations: List::new(),
        expanded_call: false,
        complete: statistics.is_some(),
        requires_exact: false,
    };
    if !theorem.generics.is_empty()
        || theorem.generic_where_clause.is_some()
        || theorem.meta_where_clause.is_some()
    {
        return incomplete(&enc);
    }
    let mut scope = Bindings::new();
    for param in &theorem.params {
        let Some((name, ty)) = parameter(param) else {
            return incomplete(&enc);
        };
        let Some(value) = enc.input(name, ty, 0) else {
            return incomplete(&enc);
        };
        if scope.insert(name.to_owned(), value).is_some() {
            return incomplete(&enc);
        }
    }
    let judgment = (|| {
        let hypotheses = theorem
            .requires
            .iter()
            .map(|req| enc.value(req, &scope, 0)?.truth())
            .collect::<Option<Vec<_>>>()?;
        // A premise cannot justify its own well-definedness. Separate the
        // checks performed while evaluating it from those of the conclusion.
        let premise_checks = std::mem::take(&mut enc.obligations);
        let mut goal = conclusion;
        while let ExprKind::Binary {
            op: BinOp::Imply,
            left,
            right,
        } = &goal.kind
        {
            if !theorem
                .requires
                .iter()
                .any(|req| req.span == left.span && req == left.as_ref())
            {
                break;
            }
            goal = right;
        }
        let local = specialize(&scope, &hypotheses);
        Some((
            hypotheses,
            premise_checks,
            enc.value(goal, &local, 0)?.truth()?,
        ))
    })();
    let Some((hypotheses, premise_checks, goal)) = judgment else {
        return incomplete(&enc);
    };
    let auto = statistics.is_some() && enc.local_judgment && (enc.expanded_call || enc.has_words);
    if !enc.has_words && !auto && enc.obligations.is_empty() && premise_checks.is_empty() {
        return Ok(AutoCheck::NeedsTactic);
    }
    let solver = ctx.solver().map_err(|error| {
        Refutation::Stopped(SolverStop::Unknown(
            format!("Z3 parameters: {error}").into(),
        ))
    })?;
    for hyp in &enc.domain {
        solver.assert(hyp);
    }
    let theory = if enc.has_words {
        crate::routing_stats::TheoryClass::BitVectors
    } else {
        crate::routing_stats::TheoryClass::Propositional
    };
    let check = || -> Result<z3::SatResult, Refutation> {
        // Domain and conclusion share the tactic's original wall-time budget.
        if let Some(limit) = ctx.config().timeout {
            let left = limit.saturating_sub(start.elapsed()).as_millis();
            if left == 0 {
                return Err(Refutation::Stopped(SolverStop::Timeout));
            }
            let mut params = z3::Params::new();
            params.set_u32("timeout", left.min(u128::from(u32::MAX)) as u32);
            solver.set_params(&params).map_err(|error| Refutation::Stopped(SolverStop::Unknown(format!("Z3 parameters: {error}").into())))?;
        }
        if crate::solver_diagnostics::dump_smt_dir().is_some()
            || crate::solver_diagnostics::protocol_enabled()
        {
            let query = solver.to_smt2();
            crate::solver_diagnostics::dump_smt_query("source-words", &query);
            crate::solver_diagnostics::log_send(&query);
        }
        let verdict = statistics.unwrap_or(ctx).check_theory(&solver, theory);
        crate::solver_diagnostics::log_recv(match verdict {
            z3::SatResult::Sat => "sat",
            z3::SatResult::Unsat => "unsat",
            z3::SatResult::Unknown => "unknown",
        });
        if verdict == z3::SatResult::Unknown {
            return Err(Refutation::Stopped(SolverStop::from_z3(
                solver.get_reason_unknown().as_deref(),
            )));
        }
        Ok(verdict)
    };
    if !premise_checks.is_empty() {
        solver.push();
        solver.assert(Bool::and(premise_checks.as_slice()).not());
        if check()? != z3::SatResult::Unsat {
            return Err(Refutation::Inconclusive(
                "a source premise may be undefined on the declared input domain".into(),
            ));
        }
        solver.pop(1).map_err(|error| Refutation::Stopped(SolverStop::Unknown(format!("Z3 scope restoration: {error}").into())))?;
    }
    for hyp in &hypotheses {
        solver.assert(hyp);
    }
    if auto && (!enc.domain.is_empty() || !hypotheses.is_empty()) && check()? != z3::SatResult::Sat
    {
        return Err(Refutation::Inconclusive(
            "source theorem has no admissible inputs under its refinements and premises".into(),
        ));
    }
    let obligations = Bool::and(enc.obligations.as_slice());
    solver.assert(Bool::and(&[&obligations, &goal]).not());
    match check()? {
        z3::SatResult::Unsat if auto => Ok(AutoCheck::ExactLocalDischarge),
        z3::SatResult::Unsat => Ok(AutoCheck::NeedsTactic),
        z3::SatResult::Unknown => unreachable!("solver stops are propagated by check"),
        z3::SatResult::Sat => {
            let model = solver.get_model();
            if !enc.obligations.is_empty()
                && model
                    .as_ref()
                    .and_then(|m| m.eval(&obligations, true))
                    .and_then(|v| v.as_bool())
                    != Some(true)
            {
                return Err(Refutation::Inconclusive(
                    "a source operation may be undefined or violate a declared refinement".into(),
                ));
            }
            let inputs = enc
                .inputs
                .iter()
                .filter_map(|(name, value)| {
                    let model = model.as_ref()?;
                    let text = match value {
                        Value::Word(w) => (model.eval(w, true)?.as_u64()? as i64).to_string(),
                        Value::Unsigned(w, _) => model.eval(w, true)?.as_u64()?.to_string(),
                        Value::Truth(b) => model.eval(b, true)?.as_bool()?.to_string(),
                        Value::Record(..)
                        | Value::SharedRecord(..)
                        | Value::Enum(..)
                        | Value::SharedEnum(..) => return None,
                    };
                    Some(format!("{name} = {text}"))
                })
                .collect::<Vec<_>>()
                .join(", ");
            Err(Refutation::Counterexample(
                format!(
                    "counterexample in signed {}-bit source arithmetic ({inputs})",
                    i64::BITS
                )
                .into(),
            ))
        }
    }
}
