//! Capture-avoiding substitution shared by formulas and terms.
//!
//! Bindings extend only over the body of a let. A single iterative traversal
//! handles both trees because Ite embeds formulas and formulas embed terms.
//! Child visits use reverse order so a parent can pop children in source order.
use super::{Formula as F, GENERATED_SYMBOL_PREFIX, SmtExpr as E, Variable};
use smallvec::SmallVec;
use verum_common::{Heap, List, Map, Maybe, Set};

#[derive(Clone, Copy)]
enum Node<'a> {
    Term(&'a E),
    Prop(&'a F),
}

enum Event<'a> {
    Visit(Node<'a>),
    Bind(&'a [Variable]),
    Unbind(&'a [Variable]),
    Emit(Node<'a>),
}

use Event::{Bind, Emit, Unbind, Visit};
use Node::{Prop, Term};

#[inline]
fn walk<'a, const INLINE_TERMS: bool>(root: Node<'a>) -> impl Iterator<Item = Event<'a>> {
    let mut stack = SmallVec::<[Event<'a>; 8]>::new();
    stack.push(Visit(root));
    std::iter::from_fn(move || {
        loop {
            let event = stack.pop()?;
            let Visit(node) = event else {
                return Some(event);
            };
            // The body must be emitted with its binder still active. A let
            // initializer is evaluated before the binder comes into scope.
            let scope = match node {
                Term(E::Let(v, value, body)) => {
                    Some((std::slice::from_ref(v), Some(value.as_ref()), Term(body)))
                }
                Prop(F::Let(v, value, body)) => {
                    Some((std::slice::from_ref(v), Some(value.as_ref()), Prop(body)))
                }
                Prop(F::Forall(vars, body) | F::Exists(vars, body)) => {
                    Some((vars.as_slice(), None, Prop(body)))
                }
                Term(
                    E::Var(_)
                    | E::IntConst(_)
                    | E::BoolConst(_)
                    | E::RealConst(_)
                    | E::BitVecConst(..),
                )
                | Prop(F::True | F::False | F::Var(_)) => return Some(Emit(node)),
                _ => None,
            };
            if let Some((vars, value, body)) = scope {
                stack.push(Unbind(vars));
                stack.push(Emit(node));
                stack.push(Visit(body));
                stack.push(Bind(vars));
                if let Some(value) = value {
                    stack.push(Visit(Term(value)));
                }
                continue;
            }

            stack.push(Emit(node));
            // In the output pass, consume atomic terms directly when their
            // parent is emitted. Let values always need a separate visit
            // because their scope differs from that of their parent.
            let push_term = |work: &mut SmallVec<[Event<'a>; 8]>, child: &'a E| {
                if !INLINE_TERMS
                    || !matches!(
                        child,
                        E::Var(_)
                            | E::IntConst(_)
                            | E::RealConst(_)
                            | E::BoolConst(_)
                            | E::BitVecConst(..)
                    )
                {
                    work.push(Visit(Term(child)));
                }
            };
            match node {
                Term(E::BinOp(_, a, b) | E::Select(a, b))
                | Prop(
                    F::Eq(a, b)
                    | F::Ne(a, b)
                    | F::Lt(a, b)
                    | F::Le(a, b)
                    | F::Gt(a, b)
                    | F::Ge(a, b),
                ) => {
                    push_term(&mut stack, a);
                    push_term(&mut stack, b);
                }
                Term(E::Store(a, b, c)) => {
                    push_term(&mut stack, a);
                    push_term(&mut stack, b);
                    push_term(&mut stack, c);
                }
                Term(E::Ite(p, a, b)) => {
                    stack.push(Visit(Prop(p)));
                    push_term(&mut stack, a);
                    push_term(&mut stack, b);
                }
                Term(E::UnOp(_, e)) => push_term(&mut stack, e),
                Term(E::Apply(_, args)) | Prop(F::Predicate(_, args)) => {
                    stack.reserve(args.len());
                    for arg in args.iter() {
                        push_term(&mut stack, arg);
                    }
                }
                Prop(F::Not(f) | F::Labeled(_, f)) => stack.push(Visit(Prop(f))),
                Prop(F::Implies(a, b) | F::Iff(a, b)) => {
                    stack.push(Visit(Prop(a)));
                    stack.push(Visit(Prop(b)));
                }
                Prop(F::And(fs) | F::Or(fs)) => {
                    stack.reserve(fs.len());
                    for f in fs.iter() {
                        stack.push(Visit(Prop(f)));
                    }
                }
                Term(
                    E::Var(_)
                    | E::IntConst(_)
                    | E::BoolConst(_)
                    | E::RealConst(_)
                    | E::BitVecConst(..),
                )
                | Prop(F::True | F::False | F::Var(_))
                | Term(E::Let(..))
                | Prop(F::Forall(..) | F::Exists(..) | F::Let(..)) => {
                    unreachable!()
                }
            }
        }
    })
}

#[derive(Default)]
struct Plan<'a> {
    free: Set<&'a Variable>,
    occupied: Set<&'a str>,
    affected: List<bool>,
    next: usize,
}

impl<'a> Plan<'a> {
    fn reserve(&mut self, v: &'a Variable) {
        if v.name.starts_with(GENERATED_SYMBOL_PREFIX) {
            self.occupied.insert(v.name.as_str());
        }
    }

    fn fresh(&mut self, old: &Variable) -> Variable {
        loop {
            let id = self.next;
            self.next += 1;
            let mut v = Variable::new(format!("{GENERATED_SYMBOL_PREFIX}alpha!{id}"));
            if !self.occupied.contains(&v.name.as_str()) {
                v.ty = old.ty.clone();
                return v;
            }
        }
    }

    // One pass over each input. A scope needs renaming only if it
    // contains at least one substitution site. Never rescan a subtree
    // for each binder, even when the same name is shadowed repeatedly.
    fn new(root: Node<'a>, target: &Variable, value: &'a E) -> Self {
        let mut plan = Self::default();
        let mut bound = Map::<&Variable, usize>::new();
        for event in walk::<false>(Term(value)) {
            match event {
                Bind(vars) => {
                    for var in vars {
                        *bound.entry(var).or_default() += 1;
                    }
                }
                Unbind(vars) => {
                    for var in vars {
                        *bound.get_mut(&var).unwrap() -= 1;
                    }
                }
                Emit(Term(E::Var(v)) | Prop(F::Var(v)))
                    if bound.get(&v).copied().unwrap_or(0) == 0 =>
                {
                    plan.free.insert(v);
                    plan.reserve(v);
                }
                _ => {}
            }
        }
        if plan.free.is_empty() {
            return plan;
        }
        let mut scopes = List::new();
        let mut hits = 0;
        let mut masked = 0;
        for event in walk::<false>(root) {
            match event {
                Bind(vars) => {
                    scopes.push((plan.affected.len(), hits));
                    plan.affected.push(false);
                    masked += usize::from(vars.contains(target));
                    for var in vars {
                        plan.reserve(var);
                    }
                }
                Unbind(vars) => {
                    let (id, start) = scopes.pop().unwrap();
                    plan.affected[id] = hits != start;
                    masked -= usize::from(vars.contains(target));
                }
                Emit(Term(E::Var(v)) | Prop(F::Var(v))) => {
                    if masked == 0 && v == target {
                        hits += 1;
                    }
                    plan.reserve(v);
                }
                _ => {}
            }
        }
        plan
    }
}

#[derive(Default)]
struct Output {
    terms: SmallVec<[E; 4]>,
    formulas: SmallVec<[F; 2]>,
}

fn rebuild(root: Node<'_>, subst: Maybe<(&Variable, &E)>) -> Output {
    let mut plan = Plan::default();
    let mut planned = false;
    let mut scopes = Map::<&Variable, Variable>::new();
    let mut restore = List::new();
    let mut index = 0;
    let mut masked = 0;
    let mut out = Output::default();
    for event in walk::<true>(root) {
        let renamed = |v: &Variable| match if scopes.is_empty() {
            None
        } else {
            scopes.get(&v)
        } {
            Some(to) if to != v => Variable {
                ty: v.ty.clone().or_else(|| to.ty.clone()),
                ..to.clone()
            },
            _ => v.clone(),
        };
        let replacement = |v: &Variable| {
            subst.and_then(|(target, value)| (target == v && masked == 0).then_some(value))
        };
        let mut take = |e: &E| match e {
            E::Var(v) => replacement(v)
                .map(copy_term)
                .unwrap_or_else(|| E::Var(renamed(v))),
            E::IntConst(_) | E::RealConst(_) | E::BoolConst(_) | E::BitVecConst(..) => e.clone(),
            _ => out.terms.pop().expect("visited child term"),
        };
        let mut term = |e: &E| Heap::new(take(e));
        let mut formula = || Heap::new(out.formulas.pop().expect("visited child formula"));
        match event {
            Bind(vars) => {
                if let Some((target, value)) = subst {
                    // A literal never collides. A simple variable needs a
                    // plan only when a binder with that identity is seen.
                    if !planned
                        && match value {
                            E::Var(v) => vars.contains(v),
                            E::IntConst(_)
                            | E::RealConst(_)
                            | E::BoolConst(_)
                            | E::BitVecConst(..) => false,
                            _ => true,
                        }
                    {
                        plan = Plan::new(root, target, value);
                        planned = true;
                    }
                    masked += usize::from(vars.contains(target));
                }
                for v in vars {
                    if plan.free.contains(&v) {
                        let next = if plan.affected[index] {
                            plan.fresh(v)
                        } else {
                            v.clone()
                        };
                        restore.push(scopes.insert(v, next));
                    }
                }
                index += 1;
            }
            Unbind(vars) => {
                if let Some((target, _)) = subst {
                    masked -= usize::from(vars.contains(target));
                }
                for v in vars.iter().rev() {
                    if plan.free.contains(&v) {
                        if let Some(prev) = restore.pop().unwrap() {
                            scopes.insert(v, prev);
                        } else {
                            scopes.remove(&v);
                        }
                    }
                }
            }
            Emit(Term(expr)) => {
                let node = match expr {
                    E::Var(_)
                    | E::IntConst(_)
                    | E::RealConst(_)
                    | E::BoolConst(_)
                    | E::BitVecConst(..) => take(expr),
                    E::BinOp(op, a, b) => E::BinOp(*op, term(a), term(b)),
                    E::UnOp(op, a) => E::UnOp(*op, term(a)),
                    E::Apply(name, args) => E::Apply(name.clone(), args.iter().map(take).collect()),
                    E::Select(a, b) => E::Select(term(a), term(b)),
                    E::Store(a, b, c) => E::Store(term(a), term(b), term(c)),
                    E::Ite(_, a, b) => E::Ite(formula(), term(a), term(b)),
                    E::Let(v, ..) => {
                        let body = Heap::new(out.terms.pop().unwrap());
                        E::Let(renamed(v), Heap::new(out.terms.pop().unwrap()), body)
                    }
                };
                out.terms.push(node);
            }
            Emit(Prop(prop)) => {
                let node = match prop {
                    F::True | F::False => prop.clone(),
                    F::Var(v) => match replacement(v) {
                        None => F::Var(renamed(v)),
                        Some(E::BoolConst(true)) => F::True,
                        Some(E::BoolConst(false)) => F::False,
                        Some(E::Var(v)) => F::Var(v.clone()),
                        Some(other) => {
                            F::Predicate("bool".into(), [copy_term(other)].into_iter().collect())
                        }
                    },
                    F::Not(_) => F::Not(formula()),
                    F::And(fs) => F::And(fs.iter().map(|_| out.formulas.pop().unwrap()).collect()),
                    F::Or(fs) => F::Or(fs.iter().map(|_| out.formulas.pop().unwrap()).collect()),
                    F::Implies(..) => F::Implies(formula(), formula()),
                    F::Iff(..) => F::Iff(formula(), formula()),
                    F::Forall(vars, _) => F::Forall(vars.iter().map(renamed).collect(), formula()),
                    F::Exists(vars, _) => F::Exists(vars.iter().map(renamed).collect(), formula()),
                    F::Eq(a, b) => F::Eq(term(a), term(b)),
                    F::Ne(a, b) => F::Ne(term(a), term(b)),
                    F::Lt(a, b) => F::Lt(term(a), term(b)),
                    F::Le(a, b) => F::Le(term(a), term(b)),
                    F::Gt(a, b) => F::Gt(term(a), term(b)),
                    F::Ge(a, b) => F::Ge(term(a), term(b)),
                    F::Predicate(name, args) => {
                        F::Predicate(name.clone(), args.iter().map(take).collect())
                    }
                    F::Let(v, ..) => {
                        F::Let(renamed(v), Heap::new(out.terms.pop().unwrap()), formula())
                    }
                    F::Labeled(id, _) => F::Labeled(*id, formula()),
                };
                out.formulas.push(node);
            }
            Visit(_) => unreachable!(),
        }
    }
    out
}

// At most one nested traversal, with substitution disabled. The
// replacement must not itself be substituted or alpha-renamed.
fn copy_term(value: &E) -> E {
    match value {
        E::Var(_) | E::IntConst(_) | E::RealConst(_) | E::BoolConst(_) | E::BitVecConst(..) => {
            value.clone()
        }
        _ => rebuild(Term(value), None).terms.pop().unwrap(),
    }
}

pub(super) fn term(expr: &E, target: &Variable, replacement: &E) -> E {
    rebuild(Term(expr), Some((target, replacement)))
        .terms
        .pop()
        .unwrap()
}

pub(super) fn formula(prop: &F, target: &Variable, replacement: &E) -> F {
    rebuild(Prop(prop), Some((target, replacement)))
        .formulas
        .pop()
        .unwrap()
}
