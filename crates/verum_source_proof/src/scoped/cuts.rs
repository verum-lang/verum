//! Schedule first-order derivations in a single telescope. An application
//! chain and a sequence of local definitions can both exceed the available
//! depth even when a tree of checked Let cuts fits. This pass has no proof
//! authority: lower the result in its new scope and run both kernels as usual.
use super::{BinderId, Elab, Ir, List, MAX_DEPTH, Maybe, OrderedMap};
use verum_proof::admission::MAX_NODES;

/// Keep already representable certificates (including their identities)
/// untouched. Only applications and local definitions can be rescheduled.
fn needs_cuts(proof: &Ir, prefix: usize) -> bool {
    let mut work = List::from_iter([(proof, prefix)]);
    for _ in 0..MAX_NODES {
        let Some((term, depth)) = work.pop() else {
            return false;
        };
        if depth > MAX_DEPTH {
            return true;
        }
        match term {
            Ir::Var(_) => {}
            Ir::App(a, b)
            | Ir::Let {
                value: a, body: b, ..
            } => {
                work.push((a, depth + 1));
                work.push((b, depth + 1));
            }
            _ => return false,
        }
    }
    false
}

struct Step {
    id: BinderId,
    /// The exact type variable in the outer telescope, never a local binder.
    ty: BinderId,
    value: Maybe<Ir>,
    height: usize,
    last_use: usize,
}

fn domain(elab: &Elab, id: BinderId) -> Maybe<&Ir> {
    Some(&elab.stack.iter().find(|b| b.id == id)?.domain)
}

/// Preserve the order of the checked definitions and every argument. Only
/// explicit local references share a result. No inference by printed name,
/// common type or syntactic similarity of subtrees.
fn steps(elab: &mut Elab, mut proof: &Ir) -> Maybe<List<Step>> {
    enum Output {
        Definition(BinderId),
        Argument,
        Result,
    }
    enum Action<'a> {
        Visit(&'a Ir, Output),
        Apply(BinderId, usize, Output),
    }
    let mut plan = List::<Step>::new();
    let mut locals = OrderedMap::<BinderId, usize>::new();
    let mut args = List::<usize>::new();
    let mut todo = List::new();
    let mut remaining = MAX_NODES;
    loop {
        // Do not float terms across nested scopes. Each explicit definition
        // becomes visible only after its complete value has been processed.
        let tail = if let Ir::Let { id, value, body } = proof {
            todo.push(Action::Visit(value, Output::Definition(*id)));
            Some(body.as_ref())
        } else {
            todo.push(Action::Visit(proof, Output::Result));
            None
        };
        while let Some(action) = todo.pop() {
            remaining = remaining.checked_sub(1)?;
            // Only operands are consumed directly by a later Apply. A
            // definition and the final exact(local) each need their own
            // leaf, even when they just name the preceding result.
            if let Action::Visit(Ir::Var(id), Output::Argument) = action
                && let Some(&arg) = locals.get(id)
            {
                args.push(arg);
                continue;
            }
            let (head, arity, output) = match action {
                Action::Visit(mut term, output) => {
                    let slot = todo.len();
                    while let Ir::App(fun, arg) = term {
                        remaining = remaining.checked_sub(1)?;
                        todo.push(Action::Visit(arg, Output::Argument));
                        term = fun;
                    }
                    let Ir::Var(head) = term else { return None };
                    let arity = todo.len() - slot;
                    if arity > MAX_DEPTH {
                        return None;
                    }
                    todo.insert(slot, Action::Apply(*head, arity, output));
                    continue;
                }
                Action::Apply(head, arity, output) => (head, arity, output),
            };
            let index = plan.len();
            // An alias keeps its own identity and reads exactly one earlier
            // binder. Its type is an already checked outer atom, so it can
            // never serve as a function in this first-order plan.
            let alias_type;
            let mut ty = if let Some(&prior) = locals.get(&head) {
                let step = plan.get_mut(prior)?;
                step.last_use = index;
                alias_type = Ir::Var(step.ty);
                &alias_type
            } else {
                domain(elab, head)?
            };
            let mut value = Ir::Var(head);
            let base = args.len().checked_sub(arity)?;
            for &arg in &args.as_slice()[base..] {
                let step = plan.get_mut(arg)?;
                let Ir::Pi { domain, body, .. } = ty else {
                    return None;
                };
                if **domain != Ir::Var(step.ty) {
                    return None;
                }
                step.last_use = index;
                value = Ir::App(Box::new(value), Box::new(Ir::Var(step.id)));
                ty = body;
            }
            args.truncate(base);
            let Ir::Var(ty) = *ty else { return None };
            if !matches!(domain(elab, ty)?, Ir::Universe(_)) {
                return None;
            }
            let id = match output {
                Output::Definition(id) => {
                    if locals.insert(id, index).is_some() {
                        return None;
                    }
                    id
                }
                Output::Argument | Output::Result => elab.fresh(),
            };
            plan.push(Step {
                id,
                ty,
                value: Some(value),
                height: arity,
                last_use: index,
            });
            args.push(index);
        }
        if args.len() != 1 || args.pop()? != plan.len().checked_sub(1)? {
            return None;
        }
        let Some(next) = tail else { return Some(plan) };
        proof = next;
    }
}

/// For a split [lo, k) | [k, hi), only step k-1 will be visible on the
/// right. Every earlier definition made on the left must die before k.
/// The result types contain no local references, so last uses are complete.
fn schedule(mut plan: List<Step>, budget: usize) -> Maybe<Ir> {
    enum Region {
        Build(usize, usize, usize),
        Join(BinderId),
    }
    let mut work = List::from_iter([Region::Build(0, plan.len(), budget)]);
    let mut results = List::new();
    let mut remaining = MAX_NODES;
    while let Some(region) = work.pop() {
        match region {
            Region::Join(id) => {
                let body = Box::new(results.pop()?);
                let value = Box::new(results.pop()?);
                results.push(Ir::Let { id, value, body });
            }
            Region::Build(lo, hi, depth) if hi == lo + 1 => {
                let step = plan.get_mut(lo)?;
                if step.height > depth {
                    return None;
                }
                results.push(step.value.take()?);
            }
            Region::Build(lo, hi, depth) => {
                let child = depth.checked_sub(1)?;
                let mut cut = lo + 1;
                let mut latest = lo;
                for k in lo + 1..hi {
                    remaining = remaining.checked_sub(1)?;
                    if latest < k && (k - lo).max(hi - k) < (cut - lo).max(hi - cut) {
                        cut = k;
                    }
                    latest = latest.max(plan.get(k - 1)?.last_use);
                }
                work.push(Region::Join(plan.get(cut - 1)?.id));
                work.push(Region::Build(cut, hi, child));
                work.push(Region::Build(lo, cut, child));
            }
        }
    }
    results.pop()
}

pub(super) fn rebalance(elab: &mut Elab, proof: &Ir, goal: &Ir) -> Maybe<Ir> {
    let Ir::Var(target) = goal else { return None };
    let prefix = elab.stack.len();
    if !needs_cuts(proof, prefix) {
        return None;
    }
    let plan = steps(elab, proof)?;
    if plan.last()?.ty != *target {
        return None;
    }
    schedule(plan, MAX_DEPTH.checked_sub(prefix)?)
}
