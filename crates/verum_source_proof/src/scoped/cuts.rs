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

/// Of the definitions in [lo, k), only k-1 is in scope on the right.
/// For each boundary k record the first permissible lo, just beyond the
/// latest earlier definition still used at or after k. Once a definition
/// expires, it cannot constrain any later boundary.
fn cut_starts(plan: &[Step]) -> List<usize> {
    let mut live = List::new();
    let mut starts = List::with_capacity(plan.len() + 1);
    starts.push(0);
    for k in 1..=plan.len() {
        if k >= 2 {
            live.push(k - 2);
        }
        while live.last().is_some_and(|&i| plan[i].last_use < k) {
            live.pop();
        }
        starts.push(live.last().map_or(0, |&i| i + 1));
    }
    starts
}

/// reach[d][lo] is the exclusive end of the longest schedulable interval
/// starting at lo with height at most d. Trimming either edge preserves
/// every remaining cut and cannot increase height. Thus a row is monotone
/// in lo, and the rightmost legal split reachable by the left child gives
/// the furthest possible end for the right child. Scanning lo backwards
/// moves this split only left, so each row takes linear work.
fn reachable(plan: &[Step], starts: &[usize], budget: usize) -> Maybe<List<List<usize>>> {
    let n = plan.len();
    let mut rows = List::<List<usize>>::new();
    for depth in 0..=budget {
        // Bound both scratch space and computation independently of admission.
        if (n + 1).checked_mul(depth + 1)? > MAX_NODES {
            return None;
        }
        let mut row = List::from_iter(0..=n);
        let mut cut = n;
        for lo in (0..n).rev() {
            if let Some(prev) = rows.last() {
                cut = cut.min(prev[lo]);
                while cut > lo && starts[cut] > lo {
                    cut -= 1;
                }
                row[lo] = prev[cut];
            }
            if plan[lo].height <= depth {
                row[lo] = row[lo].max(lo + 1);
            }
        }
        let fits = row[0] == n;
        rows.push(row);
        if fits {
            return Some(rows);
        }
    }
    None
}

enum Piece {
    Leaf(usize),
    Join(BinderId),
}

/// Describe the tree in preorder without taking or cloning any proof term.
/// The first pass keeps the original midpoint policy. A tighter search only
/// restricts the available boundaries, never the checks on binder scope.
fn layout(
    plan: &[Step],
    starts: &[usize],
    budget: usize,
    reach: Maybe<&[List<usize>]>,
) -> Maybe<List<Piece>> {
    let mut work = List::from_iter([(0, plan.len(), budget)]);
    let mut order = List::new();
    let mut remaining = MAX_NODES;
    while let Some((lo, hi, depth)) = work.pop() {
        if hi == lo + 1 {
            if plan[lo].height > depth {
                return None;
            }
            order.push(Piece::Leaf(lo));
            continue;
        }
        let child = depth.checked_sub(1)?;
        // During the retry, depth comes from the first feasible root row.
        let ends = reach.map(|rows| &rows[child]);
        let last = ends.map_or(hi - 1, |row| row[lo].min(hi - 1));
        let mut best = None;
        let mut widest = hi - lo;
        for k in lo + 1..=last {
            remaining = remaining.checked_sub(1)?;
            let width = (k - lo).max(hi - k);
            if width < widest && starts[k] <= lo && ends.is_none_or(|row| hi <= row[k]) {
                best = Some(k);
                widest = width;
            }
        }
        let cut = best?;
        order.push(Piece::Join(plan[cut - 1].id));
        work.push((cut, hi, child));
        work.push((lo, cut, child));
    }
    Some(order)
}

fn schedule(mut plan: List<Step>, budget: usize) -> Maybe<Ir> {
    let steps = plan.as_slice();
    let starts = cut_starts(steps);
    // Width alone must never cause an already admissible proof to require
    // a table of endpoints. Only retry a schedule which did not fit.
    let mut order = layout(steps, starts.as_slice(), budget, None).or_else(|| {
        let reach = reachable(steps, starts.as_slice(), budget)?;
        layout(
            steps,
            starts.as_slice(),
            reach.len() - 1,
            Some(reach.as_slice()),
        )
    })?;
    let mut results = List::new();
    while let Some(piece) = order.pop() {
        let term = match piece {
            Piece::Leaf(index) => plan.get_mut(index)?.value.take()?,
            Piece::Join(id) => Ir::Let {
                id,
                value: Box::new(results.pop()?),
                body: Box::new(results.pop()?),
            },
        };
        results.push(term);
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
