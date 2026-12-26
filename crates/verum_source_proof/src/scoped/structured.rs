//! Submit structured proofs to the same scoped goal interpreter as single tactics.
use super::{tactics::Action, *};
use verum_ast::decl::ProofStructure;
use verum_common::List;

impl Elab {
    /// Destructure only a bound pair. Reusing its projections keeps the
    /// second component at P(h.0), including under later binders. Introducing
    /// two fresh hypotheses instead would silently generalize the witness.
    pub(super) fn obtain(&mut self, pattern: &Pattern, from: &Expr) -> Result<()> {
        if !matches!(pattern.kind, PatternKind::Tuple(_)) {
            return Err(unsupported("obtain expects a binary tuple pattern"));
        }
        // Do not copy arbitrary computations at every reference. A local
        // `have` already binds the checked result of such a computation.
        let ExprKind::Path(path) = &from.kind else {
            return Err(unsupported("obtain requires a named witness"));
        };
        let pair = self
            .lookup(path_name(path)?)
            .map_err(|e| self.locate(e, from.span))?;
        let mut pending = List::from_iter([(pattern, pair)]);
        while let Some((part, projection)) = pending.pop() {
            if let PatternKind::Tuple(items) = &part.kind {
                let [left, right] = items.as_slice() else {
                    return Err(unsupported("obtain expects a binary tuple pattern"));
                };
                Self::projection_budget(&projection, 1)?;
                let first = Ir::Fst(Box::new(projection.clone()));
                let second = Ir::Snd(Box::new(projection));
                // Snd checks that the source really has a Sigma type, even
                // if neither name occurs in the rest of the proof.
                self.infer(&second).map_err(|e| self.locate(e, from.span))?;
                pending.push((right, second));
                pending.push((left, first));
            } else {
                let name = pattern_name(part)?;
                if self.bound_name(name) {
                    return Err(self.locate(
                        Error::Scope(format!("obtain requires a fresh name: {name}")),
                        part.span,
                    ));
                }
                self.projections.insert(name.into(), projection);
            }
        }
        Ok(())
    }

    pub(super) fn structured(&mut self, block: &ProofStructure, goal: &Ir) -> Result<Ir> {
        let mut pending = List::new();
        if let Maybe::Some(last) = &block.conclusion {
            pending.push(Action::Tactic(last));
        }
        pending.extend(block.steps.iter().rev().map(Action::Step));
        self.prove_with_actions(pending, goal).map_err(|e| self.locate(e, block.span))
    }
}
