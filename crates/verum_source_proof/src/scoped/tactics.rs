//! Single-goal proof construction. Tactics produce ordinary kernel terms;
//! neither goal mutation nor a successful tactic is proof authority.
use super::*;
use verum_ast::decl::{ProofStep, ProofStepKind};
use verum_common::List;

pub(super) enum Action<'a> {
    Tactic(&'a TacticExpr),
    Step(&'a ProofStep),
}

enum Frame {
    Let {
        id: BinderId,
        value: Ir,
    },
    Intro {
        id: BinderId,
        domain: Box<Ir>,
    },
    Transport {
        motive: Box<Ir>,
        path: Box<Ir>,
    },
    IdentityInduction {
        motive: Box<Ir>,
        path: Box<Ir>,
        locals: Vec<Binding>,
        arguments: Vec<Ir>,
    },
}

fn transport_limit() -> Error {
    Error::Inconclusive {
        code: "structural_limit",
        message: "dependent transport exceeds the proof structure budget".into(),
    }
}

impl Elab {
    fn ascribe_local_witness(&mut self, domain: &Ir, value: Ir) -> Ir {
        let mut result = domain;
        while let Ir::Pi { body, .. } = result {
            result = body;
        }
        if !matches!(result, Ir::Sigma { .. }) {
            return value;
        }
        // A native Let synthesizes its value's type. For a pair this only
        // gives the evidence type at the chosen witness, even under lambdas.
        // An explicitly typed identity makes the kernel check the full
        // declared family before the local theorem is used or projected.
        self.ascribe(domain.clone(), value)
    }

    pub(super) fn tactics(&mut self, tactic: &TacticExpr, goal: &Ir) -> Result<Ir> {
        self.prove_with_actions(List::from_iter([Action::Tactic(tactic)]), goal)
    }

    pub(super) fn prove_with_actions(&mut self, pending: List<Action<'_>>, goal: &Ir) -> Result<Ir> {
        let saved = self.stack.clone();
        let projections = self.projections.clone();
        let result = self.tactics_inner(pending, goal.clone());
        self.stack = saved;
        self.projections = projections;
        result
    }

    fn check_goal(&self, proof: &Ir, goal: &Ir) -> Result<()> {
        k::check(
            &self.context()?,
            &lower(proof, &mut self.frame())?,
            &lower(goal, &mut self.frame())?,
        )
        .map_err(Error::from)
    }

    fn tactics_inner(&mut self, mut pending: List<Action<'_>>, mut goal: Ir) -> Result<Ir> {
        let mut frames = List::new();
        let prefix = self.stack.len();
        let mut generalized_depth = 0usize;
        let mut transport_span = None;
        while let Some(action) = pending.pop() {
            if let Some(span) = transport_span {
                // One wrapper per frame, plus a Lam and an App for each
                // generalized local. Count intervening ordinary tactics too.
                check_depth(prefix.saturating_add(generalized_depth), frames.len())
                    .map_err(|error| self.locate(error, span))?;
            }
            let tactic = match action {
                Action::Tactic(tactic) => tactic,
                Action::Step(step) => match &step.kind {
                    ProofStepKind::Tactic(tactic) => tactic,
                    ProofStepKind::Have { name, proposition, justification } => {
                        let domain = self.expr(proposition)?;
                        self.require_type(&domain).map_err(|e| self.locate(e, proposition.span))?;
                        let value = self.tactics(justification, &domain)
                            .map_err(|e| self.locate(e, step.span))?;
                        let value = self.ascribe_local_witness(&domain, value);
                        let binding = self.bind(Some(name.as_str().into()), domain, false)?;
                        frames.push(Frame::Let { id: binding.id, value });
                        continue;
                    }
                    ProofStepKind::Obtain { pattern, from } => {
                        self.obtain(pattern, from).map_err(|e| self.locate(e, step.span))?;
                        continue;
                    }
                    _ => return Err(self.locate(unsupported("unsupported structured proof step"), step.span)),
                },
            };
            let proof = match tactic {
                TacticExpr::Seq(steps) => {
                    pending.extend(steps.iter().rev().map(Action::Tactic));
                    continue;
                }
                TacticExpr::Intro(names) => {
                    // An unnamed intro introduces exactly one anonymous binder.
                    for index in 0..names.len().max(1) {
                        let Ir::Pi { id, domain, body } = goal else {
                            return Err(unsupported(
                                "intro expects an explicit dependent function goal",
                            ));
                        };
                        if self.frame().contains(&id) {
                            return Err(Error::Scope("introduced binder identity reused".into()));
                        }
                        self.require_type(&domain)?;
                        self.check_local_name(names.get(index).map(|name| name.as_str()))?;
                        self.stack.push(Binding {
                            id,
                            name: names.get(index).map(|name| name.as_str().into()),
                            domain: (*domain).clone(),
                            role: if matches!(*domain, Ir::Universe(_)) {
                                Role::Type
                            } else {
                                Role::Value
                            },
                        });
                        frames.push(Frame::Intro { id, domain });
                        goal = *body;
                    }
                    continue;
                }
                TacticExpr::Rewrite {
                    hypothesis,
                    at_target,
                    rev,
                } => {
                    let (next, frame) = self
                        .rewrite(hypothesis, *rev, &goal, at_target.as_ref())
                        .map_err(|error| self.locate(error, hypothesis.span))?;
                    if let Frame::IdentityInduction { locals, .. } = &frame {
                        transport_span = Some(hypothesis.span);
                        generalized_depth = generalized_depth.saturating_add(2 * locals.len());
                    }
                    goal = next;
                    frames.push(frame);
                    continue;
                }
                TacticExpr::CasesOn(name) | TacticExpr::InductionOn(name) => {
                    let (next, frame) = self
                        .identity_induction(name.as_str(), &goal)
                        .map_err(|error| self.locate(error, name.span))?;
                    if let Frame::IdentityInduction { locals, .. } = &frame {
                        generalized_depth = generalized_depth.saturating_add(2 * locals.len());
                    }
                    goal = next;
                    frames.push(frame);
                    continue;
                }
                TacticExpr::Exact(expression) => self.expr(expression)?,
                TacticExpr::Reflexivity => {
                    let Ir::Id { left, .. } = &goal else {
                        return Err(unsupported("reflexivity expects an explicit identity goal"));
                    };
                    Ir::Refl {
                        value: left.clone(),
                    }
                }
                TacticExpr::Assumption => {
                    let context = self.context()?;
                    let expected = lower(&goal, &mut self.frame())?;
                    let mut found = None;
                    let candidates = self
                        .stack
                        .iter()
                        .rev()
                        .map(|binding| Ir::Var(binding.id))
                        .chain(self.projections.values().cloned());
                    for proof in candidates {
                        match k::check(&context, &lower(&proof, &mut self.frame())?, &expected) {
                            Ok(()) => {
                                found = Some(proof);
                                break;
                            }
                            Err(k::CheckError::TypeMismatch { .. }) => continue,
                            Err(error) => return Err(Error::from(error)),
                        }
                    }
                    found.ok_or_else(|| {
                        Error::Rejected("no assumption has the requested type".into())
                    })?
                }
                _ => {
                    return Err(unsupported(
                        "supported tactics are intro, rewrite, identity cases/induction, exact, assumption, reflexivity and sequences",
                    ));
                }
            };
            self.check_goal(&proof, &goal)
                .map_err(|error| match tactic {
                    TacticExpr::Exact(expression) => self.locate(error, expression.span),
                    _ => error,
                })?;
            if !pending.is_empty() {
                return Err(Error::Rejected(
                    "tactic follows an already completed proof".into(),
                ));
            }
            let result = frames
                .into_iter()
                .rev()
                .fold(proof, |proof, frame| match frame {
                    Frame::Let { id, value } => Ir::Let {
                        id,
                        value: Box::new(value),
                        body: Box::new(proof),
                    },
                    Frame::Intro { id, domain } => Ir::Lam {
                        id,
                        domain,
                        body: Box::new(proof),
                    },
                    Frame::Transport { motive, path } => Ir::J {
                        motive,
                        base: Box::new(proof),
                        scrutinee: path,
                    },
                    Frame::IdentityInduction {
                        motive,
                        path,
                        locals,
                        arguments,
                    } => {
                        let base = locals
                            .into_iter()
                            .rev()
                            .fold(proof, |body, binding| Ir::Lam {
                                id: binding.id,
                                domain: Box::new(binding.domain),
                                body: Box::new(body),
                            });
                        arguments.into_iter().fold(
                            Ir::IdElim {
                                motive,
                                base: Box::new(base),
                                scrutinee: path,
                            },
                            |function, argument| Ir::App(Box::new(function), Box::new(argument)),
                        )
                    }
                });
            if let Some(span) = transport_span {
                imports::bounded_ir(&result, prefix, |_| None)
                    .ok_or_else(|| self.locate(transport_limit(), span))?;
            }
            return Ok(result);
        }
        Err(Error::Rejected(
            "tactic sequence leaves an unsolved goal".into(),
        ))
    }

    fn identity_induction(&mut self, name: &str, goal: &Ir) -> Result<(Ir, Frame)> {
        let path = self.lookup(name)?;
        let path_type = self.infer(&path)?;
        let Ir::Id {
            carrier,
            left,
            right,
        } = self.raise(&path_type, &mut self.frame())?
        else {
            return Err(unsupported(
                "cases/induction in this profile requires an identity proof",
            ));
        };
        self.eliminate_identity(path, carrier, left, right, goal, None)
    }

    // Ordinary induction abstracts the endpoint throughout the context.
    // A targeted rewrite transports only the requested local and the
    // transitive dependents of that local, including a dependent goal.
    fn eliminate_identity(
        &mut self,
        path: Ir,
        carrier: Box<Ir>,
        left: Box<Ir>,
        right: Box<Ir>,
        goal: &Ir,
        target: Maybe<BinderId>,
    ) -> Result<(Ir, Frame)> {
        let endpoint = self.fresh();
        let evidence = self.fresh();
        // Keep the path's fixed parameters and their dependencies in scope.
        // A local used by its carrier/origin cannot be treated as an arbitrary
        // argument of the motive.
        let mut fixed = BTreeSet::new();
        free_binders(&path, &mut fixed);
        for term in [&carrier, &left, &right] {
            free_binders(term, &mut fixed);
        }
        for binding in self.stack.iter().rev() {
            if fixed.contains(&binding.id) {
                free_binders(&binding.domain, &mut fixed);
            }
        }
        if target.is_some_and(|id| fixed.contains(&id)) {
            return Err(unsupported("rewrite target is needed by the equality or its endpoints"));
        }
        let dependent = |term: &Ir, renamed: &BTreeMap<BinderId, Ir>| {
            if target.is_none() {
                return true;
            }
            let mut free = BTreeSet::new();
            free_binders(term, &mut free);
            free.iter().any(|id| renamed.contains_key(id))
        };
        let mut renamed = BTreeMap::new();
        let mut generalized = Vec::new();
        let mut arguments = Vec::new();
        // One forward pass closes dependencies transitively through the ordered
        // telescope. Substitution is simultaneous: new terms are never revisited.
        let original = self.stack.clone();
        let visible: BTreeMap<_, _> = original
            .iter()
            .filter_map(|binding| binding.name.as_deref().map(|name| (name, binding.id)))
            .collect();
        for binding in &original {
            if fixed.contains(&binding.id) {
                continue;
            }
            let (domain, changed) = if target == Some(binding.id) {
                let result = replace(&binding.domain, &right, &Ir::Var(endpoint));
                if !result.1 {
                    return Err(Error::Rejected(
                        "rewrite endpoint does not occur in the selected hypothesis".into(),
                    ));
                }
                result
            } else if dependent(&binding.domain, &renamed) {
                abstract_identity(&binding.domain, &path, &right, endpoint, evidence, &renamed)
            } else {
                continue;
            };
            if changed {
                let id = self.fresh();
                renamed.insert(binding.id, Ir::Var(id));
                let mut local = binding.clone();
                local.id = id;
                local.domain = domain;
                // Moving locals to the reflexive telescope must not resurrect
                // a name hidden by a later, independent local.
                if local
                    .name
                    .as_deref()
                    .is_some_and(|name| visible.get(name) != Some(&binding.id))
                {
                    local.name = None;
                }
                generalized.push(local);
                arguments.push(Ir::Var(binding.id));
            }
        }
        if let Some(id) = target {
            if !renamed.contains_key(&id) {
                return Err(Error::Scope("rewrite target is out of scope".into()));
            }
            check_depth(generalized.len(), 2)?;
        }
        let body = if dependent(goal, &renamed) {
            abstract_identity(goal, &path, &right, endpoint, evidence, &renamed).0
        } else {
            goal.clone()
        };
        let family = generalized
            .iter()
            .rev()
            .fold(body.clone(), |body, binding| Ir::Pi {
                id: binding.id,
                domain: Box::new(binding.domain.clone()),
                body: Box::new(body),
            });
        let at_base = BTreeMap::from([
            (endpoint, (*left).clone()),
            (evidence, Ir::Refl { value: left.clone() }),
        ]);
        if target.is_some() {
            // A small motive can expand exponentially across repeated
            // rewrites such as x = f(x,x). Budget the instantiated telescope
            // by reference before constructing a single substituted domain.
            imports::bounded_ir(&family, 0, |id| at_base.get(&id))
                .ok_or_else(transport_limit)?;
        }
        let motive = Ir::Lam {
            id: endpoint,
            domain: carrier.clone(),
            body: Box::new(Ir::Lam {
                id: evidence,
                domain: Box::new(Ir::Id {
                    carrier,
                    left,
                    right: Box::new(Ir::Var(endpoint)),
                }),
                body: Box::new(family),
            }),
        };
        // In particular, generalizing locals must not turn fixed-loop
        // elimination into K or identify two arbitrary equality proofs.
        self.infer(&motive)?;
        let instantiate = |term: &Ir| {
            rewrite_ir(term, &|node| match node {
                Ir::Var(id) => at_base.get(id).cloned(),
                _ => None,
            })
            .0
        };
        let base = instantiate(&body);
        let locals: Vec<_> = generalized
            .into_iter()
            .map(|mut binding| {
                binding.domain = instantiate(&binding.domain);
                binding
            })
            .collect();
        self.stack
            .retain(|binding| !renamed.contains_key(&binding.id));
        for binding in &locals {
            self.require_type(&binding.domain)?;
            self.stack.push(binding.clone());
        }
        // Projections follow the same generalized pair as an explicit h.0
        // or h.1, even when its original name has since been shadowed.
        for mut alias in self.projections.values_mut() {
            while let Ir::Fst(pair) | Ir::Snd(pair) = alias {
                alias = pair;
            }
            if let Ir::Var(id) = alias
                && let Some(replacement) = renamed.get(id)
            {
                *alias = replacement.clone();
            }
        }
        self.require_type(&base)?;
        Ok((
            base,
            Frame::IdentityInduction {
                motive: Box::new(motive),
                path: Box::new(path),
                locals,
                arguments,
            },
        ))
    }

    // Derive symmetry by identity elimination, without a symmetry axiom.
    fn inverse_path(&mut self, path: Ir, carrier: Box<Ir>, left: Box<Ir>) -> Ir {
        let id = self.fresh();
        Ir::J {
            motive: Box::new(Ir::Lam {
                id,
                domain: carrier.clone(),
                body: Box::new(Ir::Id {
                    carrier,
                    left: Box::new(Ir::Var(id)),
                    right: left.clone(),
                }),
            }),
            base: Box::new(Ir::Refl { value: left }),
            scrutinee: Box::new(path),
        }
    }

    fn rewrite(
        &mut self,
        hypothesis: &Expr,
        reverse: bool,
        goal: &Ir,
        target: Maybe<&verum_ast::ty::Ident>,
    ) -> Result<(Ir, Frame)> {
        let path = self.expr(hypothesis)?;
        let path_type = self.infer(&path)?;
        let Ir::Id {
            carrier,
            left,
            right,
        } = self.raise(&path_type, &mut self.frame())?
        else {
            return Err(Error::Rejected("rewrite expects an identity proof".into()));
        };
        // Transport a continuation backwards: given p : a = b and q : A(a),
        // prove F(b) = (q' : A(b)) -> G(q'), then apply transport along
        // p^-1 to recover F(a) and supply the original q. Never retype q.
        if let Some(name) = target {
            let local = self.lookup(name.as_str()).map_err(|e| self.locate(e, name.span))?;
            let Ir::Var(id) = local else {
                return Err(self.locate(unsupported("rewrite requires a local binder, not a projection"), name.span));
            };
            if self.imported.contains(name.as_str()) {
                return Err(self.locate(unsupported("rewrite requires a local hypothesis"), name.span));
            }
            let (transport, base, original) = if reverse {
                (path, left, right)
            } else {
                (self.inverse_path(path, carrier.clone(), left.clone()), right, left)
            };
            return self.eliminate_identity(transport, carrier, base, original, goal, Some(id))
                .map_err(|error| self.locate(error, name.span));
        }
        let (from, to) = if reverse {
            (&right, &left)
        } else {
            (&left, &right)
        };
        let id = self.fresh();
        let (body, changed) = replace(goal, from, &Ir::Var(id));
        if !changed {
            return Err(Error::Rejected(
                "rewrite endpoint does not occur in the goal".into(),
            ));
        }
        let motive = Ir::Lam {
            id,
            domain: carrier.clone(),
            body: Box::new(body),
        };
        // A textual replacement can invalidate dependent arguments. Reject the
        // family itself before accepting any evidence for the rewritten goal.
        self.infer(&motive)?;
        let (next, _) = replace(goal, from, to);
        self.require_type(&next)?;

        let transport = if reverse { path } else { self.inverse_path(path, carrier, left) };
        Ok((
            next,
            Frame::Transport {
                motive: Box::new(motive),
                path: Box::new(transport),
            },
        ))
    }
}

/// Replace all structurally identical subterms. Stable binder identities make
/// this capture-free even beneath shadowing binders. We do not substitute by
/// source spelling or assume that unchanged dependent arguments stay typed.
fn replace(term: &Ir, from: &Ir, to: &Ir) -> (Ir, bool) {
    rewrite_ir(term, &|node| (node == from).then(|| to.clone()))
}

fn abstract_identity(
    term: &Ir,
    path: &Ir,
    right: &Ir,
    endpoint: BinderId,
    evidence: BinderId,
    renamed: &BTreeMap<BinderId, Ir>,
) -> (Ir, bool) {
    rewrite_ir(term, &|node| {
        if node == path {
            Some(Ir::Var(evidence))
        } else if node == right {
            Some(Ir::Var(endpoint))
        } else if let Ir::Var(id) = node {
            renamed.get(id).cloned()
        } else {
            None
        }
    })
}

fn free_binders(term: &Ir, free: &mut BTreeSet<BinderId>) {
    match term {
        Ir::Var(id) => {
            free.insert(*id);
        }
        Ir::Universe(_) => {}
        Ir::Pi { id, domain, body }
        | Ir::Sigma { id, domain, body }
        | Ir::Lam { id, domain, body } => {
            free_binders(body, free);
            free.remove(id);
            free_binders(domain, free);
        }
        Ir::Let { id, value, body } => {
            free_binders(body, free);
            free.remove(id);
            free_binders(value, free);
        }
        Ir::App(a, b) | Ir::Pair(a, b) => {
            free_binders(a, free);
            free_binders(b, free);
        }
        Ir::Refl { value } | Ir::Fst(value) | Ir::Snd(value) => free_binders(value, free),
        Ir::Id {
            carrier,
            left,
            right,
        } => {
            for term in [carrier, left, right] {
                free_binders(term, free);
            }
        }
        Ir::J {
            motive,
            base,
            scrutinee,
        }
        | Ir::IdElim {
            motive,
            base,
            scrutinee,
        } => {
            for term in [motive, base, scrutinee] {
                free_binders(term, free);
            }
        }
    }
}

fn rewrite_ir(term: &Ir, substitute: &impl Fn(&Ir) -> Option<Ir>) -> (Ir, bool) {
    if let Some(replacement) = substitute(term) {
        return (replacement, true);
    }
    let mut changed = false;
    let mut child = |term: &Ir| {
        let (result, did_change) = rewrite_ir(term, substitute);
        changed |= did_change;
        Box::new(result)
    };
    let result = match term {
        Ir::Var(_) | Ir::Universe(_) => term.clone(),
        Ir::Pi { id, domain, body } => Ir::Pi {
            id: *id,
            domain: child(domain),
            body: child(body),
        },
        Ir::Sigma { id, domain, body } => Ir::Sigma {
            id: *id,
            domain: child(domain),
            body: child(body),
        },
        Ir::Pair(a, b) => Ir::Pair(child(a), child(b)),
        Ir::Fst(pair) => Ir::Fst(child(pair)),
        Ir::Snd(pair) => Ir::Snd(child(pair)),
        Ir::Lam { id, domain, body } => Ir::Lam {
            id: *id,
            domain: child(domain),
            body: child(body),
        },
        Ir::Let { id, value, body } => Ir::Let {
            id: *id,
            value: child(value),
            body: child(body),
        },
        Ir::App(a, b) => Ir::App(child(a), child(b)),
        Ir::Id {
            carrier,
            left,
            right,
        } => Ir::Id {
            carrier: child(carrier),
            left: child(left),
            right: child(right),
        },
        Ir::Refl { value } => Ir::Refl {
            value: child(value),
        },
        Ir::J {
            motive,
            base,
            scrutinee,
        } => Ir::J {
            motive: child(motive),
            base: child(base),
            scrutinee: child(scrutinee),
        },
        Ir::IdElim {
            motive,
            base,
            scrutinee,
        } => Ir::IdElim {
            motive: child(motive),
            base: child(base),
            scrutinee: child(scrutinee),
        },
    };
    (result, changed)
}
