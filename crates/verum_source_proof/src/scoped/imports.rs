//! Proof-only bindings for independently admitted, closed declarations.
use super::*;
use crate::profile::check_terms_logical_limits;
use verum_proof::limits::AdmissionLimits;

fn limit() -> Error {
    Error::Inconclusive {
        code: "structural_limit",
        message: "closed proof imports exceed the admission budget".into(),
    }
}

pub(super) fn check_closed(certificate: &Certificate) -> Result<()> {
    check_terms_logical_limits(
        vec![(&certificate.claimed_type, 0), (&certificate.term, 0)],
        AdmissionLimits::DEFAULT,
    )
    .map_err(|_| limit())
}

impl Elab {
    pub(super) fn check_local_name(&self, name: Option<&str>) -> Result<()> {
        if let Some(name) = name
            && self.imported.contains(name)
        {
            return Err(Error::Scope(format!(
                "local binder shadows imported proof {name}"
            )));
        }
        Ok(())
    }

    pub(super) fn reserve_imports(
        &mut self,
        theorem: &TheoremDecl,
        imports: &[(Text, &Certificate)],
    ) -> Result<()> {
        if imports.is_empty() {
            return Ok(());
        }
        if imports.len() > MAX_DEPTH {
            return Err(limit());
        }
        if !theorem.generics.is_empty() {
            return Err(unsupported(
                "importing universe parameters needs explicit instantiation",
            ));
        }
        for (name, _) in imports {
            if name.as_str() == "Path" {
                return Err(unsupported("Path is reserved for the identity type"));
            }
            if name.is_empty()
                || name.as_str() == theorem.name.as_str()
                || !self.imported.insert(name.clone())
            {
                return Err(Error::Scope(format!("ambiguous imported proof {name}")));
            }
        }
        Ok(())
    }

    // A Let synthesizes its value's type. The typed identity checks the exact
    // declared family even for pairs whose inferred evidence type is narrower.
    pub(super) fn ascribe(&mut self, domain: Ir, value: Ir) -> Ir {
        let id = self.fresh();
        Ir::App(
            Box::new(Ir::Lam {
                id,
                domain: Box::new(domain),
                body: Box::new(Ir::Var(id)),
            }),
            Box::new(value),
        )
    }

    pub(super) fn importing_proof(
        &mut self,
        body: &ProofBody,
        goal: &Ir,
        imports: &[(Text, &Certificate)],
    ) -> Result<Ir> {
        let start = self.stack.len();
        // Reserve space for the outer lambda telescope, the local definitions
        // and the App/Lam ascriptions before reconstructing any imported tree.
        let prefix = start + imports.len();
        let mut budget = AdmissionLimits::DEFAULT;
        budget.max_depth = budget.max_depth.checked_sub(prefix + 2).ok_or_else(limit)?;
        let roots = imports
            .iter()
            .flat_map(|(_, cert)| [(&cert.claimed_type, 0), (&cert.term, 0)])
            .collect();
        check_terms_logical_limits(roots, budget).map_err(|_| limit())?;

        // Raising with an empty frame allocates fresh local binder identities.
        // No de Bruijn index may resolve into the importing telescope.
        for (alias, certificate) in imports {
            let domain = self.raise(&certificate.claimed_type, &mut Default::default())?;
            let id = self.fresh();
            self.stack.push(Binding {
                id,
                name: Some(alias.as_str().into()),
                domain,
                role: Role::Value,
            });
        }
        let mut proof = self.proof(body, goal)?;
        let bindings = self.stack.split_off(start);
        let used = proof_variables(&proof, prefix)?;
        for (binding, (alias, certificate)) in bindings.into_iter().zip(imports).rev() {
            if !used.contains(&binding.id) {
                return Err(Error::Scope(format!("unused imported proof {alias}")));
            }
            // One checked value per direct dependency, irrespective of how
            // many times the body refers to it. Never clone a proof per use.
            let value = self.raise(&certificate.term, &mut Default::default())?;
            proof = Ir::Let {
                id: binding.id,
                value: Box::new(self.ascribe(binding.domain, value)),
                body: Box::new(proof),
            };
        }
        Ok(proof)
    }
}

// Look at the generated proof, not just successful name lookups. In particular
// an unused projection can disappear during elaboration. Binder identities are
// fresh within this declaration, so no inner Var can impersonate an import.
fn proof_variables(proof: &Ir, prefix: usize) -> Result<BTreeSet<BinderId>> {
    let mut used = BTreeSet::new();
    bounded_ir(proof, prefix, |id| {
        used.insert(id);
        None
    })
    .ok_or_else(limit)?;
    Ok(used)
}

/// Inspect the logical tree without cloning it. An optional simultaneous
/// substitution charges each occurrence of its replacement before expansion.
/// Replacements may not mention any of the fresh variables being eliminated.
pub(super) fn bounded_ir<'a>(
    proof: &'a Ir,
    prefix: usize,
    mut variable: impl FnMut(BinderId) -> Maybe<&'a Ir>,
) -> Maybe<()> {
    let mut pending = List::from_iter([(proof, prefix)]);
    let mut remaining = AdmissionLimits::DEFAULT.max_nodes;
    while let Some((term, depth)) = pending.pop() {
        if depth > MAX_DEPTH || remaining == 0 {
            return None;
        }
        remaining -= 1;
        let term = match term {
            Ir::Var(id) => variable(*id).unwrap_or(term),
            _ => term,
        };
        match term {
            Ir::Var(_) => {}
            Ir::Universe(_) => {}
            Ir::Fst(a) | Ir::Snd(a) | Ir::Refl { value: a } => pending.push((a, depth + 1)),
            Ir::App(a, b)
            | Ir::Pair(a, b)
            | Ir::Pi {
                domain: a, body: b, ..
            }
            | Ir::Lam {
                domain: a, body: b, ..
            }
            | Ir::Sigma {
                domain: a, body: b, ..
            }
            | Ir::Let {
                value: a, body: b, ..
            } => {
                pending.push((a, depth + 1));
                pending.push((b, depth + 1));
            }
            Ir::Id {
                carrier: a,
                left: b,
                right: c,
            }
            | Ir::J {
                motive: a,
                base: b,
                scrutinee: c,
            }
            | Ir::IdElim {
                motive: a,
                base: b,
                scrutinee: c,
            } => {
                pending.push((a, depth + 1));
                pending.push((b, depth + 1));
                pending.push((c, depth + 1));
            }
        }
    }
    Some(())
}
