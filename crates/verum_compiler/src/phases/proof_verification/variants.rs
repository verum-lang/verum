//! Variant names establish nominal sorts. Finite-domain facts require the
//! stronger evidence of a complete list of distinct nullary constructors.
use super::*;
use verum_ast::decl::{TypeDecl, TypeDeclBody};
use verum_ast::{ItemKind, Module, Visibility};
use verum_common::{Map, OrderedMap, Set};
use verum_smt::proof_search::FiniteVariant;
use verum_smt::refinement_reflection::RefinementReflectionRegistry;

#[derive(Default)]
pub(crate) struct ProofVariants {
    /// Empty constructor lists describe an opaque sort only. Never give
    /// such a list to the tactic engine as a zero-branch elimination rule.
    pub(crate) types: List<(Text, List<Text>)>,
    local_distinct: Map<Text, FiniteVariant>,
}

impl ProofVariants {
    pub(crate) fn collect<'a>(
        module: &'a Module,
        siblings: impl IntoIterator<Item = &'a Module>,
    ) -> Self {
        // The SMT surface currently uses short names. Local declarations
        // shadow imports. Ambiguous imported names cannot certify a split.
        let mut local = Set::new();
        let mut declarations: OrderedMap<Text, Maybe<&TypeDecl>> = OrderedMap::new();
        for item in &module.items {
            if let ItemKind::Type(td) = &item.kind {
                let name = td.name.name.clone();
                let unique = local.insert(name.clone());
                declarations.insert(name, unique.then_some(td));
            }
        }
        for sibling in siblings {
            for item in &sibling.items {
                let ItemKind::Type(td) = &item.kind else {
                    continue;
                };
                if td.visibility != Visibility::Public || local.contains(&td.name.name) {
                    continue;
                }
                declarations
                    .entry(td.name.name.clone())
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(td));
            }
        }

        let mut facts = Self::default();
        for (name, declaration) in declarations {
            let Some(td) = declaration else { continue };
            if !matches!(&td.body, TypeDeclBody::Variant(_)) {
                continue;
            }
            let mut constructors = List::new();
            if let Some(finite) = FiniteVariant::from_declaration(td) {
                constructors = finite.constructors().into();
                if constructors.len() > 1 && local.contains(&name) {
                    facts.local_distinct.insert(name.clone(), finite);
                }
            }
            facts.types.push((name, constructors));
        }
        facts
    }

    pub(crate) fn distinct_group_count(&self) -> usize {
        self.local_distinct.len()
    }

    pub(crate) fn register_reflection(&self, registry: &mut RefinementReflectionRegistry) {
        for (name, _) in &self.types {
            registry.register_variant_type_name(name.clone());
        }
    }

    pub(crate) fn register_theorems(&self, engine: &mut ProofSearchEngine) {
        for (name, constructors) in &self.types {
            if let Some(finite) = self.local_distinct.get(name) {
                engine.register_local_variant(finite);
            } else if !constructors.is_empty() {
                engine.register_variant_type(name.clone(), constructors.clone().into());
            }
        }
    }
}
