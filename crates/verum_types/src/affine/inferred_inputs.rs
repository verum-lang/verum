//! A closure input can start as a fresh variable, with its ownership
//! determined only by a later invocation. Use the ordinary move analysis
//! while the lexical binding is live. Validate the recorded uses after the final substitution.
use super::AffineTracker;
use crate::{
    TypeError,
    aliasing::RefId,
    ty::{Type, TypeVar},
};
use std::sync::OnceLock;
use verum_ast::Span;
use verum_common::{Heap, List, Maybe, Text};

#[derive(Clone, Debug)]
pub(crate) struct InferredInput {
    pub(crate) name: Text,
    pub(crate) variable: TypeVar,
    pub(crate) site: Span,
    pub(crate) unconsumed: Maybe<Span>,
    pub(crate) violation: OnceLock<Heap<Conflict>>,
    closure: RefId,
    pub(super) end: Span,
}

#[derive(Clone, Debug)]
pub(crate) enum Conflict {
    Use(Text, Maybe<Text>, Span, Span),
    Loop(Text, Span, Span),
}

impl From<Conflict> for TypeError {
    fn from(error: Conflict) -> Self {
        match error {
            Conflict::Use(name, None, moved_at, used_at) => Self::MovedValueUsed {
                name,
                moved_at,
                used_at,
            },
            Conflict::Use(name, Some(moved_field), moved_at, used_at) => {
                Self::PartiallyMovedValue {
                    name,
                    moved_field,
                    moved_at,
                    used_at,
                }
            }
            Conflict::Loop(name, binding_span, use_span) => Self::AffineValueInLoop {
                name,
                binding_span,
                use_span,
            },
        }
    }
}

impl AffineTracker {
    /// Only the enclosing function check owns the final substitution.
    pub(crate) fn begin_inferred_inputs(&mut self) {
        self.inferred_inputs = Some(List::new());
    }

    pub(crate) fn take_inferred_inputs(&mut self) -> List<InferredInput> {
        self.inferred_inputs.take().unwrap_or_default()
    }

    pub(crate) fn bind_inferred_input(
        &mut self,
        name: &Text,
        variable: TypeVar,
        site: Span,
        closure: RefId,
        end: Span,
    ) {
        let Some(inputs) = &mut self.inferred_inputs else {
            return;
        };
        let Some(frame) = self.lexical_shadows.last_mut() else {
            return;
        };
        let index = inputs.len();
        frame.inferred.push(index);
        inputs.push(InferredInput {
            name: name.clone(),
            variable,
            site,
            closure,
            end,
            unconsumed: None,
            violation: OnceLock::new(),
        });
        self.bind_with_kind(
            name.clone(),
            Type::Var(variable),
            super::ResourceKind::Affine,
            site,
        );
        self.bindings
            .get_mut(name)
            .expect("registered formal")
            .inferred_input = Some(index);
    }

    /// Only a conflict on the provisional binding is conditional. A copied
    /// or shadowing name never acquires the original declaration's slot.
    pub(super) fn check_input_use(
        &self,
        name: &str,
        result: Result<(), TypeError>,
    ) -> Result<(), TypeError> {
        let Err(error) = result else {
            return Ok(());
        };
        if let Some(inputs) = &self.inferred_inputs
            && let Some(index) = self
                .bindings
                .get(&Text::from(name))
                .and_then(|b| b.inferred_input)
        {
            // One precise counterexample is sufficient regardless of how
            // many branches would violate the same parameter obligation.
            let issue = match error {
                TypeError::MovedValueUsed {
                    name,
                    moved_at,
                    used_at,
                } => Conflict::Use(name, None, moved_at, used_at),
                TypeError::PartiallyMovedValue {
                    name,
                    moved_field,
                    moved_at,
                    used_at,
                } => Conflict::Use(name, Some(moved_field), moved_at, used_at),
                TypeError::AffineValueInLoop {
                    name,
                    binding_span,
                    use_span,
                } => Conflict::Loop(name, binding_span, use_span),
                other => return Err(other),
            };
            let _ = inputs[index].violation.set(Heap::new(issue));
            return Ok(());
        }
        Err(error)
    }

    pub(crate) fn check_index_available(
        &self,
        name: &str,
        index: usize,
        site: Span,
    ) -> Result<(), TypeError> {
        if self.can_access_index(name, index) {
            return Ok(());
        }
        self.check_input_use(
            name,
            Err(TypeError::MovedValueUsed {
                name: format!("{name}.{index}").into(),
                moved_at: site,
                used_at: site,
            }),
        )
    }

    /// An early exit disappears from the continuation's ordinary must-use
    /// merge, so remember an outstanding linear obligation at that exit.
    pub(crate) fn observe_inferred_exit(&mut self, closure: RefId, exit: Span) {
        let Some(inputs) = &mut self.inferred_inputs else {
            return;
        };
        if inputs.is_empty() {
            return;
        }
        for binding in self.bindings.values() {
            if let Some(index) = binding.inferred_input
                && inputs[index].closure == closure
                && !binding.definitely_consumed
            {
                inputs[index].unconsumed.get_or_insert(exit);
            }
        }
    }

    /// A let-bound transfer receives its own uses. The lexical owner and
    /// final substitution remain those of the closure that supplied it.
    pub(crate) fn inferred_origin(&self, source: &str) -> Maybe<(RefId, Span)> {
        let inputs = self.inferred_inputs.as_ref()?;
        let index = self.bindings.get(&Text::from(source))?.inferred_input?;
        Some((inputs[index].closure, inputs[index].end))
    }

    pub(super) fn finish_bindings(&mut self, indices: List<usize>) {
        let Some(inputs) = &mut self.inferred_inputs else {
            return;
        };
        for index in indices {
            let input = &mut inputs[index];
            if let Some(binding) = self.bindings.get(&input.name)
                && binding.inferred_input == Some(index)
            {
                if !binding.definitely_consumed {
                    input.unconsumed.get_or_insert(input.end);
                }
                self.bindings.remove(&input.name);
            }
        }
    }
}
