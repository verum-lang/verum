use super::TypeChecker;
use crate::ty::{RecordReceiver, Type};
use crate::{Result, TypeError};
use verum_ast::{Pattern, PatternKind, Span, source_signature};
use verum_common::{List, Text};

pub(super) fn invalid((span, message): (Span, Text)) -> TypeError {
    TypeError::OtherWithCodeSpanned { code: "E312".into(), msg: message, span }
}

impl TypeChecker {
    /// A scoped borrow has a local lifetime. Reading the referent can still
    /// produce values with independent lifetimes.
    pub(super) fn bind_scoped_parameter(&mut self, pattern: &Pattern, span: Span) -> Result<()> {
        let PatternKind::Ident { name, .. } = &pattern.kind else {
            return Err(TypeError::UnknownRecordOrigin { span });
        };
        if self.ctx.env.scope_parameter_borrow(&name.name).is_none() {
            return Err(TypeError::UnknownRecordOrigin { span });
        }
        self.current_function_params.remove(&name.name);
        Ok(())
    }

    pub(super) fn protocol_scoped_inputs(&self, protocol: &Text, member: &Text) -> List<usize> {
        self.protocol_checker.read().get_protocol_definition(protocol)
            .and_then(|protocol| protocol.methods.get(member))
            .and_then(|method| method.scope.as_ref())
            .map(|scope| scope.scoped_inputs.clone()).unwrap_or_default()
    }

    /// A callable's ABI type alone erases the promise. Only the selected
    /// declaration, including an open protocol's verified calling convention,
    /// can constrain what a call retains.
    pub(super) fn selected_scoped_inputs(&self, call: Span) -> Result<List<usize>> {
        if let Some(selected) = self.type_registry.bound_member(call) {
            return Ok(self.protocol_scoped_inputs(&selected.protocol, &selected.name));
        }
        let mut scoped = match self.type_registry.callable_declaration(call) {
            Some((_, declaration)) => source_signature::scoped_borrow_operands(declaration).map_err(invalid)?,
            None => List::new(),
        };
        for &index in self.type_registry.inherited_scoped_inputs(call) {
            if !scoped.contains(&index) {
                scoped.push(index);
            }
        }
        Ok(scoped)
    }

    /// A scoped callee can return or store loans already held by the input.
    /// Results and writes use the same observed bound for each possible referent.
    pub(super) fn scoped_argument_loans(
        &mut self, places: &[RecordReceiver], payload: &Type, span: Span,
    ) -> Result<List<RecordReceiver>> {
        let mut origins = List::new();
        if !self.carries_stored_loan(payload) { return Ok(origins); }
        if places.is_empty() { return Err(TypeError::UnknownRecordOrigin { span }); }
        for place in places {
            let known = self.ctx.env.storage_has_payload_origins(place.binding)
                && self.check_payload_origin_observation(place, span);
            if known && let Some(loans) = self.ctx.env.referent_value_origins(place) {
                origins.extend(loans);
            } else {
                origins.push(place.clone());
            }
        }
        Ok(origins)
    }
}
