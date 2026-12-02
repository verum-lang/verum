//! Materialize language coercions using shared emitted storage facts.
use super::{CodegenResult, VbcCodegen};
use crate::array_storage::ArrayResultFact;
use crate::instruction::Reg;
use crate::types::TypeRef;

pub(super) use crate::array_storage::ArrayResultFacts;

impl VbcCodegen {
    pub(super) fn nominal_array_element<'a>(&self, destination: &'a TypeRef) -> Option<&'a TypeRef> {
        let TypeRef::Instantiated { base, args } = destination else { return None };
        let index = self.declared_runtime_carrier(*base)?.array_construction_element_parameter()?;
        args.get(index)
    }

    pub(super) fn array_literal_element<'a>(&self, target: &'a TypeRef) -> Option<&'a TypeRef> {
        target.fixed_array_parts().map(|(element, _)| element)
            .or_else(|| target.runtime_array_element())
            .or_else(|| self.nominal_array_element(target))
    }

    /// Only the callable's structural contract selects conversion. Expression
    /// hints belong to initializers/arguments/fields and are not return targets.
    pub(super) fn materialize_list_return(&mut self, source: Reg) -> CodegenResult<Reg> {
        let (returns_list, element) = match self.ctx.return_type.as_ref() {
            Some(target @ TypeRef::Instantiated { .. }) => self.nominal_array_element(target)
                .map(|element| (true, Some(element.clone())))
                .unwrap_or((false, None)),
            Some(TypeRef::Concrete(base)) => (
                self.declared_runtime_carrier(*base)
                    .and_then(|carrier| carrier.array_construction_element_parameter()).is_some(),
                None,
            ),
            _ => (false, None),
        };
        if returns_list
            && let Some(ArrayResultFact::Packed {
                width,
                float,
                count,
            }) = self.ctx.array_result_facts.get(source)
        {
            // Zero is known empty storage, which still needs a growable List.
            let signed_bits = element.as_ref().and_then(|ty| self.array_element_signed_bits(ty));
            self.emit_unpack_packed_into_list(source, width, float, count, signed_bits, element.as_ref())
        } else {
            Ok(source)
        }
    }
}
