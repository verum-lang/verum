//! Verify the selected scalar witnesses on the actual member, never on a
//! declaration sidecar or on the textual spelling of an intrinsic alone.
use super::CoreMetadata;
use crate::core_metadata_index::{CoreMetadataIndex, MetadataLookup};
use verum_ast::FunctionDecl;
use verum_common::Text;
use verum_vbc::{Instruction, Reg, TypeRef};

fn archived_scalar_transfer_impl<M: MetadataLookup>(
    meta: &M,
    owner: &Text,
    source: &FunctionDecl,
) -> Option<()> {
    let name = verum_common::qualified_name::qualify_module_name(owner, &source.name.name);
    let selected = meta.md_function(name.as_str())?;
    if selected.name != name
        || selected.parent_type.is_some()
        || selected
            .origin_module_path
            .as_ref()
            .unwrap_or(&selected.module_path)
            != owner
        || selected.source_signature.as_deref() != Some(source)
    {
        return None;
    }
    let module = meta.md_paired_member(meta.md_runtime_archive()?, &selected.module_path)?;
    let mut targets = module
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| module.get_string(f.name) == Some(name.as_str()));
    let (slot, f) = targets.next()?;
    let [param] = f.params.as_slice() else {
        return None;
    };
    let [s, d] = f.type_params.as_slice() else {
        return None;
    };
    if targets.next().is_some()
        || f.id.0 as usize != slot
        || f.parent_type.is_some()
        || !f.has_source_body
        || f.source_signature.as_deref() != Some(source)
        || !f.contexts.is_empty()
        || module
            .function_variants
            .iter()
            .any(|v| v.function_id == f.id)
        || s.id == d.id
        || param.type_ref != TypeRef::Generic(s.id)
        || f.return_type != TypeRef::Generic(d.id)
        || f.semantic_params.as_deref() != Some(&[Some(param.type_ref.clone())][..])
        || f.semantic_return.as_ref() != Some(&f.return_type)
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let bytes = module
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)?;
    let mut offset = 0;
    let mut next = || verum_vbc::bytecode::decode_instruction(bytes, &mut offset).ok();
    let entry = match next()? {
        Instruction::TryBegin { .. } => next()?,
        op => op,
    };
    let Instruction::ScalarBitcast {
        src: Reg(0),
        source,
        target,
        ..
    } = entry
    else {
        return None;
    };
    (source == param.type_ref && target == f.return_type).then_some(())
}

impl CoreMetadata {
    /// Only a mandatory entry operation on the selected parameter and result
    /// witnesses establishes this contradiction. No callee spelling is special.
    pub(crate) fn archived_scalar_transfer(
        &self,
        owner: &Text,
        source: &FunctionDecl,
    ) -> Option<()> {
        archived_scalar_transfer_impl(self, owner, source)
    }
}

impl CoreMetadataIndex {
    pub(crate) fn archived_scalar_transfer(
        &self,
        owner: &Text,
        source: &FunctionDecl,
    ) -> Option<()> {
        archived_scalar_transfer_impl(self, owner, source)
    }
}
