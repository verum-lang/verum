//! Reject contradictions that are already visible before native emission.
//! This is a diagnostic pass. Its success never proves that an unknown
//! carrier has a readable header or permits skipping a CBGR check.
use super::{InstructionFlow, LlvmLoweringError, Result};
use verum_common::Map;
use verum_vbc::{Instruction as I, TypeId, VbcModule};

impl InstructionFlow {
    pub(in crate::llvm) fn check_variant_borrows(
        &self,
        module: &VbcModule,
        body: &[I],
    ) -> Result<()> {
        if !body
            .iter()
            .any(|op| matches!(op, I::GetVariantDataRef { .. }))
        {
            return Ok(());
        }
        // Only same-block producers with a known, unchanged carrier. A new
        // entry, an aliasing operation or an unknown write kills all facts.
        // Record instruction offsets instead of duplicating each descriptor.
        let mut origins: Map<u16, usize> = Map::new();
        let mut boundaries = self.starts.iter().copied().peekable();
        let mut start = 0;
        for (pc, op) in body.iter().enumerate() {
            if boundaries.peek() == Some(&pc) {
                boundaries.next();
                start = pc;
            }
            if !self.reachable[pc] {
                continue;
            }
            match op {
                I::MakeVariant { dst, .. }
                | I::MakeVariantTyped { dst, .. }
                | I::LoadNil { dst }
                | I::LoadUnit { dst }
                | I::LoadI { dst, .. }
                | I::LoadSmallI { dst, .. }
                | I::LoadTrue { dst }
                | I::LoadFalse { dst } => {
                    origins.insert(dst.0, pc);
                }
                I::Mov { dst, src } => {
                    if let Some(origin) = origins.get(&src.0).copied() {
                        origins.insert(dst.0, origin);
                    } else {
                        origins.remove(&dst.0);
                    }
                }
                I::GetVariantDataRef {
                    dst,
                    variant,
                    field,
                } => {
                    // Read the source before killing a reused destination.
                    let source = origins.get(&variant.0).copied();
                    origins.remove(&dst.0);
                    let Some(origin) = source.filter(|&index| index >= start) else {
                        continue;
                    };
                    let invalid = |reason: &str| {
                        LlvmLoweringError::unsupported(format!(
                            "GetVariantDataRef at instruction {pc}, producer {origin}, field {field}: {reason}"
                        ))
                    };
                    let (tag, count) = match &body[origin] {
                        I::MakeVariant {
                            tag, field_count, ..
                        } => (*tag, *field_count),
                        I::MakeVariantTyped {
                            type_id,
                            tag,
                            field_count,
                            ..
                        } => {
                            verum_vbc::validate::validate_variant_layout(
                                module,
                                TypeId(*type_id),
                                *tag,
                                *field_count,
                            )
                            .map_err(|error| invalid(&error.to_string()))?;
                            (*tag, *field_count)
                        }
                        _ => return Err(invalid("a literal has no addressable variant payload")),
                    };
                    if *field >= count {
                        return Err(invalid(&format!("tag {tag} has only {count} fields")));
                    }
                }
                I::LoadK { dst, .. } | I::LoadF { dst, .. } | I::GetVariantData { dst, .. } => {
                    origins.remove(&dst.0);
                }
                I::Nop | I::SetVariantData { .. } => {}
                _ => start = pc + 1,
            }
        }
        Ok(())
    }
}
