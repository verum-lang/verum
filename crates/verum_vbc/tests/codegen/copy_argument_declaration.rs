//! Declaration probes must not consume an unrelated match subject.
use super::*;
use crate::types::TypeId;
use verum_common::ResourceDiscipline;

#[test]
fn forwarded_argument_observes_only_its_selected_binding() {
    let mut cg = VbcCodegen::new();
    let number = cg.ctx.registers.alloc_local("number", false);
    let label = cg.ctx.registers.alloc_local("label", false);
    let number_ty = TypeRef::Concrete(TypeId::INT);
    let label_ty = TypeRef::Concrete(TypeId::TEXT);
    for (reg, ty) in [(number, &number_ty), (label, &label_ty)] {
        cg.ctx
            .registers
            .value_uses
            .set_type(reg, ty.clone(), ResourceDiscipline::Unrestricted);
    }

    // Keep both keys in the same map and query both directions. A scan
    // observing candidates before a match necessarily fails one direction.
    for (name, src, ty, other, sibling) in [
        ("number", number, number_ty, "label", label),
        ("label", label, label_ty, "number", number),
    ] {
        cg.ctx.registers.track_return_owner(name);
        cg.ctx.registers.track_return_owner(other);
        let start = cg.ctx.instructions.len();
        let dst = cg.ctx.registers.alloc_fresh();
        cg.ctx.emit(Instruction::Mov { dst, src });
        assert_eq!(
            cg.copy_argument_declaration(dst, start, cg.ctx.instructions.len()),
            Some(ty)
        );
        assert_eq!(cg.ctx.registers.unobserved_retiring_owner(name, None), None);
        assert_eq!(
            cg.ctx.registers.unobserved_retiring_owner(other, None),
            Some(sibling)
        );
        assert!(cg.ctx.lookup_var(other).is_some());
        assert_eq!(
            cg.ctx.registers.unobserved_retiring_owner(other, None),
            None
        );
    }
}
