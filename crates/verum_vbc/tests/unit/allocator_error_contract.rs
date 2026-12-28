use super::*;
use crate::{
    interpreter::heap,
    module::{FunctionDescriptor, VbcModule},
    types::{FieldDescriptor, TypeDescriptor, TypeKind, TypeRef, VariantDescriptor, VariantKind},
};
use std::sync::Arc;

#[test]
fn inline_allocation_keys_track_the_registered_lowerings() {
    use crate::instruction::CbgrSubOpcode as C;
    use crate::intrinsics::registry::{
        AllocationIntrinsic, CodegenStrategy, INTRINSIC_REGISTRY, InlineSequenceId as S,
    };

    for (op, sequence) in [
        (C::Alloc, S::CbgrAlloc),
        (C::AllocZeroed, S::CbgrAllocZeroed),
        (C::ReallocInternal, S::CbgrRealloc),
    ] {
        let key = AllocationIntrinsic::from_cbgr(op.to_byte()).unwrap();
        let declaration = INTRINSIC_REGISTRY.lookup(key.marker()).unwrap();
        assert!(AllocationIntrinsic::from_marker(declaration.name) == Some(key));
        assert!(matches!(
            declaration.strategy,
            CodegenStrategy::InlineSequence(actual) if actual == sequence
        ));
    }
    for op in [C::AllocateUser, C::ReallocUser, C::Dealloc] {
        assert!(AllocationIntrinsic::from_cbgr(op.to_byte()).is_none());
    }
    assert!(AllocationIntrinsic::from_marker("cbgr_allocate").is_none());
}

#[test]
fn allocation_failure_uses_the_intrinsic_result_owner_and_declared_tag() {
    let mut module = VbcModule::new("allocation_client".into());
    let name = module.intern_string("AllocError");
    let actual = module.intern_string("StorageFailure");
    let intrinsic = module.intern_string("cbgr_alloc");
    let variant = module.intern_string("InvalidSize");
    let field = module.intern_string("size");
    let owner = TypeId(3017);
    module.types.push(TypeDescriptor {
        name,
        id: TypeId(3016),
        ..Default::default()
    });
    module.types.push(TypeDescriptor {
        name: actual,
        id: owner,
        kind: TypeKind::Sum,
        variants: smallvec::smallvec![VariantDescriptor {
            name: variant,
            tag: 7,
            kind: VariantKind::Record,
            fields: smallvec::smallvec![FieldDescriptor {
                name: field,
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            }],
            ..Default::default()
        }],
        ..Default::default()
    });
    module.add_function(FunctionDescriptor {
        intrinsic_name: Some(intrinsic),
        return_type: TypeRef::Instantiated {
            base: TypeId::RESULT,
            args: vec![TypeRef::Concrete(TypeId::INT), TypeRef::Concrete(owner)],
        },
        ..Default::default()
    });
    let mut state = InterpreterState::new(Arc::new(module));
    let operation = AllocatingOperation::Intrinsic("cbgr_alloc");
    let result = make_alloc_err(&mut state, operation, AllocationFailure::InvalidSize, -8).unwrap();
    // Both objects were allocated by this call and remain live in state's heap.
    unsafe {
        let outer = result.as_ptr::<u8>();
        assert_eq!(
            (*outer.cast::<heap::ObjectHeader>()).type_id,
            TypeId::RESULT
        );
        assert_eq!(
            heap::variant_tag(outer),
            verum_common::well_known_types::result_error_tag()
        );
        let payload = (*heap::variant_payload_ptr(outer, 0)).as_ptr::<u8>();
        assert_eq!((*payload.cast::<heap::ObjectHeader>()).type_id, owner);
        assert_eq!(heap::variant_tag(payload), 7);
        assert_eq!((*heap::variant_payload_ptr(payload, 0)).as_i64(), -8);
    }
    assert!(make_alloc_err(&mut state, operation, AllocationFailure::OutOfMemory, 64).is_err());
}

#[test]
fn allocation_declaration_evidence_distinguishes_missing_conflicting_and_erased() {
    use crate::allocation_result::error_variant;
    let mut module = VbcModule::new("client".into());
    let marker = module.intern_string("cbgr_alloc");
    let op = AllocatingOperation::Intrinsic("cbgr_alloc");
    let refusal = |m: &VbcModule| error_variant(m, op, AllocationFailure::InvalidSize).unwrap_err();
    let result = |id| TypeRef::Instantiated {
        base: TypeId::RESULT,
        args: vec![
            TypeRef::Concrete(TypeId::PTR),
            TypeRef::Concrete(TypeId(id)),
        ],
    };
    module.add_function(FunctionDescriptor {
        name: marker,
        return_type: result(3017),
        ..Default::default()
    });
    assert!(refusal(&module).contains("no retained declaration"));
    module.functions[0].intrinsic_name = Some(marker);
    assert!(refusal(&module).contains("missing Result error owner"));
    module.functions[0].semantic_return = Some(result(3018));
    assert!(refusal(&module).contains("inconsistent Result"));
    module.functions[0].semantic_return = Some(result(3017));
    module.add_function(FunctionDescriptor {
        intrinsic_name: Some(marker),
        return_type: result(3018),
        ..Default::default()
    });
    assert!(refusal(&module).contains("conflicting Result"));
    module.functions[1].return_type = TypeRef::Concrete(TypeId::RESULT);
    assert!(refusal(&module).contains("concrete Result error in ABI"));
}
