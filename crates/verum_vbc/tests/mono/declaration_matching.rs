use super::*;
use crate::types::{CbgrTier, Mutability, TypeParamId};

fn generic(id: u16) -> TypeRef {
    TypeRef::Generic(TypeParamId(id))
}

#[test]
fn declaration_matching_keeps_yielding_distinct_from_sync() {
    let callback = |is_async, output| TypeRef::Function {
        is_async,
        params: vec![],
        return_type: Box::new(output),
        contexts: Default::default(),
    };
    for is_async in [false, true] {
        let pattern = callback(is_async, generic(0));
        let actual = callback(is_async, TypeRef::Concrete(TypeId::INT));
        let mut bindings = TypeSubstitution::empty();
        assert!(match_declared_types(&pattern, &actual, &mut bindings));
        assert_eq!(bindings.apply(&pattern).unwrap(), actual);
        assert!(!match_declared_types(
            &pattern, &callback(!is_async, TypeRef::Concrete(TypeId::INT)),
            &mut TypeSubstitution::empty(),
        ));
    }
}

#[test]
fn sparse_actual_generics_preserve_their_caller_scope() {
    let pattern = TypeRef::Tuple(vec![generic(0), generic(7), generic(0)]);
    let actual = TypeRef::Tuple(vec![generic(0x8000), generic(2), generic(0x8000)]);
    let mut bindings = TypeSubstitution::empty();
    assert!(match_declared_types(&pattern, &actual, &mut bindings));
    assert_eq!(bindings.get(TypeParamId(0)), Some(&generic(0x8000)));
    assert_eq!(bindings.get(TypeParamId(7)), Some(&generic(2)));
    assert_eq!(bindings.apply(&pattern).unwrap(), actual);
    assert!(!match_declared_types(
        &generic(0),
        &generic(2),
        &mut bindings
    ));
}

#[test]
fn repeated_bindings_and_structural_qualifiers_must_agree() {
    let repeated = TypeRef::Tuple(vec![generic(0), generic(0)]);
    assert!(!match_declared_types(
        &repeated,
        &TypeRef::Tuple(vec![generic(7), generic(8)]),
        &mut TypeSubstitution::empty()
    ));
    assert!(!match_declared_types(
        &repeated,
        &TypeRef::Tuple(vec![generic(7)]),
        &mut TypeSubstitution::empty()
    ));
    let reference = |mutability, tier, inner| TypeRef::Reference {
        inner: Box::new(inner),
        mutability,
        tier,
    };
    let expected = reference(Mutability::Mutable, CbgrTier::Tier0, generic(0));
    assert!(match_declared_types(
        &expected,
        &reference(Mutability::Mutable, CbgrTier::Tier0, generic(0x8000)),
        &mut TypeSubstitution::empty()
    ));
    for actual in [
        reference(Mutability::Immutable, CbgrTier::Tier0, generic(0x8000)),
        reference(Mutability::Mutable, CbgrTier::Tier2, generic(0x8000)),
    ] {
        assert!(!match_declared_types(
            &expected,
            &actual,
            &mut TypeSubstitution::empty()
        ));
    }
    let array = |element, length| TypeRef::Array {
        element: Box::new(element),
        length,
    };
    assert!(match_declared_types(
        &array(generic(0), 3),
        &array(generic(7), 3),
        &mut TypeSubstitution::empty()
    ));
    assert!(!match_declared_types(
        &array(generic(0), 3),
        &array(generic(7), 4),
        &mut TypeSubstitution::empty()
    ));
}

#[test]
fn concrete_unifier_still_refuses_unresolved_actuals() {
    let mut bindings = TypeSubstitution::empty();
    assert!(!unify(&generic(0), &generic(7), &mut bindings));
    assert!(bindings.get(TypeParamId(0)).is_none());
    assert!(!unify(
        &TypeRef::Tuple(vec![generic(0)]),
        &TypeRef::Tuple(vec![generic(0x8000)]),
        &mut bindings
    ));
    assert!(unify(
        &generic(0),
        &TypeRef::Concrete(TypeId::INT),
        &mut bindings
    ));
}

#[test]
fn dynamic_protocol_matching_unshifts_outer_generics_and_rejects_escaping_self() {
    use crate::types::{DynamicProtocolType, ProtocolApplication, ProtocolId};

    let dyn_app = |arg: TypeRef| {
        TypeRef::Dynamic(DynamicProtocolType {
            bounds: verum_common::List::from_iter([ProtocolApplication {
                protocol: ProtocolId(29),
                args: vec![arg],
            }]),
            bindings: verum_common::List::new(),
        })
    };

    // Inside `dyn AppFuture<Msg>`, existential `Self` occupies index 0 and outer `Msg` (0) is shifted to index 1.
    let pattern = dyn_app(generic(1));
    let actual_same_binder = dyn_app(generic(1));
    let mut bindings = TypeSubstitution::empty();
    assert!(match_declared_types(&pattern, &actual_same_binder, &mut bindings));
    assert_eq!(bindings.get(TypeParamId(0)), Some(&generic(0)));
    assert_eq!(bindings.apply(&pattern).unwrap(), actual_same_binder);

    // Concrete instantiation: `dyn AppFuture<Int>` binds outer `Msg = Int`.
    let actual_int = dyn_app(TypeRef::Concrete(TypeId::INT));
    let mut concrete_bindings = TypeSubstitution::empty();
    assert!(unify(&pattern, &actual_int, &mut concrete_bindings));
    assert_eq!(concrete_bindings.get(TypeParamId(0)), Some(&TypeRef::Concrete(TypeId::INT)));

    // Negative control (skolem escape): `dyn AppFuture<Self>` (Generic(0) inside Dynamic)
    // must NEVER bind outer `Msg` to the existential `Self` binder.
    let escaping_self = dyn_app(generic(0));
    let mut bad_bindings = TypeSubstitution::empty();
    assert!(!match_declared_types(&pattern, &escaping_self, &mut bad_bindings));
    assert!(bad_bindings.get(TypeParamId(0)).is_none());
}
