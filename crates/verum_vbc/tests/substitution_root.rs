//! Top-level substitutions use the same simultaneous binding as nested ones.
use verum_common::const_value::MAX_SEQUENCE_DEPTH;
use verum_vbc::{
    const_sequence::ConstSequence,
    mono::{SubstitutionError, TypeSubstitution},
    types::{MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES, TypeId, TypeParamId, TypeRef},
};

const SLOT: TypeParamId = TypeParamId(73);
const ROOT: TypeRef = TypeRef::Generic(SLOT);

fn array(element: TypeRef, size: TypeRef) -> TypeRef {
    TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: [element, size].into_iter().collect(),
    }
}

#[test]
fn the_current_binding_wins_once_even_when_its_id_is_also_bound() {
    let mut env = TypeSubstitution::empty();
    let other = TypeParamId(u16::MAX);
    env.bind(other, TypeRef::Concrete(TypeId::BOOL));
    assert_eq!(env.apply(&ROOT).unwrap(), ROOT);
    for value in [
        TypeRef::Concrete(TypeId::INT),
        TypeRef::Generic(other),
        TypeRef::ConstValue(i64::MIN),
        ROOT,
        TypeRef::RecordFieldProjection {
            owner: TypeId(1200),
            ordinal: 3,
        },
        TypeRef::Concrete(TypeId::TEXT),
    ] {
        env.bind(SLOT, value.clone());
        assert_eq!(env.apply(&ROOT).unwrap(), value);
        if !matches!(value, TypeRef::Generic(_)) {
            assert_eq!(env.apply(&value).unwrap(), value);
        }
    }
}

#[test]
fn composite_arguments_keep_caller_slots_but_still_normalize_extents() {
    let mut env = TypeSubstitution::empty();
    let element = TypeRef::Generic(TypeParamId(0));
    let extent = TypeRef::Generic(TypeParamId(1));
    env.bind(TypeParamId(0), TypeRef::Concrete(TypeId::BOOL));
    env.bind(TypeParamId(1), TypeRef::ConstValue(10));
    let symbolic = array(element.clone(), extent);
    env.bind(SLOT, symbolic.clone());
    assert_eq!(env.apply(&ROOT).unwrap(), symbolic);
    assert_eq!(
        env.apply(&symbolic).unwrap(),
        TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::BOOL)),
            length: 10,
        }
    );
    env.bind(SLOT, array(element.clone(), TypeRef::ConstValue(0)));
    assert_eq!(
        env.apply(&ROOT).unwrap(),
        TypeRef::Array {
            element: Box::new(element.clone()),
            length: 0,
        }
    );
    for invalid in [TypeRef::ConstValue(-1), TypeRef::Concrete(TypeId::INT)] {
        env.bind(SLOT, array(element.clone(), invalid));
        assert_eq!(env.apply(&ROOT), Err(SubstitutionError::InvalidArrayExtent));
    }
}

#[test]
fn a_root_replacement_starts_at_depth_zero_and_uses_the_full_node_budget() {
    let mut env = TypeSubstitution::empty();
    let leaf = TypeRef::Concrete(TypeId::INT);
    let at_depth = (1..MAX_TYPE_REF_DEPTH).fold(leaf.clone(), |ty, _| TypeRef::Slice(Box::new(ty)));
    env.bind(SLOT, at_depth.clone());
    assert_eq!(env.apply(&ROOT).unwrap(), at_depth);
    env.bind(SLOT, TypeRef::Slice(Box::new(at_depth)));
    assert_eq!(env.apply(&ROOT), Err(SubstitutionError::TypeDepthLimit));
    let wide = |n| TypeRef::Tuple(std::iter::repeat_n(leaf.clone(), n).collect());
    env.bind(SLOT, wide(MAX_TYPE_REF_NODES - 1));
    assert_eq!(env.apply(&ROOT).unwrap(), wide(MAX_TYPE_REF_NODES - 1));
    env.bind(SLOT, wide(MAX_TYPE_REF_NODES));
    assert_eq!(env.apply(&ROOT), Err(SubstitutionError::TypeNodeLimit));
}

#[test]
fn a_closed_argument_still_checks_payloads_before_array_materialization() {
    let mut env = TypeSubstitution::empty();
    let nested = (0..MAX_SEQUENCE_DEPTH).fold(ConstSequence::Integers([1].into()), |seq, _| {
        ConstSequence::Arrays([seq].into())
    });
    let invalid = TypeRef::ConstSequence(nested);
    env.bind(SLOT, invalid.clone());
    assert_eq!(env.apply(&ROOT), Err(SubstitutionError::ConstSequenceLimit));
    let bad_array = array(TypeRef::Concrete(TypeId::INT), TypeRef::ConstValue(-1));
    let argument = TypeRef::Tuple([bad_array, invalid].into_iter().collect());
    env.bind(SLOT, argument);
    assert_eq!(env.apply(&ROOT), Err(SubstitutionError::ConstSequenceLimit));
}
