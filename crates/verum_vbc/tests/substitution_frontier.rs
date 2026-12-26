use verum_vbc::mono::{SubstitutionError as Error, TypeSubstitution, lift_free_parameters};
use verum_vbc::types::{
    DynamicProtocolType, MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES, ProtocolApplication, ProtocolId,
    TypeId, TypeParamId, TypeRef,
};

fn int() -> TypeRef {
    TypeRef::Concrete(TypeId::INT)
}

fn var(id: u16) -> TypeRef {
    TypeRef::Generic(TypeParamId(id))
}

fn tuple(items: impl IntoIterator<Item = TypeRef>) -> TypeRef {
    TypeRef::Tuple(items.into_iter().collect())
}

fn chain(depth: usize) -> TypeRef {
    (0..depth).fold(int(), |v, _| TypeRef::Slice(Box::new(v)))
}

fn rank(arg: TypeRef, out: TypeRef) -> TypeRef {
    TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1,
        params: [arg].into_iter().collect(),
        return_type: Box::new(out),
        contexts: Default::default(),
    }
}

#[test]
fn lifo_keeps_the_same_first_failure_between_branches() {
    let lift = || var(u16::MAX);
    let limit = || chain(MAX_TYPE_REF_DEPTH);
    let overflow = Error::GenericIndexOverflow {
        index: u16::MAX,
        shift: 1,
    };
    assert_eq!(
        lift_free_parameters(&tuple([lift(), int(), limit()]), 1),
        Err(Error::TypeDepthLimit)
    );
    assert_eq!(
        lift_free_parameters(&tuple([limit(), int(), lift()]), 1),
        Err(overflow.clone())
    );
    // The rightmost branch has a child but left siblings are still on the stack.
    assert_eq!(
        lift_free_parameters(&tuple([limit(), int(), tuple([lift()])]), 1),
        Err(overflow)
    );
}

#[test]
fn dynamic_subject_counts_metadata_and_pending_neighbors() {
    fn object(count: usize) -> TypeRef {
        TypeRef::Dynamic(DynamicProtocolType {
            bounds: std::iter::once(ProtocolApplication {
                protocol: ProtocolId(42),
                args: std::iter::repeat_n(int(), count).collect(),
            })
            .collect(),
            bindings: Default::default(),
        })
    }
    // Outer tuple, int, object and one bound also count.
    let exact = tuple([int(), object(MAX_TYPE_REF_NODES - 4)]);
    assert_eq!(TypeSubstitution::empty().apply(&exact).unwrap(), exact);
    assert_eq!(
        TypeSubstitution::empty().apply(&tuple([int(), object(MAX_TYPE_REF_NODES - 3)])),
        Err(Error::TypeNodeLimit)
    );
}

#[test]
fn shadowed_ids_are_lifted_once_and_never_substituted_twice() {
    let mut env = TypeSubstitution::empty();
    env.bind(TypeParamId(37), var(0));
    env.bind(TypeParamId(0), int());
    let ty = tuple([var(0), rank(var(0), var(38)), var(37)]);
    assert_eq!(
        env.apply(&ty).unwrap(),
        tuple([int(), rank(var(0), var(1)), var(0)])
    );
    env.bind(TypeParamId(37), var(u16::MAX));
    assert_eq!(
        env.apply(&ty),
        Err(Error::GenericIndexOverflow {
            index: u16::MAX,
            shift: 1
        })
    );
}

#[test]
fn siblings_and_nested_unary_replacements_share_a_budget() {
    let mut env = TypeSubstitution::empty();
    let ty = tuple([int(), tuple([var(9)]), int()]);
    env.bind(TypeParamId(9), chain(MAX_TYPE_REF_DEPTH - 3));
    assert_eq!(
        env.apply(&ty).unwrap(),
        tuple([int(), tuple([chain(MAX_TYPE_REF_DEPTH - 3)]), int()])
    );
    env.bind(TypeParamId(9), chain(MAX_TYPE_REF_DEPTH - 2));
    assert_eq!(env.apply(&ty), Err(Error::TypeDepthLimit));
}

#[test]
fn repeated_invocations_at_one_site_do_not_reuse_evidence() {
    let mut env = TypeSubstitution::empty();
    let ty = TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: [int(), var(2)].into_iter().collect(),
    };
    for n in [17, -1, 0, 28] {
        env.bind(TypeParamId(2), TypeRef::ConstValue(n));
        let out = env.apply(&ty);
        if n < 0 {
            assert_eq!(out, Err(Error::InvalidArrayExtent));
        } else {
            assert_eq!(
                out.unwrap(),
                TypeRef::Array {
                    element: Box::new(int()),
                    length: n as u64
                }
            );
        }
    }
}

#[test]
fn qualified_associated_arguments_and_unchanged_record_projection() {
    fn projected(base: TypeRef, arg: TypeRef, qualification: TypeRef) -> TypeRef {
        TypeRef::AssociatedProjection {
            base: Box::new(base),
            args: [arg].into_iter().collect(),
            qualifier: Some(ProtocolApplication {
                protocol: ProtocolId(74),
                args: [qualification].into_iter().collect(),
            }),
            assoc: "Member".into(),
        }
    }
    let record = TypeRef::RecordFieldProjection {
        owner: TypeId(2048),
        ordinal: u32::MAX,
    };
    let mut subst = TypeSubstitution::empty();
    subst.bind(TypeParamId(0), int());
    let ty = projected(record.clone(), var(0), var(0));
    assert_eq!(
        subst.apply(&ty).unwrap(),
        projected(record.clone(), int(), int())
    );
    let overflow = projected(record.clone(), chain(MAX_TYPE_REF_DEPTH), var(u16::MAX));
    assert_eq!(
        lift_free_parameters(&overflow, 1),
        Err(Error::GenericIndexOverflow {
            index: u16::MAX,
            shift: 1
        })
    );
    let deep = projected(record, var(u16::MAX), chain(MAX_TYPE_REF_DEPTH));
    assert_eq!(lift_free_parameters(&deep, 1), Err(Error::TypeDepthLimit));
}

#[test]
fn invalid_extent_and_late_sibling_favor_structural_error() {
    let array = TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: [int(), TypeRef::ConstValue(-3)].into_iter().collect(),
    };
    let subst = TypeSubstitution::empty();
    assert_eq!(subst.apply(&array), Err(Error::InvalidArrayExtent));
    assert_eq!(
        subst.apply(&tuple([array, chain(MAX_TYPE_REF_DEPTH)])),
        Err(Error::TypeDepthLimit)
    );
}

#[test]
fn frontier_accounts_for_the_cursor_before_examining_any_child() {
    // The tuple itself uses one node. Its last child would overflow on a
    // lift, but an oversized frontier must be rejected before we visit it.
    let fields =
        std::iter::repeat_n(int(), MAX_TYPE_REF_NODES - 1).chain(std::iter::once(var(u16::MAX)));
    assert_eq!(
        lift_free_parameters(&tuple(fields), 1),
        Err(Error::TypeNodeLimit)
    );
}
