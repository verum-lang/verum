//! A free caller slot must survive a deferred sibling's local binder.
use verum_vbc::const_sequence::ConstSequence;
use verum_vbc::types::{
    DynamicAssociatedBinding, DynamicProtocolType, MAX_TYPE_REF_DEPTH, ProtocolApplication,
    ProtocolId, TypeId, TypeParamId, TypeRef,
};

fn slot(id: u16) -> TypeRef {
    TypeRef::Generic(TypeParamId(id))
}

fn rank(output: TypeRef) -> TypeRef {
    TypeRef::Rank2Function {
        type_param_count: 2,
        params: [slot(0), slot(1)].into_iter().collect(),
        return_type: Box::new(output),
        contexts: Default::default(),
        is_async: false,
    }
}

fn protocol(arg: TypeRef) -> ProtocolApplication {
    ProtocolApplication {
        protocol: ProtocolId(42),
        args: [arg].into_iter().collect(),
    }
}

fn object(bound: TypeRef, owner: TypeRef, value: TypeRef) -> TypeRef {
    TypeRef::Dynamic(DynamicProtocolType {
        bounds: [protocol(bound)].into_iter().collect(),
        bindings: [DynamicAssociatedBinding {
            owner: protocol(owner),
            member: "Item".into(),
            value,
        }]
        .into_iter()
        .collect(),
    })
}

#[test]
fn dynamic_and_rank_binders_are_local_to_each_branch() {
    let closed = rank(object(slot(0), slot(1), slot(2)));
    assert!(!closed.is_generic());
    for index in 0..3 {
        let mut slots = [slot(0), slot(1), slot(2)];
        slots[index] = slot(3);
        let [bound, owner, value] = slots;
        assert!(rank(object(bound, owner, value)).is_generic());
    }
    assert!(!object(slot(0), slot(0), rank(slot(2))).is_generic());
    assert!(object(slot(0), slot(0), rank(slot(3))).is_generic());
    // The return branch is visited first. It must not bind the parameter.
    let function = |arg| TypeRef::Function {
        params: [arg].into_iter().collect(),
        return_type: Box::new(closed.clone()),
        contexts: Default::default(),
        is_async: false,
    };
    assert!(function(slot(0)).is_generic());
    assert!(!rank(function(slot(1))).is_generic());
    assert!(rank(function(slot(2))).is_generic());
}

#[test]
fn associated_arguments_qualifiers_and_receiver_are_independent() {
    let projection = |[base, arg, qualifier]: [TypeRef; 3]| TypeRef::AssociatedProjection {
        base: Box::new(base),
        assoc: "Member".into(),
        args: [arg].into_iter().collect(),
        qualifier: Some(protocol(qualifier)),
    };
    assert!(!rank(projection([slot(0), slot(1), slot(0)])).is_generic());
    for index in 0..3 {
        let mut slots = [slot(0), slot(1), slot(0)];
        slots[index] = slot(2);
        assert!(rank(projection(slots)).is_generic());
    }
    assert!(
        rank(TypeRef::RecordFieldProjection {
            owner: TypeId(1200),
            ordinal: 1
        })
        .is_generic()
    );
}

#[test]
fn unary_chains_keep_pending_arguments_and_closed_values_distinct() {
    for tuple in [false, true] {
        let wrap = |child: Option<TypeRef>| {
            let args = child.into_iter().collect();
            if tuple {
                TypeRef::Tuple(args)
            } else {
                TypeRef::Instantiated {
                    base: TypeId(1202),
                    args,
                }
            }
        };
        assert!(!wrap(None).is_generic());
        assert!(!wrap(Some(rank(slot(1)))).is_generic());
        assert!(wrap(Some(slot(0))).is_generic());
        assert!(!rank(wrap(Some(slot(1)))).is_generic());
        assert!(rank(wrap(Some(slot(2)))).is_generic());
        for right in [wrap(None), wrap(Some(rank(slot(0))))] {
            let neighbors = TypeRef::Tuple([slot(0), right].into_iter().collect());
            assert!(neighbors.is_generic());
        }
    }
    let chain = |leaf| {
        (0..MAX_TYPE_REF_DEPTH - 4).fold(leaf, |inner, index| match index % 3 {
            0 => TypeRef::Reference {
                inner: Box::new(inner),
                mutability: Default::default(),
                tier: Default::default(),
            },
            1 => TypeRef::Array {
                element: Box::new(inner),
                length: 4,
            },
            _ => TypeRef::Slice(Box::new(inner)),
        })
    };
    let ty = |arg, leaf| TypeRef::Instantiated {
        base: TypeId(1201),
        args: [
            arg,
            TypeRef::Tuple(
                [
                    TypeRef::ConstValue(3),
                    TypeRef::ConstSequence(ConstSequence::Integers([1, 2].into())),
                    chain(leaf),
                ]
                .into_iter()
                .collect(),
            ),
        ]
        .into_iter()
        .collect(),
    };
    let int = TypeRef::Concrete(TypeId::INT);
    assert!(!ty(int.clone(), int.clone()).is_generic());
    assert!(ty(slot(0), int.clone()).is_generic());
    assert!(ty(int, slot(0)).is_generic());
}
