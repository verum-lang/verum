use super::*;
use crate::types::TypeId;

#[test]
fn record_projection_does_not_reserve_generic_indices() {
    let mut reserved = BTreeSet::new();
    reserve_indices(
        &TypeRef::Tuple(vec![
            TypeRef::RecordFieldProjection {
                owner: TypeId(7),
                ordinal: 0,
            },
            TypeRef::RecordFieldProjection {
                owner: TypeId(2048),
                ordinal: u32::MAX,
            },
            TypeRef::Generic(TypeParamId(3)),
        ]),
        &mut reserved,
    )
    .unwrap();
    assert_eq!(reserved, BTreeSet::from([3]));
}

#[test]
fn a_receiver_obeys_the_same_node_budget_as_a_replacement() {
    let mut substitution = SourceTypeSubstitution::default();
    substitution.insert(
        "Data".into(),
        ImplReceiverWitness {
            ty: TypeRef::Generic(TypeParamId(1)),
            semantic: true,
        },
    );
    let node_limit = crate::types::MAX_TYPE_REF_NODES;
    for (width, accepted) in [(node_limit - 1, true), (node_limit, false)] {
        let receiver = TypeRef::Tuple(vec![TypeRef::Generic(TypeParamId(0)); width]);
        let result = substitution.elaborate(&HashMap::new(), Some(&receiver), |scope, _| {
            let private = scope["Data"];
            assert_ne!(private, 0);
            assert_ne!(private, 1);
            Ok(TypeRef::Generic(TypeParamId(private)))
        });
        if accepted {
            assert_eq!(result.unwrap(), TypeRef::Generic(TypeParamId(1)));
        } else {
            assert!(result.unwrap_err().to_string().contains("type node limit"));
        }
    }
}
