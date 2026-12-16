use super::*;
use crate::types::{TypeId, TypeParamId};

fn generic(id: u16) -> TypeRef { TypeRef::Generic(TypeParamId(id)) }

fn projection(base: TypeRef) -> TypeRef {
    TypeRef::AssociatedProjection {
        base: Box::new(base), qualifier: None, assoc: "Member".into(), args: Default::default(),
    }
}

#[test]
fn selected_member_definitions_reject_conflicting_premises_and_cycles() {
    let cg = VbcCodegen::new();
    let member = projection(TypeRef::Concrete(TypeId::U8));
    let int = TypeRef::Concrete(TypeId::INT);
    let text = TypeRef::Concrete(TypeId::TEXT);
    let mut selected = DeclarationEqualities::with_members(
        &cg, List::from_iter([(member.clone(), int.clone())]),
    ).unwrap();
    assert!(selected.add(&cg, member.clone(), text.clone()).is_err());
    assert_eq!(selected.normalize(&cg, &member).unwrap(), int);
    let other = DeclarationEqualities::with_members(
        &cg, List::from_iter([(member.clone(), text.clone())]),
    ).unwrap();
    assert_eq!(other.normalize(&cg, &member).unwrap(), text);
    assert!(DeclarationEqualities::with_members(&cg, List::from_iter([
        (member.clone(), int), (member.clone(), text)
    ])).is_err());
    assert!(DeclarationEqualities::with_members(&cg, List::from_iter([
        (member.clone(), TypeRef::Slice(Box::new(member)))
    ])).is_err());
}

#[test]
fn a_nested_projection_rewrites_only_its_complete_subject() {
    let cg = VbcCodegen::new();
    let item = projection(generic(0));
    let nested = projection(item.clone());
    let result = TypeRef::Concrete(TypeId::INT);
    let mut equalities = DeclarationEqualities::default();
    equalities.add(&cg, nested.clone(), result.clone()).unwrap();
    assert_eq!(equalities.normalize(&cg, &item).unwrap(), item);
    assert_eq!(equalities.normalize(&cg, &nested).unwrap(), result);
    let foreign = projection(projection(generic(1)));
    assert_eq!(equalities.normalize(&cg, &foreign).unwrap(), foreign);

    // An independent premise can still refine the base of an earlier rule.
    let refined = TypeRef::Concrete(TypeId::BOOL);
    equalities.add(&cg, item, refined.clone()).unwrap();
    assert_eq!(equalities.normalize(&cg, &projection(refined)).unwrap(), result);
    assert!(equalities.add(&cg, nested, TypeRef::Concrete(TypeId::TEXT)).is_err());
}

#[test]
fn matching_another_equation_does_not_make_a_finite_definition_recursive() {
    let cg = VbcCodegen::new();
    let from = projection(generic(0));
    let to = projection(generic(1));
    let result = TypeRef::Concrete(TypeId::INT);
    let scope = DeclarationEqualities::with_members(&cg, List::from_iter([
        (from.clone(), to.clone()),
        (projection(from.clone()), result.clone()),
    ])).unwrap();
    assert_eq!(scope.normalize(&cg, &from).unwrap(), to);
    assert_eq!(scope.normalize(&cg, &projection(to)).unwrap(), result);
}

#[test]
fn equality_substitution_lifts_outer_parameters_under_nested_binders() {
    let codegen = VbcCodegen::new();
    let mut equalities = DeclarationEqualities::default();
    equalities.add(&codegen, generic(0), TypeRef::Concrete(TypeId::INT)).unwrap();
    let value = TypeRef::Rank2Function {
        is_async: false, type_param_count: 1,
        params: [generic(0), generic(1)].into(),
        return_type: Box::new(TypeRef::Rank2Function {
            is_async: false, type_param_count: 2,
            params: [generic(0), generic(1), generic(2), generic(3)].into(),
            return_type: Box::new(generic(2)), contexts: Default::default(),
        }), contexts: Default::default(),
    };
    let TypeRef::Rank2Function { params, return_type, .. } = equalities.normalize(&codegen, &value).unwrap()
        else { panic!("rank-2 function remains quantified") };
    assert_eq!(params, [generic(0), TypeRef::Concrete(TypeId::INT)]);
    let TypeRef::Rank2Function { params, return_type, .. } = *return_type else { panic!("nested binder") };
    assert_eq!(params, [generic(0), generic(1), generic(2), TypeRef::Concrete(TypeId::INT)]);
    assert_eq!(*return_type, generic(2));

    let mut equalities = DeclarationEqualities::default();
    equalities.add(&codegen, projection(generic(0)), TypeRef::Concrete(TypeId::BOOL)).unwrap();
    let value = TypeRef::Rank2Function {
        is_async: false, type_param_count: 1,
        params: [projection(generic(0)), projection(generic(1))].into(),
        return_type: Box::new(TypeRef::Concrete(TypeId::UNIT)), contexts: Default::default(),
    };
    let TypeRef::Rank2Function { params, .. } = equalities.normalize(&codegen, &value).unwrap()
        else { panic!("rank-2 projection") };
    assert_eq!(params, [projection(generic(0)), TypeRef::Concrete(TypeId::BOOL)]);
}

#[test]
fn equality_normalization_is_bounded_on_the_ordinary_test_stack() {
    let codegen = VbcCodegen::new();
    let equalities = DeclarationEqualities::default();
    let nested = |depth| (0..depth).fold(TypeRef::Concrete(TypeId::INT), |ty, _| TypeRef::Slice(Box::new(ty)));
    let valid = nested(24);
    assert_eq!(equalities.normalize(&codegen, &valid).unwrap(), valid);
    let error = equalities.normalize(&codegen, &nested(MAX_TYPE_REF_DEPTH)).unwrap_err().to_string();
    assert!(error.contains("declared type equality exceeds the depth limit"), "{error}");
    let wide = TypeRef::Tuple((0..MAX_TYPE_REF_NODES).map(|_| TypeRef::Concrete(TypeId::INT)).collect());
    let error = equalities.normalize(&codegen, &wide).unwrap_err().to_string();
    assert!(error.contains("declared type equality exceeds the component limit"), "{error}");
}

#[test]
fn protocol_member_substitution_uses_the_formal_receiver_before_instantiation() {
    use crate::mono::TypeSubstitution;
    let mut substitution = TypeSubstitution::empty();
    for id in [0, 1] {
        substitution.bind(TypeParamId(id), TypeRef::Concrete(TypeId::INT));
    }
    let members = [("Member".to_owned(), generic(0))].into();
    let receiver = TypeParamId(1);
    // Both outer parameters become Int. Only the second declared the equation.
    // The local binder keeps its own projection. The caller's replacement
    // becomes slot 1 underneath it and does not undergo the Int substitution.
    let ty = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1,
        params: vec![projection(generic(0)), projection(generic(1)), projection(generic(2))],
        return_type: Box::new(TypeRef::Tuple(vec![projection(generic(2))])),
        contexts: Default::default(),
    };
    let TypeRef::Rank2Function { params, return_type, .. } =
        substitution.apply_with_members(&ty, Some((receiver, &members))).unwrap()
    else { panic!("rank-2 signature"); };
    assert_eq!(params, [projection(generic(0)), projection(TypeRef::Concrete(TypeId::INT)), generic(1)]);
    assert_eq!(*return_type, TypeRef::Tuple(vec![generic(1)]));
}

#[test]
fn partial_operands_keep_caller_ids_rigid_and_do_not_infer_from_nested_members() {
    use crate::mono::TypeSubstitution;

    let mut cg = VbcCodegen::new();
    for (name, id) in [("First", 0), ("Second", 7)] {
        cg.ctx.current_generic_param_ids.insert(name.into(), id);
    }
    let integer = TypeRef::Concrete(TypeId::INT);
    let nested = |arg, receiver| {
        TypeRef::Tuple(vec![arg, TypeRef::Slice(Box::new(projection(receiver)))])
    };
    let pattern = nested(generic(7), generic(0));
    let mut selected = TypeSubstitution::empty();
    for receiver in [generic(0), generic(7)] {
        let actual = nested(integer.clone(), receiver);
        assert!(!cg.bind_source_declaration(&pattern, &actual, &mut selected));
        assert!(selected.is_empty(), "a rejected member leaked a sibling binding");
    }

    // Caller slot 7 is the receiver witness. Binding callee slot 7 to Int
    // must not substitute into that witness a second time.
    selected.bind(TypeParamId(0), generic(7));
    let wrong = nested(integer.clone(), generic(0));
    assert!(!cg.bind_source_declaration(&pattern, &wrong, &mut selected));
    assert!(selected.get(TypeParamId(7)).is_none());
    let actual = nested(integer.clone(), generic(7));
    assert!(cg.bind_source_declaration(&pattern, &actual, &mut selected));
    assert_eq!(selected.get(TypeParamId(0)), Some(&generic(7)));
    assert_eq!(selected.get(TypeParamId(7)), Some(&integer));
}

#[test]
fn operand_equations_use_independent_evidence_even_after_the_projection() {
    use crate::mono::TypeSubstitution;

    let mut cg = VbcCodegen::new();
    cg.ctx.current_generic_param_ids.insert("Outer".into(), 7);
    let boolean = TypeRef::Concrete(TypeId::BOOL);
    let mut equations = DeclarationEqualities::default();
    equations.add(&cg, projection(generic(7)), boolean.clone()).unwrap();
    cg.current_type_equalities = equations;

    // Under the local binder, indices 1 and 8 denote callee slot 0 and
    // caller slot 7. The return type supplies independent receiver evidence.
    let ranked = |member, receiver| TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1,
        params: vec![generic(0), member],
        return_type: Box::new(receiver),
        contexts: Default::default(),
    };
    let formal = ranked(projection(generic(1)), generic(1));
    for (actual, accepted) in [
        (ranked(boolean.clone(), generic(8)), true),
        (ranked(TypeRef::Concrete(TypeId::INT), generic(8)), false),
        (ranked(boolean, generic(0)), false),
    ] {
        let mut selected = TypeSubstitution::empty();
        assert_eq!(cg.bind_source_declaration(&formal, &actual, &mut selected), accepted);
        if accepted {
            assert_eq!(selected.get(TypeParamId(0)), Some(&generic(7)));
        } else {
            assert!(selected.is_empty());
        }
    }
}
