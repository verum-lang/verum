//! Lifecycle validation uses the declared callable allowance, not type equality.
use verum_vbc::{TypeId, TypeRef, parameter_convention::validate_callable_contract};

fn function(is_async: bool, parameter: TypeRef, result: TypeRef) -> TypeRef {
    TypeRef::Function {
        is_async, params: vec![parameter], return_type: Box::new(result),
        contexts: Default::default(),
    }
}

fn scalar(is_async: bool) -> TypeRef {
    function(is_async, TypeRef::Concrete(TypeId::INT), TypeRef::Concrete(TypeId::INT))
}

#[cfg(feature = "codegen")]
#[test]
fn source_aliases_share_a_callable_contract_without_erasing_nominals_or_permissions() {
    use verum_vbc::types::{CbgrTier, Mutability};
    let source = include_str!("fixtures/callable_alias.vr");
    let ast = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let root = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&root).unwrap();
    for module in [root, verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap()] {
        let declared = |name| TypeRef::Concrete(module.types.iter()
            .find(|ty| module.get_string(ty.name) == Some(name)).unwrap().id);
        let int = TypeRef::Concrete(TypeId::INT);
        let callable = |input| function(false, input, int.clone());
        let nested = |input| TypeRef::Tuple(vec![TypeRef::Slice(Box::new(input))]);
        let plain = callable(nested(declared("Failure")));
        let alias = callable(nested(declared("RetryFailure")));
        assert!(module.validate_callable_contract(&plain, &alias).is_ok());
        assert!(module.validate_callable_contract(&alias, &plain).is_ok());
        for name in ["Status", "Positive"] {
            assert!(module.validate_callable_contract(&callable(declared(name)), &callable(int.clone())).is_err());
        }
        let borrow = |ty, access| callable(TypeRef::reference(ty, access, CbgrTier::Tier0));
        assert!(module.validate_callable_contract(&borrow(declared("RetryFailure"), Mutability::Mutable),
            &borrow(declared("Failure"), Mutability::Immutable)).is_err());
        let probe = module.functions.iter().find(|f| module.get_string(f.name).is_some_and(|n| n.rsplit('.').next() == Some("probe"))).unwrap().id;
        assert_eq!(verum_vbc::interpreter::Interpreter::new(module.into()).execute_function(probe).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn async_allowance_is_directional_and_keeps_exact_scalar_identity() {
    assert!(validate_callable_contract(&scalar(false), &scalar(true)).is_ok());
    assert!(validate_callable_contract(&scalar(true), &scalar(false)).is_err());
    for actual in [
        function(false, TypeRef::Concrete(TypeId::BOOL), TypeRef::Concrete(TypeId::INT)),
        function(false, TypeRef::Concrete(TypeId::INT), TypeRef::Concrete(TypeId::I32)),
    ] {
        assert!(validate_callable_contract(&actual, &scalar(true)).is_err());
    }
}

#[test]
fn nested_callable_parameters_and_results_have_opposite_variance() {
    let unit = TypeRef::Concrete(TypeId::UNIT);
    let accepts_sync = function(false, scalar(false), unit.clone());
    let accepts_async = function(false, scalar(true), unit.clone());
    assert!(validate_callable_contract(&accepts_async, &accepts_sync).is_ok());
    assert!(validate_callable_contract(&accepts_sync, &accepts_async).is_err());
    let returns_sync = function(false, unit.clone(), scalar(false));
    let returns_async = function(false, unit, scalar(true));
    assert!(validate_callable_contract(&returns_sync, &returns_async).is_ok());
    assert!(validate_callable_contract(&returns_async, &returns_sync).is_err());
}

#[test]
fn locally_quantified_callables_keep_the_declared_binders_and_variance() {
    use verum_vbc::types::TypeParamId;
    let variable = |index| TypeRef::Generic(TypeParamId(index));
    let family = |count, argument, result| TypeRef::Rank2Function {
        is_async: false,
        type_param_count: count,
        params: vec![argument],
        return_type: Box::new(result),
        contexts: Default::default(),
    };
    let module = verum_vbc::module::VbcModule::new("quantifiers".into());
    let identity = family(1, variable(0), variable(0));
    let accept = |provided: &TypeRef, expected: &TypeRef| {
        module.validate_callable_contract(provided, expected).is_ok()
    };
    assert!(accept(&identity, &identity));
    for other in [
        scalar(false),
        family(2, variable(0), variable(0)),
        family(1, variable(0), TypeRef::Concrete(TypeId::INT)),
        family(1, variable(0), variable(1)),
    ] {
        assert!(!accept(&other, &identity));
        assert!(!accept(&identity, &other));
    }

    // Inside the two binders, 0 names the inner type and 1 the outer.
    let nested = family(1, variable(0), family(1, variable(0), variable(1)));
    assert!(accept(&nested, &nested));
    assert!(!accept(&nested, &family(1, variable(0), identity)));
    let accepts_sync = family(1, function(false, variable(0), variable(0)), variable(0));
    let accepts_async = family(1, function(true, variable(0), variable(0)), variable(0));
    assert!(accept(&accepts_async, &accepts_sync));
    assert!(!accept(&accepts_sync, &accepts_async));
}

#[test]
fn a_complete_activation_is_evidence_for_one_binding_but_cannot_erase_the_family() {
    use verum_vbc::types::TypeParamId;
    let module = verum_vbc::module::VbcModule::new("bindings".into());
    let bound = TypeRef::Generic(TypeParamId(0));
    let family = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1,
        params: vec![bound.clone()],
        return_type: Box::new(bound),
        contexts: Default::default(),
    };
    assert!(module.validate_callable_binding(&family, &family).is_ok());
    assert!(module.callable_invocation_arguments(&family, &family).is_err());
    for ty in [TypeId::INT, TypeId::BOOL] {
        let witness = TypeRef::Concrete(ty);
        let instance = function(true, witness.clone(), witness.clone());
        for (a, b) in [(&family, &instance), (&instance, &family)] {
            assert!(validate_callable_contract(a, b).is_err());
            assert!(module.validate_callable_contract(a, b).is_err());
        }
        assert!(module.validate_callable_binding(&family, &instance).is_ok());
        assert!(module.validate_callable_binding(&instance, &family).is_err());
        assert_eq!(
            module.callable_invocation_arguments(&family, &instance).unwrap().as_slice(),
            &[witness],
        );
        assert!(module.callable_invocation_arguments(&instance, &instance).unwrap().is_empty());
    }
    let conflict = function(false, TypeRef::Concrete(TypeId::INT), TypeRef::Concrete(TypeId::BOOL));
    assert!(module.validate_callable_binding(&family, &conflict).is_err());
    assert!(module.callable_invocation_arguments(&family, &conflict).is_err());
}

#[test]
fn a_nested_local_parameter_cannot_escape_to_an_outer_activation() {
    use verum_vbc::types::TypeParamId;
    let module = verum_vbc::module::VbcModule::new("scopes".into());
    let var = |slot| TypeRef::Generic(TypeParamId(slot));
    let rank = |count, input, output| TypeRef::Rank2Function {
        is_async: false,
        type_param_count: count,
        params: vec![input],
        return_type: Box::new(output),
        contexts: Default::default(),
    };
    let int = TypeRef::Concrete(TypeId::INT);
    // The only occurrence of the outer type parameter is under the inner binder.
    let family = rank(1, rank(1, var(0), var(1)), int.clone());
    let good = function(false, rank(1, var(0), int.clone()), int.clone());
    assert_eq!(
        module.callable_invocation_arguments(&family, &good).unwrap().as_slice(),
        std::slice::from_ref(&int),
    );
    let escaped = function(false, rank(1, var(0), var(0)), int.clone());
    let missing = rank(2, rank(1, var(0), var(1)), int.clone());
    let free = rank(1, rank(1, var(0), var(2)), int);
    for (producer, call) in [(&family, &escaped), (&missing, &good), (&free, &good)] {
        assert!(module.validate_callable_binding(producer, call).is_err());
        assert!(module.callable_invocation_arguments(producer, call).is_err());
    }
}

#[test]
fn specialization_tracks_variance_under_nested_ranked_parameters() {
    use verum_vbc::types::TypeParamId;
    let module = verum_vbc::module::VbcModule::new("variance".into());
    let bound = |index| TypeRef::Generic(TypeParamId(index));
    let family = |is_async, parameter, result| TypeRef::Rank2Function {
        is_async,
        type_param_count: 1,
        params: vec![parameter],
        return_type: Box::new(result),
        contexts: Default::default(),
    };
    let int = TypeRef::Concrete(TypeId::INT);
    // One binding of outer X must serve in both the callback argument and
    // the callback result, under two independent inner Y binders.
    let producer = |accepts_async, returns_async| family(
        false,
        family(accepts_async, bound(0), bound(1)),
        family(returns_async, bound(0), bound(1)),
    );
    let call = |arg_async, result_async| function(
        false,
        family(arg_async, bound(0), int.clone()),
        family(result_async, bound(0), int.clone()),
    );
    let provided = producer(true, false);
    assert_eq!(
        module.callable_invocation_arguments(&provided, &call(false, true)).unwrap().as_slice(),
        std::slice::from_ref(&int),
    );
    assert!(module.callable_invocation_arguments(&producer(false, false), &call(true, false)).is_err());
    assert!(module.callable_invocation_arguments(&producer(true, true), &call(true, false)).is_err());
    let inconsistent = function(
        false,
        family(false, bound(0), int.clone()),
        family(true, bound(0), TypeRef::Concrete(TypeId::BOOL)),
    );
    assert!(module.callable_invocation_arguments(&provided, &inconsistent).is_err());
}

#[test]
fn malformed_local_binders_do_not_hide_in_invariant_components() {
    let malformed = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 0,
        params: vec![],
        return_type: Box::new(TypeRef::Concrete(TypeId::UNIT)),
        contexts: Default::default(),
    };
    let contract = function(false, TypeRef::Tuple(vec![malformed]), TypeRef::Concrete(TypeId::UNIT));
    let reason = validate_callable_contract(&contract, &contract).unwrap_err();
    assert!(reason.contains("parameter 1: rank-2 function has no local type parameters"));
}

#[test]
fn nominal_context_and_reference_components_remain_invariant() {
    use verum_vbc::types::{CbgrTier, ContextRef, Mutability};
    let reference = |inner| TypeRef::Reference {
        inner: Box::new(inner), mutability: Mutability::Mutable, tier: CbgrTier::Tier0,
    };
    let unit = TypeRef::Concrete(TypeId::UNIT);
    let left = function(false, reference(scalar(false)), unit.clone());
    let right = function(false, reference(scalar(true)), unit.clone());
    assert!(validate_callable_contract(&left, &right).is_err());
    assert!(validate_callable_contract(&right, &left).is_err());
    let left = function(false, TypeRef::Concrete(TypeId(9001)), unit.clone());
    let right = function(false, TypeRef::Concrete(TypeId(9002)), unit);
    assert!(validate_callable_contract(&left, &right).is_err());
    let mut contextual = scalar(false);
    let TypeRef::Function { contexts, .. } = &mut contextual else { unreachable!() };
    contexts.push(ContextRef(3));
    assert!(validate_callable_contract(&contextual, &scalar(false)).is_err());
    assert!(validate_callable_contract(&scalar(false), &contextual).is_err());
}

#[test]
fn unresolved_and_over_budget_signatures_do_not_gain_a_contract() {
    use verum_vbc::types::{MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES, TypeParamId};
    let unresolved = function(false, TypeRef::Generic(TypeParamId(0)), TypeRef::Concrete(TypeId::INT));
    assert!(validate_callable_contract(&unresolved, &unresolved).is_err());
    let mut deep = TypeRef::Concrete(TypeId::INT);
    for _ in 0..MAX_TYPE_REF_DEPTH { deep = TypeRef::Slice(Box::new(deep)); }
    let deep = function(false, deep, TypeRef::Concrete(TypeId::UNIT));
    assert!(validate_callable_contract(&deep, &deep).is_err());
    let wide = TypeRef::Function {
        is_async: false,
        params: vec![TypeRef::Concrete(TypeId::INT); MAX_TYPE_REF_NODES],
        return_type: Box::new(TypeRef::Concrete(TypeId::UNIT)),
        contexts: Default::default(),
    };
    assert!(validate_callable_contract(&wide, &wide).is_err());
}
