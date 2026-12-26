//! Exercise both the bounded signature walk and the directional contract walk.
use verum_vbc::{
    TypeId, TypeRef,
    parameter_convention::validate_callable_contract as check,
    types::{MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES, TypeParamId},
};

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const BOOL: TypeRef = TypeRef::Concrete(TypeId::BOOL);

fn function(params: impl IntoIterator<Item = TypeRef>, result: TypeRef) -> TypeRef {
    TypeRef::Function {
        is_async: false,
        params: params.into_iter().collect(),
        return_type: Box::new(result),
        contexts: Default::default(),
    }
}

fn ranked(params: impl IntoIterator<Item = TypeRef>, result: TypeRef) -> TypeRef {
    TypeRef::Rank2Function {
        type_param_count: 1,
        is_async: false,
        params: params.into_iter().collect(),
        return_type: Box::new(result),
        contexts: Default::default(),
    }
}

fn unresolved(provided: &TypeRef, expected: &TypeRef, detail: &str) {
    assert_eq!(
        check(provided, expected).unwrap_err().as_str(),
        format!("callable ownership has an unresolved semantic signature ({detail})"),
    );
}

#[test]
fn every_parameter_and_the_result_survive_growth() {
    for width in [0, 1, 2, 31] {
        let expected = function(vec![INT; width], INT);
        check(&expected, &expected).unwrap();
        assert!(check(&function(vec![INT; width], BOOL), &expected).is_err());
        for index in 0..width {
            let mut params = vec![INT; width];
            params[index] = BOOL;
            assert!(check(&function(params, INT), &expected).is_err());
        }
    }
}

#[test]
fn nested_callbacks_keep_parameter_and_result_variance() {
    for width in [0, 1, 2, 31] {
        let sync = function(vec![INT; width], INT);
        let mut asynchronous = sync.clone();
        let TypeRef::Function { is_async, .. } = &mut asynchronous else {
            unreachable!()
        };
        *is_async = true;
        let outer = |arg, result| {
            let mut params = vec![INT; width];
            params.push(arg);
            function(params, result)
        };
        let expected = outer(sync.clone(), asynchronous.clone());
        let provided = outer(asynchronous.clone(), sync.clone());
        check(&provided, &expected).unwrap();
        assert!(check(&outer(sync.clone(), sync), &provided).is_err());
        assert!(check(&outer(asynchronous.clone(), asynchronous), &provided).is_err());
    }
}

#[test]
fn diagnostics_check_producer_then_result_then_parameters_right_to_left() {
    let free = TypeRef::Generic(TypeParamId(0));
    let projection = TypeRef::RecordFieldProjection {
        owner: TypeId::INT,
        ordinal: 0,
    };
    let bad_consumer = function(vec![], projection.clone());
    for width in [1, 2, 31] {
        let mut params = vec![free.clone(); width];
        params[width - 1] = projection.clone();
        unresolved(
            &function(params.clone(), free.clone()),
            &bad_consumer,
            "return type: unbound type parameter",
        );
        unresolved(
            &function(params, INT),
            &bad_consumer,
            &format!("parameter {width}: unresolved record field type"),
        );
    }
}

#[test]
fn rank_two_binders_never_escape_to_pending_siblings() {
    let local = TypeRef::Generic(TypeParamId(0));
    let outer = TypeRef::Generic(TypeParamId(1));
    for width in [1, 2, 31] {
        let nested = ranked(vec![local.clone(); width], outer.clone());
        let closed = ranked(vec![local.clone(); width], nested.clone());
        check(&closed, &closed).unwrap();
        let wrong = ranked(
            vec![local.clone(); width],
            ranked(vec![local.clone(); width], local.clone()),
        );
        assert!(check(&wrong, &closed).is_err());
        let mut params = vec![local.clone(); width];
        params[0] = outer.clone();
        unresolved(
            &closed,
            &ranked(params, nested),
            "parameter 1: unbound type parameter",
        );
    }
}

#[test]
fn depth_and_total_node_budgets_include_the_root_and_result() {
    let chain = |n| (0..n).fold(INT, |child, _| function(vec![INT], child));
    let at_limit = chain(MAX_TYPE_REF_DEPTH - 1);
    check(&at_limit, &at_limit).unwrap();
    unresolved(
        &chain(MAX_TYPE_REF_DEPTH),
        &at_limit,
        "return type: type nesting limit exceeded",
    );
    let wide = function(vec![INT; MAX_TYPE_REF_NODES - 2], INT);
    check(&wide, &wide).unwrap();
    unresolved(
        &wide,
        &function(vec![INT; MAX_TYPE_REF_NODES - 1], INT),
        "signature: type size limit exceeded",
    );
}
