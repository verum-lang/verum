#![cfg(feature = "codegen")]

use verum_vbc::{
    TypeId, TypeRef,
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::{ProtocolId, TypeParamId},
};

#[path = "fixtures/ranked_closure_invocations.rs"]
mod fixture;
use fixture::{SOURCE, compile};

fn function(async_: bool, args: Vec<TypeRef>, result: TypeRef) -> TypeRef {
    TypeRef::Function {
        is_async: async_,
        params: args,
        return_type: Box::new(result),
        contexts: Default::default(),
    }
}

#[test]
fn one_captured_family_executes_at_two_accumulator_types() {
    for source in [
        SOURCE.to_owned(),
        SOURCE.replace("step: move", "step: async move"),
        SOURCE.replace(
            "fn family<A>(increment: Int) -> Family<A>",
            "fn family<R>(increment: Int) -> Family<R>",
        ),
    ] {
        let module = compile(&source);
        let bytes = serialize_module(&module).unwrap();
        let wire = deserialize_module_validated(&bytes).unwrap();
        let descriptor = wire
            .functions
            .iter()
            .find(|f| f.invocation_type_params != 0)
            .unwrap();
        assert_eq!(descriptor.invocation_type_params, 1);
        assert_eq!(descriptor.closure_capture_count, Some(1));
        assert_eq!(descriptor.type_params.len(), 2);
        assert!(
            wire.resolve_callable_producer(descriptor.id, 1, &[])
                .is_err()
        );
        let int = TypeRef::Concrete(TypeId::INT);
        let boolean = TypeRef::Concrete(TypeId::BOOL);
        let formation = wire
            .resolve_callable_producer(descriptor.id, 1, std::slice::from_ref(&int))
            .unwrap();
        for accumulator in [int.clone(), boolean] {
            let sink = function(
                false,
                vec![accumulator.clone(), int.clone()],
                accumulator.clone(),
            );
            let invocation = function(true, vec![sink.clone()], sink);
            assert_eq!(
                wire.callable_invocation_arguments(&formation.signature, &invocation)
                    .unwrap()
                    .as_slice(),
                &[accumulator]
            );
        }
        for m in [module, wire] {
            let entry = m.find_function_by_name("ranked.probe").unwrap();
            let result = Interpreter::new(m.into()).execute_function(entry).unwrap();
            assert_eq!(result.try_as_i64(), Some(73));
        }
    }
}

#[test]
fn concrete_activations_come_from_the_selected_formation_and_the_call_type() {
    let module = compile(SOURCE);
    let graph = verum_vbc::mono::module_instantiations(&module).unwrap();
    let result = verum_vbc::mono::monomorphize_minimal(module, &graph)
        .unwrap()
        .module;
    let universal = result
        .functions
        .iter()
        .find(|f| f.invocation_type_params == 1)
        .unwrap();
    let int = TypeRef::Concrete(TypeId::INT);
    let boolean = TypeRef::Concrete(TypeId::BOOL);
    let numbers = result
        .specialized_function_id(universal.id, &[int.clone(), int.clone()])
        .unwrap();
    let flags = result
        .specialized_function_id(universal.id, &[int.clone(), boolean.clone()])
        .unwrap();
    assert_ne!(numbers, flags);
    assert!(
        result
            .specialized_function_id(universal.id, &[boolean, int])
            .is_none()
    );
    let reach = verum_vbc::reachability::analyze_with_roots(
        &result,
        &[result.find_function_by_name("ranked.probe").unwrap().0],
    )
    .unwrap();
    for id in [numbers, flags] {
        assert!(reach.reachable_ids.contains(&id.0));
        let selected = result.get_function(id).unwrap();
        assert_eq!(selected.closure_capture_count, Some(1));
        assert_eq!(selected.invocation_type_params, 0);
        assert!(selected.type_params.is_empty());
    }
}

#[test]
fn specializing_a_ranked_field_into_two_locals_retains_its_environment() {
    for source in [SOURCE.to_owned(), SOURCE.replace("async fn", "fn")] {
        let module = compile(&source);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for module in [module, wire] {
            let entry = module
                .find_function_by_name("ranked.probe_local_copies")
                .unwrap();
            let result = Interpreter::try_new_validated(module.into())
                .unwrap()
                .execute_function(entry)
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(73));
        }
    }
}

#[test]
fn a_ranked_field_requires_a_universal_producer_and_a_consistent_specialization() {
    let module = compile(SOURCE);
    let int = TypeRef::Concrete(TypeId::INT);
    let boolean = TypeRef::Concrete(TypeId::BOOL);
    let variable = TypeRef::Generic(TypeParamId(0));
    let family = TypeRef::Rank2Function {
        is_async: false,
        type_param_count: 1,
        params: vec![variable.clone()],
        return_type: Box::new(variable),
        contexts: Default::default(),
    };
    let fixed = function(false, vec![int.clone()], int.clone());
    assert!(module.validate_callable_contract(&fixed, &family).is_err());
    assert!(
        module
            .callable_invocation_arguments(&family, &function(false, vec![int.clone()], boolean))
            .is_err()
    );
    let async_family = match &family {
        TypeRef::Rank2Function {
            params,
            return_type,
            contexts,
            ..
        } => TypeRef::Rank2Function {
            is_async: true,
            type_param_count: 1,
            params: params.clone(),
            return_type: return_type.clone(),
            contexts: contexts.clone(),
        },
        _ => unreachable!(),
    };
    assert!(
        module
            .callable_invocation_arguments(&async_family, &fixed)
            .is_err()
    );
}

#[test]
fn formation_and_invocation_cannot_exchange_binders_or_relabel_an_older_image() {
    let module = compile(SOURCE);
    let index = module
        .functions
        .iter()
        .position(|f| f.invocation_type_params != 0)
        .unwrap();
    let desc = &module.functions[index];
    for corruption in 0..5 {
        let mut changed = module.clone();
        let f = &mut changed.functions[index];
        match corruption {
            0 => f.invocation_type_params = 3,
            1 => f.closure_capture_count = None,
            2 => f.type_params[1].id = f.type_params[0].id,
            3 => f.type_params[1].default = Some(TypeRef::Concrete(TypeId::INT)),
            4 => f.type_params[1].bounds.push(ProtocolId(0)),
            _ => unreachable!(),
        }
        assert!(serialize_module(&changed).is_err());
    }
    let mut relabelled = desc.clone();
    relabelled.invocation_type_params = 0;
    let hash = verum_vbc::value_use::ValueUsePlan::signature_hash;
    assert_ne!(hash(desc, &[]).unwrap(), hash(&relabelled, &[]).unwrap());
    let mut bytes = serialize_module(&module).unwrap();
    bytes[6..8].copy_from_slice(&127u16.to_le_bytes());
    assert!(
        deserialize_module_validated(&bytes)
            .unwrap_err()
            .to_string()
            .contains("locally quantified closure requires VBC minor 128")
    );
}
