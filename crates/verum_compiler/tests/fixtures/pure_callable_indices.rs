use super::{consumer_errors_in, produce, publish};
use verum_ast::{TypeKind, decl::FunctionParamKind};
use verum_common::Text;

#[test]
fn retained_pure_callbacks_keep_their_contract_across_both_import_paths() {
    let api = "module archive.equalities;
        public fn apply(f:pure fn(Int,Int)->Int,x:Int,y:Int)->Int{f(x,y)}
        public type Family is protocol {
            pure fn at(x:Int)->Type;
            fn choose(&self, f:pure fn(Int)->Int, x:Int, w:Self.at(f(x)))->Self.at(f(x)){w}
        };";
    for interface in [false, true] {
        let module = produce(api, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let retained = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&retained).unwrap();
        let sig = metadata
            .functions
            .get(&Text::from("archive.equalities.apply"))
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap();
        let FunctionParamKind::Regular { ty, .. } = &sig.params[0].kind else {
            panic!("callback input")
        };
        assert!(
            matches!(&ty.kind, TypeKind::PureCallable(inner) if inner.kind.permits_callable_purity())
        );
        for eager in [false, true] {
            for (kind, ok) in [
                ("pure fn(Int,Int)->Int", true),
                ("fn(Int,Int)->Int", false),
                ("async fn(Int,Int)->Int", false),
                ("pure fn(Int,Int)->Bool", false),
            ] {
                let client = format!("fn run(f:{kind})->Int{{archive.equalities.apply(f,11,27)}}");
                let failures = consumer_errors_in("client.pure", &metadata, &client, eager);
                assert_eq!(
                    failures.is_empty(),
                    ok,
                    "{interface}, {eager}, {client}, {failures:?}"
                );
            }
            for (observed, ok) in [("f(x)", true), ("g(x)", false), ("f(y)", false)] {
                let client = format!(
                    "fn run<C:archive.equalities.Family>(c:&C,f:pure fn(Int)->Int,g:pure fn(Int)->Int,x:Int,y:Int,w:C.at(f(x)))->C.at({observed}){{c.choose(f,x,w)}}"
                );
                let failures = consumer_errors_in("client.pure", &metadata, &client, eager);
                assert_eq!(
                    failures.is_empty(),
                    ok,
                    "{interface}, {eager}, {client}, {failures:?}"
                );
            }
        }
        for variant in 0..3 {
            let mut bad = sig.clone();
            let FunctionParamKind::Regular { ty, .. } = &mut bad.params[0].kind else {
                unreachable!()
            };
            let TypeKind::PureCallable(inner) = &mut ty.kind else {
                unreachable!()
            };
            match variant {
                0 => inner.kind = TypeKind::Int,
                1 => {
                    let TypeKind::Function { is_async, .. } = &mut inner.kind else {
                        unreachable!()
                    };
                    *is_async = true;
                }
                _ => inner.kind = TypeKind::PureCallable(inner.clone()),
            }
            assert!(
                verum_ast::source_signature::validate_source_signature(&bad, false)
                    .unwrap_err()
                    .contains("synchronous Verum function")
            );
        }
        let mut stale = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        stale[8..12].copy_from_slice(&37_u32.to_le_bytes());
        assert!(
            verum_types::core_metadata::decode_metadata(&stale)
                .unwrap_err()
                .contains("unsupported metadata schema")
        );
        for minor in [128u16, 129] {
            let mut lowered = bytes.clone();
            lowered[6..8].copy_from_slice(&minor.to_le_bytes());
            let err = verum_vbc::deserialize::deserialize_module_validated(&lowered).unwrap_err();
            assert!(
                err.to_string()
                    .contains("pure callable types require VBC 2.130"),
                "{err}"
            );
        }
    }
}

#[test]
fn pure_callback_result_storage_is_checked_at_every_import() {
    use verum_ast::source_signature::{
        checked_callable_results, validate_published_source_signature,
    };
    use verum_ast::ty::{CallableResultCondition, WherePredicateKind};

    let provider = "module archive.equalities;
        public fn chain<R>(first:pure fn(Int)->Int, second:pure fn(Int)->R)->fn(Int)->R {
            move |value:Int| -> R { second(first(value)) }
        }
        public fn keep<R>(f:pure fn(Int)->R)->pure fn(Int)->R { f }";
    for interface in [false, true] {
        let module = produce(provider, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let restored = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&restored).unwrap();
        let sidecar = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let decoded = verum_types::core_metadata::decode_metadata(&sidecar).unwrap();
        for eager in [false, true] {
            let unchanged =
                "fn saved(f:pure fn(Int)->&Int)->pure fn(Int)->&Int{archive.equalities.keep(f)}";
            let failures = consumer_errors_in("client.maps", &decoded, unchanged, eager);
            assert!(failures.is_empty(), "{interface}, {eager}, {failures:?}");
            for (kind, result, diagnostic) in [
                ("pure fn(Int)->Int", "Int", None),
                ("pure fn(Int)->&Int", "&Int", Some("E312")),
                ("fn(Int)->Int", "Int", Some("E400")),
                ("async fn(Int)->Int", "Int", Some("E400")),
            ] {
                let client = format!(
                    "fn test(f:pure fn(Int)->Int,g:{kind})->fn(Int)->{result}{{archive.equalities.chain(f,g)}}"
                );
                let failures = consumer_errors_in("client.maps", &decoded, &client, eager);
                match diagnostic {
                    None => assert!(failures.is_empty(), "{client}, {failures:?}"),
                    Some(code) => assert!(
                        failures.iter().any(|message| message.starts_with(code)),
                        "{interface}, {eager}, {client}, {failures:?}"
                    ),
                }
            }
        }
        let function = |name: &str| {
            restored
                .functions
                .iter()
                .filter_map(|f| f.source_signature.as_ref())
                .find(|f| f.name.as_str() == name)
                .unwrap()
        };
        let chain = function("chain");
        assert_eq!(
            checked_callable_results(chain),
            Some(
                [CallableResultCondition {
                    parameter: 0,
                    source: None
                }]
                .as_slice()
            )
        );
        assert_eq!(
            checked_callable_results(function("keep")),
            Some([].as_slice())
        );

        for case in ["erased", "ordinary", "protocol", "outside", "duplicate"] {
            let mut invalid = chain.clone();
            let rows = &mut invalid.generic_where_clause.as_mut().unwrap().predicates;
            let index = rows
                .iter()
                .position(|p| matches!(p.kind, WherePredicateKind::PureCallableResults(_)))
                .unwrap();
            match case {
                "erased" => {
                    rows.remove(index);
                }
                "duplicate" => rows.push(rows[index].clone()),
                "protocol" => rows[index].kind = WherePredicateKind::ProtocolPureCallableResults,
                "ordinary" => {
                    let WherePredicateKind::PureCallableResults(conditions) = &rows[index].kind
                    else {
                        unreachable!()
                    };
                    rows[index].kind = WherePredicateKind::CallableResults(conditions.clone());
                }
                _ => {
                    let WherePredicateKind::PureCallableResults(conditions) = &mut rows[index].kind
                    else {
                        unreachable!()
                    };
                    conditions[0].parameter = 7;
                }
            }
            assert!(
                validate_published_source_signature(&invalid, false).is_err(),
                "{case}"
            );
        }
        let mut lowered = bytes;
        lowered[6..8].copy_from_slice(&133u16.to_le_bytes());
        let failure = verum_vbc::deserialize::deserialize_module_validated(&lowered).unwrap_err();
        assert!(
            failure.to_string().contains("require VBC 2.134"),
            "{failure}"
        );
        let mut stale = sidecar;
        stale[8..12].copy_from_slice(&40u32.to_le_bytes());
        assert!(
            verum_types::core_metadata::decode_metadata(&stale)
                .unwrap_err()
                .contains("unsupported metadata schema")
        );
    }
}

#[test]
fn static_and_protocol_factories_retain_callback_result_storage_at_selection() {
    let provider = "module archive.equalities;
        public type Factory is ();
        implement Factory {
            public fn keep<R>(f:pure fn(Int)->R)->pure fn(Int)->R { f }
            public fn chain<R>(x:pure fn(Int)->Int, f:pure fn(Int)->R)->fn(Int)->R {
                move |n:Int| -> R { f(x(n)) }
            }
        }
        public type Binder is protocol {
            fn choose<A,B>(f:pure fn(A)->B)->fn(A)->B;
            fn chain<R>(x:pure fn(Int)->Int,f:pure fn(Int)->R)->fn(Int)->R {
                move |n:Int|->R { f(x(n)) }
            }
        };
        public type Chosen is ();
        implement Binder for Chosen {
            fn choose<A,B>(f:pure fn(A)->B)->fn(A)->B { f }
            fn chain<R>(x:pure fn(Int)->Int,f:pure fn(Int)->R)->fn(Int)->R { move|n:Int|->R{f(x(n))} }
        }";
    for interface in [false, true] {
        let module = produce(provider, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let restored = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&restored).unwrap();
        let mut stripped = metadata
            .types
            .values()
            .filter_map(|descriptor| descriptor.source_declaration.as_ref())
            .find(|declaration| declaration.name.as_str() == "Binder")
            .unwrap()
            .clone();
        let verum_ast::TypeDeclBody::Protocol(body) = &mut stripped.body else {
            unreachable!()
        };
        for item in &mut body.items {
            if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &mut item.kind {
                assert!(verum_ast::source_signature::has_protocol_pure_callable_results(decl));
                decl.generic_where_clause
                    .as_mut()
                    .unwrap()
                    .predicates
                    .retain(|predicate| {
                        !matches!(
                            predicate.kind,
                            verum_ast::ty::WherePredicateKind::ProtocolPureCallableResults
                        )
                    });
            }
        }
        assert!(
            verum_ast::source_signature::validate_published_source_type_declaration(&stripped)
                .is_err()
        );
        for eager in [false, true] {
            for (operation, arguments) in [
                ("archive.equalities.Factory.chain", "x,g"),
                ("archive.equalities.Chosen.chain", "x,g"),
                ("W.chain", "x,g"),
                ("W.choose", "g"),
            ] {
                for (output, accepted) in [("Int", true), ("&Int", false)] {
                    let client = format!(
                        "fn client<W:archive.equalities.Binder>(x:pure fn(Int)->Int,g:pure fn(Int)->{output})->fn(Int)->{output}{{{operation}({arguments})}}"
                    );
                    let failures =
                        consumer_errors_in("client.factories", &metadata, &client, eager);
                    assert_eq!(
                        failures.is_empty(),
                        accepted,
                        "{interface}, {eager}, {client}, {failures:?}"
                    );
                    if !accepted {
                        assert!(
                            failures.iter().any(|message| message.starts_with("E312")),
                            "{failures:?}"
                        );
                    }
                }
            }
            let unchanged = "fn saved(f:pure fn(Int)->&Int)->pure fn(Int)->&Int{archive.equalities.Factory.keep(f)}";
            let failures = consumer_errors_in("client.factories", &metadata, unchanged, eager);
            assert!(failures.is_empty(), "{interface}, {eager}, {failures:?}");
            let client = "fn choose<W:archive.equalities.Binder>(g:pure fn(&Int)->Int)->fn(&Int)->Int{W.choose(g)}";
            let failures = consumer_errors_in("client.factories", &metadata, client, eager);
            assert!(failures.is_empty(), "{interface}, {eager}, {failures:?}");
        }
    }
}
