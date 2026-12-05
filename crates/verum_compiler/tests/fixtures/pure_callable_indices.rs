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
