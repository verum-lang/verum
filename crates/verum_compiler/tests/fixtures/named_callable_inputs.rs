use super::{consumer_errors_in, produce, publish};
use verum_common::Text;

#[test]
fn named_callable_inputs_have_a_retained_archive_identity() {
    let source = "module archive.equalities;
        public fn apply(f:fn(first:Int,second:Int)->Int, a:Int, b:Int)->Int{ f(a,b) }";
    for interface in [false, true] {
        let module = produce(source, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&wire).unwrap();
        let sig = metadata
            .functions
            .get(&Text::from("archive.equalities.apply"))
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap();
        let verum_ast::decl::FunctionParamKind::Regular { ty, .. } = &sig.params[0].kind else {
            panic!()
        };
        let verum_ast::TypeKind::Function { params, .. } = &ty.kind else {
            panic!()
        };
        assert!(
            matches!(&params[0].kind, verum_ast::TypeKind::CallableInput{name,..} if name.as_str()=="first")
        );
        assert!(
            matches!(&params[1].kind, verum_ast::TypeKind::CallableInput{name,..} if name.as_str()=="second")
        );
        let mut misplaced = sig.clone();
        misplaced.return_type = Some(params[0].clone());
        let error =
            verum_ast::source_signature::validate_source_signature(&misplaced, false).unwrap_err();
        assert!(error.contains("directly in its parameter list"));

        let mut duplicated = sig.clone();
        let verum_ast::decl::FunctionParamKind::Regular { ty, .. } = &mut duplicated.params[0].kind
        else {
            unreachable!()
        };
        let verum_ast::TypeKind::Function { params, .. } = &mut ty.kind else {
            unreachable!()
        };
        params[1] = params[0].clone();
        let error =
            verum_ast::source_signature::validate_source_signature(&duplicated, false).unwrap_err();
        assert!(error.contains("duplicate value input"));

        let encoded = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let decoded = verum_types::core_metadata::decode_metadata(&encoded).unwrap();
        assert_eq!(
            decoded
                .functions
                .get(&Text::from("archive.equalities.apply"))
                .unwrap()
                .source_signature
                .as_ref(),
            Some(sig)
        );
        let mut stale = encoded;
        stale[8..12].copy_from_slice(&36u32.to_le_bytes());
        assert!(
            verum_types::core_metadata::decode_metadata(&stale)
                .unwrap_err()
                .contains("unsupported metadata schema")
        );
        for eager in [false, true] {
            for (f, good) in [
                ("fn(Int,Int)->Int", true),
                ("fn(Int,Bool)->Int", false),
                ("fn(Int,Int)->Bool", false),
            ] {
                let code = format!("fn use_it(f:{f})->Int{{archive.equalities.apply(f,11,27)}}");
                let d = consumer_errors_in("client.module", &metadata, &code, eager);
                assert_eq!(d.is_empty(), good, "{interface} {eager} {code}: {d:?}");
            }
        }
        for minor in [127u16, 128] {
            let mut forged = bytes.clone();
            forged[6..8].copy_from_slice(&minor.to_le_bytes());
            assert!(
                verum_vbc::deserialize::deserialize_module_validated(&forged)
                    .unwrap_err()
                    .to_string()
                    .contains("named callable inputs require VBC 2.129")
            );
        }
    }
}

#[test]
fn a_callable_input_stays_bound_in_a_retained_dependent_method() {
    let declaration = "module archive.equalities;
        public type Family is protocol {
            pure fn at(first:Int,second:Int)->Type;
            fn select(&self,f:fn(first:Int,second:Int)->Self.at(first,second),a:Int,b:Int)->Self.at(a,b) {f(a,b)}
        };";
    for interface in [false, true] {
        let module = produce(declaration, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&wire).unwrap();
        for eager in [false, true] {
            for (ret, good) in [("C.at(a,b)", true), ("C.at(b,a)", false)] {
                let code = format!(
                    "fn pick<C:archive.equalities.Family>(o:&C,f:fn(x:Int,y:Int)->C.at(x,y),a:Int,b:Int)->{ret} {{o.select(f,a,b)}}"
                );
                let d = consumer_errors_in("client.module", &metadata, &code, eager);
                assert_eq!(d.is_empty(), good, "{interface} {eager} {code}: {d:?}");
            }
        }
    }
}
