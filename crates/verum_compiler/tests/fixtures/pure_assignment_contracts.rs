use super::*;
use verum_ast::source_signature::{PureWriteEvidence, pure_write_evidence};

const READ: &str = "module archive.equalities; public type Counter is {public value:Int};
    public pure fn read(c:&mut Counter,n:Int)->Int{c.value+n}
    public fn reading()->pure fn(&mut Counter,Int)->Int{read}";

#[test]
fn a_published_pure_function_keeps_its_checked_write_contract() {
    for interface in [true, false] {
        let module = produce(READ, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&wire).unwrap();
        let encoded = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        let metadata = verum_types::core_metadata::decode_metadata(&encoded).unwrap();
        for name in ["read", "reading"] {
            let signature = wire
                .functions
                .iter()
                .filter_map(|f| f.source_signature.as_ref())
                .find(|f| f.name.as_str() == name)
                .unwrap();
            assert_eq!(
                pure_write_evidence(signature),
                Some(if name == "read" {
                    PureWriteEvidence::Body
                } else {
                    PureWriteEvidence::Output
                })
            );
        }
        for eager in [false, true] {
            let failures = consumer_errors_in(
                "client.purity",
                &metadata,
                "fn use_it(c:&mut archive.equalities.Counter,n:Int)->Int{
                   let f:pure fn(&mut archive.equalities.Counter,Int)->Int=archive.equalities.read;
                   let g=archive.equalities.reading();f(c,n)+g(c,n)}",
                eager,
            );
            assert!(failures.is_empty(), "{failures:?}");
        }
        let old = bytes;
        let error = crate::wire_version::probe_floor(&old, 134_u16).unwrap_err();
        assert!(error.to_string().contains("2.135"), "{error}");
    }
}

#[test]
fn a_declaration_cannot_certify_itself_or_use_a_protocol_requirement_as_a_body() {
    let unchecked = parse(READ);
    let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    let module = producer
        .collect_declaration_interface(&[&unchecked])
        .unwrap();
    let error = publish(&module).unwrap_err();
    assert!(
        error.contains("pure") && error.contains("evidence"),
        "{error}"
    );

    for interface in [true, false] {
        let module = produce(READ, interface);
        let mut metadata = publish(&module).unwrap();
        let method = metadata
            .functions
            .values_mut()
            .find(|f| {
                f.source_signature
                    .as_ref()
                    .is_some_and(|s| s.name.as_str() == "read")
            })
            .unwrap();
        let signature = std::sync::Arc::make_mut(method.source_signature.as_mut().unwrap());
        let clause = signature.generic_where_clause.as_mut().unwrap();
        let proof = clause
            .predicates
            .iter_mut()
            .find(|p| matches!(p.kind, verum_ast::ty::WherePredicateKind::CheckedPureWrites))
            .unwrap();
        proof.kind = verum_ast::ty::WherePredicateKind::ProtocolPureWrites;
        let error = verum_types::core_metadata::encode_metadata(&metadata).unwrap_err();
        assert!(error.contains("pure write"), "{error}");
    }
}

#[test]
fn a_pure_result_in_a_nominal_field_requires_the_value_producer() {
    let source = r#"module archive.equalities;
        public type Counter is {public value:Int};
        public type Reader is {public read:pure fn(&mut Counter,Int)->Int};
        public type Wrapped is {public inner:Reader};
        public type Alias is Wrapped;
        fn read(c:&mut Counter,n:Int)->Int{c.value+n}
        public fn from_record()->Alias{Wrapped{inner:Reader{read:read}}}
        public fn build(c:&mut Counter)->pure fn(&mut Counter,Int)->Int{c.value=43;read}
    "#;
    for interface in [true, false] {
        let wire = produce(source, interface);
        let mut metadata = publish(&wire).unwrap();
        for eager in [false, true] {
            let good = consumer_errors_in(
                "client.purity",
                &metadata,
                "fn use_it(c:&mut archive.equalities.Counter,n:Int)->Int{
                   let r=archive.equalities.from_record();(r.inner.read)(c,n)}",
                eager,
            );
            assert!(good.is_empty(), "{good:?}");
            let bad = consumer_errors_in(
                "client.purity",
                &metadata,
                "fn use_it(){let bad:pure fn(&mut archive.equalities.Counter)->pure fn(&mut archive.equalities.Counter,Int)->Int=archive.equalities.build;}",
                eager,
            );
            assert!(bad.iter().any(|e| e.contains("E400")), "{bad:?}");
        }
        let signature = metadata
            .functions
            .get_mut(&Text::from("archive.equalities.from_record"))
            .unwrap()
            .source_signature
            .as_mut().map(std::sync::Arc::make_mut)
            .unwrap();
        assert_eq!(
            pure_write_evidence(signature),
            Some(PureWriteEvidence::Output)
        );
        signature
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .retain(|p| !matches!(p.kind, verum_ast::ty::WherePredicateKind::CheckedPureOutput));
        let error = verum_types::core_metadata::encode_metadata(&metadata).unwrap_err();
        assert!(error.contains("pure output"), "{error}");
    }
}

#[test]
fn a_mutable_field_and_a_callback_argument_can_deliver_pure_values() {
    let source = r#"module archive.equalities;
        public type Counter is {public value:Int};
        public type Holder is {public op:pure fn(&mut Counter,Int)->Int};
        fn read(c:&mut Counter,n:Int)->Int{c.value+n}
        public fn hand(consumer:fn(pure fn(&mut Counter,Int)->Int)->Int)->Int{consumer(read)}
        public fn install(output:&mut Holder)->Int{output.op=read;43}
        public fn apply(op:pure fn(&mut Counter,Int)->Int,c:&mut Counter,n:Int)->Int{op(c,n)}
    "#;
    for interface in [true, false] {
        let module = produce(source, interface);
        let metadata = publish(&module).unwrap();
        for name in ["hand", "install"] {
            let key = Text::from(format!("archive.equalities.{name}"));
            let mut damaged = metadata.clone();
            let signature = damaged
                .functions
                .get_mut(&key)
                .unwrap()
                .source_signature
                .as_mut().map(std::sync::Arc::make_mut)
                .unwrap();
            assert_eq!(
                pure_write_evidence(signature),
                Some(PureWriteEvidence::Output)
            );
            signature
                .generic_where_clause
                .as_mut()
                .unwrap()
                .predicates
                .retain(|p| {
                    !matches!(p.kind, verum_ast::ty::WherePredicateKind::CheckedPureOutput)
                });
            assert!(verum_types::core_metadata::encode_metadata(&damaged).is_err());
        }
        for eager in [false, true] {
            let safe = consumer_errors_in(
                "client.purity",
                &metadata,
                "fn use_it(r:&mut archive.equalities.Holder)->Int{archive.equalities.install(r)}",
                eager,
            );
            assert!(safe.is_empty(), "{safe:?}");
        }
    }
}

#[test]
fn an_optimization_hint_cannot_make_an_ordinary_provider_pure() {
    let source = "module archive.equalities; public type Counter is {public value:Int};
        public fn update(c:&mut Counter,n:Int)->Int{c.value=n;n}";
    for interface in [true, false] {
        let mut module = produce(source, interface);
        let function = module
            .functions
            .iter_mut()
            .find(|f| {
                f.source_signature
                    .as_ref()
                    .is_some_and(|s| s.name.as_str() == "update")
            })
            .unwrap();
        function.optimization_hints.is_pure = true;
        let error = verum_vbc::serialize::serialize_module(&module).unwrap_err();
        assert!(
            error.to_string().contains("pure optimization hint"),
            "{error}"
        );
    }
}

#[test]
fn returned_sums_and_generic_callback_fields_keep_their_declaring_storage() {
    let source = r#"module archive.equalities;
        public type Counter is {public value:Int};
        public type Reader is {public op:pure fn(&mut Counter,Int)->Int};
        public type Wrapped is {public value:Reader}; public type Alias is Wrapped;
        public type Choice is Empty | Ready(Alias);
        public type Sender<X> is {public apply:fn(X)->Int};
        fn read(c:&mut Counter,n:Int)->Int{c.value+n}
        public fn stored()->Choice{Choice.Ready(Wrapped{value:Reader{op:read}})}
        public fn hand(s:Sender<pure fn(&mut Counter,Int)->Int>)->Int{(s.apply)(read)}
    "#;
    for interface in [true, false] {
        let module = produce(source, interface);
        let metadata = publish(&module).unwrap();
        for name in ["stored", "hand"] {
            let key = Text::from(format!("archive.equalities.{name}"));
            let mut damaged = metadata.clone();
            let signature = damaged
                .functions
                .get_mut(&key)
                .unwrap()
                .source_signature
                .as_mut().map(std::sync::Arc::make_mut)
                .unwrap();
            assert_eq!(
                pure_write_evidence(signature),
                Some(PureWriteEvidence::Output)
            );
            signature
                .generic_where_clause
                .as_mut()
                .unwrap()
                .predicates
                .retain(|p| {
                    !matches!(p.kind, verum_ast::ty::WherePredicateKind::CheckedPureOutput)
                });
            assert!(verum_types::core_metadata::encode_metadata(&damaged).is_err());
        }
    }
}

#[test]
fn an_inherent_method_cannot_claim_an_abstract_purity_requirement() {
    let source = "module archive.equalities;public type Counter is {public value:Int};
        implement Counter {public pure fn get(&self)->Int{self.value}}";
    for interface in [true, false] {
        let mut module = produce(source, interface);
        let descriptor = module
            .functions
            .iter_mut()
            .find(|f| {
                f.source_signature
                    .as_ref()
                    .is_some_and(|s| s.name.as_str() == "get")
            })
            .unwrap();
        let signature = std::sync::Arc::make_mut(descriptor.source_signature.as_mut().unwrap());
        let predicate = signature
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .iter_mut()
            .find(|p| matches!(p.kind, verum_ast::ty::WherePredicateKind::CheckedPureWrites))
            .unwrap();
        predicate.kind = verum_ast::ty::WherePredicateKind::ProtocolPureWrites;
        descriptor.optimization_hints.is_pure = false;
        let error = verum_vbc::serialize::serialize_module(&module).unwrap_err();
        assert!(
            error.to_string().contains("belongs to its protocol"),
            "{error}"
        );
    }
}
