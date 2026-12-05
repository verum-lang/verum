use super::*;
use verum_ast::source_signature::{
    BorrowedCallbackResult, checked_borrowed_callback_results, checked_captured_callback_results,
    validate_published_source_signature,
};
use verum_ast::ty::WherePredicateKind;

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Envelope<T> is Empty | Value(T, &Int);
    public type Stage<T,F> is { advance: async fn(T)->(T,Envelope<T>) };
    public fn stage<T,F:fn(&T)->Envelope<T>>(f:F) -> Stage<T,F> {
        let advance: async fn(T)->(T,Envelope<T>) = move |item:T| -> (T,Envelope<T>) {
            let following=f(&item);
            (item,following)
        };
        Stage { advance }
    }
    public fn relay<T,F:fn(&T)->Envelope<T>>(f:F) -> Stage<T,F> { stage<T,F>(f) }
"#;

const OPERATIONS: &str = r#"
    type Entry is { number: Int, held: &Int };
    type Frame is { number: Int };
    implement Frame {
        fn inspect(&self, value: &Int) -> Envelope<Int> { Envelope.Value(*value, &self.number) }
    }
    fn saved(value:&Entry)->Envelope<Entry> {
        Envelope.Value(Entry { number:value.number, held:value.held }, value.held)
    }
    fn inline(value:&Entry)->Envelope<Entry> {
        Envelope.Value(Entry { number:value.number, held:value.held }, &value.number)
    }
    fn empty(value:&Int)->Envelope<Int> { Envelope.Empty }
    fn borrowed(value:&Int)->Envelope<Int> { Envelope.Value(41,value) }
"#;

#[test]
fn a_retained_callback_checks_its_environment_and_the_actual_borrowed_argument() {
    for interface in [false, true] {
        let module = produce(PROVIDER, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let restored = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&restored).unwrap();
        for maker in ["stage", "relay"] {
            let header = restored
                .functions
                .iter()
                .filter_map(|f| f.source_signature.as_ref())
                .find(|f| f.name.as_str() == maker)
                .unwrap();
            let row = BorrowedCallbackResult {
                result_parameter: 0,
                callback: 0,
                argument: 0,
            };
            assert_eq!(
                checked_borrowed_callback_results(header),
                Some(std::slice::from_ref(&row)),
                "{maker}"
            );
            assert_eq!(
                checked_captured_callback_results(header),
                Some(std::slice::from_ref(&row)),
                "{maker}"
            );
            let prefix = format!(
                "module archive.client; mount archive.equalities.{{Envelope,Stage,{maker}}};\n{OPERATIONS}\n"
            );
            for eager in [false, true] {
                for (argument, accepted) in [
                    ("saved", true),
                    ("inline", false),
                    ("empty", true),
                    ("borrowed", false),
                    ("owner.inspect", false),
                ] {
                    let client = format!(
                        "{prefix}fn read()->Int {{ let owner=Frame{{number:73}}; let result={maker}({argument}); 73 }}"
                    );
                    let failures = consumer_errors(&metadata, &client, eager);
                    assert_eq!(
                        failures.is_empty(),
                        accepted,
                        "{maker}, {argument}, {interface}, {eager}: {failures:?}"
                    );
                    if !accepted {
                        assert!(
                            failures.iter().any(|message| message.starts_with("E312")),
                            "{failures:?}"
                        );
                    }
                }
            }
            let bad = BorrowedCallbackResult { argument: 1, ..row };
            for (borrowed, captured) in [
                (List::new(), List::from_single(row)),
                (List::from_single(row), List::new()),
                (List::from_single(row), List::from_single(bad)),
                (List::from_single(row), [row, row].into_iter().collect()),
                (List::from_single(bad), List::from_single(bad)),
            ] {
                let mut forged = header.clone();
                let predicates = &mut forged.generic_where_clause.as_mut().unwrap().predicates;
                let predicate = predicates
                    .iter_mut()
                    .find(|p| matches!(p.kind, WherePredicateKind::CapturedCallbackResults { .. }))
                    .unwrap();
                predicate.kind = WherePredicateKind::CapturedCallbackResults { borrowed, captured };
                assert!(validate_published_source_signature(&forged, false).is_err());
            }
        }
        let mut older = bytes;
        older[6..8].copy_from_slice(&126u16.to_le_bytes());
        let rejected = verum_vbc::deserialize::deserialize_module_validated(&older).unwrap_err();
        assert!(
            rejected
                .to_string()
                .contains("captured callback results require VBC 2.127"),
            "{rejected}"
        );
    }
}

#[test]
fn a_composed_mapper_checks_the_actual_capture_at_an_independent_import() {
    use verum_ast::source_signature::checked_callable_results;
    use verum_ast::ty::{CallableResultCondition, CallableResultInput};

    let source = r#"
        module archive.equalities;
        public type Outcome<R> is More(R) | Final(R);
        public type Choice<B> is Skip | Emit(B);
        public type Stage<A,B> is { run: async fn<R>(R,A,&async fn(R,B)->Outcome<R>)->Outcome<R> };
        public fn mapping<A,B,F:fn(A)->B>(f:F)->Stage<A,B> {
            Stage { run: move |state,item,sink| (*sink)(state,f(item)) }
        }
        public type OptionalStage<A,B> is { run: async fn(A)->Choice<B> };
        public fn filtering_map<A,B,F:fn(A)->Choice<B>>(f:F)->OptionalStage<A,B> {
            OptionalStage { run: move |item: A| -> Choice<B> { f(item) } }
        }
    "#;
    let expected = CallableResultCondition {
        parameter: 1,
        source: Some(CallableResultInput {
            input: 0,
            fields: Default::default(),
        }),
    };
    for interface in [true, false] {
        let product = produce(source, interface);
        let bytes = verum_vbc::serialize::serialize_module(&product).unwrap();
        let restored = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for name in ["mapping", "filtering_map"] {
            let header = restored
                .functions
                .iter()
                .filter_map(|f| f.source_signature.as_ref())
                .find(|f| f.name.as_str() == name)
                .unwrap();
            assert!(header.body.is_none());
            assert_eq!(
                checked_callable_results(header),
                Some(std::slice::from_ref(&expected)),
                "{name}"
            );
        }
        let metadata = publish(&restored).unwrap();
        for eager in [false, true] {
            for (client, error) in [
                ("fn ok()->Stage<Int,Int>{mapping(|x:Int|x+1)}", None),
                ("fn ok()->Stage<&Int,&Int>{mapping(|x:&Int|x)}", None),
                (
                    "fn ok(seed:&Int)->Stage<Int,&Int>{mapping(move |_x:Int|seed)}",
                    None,
                ),
                (
                    "fn ok()->OptionalStage<Int,Int>{filtering_map(|x:Int|Choice.Emit(x))}",
                    None,
                ),
                (
                    "fn bad()->Stage<Int,&Int>{let short=73; mapping(move |_x:Int|&short)}",
                    Some("E312"),
                ),
                (
                    "fn bad(f:fn(Int)->&Int)->Int{let selected:Stage<Int,&Int> = mapping(f); 9}",
                    Some("E312"),
                ),
                (
                    "fn bad(f:async fn(Int)->Int)->Stage<Int,Int>{mapping(f)}",
                    Some("E400"),
                ),
                (
                    "fn bad()->OptionalStage<Int,&Int>{let short=73; filtering_map(move |_x:Int|Choice.Emit(&short))}",
                    Some("E312"),
                ),
            ] {
                let client = format!(
                    "mount archive.equalities.{{Stage,OptionalStage,Choice,mapping,filtering_map}};\n{client}"
                );
                let failures = consumer_errors(&metadata, &client, eager);
                match error {
                    None => assert!(
                        failures.is_empty(),
                        "{client}, interface={interface}, eager={eager}: {failures:?}"
                    ),
                    Some(code) => assert!(
                        failures.iter().any(|e| e.starts_with(code)),
                        "{client}, interface={interface}, eager={eager}: {failures:?}"
                    ),
                }
            }
        }
    }
}

#[test]
fn an_extra_reference_in_a_mapped_sum_requires_its_own_derivation() {
    let source = r#"
        module archive.equalities;
        public type Mixed<B> is Item(B) | Hidden(&Int);
        public type Stage<A,B> is { run: async fn<R>(R,A,&async fn(R,Mixed<B>)->R)->R };
        public fn mapping<A,B,F:fn(A)->Mixed<B>>(f:F)->Stage<A,B> {
            Stage { run: move |state,item,sink| (*sink)(state,f(item)) }
        }
    "#;
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(
        failures.iter().any(|e| e.starts_with("E312")),
        "{failures:?}"
    );
}
