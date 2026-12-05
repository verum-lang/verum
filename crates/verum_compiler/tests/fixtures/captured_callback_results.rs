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
