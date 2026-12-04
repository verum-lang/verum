use super::*;
use verum_ast::source_signature::{
    BorrowedCallbackResult, checked_borrowed_callback_results, validate_published_source_signature,
};
use verum_ast::ty::WherePredicateKind;

const CURSOR: &str = r#"
    module archive.equalities;
    public type Slot<T> is Empty | Item(T);
    public type Verdict<V, E> is Ok(V) | Err(E);
    public type Cursor is protocol {
        type Item;
        fn next(&mut self) -> Slot<Self.Item>;
        fn find<E, F: fn(&Self.Item) -> Verdict<Bool, E>>(&mut self, f: F) -> Verdict<Slot<Self.Item>, E> {
            while let Slot.Item(value) = self.next() {
                match f(&value) {
                    Verdict.Ok(true) => { return Verdict.Ok(Slot.Item(value)); }
                    Verdict.Ok(false) => {}
                    Verdict.Err(error) => { return Verdict.Err(error); }
                }
            }
            Verdict.Ok(Slot.Empty)
        }
    };
"#;

const CURSOR_OPERATIONS: &str = r#"
    type Reading is { score: Int, outside: &Int };
    type Samples is { available: Bool, outside: &Int };
    implement Cursor for Samples {
        type Item = Reading;
        fn next(&mut self) -> Slot<Reading> {
            if self.available {
                self.available = false;
                Slot.Item(Reading {score: 3, outside: self.outside})
            } else { Slot.Empty }
        }
    }
    fn held(value: &Reading) -> Verdict<Bool, &Int> { Verdict.Err(value.outside) }
    fn inline(value: &Reading) -> Verdict<Bool, &Int> { Verdict.Err(&value.score) }
    fn numeric(value: &Reading) -> Verdict<Bool, Int> { Verdict.Err(value.score) }
"#;

const ENVELOPE: &str = r#"
    module archive.equalities;
    public type Envelope<E> is Quiet | Failure(E, &Int);
    public fn examine<T, E, F: fn(&T) -> Envelope<E>>(input: T, f: F) -> Envelope<E> {
        let item = input;
        match f(&item) {
            Envelope.Failure(code, address) => { return Envelope.Failure(code, address); }
            Envelope.Quiet => {}
        }
        Envelope.Quiet
    }
    public fn relay<T, E, F: fn(&T) -> Envelope<E>>(input: T, f: F) -> Envelope<E> {
        examine(input, f)
    }
"#;

const ENVELOPE_OPERATIONS: &str = r#"
    type Reading is { score: Int, outside: &Int };
    fn external(value: &Reading) -> Envelope<Int> { Envelope.Failure(41, value.outside) }
    fn inline(value: &Reading) -> Envelope<Int> { Envelope.Failure(41, &value.score) }
    fn skip(value: &Reading) -> Envelope<Int> { Envelope.Quiet }
"#;

fn assert_cases(provider: &str, imports: &str, operations: &str, cases: &[(&str, bool)]) {
    let check = |errors: List<Text>, body: &str, allowed: bool| {
        assert_eq!(errors.is_empty(), allowed, "{body}: {errors:?}");
        if !allowed {
            assert!(
                errors.iter().any(|message| message.starts_with("E312")),
                "{body}: {errors:?}"
            );
        }
    };
    for &(body, allowed) in cases {
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(OWNER);
        check(
            errors(&mut checker, &format!("{provider}\n{operations}\n{body}")),
            body,
            allowed,
        );
    }
    for interface in [true, false] {
        let bytes = verum_vbc::serialize::serialize_module(&produce(provider, interface)).unwrap();
        let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&module).unwrap();
        for eager in [false, true] {
            for &(body, allowed) in cases {
                let client = format!(
                    "module archive.client; mount archive.equalities.{{{imports}}};\n{operations}\n{body}"
                );
                check(consumer_errors(&metadata, &client, eager), body, allowed);
            }
        }
    }
}

#[test]
fn errors_from_a_cursor_predicate_preserve_the_origin_of_the_selected_payload() {
    let cases = [
        (
            "fn read(c:&mut Samples)->Int {match c.find(numeric){Verdict.Err(v)=>v,_=>0}}",
            true,
        ),
        (
            "fn read(c:&mut Samples,n:&Int)->&Int {match c.find(held){Verdict.Err(v)=>v,_=>n}}",
            true,
        ),
        (
            "fn read(c:&mut Samples)->Int {match c.find(inline){Verdict.Err(v)=>*v,_=>0}}",
            false,
        ),
        (
            "fn read(n:&Int)->&Int {let local=73; let mut c=Samples{available:true,outside:&local}; match c.find(held){Verdict.Err(v)=>v,_=>n}}",
            false,
        ),
    ];
    assert_cases(CURSOR, "Cursor,Slot,Verdict", CURSOR_OPERATIONS, &cases);
}

#[test]
fn forwarding_a_callback_checks_every_field_of_its_actual_result() {
    let cases = [
        (
            "fn read(n:&Int)->&Int {match relay(Reading{score:3,outside:n},external){Envelope.Failure(_,a)=>a,_=>n}}",
            true,
        ),
        (
            "fn read(n:&Int)->Int {match relay(Reading{score:3,outside:n},inline){Envelope.Failure(_,a)=>*a,_=>0}}",
            false,
        ),
        (
            "fn read(n:&Int)->Int {match relay(Reading{score:3,outside:n},skip){Envelope.Quiet=>73,_=>0}}",
            true,
        ),
        (
            "fn read(n:&Int)->&Int {let local=73; match relay(Reading{score:3,outside:&local},external){Envelope.Failure(_,a)=>a,_=>n}}",
            false,
        ),
    ];
    assert_cases(ENVELOPE, "Envelope,relay", ENVELOPE_OPERATIONS, &cases);
}

#[test]
fn nested_callback_headers_require_the_matching_result_argument_and_version() {
    for interface in [true, false] {
        let module = produce(ENVELOPE, interface);
        let header = module
            .functions
            .iter()
            .filter_map(|f| f.source_signature.as_ref())
            .find(|f| f.name.as_str() == "examine")
            .unwrap();
        let expected = BorrowedCallbackResult {
            result_parameter: 1,
            callback: 1,
            argument: 0,
        };
        assert_eq!(
            checked_borrowed_callback_results(header),
            Some(std::slice::from_ref(&expected))
        );
        let index = header
            .generic_where_clause
            .as_ref()
            .unwrap()
            .predicates
            .iter()
            .position(|p| matches!(p.kind, WherePredicateKind::NestedCallbackResults(_)))
            .unwrap();
        for forged in [
            WherePredicateKind::NestedCallbackResults(List::from_single(BorrowedCallbackResult {
                result_parameter: 0,
                ..expected
            })),
            WherePredicateKind::NestedCallbackResults(List::from_single(BorrowedCallbackResult {
                callback: 0,
                ..expected
            })),
            WherePredicateKind::NestedCallbackResults(List::from_single(BorrowedCallbackResult {
                argument: 1,
                ..expected
            })),
            WherePredicateKind::NestedCallbackResults([expected, expected].into_iter().collect()),
            WherePredicateKind::BorrowedCallbackResults(List::new()),
            WherePredicateKind::RetainedCallbackResults(List::new()),
        ] {
            let mut declaration = header.clone();
            declaration
                .generic_where_clause
                .as_mut()
                .unwrap()
                .predicates[index]
                .kind = forged;
            assert!(validate_published_source_signature(&declaration, false).is_err());
        }
        let mut missing = header.clone();
        missing
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .remove(index);
        assert!(validate_published_source_signature(&missing, false).is_err());
        let mut bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        bytes[6..8].copy_from_slice(&118u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap_err();
        assert!(error.to_string().contains("require VBC 2.119"), "{error}");
    }
}
