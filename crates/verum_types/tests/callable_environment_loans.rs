//! A selected source function has no caller-local captured environment (T2765).
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::{TypeChecker, TypeError};

fn collect_diagnostics<T>(body: &str, inspect: impl Fn(&TypeError) -> T) -> List<T> {
    let source = format!("type Payload is {{public ptr:&Int,public marker:Int}};
        pure fn closed(value:Int)->Int {{value}}
        fn execute(operation:fn(Int)->Int)->Int {{operation(73)}}
        {body}");
    let module = FastParser::new().parse_module_str(&source, FileId::new(1)).unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("callable_environment");
    let mut errors = checker.prepare_module_declarations(&module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) { errors.push(error); }
    }
    errors.extend(checker.take_deferred_errors());
    errors.iter().chain(checker.diagnostic_sources()).map(inspect).collect()
}

fn diagnostics(body: &str) -> List<Text> {
    collect_diagnostics(body, |error| error.to_string().into())
}

fn exclusive_conflicts(body: &str) -> List<Text> {
    collect_diagnostics(body, |error| match error {
        TypeError::BorrowConflict { var, existing_is_mut: true, new_is_mut: false, .. } => Some(var.clone()),
        _ => None,
    }).into_iter().flatten().collect()
}

#[test]
fn forwarding_a_generic_callable_preserves_the_producer_slot() {
    let errors = diagnostics("
        fn apply<F: fn(Int)->Int>(value:Int, callback:F)->Int { callback(value) }
        fn twice<O: fn(Int)->Int>(first:Int, second:Int, callback:O)->Int {
            let a=apply(first,callback);
            a+apply(second,callback)
        }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn forwarding_a_generic_callable_retains_loans_in_its_environment() {
    rejected("
        fn apply<F: fn()>(callback:F) { callback(); }
        fn receive(input:&Int)->Payload {
            let mut value=Payload{ptr:input,marker:0};
            {let local=3;apply(|| {value.ptr=&local;});}
            value
        }");
}

fn rejected(body: &str) {
    let errors = diagnostics(body);
    assert!(errors.iter().any(|error| error.contains("cannot establish the lifetime")
        || error.contains("does not live long enough")
        || error.contains("borrowed")), "{body}: {errors:#?}");
}

#[test]
fn a_named_source_function_preserves_unrelated_payload_origins() {
    let errors = diagnostics("fn receive(input:&Int)->Payload {
        let kept=Payload{ptr:input,marker:2}; execute(closed);
        Payload{ptr:kept.ptr,marker:kept.marker}}");
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn a_named_source_function_preserves_an_owned_scalar_capture() {
    let errors = diagnostics("fn receive()->Int {
        let factor=3; let scaled:fn(Int)->Int=|value| factor*value;
        execute(closed); execute(scaled)}");
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn retaining_a_callback_borrow_requires_a_live_callable_owner() {
    let declare = "fn observe(callback:&fn()->Int)->Int { (*callback)() }";
    let named = format!("{declare}
        fn read(value:Int)->Int {{
            let owner:fn()->Int=move || value;
            let callback=&owner; observe(callback)+observe(callback)
        }}");
    let errors = diagnostics(&named);
    assert!(errors.is_empty(), "{errors:?}");
    let temporary = format!("{declare}
        fn read(value:Int)->Int {{
            let callback=&(move || value); observe(callback)+observe(callback)
        }}");
    let errors = diagnostics(&temporary);
    assert!(errors.iter().any(|error| error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn a_named_source_function_preserves_a_live_shared_capture() {
    let errors = diagnostics("fn receive(input:&Int)->Int {
        let read:fn(Int)->Int=|value| *input+value; execute(closed);
        execute(read)}");
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn an_immutable_closure_can_copy_the_reference_stored_in_its_argument() {
    let errors = diagnostics("fn preserve(outside:&Int)->Payload {
        let value=Payload{ptr:outside,marker:3};
        let pick=|p:&Payload| Payload{ptr:p.ptr,marker:p.marker};
        let project=pick;
        project(&value)
    }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn an_immutable_closure_cannot_lend_a_short_arguments_inline_field() {
    let errors = diagnostics("fn invalid(outside:&Int)->Payload {
        let value=Payload{ptr:outside,marker:3};
        let pick=|p:&Payload| Payload{ptr:&p.marker,marker:p.marker};
        pick(&value)
    }");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn a_mapper_can_return_an_independent_captured_reference() {
    let errors = diagnostics("fn preserve(other:&Int,outside:&Int)->Payload {
        let value=Payload{ptr:other,marker:3};
        let pick=move |p:&Payload| Payload{ptr:outside,marker:p.marker};
        pick(&value)
    }");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_mapper_keeps_the_storage_of_its_captured_reference_live() {
    let errors = diagnostics("fn invalid(other:&Int)->Payload {
        let n=3; let borrowed=&n;
        let value=Payload{ptr:other,marker:4};
        let pick=move |p:&Payload| Payload{ptr:borrowed,marker:p.marker};
        pick(&value)
    }");
    assert!(errors.iter().any(|error| error.contains("`n` does not live long enough")), "{errors:?}");
}

#[test]
fn a_reassigned_closure_does_not_keep_its_initial_result_proof() {
    let errors = diagnostics("fn invalid(outside:&Int)->Payload {
        let value=Payload{ptr:outside,marker:3};
        let mut pick:fn(&Payload)->Payload=|p:&Payload| Payload{ptr:p.ptr,marker:p.marker};
        pick=|p:&Payload| Payload{ptr:&p.marker,marker:p.marker};
        pick(&value)
    }");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn a_real_borrow_still_cannot_escape_after_a_closed_function_argument() {
    rejected("fn receive()->Payload {let local=3; let loan=&local;
        let read:fn()->Int=|| *loan; execute(closed);
        Payload{ptr:loan,marker:read()}}");
}

#[test]
fn an_opaque_parameter_cannot_borrow_a_named_functions_provenance() {
    rejected("fn receive(kept:&Payload,closed:fn(Int)->Int)->Payload {
        execute(closed);
        Payload{ptr:kept.ptr,marker:kept.marker}}");
}

#[test]
fn a_local_shadow_cannot_borrow_a_named_functions_provenance() {
    rejected("fn receive(kept:&Payload,operation:fn(Int)->Int)->Payload {
        let closed=operation; execute(closed);
        Payload{ptr:kept.ptr,marker:kept.marker}}");
}

#[test]
fn an_unknown_callback_cannot_reach_a_fresh_unpassed_slot() {
    let errors = diagnostics("fn receive(input:&Int,operation:fn(Int)->Int)->Payload {
        let closed=operation; let kept=Payload{ptr:input,marker:2}; execute(closed);
        Payload{ptr:kept.ptr,marker:kept.marker}}");
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn an_exclusive_callback_result_keeps_each_possible_input_borrowed() {
    let prelude = "type Cell is { value: Int };";
    for argument in ["first", "second"] {
        let body = format!("{prelude}
            fn hold(first: &mut Cell, second: &mut Cell,
                choose: fn(&mut Cell, &mut Cell) -> &mut Int) -> (&Cell, &mut Int) {{
                let result = choose(first, second);
                (&*{argument}, result)
            }}");
        let conflicts = exclusive_conflicts(&body);
        assert!(conflicts.iter().any(|var| var.as_str() == argument), "{conflicts:?}");
    }
    let conflicts = exclusive_conflicts(&format!("{prelude}
        fn hold<F: fn(&mut Cell) -> &mut Int>(source: &mut Cell, choose: F) -> (&Cell, &mut Int) {{
            let result = choose(source); (&*source, result)
        }}"));
    assert!(conflicts.iter().any(|var| var.as_str() == "source"), "{conflicts:?}");
    let conflicts = exclusive_conflicts(&format!("{prelude}
        fn hold(source: &mut Cell, choose: fn(&mut Cell) -> &mut Int) -> (&Cell, &mut Int) {{
            let parent = &mut *source;
            let result = choose(&mut *parent); (&*parent, result)
        }}"));
    assert!(conflicts.iter().any(|var| var.as_str() == "parent"), "{conflicts:?}");
    let conflicts = exclusive_conflicts(&format!("{prelude}
        type Pair is {{ left: Cell, right: Int }};
        fn hold(source: &mut Pair, choose: fn(&mut Cell) -> &mut Int) -> (&Cell, &mut Int) {{
            let result = choose(&mut source.left); (&source.left, result)
        }}"));
    assert!(!conflicts.is_empty(), "{conflicts:?}");
}

#[test]
fn a_selected_function_lends_only_its_returned_place() {
    let prelude = "type Cell is { value: Int, spare: Int };
        fn part(source: &mut Cell, other: &mut Cell) -> &mut Int { &mut source.value }";
    let conflicts = exclusive_conflicts(&format!("{prelude}
        fn overlapping(left: &mut Cell, right: &mut Cell) -> (&Cell, &mut Int) {{
            let result = part(left, right); (&*left, result)
        }}"));
    assert!(conflicts.iter().any(|var| var.as_str() == "left"), "{conflicts:?}");
    let errors = diagnostics(&format!("{prelude}
        fn independent(left: &mut Cell, right: &mut Cell) -> (&Int, &Cell, &mut Int) {{
            let result = part(left, right); (&left.spare, &*right, result)
        }}"));
    assert!(errors.is_empty(), "{errors:?}");
    let errors = diagnostics(&format!("{prelude}
        fn update(left: &mut Cell, right: &mut Cell) -> Int {{
            let parent = &mut *left;
            let result = part(&mut *parent, right); *result = 17; *result
        }}"));
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_callback_can_lend_into_its_input_or_return_independent_storage() {
    for body in [
        "fn lend(source: &mut Cell, other: &Cell, f: fn(&mut Cell) -> &mut Int) -> (&Cell, &mut Int) {
            let result = f(source); (other, result)
        }",
        "fn shared(source: &mut Cell, f: fn(&mut Cell) -> &Int) -> (&Cell, &Int) {
            let result = f(source); (&*source, result)
        }",
        "fn owned(source: &mut Cell, f: fn(&mut Cell) -> (Text, Int)) -> (Text, Int) {
            let result = f(source); source.value = 9; result
        }",
        "fn update(source: &mut Cell, f: fn(&mut Cell) -> &mut Int) -> Int {
            let result = f(source); *result = 23; *result
        }",
        "fn reuse(source: &mut Cell, f: fn(&mut Cell) -> &mut Int) -> Int {
            { let result = f(source); *result = 23; }
            let again = &*source; again.value
        }",
        "type Pair is { left: Cell, right: Int };
         fn field(source: &mut Pair, f: fn(&mut Cell) -> &mut Int) -> (&Int, &mut Int) {
            let result = f(&mut source.left); (&source.right, result)
         }",
    ] {
        let errors = diagnostics(&format!("type Cell is {{ value: Int }}; {body}"));
        assert!(errors.is_empty(), "{body}: {errors:?}");
    }
}

#[test]
fn a_mutating_capture_keeps_its_payload_lifetime_refusal() {
    rejected("fn receive(input:&Int)->Payload {let mut kept=Payload{ptr:input,marker:2};
        {let local=3; execute(|value| {kept.ptr=&local; value});}
        Payload{ptr:kept.ptr,marker:kept.marker}}");
}

#[test]
fn a_nested_function_is_not_a_module_level_environment_proof() {
    rejected("fn receive(input:&Int)->Payload {let mut kept=Payload{ptr:input,marker:2};
        {let local=3; fn nested(value:Int)->Int {kept.ptr=&local; value} execute(nested);}
        Payload{ptr:kept.ptr,marker:kept.marker}}");
}

#[test]
fn an_indirect_pair_result_requires_both_lifetimes() {
    let provider = "
        type Run<A,B> is { step: async fn(Int)->(A,B) };
        fn wrap<A,B>(choose:async fn(Int)->Run<A,B>)->Run<A,B> {
            Run { step: move |input:Int| -> (A,B) {
                let (first,second)=(input,2);
                let actual = choose(first);
                (actual.step)(second)
            } }
        }
        fn relay<X,Y>(f:async fn(Int)->Run<X,Y>)->Run<X,Y> { wrap(f) }
    ";
    for (left, right, allowed) in [
        ("Int", "Int", true),
        ("&Int", "Int", false),
        ("Int", "&Int", false),
    ] {
        let client = format!(
            "{provider}
            fn use_it(f:async fn(Int)->Run<{left},{right}>)->Run<{left},{right}> {{relay(f)}}"
        );
        let errors = collect_diagnostics(&client, |e| {
            (
                Text::from(e.to_diagnostic().code().unwrap_or("?")),
                Text::from(e.to_string()),
            )
        });
        if allowed {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors.iter().any(|(code, message)| code.as_str() == "E312"
                    && message.contains("captured storage")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn a_pair_receipt_cannot_discharge_an_address_returned_by_a_sibling() {
    let source = "
        fn wrong<A,B>(start:async fn(Int)->(A,B), seed:Int)->async fn(Int)->((A,B),&Int) {
            move |value:Int| -> ((A,B),&Int) { (start(value), &seed) }
        }";
    let errors = collect_diagnostics(source, |e| e.to_diagnostic());
    assert!(
        errors
            .iter()
            .any(|e| e.code() == Some("E312") && e.message().contains("seed")),
        "{errors:?}"
    );
}

#[test]
fn a_tuple_callback_needs_evidence_for_loans_in_individual_components() {
    let source = "
        fn known(input:&Int)->(&Int,Int) {(input,7)}
        fn split(input:Int)->(Int,Int) {(input,7)}
        fn wrap<A,L,R>(call:async fn(A)->(L,R))->async fn(A)->(L,R) {
            move |item:A| -> (L,R) {call(item)}
        }";
    let good = format!("{source}
        fn use_it(input:&Int)->Int {{
            let (p,n)=known(input); let f=wrap(split); let (a,b)=f(*p); n+a+b
        }}");
    assert!(diagnostics(&good).is_empty(), "{:?}", diagnostics(&good));
    let bad = format!("{source}
        fn escape()->&Int {{let local=19; let f=wrap(known); let (p,_)=f(&local); p}}");
    let errors = collect_diagnostics(&bad, |e| e.to_diagnostic());
    assert!(
        errors.iter().any(|e| e.code() == Some("E312") && e.message().contains("captured storage")),
        "{errors:?}"
    );
}
