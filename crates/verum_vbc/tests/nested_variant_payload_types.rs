#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

fn run(source: &str, result_type: Option<&str>) -> i64 {
    run_checked(source, result_type, |_| {})
}

fn run_checked(source: &str, result_type: Option<&str>, check: impl Fn(&Interpreter)) -> i64 {
    let source = format!("mount core.base.result.Result;\ntype Poll<T> is Pending | Ready(T);\n{source}\nfn after_probe() {{}}");
    let ast = Parser::new(&source).parse_module().expect("parse");
    // Constructor tests need the real payload declaration, not the historical
    // bootstrap name/tag seed. This selection keeps the production declaration
    // unchanged; no Result methods are called by this fixture.
    let mut result = Parser::new(include_str!("../../../core/base/result.vr"))
        .parse_module().expect("production Result grammar");
    result.items.retain(|item| match &item.kind {
        verum_ast::ItemKind::Module(decl) => decl.items.is_none(),
        verum_ast::ItemKind::Type(decl) => decl.name.name == "Result",
        _ => false,
    });
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("nested_payload_pins"));
    let units = [&result, &ast];
    codegen.collect_unit_declarations(&units).expect("complete declarations");
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).expect("compile");
    let module = codegen.finalize_module().expect("complete module");
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).expect("serialize"),
    ).expect("deserialize");
    if let Some(expected) = result_type {
        assert_eq!(
            codegen
                .variable_type_names()
                .get("result")
                .map(String::as_str),
            Some(expected),
            "match result must carry the nested payload's type"
        );
    }
    let entry = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n == "probe" || n.ends_with(".probe"))
        })
        .expect("probe")
        .id;
    let execute = |module| {
        verum_vbc::validate::validate_module(&module).expect("valid bytecode");
        let mut vm = Interpreter::new(Arc::new(module));
        let value = vm.execute_function(entry).expect("execute");
        assert!(value.is_int(), "expected Int, got {value:?}");
        check(&vm);
        value.as_i64()
    };
    let value = execute(module);
    assert_eq!(execute(wire), value, "serialized match changed its result");
    value
}

#[test]
fn complementary_result_payloads_survive_a_second_match() {
    let source = r#"
        type Fault is Closed | Failed(Int);
        fn get(ok: Bool) -> Result<Int, Fault> {
            if ok { Result.Ok(31) } else { Result.Err(Fault.Failed(42)) }
        }
        fn queue(ok: Bool) -> Result<(), Fault> {
            let pending = match get(ok) { ARMS };
            match pending {
                Result.Ok(()) => Result.Ok(()),
                Result.Err(e) => Result.Err(e),
            }
        }
        fn code(ok: Bool) -> Int {
            match queue(ok) {
                Result.Ok(()) => 31,
                Result.Err(e) => match e { Fault.Failed(n) => n, Fault.Closed => -1 },
            }
        }
        fn probe() -> Int { code(true) * 100 + code(false) }
    "#;
    let failed = "Result.Err(e) => Result.Err(e),";
    for success in [
        "Result.Ok(_) => Result.Ok(()),",
        "Result.Ok(n) => { assert_eq(n, 31); Result.Ok(()) },",
    ] {
        for arms in [format!("{success} {failed}"), format!("{failed} {success}")] {
            assert_eq!(run(&source.replace("ARMS", &arms), None), 3142, "{arms}");
        }
    }
}

#[test]
fn aliased_sum_uses_the_targets_tags_and_substituted_payloads() {
    let source = r#"
type Failure is { padding: Int, value: Int };
type Flip<A, B> is Result<B, A>;
type Outcome<T> is Flip<Failure, T>;
fn read(ok: Bool) -> Outcome<Int> {
    if ok { Result.Ok(7) } else { Result.Err(Failure { padding: 100, value: 5 }) }
}
fn probe() -> Int {
    let success = read(true) is Result.Ok;
    let result = match read(false) { Result.Err(e) => e.value, _ => -1 };
    if success { 10 * result + 7 } else { -1 }
}
"#;
    assert_eq!(run(source, None), 57);
}

#[test]
fn nested_record_binding_uses_its_own_field_layout() {
    assert_eq!(
        run(
            r#"
type Decoy is { answer: Int, padding: Int, extra: Int };
type Answer is { padding: Int, answer: Int };
fn probe() -> Int {
    let input: Poll<Result<Answer, Bool>> = Poll.Ready(Result.Ok(Answer { padding: 99, answer: 7 }));
    match input { Poll.Ready(Result.Ok(value)) => value.answer, _ => -1 }
}
"#,
            None
        ),
        7
    );
}

#[test]
fn nested_record_match_result_preserves_nominal_identity() {
    assert_eq!(
        run(
            r#"
type Decoy is { answer: Int, padding: Int, extra: Int };
type Answer is { padding: Int, answer: Int };
fn probe() -> Int {
    let input: Poll<Result<Answer, Bool>> = Poll.Ready(Result.Ok(Answer { padding: 99, answer: 7 }));
    let result = match input {
        Poll.Ready(Result.Ok(value)) => value,
        _ => Answer { padding: 88, answer: -1 },
    };
    result.answer
}
"#,
            Some("nested_payload_pins.Answer")
        ),
        7
    );
}

#[test]
fn selected_branch_owns_its_result_and_preserves_the_original_payload() {
    let source = r#"
type Cell is { value: Int };
fn inspect(take: Bool) -> Int {
    let input: Poll<Result<Cell, Bool>> = Poll.Ready(Result.Ok(Cell { value: 7 }));
    let mut selected = match input {
        Poll.Ready(Result.Ok(cell)) if take => { (cell) },
        _ => Cell { value: 20 },
    };
    let before = selected.value;
    selected.value = 9;
    let original = match input { Poll.Ready(Result.Ok(cell)) => cell.value, _ => -1 };
    before * 100 + selected.value * 10 + original
}
fn probe() -> Int { inspect(true) * 10000 + inspect(false) }
"#;
    assert_eq!(run(source, None), 797 * 10000 + 2097);
}

#[test]
fn returning_an_exclusive_payload_consumes_the_retiring_parameter() {
    let value = run(r#"
        type affine Token is { value: Int };
        type Message is Data(Token) | Empty;
        fn extract(input: Message) -> Token {
            match input { Message.Data(token) => token, Message.Empty => Token { value: 0 } }
        }
        fn probe() -> Int {
            let selected = extract(Message.Data(Token { value: 73 }));
            selected.value
        }
    "#, None);
    assert_eq!(value, 73);
}

#[test]
fn matching_an_exclusive_payload_does_not_transfer_it_out_of_a_live_owner() {
    let ast = Parser::new(r#"
        type affine Token is { value: Int };
        type Message is Data(Token) | Empty;
        fn extract(input: Message) -> Token {
            let selected = match input { Message.Data(token) => token, Message.Empty => Token { value: 0 } };
            match input { Message.Data(token) => assert_eq(token.value, selected.value), _ => {} };
            selected
        }
    "#).parse_module().expect("parse");
    let error = VbcCodegen::with_config(CodegenConfig::new("ownership"))
        .compile_module(&ast).expect_err("matching the payload leaves its owner intact");
    assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
}

#[test]
fn a_temporary_scrutinee_and_its_selected_value_have_balanced_lifetimes() {
    let source = r#"
type Cell is { value: Int };
fn make() -> Poll<Cell> { Poll.Ready(Cell { value: 7 }) }
fn probe() -> Int {
    let selected = match make() { Poll.Ready(cell) => cell, _ => Cell { value: -1 } };
    selected.value
}
"#;
    assert_eq!(run_checked(source, None, |vm| {
        let stats = vm.state.heap.stats();
        assert!(stats.total_allocs > 0);
        assert_eq!(stats.total_frees, stats.total_allocs);
    }), 7);
}

#[test]
fn a_generic_branch_returns_an_independently_owned_value() {
    let source = r#"
type Cell is { value: Int };
fn choose<T>(first: Bool, left: T, right: T) -> T {
    if first { left } else { right }
}
fn probe() -> Int {
    let left = Cell { value: 3 };
    let right = Cell { value: 7 };
    let mut selected = choose<Cell>(false, left, right);
    let before = selected.value;
    selected.value = 9;
    before * 100 + left.value * 10 + right.value
}
"#;
    assert_eq!(run_checked(source, None, |vm| {
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_frees, stats.total_allocs);
    }), 737);
}

#[test]
fn nested_int_match_result_carries_int_and_formats_as_int() {
    assert_eq!(
        run(
            r#"
fn probe() -> Int {
    let input: Poll<Result<Int, Bool>> = Poll.Ready(Result.Ok(1));
    let result = match input { Poll.Ready(Result.Ok(value)) => value, _ => -1 };
    let displayed = f"{result}";
    if displayed == "1" { 7 } else { -1 }
}
"#,
            Some("Int")
        ),
        7
    );
}

#[test]
fn nested_err_payload_uses_the_error_argument() {
    assert_eq!(
        run(
            r#"
type Decoy is { answer: Int, padding: Int, extra: Int };
type Answer is { padding: Int, answer: Int };
fn probe() -> Int {
    let input: Poll<Result<Bool, Answer>> = Poll.Ready(Result.Err(Answer { padding: 99, answer: 7 }));
    match input { Poll.Ready(Result.Err(value)) => value.answer, _ => -1 }
}
"#,
            None
        ),
        7
    );
}

#[test]
fn nested_context_is_restored_for_the_next_payload() {
    assert_eq!(
        run(
            r#"
type Decoy is { answer: Int, padding: Int, extra: Int };
type Answer is { padding: Int, answer: Int };
type Other is { answer: Int, padding: Int };
type Pair<A, B> is Both(A, B);
fn probe() -> Int {
    let input: Pair<Result<Answer, Bool>, Other> = Pair.Both(
        Result.Ok(Answer { padding: 99, answer: 3 }), Other { answer: 4, padding: 88 }
    );
    match input { Pair.Both(Result.Ok(value), other) => value.answer + other.answer, _ => -1 }
}
"#,
            None
        ),
        7
    );
}

#[test]
fn a_different_nested_variant_still_takes_the_fallback() {
    assert_eq!(
        run(
            r#"
type Answer is { padding: Int, answer: Int };
fn probe() -> Int {
    let input: Poll<Result<Answer, Bool>> = Poll.Ready(Result.Err(false));
    match input { Poll.Ready(Result.Ok(value)) => value.answer, _ => 7 }
}
"#,
            None
        ),
        7
    );
}

#[test]
fn nested_variant_tests_use_the_instantiated_field_owner() {
    assert_eq!(
        run(
            r#"
type Answer is Busy | ReadyNow;
type Decoy is ReadyNow | Ignored;
type Pair<A, B> is First(A) | Second(B);
fn classify(value: Pair<Decoy, Answer>) -> Int {
    match value {
        Pair.Second(ReadyNow) => 40,
        Pair.Second(Busy) => 3,
        _ => 1,
    }
}
fn probe() -> Int {
    classify(Pair.Second(Answer.ReadyNow)) +
    classify(Pair.Second(Answer.Busy)) +
    classify(Pair.First(Decoy.ReadyNow))
}
"#,
            None,
        ),
        44
    );
}

#[test]
fn unresolved_variant_patterns_have_no_runtime_tag() {
    let ast = Parser::new(
        "type State is Open | Closed; fn test(s: State) -> Bool { match s { Unresolved => true, _ => false } }",
    )
    .parse_module()
    .unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("pattern_test"))
        .compile_module(&ast)
        .expect_err("unresolved variant name must not become a discriminant");
    assert!(error.to_string().contains("Unresolved"), "{error}");
}

#[test]
fn tuple_patterns_use_each_elements_declared_variant_order() {
    assert_eq!(
        run(
            r#"
type Left is Other | Hit;
type Right is Hit | Other;
fn classify(left: Left, right: Right) -> Int {
    match (left, right) {
        (Hit, Hit) => 7,
        (Hit, Other) => 5,
        (Other, Hit) => 3,
        (Other, Other) => 1,
    }
}
fn nested(pair: (Right, Left), left: Left) -> Int {
    match (left, pair) { (Hit, (Hit, Other)) => 2, _ => 0 }
}
fn probe() -> Int {
    classify(Left.Hit, Right.Hit) * 1000
    + classify(Left.Hit, Right.Other) * 100
    + classify(Left.Other, Right.Hit) * 10
    + classify(Left.Other, Right.Other)
    + nested((Right.Hit, Left.Other), Left.Hit)
}
"#,
            None,
        ),
        7533
    );
}

#[test]
fn writing_a_borrowed_scalar_or_record_updates_the_original_variant() {
    let source = r#"
        module projection;
        type Cell is { value: Int };
        type Choice<T> is Empty | Value(T);
        fn set_scalar(sum: &mut Choice<Int>) {
            match sum { Choice.Value(value) => { *value = 73; }, Choice.Empty => {}, }
        }
        fn set_record(sum: &mut Choice<Cell>) {
            match sum { Choice.Value(cell) => { cell.value = 41; }, Choice.Empty => {}, }
        }
        public fn observe() -> Int {
            let mut a = Choice.Value(5);
            let mut b = Choice.Value(Cell { value: 7 });
            set_scalar(&mut a);
            set_record(&mut b);
            let left = match a { Choice.Value(value) => value, Choice.Empty => 0 };
            let right = match b { Choice.Value(cell) => cell.value, Choice.Empty => 0 };
            left + right
        }
    "#;
    let syntax = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&syntax).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    verum_vbc::validate::validate_module(&module).unwrap();
    let observe = module.find_function_by_name("projection.observe").unwrap();
    let value = Interpreter::new(Arc::new(module))
        .execute_function(observe).unwrap();
    assert_eq!(value.try_as_i64(), Some(114));
}
