//! T1687: expression type hints cannot choose a function's residual return target.
//! Parse, lower, serialize and execute local declarations without a stdlib archive.
#![cfg(feature = "codegen")]

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use std::sync::Arc;
use verum_common::Text;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

// These local methods reproduce the standard library's two cross-carrier
// residual conversions. Same-carrier propagation must not call either one.
const DECLARATIONS: &str = r#"
type Failure is { code: Int };
type ConvertedFailure is { code: Int };
type Built is { value: Maybe<Int> };
type Nested is { built: Built };
type ResultField is { value: Result<Int, Failure> };
implement<T, E> Maybe<T> {
    fn from_residual(_residual: Result<Never, E>) -> Maybe<T> { Maybe.None }
}
implement<T> Result<T, Failure> {
    fn from_residual(_residual: Maybe<Never>) -> Result<T, Failure> {
        Result.Err(Failure { code: 83 })
    }
}
implement ConvertedFailure {
    fn from(error: Failure) -> ConvertedFailure {
        ConvertedFailure { code: error.code + 100 }
    }
}
fn missing() -> Result<Maybe<Int>, Failure> { Result.Err(Failure { code: 41 }) }
fn present() -> Result<Maybe<Int>, Failure> { Result.Ok(Maybe.Some(7)) }
fn nullable() -> Result<Maybe<Int>, Failure> { Result.Ok(Maybe.None) }
fn missing_result() -> Result<Result<Int, Failure>, Failure> {
    Result.Err(Failure { code: 41 })
}
fn absent() -> Maybe<Int> { Maybe.None }
fn accept(value: Maybe<Int>) -> Int {
    match value { Maybe.Some(number) => number, Maybe.None => 9 }
}
"#;

fn value(body: &str, expected: i64) {
    let source: Text = format!("{DECLARATIONS}\n{body}").into();
    source_value(source.as_str(), expected);
}

const BOUNDED_WRITERS: &str = r#"
module consumer;
type Failure is { code: Int };
type Other is { code: Int };
type Writer<E> is { error: E };
implement<E> Writer<E> {
    fn apply<F>(&self, value: Int, f: F) -> Result<Int, E>
    where F: fn(Int) -> Result<Int, E>, { f(value) }
}
fn direct<E, F>(seed: E, value: Int, f: F) -> Result<Int, E>
where F: fn(Int) -> Result<Int, E>, { f(value) }
fn item(value: Int) -> Result<Int, Failure> {
    if value < 0 { Result.Err(Failure { code: 37 }) } else { Result.Ok(value + 1) }
}
fn another(value: Int) -> Result<Int, Other> {
    if value < 0 { Result.Err(Other { code: 19 }) } else { Result.Ok(value + 1) }
}
"#;

#[test]
fn selected_callback_results_govern_nested_and_generic_receiver_residuals() {
    let source = format!(r#"{BOUNDED_WRITERS}
fn wrap(value: Int) -> Result<Int, Failure> {{
    direct(Failure {{ code: 0 }}, value, |outer| {{
        let inner = Writer {{ error: Other {{ code: 0 }} }}.apply(-1, |input| {{
            let v = another(input)?;
            Result.Ok(v)
        }});
        let x = item(outer)?;
        match inner {{ Result.Err(e) => Result.Ok(e.code + x), Result.Ok(_) => Result.Ok(0) }}
    }})
}}
fn probe() -> Int {{
    match (wrap(-1), wrap(3)) {{
        (Result.Err(e), Result.Ok(v)) => e.code + v,
        _ => 0,
    }}
}}
"#);
    let module = compile_with_try_carriers(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    for image in [module, wire] {
        let entry = image.find_function_by_name("consumer.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(60));
    }
}

#[test]
fn incompatible_and_undeclared_callback_residuals_remain_errors() {
    let cases = [
        "fn invalid() -> Result<Int, Other> {
            direct(Other { code: 0 }, 3, |input| { let n = item(input)?; Result.Ok(n) })
        }",
        "fn invalid() -> Result<Int, Failure> {
            direct(Failure { code: 0 }, 3, |outer| {
                let ignored = Writer { error: Other { code: 0 } }.apply(outer, |inner| {
                    let n = item(inner)?;
                    Result.Ok(n)
                });
                Result.Ok(outer)
            })
        }",
        "fn ignore<F>(f: F) {}
         fn invalid() -> Result<Int, Failure> {
            ignore(|input: Int| { let n = item(input)?; Result.Ok(n) });
            Result.Ok(0)
         }",
    ];
    for body in cases {
        let error = compile_with_try_carriers(&format!("{BOUNDED_WRITERS}\n{body}"))
            .err().expect("no compatible callback result").to_string();
        assert!(error.contains("conversion") || error.contains("declared From"), "{error}");
    }
}

fn source_value(source: &str, expected: i64) {
    let module = compile_with_try_carriers(source).expect("source VBC");
    assert_probe_value(module, expected);
}

fn assert_probe_value(module: verum_vbc::module::VbcModule, expected: i64) {
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("serialize VBC");
    let module = verum_vbc::deserialize::deserialize_module(&bytes).expect("decode VBC");
    let entry = module
        .functions
        .iter()
        .find(|function| {
            module
                .get_string(function.name)
                .is_some_and(|name| name == "probe" || name.ends_with(".probe"))
        })
        .expect("qualified probe")
        .id;
    let actual = Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .expect("source must execute");
    assert!(actual.is_int(), "expected Int, got {actual:?}");
    assert_eq!(actual.as_i64(), expected);
}

#[test]
fn qualified_result_preserves_the_exact_error_declaration() {
    source_value(r#"
module core.base.result;
type Result<T, E> is Ok(T) | Err(E);
type Failure<T> is { value: T };
implement<T, E> Result<T, E> {
    fn from_residual(residual: Result<Never, E>) -> Result<T, E> {
        match residual {
            Result.Err(error) => Result.Err(error),
            Result.Ok(_) => panic("uninhabited success"),
        }
    }
}
fn missing() -> core.base.result.Result<Int, core.base.result.Failure<Int>> {
    Result.Err(Failure { value: 47 })
}
fn build() -> Result<Bool, Failure<Int>> {
    let value = missing()?;
    Result.Ok(value == 0)
}
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.value } }
"#, 47);
}

#[test]
fn residual_conversion_carries_the_callable_result_witness() {
    source_value(r#"
type Failure is { code: Int };
implement Failure { fn default() -> Failure { Failure { code: 89 } } }
implement<T, E> Result<T, E> {
    fn from_residual(_residual: Maybe<Never>) -> Result<T, E> { Result.Err(E.default()) }
}
fn absent() -> Maybe<Int> { Maybe.None }
fn build() -> Result<Bool, Failure> { let value = absent()?; Result.Ok(value == 0) }
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#, 89);
}

#[test]
fn distinct_error_instantiations_require_the_declared_conversion() {
    source_value(r#"
type Failure<T> is { value: T };
implement Failure<Bool> {
    fn from(error: Failure<Int>) -> Failure<Bool> { Failure { value: error.value == 0 } }
}
fn missing() -> Result<Int, Failure<Int>> { Result.Err(Failure { value: 47 }) }
fn build() -> Result<Int, Failure<Bool>> { let value = missing()?; Result.Ok(value) }
fn probe() -> Int {
    match build() {
        Result.Ok(_) => 0,
        Result.Err(error) => if error.value { 101 } else { 102 },
    }
}
"#, 102);
}

#[test]
fn inferred_try_output_retains_the_applied_receiver_of_a_generic_method() {
    let module = compile_with_try_carriers(r#"
        module lookup;
        mount core.base.maybe.{Maybe, Some, None};
        mount core.base.result.{Result, Ok, Err};
        type Failure is { public code: Int };
        implement<T> Maybe<T> {
            fn ok_or_else<E,F:fn()->E>(self, f:F)->Result<T,E> {
                match self { Some(value) => Ok(value), None => Err(f()) }
            }
        }
        fn lookup(key:Int)->Result<Maybe<(Text,Int)>,Failure> {
            if key < 0 { Err(Failure {code:31}) }
            else if key == 0 { Ok(None) } else { Ok(Some(("row",92))) }
        }
        fn require(key:Int)->Result<(Text,Int),Failure> {
            let relation = lookup(key)?;
            relation.ok_or_else(|| Failure {code:17})
        }
        fn read(key:Int)->Int {
            match require(key) { Ok((_,oid)) => oid, Err(error) => error.code }
        }
        fn probe()->Int { read(1)*10000 + read(0)*100 + read(-1) }
    "#).expect("declared lookup carriers");
    assert_probe_value(module, 921731);
}

#[test]
fn residual_conversion_forwards_the_enclosing_generic_binder() {
    source_value(r#"
type Failure is { code: Int };
implement Failure { fn default() -> Failure { Failure { code: 97 } } }
implement<T, E> Result<T, E> {
    fn from_residual(_residual: Maybe<Never>) -> Result<T, E> { Result.Err(E.default()) }
}
fn absent() -> Maybe<Int> { Maybe.None }
fn build<Error>() -> Result<Bool, Error> { let value = absent()?; Result.Ok(value == 0) }
fn probe() -> Int { match build<Failure>() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#, 97);
}

#[test]
fn residual_aliases_retain_their_instantiated_arguments() {
    source_value(r#"
type Failure is { code: Int };
type Wire<T> is Result<T, Failure>;
implement<T, E> Result<T, E> {
    fn from_residual(residual: Result<Never, E>) -> Result<T, E> {
        match residual {
            Result.Err(error) => Result.Err(error),
            Result.Ok(_) => panic("uninhabited success"),
        }
    }
}
fn missing() -> Wire<Int> { Result.Err(Failure { code: 103 }) }
fn build() -> Wire<Bool> { let value = missing()?; Result.Ok(value == 0) }
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#, 103);
}

#[test]
fn residual_target_belongs_to_the_selected_module_function() {
    source_value(r#"
module codec;
implement<T, E> Result<T, E> {
    fn from_residual(residual: Result<Never, E>) -> Result<T, E> {
        match residual {
            Result.Err(error) => Result.Err(error),
            Result.Ok(_) => panic("uninhabited success"),
        }
    }
}
module alpha {
    public type Failure is { public code: Int };
    fn missing() -> Result<Int, Failure> { Result.Err(Failure { code: 107 }) }
    public fn decode_array() -> Result<Int, Failure> { let value = missing()?; Result.Ok(value) }
}
module beta {
    public fn decode_array() -> Maybe<Int> { Maybe.None }
}
fn probe() -> Int {
    match alpha.decode_array() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#, 107);
}

#[test]
fn propagation_before_record_construction_preserves_the_error() {
    value(
        r#"
fn build() -> Result<Built, Failure> {
    let value = missing()?;
    Result.Ok(Built { value })
}
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        41,
    );
}

#[test]
fn a_maybe_record_field_cannot_convert_the_enclosing_result_error_to_none() {
    value(
        r#"
fn build() -> Result<Built, Failure> { Result.Ok(Built { value: missing()? }) }
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        41,
    );
}

#[test]
fn a_successful_present_field_keeps_its_payload() {
    value(
        r#"
fn build() -> Result<Built, Failure> { Result.Ok(Built { value: present()? }) }
fn probe() -> Int {
    match build() { Result.Ok(built) => accept(built.value), Result.Err(_) => -1 }
}
"#,
        7,
    );
}

#[test]
fn a_successful_nullable_field_is_distinct_from_a_missing_field() {
    value(
        r#"
fn build() -> Result<Built, Failure> { Result.Ok(Built { value: nullable()? }) }
fn probe() -> Int {
    match build() { Result.Ok(built) => accept(built.value), Result.Err(_) => -1 }
}
"#,
        9,
    );
}

#[test]
fn an_annotated_initializer_cannot_change_the_residual_target() {
    value(
        r#"
fn build() -> Result<Built, Failure> {
    let value: Maybe<Int> = missing()?;
    Result.Ok(Built { value })
}
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        41,
    );
}

#[test]
fn a_call_argument_hint_cannot_change_the_residual_target() {
    value(
        r#"
fn build() -> Result<Int, Failure> { Result.Ok(accept(missing()?)) }
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        41,
    );
}

#[test]
fn nested_record_hints_cannot_change_the_residual_target() {
    value(
        r#"
fn build() -> Result<Nested, Failure> {
    Result.Ok(Nested { built: Built { value: missing()? } })
}
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        41,
    );
}

#[test]
fn a_maybe_function_still_converts_a_result_error_to_none() {
    value(
        r#"
fn build() -> Maybe<ResultField> { Maybe.Some(ResultField { value: missing_result()? }) }
fn probe() -> Int { match build() { Maybe.Some(_) => 0, Maybe.None => 29 } }
"#,
        29,
    );
}

#[test]
fn declared_error_conversion_keeps_the_full_function_return_type() {
    value(
        r#"
fn build() -> Result<Built, ConvertedFailure> { Result.Ok(Built { value: missing()? }) }
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        141,
    );
}

#[test]
fn a_plain_try_block_catches_the_field_error_locally() {
    value(
        r#"
fn probe() -> Int {
    let outcome = try { Built { value: missing()? } };
    match outcome { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        41,
    );
}

#[test]
fn a_recover_block_catches_the_field_error_locally() {
    value(
        r#"
fn probe() -> Int {
    let built = try { Built { value: missing()? } }
        recover { error => Built { value: Maybe.Some(error.code) } };
    accept(built.value)
}
"#,
        41,
    );
}

#[test]
fn an_explicit_closure_owns_its_result_target() {
    value(
        r#"
fn probe() -> Int {
    let work = || -> Result<Built, Failure> { Result.Ok(Built { value: missing()? }) };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        41,
    );
}

#[test]
fn an_inferred_closure_owns_its_result_target() {
    value(
        r#"
fn probe() -> Int {
    let work = || { Result.Ok(Built { value: missing()? }) };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        41,
    );
}

#[test]
fn a_callback_annotation_keeps_its_own_return_target() {
    value(
        r#"
fn probe() -> Int {
    let work: fn() -> Result<Built, Failure> = || { Result.Ok(Built { value: missing()? }) };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        41,
    );
}

#[test]
fn callable_try_boundary_does_not_inherit_the_enclosing_handler() {
    value(
        r#"
fn probe() -> Int {
    try {
        let work = || -> Result<Int, Failure> { let value = missing()?; Result.Ok(7) };
        match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
    } recover { _ => 99 }
}
"#,
        41,
    );
}

#[test]
fn callable_try_boundary_can_be_called_after_the_outer_handler_ends() {
    value(
        r#"
fn probe() -> Int {
    let work = try {
        || -> Result<Int, Failure> { let value = missing()?; Result.Ok(7) }
    } recover { _ => || -> Result<Int, Failure> { Result.Ok(0) } };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        41,
    );
}

#[test]
fn callable_try_boundary_retains_a_handler_inside_the_closure() {
    value(
        r#"
fn probe() -> Int {
    try {
        let work = || -> Result<Int, Failure> {
            let code = try { let value = missing()?; 0 } recover { error => error.code };
            Result.Ok(code + 1)
        };
        match work() { Result.Ok(code) => code, Result.Err(_) => 0 }
    } recover { _ => 99 }
}
"#,
        42,
    );
}

#[test]
fn callable_try_boundary_restores_the_enclosing_handler_after_compilation() {
    value(
        r#"
fn probe() -> Int {
    try {
        let work = || -> Result<Int, Failure> { Result.Ok(7) };
        let value = missing()?;
        0
    } recover { error => error.code + 2 }
}
"#,
        43,
    );
}

#[test]
fn nested_closure_compilation_restores_the_outer_residual_target() {
    value(
        r#"
fn build() -> Result<Built, Failure> {
    let work = || -> Maybe<Int> { let value = missing()?; Maybe.Some(7) };
    let marker = match work() { Maybe.None => 29, Maybe.Some(_) => 0 };
    if marker != 29 { return Result.Ok(Built { value: Maybe.None }); }
    let value = missing()?;
    Result.Ok(Built { value })
}
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        41,
    );
}

#[test]
fn a_result_function_still_converts_a_maybe_residual() {
    value(
        r#"
fn build() -> Result<Int, Failure> { Result.Ok(absent()?) }
fn probe() -> Int { match build() { Result.Ok(_) => 0, Result.Err(error) => error.code } }
"#,
        83,
    );
}

#[test]
fn contextual_residual_uses_full_let_callable_signature() {
    value(
        r#"
fn probe() -> Int {
    let work: fn() -> Result<Built, ConvertedFailure> = || {
        Result.Ok(Built { value: missing()? })
    };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_uses_full_callback_parameter_signature() {
    value(
        r#"
fn invoke(work: fn() -> Result<Built, ConvertedFailure>) -> Result<Built, ConvertedFailure> {
    work()
}
fn probe() -> Int {
    match invoke(|| { Result.Ok(Built { value: missing()? }) }) {
        Result.Ok(_) => 0, Result.Err(error) => error.code,
    }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_uses_full_callable_record_field_signature() {
    value(
        r#"
type Task is { work: fn() -> Result<Built, ConvertedFailure> };
fn probe() -> Int {
    let task = Task { work: || { Result.Ok(Built { value: missing()? }) } };
    match (task.work)() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_preserves_an_explicit_closure_error_conversion() {
    value(
        r#"
fn probe() -> Int {
    let work = || -> Result<Built, ConvertedFailure> {
        Result.Ok(Built { value: missing()? })
    };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_uses_full_static_callback_signature() {
    value(
        r#"
type Runner is { marker: Int };
implement Runner {
    fn invoke(work: fn() -> Result<Built, ConvertedFailure>) -> Result<Built, ConvertedFailure> {
        work()
    }
}
fn probe() -> Int {
    match Runner.invoke(|| { Result.Ok(Built { value: missing()? }) }) {
        Result.Ok(_) => 0, Result.Err(error) => error.code,
    }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_uses_full_instance_callback_signature() {
    value(
        r#"
type Runner is { marker: Int };
implement Runner {
    fn invoke(&self, work: fn() -> Result<Built, ConvertedFailure>) -> Result<Built, ConvertedFailure> {
        work()
    }
}
fn probe() -> Int {
    let runner = Runner { marker: 0 };
    match runner.invoke(|| { Result.Ok(Built { value: missing()? }) }) {
        Result.Ok(_) => 0, Result.Err(error) => error.code,
    }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_uses_full_callable_assignment_signature() {
    value(
        r#"
fn probe() -> Int {
    let mut work: fn() -> Result<Built, ConvertedFailure> = || {
        Result.Ok(Built { value: Maybe.None })
    };
    work = || { Result.Ok(Built { value: missing()? }) };
    match work() { Result.Ok(_) => 0, Result.Err(error) => error.code }
}
"#,
        141,
    );
}

#[test]
fn contextual_residual_keeps_sibling_callback_signatures_independent() {
    value(
        r#"
fn combine(first: fn() -> Result<Built, ConvertedFailure>, second: fn() -> Maybe<Int>) -> Int {
    let left = match first() { Result.Ok(_) => 0, Result.Err(error) => error.code };
    let right = match second() { Maybe.Some(_) => 0, Maybe.None => 29 };
    left + right
}
fn probe() -> Int {
    combine(
        || { Result.Ok(Built { value: missing()? }) },
        || { let value = missing()?; Maybe.Some(0) },
    )
}
"#,
        170,
    );
}

#[test]
fn success_projection_through_a_match_keeps_its_declared_field_owner() {
    let module = compile_with_try_carriers(r#"
module receipts;
type Row is { marker: Int, rows: Int };
type Other is { owner: Text, slot: Int, state: Bool, rows: Int };
fn query(found: Bool) -> Result<Row, Int> {
    if found { Result.Ok(Row { marker: 17, rows: 42 }) } else { Result.Err(9) }
}
implement<T, E> Result<T, E> {
    fn translate_error<F, G: fn(E) -> F>(self, convert: G) -> Result<T, F> {
        match self { Result.Ok(value) => Result.Ok(value), Result.Err(error) => Result.Err(convert(error)) }
    }
    fn translate_value<F, G: fn(T) -> F>(self, convert: G) -> Result<F, E> {
        match self { Result.Ok(value) => Result.Ok(convert(value)), Result.Err(error) => Result.Err(error) }
    }
}
fn read(active: Bool, found: Bool) -> Result<Int, Int> {
    let row = match active {
        true => query(found).translate_error(|error| error + 3)?,
        false => return Result.Err(39),
    };
    Result.Ok(row.rows)
}
fn remap() -> Result<Int, Int> {
    let other = query(true).translate_value(|_| Other { owner: "other", slot: 7, state: true, rows: 57 })?;
    Result.Ok(other.rows)
}
fn inspect() -> Int {
    let ok = match read(true, true) { Result.Ok(i) => i, Result.Err(_) => 0 };
    let mapped = match read(true, false) { Result.Err(i) => i, _ => 0 };
    let inactive = match read(false, true) { Result.Err(i) => i, _ => 0 };
    let other = match remap() { Result.Ok(i) => i, _ => 0 };
    if ok == 42 && mapped == 12 && inactive == 39 && other == 57 { 1 } else { 0 }
}
"#).expect("source VBC");
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for module in [module, wire] {
        let read = module
            .get_function(module.find_function_by_name("receipts.read").unwrap())
            .unwrap();
        let start = read.bytecode_offset as usize;
        let ops = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + read.bytecode_length as usize],
        )
        .unwrap();
        use verum_vbc::instruction::Instruction;
        assert!(
            ops.iter()
                .any(|op| matches!(op, Instruction::GetF { field_idx: 1, .. })),
            "{ops:?}"
        );
        assert!(
            !ops.iter()
                .any(|op| matches!(op, Instruction::GetFieldNamed { .. })),
            "{ops:?}"
        );
        let probe = module.find_function_by_name("receipts.inspect").unwrap();
        assert_eq!(
            Interpreter::new(Arc::new(module))
                .execute_function(probe)
                .unwrap()
                .as_i64(),
            1
        );
    }
}

const PROPAGATED_ARGUMENTS: &str = r#"
module core.propagated;
mount core.base.result.Result;
mount core.base.maybe.Maybe;
type Marker is Key(Int);
type Checked<T> is Result<T, Int>;
fn selected(ok: Bool) -> Checked<Marker> {
    if ok { Result.Ok(Key(73)) } else { Result.Err(29) }
}
fn optional(ok: Bool) -> Maybe<Marker> {
    if ok { Maybe.Some(Key(17)) } else { Maybe.None }
}
fn identity<T>(item: T) -> T { item }
"#;

fn compile_with_try_carriers(source: &str) -> verum_vbc::codegen::CodegenResult<verum_vbc::module::VbcModule> {
    use verum_ast::{FileId, ItemKind};
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::ItemFailurePolicy;

    let parser = FastParser::new();
    let result = selected_stdlib::nominal_declaration("base/result.vr", "Result", 0);
    let maybe = selected_stdlib::nominal_declaration("base/maybe.vr", "Maybe", 1);
    let caller = parser.parse_module_str(source, FileId::new(3)).expect("caller syntax");
    let supplies_result = caller.file_header_index().is_some_and(|index| {
        matches!(&caller.items[index].kind, ItemKind::Module(header) if header.name.as_str() == "core.base.result")
    }) && caller.items.iter().any(|item| {
        matches!(&item.kind, ItemKind::Type(ty) if ty.name.as_str() == "Result")
    });
    let units: verum_common::List<_> = (!supplies_result).then_some(&result).into_iter()
        .chain([&maybe, &caller]).collect();
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(""));
    generator.initialize();
    generator.collect_unit_declarations(&units)?;
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, ItemFailurePolicy::Strict)?;
    generator.finalize_module()
}

fn compile_propagated_argument(body: &str) -> verum_vbc::codegen::CodegenResult<verum_vbc::module::VbcModule> {
    compile_with_try_carriers(&format!("{PROPAGATED_ARGUMENTS}\n{body}"))
}

#[test]
fn generic_argument_receives_the_selected_success_payload() {
    let module = compile_propagated_argument(r#"
        fn collect_result(ok: Bool) -> Result<Marker, Int> { Result.Ok(identity(selected(ok)?)) }
        type Producer is { ok: Bool };
        implement Producer { fn next(&self) -> Checked<Marker> { selected(self.ok) } }
        fn from_method(ok: Bool) -> Result<Marker, Int> {
            let producer = Producer { ok };
            Result.Ok(identity(producer.next()?))
        }
        fn nullable(ok: Bool) -> Maybe<Marker> { Maybe.Some(identity(optional(ok)?)) }
        fn probe() -> Int {
            if collect_result(true) is Result.Ok(Key(73)) && collect_result(false) is Result.Err(29)
                && from_method(true) is Result.Ok(Key(73)) && from_method(false) is Result.Err(29)
                && nullable(true) is Maybe.Some(Key(17)) && nullable(false) is Maybe.None
            { 1 } else { 0 }
        }
    "#).expect("inferred payload");
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module(&bytes).unwrap()] {
        let entry = image.find_function_by_name("core.propagated.probe").unwrap();
        let result = Interpreter::new(Arc::new(image)).execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(1));
    }
}

#[test]
fn incompatible_generic_argument_cannot_replace_the_success_payload() {
    let error = compile_propagated_argument(r#"
        fn invalid(ok: Bool) -> Result<Int, Int> {
            Result.Ok(identity<Int>(selected(ok)?))
        }
    "#).expect_err("the selected payload is Marker");
    assert!(error.to_string().contains("conflicting source argument"), "{error}");
}

#[test]
fn a_next_method_without_a_try_carrier_is_rejected() {
    let error = compile_propagated_argument(r#"
        type Source is ();
        implement Source { fn next_back(&self) -> Int { 17 } }
        fn invalid(source: &Source) -> Maybe<Int> {
            let item = source.next_back()?;
            Maybe.Some(item)
        }
    "#).expect_err("a method name cannot declare a Try carrier");
    assert!(error.to_string().contains("no declared Try carrier"), "{error}");
}

#[test]
fn refined_success_preserves_the_selected_generic_error() {
    let module = compile_with_try_carriers(r#"
        module verified_count;
        mount core.base.result.Result;
        type Rejected is { code: Int };
        type Report is { value: Int };
        implement Report {
            fn from(error: Rejected) -> Report { Report { value: error.code + 1 } }
        }
        implement<T, E> Result<T, E> {
            fn from_residual(residual: Result<Never, E>) -> Result<T, E> {
                match residual {
                    Result.Err(error) => Result.Err(error),
                    Result.Ok(_) => panic("impossible"),
                }
            }
        }
        fn read<E>(n: Int, error: E) -> Result<Int { >= 0 }, E> {
            if n >= 0 { Result.Ok(n) } else { Result.Err(error) }
        }
        fn retain(n: Int) -> Result<Bool, Rejected> {
            let count = read<Rejected>(n, Rejected { code: 17 })?;
            Result.Ok(count == 42)
        }
        fn convert() -> Result<Bool, Report> {
            let count = read<Rejected>(-1, Rejected { code: 31 })?;
            Result.Ok(count == 42)
        }
        fn probe() -> Int {
            if retain(42) is Result.Ok(true) && retain(-1) is Result.Err(Rejected { code: 17 })
                && convert() is Result.Err(Report { value: 32 }) { 1 } else { 0 }
        }
    "#).expect("the error arm does not depend on the successful value's refinement");
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module(&wire).unwrap()] {
        let entry = image.find_function_by_name("verified_count.probe").unwrap();
        let result = Interpreter::new(Arc::new(image)).execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(1));
    }
}

#[test]
fn a_refined_success_cannot_authorize_an_unrelated_error_conversion() {
    let error = compile_with_try_carriers(r#"
        module refused_count;
        mount core.base.result.Result;
        type Rejected is { code: Int };
        type Unrelated is { code: Int };
        fn read<E>(n: Int, error: E) -> Result<Int { >= 0 }, E> {
            if n >= 0 { Result.Ok(n) } else { Result.Err(error) }
        }
        fn invalid() -> Result<Bool, Unrelated> {
            let count = read<Rejected>(-1, Rejected { code: 31 })?;
            Result.Ok(count == 42)
        }
    "#).expect_err("equal layouts do not establish an error conversion");
    assert!(error.to_string().contains("no declared conversion"), "{error}");
}

#[test]
fn outgoing_refined_success_keeps_its_declared_error() {
    let module = compile_with_try_carriers(r#"
        module outgoing;
        mount core.base.result.Result;
        type Rejected is { code: Int };
        fn check<E>(ok: Bool, failure: E) -> Result<(), E> {
            if ok { Result.Ok(()) } else { Result.Err(failure) }
        }
        fn count<E>(ok: Bool, failure: E) -> Result<Int { >= 0 }, E> {
            check<E>(ok, failure)?;
            Result.Ok(7)
        }
        fn probe() -> Int {
            let accepted = count<Rejected>(true, Rejected { code: 12 });
            let refused = count<Rejected>(false, Rejected { code: 13 });
            if accepted is Result.Ok(7) && refused is Result.Err(Rejected { code: 13 }) { 73 } else { 0 }
        }
    "#).expect("an error return does not inhabit the successful refinement");
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [
        module,
        verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap(),
    ] {
        let entry = image.find_function_by_name("outgoing.probe").unwrap();
        let result = Interpreter::try_new_validated(image.into())
            .unwrap()
            .execute_function(entry)
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
}

#[test]
fn outgoing_refinement_cannot_change_the_residual_owner() {
    let error = compile_with_try_carriers(
        r#"
        module refused;
        mount core.base.result.Result;
        type Rejected is { code: Int };
        type Other is { code: Int };
        fn check() -> Result<(), Rejected> { Result.Err(Rejected { code: 13 }) }
        fn count() -> Result<Int { >= 0 }, Other> {
            check()?;
            Result.Ok(7)
        }
    "#,
    )
    .expect_err("the refined success field cannot authorize a foreign error");
    assert!(
        error.to_string().contains("no declared conversion"),
        "{error}"
    );
}
