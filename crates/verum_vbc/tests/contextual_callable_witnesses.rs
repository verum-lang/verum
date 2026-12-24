#![cfg(feature = "codegen")]

use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn a_shadowed_callable_parameter_keeps_the_receivers_residual_result_witness() {
    let source = r#"
        module callback_scope;
        type Adapter<F> is { produce: F };
        implement<F: fn(Int) -> B, B> Adapter<F> {
            fn fold<A, G: fn(A, B) -> A>(self, initial: A, combine: G) -> A {
                combine(initial, (self.produce)(41))
            }
            fn pick<F: fn(&B, &B) -> Bool>(self, first: B, compare: F) -> B {
                self.fold(first, |left, right| {
                    if compare(&left, &right) { left } else { right }
                })
            }
        }
        fn produce(value: Int) -> Int { value + 2 }
        fn greater(left: &Int, right: &Int) -> Bool { *left > *right }
        fn probe() -> Int { Adapter { produce: produce }.pick(17, greater) }
    "#;
    run(source, 43);
}

#[test]
fn the_result_of_a_method_does_not_constrain_its_receiver_factory() {
    run(r#"
        module callback_scope;
        type Cell is { value: Int };
        implement Cell { fn positive(&self) -> Bool { self.value > 0 } }
        fn identity<T>(value: T) -> T { value }
        fn probe() -> Int {
            let cell: Cell = Cell { value: 73 };
            let positive: Bool = identity(cell).positive();
            if positive { cell.value } else { 0 }
        }
    "#, 73);
}

const RECOVERY: &str = r#"
    module callback_scope;
    type Problem is { code: Int };
    type Outcome<T, E> is Good(T) | Bad(E);
    implement<T, E> Outcome<T, E> {
        fn recover_with<F, O: fn(E) -> Outcome<T, F>>(self, recoverer: O) -> Outcome<T, F> {
            match self {
                Outcome.Good(v) => Outcome.Good(v),
                Outcome.Bad(e) => recoverer(e),
            }
        }
    }
"#;

#[test]
fn bound_and_named_function_share_only_their_proven_caller_witnesses() {
    let source = format!("{RECOVERY}{}", r#"
        fn widen<X>(old: Problem) -> Outcome<X, Int> { Outcome.Bad(old.code + X.size) }
        fn measure<T>(value: Outcome<T, Problem>) -> Int {
            match value.recover_with(widen) {
                Outcome.Good(_) => 30,
                Outcome.Bad(count) => count,
            }
        }
        fn recover_with_seed<T, E, F: fn(Problem) -> Outcome<T, E>>(
            recoverer: F, seed: T,
        ) -> Outcome<T, E> {
            recoverer(Problem { code: 12 })
        }
        fn probe() -> Int {
            let good: Outcome<UInt32, Problem> = Outcome.Good(12_u32);
            let bad: Outcome<Byte, Problem> = Outcome.Bad(Problem { code: 42 });
            let extra = recover_with_seed(widen, 1_u32);
            match extra {
                Outcome.Bad(count) => measure(good) + measure(bad) + count,
                _ => 0,
            }
        }
    "#);
    run(&source, 89);
}

#[test]
fn named_callbacks_cannot_change_access_or_claim_an_unconstrained_type() {
    for (generics, argument, output) in [
        ("X", "&mut Problem", "X"),
        ("X, Y", "Problem", "X"),
        ("X", "X", "X"),
    ] {
        let source = format!("{RECOVERY}
            fn inconsistent<{generics}>(value: {argument}) -> Outcome<{output}, Int> {{ Outcome.Bad(2) }}
            fn probe() -> Int {{
                let item: Outcome<Byte, Problem> = Outcome.Bad(Problem {{ code: 1 }});
                let result = item.recover_with(inconsistent);
                0
            }}");
        let ast = verum_fast_parser::Parser::new(&source).parse_module().unwrap();
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("callback_scope"));
        compiler.collect_unit_declarations(&[&ast]).unwrap();
        let error = compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap_err();
        let span = error.span.expect("callback operand");
        assert_eq!(&source[span.start as usize..span.end as usize], "inconsistent", "{error}");
    }
}

#[test]
fn a_result_only_witness_reaches_both_value_producing_branches() {
    run(r#"
        module callback_scope;
        type Stamp<T> is { number: Int };
        fn stamp<T>(number: Int) -> Stamp<T> {
            Stamp { number: if T.id == Bool.id { number } else { -1 } }
        }
        fn identity<T>(value: T) -> T { value }
        fn choose(first: Bool) -> Int {
            let selected: Stamp<Bool> = if identity(first) {
                let other: Stamp<Int> = stamp(4);
                if other.number == -1 { stamp(7) } else { stamp(0) }
            } else {
                match identity(first) { true => stamp(0), false => (stamp(3)) }
            };
            selected.number
        }
        fn probe() -> Int { choose(true) * 10 + choose(false) }
    "#, 73);
}

fn run(source: &str, expected: i64) {
    let ast = verum_fast_parser::Parser::new(source)
        .parse_module()
        .unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("callback_scope"));
    compiler.collect_unit_declarations(&[&ast]).unwrap();
    compiler
        .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
        .unwrap();
    let module = compiler.finalize_module_from_state().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for (route, module) in [("source", module), ("wire", wire)] {
        let entry = module
            .find_function_by_name("callback_scope.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(
            vm.execute_function(entry).expect(route).try_as_i64(),
            Some(expected),
            "{route}"
        );
    }
}

#[test]
fn pattern_payloads_preserve_hidden_implementation_parameters() {
    pattern_payloads(
        "fn(&Self.Item) -> B",
        "transform(&item)",
        "|value: &Int| *value + 4",
    );
}

#[test]
fn consumed_pattern_payloads_can_return_the_selected_callable_result() {
    pattern_payloads(
        "fn(Self.Item) -> B",
        "transform(item)",
        "|value: Int| value + 4",
    );
}

#[test]
fn default_callback_uses_the_selected_item_even_when_the_method_result_differs() {
    // B and F are rebound by the method. The implementation's B is Int,
    // the method's B is Bool, and a different protocol also declares Item.
    let source = r#"
        module callback_scope;
        type Adapter<F> is { produce: F };
        type Other is protocol { type Item; };
        implement<F> Other for Adapter<F> { type Item = Bool; }
        type Producer is protocol {
            type Item;
            fn next(&self) -> Self.Item;
            fn inspect<B, F: fn(&Self.Item) -> B>(&self, test: F) -> B {
                let value = self.next();
                test(&value)
            }
        };
        implement<F: fn(Int) -> B, B> Producer for Adapter<F> {
            type Item = B;
            fn next(&self) -> B { (self.produce)(41) }
        }
        fn produce(n: Int) -> Int { n + 2 }
        fn accept(value: &Int) -> Bool { *value == 43 }
        fn foreign(value: &Bool) -> Bool { *value }
        fn probe() -> Int {
            let adapter = Adapter { produce: produce };
            let yes: Bool = adapter.inspect(accept);
            if yes { 47 } else { 1 }
        }
    "#;
    run(source, 47);
    let invalid = source.replace("inspect(accept)", "inspect(foreign)");
    let ast = verum_fast_parser::Parser::new(&invalid).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("callback_scope"));
    compiler.collect_unit_declarations(&[&ast]).unwrap();
    let error = compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap_err();
    let span = error.span.expect("foreign callback operand");
    assert_eq!(&invalid[span.start as usize..span.end as usize], "foreign", "{error}");
}

#[test]
fn a_blanket_default_checks_its_own_item_instead_of_the_triggering_protocols_item() {
    // Source selects the blanket, but Derived does not inherit Source.Item.
    check_blanket_callback("Bool", ("from_bool", "true"), ("from_int", "43"));
}

#[test]
fn a_blanket_default_can_forward_the_triggering_protocols_item() {
    // T.Item is selected by T: Source before substituting Cell for T.
    // Reinterpreting it as Derived.Item would make this definition cyclic.
    check_blanket_callback("T.Item", ("from_int", "43"), ("from_bool", "true"));
}

fn check_blanket_callback(item: &str, valid: (&str, &str), rejected: (&str, &str)) {
    let source = r#"
        module callback_scope;
        type Source is protocol { type Item; };
        type Derived is protocol {
            type Item;
            fn choose<F: fn(Self.Item) -> Int>(&self, callback: F) -> F { callback }
        };
        implement<T: Source> Derived for T { type Item = $ITEM; }
        type Cell is { value: Int };
        implement Source for Cell { type Item = Int; }
        fn from_bool(value: Bool) -> Int { if value { 47 } else { 0 } }
        fn from_int(value: Int) -> Int { value + 4 }
        fn probe() -> Int {
            let cell = Cell { value: 43 };
            let chosen = cell.choose($CALLBACK);
            chosen($ARG)
        }
    "#.replace("$ITEM", item);
    let program = |(callback, arg): (&str, &str)| {
        source.replace("$CALLBACK", callback).replace("$ARG", arg)
    };
    run(&program(valid), 47);

    // Keep the eventual invocation well-typed for either callback. Only the
    // bound at choose can reject the incompatible callback.
    let invalid = program(rejected);
    let ast = verum_fast_parser::Parser::new(&invalid).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("callback_scope"));
    compiler.collect_unit_declarations(&[&ast]).unwrap();
    let error = compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap_err();
    let span = error.span.expect("blanket callback operand");
    assert_eq!(&invalid[span.start as usize..span.end as usize], rejected.0, "{error}");
}

fn pattern_payloads(callback: &str, call: &str, argument: &str) {
    for (shape, make, pattern) in [
        ("(T)", "((self.produce)(41))", "(item)"),
        (
            "{ value: T }",
            "{ value: (self.produce)(41) }",
            "{ value: item }",
        ),
    ] {
        let source = r#"
            module callback_scope;
            type Maybe<T> is None | Some$SHAPE;
            type Producer is protocol {
                type Item;
                fn next(&mut self) -> Maybe<Self.Item>;
                fn transform_first<B, F: $CALLBACK>(&mut self, transform: F) -> B {
                    while let Maybe.Some$PATTERN = self.next() {
                        return $CALL;
                    }
                    panic("producer returned no value")
                }
            };
            type Adapter<F> is { produce: F };
            implement<F: fn(Int) -> B, B> Producer for Adapter<F> {
                type Item = B;
                fn next(&mut self) -> Maybe<B> { Maybe.Some$MAKE }
            }
            fn produce(value: Int) -> Int { value + 2 }
            fn probe() -> Int {
                let mut adapter = Adapter { produce: produce };
                adapter.transform_first($ARGUMENT)
            }
        "#
        .replace("$SHAPE", shape)
        .replace("$MAKE", make)
        .replace("$PATTERN", pattern)
        .replace("$CALLBACK", callback)
        .replace("$CALL", call)
        .replace("$ARGUMENT", argument);
        run(&source, 47);
    }
}

#[test]
fn context_call_pattern_uses_the_returned_sum_even_without_a_binding() {
    run(r#"
        module callback_scope;
        type Sample is Cold | Warm;
        context protocol Sensor { fn sample() -> Sample; }
        type Source is ();
        implement Sensor for Source { fn sample() -> Sample { Sample.Warm } }
        fn measure() -> Int using [Sensor] {
            let reading: Sample = Sensor.sample();
            if Sensor.sample() is Sample.Cold { return 1; }
            if !(Sensor.sample() is Sample.Warm) { return 2; }
            match reading { Sample.Cold => 3, Sample.Warm => 43 }
        }
        fn probe() -> Int { provide Sensor = Source; measure() }
    "#, 43);
}

#[test]
fn a_payload_cannot_borrow_a_different_nominal_variants_declaration() {
    let source = r#"
        module callback_scope;
        type First<T> is Some(T);
        type Second<T> is Some(T);
        fn probe() -> Int { match First.Some(43) { Second.Some(value) => value } }
    "#;
    let ast = verum_fast_parser::Parser::new(source)
        .parse_module()
        .unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("callback_scope"));
    compiler.collect_unit_declarations(&[&ast]).unwrap();
    let error = compiler
        .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("no declared tag for variant pattern 'Second::Some'")
            && error.to_string().contains("callback_scope.First<Int>"),
        "{error}"
    );
}

#[test]
fn selected_callback_result_reaches_independent_variant_branches() {
    run(r#"
        module callback_scope;
        type Decision<T,E> is Accept(T) | Reject(E);
        fn validate<T>(flag:Bool, check:fn(Bool)->Decision<T,Int>) -> T {
            match check(flag) { Decision.Accept(value) => value, Decision.Reject(_) => panic("rejected") }
        }
        fn number(flag:Bool) -> Int {
            validate(flag, |ok| if ok { Decision.Accept(73) } else { Decision.Reject(9) })
        }
        fn probe() -> Int { number(true) }
    "#, 73);
}

#[test]
fn conflicting_generic_arguments_identify_the_parameter_and_the_source_operand() {
    let source = "module callback_scope;
        fn pair<T>(first:T, second:T) -> T { first }
        fn probe() -> Int { pair(71, false) }";
    let ast = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("callback_scope"));
    compiler.collect_unit_declarations(&[&ast]).unwrap();
    let error = compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap_err();
    let span = error.span.expect("offending call operand");
    assert_eq!(&source[span.start as usize..span.end as usize], "false");
    let message = error.to_string();
    assert!(message.contains("second") && message.contains("Int") && message.contains("Bool"), "{message}");
}
