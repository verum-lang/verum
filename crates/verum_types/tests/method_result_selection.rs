//! Generic output selection must use the exact protocol application.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

const ADAPTER: &str = r#"
    type Producer<T> is protocol { fn make(input: T) -> Self; };
    type Adapt<U> is protocol { fn adapt(self) -> U; };
    implement<T, U: Producer<T>> Adapt<U> for T {
        fn adapt(self) -> U { U.make(self) }
    }
"#;
const INPUTS: &str = r#"
    type Packet is { raw: Int };
    type Parcel is { units: Int };
    type Alternate is { amount: Int };
"#;
const CONCRETE: &str = r#"
    implement Producer<Packet> for Parcel {
        fn make(input: Packet) -> Parcel { Parcel { units: input.raw + 13 } }
    }
"#;
const CHECKED: &str = r#"
    type Envelope<T, E> is { value: T, error: E };
    type CheckedProducer<T> is protocol {
        type Fault;
        fn assemble(input: T) -> Envelope<Self, Self.Fault>;
    };
    type CheckedAdapt<U> is protocol {
        type Issue;
        fn adapt_checked(self) -> Envelope<U, Self.Issue>;
    };
    implement<T, U: CheckedProducer<T>> CheckedAdapt<U> for T {
        type Issue = U.Fault;
        fn adapt_checked(self) -> Envelope<U, U.Fault> { U.assemble(self) }
    }
"#;
const CHECKED_INPUTS: &str = r#"
    type Parcel is { units: Int };
    type Payload is { handoff: Envelope<Parcel, Int> };
    implement CheckedProducer<Payload> for Parcel {
        type Fault = Int;
        fn assemble(input: Payload) -> Envelope<Parcel, Int> { input.handoff }
    }
"#;

fn errors(declarations: &str, clients: &str) -> List<Text> {
    let source = format!("module transport;\n{declarations}\n{clients}");
    let module = Parser::new(&source).parse_module().expect("valid program");
    let mut checker = TypeChecker::new();
    checker.set_generic_associated_types_enabled(true);
    checker.register_primitives();
    checker.set_current_module_path("transport");
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module)
        .iter()
        .map(|error| Text::from(format!("{error:?}")))
        .collect();
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| Text::from(d.message().to_string())),
    );
    errors
}
fn expect(declarations: &str, client: &str, valid: bool) {
    let errors = errors(declarations, client);
    assert_eq!(errors.is_empty(), valid, "{client}\n{errors:#?}");
    if !valid {
        assert!(
            errors.iter().any(|e| e.contains("adapt")
                || e.contains("Adapt")
                || e.contains("ambiguous")
                || e.contains("Ambiguous")),
            "unrelated rejection {errors:?}"
        );
    }
}

#[test]
fn a_concrete_result_proves_the_exact_method_requirement() {
    let valid = format!("{ADAPTER}{INPUTS}{CONCRETE}");
    expect(
        &valid,
        "fn direct(input: Packet) -> Parcel { Parcel.make(input) }",
        true,
    );
    expect(
        &valid,
        "fn wrap(input: Packet) -> Parcel { input.adapt() }",
        true,
    );
    expect(
        &valid,
        "fn wrap(input: Packet) -> Parcel { let value: Parcel = input.adapt(); value }",
        true,
    );
    expect(
        &valid,
        "fn wrong(input: Packet) -> Alternate { input.adapt() }",
        false,
    );
    expect(
        &format!("{ADAPTER}{INPUTS}"),
        "fn missing(input: Packet) -> Parcel { input.adapt() }",
        false,
    );
}

#[test]
fn result_selection_never_supplies_an_unconstrained_owner() {
    let valid = format!("{ADAPTER}{INPUTS}{CONCRETE}");
    expect(
        &valid,
        "fn bare(input: Packet) { let candidate = input.adapt(); }",
        false,
    );
    expect(
        &valid,
        "fn generic<T>(input: Packet) -> T { input.adapt() }",
        false,
    );
    expect(
        &valid,
        "fn nested(input: Packet) -> Parcel { input.adapt().adapt() }",
        false,
    );
}

#[test]
fn independent_owner_applications_have_independent_outputs() {
    let valid = format!("{ADAPTER}{INPUTS}{CONCRETE}");
    let second = r#"
        implement Producer<Packet> for Alternate {
            fn make(item: Packet) -> Alternate { Alternate { amount: item.raw } }
        }
        fn first(input: Packet) -> Parcel { input.adapt() }
        fn second(input: Packet) -> Alternate { input.adapt() }
    "#;
    expect(&valid, second, true);
}

#[test]
fn a_projection_is_proved_by_the_chosen_implementation() {
    let declarations = format!("{CHECKED}{CHECKED_INPUTS}");
    expect(
        &declarations,
        "fn direct(input: Payload) -> Envelope<Parcel, Int> { Parcel.assemble(input) }",
        true,
    );
    expect(
        &declarations,
        "fn wrap(input: Payload) -> Envelope<Parcel, Int> { input.adapt_checked() }",
        true,
    );
    expect(
        &declarations,
        "fn wrong(input: Payload) -> Envelope<Parcel, Bool> { input.adapt_checked() }",
        false,
    );
}

#[test]
fn unrelated_protocols_with_equal_results_remain_ambiguous() {
    let valid = format!("{ADAPTER}{INPUTS}{CONCRETE}");
    expect(
        &valid,
        r#"
        type Duplicate<U> is protocol { fn adapt(self) -> U; };
        implement<T, U: Producer<T>> Duplicate<U> for T {
            fn adapt(self) -> U { U.make(self) }
        }
        fn ambiguous(input: Packet) -> Parcel { input.adapt() }
    "#,
        false,
    );
}
