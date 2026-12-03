//! T2851: conditional methods use the caller's declared lexical premises.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_module_path("conditional");
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module)
        .iter()
        .map(|error| format!("{error:?}").into())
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
            .map(|error| format!("{error:?}").into()),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|error| error.is_error())
            .map(|error| format!("{error:?}").into()),
    );
    errors
}

fn accepts(source: &str) {
    let errors = errors(source);
    assert!(errors.is_empty(), "{source}\n{errors:#?}");
}

fn rejects_method(source: &str) {
    let errors = errors(source);
    assert!(
        !errors.is_empty(),
        "unproved conditional method admitted: {source}"
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("MethodNotFound") || error.contains("E405")),
        "expected an unavailable method or unsatisfied call obligation: {errors:#?}"
    );
}

#[test]
fn concrete_method_checks_its_own_associated_family_in_the_where_clause() {
    let declarations = r#"
        module conditional;
        type Allowed is protocol {};
        type Enabled is { value:Int };
        type Disabled is { value:Int };
        implement Allowed for Enabled {}
        type Source is protocol {
            type Item;
            fn guarded(&self)->Int where Self.Item:Allowed { 73 }
        };
        type Sibling is protocol { type Item; };
        type Both is { value:Int };
    "#;
    for (selected, sibling, allowed) in [
        ("Enabled", "Disabled", true),
        ("Disabled", "Enabled", false),
    ] {
        let client = format!("{declarations}
            implement Source for Both {{ type Item={selected}; }}
            implement Sibling for Both {{ type Item={sibling}; }}
            fn read()->Int {{ Both{{value:9}}.guarded() }}");
        if allowed {
            accepts(&client);
        } else {
            rejects_method(&client);
        }
    }
}

const DECLARATIONS: &str = r#"
    module conditional;
    type Allowed is protocol {};
    type Other is protocol {};
    type Readout is protocol { fn measure(&self) -> Int; };
    type Packet<T> is { value: T };
    implement<T: Allowed> Allowed for Packet<T> {}
    implement<T: Allowed> Readout for Packet<T> {
        fn measure(&self) -> Int { 17 }
    }
"#;

#[test]
fn nested_conditional_method_uses_its_function_premise() {
    accepts(&format!(
        "{DECLARATIONS}
        fn probe<T: Allowed>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
    accepts(&format!(
        "{DECLARATIONS}
        fn probe<T>(value: &Packet<Packet<T>>) -> Int where type T: Allowed {{ value.measure() }}"
    ));
}

#[test]
fn nested_conditional_method_uses_its_implementation_premise() {
    accepts(&format!(
        "{DECLARATIONS}
        type Holder<T> is {{ packet: Packet<Packet<T>> }};
        implement<T: Allowed> Holder<T> {{
            fn probe(&self) -> Int {{ self.packet.measure() }}
        }}"
    ));
}

#[test]
fn an_inherited_default_retains_the_implementation_conditions() {
    let declarations = r#"
        module conditional;
        type Allowed is protocol {};
        type Readout is protocol { fn measure(&self) -> Int { 17 } };
        type Packet<T> is { value: T };
        implement<T: Allowed> Allowed for Packet<T> {}
        implement<T: Allowed> Readout for Packet<T> {}
    "#;
    accepts(&format!(
        "{declarations}
        fn probe<T: Allowed>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
    rejects_method(&format!(
        "{declarations}
        fn probe<T>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
}

#[test]
fn missing_and_unrelated_premises_cannot_supply_a_method() {
    for parameters in ["T", "T: Other", "T, U: Allowed"] {
        rejects_method(&format!(
            "{DECLARATIONS}
            fn probe<{parameters}>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
        ));
    }
}

#[test]
fn a_prior_generic_body_cannot_supply_the_next_bodys_premise() {
    let bounded = "fn bounded<T: Allowed>(value: &Packet<T>) -> Int { value.measure() }";
    let unbounded = "fn unbounded<T>(value: &Packet<T>) -> Int { value.measure() }";
    for (first, second) in [(bounded, unbounded), (unbounded, bounded)] {
        rejects_method(&format!("{DECLARATIONS} {first} {second}"));
    }
}

#[test]
fn all_nested_conditions_must_be_proved() {
    let declarations = DECLARATIONS.replace(
        "implement<T: Allowed> Readout",
        "implement<T: Allowed + Other> Readout",
    );
    let declarations = format!("{declarations} implement<T: Other> Other for Packet<T> {{}}");
    accepts(&format!(
        "{declarations}
        fn probe<T: Allowed + Other>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
    rejects_method(&format!(
        "{declarations}
        fn probe<T: Allowed>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
}

#[test]
fn associated_equalities_are_checked_in_the_same_environment() {
    let declarations = r#"
        module conditional;
        type Source is protocol { type Item; };
        type Readout is protocol { fn measure(&self) -> Int; };
        type Packet<T> is { value: T };
        implement<T: Source<Item = Int>> Readout for Packet<T> {
            fn measure(&self) -> Int { 17 }
        }
    "#;
    accepts(&format!(
        "{declarations}
        fn probe<T: Source<Item = Int>>(value: &Packet<T>) -> Int {{ value.measure() }}"
    ));
    rejects_method(&format!(
        "{declarations}
        fn probe<T: Source<Item = Bool>>(value: &Packet<T>) -> Int {{ value.measure() }}"
    ));
}

#[test]
fn selected_method_keeps_its_declared_result() {
    let errors = errors(&format!(
        "{DECLARATIONS}
        fn probe<T: Allowed>(value: &Packet<Packet<T>>) -> Bool {{ value.measure() }}"
    ));
    assert!(
        errors.iter().any(|error| error.contains("Mismatch")),
        "{errors:#?}"
    );
    assert!(
        !errors.iter().any(|error| error.contains("MethodNotFound")),
        "{errors:#?}"
    );
}

fn overloaded_declarations() -> Text {
    format!(
        "{DECLARATIONS}
        type OtherReadout is protocol {{ fn measure(&self) -> Bool; }};
        implement<T: Other> Other for Packet<T> {{}}
        implement<T: Other> OtherReadout for Packet<T> {{
            fn measure(&self) -> Bool {{ false }}
        }}"
    )
    .into()
}

#[test]
fn protocol_candidate_search_uses_the_actual_nested_premise() {
    // Same-name protocol methods cannot use the single inherent-method slot.
    // Selection must prove the candidate's conditions in the caller's frame.
    let declarations = overloaded_declarations();
    accepts(&format!(
        "{declarations}
        fn probe<T: Allowed>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
    accepts(&format!(
        "{declarations}
        fn probe<T: Other>(value: &Packet<Packet<T>>) -> Bool {{ value.measure() }}"
    ));
    rejects_method(&format!(
        "{declarations}
        fn probe<T>(value: &Packet<Packet<T>>) -> Int {{ value.measure() }}"
    ));
}

#[test]
fn a_declared_clone_does_not_grant_structural_raw_pointer_copy() {
    let declarations = overloaded_declarations()
        .replace("measure", "clone")
        .replace("value: T", "value: &unsafe T");
    accepts(&format!(
        "{declarations}
        fn probe<T: Allowed>(value: &Packet<Packet<T>>) -> Int {{ value.clone() }}"
    ));
    let errors = errors(&format!(
        "{declarations}
        fn probe<T>(value: &Packet<Packet<T>>) -> Int {{ value.clone() }}"
    ));
    assert!(
        errors
            .iter()
            .any(|error| error.contains("No implicit clone")
                && error.contains("requires a declared clone")),
        "{errors:#?}"
    );
}

#[test]
fn callback_projects_the_member_declared_by_its_inherited_method() {
    let declarations = r#"
        type Reader is protocol {
            type Item;
            fn item(&self) -> Self.Item;
            fn inspect<F: fn(Self.Item) -> Int>(&self, callback: F) -> Int { callback(self.item()) }
        };
        type AlsoReader is protocol extends Reader {};
        type Other is protocol { type Item; };
        type Entry is ();
        implement Reader for Entry {
            type Item = (Int, Bool);
            fn item(&self) -> (Int, Bool) { (17, true) }
        }
        implement AlsoReader for Entry {}
        implement Other for Entry { type Item = Bool; }
    "#;
    let caller = r#"fn projected(value: &Entry) -> Int {
        value.inspect(|(number, enabled)| if enabled { number } else { 0 })
    }"#;
    accepts(&format!("{declarations} {caller}"));
    let rejected = errors(&format!("{declarations} {}", caller.replace("if enabled", "if number")));
    assert!(rejected.iter().any(|error| error.contains("Mismatch")), "{rejected:#?}");
}

#[test]
fn callback_keeps_distinct_member_owners_when_two_binders_receive_the_same_type() {
    let declarations = r#"
        type Other is protocol { type Item; };
        type Reader<T: Other> is protocol {
            type Item;
            fn inspect<F: fn(Self.Item, T.Item) -> Int>(&self, callback: F) -> Int { 0 }
        };
        type Entry is ();
        implement Other for Entry { type Item = Bool; }
        implement Reader<Entry> for Entry { type Item = (Int, Int); }
    "#;
    let caller = r#"fn projected(value: &Entry) -> Int {
        value.inspect(|(first, second), enabled| if enabled { first } else { second })
    }"#;
    accepts(&format!("{declarations} {caller}"));
    let rejected = errors(&format!("{declarations} {}", caller.replace("if enabled", "if first")));
    assert!(rejected.iter().any(|error| error.contains("Mismatch")), "{rejected:#?}");
}
