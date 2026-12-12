//! A borrowed generic receiver can prove a protocol without a nominal method catalogue.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

const STRUCTS: &str = r#"
    type Interpret is protocol { fn answer(&self) -> Int; };
    type Carrier is { n: Int };
    type Other is { n: Int };
    implement Interpret for Carrier { fn answer(&self) -> Int { self.n } }
    fn read_key<K: Interpret>(item: K) -> Int { item.answer() }
"#;
const SHARED: &str = r#"
    implement<T: Interpret> Interpret for &T {
        fn answer(&self) -> Int { (**self).answer() }
    }
"#;
const MUTABLE: &str = r#"
    implement<T: Interpret> Interpret for &mut T {
        fn answer(&self) -> Int { (**self).answer() }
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

fn accepts(implementations: &str, client: &str) {
    let errors = errors(&format!("{STRUCTS}{implementations}"), client);
    assert!(errors.is_empty(), "{client}\n{errors:#?}");
}
fn rejects(implementations: &str, client: &str) {
    let errors = errors(&format!("{STRUCTS}{implementations}"), client);
    assert!(!errors.is_empty(), "accepted {client}");
    assert!(
        errors
            .iter()
            .any(|e| e.contains("Interpret") || e.contains("answer")),
        "unrelated rejection for {client}: {errors:#?}"
    );
}

#[test]
fn borrowed_requirements_hold_for_concrete_and_universal_arguments() {
    accepts("", "fn direct(value: Carrier) -> Int { read_key(value) }");
    let both = format!("{SHARED}{MUTABLE}");
    for (heading, qualifier) in [(SHARED, "&"), (MUTABLE, "&mut ")] {
        let direct = format!(
            "fn probe(value: {qualifier}Carrier) -> Int {{ read_key<{qualifier}Carrier>(value) }}"
        );
        let generic = format!(
            "fn probe<T: Interpret>(value: {qualifier}T) -> Int {{ read_key<{qualifier}T>(value) }}"
        );
        accepts(heading, &direct);
        accepts(heading, &generic);
        accepts(&both, &direct);
        rejects("", &direct);
    }
}

#[test]
fn borrowed_applications_retain_the_referent_obligation() {
    for (heading, qualifier) in [(SHARED, "&"), (MUTABLE, "&mut ")] {
        rejects(
            heading,
            &format!(
                "fn probe(value: {qualifier}Other) -> Int {{ read_key<{qualifier}Other>(value) }}"
            ),
        );
        rejects(
            heading,
            &format!("fn probe<T>(value: {qualifier}T) -> Int {{ read_key<{qualifier}T>(value) }}"),
        );
        rejects(heading, "fn probe(value: Other) -> Int { value.answer() }");
    }
}

#[test]
fn a_borrowed_application_does_not_change_mutability_or_tier() {
    for (heading, qualifier) in [
        (SHARED, "&mut "),
        (MUTABLE, "&"),
        (SHARED, "&checked "),
        (SHARED, "&unsafe "),
    ] {
        rejects(
            heading,
            &format!(
                "fn probe(value: {qualifier}Carrier) -> Int {{ read_key<{qualifier}Carrier>(value) }}"
            ),
        );
    }
}

#[test]
fn borrowed_heads_cannot_publish_overlapping_evidence() {
    rejects(SHARED, SHARED);
    rejects(
        SHARED,
        "implement Interpret for &Carrier { fn answer(&self) -> Int { 4 } }",
    );
}

#[test]
fn a_missing_borrowed_implementation_member_is_rejected() {
    rejects("", "implement<T: Interpret> Interpret for &T {}");
}
