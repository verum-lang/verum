//! Context diagnostics must be tied to the mounted declaration.
use verum_common::{List, Text};
use verum_compiler::phases::context_validation::ContextValidationPhase;
use verum_fast_parser::Parser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry};

fn warnings(declarations: &str, source: &str) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    let provider = Parser::new(declarations).parse_module().unwrap();
    let file = provider.file_id;
    registry.register(ModuleInfo::new(
        registry.allocate_id(),
        ModulePath::from_str("app.services"),
        provider,
        file,
        declarations.into(),
    ));
    let module = Parser::new(source).parse_module().unwrap();
    ContextValidationPhase::new()
        .with_mounts(&module, "app.main", &registry, |_, _| false)
        .validate_module_public(&module)
        .expect("context validation")
        .iter()
        .map(|diagnostic| diagnostic.message().to_string().into())
        .collect()
}

const CLOCK: &str = "public context Clock { fn now() -> Int; }";
const TAIL: &str = "fn stamp() -> Int using [Clock] { Clock.now() }";

#[test]
fn mounted_declaration_and_tail_calls_have_the_same_semantics_as_local_ones() {
    for mount in [
        "mount app.services.Clock;",
        "mount super.services.{Clock};",
        "mount app.services.*;",
    ] {
        for declaration in [CLOCK, "public context protocol Clock { fn now() -> Int; }"] {
            let found = warnings(declaration, &format!("{mount} {TAIL}"));
            assert!(found.is_empty(), "{mount} {declaration}: {found:?}");
        }
    }
    let renamed = warnings(
        CLOCK,
        "mount app.services.Clock as Timer;
        fn stamp() -> Int using [Timer] { Timer.now() }",
    );
    assert!(renamed.is_empty(), "{renamed:?}");
    let record = warnings(
        CLOCK,
        "mount app.services.Clock;
        type Stamp is { time: Int };
        fn stamp() -> Stamp using [Clock] { Stamp { time: Clock.now() } }",
    );
    assert!(record.is_empty(), "{record:?}");
}

#[test]
fn wrong_owner_private_context_and_ordinary_protocol_do_not_prove_a_mount() {
    for (provider, mount) in [
        (CLOCK, ""),
        (CLOCK, "mount app.other.Clock;"),
        (CLOCK, "mount app.services.Clock as Timer;"),
        (
            "context Clock { fn now() -> Int; }",
            "mount app.services.Clock;",
        ),
        (
            "public type Clock is protocol { fn now() -> Int; };",
            "mount app.services.Clock;",
        ),
    ] {
        let found = warnings(provider, &format!("{mount} {TAIL}"));
        assert!(
            found.iter().any(|w| w.contains("no matching context")),
            "{provider} {mount}: {found:?}"
        );
    }
}

#[test]
fn a_real_unused_requirement_still_warns() {
    let found = warnings(
        CLOCK,
        "mount app.services.Clock;
        fn stamp() -> Int using [Clock] { 42 }",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("never used"), "{found:?}");
}

#[test]
fn alias_of_a_forwarding_call_counts_as_use_only_for_the_declared_context() {
    let service = format!("{CLOCK} public fn read() -> Int using [Clock] {{ Clock.now() }}");
    let source = "mount app.services.{Clock as Timer, read as tick};
        fn stamp() -> Int using [Timer] { tick() }";
    let found = warnings(&service, source);
    assert!(found.is_empty(), "{found:?}");
    let shadow = source.replace("tick()", "42");
    assert!(warnings(&service, &shadow).iter().any(|w| w.contains("never used")));
}

#[test]
fn scoped_aliases_count_for_their_own_context_only() {
    for binding in ["Clock as timer", "timer: Clock", "Clock as Timer"] {
        let alias = if binding.ends_with("Timer") {
            "Timer"
        } else {
            "timer"
        };
        let source = format!(
            "mount app.services.Clock; fn stamp()->Int using [{binding}] {{ {alias}.now() }}"
        );
        let active = warnings(CLOCK, &source);
        assert!(active.is_empty(), "{source}: {active:?}");
        let unused = warnings(CLOCK, &source.replace(&format!("{alias}.now()"), "42"));
        assert!(
            unused.iter().any(
                |message| message.contains("Context 'Clock'") && message.contains("never used")
            ),
            "{source}: {unused:?}"
        );
    }
}
