//! Generic payloads stay tied to their declaration when forwarded to a method.
use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

const PROTOCOLS: &str = include_str!("../../../core/base/protocols.vr");
const MEMORY: &str = include_str!("../../../core/base/memory.vr");

fn errors(source: &str) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (owner, text) in [
        ("core.base.protocols", PROTOCOLS),
        ("core.base.memory", MEMORY),
        ("consumer", source),
    ] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let mut ast = FastParser::new()
            .parse_module_str(text, file)
            .expect("source grammar");
        // Select the production AST declarations with their real file, owner,
        // visibility, signatures and bodies. No other stdlib modules are loaded.
        if owner != "consumer" {
            ast.items.retain(|item| match &item.kind {
                ItemKind::Type(decl) => decl.name.as_str() == "Drop",
                ItemKind::Function(decl) => matches!(decl.name.as_str(), "drop" | "replace"),
                _ => false,
            });
        }
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        let mut module = ModuleInfo::new(id, path, ast, file, text.into());
        module.exports = exports;
        registry.register(module);
    }
    let consumer = registry.get_by_path("consumer").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("consumer");
    checker.set_module_registry_direct(registry);
    let mut body = List::new();
    let mut errors = checker.with_prepared_module(&consumer.ast, |checker| {
        body = checker.check_prepared_module_bodies(&consumer.ast);
    });
    errors.extend(body);
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| format!("{}: {}", error.to_diagnostic().code().unwrap_or(""), error).into())
        .collect()
}

const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
mount core.base.memory.{drop, replace};

type Count is { value: Int };
type affine Ticket is { count: &mut Count };
implement Drop for Ticket { fn drop(&mut self) { self.count.value = self.count.value + 1; } }
type Choice<T> is Held(T) | Empty;
implement<T: Drop> Drop for Choice<T> {
    fn drop(&mut self) {
        match &mut self { Choice.Held(value) => value.drop(), Choice.Empty => {} }
    }
}
type Sink<T> is { slot: &mut Choice<T> };
implement<T> Sink<T> {
    fn store(&mut self, value: T) {
        let owned: T = value;
        drop(replace(self.slot, Choice.Held(owned)));
    }
}
type Lease<T> is { value: Choice<T> };
"#;

#[test]
fn implementation_parameter_remains_determined_after_match_and_forwarding() {
    for annotation in ["", ": T"] {
        for qualifier in ["", "Choice."] {
            let source = format!(
                r#"{DECLARATIONS}
implement<T> Lease<T> {{
    fn release(mut self, sink: &mut Sink<T>) {{
        let value{annotation} = match self.value {{
            {qualifier}Held(value) => value, {qualifier}Empty => return
        }};
        self.value = Choice.Empty;
        sink.store(value);
    }}
}}
// Pass the original two exclusive loans across an ordinary call boundary.
// Also exercise the same transfer with direct borrows in the local literals.
fn submit(count: &mut Count, slot: &mut Choice<Ticket>) {{
    let mut sink: Sink<Ticket> = Sink {{ slot: slot }};
    let lease: Lease<Ticket> = Lease {{ value: Choice.Held(Ticket {{ count: count }}) }};
    lease.release(&mut sink);
}}

fn probe() {{
    let mut count = Count {{ value: 0 }};
    let mut slot: Choice<Ticket> = Choice.Empty;
    submit(&mut count, &mut slot);
}}
fn local_owners() {{
    let mut count = Count {{ value: 0 }};
    let mut slot: Choice<Ticket> = Choice.Empty;
    let mut sink: Sink<Ticket> = Sink {{ slot: &mut slot }};
    let lease: Lease<Ticket> = Lease {{ value: Choice.Held(Ticket {{ count: &mut count }}) }};
    lease.release(&mut sink);
}}
"#
            );
            let diagnostics = errors(&source);
            assert!(diagnostics.is_empty(), "{source}\n{diagnostics:?}");
        }
    }
}

#[test]
fn concrete_payload_mismatch_is_rejected() {
    let source = format!(
        r#"{DECLARATIONS}
fn wrong(value: Choice<Int>, sink: &mut Sink<Bool>) {{
    let payload = match value {{ Choice.Held(payload) => payload, Choice.Empty => return }};
    sink.store(payload);
}}
"#
    );
    let diagnostics = errors(&source);
    assert!(
        diagnostics
            .iter()
            .any(|e| e.starts_with("E400:") && e.contains("expected 'Bool', found 'Int'")),
        "{diagnostics:?}"
    );
    let matched = errors(&source.replace("Sink<Bool>", "Sink<Int>"));
    assert!(matched.is_empty(), "{matched:?}");
}

#[test]
fn an_uninstantiated_result_is_still_ambiguous() {
    let source = format!(
        r#"{DECLARATIONS}
fn empty<T>() -> Choice<T> {{ Choice.Empty }}
fn unresolved() {{ let value = empty(); }}
"#
    );
    let diagnostics = errors(&source);
    assert!(
        diagnostics
            .iter()
            .any(|e| e.starts_with("E404:") && e.contains("value")),
        "{diagnostics:?}"
    );
    let annotated = errors(&source.replace("let value =", "let value: Choice<Int> ="));
    assert!(annotated.is_empty(), "{annotated:?}");
}

#[test]
fn drop_is_required_at_registration() {
    let source = DECLARATIONS.replace("mount core.base.protocols.Drop;", "");
    let diagnostics = errors(&source);
    assert!(
        diagnostics
            .iter()
            .any(|e| e.contains("E101: type not found: Drop")),
        "{diagnostics:?}"
    );
}

#[test]
fn unbounded_payload_cannot_call_drop() {
    let source = DECLARATIONS.replace("implement<T: Drop> Drop", "implement<T> Drop");
    let diagnostics = errors(&source);
    assert!(
        diagnostics
            .iter()
            .any(|e| e.contains("method `drop` not found")),
        "{diagnostics:?}"
    );
}

#[test]
fn simultaneous_arguments_require_distinct_exclusive_loans() {
    let source = "fn write(a:&mut Int, b:&mut Int) { *a = 1; *b = 2; }
        fn probe() { let mut x = 0; let mut y = 0; write(&mut x, &mut y); }";
    let distinct = errors(source);
    assert!(distinct.is_empty(), "{distinct:?}");
    let repeated = errors(&source.replace("&mut y", "&mut x"));
    assert!(
        repeated
            .iter()
            .any(|e| e.starts_with("E310:") && e.contains("conflicting borrows")),
        "{repeated:?}"
    );
}
