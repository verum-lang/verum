//! Contexts belong to the selected method, even on an imported, borrowed receiver.
use verum_ast::FileId;
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{TypeChecker, TypeError};

const GATE: &str = "public context Gate { fn ping(); }";
const METHODS: &str = "
    public type Ticket<T> is { value: T };
    implement<T> Ticket<T> {
        public fn fetch(&self) -> Int using [Gate] { Gate.ping(); 1 }
        public fn send(&self, payload: T) using [Gate] { Gate.ping(); }
        public fn free(&self) -> Int { 0 }
    }
    public type Local is { value: Int };
    implement Local { public fn fetch(&self) -> Int { self.value } }";

fn check(source: &str, missing: Option<&str>) {
    let mut registry = ModuleRegistry::new();
    let api = format!("mount demo.access.Gate; {METHODS}");
    for (name, text) in [
        ("demo.access", GATE),
        ("demo.other", GATE),
        ("demo.api", api.as_str()),
        ("demo.client", source),
    ] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = FastParser::new().parse_module_str(text, file).unwrap();
        let path = ModulePath::from_str(name);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, text.into());
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path("demo.client").unwrap().ast.clone();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.client");
    checker.set_module_registry_direct(registry);
    checker.register_stdlib_types_for_module(&module);
    let mut errors = checker.prepare_module_declarations(&module);
    checker.with_module_declarations(&module, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&module));
    });
    errors.extend(checker.take_deferred_errors());
    let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    let Some(expected) = missing else {
        assert!(errors.is_empty(), "{source}: {errors:?}");
        return;
    };
    let [TypeError::MissingContext { context, span }] = errors.as_slice() else {
        panic!("{source}: expected one missing context, got {errors:?}");
    };
    assert_eq!(errors[0].to_diagnostic().code(), Some("E613"));
    assert_eq!(context.as_str(), expected);
    assert_eq!(span.start as usize, source.rfind("r.").unwrap());
}

#[test]
fn only_the_selected_authority_satisfies_an_imported_method() {
    for caller in [
        "fn read(r: Ticket<Int>) -> Int { r.fetch() }",
        "fn send<T>(r: &Ticket<T>, x: T) { r.send(x); }",
        "mount demo.other.Gate; fn read<T>(r: &Ticket<T>) -> Int using [Gate] { r.fetch() }",
    ] {
        check(
            &format!("mount demo.api.Ticket; {caller}"),
            Some("demo.access.Gate"),
        );
    }
    check(
        "mount demo.api.Ticket; mount demo.access.{Gate as Permit};
        fn read<T>(r: &Ticket<T>) -> Int using [Permit] { r.fetch() }",
        None,
    );
    check(
        "mount demo.api.{Ticket, Local};
        fn read(r: &Local, s: &Ticket<Int>) -> Int { s.free(); r.fetch() }",
        None,
    );
}

#[test]
fn local_provision_authorizes_only_the_enclosed_method_call() {
    let declarations = format!(
        "{GATE} {METHODS}
        type Channel is {{ value: Int }};
        implement Channel {{ fn ping(&self) {{}} }}"
    );
    for (body, missing) in [
        ("provide Gate = p; r.fetch()", None),
        (
            "provide Gate = p in { r.fetch(); } r.fetch()",
            Some("demo.client.Gate"),
        ),
    ] {
        check(
            &format!("{declarations} fn probe<T>(r: &Ticket<T>, p: Channel) -> Int {{ {body} }}"),
            missing,
        );
    }
}
