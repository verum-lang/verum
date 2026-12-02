//! A static call transfers exactly the operands selected by its declaration.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

const PROVIDER: &str = r#"
    public type affine Ticket is { public n: Int };
    public type Access is ();
    implement Access {
        public fn take(value: Ticket) -> Int { value.n }
        public fn take_array<T>(values: [T; _]) -> Int { values.len() }
        public fn read(value: &Ticket) -> Int { value.n }
        public fn update(value: &mut Ticket) { value.n += 1; }
        public fn number(value: Int) -> Int { value }
    }
    public type Sink is protocol { fn store(value: Ticket) -> Int; };
"#;

fn errors(body: &str) -> List<Text> {
    let client = format!("mount provider.{{Access, Ticket, Sink}};\n{body}");
    let mut registry = ModuleRegistry::new();
    for (name, source) in [("provider", PROVIDER), ("client", client.as_str())] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = FastParser::new().parse_module_str(source, file).unwrap();
        let path = ModulePath::from_str(name);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, source.into());
        info.exports = exports;
        registry.register(info);
    }
    let client = registry.get_by_path("client").unwrap().ast.clone();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("client");
    checker.set_module_registry_direct(registry);
    checker.register_stdlib_types_for_module(&client);
    let mut failures = checker.prepare_module_declarations(&client);
    checker.with_module_declarations(&client, |checker| {
        for item in &client.items {
            if let Err(error) = checker.check_item(item) {
                failures.push(error);
            }
        }
    });
    failures.extend(checker.take_deferred_errors());
    failures
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| error.to_string().into())
        .collect()
}

#[test]
fn selected_static_calls_retire_the_value_and_owned_array() {
    for source in [
        "fn f(t:Ticket)->Int { let n=Access.take(t); t.n+n }",
        "fn f(xs:[Ticket;1])->Int { let n=Access.take_array(xs); xs[0].n+n }",
        "fn f(t:Ticket)->Int { let n=Access.take(t).max(0); t.n+n }",
        "fn f<S:Sink>(t:Ticket)->Int { let n=S.store(t); t.n+n }",
    ] {
        let failures = errors(source);
        assert!(
            failures.iter().any(|e| e.contains("used after move")),
            "{source}: {failures:?}"
        );
    }
}

#[test]
fn static_borrows_copies_and_first_transfers_are_available() {
    for source in [
        "fn f(t:Ticket)->Int { Access.take(t) }",
        "fn f(t:Ticket)->Int { let n=Access.read(&t); Access.take(t)+n }",
        "fn f(mut t:Ticket)->Int { Access.update(&mut t); t.n }",
        "fn f(xs:[Int;2])->Int { let n=Access.take_array(xs); xs[1]+n }",
        "fn f(n:Int)->Int { Access.number(n)+Access.number(n) }",
        "fn f<S:Sink>(t:Ticket)->Int { S.store(t) }",
    ] {
        let failures = errors(source);
        assert!(failures.is_empty(), "{source}: {failures:?}");
    }
}
