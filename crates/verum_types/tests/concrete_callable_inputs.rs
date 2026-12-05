//! Automatic marker obligations belong to a concrete function value, including
//! every slot in a moved environment.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

const PROVIDER: &str = r#"
    @auto public type Movable is protocol {};
    public type Permit is protocol {};
    public fn take<F: fn() -> Int + Movable>(callback: F) -> Int { callback() }
    public fn permit<F: fn() -> Int + Permit>(callback: F) -> Int { callback() }
"#;

fn diagnostics(source: &str) -> List<Text> {
    diagnostics_with(PROVIDER, &format!("mount provider.{{Movable, take, permit}}; {source}"))
}

fn diagnostics_with(provider: &str, application: &str) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (owner, source) in [
        ("provider", provider),
        ("application", application),
    ] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let module = FastParser::new().parse_module_str(source, file).unwrap();
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&module, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, module, file, source.into());
        info.exports = exports;
        registry.register(info);
    }
    let application = registry.get_by_path("application").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("application");
    checker.set_module_registry_direct(registry);
    let mut errors = checker.prepare_module_declarations(&application.ast);
    for item in &application.ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| format!("{:?}: {error}", error.to_diagnostic().code()).into())
        .collect()
}

#[test]
fn selected_functions_and_owned_environments_prove_the_declared_marker() {
    let source = r#"
        type Item is { value: Int };
        implement Movable for Item {}
        fn ordinary() -> Int { 41 }
        fn forwarded<F: fn() -> Int + Movable>(f: F) -> Int { take(f) }
        fn check(item: Item) -> Int {
            take(ordinary) + take(|| { 8 }) + forwarded(move || { item.value })
        }
    "#;
    let errors = diagnostics(source);
    assert!(errors.is_empty(), "{errors:#?}");
}

#[test]
fn borrowed_mutable_and_unproven_captures_do_not_prove_a_marker() {
    for source in [
        "type Local is { id:Int }; fn check(row:Local)->Int { take(move || {row.id}) }",
        "fn check(ptr:&Int)->Int { take(move || {*ptr}) }",
        "fn check()->Int { let n=7; take(|| {n}) }",
        "fn check()->Int { let mut n=7; take(move || {n+=1; n}) }",
        "fn check(f:fn()->Int)->Int { take(f) }",
        "fn ordinary()->Int {7} fn check()->Int { take<fn()->Int>(ordinary) }",
        "fn ordinary()->Int {7} fn check()->Int { permit(ordinary) }",
    ] {
        let errors = diagnostics(source);
        assert!(
            errors.iter().any(|error| error.contains("E405")),
            "{source}: {errors:#?}"
        );
    }
}

#[test]
fn function_properties_and_erased_inputs_keep_their_own_constraints() {
    for source in [
        "async fn wait_now()->Int{1} fn indirect()->Int{wait_now()} fn check()->Int{take(indirect)}",
        "fn both<F:fn()->Int+Movable>(a:F,b:F)->Int{a()+b()} fn check(a:fn()->Int,b:fn()->Int)->Int{both(a,b)}",
        "type Slot<F> is {value:F}; fn store<F:fn()->Int+Movable>(x:F)->Slot<F>{Slot{value:x}} fn check(f:fn()->Int)->Slot<fn()->Int>{store(f)}",
    ] {
        let errors = diagnostics(source);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("E400") || error.contains("E405")),
            "{source}: {errors:#?}"
        );
    }
}


#[test]
fn an_imported_protocol_factory_retains_its_callback_result_for_method_lookup() {
    let provider = r#"
        public type Input is protocol { type Item; };
        public type Job is protocol { type Output; fn step(&mut self) -> Self.Output; };
        public type Stage<S,F,T> is { items: S, make: F };
        public type Factory is protocol extends Input {
            fn stage<T: Job<Output = ()>, F: fn(Self.Item) -> T>(self, make: F) -> Stage<Self,F,T> {
                Stage { items: self, make }
            }
        };
        implement<S: Input> Factory for S {}
        implement<S: Input, T: Job<Output = ()>, F: fn(S.Item) -> T> Job for Stage<S,F,T> {
            type Output = Int;
            fn step(&mut self) -> Int { 73 }
        }
    "#;
    let client = r#"
        mount provider.{Input, Job, Factory, Stage};
        type Feed is { position: Int };
        implement Input for Feed { type Item = Int; }
        type Work is { n: Int };
        implement Job for Work { type Output = (); fn step(&mut self) { self.n += 1; } }
        fn construct(n: Int) -> Work { Work { n } }
    "#;
    for (call, valid) in [
        ("let mut task = Feed { position: 0 }.stage(construct); task.step()", true),
        ("let mut task = Feed { position: 0 }.stage(|n: Int| -> Work { Work { n } }); task.step()", true),
        ("let mut task = Feed { position: 0 }.stage<Work, fn(Int) -> Work>(construct); task.step()", true),
        ("let mut task = Feed { position: 0 }.stage(|n: Int| -> Bool { n == 0 }); task.step()", false),
    ] {
        let source = format!("{client} fn read() -> Int {{ {call} }}");
        let errors = diagnostics_with(provider, &source);
        assert_eq!(errors.is_empty(), valid, "{call}: {errors:?}");
    }
}
