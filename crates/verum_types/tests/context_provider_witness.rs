//! Providing a context must establish every operation before dependent calls can use it.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;

fn check(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("valid grammar");
    check_module(TypeChecker::new(), &module)
}

fn check_module(mut checker: TypeChecker, module: &verum_ast::Module) -> List<Text> {
    checker.register_primitives();
    let mut errors: List<Text> = checker
        .prepare_module_declarations(module)
        .into_iter()
        .map(|e| format!("{e:?}").into())
        .collect();
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors
}

const NOMINAL: &str = "
    context type Store is protocol { fn read(&self) -> Int; };
    type FileStore is { value: Int };
    implement Store for FileStore { fn read(&self) -> Int { self.value } }
    type Memory is { slot: Int };
    implement Store for Memory { fn read(&self) -> Int { self.slot } }
    type Other is { item: Int };
    implement Other { fn read(&self) -> Int { self.item } }
    fn need() -> Int using [Store] { Store.read() }
";

#[test]
fn a_context_protocol_requires_its_nominal_implementation_or_a_bound() {
    let valid = format!(
        "{NOMINAL}
        fn use_stores(a: FileStore, b: Memory) {{
            provide Store = a;
            provide Store = b in {{ need(); }}
            need();
        }}
        fn use_generic<P: Store>(p: P) {{ provide Store = p in {{ need(); }} }}"
    );
    let errors = check(&valid);
    assert!(errors.is_empty(), "{errors:?}");
    for arg in ["other", "73"] {
        let errors = check(&format!(
            "{NOMINAL} fn bad(other: Other) {{ provide Store = {arg}; need(); }}"
        ));
        assert!(
            errors
                .iter()
                .any(|e| e.contains("E405") && e.contains("Store")),
            "{arg}: {errors:?}"
        );
        assert!(
            errors.iter().any(|e| e.contains("MissingContext")),
            "{arg}: {errors:?}"
        );
    }
}

const STRUCTURAL: &str = "
    context Storage { fn read(key: Int) -> Int; fn live() -> Bool; }
    type FileStore<V> is { slot: V };
    implement<V> FileStore<V> {
        fn read(&self, key: Int) -> V { self.slot }
        fn live(&self) -> Bool { true }
    }
    type Memory is { value: Int };
    implement Memory {
        fn read(&self, key: Int) -> Int { self.value + key }
        fn live(&self) -> Bool { true }
    }
    fn need() -> Int using [Storage] { if Storage.live() { Storage.read(2) } else { 0 } }
";

#[test]
fn structural_witnesses_substitute_the_actual_provider_and_restore_the_outer_scope() {
    let errors = check(&format!(
        "{STRUCTURAL}
        fn use_stores(a: FileStore<Int>, b: Memory) {{
            provide Storage = a;
            provide Storage = b in {{ need(); }}
            need();
        }}"
    ));
    assert!(errors.is_empty(), "{errors:?}");
    for (ty, expression) in [("Int", "p"), ("FileStore<Bool>", "p")] {
        let errors = check(&format!(
            "{STRUCTURAL} fn bad(p: {ty}) {{ provide Storage = {expression} in {{ need(); }} }}"
        ));
        assert!(
            !errors.is_empty(),
            "{ty} incorrectly established a provider"
        );
    }
}

#[test]
fn each_structural_provision_retains_its_own_checked_method_declarations() {
    use verum_ast::visitor::{Visitor, walk_stmt};
    use verum_ast::{Stmt, StmtKind};
    #[derive(Default)]
    struct Provisions(List<(verum_ast::Span, Option<verum_ast::stmt::ContextProviderSelection>)>);
    impl Visitor for Provisions {
        fn visit_stmt(&mut self, stmt: &Stmt) {
            if let StmtKind::Provide { value, .. } | StmtKind::ProvideScope { value, .. } = &stmt.kind {
                self.0.push((stmt.span, value.selected.as_deref().cloned()));
            }
            walk_stmt(self, stmt);
        }
    }

    let source = format!("{STRUCTURAL}
        fn install(a: FileStore<Int>, b: Memory) {{
            provide Storage = a;
            provide Storage = b in {{ need(); }}
        }}");
    let mut module = Parser::new(&source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("demo.contexts");
    checker.register_primitives();
    assert!(checker.prepare_module_declarations(&module).is_empty());
    for item in &module.items { checker.check_item(item).unwrap(); }
    checker.commit_resolved_call_targets(&mut module);
    let mut sites = Provisions::default();
    for item in &module.items {
        sites.visit_item(item);
    }
    assert_eq!(sites.0.len(), 2);
    for ((site, stamped), marker) in sites.0.iter().zip(["self.slot", "self.value + key"]) {
        let provider = checker.type_registry.structural_context_provider(*site).unwrap();
        let stamped = stamped.as_ref().expect("checked provide carries its declaration");
        assert_eq!(stamped.context, provider.context);
        assert_eq!(stamped.methods, provider.methods);
        assert_eq!(provider.context.as_str(), "demo.contexts.Storage");
        assert_eq!(provider.methods.len(), 2);
        assert_eq!(provider.methods[0].member.as_str(), "read");
        assert_eq!(provider.methods[1].member.as_str(), "live");
        for method in &provider.methods {
            assert_eq!(method.owner.as_str(), "demo.contexts");
        }
        let read = provider.methods[0].span;
        assert!(source[read.start as usize..read.end as usize].contains(marker));
    }
    let restored: verum_ast::Module = serde_json::from_slice(&serde_json::to_vec(&module).unwrap()).unwrap();
    let mut raw = Provisions::default();
    for item in &restored.items { raw.visit_item(item); }
    assert_eq!(raw.0.len(), 2);
    assert!(raw.0.iter().all(|(_, selection)| selection.is_none()));
}

#[test]
fn structural_witnesses_check_all_methods_and_their_declaration_contracts() {
    let required = "
        context Storage { fn read(key: Int) -> Int; fn live() -> Bool; }
        context Extra {}
        type Candidate is { slot: Int };";
    for method in [
        "",
        "fn read(&self) -> Int { self.slot }",
        "fn read(&self, key: Int) -> Bool { true }",
        "fn read(&self, key: Bool) -> Int { self.slot }",
        "fn read(&mut self, key: Int) -> Int { self.slot }",
        "fn read(&self, key: Int) -> Int using [Extra] { self.slot }",
        "fn read(key: Int) -> Int { key }",
    ] {
        let code = format!(
            "{required}
            implement Candidate {{ {method} fn live(&self) -> Bool {{ true }} }}
            fn bad(c: Candidate) {{ provide Storage = c; }}"
        );
        let errors = check(&code);
        assert!(!errors.is_empty(), "provider was admitted: {method}");
    }
}

#[test]
fn a_reference_provider_grants_only_its_receiver_permissions() {
    let store = "type FileStore is { n: Int };
        implement FileStore {
            fn read(&self) -> Int { self.n }
            fn assign(&mut self, n: Int) { self.n = n; }
        }";
    for (context, provider, ok) in [
        ("context Store { fn read() -> Int; }", "&FileStore", true),
        (
            "context Store { fn assign(&mut self, n: Int); }",
            "&mut FileStore",
            true,
        ),
        (
            "context Store { fn assign(&mut self, n: Int); }",
            "&FileStore",
            false,
        ),
    ] {
        let errors = check(&format!(
            "{store} {context} fn install(p: {provider}) {{ provide Store = p; }}"
        ));
        if ok {
            assert!(errors.is_empty(), "{provider}: {errors:?}");
        } else {
            assert!(
                errors
                    .iter()
                    .any(|error| error.contains("E405") && error.contains("assign")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn structural_method_variables_are_universal_under_the_declared_context_bounds() {
    let context = "type Valid is protocol { fn ok(&self) -> Bool; };
        context Poly { fn echo<T: Valid>(arg: T) -> T; }
        type Bridge is { n: Int };";
    let sources = [
        ("fn echo<U>(&self, x: U) -> U { x }", true),
        ("fn echo<U: Valid>(&self, x: U) -> U { x }", true),
        ("fn echo(&self, x: Int) -> Int { x }", false),
    ];
    for (method, ok) in sources {
        let source = format!(
            "{context} implement Bridge {{ {method} }} fn use_bridge(p: Bridge) {{ provide Poly = p; }}"
        );
        let errors = check(&source);
        assert_eq!(errors.is_empty(), ok, "{method}: {errors:?}");
    }
}

#[test]
fn provider_methods_must_be_visible_in_the_installing_module() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};

    for (visibility, accepted) in [("public", true), ("", false)] {
        let library = format!(
            "public type Store is {{ n: Int }};
             implement Store {{ {visibility} fn read(&self) -> Int {{ self.n }} }}"
        );
        let client = "mount demo.backends.{Store as Backend};
            context Storage { fn read() -> Int; }
            fn install(p: Backend) { provide Storage = p; }";
        let mut registry = ModuleRegistry::new();
        for (name, source) in [("demo.backends", library.as_str()), ("demo.client", client)] {
            let id = registry.allocate_id();
            let file = FileId::new(id.as_u32());
            let module = FastParser::new()
                .parse_module_str(source, file)
                .expect("valid module");
            let path = ModulePath::from_str(name);
            let exports = extract_exports_from_module(&module, id, &path).expect("exports");
            let mut info = ModuleInfo::new(id, path, module, file, source.into());
            info.exports = exports;
            registry.register(info);
        }
        let module = registry
            .get_by_path("demo.client")
            .expect("client")
            .ast
            .clone();
        let mut checker = TypeChecker::new();
        checker.set_current_cog("demo");
        checker.set_current_module_path("demo.client");
        checker.set_module_registry_direct(registry);
        let errors = check_module(checker, &module);
        if accepted {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors
                    .iter()
                    .any(|e| e.contains("MethodNotFound") && e.contains("read")),
                "{errors:?}"
            );
        }
    }
}
