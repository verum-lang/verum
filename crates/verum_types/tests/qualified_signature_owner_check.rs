//! T5333 regression tests: absent qualified module owners in function and
//! method signatures (parameters and return types) must report E101
//! (`TypeNotFound`) with the full absent path and source span, even when the
//! parameter is unused or the body diverges, while preserving valid forward
//! references, module aliases, associated types, and private visibility checks.

use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{TypeChecker, TypeError};

fn check_source(source: &str, providers: &[(&str, &str)]) -> List<TypeError> {
    let mut registry = ModuleRegistry::new();
    for (owner, body) in providers.iter().chain(std::iter::once(&("probe", source))) {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32() + 1);
        let ast = VerumParser::new()
            .parse_module_str(body, file)
            .expect("valid Verum syntax");
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        let mut info = ModuleInfo::new(id, path, ast, file, (*body).into());
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path("probe").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_module_registry_direct(registry.clone());
    checker.set_current_module_path("probe");
    let declarations = checker.prepare_module_declarations(&module.ast);
    let mut body_errors = List::new();
    for item in &module.ast.items {
        if let Some(err) = checker.body_diagnostic(item, &declarations) {
            body_errors.push(err);
        }
    }
    let mut errors = declarations;
    errors.extend(body_errors);
    errors.extend(checker.take_deferred_errors());
    errors
}

#[test]
fn unused_parameter_and_diverging_return_reject_absent_module_owner_with_e101() {
    for (label, source, expected_path) in [
        (
            "unused param without same-leaf",
            "fn use_bad(value: absent.Payload) -> Int { 1 }",
            "absent.Payload",
        ),
        (
            "unused param with same-leaf declaration",
            r#"
            public type Payload is { value: Int };
            public type Envelope is { value: Int };
            fn use_bad(value: absent.Payload) -> Int { 1 }
            "#,
            "absent.Payload",
        ),
        (
            "diverging return without same-leaf",
            r#"fn use_bad() -> absent.Payload { panic("unreachable") }"#,
            "absent.Payload",
        ),
        (
            "diverging return with same-leaf",
            r#"
            public type Payload is { value: Int };
            fn use_bad() -> absent.Payload { panic("unreachable") }
            "#,
            "absent.Payload",
        ),
        (
            "cog-prefixed absent module in signature",
            "fn use_bad(value: cog.absent.Payload) -> Int { 1 }",
            "cog.absent.Payload",
        ),
        (
            "inherent method param with absent module",
            r#"
            type Boxed is { n: Int };
            implement Boxed {
                fn take(&self, x: absent.Payload) -> Int { self.n }
            }
            "#,
            "absent.Payload",
        ),
    ] {
        let errors = check_source(source, &[]);
        let found: Vec<_> = errors
            .iter()
            .filter(|e| matches!(e, TypeError::TypeNotFound { name, span } if name.as_str() == expected_path && !span.is_dummy()))
            .collect();
        assert_eq!(
            found.len(),
            1,
            "{label}: expected exactly one E101 TypeNotFound for `{expected_path}`, got: {errors:?}"
        );
    }
}

#[test]
fn valid_qualified_paths_aliases_associated_types_and_privacy_preserved() {
    let provider = r#"
        public type Payload is { public value: Int };
        type Secret is { hidden: Int };
    "#;

    let valid_cases = [
        (
            "direct qualified provider type",
            "fn ok(p: models.Payload) -> Int { p.value }",
        ),
        (
            "module alias in signature",
            "mount models as m;\nfn ok(p: m.Payload) -> Int { p.value }",
        ),
        (
            "associated type on generic param and Self",
            r#"
            type Producer is protocol {
                type Item;
                fn get(&self) -> Self.Item;
            };
            fn read<P: Producer>(p: &P) -> P.Item { p.get() }
            "#,
        ),
        (
            "inline module forward declaration",
            r#"
            fn forward(x: sub.Later) -> Int { x.n }
            module sub {
                public type Later is { public n: Int };
            }
            "#,
        ),
    ];
    for (label, src) in valid_cases {
        let errs = check_source(src, &[("models", provider)]);
        assert!(
            errs.is_empty(),
            "{label}: unexpected errors: {errs:?}"
        );
    }

    let private_use = "fn leak(s: models.Secret) -> Int { 1 }";
    let priv_errs = check_source(private_use, &[("models", provider)]);
    assert!(
        !priv_errs.is_empty(),
        "private qualified type `models.Secret` in unused signature must still be rejected"
    );
}
