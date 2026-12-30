//! Count whole-module materializations at declaration preparation only.
//! The registry, item normalization and proof budgets are independent.
use super::{Module, TypeChecker, copy_declaration_source};
use std::cell::Cell;
use verum_ast::{FileId, cfg::TargetConfig, prelude};
use verum_common::{List, Shared, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};

thread_local! {
    // File identity, copies of the input, copies after prelude insertion.
    static COPIES: Cell<Option<(FileId, usize, usize)>> = const { Cell::new(None) };
}

pub(super) fn record_copy(module: &Module) {
    COPIES.with(|counts| {
        let Some((file, before, after)) = counts.get() else { return };
        if file != module.file_id {
            return;
        }
        let injected = module.items.first().is_some_and(|item| prelude::is_injected_prelude_mount(item, file));
        counts.set(Some((file, before + usize::from(!injected), after + usize::from(injected))));
    });
}

fn measured<T>(file: FileId, run: impl FnOnce() -> T) -> (T, (usize, usize)) {
    COPIES.set(Some((file, 0, 0)));
    let result = run();
    let (_, before, after) = COPIES.take().unwrap();
    (result, (before, after))
}

fn source(text: &str, file: FileId) -> Module {
    VerumParser::new().parse_module_str(text, file).unwrap()
}

fn registry(provider: &str) -> ModuleRegistry {
    let mut graph = ModuleRegistry::new();
    for (owner, text) in [("core.prelude", ""), ("provider", provider)] {
        let id = graph.allocate_id();
        let file = FileId::new(id.as_u32());
        let path = ModulePath::from_str(owner);
        let ast = source(text, file);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, text.into());
        info.exports = exports;
        graph.register(info);
    }
    graph
}

fn checker(graph: ModuleRegistry) -> TypeChecker {
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("client");
    checker.set_module_registry_direct(graph);
    checker
}

fn prepared(checker: &TypeChecker) -> Shared<Module> {
    checker.source_type_registration.prepared_source.as_ref().unwrap().1.clone()
}

#[test]
fn cfg_uses_two_views_only_when_a_declaration_is_excluded() {
    let graph = registry("public fn echo(n:Int)->Int { n }");
    let function = "fn selected(n:Int)->Int { echo(n) }";
    for (target, excluded) in [("x86_64-unknown-linux-gnu", false), ("aarch64-apple-darwin", true)] {
        // Exercise each gate in isolation. A second excluded item could
        // otherwise hide an outer-only fast path for functions and types.
        for (gated, extra) in [
            (function, ""),
            (function, "mount missing_dependency;"),
            ("type Selected is { tag:Int };", ""),
            ("const SELECTED: Int = 1;", ""),
        ] {
            let text = format!(r#"mount provider.echo;
                @cfg(target_os = "linux") {gated}
                fn next_value(n:Int)->Int {{ n + 1 }}
                {extra}"#);
            let module = source(&text, FileId::new(50));
            let input = module.clone();
            let run = |owned: bool| {
                let mut checked = checker(graph.clone());
                checked.set_cfg_target(TargetConfig::for_target(target));
                let (mut errors, copies) = measured(module.file_id, || {
                    if owned {
                        checked.prepare_evidence_declarations(&module, true)
                    } else {
                        // Reference the borrowed entry point after the same injection.
                        let mut injected = copy_declaration_source(&module);
                        prelude::inject_implicit_prelude_mount(&mut injected);
                        checked.prepare_module_declarations(&injected)
                    }
                });
                assert!(checked.source_type_registration.local_declarations.is_empty());
                errors.extend(checked.take_deferred_errors());
                let diagnostics: List<_> = errors.iter().chain(checked.diagnostic_sources())
                    .map(crate::TypeError::to_diagnostic)
                    .chain(checked.diagnostics().iter().filter(|d| d.is_error()).cloned())
                    .map(|d| (d.code().map(Text::from), d.primary_span().cloned(), Text::from(d.message())))
                    .collect();
                (prepared(&checked), diagnostics, copies)
            };
            let (reference, expected, original) = run(false);
            let (snapshot, actual, optimized) = run(true);
            assert_eq!(original, (1, 1));
            assert_eq!(optimized, (1, usize::from(excluded)), "{target}: {gated}");
            assert_eq!(expected.is_empty(), extra.is_empty(), "{expected:?}");
            if !extra.is_empty() {
                assert!(expected.iter().any(|(code, _, _)| code.as_deref() == Some("E402")));
            }
            assert_eq!(actual, expected);
            assert_eq!(*snapshot, *reference);
            assert!(prelude::is_injected_prelude_mount(&snapshot.items[0], module.file_id));
            assert_eq!(snapshot.items[1], module.items[0]);
            assert_eq!(snapshot.items[2], module.items[1 + usize::from(excluded)]);
            assert_eq!(snapshot.items.len(), module.items.len() + 1 - usize::from(excluded));
            assert_eq!(module, input);
        }
    }
}

#[test]
fn inserting_prelude_and_excluding_cfg_keep_the_selected_callback() {
    let client = source(
        "mount provider.dispatch; fn verify() { let work:fn(Int)->Int = dispatch; }",
        FileId::new(50),
    );
    let inactive = r#"@cfg(target_os = "windows") fn omitted(n:Int)->Int { n }"#;
    let pure = "n + 1";
    let unrestricted = r#"@intrinsic("GPU_SET_DEVICE", n); n"#;
    for (body, neighbour, accepts) in [(pure, unrestricted, true), (unrestricted, pure, false)] {
        // One exclusion after dispatch cancels the prelude's length change.
        // A second exclusion before it makes the prepared module shorter.
        for before in ["", r#"@cfg(target_os = "windows") const EXTRA:Int = 0;"#] {
            let provider = format!("{before}
                fn step(n:Int)->Int {{ {body} }}
                fn adjacent(n:Int)->Int {{ {neighbour} }}
                public fn dispatch(n:Int)->Int {{ let ticket = n; step(ticket) }}
                {inactive}");
            let mut checked = checker(registry(&provider));
            checked.set_cfg_target(TargetConfig::for_target("x86_64-unknown-linux-gnu"));
            checked.register_stdlib_types_for_module(&client);
            let mut errors = List::new();
            let declarations = checked.with_prepared_module(&client, |checked| {
                errors = checked.check_prepared_module_bodies(&client);
            });
            assert!(declarations.is_empty(), "{declarations:?}");
            errors.extend(checked.take_deferred_errors());
            let errors: List<_> = errors.iter().chain(checked.diagnostic_sources()).collect();
            if accepts {
                assert!(errors.is_empty(), "{provider}: {errors:?}");
                assert!(!checked.diagnostics().iter().any(|d| d.is_error()));
            } else {
                assert!(errors.iter().any(|error| matches!(error, crate::TypeError::Mismatch {
                    expected, actual, ..
                } if expected.contains("excludes {Async}") && actual.contains("unrestricted"))),
                    "{provider}: {errors:?}");
            }
        }
    }
}

#[test]
fn equal_spans_do_not_merge_revisions_or_read_observers() {
    let text = "public fn route(n:Int)->Int { n + 1 }";
    let graph = registry(text);
    let registered = graph.get_by_path("provider").unwrap();
    let original = registered.ast.clone();
    let edited = source(&text.replace('1', "2"), registered.ast.file_id);
    assert_eq!(registered.ast.span, edited.span);
    let checked = checker(graph.clone());
    let prepare = |module: &Module| {
        let (snapshot, observations) = graph.observe_snapshot();
        let registry = Shared::new(parking_lot::RwLock::new(snapshot));
        let evidence = checked.prepare_callable_evidence(&"provider".into(), module, &registry).unwrap();
        let lexical = prepared(&evidence);
        let active = &evidence.source_type_registration.local_declarations.last().unwrap().1;
        assert!(std::ptr::eq(&**active, &*lexical));
        assert_eq!(&lexical.items.as_slice()[1..], module.items.as_slice());
        let paths = observations.finish().observed_module_paths(&graph);
        assert!(paths.iter().any(|path| path.as_str() == "core.prelude"));
        lexical
    };
    let first = prepare(&registered.ast);
    let second = prepare(&registered.ast);
    let unsaved = prepare(&edited);
    assert_eq!(*first, *second);
    assert!(!std::ptr::eq(&*first, &*second));
    assert_ne!(*first, *unsaved);
    assert_eq!(registered.ast, original);
}

#[test]
fn changed_provider_mount_rejects_the_same_consuming_signature() {
    let provider = "public type Parcel<T> is { value:T };
        public fn route<T>(p:Parcel<T>)->Parcel<T> { p }";
    let graph = registry(provider);
    let registered = graph.get_by_path("provider").unwrap();
    let verum_ast::ItemKind::Function(route) = &registered.ast.items[1].kind else { panic!() };
    let declaration = Shared::new(route.clone());
    let site = verum_ast::Span::new(1, 9, FileId::new(50));
    let mut checked = checker(graph);
    let verify = |checked: &mut TypeChecker| {
        let snapshot = Shared::new(parking_lot::RwLock::new(checked.module_registry().read().clone()));
        let mut budget = crate::infer::callable_properties::MAX_SOURCE_CALL_STEPS;
        checked.checked_applied_source_signature(
            &"provider".into(), &declaration, false, &snapshot, &mut budget, site,
        )
    };
    verify(&mut checked).unwrap();
    // The declaration is byte-for-byte unchanged, including its source span.
    let changed = registry(&format!("{provider}\nmount missing_dependency;"));
    assert_eq!(changed.get_by_path("provider").unwrap().ast.items[1], registered.ast.items[1]);
    checked.set_module_registry_direct(changed);
    let error = verify(&mut checked).unwrap_err();
    assert!(matches!(&error, crate::TypeError::OtherWithCodeSpanned { code, span, msg }
        if code.as_str() == "E312" && *span == site && msg.contains("cannot prepare the declaring module")
    ), "{error:?}");
}

#[test]
fn external_relays_copy_the_provider_once_per_cold_preparation() {
    let provider = "public type Parcel<T> is { value:T };
        fn step<T>(p:Parcel<T>)->Parcel<T> { p }
        public fn route<T>(p:Parcel<T>)->Parcel<T> { step(p) }";
    for count in [1, 32, 128] {
        let graph = registry(provider);
        let file = graph.get_by_path("provider").unwrap().ast.file_id;
        let mut client = Text::from("mount provider.{Parcel, route};\n");
        for i in 0..count {
            client.push_str(&format!("fn relay{i}<T>(p:Parcel<T>)->Parcel<T> {{ route(p) }}\n"));
        }
        let module = source(&client, FileId::new(50));
        let mut checked = checker(graph);
        checked.register_stdlib_types_for_module(&module);
        let mut errors = List::new();
        let (declarations, (before, after)) = measured(file, || {
            checked.with_prepared_module(&module, |checked| {
                errors = checked.check_prepared_module_bodies(&module);
            })
        });
        errors.extend(declarations);
        errors.extend(checked.take_deferred_errors());
        assert!(errors.is_empty() && checked.diagnostic_sources().is_empty(), "{errors:?}");
        assert!(!checked.diagnostics().iter().any(|d| d.is_error()));
        eprintln!("relays={count} provider copies before injection={before} after={after}");
        assert!(before > 0, "the provider proof must be exercised");
        assert_eq!(after, 0, "redundant provider copies with {count} relays");
    }
}
