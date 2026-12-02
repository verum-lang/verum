//! A protocol method carries the capabilities resolved in its declaring module.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{TypeChecker, TypeError};

fn check(mount: &str, body: &str) -> List<Text> {
    let client = format!("mount demo.layers.{{Sample, Pure}}; {mount} {body}");
    let noise = "public context Noise { fn sample() -> Int; }";
    let layers = "mount demo.source.{Noise as Entropy};
        public type Sample is protocol { fn run(&self) -> Int using [Entropy]; };
        public type Pure is protocol { fn read(&self) -> Int; };";
    let mut registry = ModuleRegistry::new();
    for (name, source) in [
        ("demo.source", noise),
        ("demo.other", noise),
        ("demo.layers", layers),
        ("demo.client", client.as_str()),
    ] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = FastParser::new().parse_module_str(source, file).unwrap();
        let path = ModulePath::from_str(name);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, source.into());
        info.exports = exports;
        registry.register(info);
    }
    let ast = registry.get_by_path("demo.client").unwrap().ast.clone();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.client");
    checker.set_module_registry_direct(registry);
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = checker.prepare_module_declarations(&ast);
    checker.with_module_declarations(&ast, |checker| {
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| match error {
            TypeError::MissingContext { context, .. } => format!("missing {context}").into(),
            other => format!("{other:?}").into(),
        })
        .collect()
}

#[test]
fn a_protocol_import_keeps_its_private_context_mount() {
    for (mount, body) in [
        ("", "fn read<T:Pure>(value:&T)->Int { value.read() }"),
        (
            "mount demo.source.{Noise as Clock};",
            "fn run<T:Sample>(value:&T)->Int using [Clock] { value.run() }",
        ),
    ] {
        let errors = check(mount, body);
        assert!(errors.is_empty(), "{body}: {errors:?}");
    }
}

#[test]
fn a_bounded_method_checks_the_authority_of_its_selected_declaration() {
    for (mount, body) in [
        ("", "fn run<T:Sample>(value:&T)->Int { value.run() }"),
        (
            "mount demo.other.{Noise as Entropy};",
            "fn run<T:Sample>(value:&T)->Int using [Entropy] { value.run() }",
        ),
    ] {
        let errors = check(mount, body);
        assert!(
            matches!(errors.as_slice(), [error] if error == "missing demo.source.Noise"),
            "{body}: {errors:?}"
        );
    }
}
